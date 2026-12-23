import MoleGames.ComposedReduction

/-!
# Binding Web Bot Auth to MOLE: the game

An agent operator signs its HTTP requests with Web Bot Auth under key `K`, with key id `t`. When
the RP asks for a MOLE payment, it binds the payment to that key, so that nobody can take the
payment the operator made and use it under another key. The flow modeled here follows the
moderator draft:

* **Challenge.** The RP gets a request signed under key id `t`. It picks a fresh nonce `n`, takes
  the salt `r = rs n`, computes the commitment `c = H r t`, and issues a spend context over
  `(n, c)`. The salt is secret: `rs` is sampled at the start of the game from any distribution
  `saltGen`, which covers fresh salts and salts derived as `PRF(site key, n)` for a stateless RP.
  The binding results hold for every `saltGen`; only the hiding results (`Hiding.lean`) need the
  salts to be secret.
* **Moderator.** It checks the spend context and returns a receipt over it. `n` and `c` are
  opaque to it; the receipt commits to the spend context, so to `c`, so to `t`.
* **Response URL.** The agent posts the body `(n, spend context, receipt)` with a Web Bot Auth
  signature under key id `t'`. The RP recomputes `c' = H (rs n) t'`, checks the spend context
  against `(n, c')` and the receipt against the spend context, checks the signature under `t'`,
  marks `n` used, and opens a session for `t'`.

The signature covers some header components `Hdr` and, with `cov`, a digest `dg` of the body
(RFC 9421 `content-digest`). `cov = false` is a signature over the header components alone.

## Parties and adversary

Key ids are `J ⊕ E`: `inl j` is an honest operator's key (index `j` of the signature scheme
`ssch`), `inr e` is a key the adversary holds. The RP accepts any signature under an adversary
key id, since the adversary can sign there anyway. The spend context and receipt use an abstract
authenticator `msch` (`Auth.lean`), so the results hold for the MAC, signature and lookup
deployments alike.

The adversary drives everything:

* `challenge kid`: the RP issues a challenge committed to `kid`. The adversary may name any key
  id, including an honest operator's: this models a challenge triggered by a replayed signed
  request, so the results don't rely on the RP checking freshness at challenge time;
* `moderate n c sc`: the Moderator checks the spend context and issues a receipt. The adversary
  can pay for any spend context it holds: it may hold credentials, and any credential holder can
  be asked to pay;
* `sign j h b`: honest operator `j` signs a receipt POST with header components `h` and body `b`
  (a chosen-message signing oracle);
* `post kid h b σ`: a receipt POST at the response URL.

The game records the operators' signed requests (`opLog`), the accepted POSTs (`log`), and every
commitment collision the RP's own check runs into (`coll`), for the reduction to the hash.

## What this does not prove

* **That the paying credential belongs to one of the operator's own users.** An operator can
  forward a challenge to any credential holder and have them pay; the adversary's `moderate`
  query is exactly that. The theorems bind *operator accountability* (a payment is usable only
  under the key it was committed to, and the operator's signature vouches for the receipt it
  covers), not *user membership*.
* **Operators sign with one shared key.** The model has one key id per operator. With a key per
  user, the Web Bot Auth signature itself would let the RP track users; the commitment only hides
  the key from the Moderator.
* **Later requests in the session.** The game stops when the RP opens the session for a key id.
  That later requests need the session cookie and `K`'s signature is the signature scheme's
  unforgeability, not modeled here.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.WebBotAuth

/-- What the RP and the Moderator authenticate: the spend context over the nonce and the
commitment, and the receipt over the spend context. -/
inductive WMsg (C T : Type)
  | spend (n : ℕ) (c : C)
  | receipt (sc : T)
  deriving DecidableEq

/-- The body of a receipt POST: the nonce, the spend context and the receipt. -/
structure Body (T : Type) where
  n : ℕ
  sc : T
  rc : T
  deriving DecidableEq

/-- An accepted receipt POST: the key id of its signature, its header components and body.
The RP opens a session for `kid`. -/
structure Acc (J E Hdr T : Type) where
  kid : J ⊕ E
  hdr : Hdr
  body : Body T

/-- The RP's state, and what the operators signed. -/
structure WState (J E S Hdr T : Type) where
  /-- The next nonce. -/
  next : ℕ
  /-- The key id each challenge committed to. -/
  chal : ℕ → Option (J ⊕ E)
  /-- Nonces already redeemed. -/
  used : List ℕ
  /-- Accepted receipt POSTs, newest first. -/
  log : List (Acc J E Hdr T)
  /-- Every receipt POST an honest operator signed, newest first. -/
  opLog : List (J × Hdr × Body T)
  /-- Commitment collisions the RP's check ran into: salt and two different key ids. -/
  coll : List (S × (J ⊕ E) × (J ⊕ E))

/-- Initial state. -/
def WState.init {J E S Hdr T : Type} : WState J E S Hdr T :=
  ⟨0, fun _ => none, [], [], [], []⟩

/-- The adversary's queries. -/
inductive Query (J E C Hdr T Sg : Type)
  | challenge (kid : J ⊕ E)
  | moderate (n : ℕ) (c : C) (sc : T)
  | sign (j : J) (h : Hdr) (b : Body T)
  | post (kid : J ⊕ E) (h : Hdr) (b : Body T) (σ : Sg)

/-- Answers. -/
inductive Answer (C T Sg : Type)
  | challenge (n : ℕ) (c : C) (sc : T)
  | receipt (rc : Option T)
  | sig (σ : Sg)
  | posted (ok : Bool)

/-- The adversary's interface. -/
@[reducible] def Spec (J E C Hdr T Sg : Type) := Query J E C Hdr T Sg →ₒ Answer C T Sg

/-- An adversary. -/
abbrev Adversary (J E C Hdr T Sg : Type) := OracleComp (Spec J E C Hdr T Sg) Unit

/-- The two primitives' oracles: the RP–Moderator authenticator (one RP), and the operators'
signature scheme over header components and an optional body digest. -/
@[reducible] def JSpec (J C T Hdr D Sg : Type) :=
  AuthSpec Unit (WMsg C T) T + AuthSpec J (Hdr × Option D) Sg

section prims

variable {J C T Hdr D Sg : Type}

/-- Issue a spend context or receipt. -/
def tagA (m : WMsg C T) : OracleComp (JSpec J C T Hdr D Sg) T :=
  (JSpec J C T Hdr D Sg).query (Sum.inl (Sum.inl ((), m)))

/-- Check a spend context or receipt. -/
def verA (m : WMsg C T) (t : T) : OracleComp (JSpec J C T Hdr D Sg) Bool :=
  (JSpec J C T Hdr D Sg).query (Sum.inl (Sum.inr ((), m, t)))

/-- An honest operator signs. -/
def tagS (j : J) (m : Hdr × Option D) : OracleComp (JSpec J C T Hdr D Sg) Sg :=
  (JSpec J C T Hdr D Sg).query (Sum.inr (Sum.inl (j, m)))

/-- Check an honest operator's signature. -/
def verS (j : J) (m : Hdr × Option D) (σ : Sg) : OracleComp (JSpec J C T Hdr D Sg) Bool :=
  (JSpec J C T Hdr D Sg).query (Sum.inr (Sum.inr (j, m, σ)))

end prims

/-- What a receipt POST's signature covers: the header components, and with `cov` the body
digest. -/
def sigMsg {Hdr D T : Type} (cov : Bool) (dg : Body T → D) (h : Hdr) (b : Body T) :
    Hdr × Option D :=
  (h, if cov then some (dg b) else none)

variable {J E S C Hdr D T Sg K SK : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq D]
  [DecidableEq T] [DecidableEq Sg]

/-- The monad the honest parties run in. -/
abbrev WM (J E S C Hdr D T Sg : Type) :=
  StateT (WState J E S Hdr T) (OracleComp (JSpec J C T Hdr D Sg))

section Handlers

variable (H : S → J ⊕ E → C) (rs : ℕ → S) (cov : Bool) (dg : Body T → D)

/-- The RP challenges a request signed under `kid`. -/
def challengeStep (kid : J ⊕ E) : WM J E S C Hdr D T Sg (Answer C T Sg) :=
  StateT.mk fun s =>
    (fun sc => (Answer.challenge s.next (H (rs s.next) kid) sc,
      { s with next := s.next + 1, chal := Function.update s.chal s.next (some kid) })) <$>
      tagA (J := J) (Hdr := Hdr) (D := D) (Sg := Sg) (WMsg.spend s.next (H (rs s.next) kid))

/-- The Moderator checks a spend context and issues a receipt over it. -/
def moderateStep (n : ℕ) (c : C) (sc : T) : WM J E S C Hdr D T Sg (Answer C T Sg) :=
  StateT.mk fun s => do
    let ok ← verA (J := J) (Hdr := Hdr) (D := D) (Sg := Sg) (WMsg.spend n c) sc
    if ok then
      (fun rc => (Answer.receipt (some rc), s)) <$>
        tagA (J := J) (Hdr := Hdr) (D := D) (Sg := Sg) (WMsg.receipt sc)
    else pure (Answer.receipt none, s)

/-- Honest operator `j` signs a receipt POST. -/
def signStep (j : J) (h : Hdr) (b : Body T) : WM J E S C Hdr D T Sg (Answer C T Sg) :=
  StateT.mk fun s =>
    (fun σ => (Answer.sig σ, { s with opLog := (j, h, b) :: s.opLog })) <$>
      tagS (C := C) (T := T) j (sigMsg cov dg h b)

/-- The RP's signature check: an honest operator's key through the signature scheme; an
adversary key id always passes. -/
def sigOk (kid : J ⊕ E) (m : Hdr × Option D) (σ : Sg) :
    OracleComp (JSpec J C T Hdr D Sg) Bool :=
  match kid with
  | .inl j => verS j m σ
  | .inr _ => pure true

/-- The collisions list after the RP's check of key id `kid` against the committed `k0` at
nonce `n`: a genuine collision of `H` is recorded. -/
def collAfter (s : WState J E S Hdr T) (n : ℕ) (kid k0 : J ⊕ E) : List (S × (J ⊕ E) × (J ⊕ E)) :=
  if kid ≠ k0 ∧ H (rs n) kid = H (rs n) k0 then (rs n, kid, k0) :: s.coll else s.coll

/-- The RP's state after a POST accepted under `kid`. -/
def accState (s : WState J E S Hdr T) (k0 kid : J ⊕ E) (h : Hdr) (b : Body T) :
    WState J E S Hdr T :=
  { s with
    coll := collAfter H rs s b.n kid k0
    used := b.n :: s.used
    log := ⟨kid, h, b⟩ :: s.log }

/-- The RP's state after a POST it rejected after the checks. -/
def rejState (s : WState J E S Hdr T) (k0 kid : J ⊕ E) (b : Body T) : WState J E S Hdr T :=
  { s with coll := collAfter H rs s b.n kid k0 }

/-- The RP handles a receipt POST at the response URL. -/
def postStep (kid : J ⊕ E) (h : Hdr) (b : Body T) (σ : Sg) :
    WM J E S C Hdr D T Sg (Answer C T Sg) :=
  StateT.mk fun s =>
    match s.chal b.n with
    | none => pure (Answer.posted false, s)
    | some k0 =>
      if b.n ∈ s.used then pure (Answer.posted false, s) else do
        let ok1 ← verA (J := J) (Hdr := Hdr) (D := D) (Sg := Sg)
          (WMsg.spend b.n (H (rs b.n) kid)) b.sc
        let ok2 ← verA (J := J) (Hdr := Hdr) (D := D) (Sg := Sg) (WMsg.receipt b.sc) b.rc
        let ok3 ← sigOk (C := C) (T := T) kid (sigMsg cov dg h b) σ
        pure (if ok1 && ok2 && ok3 then (Answer.posted true, accState H rs s k0 kid h b)
          else (Answer.posted false, rejState H rs s k0 kid b))

/-- The honest parties. -/
def wImpl : QueryImpl (Spec J E C Hdr T Sg) (WM J E S C Hdr D T Sg) := fun q =>
  match q with
  | .challenge kid => challengeStep H rs kid
  | .moderate n c sc => moderateStep n c sc
  | .sign j h b => signStep cov dg j h b
  | .post kid h b σ => postStep H rs cov dg kid h b σ

/-- The honest parties run against the adversary, as a computation over both primitives'
oracles. -/
def inner (A : Adversary J E C Hdr T Sg) :
    OracleComp (JSpec J C T Hdr D Sg) (Unit × WState J E S Hdr T) :=
  (simulateQ (wImpl H rs cov dg) A).run WState.init

end Handlers

/-- The authenticator's game state. -/
abbrev AState (C T : Type) := AuthState Unit (WMsg C T) T

/-- The signature scheme's game state. -/
abbrev SState (J Hdr D Sg : Type) := AuthState J (Hdr × Option D) Sg

/-- Both primitives' real oracles, each on its own state. -/
def jointImpl (msch : AuthScheme Unit K (WMsg C T) T) (ks : Unit → K)
    (ssch : AuthScheme J SK (Hdr × Option D) Sg) (sks : J → SK) :
    QueryImpl (JSpec J C T Hdr D Sg) (StateT (AState C T × SState J Hdr D Sg) ProbComp) :=
  QueryImpl.onFst (τ := SState J Hdr D Sg) (authImpl msch ks) +
    QueryImpl.onSnd (σ := AState C T) (authImpl ssch sks)

/-- The game: keys and salts sampled, honest parties run with the real primitives. -/
def game (msch : AuthScheme Unit K (WMsg C T) T) (ssch : AuthScheme J SK (Hdr × Option D) Sg)
    (saltGen : ProbComp (ℕ → S)) (H : S → J ⊕ E → C) (cov : Bool) (dg : Body T → D)
    (A : Adversary J E C Hdr T Sg) :
    ProbComp ((Unit × WState J E S Hdr T) × AState C T × SState J Hdr D Sg) := do
  let ks ← msch.keygen
  let sks ← ssch.keygen
  let rs ← saltGen
  (simulateQ (jointImpl msch ks ssch sks) (inner H rs cov dg A)).run
    (AuthState.init, AuthState.init)

/-! ## The properties -/

/-- **Receipt-to-key binding.** Every receipt POST the RP accepted was signed under the key id
its challenge committed to. This is the strip-and-re-sign goal: a payment made under one key
can't be redeemed under another. -/
def Bound (s : WState J E S Hdr T) : Prop := ∀ e ∈ s.log, s.chal e.body.n = some e.kid

/-- **Signature-to-receipt binding.** Every receipt POST the RP accepted under an honest
operator's key id is one that operator signed, with that body. -/
def Vouched (s : WState J E S Hdr T) : Prop :=
  ∀ e ∈ s.log, ∀ j, e.kid = .inl j → (j, e.hdr, e.body) ∈ s.opLog

/-- Each nonce opens at most one session. -/
def OnceEach (s : WState J E S Hdr T) : Prop := (s.log.map fun e => e.body.n).Nodup

end MoleGames.WebBotAuth
