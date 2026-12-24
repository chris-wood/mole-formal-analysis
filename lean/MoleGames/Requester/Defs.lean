import MoleGames.ComposedReduction

/-!
# Binding a MOLE payment to the requester: the game

A Relying Party (RP) that recognizes who sends a request, and that credits a MOLE payment to that
requester, has to make sure that nobody else can redeem the payment. This file models that for
any way of recognizing a requester: a message signature (RFC 9421, so Web Bot Auth), a DPoP
proof, a client certificate, a TLS exporter value, a cookie or a bearer token. `Instances.lean`
says what each of them gives.

This is about two separate proofs that must come from the same party: the MOLE spend, and the proof
of who sends the request. When a MOLE proof itself covers the request that carries it, and the RP
relies on no other credential, there is one proof and nothing to bind.

## The requester mechanism

The mechanism is an abstract authenticator `mech` (`AuthScheme`, `Auth.lean`), with one index per
requester. For a request it produces *evidence* over the part of the request that it covers, and
the RP checks that evidence. Two things are left open, because mechanisms differ in them:

* `cover h b`: what the evidence covers, for a request with other content `h` and body `b`. A
  signature over `content-digest` covers `(h, digest b)`. An authenticated connection covers
  `(h, b)`. A DPoP proof covers the method, the URI and the token, so nothing of `b`.
* the scheme itself, so any assumption about how hard its evidence is to forge. A bearer token is
  the scheme whose evidence is the same for every request.

## The flow

It follows the moderator draft:

* **Challenge.** The RP gets a request it recognizes as requester `k`. It picks a fresh nonce
  `n`, takes the salt `r = rs n`, computes the commitment `c = H r k`, and issues a spend context
  over `(n, c)`. The salt is secret: `rs` is sampled at the start of the game from any
  distribution `saltGen`, which covers fresh salts and salts derived as `PRF(site key, n)` for a
  stateless RP. The binding results hold for every `saltGen`; only the hiding results
  (`Hiding.lean`) need the salts to be secret.
* **Moderator.** It checks the spend context and returns a receipt over it. `n` and `c` are
  opaque to it; the receipt commits to the spend context, so to `c`, so to `k`.
* **Response URL.** Somebody posts the body `(n, spend context, receipt)`, authenticated as
  requester `k'`. The RP recomputes `c' = H (rs n) k'`, checks the spend context against
  `(n, c')` and the receipt against the spend context, checks the evidence for `k'`, marks `n`
  used, and opens a session for `k'`.

With `keep`, the RP also keeps the requester it challenged next to the nonce, and compares. An RP
that does this needs no commitment: take `H` constant.

## Parties and adversary

Requesters are `J ⊕ E`: `inl j` is an honest requester (index `j` of `mech`), `inr e` is one that
the adversary can authenticate as. The RP accepts any evidence for the latter. So `E` holds the
adversary's own credentials, bearer credentials it has learned, and, if the RP takes requests
with no authentication, the requester "nobody": anyone can send those. An attacker that strips a
credential from a request is one that posts as "nobody".

"Nobody" is a requester like any other here: the RP commits to it, so every spend context has a
commitment. `Moderator.lean` shows what goes wrong if an RP leaves it out.

The spend context and receipt use an abstract authenticator `msch`, so the results hold for the
MAC, signature and lookup deployments alike.

The adversary drives everything:

* `challenge k`: the RP issues a challenge committed to `k`. The adversary may name any
  requester, including an honest one: this models a challenge triggered by a replayed request, so
  the results don't rely on the RP checking freshness at challenge time;
* `moderate n c sc`: the Moderator checks the spend context and issues a receipt. The adversary
  can pay for any spend context it holds: it may hold credentials, and any credential holder can
  be asked to pay;
* `authn j h b`: honest requester `j` authenticates a receipt POST with other content `h` and
  body `b`, both of the adversary's choosing, and the adversary sees the evidence;
* `post k h b σ`: a receipt POST at the response URL.

The game records the requests the honest requesters authenticated (`sent`), the accepted POSTs
(`log`), and every commitment collision the RP's own check runs into (`coll`), for the reduction
to the hash.

## What this does not prove

* **Who paid.** A requester can forward a challenge to any holder of a MOLE Credential and have
  them pay; the adversary's `moderate` query is exactly that. The theorems say under which
  credential a payment can be redeemed, not whose MOLE Credential paid.
* **Who is behind a credential.** Requesters that share a credential are one requester here, and
  a requester whose credential was stolen is the thief as well.
* **Later requests in the session.** The game stops when the RP opens the session for a
  requester. That later requests come from the same requester is again up to the mechanism.
* **That any real mechanism meets its assumption.** Forgery of the evidence is a named
  advantage. For a connection (a client certificate, an exporter value) it stands for the
  security of TLS, which is not modeled.

The Moderator is honest in this game. `Moderator.lean` gives the adversary the Moderator's key.
`Encoding.lean` covers the bytes behind `H` and `WMsg.spend`.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Requester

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

/-- An accepted receipt POST: the requester it was accepted for, its other content and its body.
The RP opens a session for `kid`. -/
structure Acc (J E Hdr T : Type) where
  kid : J ⊕ E
  hdr : Hdr
  body : Body T

/-- The RP's state, and what the honest requesters authenticated. -/
structure WState (J E S Hdr T : Type) where
  /-- The next nonce. -/
  next : ℕ
  /-- The requester each challenge was issued to. -/
  chal : ℕ → Option (J ⊕ E)
  /-- Nonces already redeemed. -/
  used : List ℕ
  /-- Accepted receipt POSTs, newest first. -/
  log : List (Acc J E Hdr T)
  /-- Every receipt POST an honest requester authenticated, newest first. -/
  sent : List (J × Hdr × Body T)
  /-- Commitment collisions the RP's check ran into: salt and two different requesters. -/
  coll : List (S × (J ⊕ E) × (J ⊕ E))

/-- Initial state. -/
def WState.init {J E S Hdr T : Type} : WState J E S Hdr T :=
  ⟨0, fun _ => none, [], [], [], []⟩

/-- The adversary's queries. -/
inductive Query (J E C Hdr T Ev : Type)
  | challenge (kid : J ⊕ E)
  | moderate (n : ℕ) (c : C) (sc : T)
  | authn (j : J) (h : Hdr) (b : Body T)
  | post (kid : J ⊕ E) (h : Hdr) (b : Body T) (σ : Ev)

/-- Answers. -/
inductive Answer (C T Ev : Type)
  | challenge (n : ℕ) (c : C) (sc : T)
  | receipt (rc : Option T)
  | evidence (σ : Ev)
  | posted (ok : Bool)

/-- The adversary's interface. -/
@[reducible] def Spec (J E C Hdr T Ev : Type) := Query J E C Hdr T Ev →ₒ Answer C T Ev

/-- An adversary. -/
abbrev Adversary (J E C Hdr T Ev : Type) := OracleComp (Spec J E C Hdr T Ev) Unit

/-- The two primitives' oracles: the RP–Moderator authenticator (one RP), and the requester
mechanism over whatever its evidence covers. -/
@[reducible] def JSpec (J C T M Ev : Type) :=
  AuthSpec Unit (WMsg C T) T + AuthSpec J M Ev

section prims

variable {J C T M Ev : Type}

/-- Issue a spend context or receipt. -/
def tagA (m : WMsg C T) : OracleComp (JSpec J C T M Ev) T :=
  (JSpec J C T M Ev).query (Sum.inl (Sum.inl ((), m)))

/-- Check a spend context or receipt. -/
def verA (m : WMsg C T) (t : T) : OracleComp (JSpec J C T M Ev) Bool :=
  (JSpec J C T M Ev).query (Sum.inl (Sum.inr ((), m, t)))

/-- An honest requester authenticates. -/
def tagR (j : J) (m : M) : OracleComp (JSpec J C T M Ev) Ev :=
  (JSpec J C T M Ev).query (Sum.inr (Sum.inl (j, m)))

/-- Check evidence for an honest requester. -/
def verR (j : J) (m : M) (σ : Ev) : OracleComp (JSpec J C T M Ev) Bool :=
  (JSpec J C T M Ev).query (Sum.inr (Sum.inr (j, m, σ)))

end prims

variable {J E S C Hdr M T Ev K SK : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq M]
  [DecidableEq T] [DecidableEq Ev]

/-- The monad the honest parties run in. -/
abbrev WM (J E S C Hdr M T Ev : Type) :=
  StateT (WState J E S Hdr T) (OracleComp (JSpec J C T M Ev))

section Handlers

variable (H : S → J ⊕ E → C) (rs : ℕ → S) (keep : Bool) (cover : Hdr → Body T → M)

/-- The RP challenges a request from requester `kid`. -/
def challengeStep (kid : J ⊕ E) : WM J E S C Hdr M T Ev (Answer C T Ev) :=
  StateT.mk fun s =>
    (fun sc => (Answer.challenge s.next (H (rs s.next) kid) sc,
      { s with next := s.next + 1, chal := Function.update s.chal s.next (some kid) })) <$>
      tagA (J := J) (M := M) (Ev := Ev) (WMsg.spend s.next (H (rs s.next) kid))

/-- The Moderator checks a spend context and issues a receipt over it. -/
def moderateStep (n : ℕ) (c : C) (sc : T) : WM J E S C Hdr M T Ev (Answer C T Ev) :=
  StateT.mk fun s => do
    let ok ← verA (J := J) (M := M) (Ev := Ev) (WMsg.spend n c) sc
    if ok then
      (fun rc => (Answer.receipt (some rc), s)) <$>
        tagA (J := J) (M := M) (Ev := Ev) (WMsg.receipt sc)
    else pure (Answer.receipt none, s)

/-- Honest requester `j` authenticates a receipt POST. -/
def authnStep (j : J) (h : Hdr) (b : Body T) : WM J E S C Hdr M T Ev (Answer C T Ev) :=
  StateT.mk fun s =>
    (fun σ => (Answer.evidence σ, { s with sent := (j, h, b) :: s.sent })) <$>
      tagR (C := C) (T := T) j (cover h b)

/-- The RP's check of the evidence: for an honest requester through the mechanism; a requester
that the adversary can authenticate as always passes. -/
def mechOk (kid : J ⊕ E) (m : M) (σ : Ev) :
    OracleComp (JSpec J C T M Ev) Bool :=
  match kid with
  | .inl j => verR j m σ
  | .inr _ => pure true

/-- The collisions list after the RP's check of requester `kid` against the committed `k0` at
nonce `n`: a genuine collision of `H` is recorded. -/
def collAfter (s : WState J E S Hdr T) (n : ℕ) (kid k0 : J ⊕ E) : List (S × (J ⊕ E) × (J ⊕ E)) :=
  if kid ≠ k0 ∧ H (rs n) kid = H (rs n) k0 then (rs n, kid, k0) :: s.coll else s.coll

/-- The RP's state after a POST accepted for `kid`. -/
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
def postStep (kid : J ⊕ E) (h : Hdr) (b : Body T) (σ : Ev) :
    WM J E S C Hdr M T Ev (Answer C T Ev) :=
  StateT.mk fun s =>
    match s.chal b.n with
    | none => pure (Answer.posted false, s)
    | some k0 =>
      if b.n ∈ s.used ∨ (keep = true ∧ kid ≠ k0) then pure (Answer.posted false, s) else do
        let ok1 ← verA (J := J) (M := M) (Ev := Ev)
          (WMsg.spend b.n (H (rs b.n) kid)) b.sc
        let ok2 ← verA (J := J) (M := M) (Ev := Ev) (WMsg.receipt b.sc) b.rc
        let ok3 ← mechOk (C := C) (T := T) kid (cover h b) σ
        pure (if ok1 && ok2 && ok3 then (Answer.posted true, accState H rs s k0 kid h b)
          else (Answer.posted false, rejState H rs s k0 kid b))

/-- The honest parties. -/
def wImpl : QueryImpl (Spec J E C Hdr T Ev) (WM J E S C Hdr M T Ev) := fun q =>
  match q with
  | .challenge kid => challengeStep H rs kid
  | .moderate n c sc => moderateStep n c sc
  | .authn j h b => authnStep cover j h b
  | .post kid h b σ => postStep H rs keep cover kid h b σ

/-- The honest parties run against the adversary, as a computation over both primitives'
oracles. -/
def inner (A : Adversary J E C Hdr T Ev) :
    OracleComp (JSpec J C T M Ev) (Unit × WState J E S Hdr T) :=
  (simulateQ (wImpl H rs keep cover) A).run WState.init

end Handlers

/-- The authenticator's game state. -/
abbrev AState (C T : Type) := AuthState Unit (WMsg C T) T

/-- The requester mechanism's game state. -/
abbrev RState (J M Ev : Type) := AuthState J M Ev

/-- Both primitives' real oracles, each on its own state. -/
def jointImpl (msch : AuthScheme Unit K (WMsg C T) T) (ks : Unit → K)
    (mech : AuthScheme J SK M Ev) (cks : J → SK) :
    QueryImpl (JSpec J C T M Ev) (StateT (AState C T × RState J M Ev) ProbComp) :=
  QueryImpl.onFst (τ := RState J M Ev) (authImpl msch ks) +
    QueryImpl.onSnd (σ := AState C T) (authImpl mech cks)

/-- The game: keys and salts sampled, honest parties run with the real primitives. -/
def game (msch : AuthScheme Unit K (WMsg C T) T) (mech : AuthScheme J SK M Ev)
    (saltGen : ProbComp (ℕ → S)) (H : S → J ⊕ E → C) (keep : Bool) (cover : Hdr → Body T → M)
    (A : Adversary J E C Hdr T Ev) :
    ProbComp ((Unit × WState J E S Hdr T) × AState C T × RState J M Ev) := do
  let ks ← msch.keygen
  let cks ← mech.keygen
  let rs ← saltGen
  (simulateQ (jointImpl msch ks mech cks) (inner H rs keep cover A)).run
    (AuthState.init, AuthState.init)

/-! ## The properties -/

/-- **A receipt stays with its requester.** Every receipt POST the RP accepted was accepted for
the requester its challenge was issued to. A payment made for one requester can't be redeemed by
somebody who authenticates as another, or as nobody. -/
def Bound (s : WState J E S Hdr T) : Prop := ∀ e ∈ s.log, s.chal e.body.n = some e.kid

/-- **The requester vouches for the receipt.** Every receipt POST the RP accepted for an honest
requester is one that requester authenticated, with that body and that other content. -/
def Vouched (s : WState J E S Hdr T) : Prop :=
  ∀ e ∈ s.log, ∀ j, e.kid = .inl j → (j, e.hdr, e.body) ∈ s.sent

/-- Each nonce opens at most one session. -/
def OnceEach (s : WState J E S Hdr T) : Prop := (s.log.map fun e => e.body.n).Nodup

end MoleGames.Requester
