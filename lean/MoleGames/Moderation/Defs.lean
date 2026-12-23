import MoleGames.Auth

/-!
# Moderation game (draft-authors-mole-http-moderation)

Any number of Moderators and Relying Parties (RPs). Each RP `r` shares the MAC key with index
`keyOf r` with its Moderator, and each key belongs to the Moderator `mk i`, so RP `r` is served
by the Moderator `mk (keyOf r)`. Per-RP keys are an injective `keyOf`; a shared platform key is a
`keyOf` that sends several RPs to the same index. Each Moderator keeps its own nullifier set and
its own deferred updates.

The adversary controls the network and every Client. It drives the honest parties through
the oracles of `Query`:

* `challenge r`: RP `r` opens a session and returns a spend challenge, whose spend context is
  `sc = HMAC(k_r, spend ‖ nonce ‖ origin)`;
* `present r n o sc nf deferred`: RP `r`'s Moderator checks the spend context for RP `r`, records the
  nullifier `nf` and returns a receipt `(nf, HMAC(k_r, sc ‖ nf ‖ origin))`, either with an
  immediate default update or with the update deferred;
* `accept sid rc`: the RP checks a receipt against session `sid` and accepts the session;
* `refund sid st`: the RP decides the refund state `st` for the session's receipt and returns
  the refund context `(st, HMAC(k_r, st ‖ receipt))`;
* `finalize m rc st t`: Moderator `m` issues the deferred update for `rc` from a refund context;
* `finalizeDefault m rc`: Moderator `m` issues the deferred update for `rc` with no refund
  context (client-initiated finalize);
* `corrupt r`: RP `r`'s key leaks (Tamarin `RP_Compromise`; a Moderator compromise leaks the
  keys of all its RPs, so it is every `corrupt r`);
* `forge r m`: once a key of RP `r` has leaked, the adversary computes `HMAC(k_r, m)` itself.

Credential presentations are idealized: the adversary picks any nullifier and the Moderator
accepts it if it is fresh at that Moderator. This only strengthens the adversary; credential unforgeability is
S4, stated separately. The properties carry the Tamarin corruption disjuncts: S7 and S9 fail
only if the key of the accepting RP leaked earlier, S10 and S10b only if the key of some RP of
the Moderator that issued the update leaked, and S5 is per Moderator, as in Tamarin.

This mirrors the moderation rules of `model/mole_security.spthy`, including its fix flags.
Each Tamarin action fact becomes an `Event` in the log, and each lemma a predicate on the log.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Moderation

/-- The proposed fixes, as the `FIX_*` flags of the Tamarin model. -/
structure Fixes where
  /-- `FIX_SPEND_NONCE`: a fresh per-session nonce in the spend context. -/
  spendNonce : Bool := false
  /-- `FIX_ORIGIN`: the RP origin in the spend context and the receipt, checked by the
  Moderator against the RP named in the presentation. -/
  origin : Bool := false
  /-- `FIX_ZERO_DEFAULT`: updates the RP did not authorise carry the blocked state. -/
  zeroDefault : Bool := false
  /-- `FIX_ONE_UPDATE`: at most one RP refund decision per receipt. -/
  oneUpdate : Bool := false
deriving DecidableEq, Repr

/-- The draft as written: no fix. -/
def Fixes.draft : Fixes := {}

/-- All four fixes (`FIXES`). -/
def Fixes.all : Fixes := ⟨true, true, true, true⟩

/-- Credential state after an update: the refund amount, abstracted to granted or revoked. -/
inductive UState
  | ok
  | blocked
deriving DecidableEq, Repr

variable (M R N T : Type)

/-- A receipt: the nullifier and the receipt MAC. -/
structure Receipt where
  /-- The presentation's nullifier. -/
  nf : N
  /-- `HMAC(k_r, spend_context ‖ nullifier ‖ origin)`. -/
  tag : T
deriving DecidableEq

/-- Messages MACed under an RP key, kept apart by their constructor (an injective,
domain-separated encoding of the draft's concatenations). -/
inductive Msg
  /-- Spend context: `spend ‖ nonce ‖ origin` (Moderator URL and amounts are constants). -/
  | spend (n : ℕ) (o : Option R)
  /-- Receipt MAC input: `spend_context ‖ nullifier ‖ origin`. -/
  | receipt (sc : T) (nf : N) (o : Option R)
  /-- Refund MAC input: `state ‖ receipt`. -/
  | refund (st : UState) (rc : Receipt N T)
deriving DecidableEq

/-- The three roles of an authenticated value. -/
inductive MsgRole
  | spend
  | receipt
  | refund
deriving DecidableEq, Repr

variable {R N T} in
/-- The role of a message: spend context, receipt or refund context. -/
def Msg.role : Msg R N T → MsgRole
  | .spend .. => .spend
  | .receipt .. => .receipt
  | .refund .. => .refund

/-- Where an RP session stands. -/
inductive Phase
  | challenged
  | established (rc : Receipt N T)
  /-- The RP decided the refund state `st` for the receipt `rc` it accepted. -/
  | decided (rc : Receipt N T) (st : UState)
deriving DecidableEq

/-- An RP session. -/
structure Session where
  /-- The RP that opened it. -/
  rp : R
  /-- Nonce in its spend context. -/
  n : ℕ
  /-- Origin in its spend context. -/
  o : Option R
  /-- The spend context. -/
  sc : T
  /-- Where the session stands. -/
  phase : Phase N T

/-- Action facts of the Tamarin model, as log events. -/
inductive Event
  /-- `PresAccept(M, R, k, sc)`: the Moderator accepted a presentation for RP `r`. -/
  | presAccept (r : R) (nf : N) (sc : T)
  /-- `ReceiptIssued(M, R, rcpt)`. -/
  | receiptIssued (r : R) (rc : Receipt N T)
  /-- `RPAccept(R, sess, M, sc, k)`: RP `r` accepted session `sid`. -/
  | rpAccept (r : R) (sid : ℕ) (sc : T) (nf : N)
  /-- `RPDecides(R, rcpt, st)`. -/
  | rpDecides (r : R) (rc : Receipt N T) (st : UState)
  /-- `UpdateIssued(M, rcpt, st)`, where the receipt was issued for RP `r` and `M` is `r`'s
  Moderator. -/
  | updateIssued (r : R) (rc : Receipt N T) (st : UState)
  /-- `UpdateFromRP(M, rcpt, st)`, as for `updateIssued`. -/
  | updateFromRP (r : R) (rc : Receipt N T) (st : UState)
  /-- `UpdateDefault(M, rcpt)`, as for `updateIssued`. -/
  | updateDefault (r : R) (rc : Receipt N T)
  /-- `CorruptRP(R, M)`: RP `r`'s key leaked. -/
  | corruptRP (r : R)
deriving DecidableEq

/-- State of the honest parties. -/
structure ModState where
  /-- Next session id (sessions are numbered from 0). -/
  next : ℕ
  /-- RP sessions by id. -/
  sessions : ℕ → Option (Session R N T)
  /-- Nullifiers the Moderators have accepted, each with the RP it was presented for (so with
  that RP's Moderator). -/
  usedNf : List (R × N)
  /-- Deferred updates the Moderators still owe, with the RP each receipt was issued for. -/
  pending : List (R × Receipt N T)
  /-- Receipts some RP has already decided a refund for. -/
  decided : List (Receipt N T)
  /-- Event log, newest first. -/
  log : List (Event R N T)

/-- Initial state. -/
def ModState.init : ModState R N T := ⟨0, fun _ => none, [], [], [], []⟩

/-- Oracle queries the adversary can make. -/
inductive Query
  | challenge (r : R)
  | present (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (deferred : Bool)
  | accept (sid : ℕ) (rc : Receipt N T)
  | refund (sid : ℕ) (st : UState)
  | finalize (m : M) (rc : Receipt N T) (st : UState) (t : T)
  | finalizeDefault (m : M) (rc : Receipt N T)
  | corrupt (r : R)
  | forge (r : R) (m : Msg R N T)

/-- Answers to the adversary. -/
inductive Answer
  | spendChallenge (sid : ℕ) (n : ℕ) (o : Option R) (sc : T)
  | receipt (rc : Receipt N T)
  | accepted
  | refundContext (st : UState) (t : T)
  | updated (st : UState)
  | tag (t : T)
  | rejected

/-- The adversary's oracle interface. -/
@[reducible] def Spec := Query M R N T →ₒ Answer R N T

/-- A moderation adversary. -/
abbrev Adversary := OracleComp (Spec M R N T) Unit

variable {M R N T}

/-- Nonce of session `sid`: fresh with `FIX_SPEND_NONCE`, a constant otherwise. -/
def nonceOf (fx : Fixes) (sid : ℕ) : ℕ := if fx.spendNonce then sid else 0

/-- Origin carried for RP `r`: the RP with `FIX_ORIGIN`, nothing otherwise. -/
def originOf (fx : Fixes) (r : R) : Option R := if fx.origin then some r else none

/-- State of an update the RP did not authorise: blocked with `FIX_ZERO_DEFAULT`. -/
def defaultState (fx : Fixes) : UState := if fx.zeroDefault then .blocked else .ok

variable [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] {I : Type} [DecidableEq I]

/-- The monad the honest parties run in: their state, over the MAC oracles. -/
abbrev ModM (I R N T : Type) := StateT (ModState R N T) (OracleComp (AuthSpec I (Msg R N T) T))

section Handlers

variable (fx : Fixes) (keyOf : R → I) (mk : I → M)

/-- Whether nullifier `nf` was already accepted by Moderator `m`. -/
def nfUsed (used : List (R × N)) (m : M) (nf : N) : Bool :=
  used.any fun p => decide (mk (keyOf p.1) = m ∧ p.2 = nf)

/-- `RP_SpendChallenge`. -/
def challengeImpl (r : R) : ModM I R N T (Answer R N T) := do
  let s ← get
  let sc ← (tagQ (keyOf r) (Msg.spend (nonceOf fx s.next) (originOf fx r)) :
    OracleComp (AuthSpec I (Msg R N T) T) T)
  set { s with
    next := s.next + 1
    sessions := Function.update s.sessions s.next
      (some ⟨r, nonceOf fx s.next, originOf fx r, sc, .challenged⟩) }
  return .spendChallenge s.next (nonceOf fx s.next) (originOf fx r) sc

/-- `Moderator_Present_ImmediateUpdate` and `Moderator_Present_Deferred`. -/
def presentImpl (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (deferred : Bool) :
    ModM I R N T (Answer R N T) := do
  let s ← get
  if o = originOf fx r ∧ nfUsed keyOf mk s.usedNf (mk (keyOf r)) nf = false then do
    let ok ← (verQ (keyOf r) (Msg.spend n o) sc : OracleComp (AuthSpec I (Msg R N T) T) Bool)
    if ok then do
      let t ← (tagQ (keyOf r) (Msg.receipt sc nf o) : OracleComp (AuthSpec I (Msg R N T) T) T)
      if deferred then
        set { s with
          usedNf := (r, nf) :: s.usedNf
          pending := (r, ⟨nf, t⟩) :: s.pending
          log := .receiptIssued r ⟨nf, t⟩ :: .presAccept r nf sc :: s.log }
      else
        set { s with
          usedNf := (r, nf) :: s.usedNf
          log := .updateIssued r ⟨nf, t⟩ (defaultState fx) :: .receiptIssued r ⟨nf, t⟩ ::
            .presAccept r nf sc :: s.log }
      return .receipt ⟨nf, t⟩
    else return .rejected
  else return .rejected

/-- `RP_AcceptReceipt`. -/
def acceptImpl (sid : ℕ) (rc : Receipt N T) : ModM I R N T (Answer R N T) := do
  let s ← get
  match s.sessions sid with
  | some ss =>
    if ss.phase = .challenged then do
      let ok ← (verQ (keyOf ss.rp) (Msg.receipt ss.sc rc.nf ss.o) rc.tag :
        OracleComp (AuthSpec I (Msg R N T) T) Bool)
      if ok then do
        set { s with
          sessions := Function.update s.sessions sid (some { ss with phase := .established rc })
          log := .rpAccept ss.rp sid ss.sc rc.nf :: s.log }
        return .accepted
      else return .rejected
    else return .rejected
  | none => return .rejected

/-- `RP_Refund_Grant` and `RP_Refund_Revoke`. -/
def refundImpl (sid : ℕ) (st : UState) : ModM I R N T (Answer R N T) := do
  let s ← get
  match s.sessions sid with
  | some ss =>
    match ss.phase with
    | .established rc =>
      if fx.oneUpdate = true ∧ rc ∈ s.decided then return .rejected
      else do
        let t ← (tagQ (keyOf ss.rp) (Msg.refund st rc) : OracleComp (AuthSpec I (Msg R N T) T) T)
        set { s with
          sessions := Function.update s.sessions sid (some { ss with phase := .decided rc st })
          decided := rc :: s.decided
          log := .rpDecides ss.rp rc st :: s.log }
        return .refundContext st t
    | _ => return .rejected
  | none => return .rejected

/-- `Moderator_Finalize_WithContext`. -/
def finalizeImpl (m : M) (rc : Receipt N T) (st : UState) (t : T) :
    ModM I R N T (Answer R N T) := do
  let s ← get
  match s.pending.find? (fun p => decide (mk (keyOf p.1) = m ∧ p.2 = rc)) with
  | some p => do
    let ok ← (verQ (keyOf p.1) (Msg.refund st rc) t : OracleComp (AuthSpec I (Msg R N T) T) Bool)
    if ok then do
      set { s with
        pending := s.pending.erase p
        log := .updateFromRP p.1 rc st :: .updateIssued p.1 rc st :: s.log }
      return .updated st
    else return .rejected
  | none => return .rejected

/-- `Moderator_Finalize_Default`. -/
def finalizeDefaultImpl (m : M) (rc : Receipt N T) : ModM I R N T (Answer R N T) := do
  let s ← get
  match s.pending.find? (fun p => decide (mk (keyOf p.1) = m ∧ p.2 = rc)) with
  | some p => do
    set { s with
      pending := s.pending.erase p
      log := .updateDefault p.1 rc :: .updateIssued p.1 rc (defaultState fx) :: s.log }
    return .updated (defaultState fx)
  | none => return .rejected

/-- Whether some RP whose key is `i` was corrupted. -/
def leakedB (log : List (Event R N T)) (i : I) : Bool :=
  log.any fun e => match e with
    | .corruptRP r' => decide (keyOf r' = i)
    | _ => false

/-- `RP_Compromise`: RP `r`'s key leaks. -/
def corruptImpl (r : R) : ModM I R N T (Answer R N T) := do
  let s ← get
  set { s with log := .corruptRP r :: s.log }
  return .accepted

/-- The adversary computes an HMAC under a leaked key. -/
def forgeImpl (r : R) (m : Msg R N T) : ModM I R N T (Answer R N T) := do
  let s ← get
  if leakedB keyOf s.log (keyOf r) then do
    let t ← (tagQ (keyOf r) m : OracleComp (AuthSpec I (Msg R N T) T) T)
    return .tag t
  else return .rejected

/-- The honest parties, answering every adversary query. -/
def modImpl : QueryImpl (Spec M R N T) (ModM I R N T) := fun q =>
  match q with
  | .challenge r => challengeImpl fx keyOf r
  | .present r n o sc nf d => presentImpl fx keyOf mk r n o sc nf d
  | .accept sid rc => acceptImpl keyOf sid rc
  | .refund sid st => refundImpl fx keyOf sid st
  | .finalize m rc st t => finalizeImpl keyOf mk m rc st t
  | .finalizeDefault m rc => finalizeDefaultImpl fx keyOf mk m rc
  | .corrupt r => corruptImpl r
  | .forge r m => forgeImpl keyOf r m

end Handlers

/-- The MAC adversary that runs the whole moderation game against a moderation adversary,
asking the MAC oracles wherever an honest party computes or checks an HMAC. -/
def reduction (fx : Fixes) (keyOf : R → I) (mk : I → M) (A : Adversary M R N T) :
    OracleComp (AuthSpec I (Msg R N T) T) (Unit × ModState R N T) :=
  (simulateQ (modImpl fx keyOf mk) A).run (ModState.init R N T)

/-- The moderation game: keys sampled, honest parties run with the real HMAC. -/
def game {K : Type} (sch : AuthScheme I K (Msg R N T) T) (fx : Fixes) (keyOf : R → I)
    (mk : I → M) (A : Adversary M R N T) :
    ProbComp ((Unit × ModState R N T) × AuthState I (Msg R N T) T) :=
  authExp sch (reduction fx keyOf mk A)

/-! ## Properties, as predicates on the event log -/

/-- Nullifiers of accepted presentations, with the RP each was presented for. -/
def presNfs (log : List (Event R N T)) : List (R × N) :=
  log.filterMap fun
    | .presAccept r nf _ => some (r, nf)
    | _ => none

/-- Spend contexts and nullifiers of RP acceptances. -/
def rpAccKeys (log : List (Event R N T)) : List (T × N) :=
  log.filterMap fun
    | .rpAccept _ _ sc nf => some (sc, nf)
    | _ => none

/-- S5 `S5_one_acceptance_per_credential`: each Moderator accepts a nullifier at most once. -/
def S5 {I : Type} (keyOf : R → I) (mk : I → M) (log : List (Event R N T)) : Prop :=
  ((presNfs log).map fun p => (mk (keyOf p.1), p.2)).Nodup

/-- Some RP whose key is `i` was corrupted in `log`. -/
def KeyLeaked {I : Type} (keyOf : R → I) (log : List (Event R N T)) (i : I) : Prop :=
  ∃ r, Event.corruptRP r ∈ log ∧ keyOf r = i

/-- Some RP of Moderator `m` was corrupted in `log` (Tamarin `Ex R2 #c. CorruptRP(R2, M) @ #c`). -/
def ModLeaked {I : Type} (keyOf : R → I) (mk : I → M) (log : List (Event R N T)) (m : M) : Prop :=
  ∃ r, Event.corruptRP r ∈ log ∧ mk (keyOf r) = m

/-- S7 `S7_receipt_implies_presentation`: an RP accepts only after the Moderator accepted a
presentation for the same spend context and nullifier, unless that RP's key leaked
earlier. -/
def S7 {I : Type} (keyOf : R → I) : List (Event R N T) → Prop :=
  AllPrec fun e earlier =>
    match e with
    | .rpAccept r _ sc nf => (∃ r2, Event.presAccept r2 nf sc ∈ earlier) ∨
        KeyLeaked keyOf earlier (keyOf r)
    | _ => True

/-- S8 `S8_receipt_single_session`: one accepted presentation (spend context and nullifier)
backs at most one RP acceptance. -/
def S8 (log : List (Event R N T)) : Prop := (rpAccKeys log).Nodup

/-- S9 `S9_receipt_bound_to_rp`: an RP accepts only after the Moderator accepted a
presentation for that same RP, unless that RP's key leaked earlier. -/
def S9 {I : Type} (keyOf : R → I) : List (Event R N T) → Prop :=
  AllPrec fun e earlier =>
    match e with
    | .rpAccept r _ sc nf => Event.presAccept r nf sc ∈ earlier ∨
        KeyLeaked keyOf earlier (keyOf r)
    | _ => True

/-- S10 `S10_rp_revocation_enforced`: if an RP revokes a receipt, no Moderator issues an `ok`
update for it, unless the key of some RP of that Moderator leaked. -/
def S10 {I : Type} (keyOf : R → I) (mk : I → M) (log : List (Event R N T)) : Prop :=
  ∀ r r' rc, Event.rpDecides r rc .blocked ∈ log → Event.updateIssued r' rc .ok ∈ log →
    ModLeaked keyOf mk log (mk (keyOf r'))

/-- S10b `S10b_refund_context_integrity`: an update issued from a refund context carries a
state some RP decided for that receipt, earlier, unless the key of some RP of the issuing
Moderator leaked earlier. -/
def S10b {I : Type} (keyOf : R → I) (mk : I → M) : List (Event R N T) → Prop :=
  AllPrec fun e earlier =>
    match e with
    | .updateFromRP r' rc st => (∃ r, Event.rpDecides r rc st ∈ earlier) ∨
        ModLeaked keyOf mk earlier (mk (keyOf r'))
    | _ => True

end MoleGames.Moderation
