import MoleGames.Basic

/-!
# Credential game (VOLE-ACT credentials at the Moderators)

Each Moderator `m` holds its own VOLE-ACT key and issues Credentials as blind MACs on a
Client's blinded request, with a state (`ok`, or `blocked` after a revoke). A presentation
reveals the Credential's nullifier and proves possession of a Credential in the `ok` state,
bound to a presentation context (the spend context). The Moderator accepts it if it verifies
and the nullifier is new at that Moderator.

The drafts leave the PresentationAndUpdate construction and its security as a TODO. We treat
VOLE-ACT as an abstract scheme with two named assumptions, each over all Moderators' keys at
once (as the HMAC assumptions are over all RP keys):

* one-more unforgeability (`actOneMoreAdv`): at a Moderator whose key has not leaked, the
  number of distinct nullifiers with an accepted presentation never exceeds the number of
  Credentials it issued in the `ok` state;
* honest-nullifier unforgeability (`actHonestForgeAdv`): at a Moderator whose key has not
  leaked, no presentation is accepted under an honest Client's nullifier unless that Client's
  request was issued in the `ok` state. The honest Client keeps the Credential key and blinding
  factor; the adversary sees the request and, up front, the nullifier (which a presentation
  reveals anyway).

The adversary may leak any Moderator's credential key (Tamarin `CorruptModerator`), and then
holds it. Neither flag counts a presentation at a Moderator whose key has already leaked, so S4
and S6 carry Tamarin's `CorruptModerator(M)` escape.

S4 (every accepted presentation traces to an `ok` issuance) and the Tamarin helper H2 reduce to
the first assumption, and the per-Credential S6 (a revoked Credential funds no presentation) to
the second.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Credential

/-- Credential state. -/
inductive CState
  | ok
  | blocked
deriving DecidableEq, Repr

/-- Abstract VOLE-ACT, with one key per Moderator. -/
structure ActScheme (M SK Req Resp Ctx Nf Pres : Type) where
  /-- Key generation: one credential key per Moderator. -/
  keygen : ProbComp (M → SK)
  /-- Blind issuance on a request, with a state. -/
  issue : SK → Req → CState → ProbComp Resp
  /-- Presentation verification. -/
  verify : SK → Ctx → Nf → Pres → Bool
  /-- An honest Client's blinded request on a fresh Credential key, with that key's nullifier
  (the key and blinding factor stay with the Client). -/
  honestGen : ProbComp (Req × Nf)

section Spec

variable (M SK Req Resp Ctx Nf Pres : Type)

/-- Queries to the VOLE-ACT oracles, each at a Moderator. -/
inductive AQuery
  | issue (m : M) (req : Req) (st : CState)
  | verify (m : M) (ctx : Ctx) (nf : Nf) (pres : Pres)
  | honestGen (m : M)
  | leak (m : M)

/-- Answers of the VOLE-ACT oracles. -/
inductive AAnswer
  | resp (r : Resp)
  | verdict (b : Bool)
  | honest (req : Req) (nf : Nf)
  | key (sk : SK)

/-- The VOLE-ACT oracle interface. -/
@[reducible] def ActSpec := AQuery M Req Ctx Nf Pres →ₒ AAnswer SK Req Resp Nf

end Spec

/-- State of the VOLE-ACT game. -/
structure AState (M Req Nf : Type) where
  /-- Requests issued in the `ok` state, with the issuing Moderator. -/
  okReqs : List (M × Req)
  /-- Nullifiers with an accepted presentation, with the Moderator. -/
  accepted : List (M × Nf)
  /-- At a Moderator whose key had not leaked, more distinct nullifiers accepted than `ok`
  Credentials issued. -/
  oneMore : Bool
  /-- Honest requests and their nullifiers, with the Moderator they were sent to. -/
  honest : List (M × Req × Nf)
  /-- Moderators whose key leaked. -/
  leaked : List M
  /-- At a Moderator whose key had not leaked, a presentation was accepted under an honest
  Client's nullifier although that Client's request was not issued in the `ok` state (or an
  honest nullifier was already accepted when it was drawn). -/
  honestForged : Bool

/-- Initial state of the VOLE-ACT game. -/
def AState.init {M Req Nf : Type} : AState M Req Nf := ⟨[], [], false, [], [], false⟩

/-- How many entries of `l` belong to Moderator `m`. -/
def countAt {M X : Type} [DecidableEq M] (l : List (M × X)) (m : M) : ℕ :=
  (l.filter fun p => decide (p.1 = m)).length

/-- The entries of `l` that belong to Moderator `m`. -/
def at_ {M X : Type} [DecidableEq M] (l : List (M × X)) (m : M) : List X :=
  (l.filter fun p => decide (p.1 = m)).map Prod.snd

variable {M SK Req Resp Ctx Nf Pres : Type} [DecidableEq M] [DecidableEq Nf] [DecidableEq Req]

/-- VOLE-ACT game state after Moderator `m` issues on `req` in state `st`. -/
def AState.afterIssue (q : AState M Req Nf) (m : M) (req : Req) (st : CState) : AState M Req Nf :=
  { q with okReqs := if st = CState.ok then (m, req) :: q.okReqs else q.okReqs }

/-- VOLE-ACT game state after a presentation under `nf` at Moderator `m` verified as `b`. -/
def AState.afterVerify (q : AState M Req Nf) (m : M) (nf : Nf) (b : Bool) : AState M Req Nf :=
  if b then
    { q with
      accepted := (m, nf) :: q.accepted
      oneMore := q.oneMore || (decide (m ∉ q.leaked) &&
        decide (countAt q.okReqs m < (at_ ((m, nf) :: q.accepted) m).dedup.length))
      honestForged := q.honestForged || (decide (m ∉ q.leaked) &&
        decide (∃ e ∈ q.honest, e.1 = m ∧ e.2.2 = nf ∧ (m, e.2.1) ∉ q.okReqs)) }
  else q

/-- VOLE-ACT game state after an honest Client draws request `e.1` with nullifier `e.2` for
Moderator `m`. -/
def AState.afterHonest (q : AState M Req Nf) (m : M) (e : Req × Nf) : AState M Req Nf :=
  { q with
    honest := (m, e.1, e.2) :: q.honest
    honestForged := q.honestForged || (decide (m ∉ q.leaked) && decide ((m, e.2) ∈ q.accepted)) }

/-- VOLE-ACT game state after Moderator `m`'s key leaks. -/
def AState.afterLeak (q : AState M Req Nf) (m : M) : AState M Req Nf :=
  { q with leaked := m :: q.leaked }

/-- The real VOLE-ACT oracles with the bookkeeping for both flags. -/
def actImpl (sch : ActScheme M SK Req Resp Ctx Nf Pres) (sks : M → SK) :
    QueryImpl (ActSpec M SK Req Resp Ctx Nf Pres) (StateT (AState M Req Nf) ProbComp) := fun q =>
  match q with
  | .issue m req st => do
    let s ← get
    let r ← (sch.issue (sks m) req st : ProbComp Resp)
    set (s.afterIssue m req st)
    return .resp r
  | .verify m ctx nf pres => do
    let s ← get
    let b := sch.verify (sks m) ctx nf pres
    set (s.afterVerify m nf b)
    return .verdict b
  | .honestGen m => do
    let s ← get
    let e ← (sch.honestGen : ProbComp (Req × Nf))
    set (s.afterHonest m e)
    return .honest e.1 e.2
  | .leak m => do
    let s ← get
    set (s.afterLeak m)
    return .key (sks m)

/-- Run a VOLE-ACT adversary. -/
def actExp (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) α) : ProbComp (α × AState M Req Nf) := do
  let sks ← sch.keygen
  (simulateQ (actImpl sch sks) B).run AState.init

/-! ## The protocol game -/

/-- Action facts. -/
inductive Event (M Req Ctx Nf : Type)
  /-- `CredIssued(M, bn, st)`. -/
  | credIssued (m : M) (req : Req) (st : CState)
  /-- `PresAccept(M, R, k, sc)`. -/
  | presAccept (m : M) (ctx : Ctx) (nf : Nf)
  /-- `CredRequested(C, M, k)`: an honest Client sent a request on a key with nullifier `nf`. -/
  | credRequested (m : M) (req : Req) (nf : Nf)
  /-- `CorruptModerator(M)`: the Moderator's credential key leaked. -/
  | corruptModerator (m : M)
deriving DecidableEq

/-- Queries: the adversary has a Moderator issue Credentials in any state (standing for
redemption-issuance and for every update), presents, has an honest Client send a request, and
corrupts Moderators. -/
inductive Query (M Req Ctx Nf Pres : Type)
  | issue (m : M) (req : Req) (st : CState)
  | present (m : M) (ctx : Ctx) (nf : Nf) (pres : Pres)
  | honestRequest (m : M)
  | corruptMod (m : M)

/-- Answers. -/
inductive Answer (SK Req Resp : Type)
  | resp (r : Resp)
  | accepted
  | rejected
  | request (req : Req)
  | key (sk : SK)

/-- The credential adversary's interface. -/
@[reducible] def Spec (M SK Req Resp Ctx Nf Pres : Type) :=
  Query M Req Ctx Nf Pres →ₒ Answer SK Req Resp

/-- State of the Moderators. -/
structure CredState (M Req Ctx Nf : Type) where
  /-- Nullifiers accepted, with the accepting Moderator. -/
  used : List (M × Nf)
  /-- Event log, newest first. -/
  log : List (Event M Req Ctx Nf)

/-- Ask a VOLE-ACT oracle. -/
def aask (q : AQuery M Req Ctx Nf Pres) :
    OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) (AAnswer SK Req Resp Nf) :=
  (ActSpec M SK Req Resp Ctx Nf Pres).query q

/-- `Moderator_Issue` (in any state). -/
def issueImpl (m : M) (req : Req) (st : CState) :
    StateT (CredState M Req Ctx Nf) (OracleComp (ActSpec M SK Req Resp Ctx Nf Pres))
      (Answer SK Req Resp) := do
  let s ← get
  let a ← (aask (.issue m req st) : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) _)
  set { s with log := .credIssued m req st :: s.log }
  match a with
  | .resp r => return .resp r
  | _ => return .rejected

/-- `Moderator_Present`: verify the presentation and check the nullifier is new here. -/
def presentImpl (m : M) (ctx : Ctx) (nf : Nf) (pres : Pres) :
    StateT (CredState M Req Ctx Nf) (OracleComp (ActSpec M SK Req Resp Ctx Nf Pres))
      (Answer SK Req Resp) := do
  let s ← get
  if (m, nf) ∈ s.used then return .rejected
  else do
    let a ← (aask (.verify m ctx nf pres) : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) _)
    match a with
    | .verdict true => do
      set { s with used := (m, nf) :: s.used, log := .presAccept m ctx nf :: s.log }
      return .accepted
    | _ => return .rejected

/-- `Client_Request`: an honest Client sends a request to Moderator `m`. -/
def honestImpl (m : M) :
    StateT (CredState M Req Ctx Nf) (OracleComp (ActSpec M SK Req Resp Ctx Nf Pres))
      (Answer SK Req Resp) := do
  let s ← get
  let a ← (aask (.honestGen m) : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) _)
  match a with
  | .honest req nf => do
    set { s with log := .credRequested m req nf :: s.log }
    return .request req
  | _ => return .rejected

/-- `Moderator_Compromise`: Moderator `m`'s credential key leaks to the adversary. -/
def corruptImpl (m : M) :
    StateT (CredState M Req Ctx Nf) (OracleComp (ActSpec M SK Req Resp Ctx Nf Pres))
      (Answer SK Req Resp) := do
  let s ← get
  let a ← (aask (.leak m) : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) _)
  set { s with log := .corruptModerator m :: s.log }
  match a with
  | .key sk => return .key sk
  | _ => return .rejected

/-- The Moderators. -/
def credImpl :
    QueryImpl (Spec M SK Req Resp Ctx Nf Pres)
      (StateT (CredState M Req Ctx Nf) (OracleComp (ActSpec M SK Req Resp Ctx Nf Pres))) := fun q =>
  match q with
  | .issue m req st => issueImpl m req st
  | .present m ctx nf pres => presentImpl m ctx nf pres
  | .honestRequest m => honestImpl m
  | .corruptMod m => corruptImpl m

/-- The VOLE-ACT adversary that runs the credential game. -/
def reduction (A : OracleComp (Spec M SK Req Resp Ctx Nf Pres) Unit) :
    OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) (Unit × CredState M Req Ctx Nf) :=
  (simulateQ credImpl A).run ⟨[], []⟩

/-- The credential game. -/
def game (sch : ActScheme M SK Req Resp Ctx Nf Pres)
    (A : OracleComp (Spec M SK Req Resp Ctx Nf Pres) Unit) :
    ProbComp ((Unit × CredState M Req Ctx Nf) × AState M Req Nf) :=
  actExp sch (reduction A)

/-- Nullifiers of accepted presentations, with the accepting Moderator. -/
def presNfs (log : List (Event M Req Ctx Nf)) : List (M × Nf) :=
  log.filterMap fun | .presAccept m _ nf => some (m, nf) | _ => none

/-- Requests issued in the `ok` state, with the issuing Moderator. -/
def okList (log : List (Event M Req Ctx Nf)) : List (M × Req) :=
  log.filterMap fun | .credIssued m req .ok => some (m, req) | _ => none

/-- Presentations Moderator `m` accepted. -/
def presCount (log : List (Event M Req Ctx Nf)) (m : M) : ℕ := countAt (presNfs log) m

/-- Credentials Moderator `m` issued in the `ok` state. -/
def okCount (log : List (Event M Req Ctx Nf)) (m : M) : ℕ := countAt (okList log) m

/-- S4 `S4_presentation_traces_to_issuance` (with S6 and H2), counted per Moderator: accepted
presentations never outnumber Credentials issued in the `ok` state, unless that Moderator's key
leaked. -/
def S4 (log : List (Event M Req Ctx Nf)) : Prop :=
  ∀ m, presCount log m ≤ okCount log m ∨ Event.corruptModerator m ∈ log

/-- S6 `S6_revoked_credential_never_accepted`, per Credential: if an honest Client's request
was issued blocked, a presentation under its nullifier is accepted only if a request on the
same key was also issued `ok`. We prove the stronger form without the "issued blocked"
premise: an honest Client's nullifier is only ever accepted if its request was issued `ok`,
unless that Moderator's key leaked. -/
def S6 (log : List (Event M Req Ctx Nf)) : Prop :=
  ∀ m req nf ctx, Event.credRequested m req nf ∈ log → Event.presAccept m ctx nf ∈ log →
    Event.credIssued m req .ok ∈ log ∨ Event.corruptModerator m ∈ log

end MoleGames.Credential
