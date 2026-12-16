import MoleGames.Basic

/-!
# Credential game (VOLE-ACT credentials at the Moderator)

The Moderator issues Credentials as blind MACs on a Client's blinded request, with a state
(`ok`, or `blocked` after a revoke). A presentation reveals the Credential's nullifier and
proves possession of a Credential in the `ok` state, bound to a presentation context (the
spend context). The Moderator accepts it if it verifies and the nullifier is new.

The drafts leave the PresentationAndUpdate construction and its security as a TODO. We treat
VOLE-ACT as an abstract scheme with two named assumptions:

* one-more unforgeability (`actOneMoreAdv`): the number of distinct nullifiers with an
  accepted presentation never exceeds the number of Credentials issued in the `ok` state;
* honest-nullifier unforgeability (`actHonestForgeAdv`): no presentation is accepted under an
  honest Client's nullifier unless that Client's request was issued in the `ok` state. The
  honest Client keeps the Credential key and blinding factor; the adversary sees the request
  and, up front, the nullifier (which a presentation reveals anyway).

S4 (every accepted presentation traces to an `ok` issuance) and the Tamarin helper H2 reduce to
the first, and the per-Credential S6 (a revoked Credential funds no presentation) to the
second.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Credential

/-- Credential state. -/
inductive CState
  | ok
  | blocked
deriving DecidableEq, Repr

/-- Abstract VOLE-ACT. -/
structure ActScheme (SK Req Resp Ctx Nf Pres : Type) where
  /-- Moderator key generation. -/
  keygen : ProbComp SK
  /-- Blind issuance on a request, with a state. -/
  issue : SK → Req → CState → ProbComp Resp
  /-- Presentation verification. -/
  verify : SK → Ctx → Nf → Pres → Bool
  /-- An honest Client's blinded request on a fresh Credential key, with that key's nullifier
  (the key and blinding factor stay with the Client). -/
  honestGen : ProbComp (Req × Nf)

section Spec

variable (Req Resp Ctx Nf Pres : Type)

/-- Queries to the VOLE-ACT oracles. -/
inductive AQuery
  | issue (req : Req) (st : CState)
  | verify (ctx : Ctx) (nf : Nf) (pres : Pres)
  | honestGen

/-- Answers of the VOLE-ACT oracles. -/
inductive AAnswer
  | resp (r : Resp)
  | verdict (b : Bool)
  | honest (req : Req) (nf : Nf)

/-- The VOLE-ACT oracle interface. -/
@[reducible] def ActSpec := AQuery Req Ctx Nf Pres →ₒ AAnswer Req Resp Nf

end Spec

/-- State of the VOLE-ACT game. -/
structure AState (Req Nf : Type) where
  /-- Credentials issued in the `ok` state. -/
  okIssued : ℕ
  /-- Nullifiers with an accepted presentation. -/
  accepted : List Nf
  /-- More distinct nullifiers accepted than `ok` Credentials issued. -/
  oneMore : Bool
  /-- Honest requests and their nullifiers. -/
  honest : List (Req × Nf)
  /-- Requests issued in the `ok` state. -/
  okReqs : List Req
  /-- A presentation was accepted under an honest Client's nullifier although that Client's
  request was not issued in the `ok` state (or an honest nullifier was already accepted when
  it was drawn). -/
  honestForged : Bool

variable {SK Req Resp Ctx Nf Pres : Type} [DecidableEq Nf] [DecidableEq Req]

/-- The real VOLE-ACT oracles with the one-more bookkeeping. -/
def actImpl (sch : ActScheme SK Req Resp Ctx Nf Pres) (sk : SK) :
    QueryImpl (ActSpec Req Resp Ctx Nf Pres) (StateT (AState Req Nf) ProbComp) := fun q =>
  match q with
  | .issue req st => do
    let s ← get
    let r ← (sch.issue sk req st : ProbComp Resp)
    set { s with
      okIssued := if st = CState.ok then s.okIssued + 1 else s.okIssued
      okReqs := if st = CState.ok then req :: s.okReqs else s.okReqs }
    return .resp r
  | .verify ctx nf pres => do
    let s ← get
    if sch.verify sk ctx nf pres then do
      let acc := nf :: s.accepted
      set { s with
        accepted := acc
        oneMore := s.oneMore || decide (s.okIssued < acc.dedup.length)
        honestForged := s.honestForged ||
          decide (∃ e ∈ s.honest, e.2 = nf ∧ e.1 ∉ s.okReqs) }
      return .verdict true
    else return .verdict false
  | .honestGen => do
    let s ← get
    let e ← (sch.honestGen : ProbComp (Req × Nf))
    set { s with
      honest := e :: s.honest
      honestForged := s.honestForged || decide (e.2 ∈ s.accepted) }
    return .honest e.1 e.2

/-- Run a VOLE-ACT adversary. -/
def actExp (sch : ActScheme SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec Req Resp Ctx Nf Pres) α) : ProbComp (α × AState Req Nf) := do
  let sk ← sch.keygen
  (simulateQ (actImpl sch sk) B).run ⟨0, [], false, [], [], false⟩

/-! ## The protocol game -/

/-- Action facts. -/
inductive Event (Req Ctx Nf : Type)
  /-- `CredIssued(M, bn, st)`. -/
  | credIssued (req : Req) (st : CState)
  /-- `PresAccept(M, R, k, sc)`. -/
  | presAccept (ctx : Ctx) (nf : Nf)
  /-- `CredRequested(C, M, k)`: an honest Client sent a request on a key with nullifier `nf`. -/
  | credRequested (req : Req) (nf : Nf)
deriving DecidableEq

/-- Queries: the adversary has the Moderator issue Credentials in any state (standing for
redemption-issuance and for every update), presents, and has an honest Client send a
request. -/
inductive Query (Req Ctx Nf Pres : Type)
  | issue (req : Req) (st : CState)
  | present (ctx : Ctx) (nf : Nf) (pres : Pres)
  | honestRequest

/-- Answers. -/
inductive Answer (Req Resp : Type)
  | resp (r : Resp)
  | accepted
  | rejected
  | request (req : Req)

/-- The credential adversary's interface. -/
@[reducible] def Spec (Req Resp Ctx Nf Pres : Type) :=
  Query Req Ctx Nf Pres →ₒ Answer Req Resp

/-- State of the Moderator. -/
structure CredState (Req Ctx Nf : Type) where
  /-- Nullifiers accepted. -/
  used : List Nf
  /-- Event log, newest first. -/
  log : List (Event Req Ctx Nf)

/-- Ask a VOLE-ACT oracle. -/
def aask (q : AQuery Req Ctx Nf Pres) :
    OracleComp (ActSpec Req Resp Ctx Nf Pres) (AAnswer Req Resp Nf) :=
  (ActSpec Req Resp Ctx Nf Pres).query q

/-- The Moderator. -/
def credImpl :
    QueryImpl (Spec Req Resp Ctx Nf Pres)
      (StateT (CredState Req Ctx Nf) (OracleComp (ActSpec Req Resp Ctx Nf Pres))) := fun q =>
  match q with
  | .issue req st => do
    let s ← get
    let a ← (aask (.issue req st) : OracleComp (ActSpec Req Resp Ctx Nf Pres) _)
    set { s with log := .credIssued req st :: s.log }
    match a with
    | .resp r => return .resp r
    | _ => return .rejected
  | .present ctx nf pres => do
    let s ← get
    if nf ∈ s.used then return .rejected
    else do
      let a ← (aask (Resp := Resp) (.verify ctx nf pres) :
        OracleComp (ActSpec Req Resp Ctx Nf Pres) _)
      match a with
      | .verdict true => do
        set { s with used := nf :: s.used, log := .presAccept ctx nf :: s.log }
        return .accepted
      | _ => return .rejected
  | .honestRequest => do
    let s ← get
    let a ← (aask (Resp := Resp) (Ctx := Ctx) (Pres := Pres) .honestGen :
      OracleComp (ActSpec Req Resp Ctx Nf Pres) _)
    match a with
    | .honest req nf => do
      set { s with log := .credRequested req nf :: s.log }
      return .request req
    | _ => return .rejected

/-- The VOLE-ACT adversary that runs the credential game. -/
def reduction (A : OracleComp (Spec Req Resp Ctx Nf Pres) Unit) :
    OracleComp (ActSpec Req Resp Ctx Nf Pres) (Unit × CredState Req Ctx Nf) :=
  (simulateQ credImpl A).run ⟨[], []⟩

/-- The credential game. -/
def game (sch : ActScheme SK Req Resp Ctx Nf Pres) (A : OracleComp (Spec Req Resp Ctx Nf Pres) Unit) :
    ProbComp ((Unit × CredState Req Ctx Nf) × AState Req Nf) :=
  actExp sch (reduction A)

/-- Nullifiers of accepted presentations. -/
def presNfs (log : List (Event Req Ctx Nf)) : List Nf :=
  log.filterMap fun | .presAccept _ nf => some nf | _ => none

/-- Accepted presentations. -/
def presCount (log : List (Event Req Ctx Nf)) : ℕ := (presNfs log).length

/-- Credentials issued in the `ok` state. -/
def okCount (log : List (Event Req Ctx Nf)) : ℕ :=
  (log.filter fun | .credIssued _ .ok => true | _ => false).length

/-- S4 `S4_presentation_traces_to_issuance` (with S6 and H2), counted: accepted
presentations never outnumber Credentials issued in the `ok` state. -/
def S4 (log : List (Event Req Ctx Nf)) : Prop := presCount log ≤ okCount log

/-- S6 `S6_revoked_credential_never_accepted`, per Credential: if an honest Client's request
was issued blocked, a presentation under its nullifier is accepted only if a request on the
same key was also issued `ok`. We prove the stronger form without the "issued blocked"
premise: an honest Client's nullifier is only ever accepted if its request was issued `ok`. -/
def S6 (log : List (Event Req Ctx Nf)) : Prop :=
  ∀ req nf ctx, Event.credRequested req nf ∈ log → Event.presAccept ctx nf ∈ log →
    Event.credIssued req .ok ∈ log

end MoleGames.Credential
