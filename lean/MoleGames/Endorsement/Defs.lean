import MoleGames.Basic

/-!
# Endorsement game (draft-authors-mole-anchor-protocol and the Moderator's redeem-issue)

An Anchor endorses Clients with VOLE-IHAT; a Client redeems an endorsement at a Moderator with a
proof that reveals a nullifier for the Moderator's redemption context
`ctx_red = H("MOLE-VOLE-IHAT-ctx_red-v1" ‖ moderator_origin)` and binds the issuance request
through `challenge_digest = H("MOLE-Redemption-Issuance-v1" ‖ moderator_origin ‖ request)`.
The Moderator accepts a redemption if the proof verifies and the nullifier is new for it.

The drafts do not give a security proof for VOLE-IHAT (its security considerations are a TODO).
We treat it as an abstract scheme with two named assumptions, both games over the oracle
interface `IhatSpec`:

* one-more unforgeability with bounded multishow (`ihatOneMoreAdv`): no redemption context sees
  more than `L` distinct accepted nullifiers per endorsement issued;
* non-malleability (`ihatMalleateAdv`): no accepted statement carries an honest Client's
  nullifier unless that Client proved exactly that statement.

The protocol game runs the Anchor, honest Clients and Moderators over these oracles. S1 and S2
reduce to the first assumption; S3a and S3b to the second, with `challenge_digest` injective
(collision resistance of `H`, an explicit hypothesis).
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Endorsement

/-- Abstract VOLE-IHAT. `L` is `presentation_limit`. -/
structure IhatScheme (SK PK CK Cm Sig Ctx Dig Nf Prf : Type) where
  /-- Anchor key generation. -/
  keygen : ProbComp (SK × PK)
  /-- The Anchor endorses a commitment the adversary chose. -/
  grant : SK → Cm → ProbComp Sig
  /-- An honest Client gets an endorsement; `CK` is its hidden key material. -/
  enroll : SK → ProbComp CK
  /-- An honest Client's redemption proof for a context and digest, at a show index. -/
  prove : CK → Ctx → Dig → ℕ → ProbComp (Nf × Prf)
  /-- Redemption proof verification with the Anchor's public key. -/
  verify : PK → Ctx → Nf → Dig → Prf → Bool

section Spec

variable (Cm Sig Ctx Dig Nf Prf : Type)

/-- Queries to the VOLE-IHAT oracles. -/
inductive IQuery
  | grant (c : Cm)
  | enroll
  | prove (j : ℕ) (ctx : Ctx) (dig : Dig)
  | verify (ctx : Ctx) (nf : Nf) (dig : Dig) (prf : Prf)

/-- Answers of the VOLE-IHAT oracles. -/
inductive IAnswer
  | sig (s : Sig)
  | enrolled (j : ℕ)
  | proof (nf : Nf) (prf : Prf)
  | noProof
  | verdict (b : Bool)

/-- The VOLE-IHAT oracle interface. -/
@[reducible] def IhatSpec := IQuery Cm Ctx Dig Nf Prf →ₒ IAnswer Sig Nf Prf

end Spec

/-- State of the VOLE-IHAT assumption games. -/
structure IState (CK Ctx Dig Nf : Type) where
  /-- Honest Clients' key material, by Client number. -/
  clients : List CK
  /-- Shows so far, by Client and context. -/
  shows : List (ℕ × Ctx)
  /-- Endorsements issued (adversarial grants and honest enrolments). -/
  grants : ℕ
  /-- Statements honest Clients proved. -/
  honest : List (Ctx × Nf × Dig)
  /-- Accepted statements `(context, nullifier, digest)`. -/
  accepted : List (Ctx × Nf × Dig)
  /-- Some context saw more than `L` accepted nullifiers per endorsement. -/
  oneMore : Bool
  /-- An accepted statement carried an honest nullifier that no honest Client proved for that
  statement, or an honest Client's new nullifier was already accepted or already used by an
  honest Client for another statement. -/
  malleated : Bool

/-- Initial state. -/
def IState.init {CK Ctx Dig Nf : Type} : IState CK Ctx Dig Nf :=
  ⟨[], [], 0, [], [], false, false⟩

/-- Distinct nullifiers accepted under a context. -/
def acceptedAt {Ctx Nf Dig : Type} [DecidableEq Ctx] [DecidableEq Nf]
    (acc : List (Ctx × Nf × Dig)) (ctx : Ctx) : List Nf :=
  ((acc.filter fun p => decide (p.1 = ctx)).map fun p => p.2.1).dedup

variable {SK PK CK Cm Sig Ctx Dig Nf Prf : Type}
  [DecidableEq Ctx] [DecidableEq Dig] [DecidableEq Nf]

/-- The real VOLE-IHAT oracles, with the bookkeeping of the two assumption games. -/
def ihatImpl (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf) (sk : SK) (pk : PK) :
    QueryImpl (IhatSpec Cm Sig Ctx Dig Nf Prf) (StateT (IState CK Ctx Dig Nf) ProbComp) :=
  fun q => match q with
  | .grant c => do
    let st ← get
    let s ← (sch.grant sk c : ProbComp Sig)
    set { st with grants := st.grants + 1 }
    return .sig s
  | .enroll => do
    let st ← get
    let ck ← (sch.enroll sk : ProbComp CK)
    set { st with clients := st.clients ++ [ck], grants := st.grants + 1 }
    return .enrolled st.clients.length
  | .prove j ctx dig => do
    let st ← get
    match st.clients[j]? with
    | some ck =>
      if st.shows.count (j, ctx) < L then do
        let p ← (sch.prove ck ctx dig (st.shows.count (j, ctx)) : ProbComp (Nf × Prf))
        set { st with
          shows := (j, ctx) :: st.shows
          honest := (ctx, p.1, dig) :: st.honest
          malleated := st.malleated ||
            decide ((∃ h ∈ st.honest, h.2.1 = p.1 ∧ h ≠ (ctx, p.1, dig)) ∨
              ∃ a ∈ st.accepted, a.2.1 = p.1) }
        return .proof p.1 p.2
      else return .noProof
    | none => return .noProof
  | .verify ctx nf dig prf => do
    let st ← get
    let b := sch.verify pk ctx nf dig prf
    if b then do
      let acc := (ctx, nf, dig) :: st.accepted
      set { st with
        accepted := acc
        oneMore := st.oneMore || decide (L * st.grants < (acceptedAt acc ctx).length)
        malleated := st.malleated ||
          decide ((∃ h ∈ st.honest, h.2.1 = nf) ∧ (ctx, nf, dig) ∉ st.honest) }
      return .verdict true
    else return .verdict false

/-- Run a VOLE-IHAT adversary. -/
def ihatExp (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf) {α : Type}
    (B : OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) α) :
    ProbComp (α × IState CK Ctx Dig Nf) := do
  let kp ← sch.keygen
  (simulateQ (ihatImpl L sch kp.1 kp.2) B).run IState.init

/-! ## The protocol game -/


/-- Action facts of the endorsement part of the Tamarin model. -/
inductive Event (Mod Breq Nf : Type)
  /-- `AnchorSigned(A, t)`, for an adversarial commitment or an honest Client. -/
  | anchorSigned
  /-- `ClientRedeem(C, M, nf, breq)`. -/
  | clientRedeem (j : ℕ) (m : Mod) (nf : Nf) (breq : Breq)
  /-- `RedeemAccept(M, nf, breq)`. -/
  | redeemAccept (m : Mod) (nf : Nf) (breq : Breq)
deriving DecidableEq

/-- Queries of the endorsement adversary. -/
inductive Query (Mod Breq Cm Nf Prf : Type)
  | grant (c : Cm)
  | enroll
  | clientRedeem (j : ℕ) (m : Mod) (breq : Breq)
  | redeem (m : Mod) (nf : Nf) (prf : Prf) (breq : Breq)

/-- Answers to the endorsement adversary. -/
inductive Answer (Sig Nf Prf : Type)
  | sig (s : Sig)
  | enrolled (j : ℕ)
  | redemption (nf : Nf) (prf : Prf)
  | accepted
  | rejected

/-- The endorsement adversary's interface. -/
@[reducible] def Spec (Mod Breq Cm Sig Nf Prf : Type) := Query Mod Breq Cm Nf Prf →ₒ Answer Sig Nf Prf

/-- State of the honest parties. -/
structure EState (Mod Breq Nf : Type) where
  /-- Nullifiers each Moderator has accepted. -/
  used : List (Mod × Nf)
  /-- Event log, newest first. -/
  log : List (Event Mod Breq Nf)

variable {Mod Breq : Type}
variable [DecidableEq Mod] [DecidableEq Breq]

/-- The honest parties' monad. -/
abbrev EM (Mod Breq Cm Sig Ctx Dig Nf Prf : Type) :=
  StateT (EState Mod Breq Nf) (OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf))

/-- Ask a VOLE-IHAT oracle. -/
def iask (q : IQuery Cm Ctx Dig Nf Prf) : OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) (IAnswer Sig Nf Prf) :=
  (IhatSpec Cm Sig Ctx Dig Nf Prf).query q

/-- The Anchor, honest Clients and Moderators. `ctxRed m` and `digest m breq` are the draft's
hash derivations. -/
def endImpl (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig) :
    QueryImpl (Spec Mod Breq Cm Sig Nf Prf) (EM Mod Breq Cm Sig Ctx Dig Nf Prf) := fun q =>
  match q with
  | .grant c => do
    let s ← get
    let a ← (iask (Sig := Sig) (.grant c) : OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) _)
    set { s with log := .anchorSigned :: s.log }
    match a with
    | .sig x => return .sig x
    | _ => return .rejected
  | .enroll => do
    let s ← get
    let a ← (iask (Sig := Sig) (.enroll) : OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) _)
    set { s with log := .anchorSigned :: s.log }
    match a with
    | .enrolled j => return .enrolled j
    | _ => return .rejected
  | .clientRedeem j m breq => do
    let s ← get
    let a ← (iask (Sig := Sig) (.prove j (ctxRed m) (digest m breq)) :
      OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) _)
    match a with
    | .proof nf prf => do
      set { s with log := .clientRedeem j m nf breq :: s.log }
      return .redemption nf prf
    | _ => return .rejected
  | .redeem m nf prf breq => do
    let s ← get
    if (m, nf) ∈ s.used then return .rejected
    else do
      let a ← (iask (Sig := Sig) (.verify (ctxRed m) nf (digest m breq) prf) :
        OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) _)
      match a with
      | .verdict true => do
        set { s with used := (m, nf) :: s.used, log := .redeemAccept m nf breq :: s.log }
        return .accepted
      | _ => return .rejected

/-- The IHAT adversary that runs the endorsement game. -/
def reduction (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)
    (A : OracleComp (Spec Mod Breq Cm Sig Nf Prf) Unit) :
    OracleComp (IhatSpec Cm Sig Ctx Dig Nf Prf) (Unit × EState Mod Breq Nf) :=
  (simulateQ (endImpl ctxRed digest) A).run ⟨[], []⟩

/-- The endorsement game. -/
def game (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf)
    (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)
    (A : OracleComp (Spec Mod Breq Cm Sig Nf Prf) Unit) :
    ProbComp ((Unit × EState Mod Breq Nf) × IState CK Ctx Dig Nf) :=
  ihatExp L sch (reduction ctxRed digest A)

/-- Number of endorsements the Anchor issued. -/
def grantCount (log : List (Event Mod Breq Nf)) : ℕ := log.count .anchorSigned

/-- Nullifiers Moderator `m` accepted. -/
def acceptsAt (log : List (Event Mod Breq Nf)) (m : Mod) : List Nf :=
  log.filterMap fun
    | .redeemAccept m' nf _ => if m' = m then some nf else none
    | _ => none

/-- S1 `S1_redemption_traces_to_grant` and S2 `S2_at_most_limit_per_moderator`, counted:
each Moderator accepts at most `L` redemptions per endorsement the Anchor issued (none
without an endorsement). -/
def S1S2 (L : ℕ) (log : List (Event Mod Breq Nf)) : Prop :=
  ∀ m, (acceptsAt log m).length ≤ L * grantCount log

/-- S3a `S3a_redemption_bound_to_issuance_request` and S3b `S3b_redemption_bound_to_moderator`:
an accepted redemption carrying an honest Client's nullifier is for the Moderator and the
issuance request that Client redeemed for. -/
def S3 (log : List (Event Mod Breq Nf)) : Prop :=
  ∀ j m m2 nf breq breq2, Event.clientRedeem j m nf breq ∈ log →
    Event.redeemAccept m2 nf breq2 ∈ log → m2 = m ∧ breq2 = breq

end MoleGames.Endorsement
