import MoleGames.Privacy.Endorsement

/-!
# Credential privacy: P_CRED

The adversary is the Moderator (and every RP). Honest Clients get Credentials from it, present
them, and get each replacement Credential through the update chain. The challenge: two Clients
holding Credentials under the same configured Moderator key present under an adversarial
spend challenge, and the adversary sees the two presentations (nullifier, proof and
replacement request) in an order that depends on a hidden bit `b`.

The adversary chooses the whole history before the challenge, so this covers both Tamarin
directions of `P_CRED`:

* issuance to presentation: the challenge Credentials came from issuances the adversary
  answered for named Clients;
* presentation to presentation: those issuances answered the replacement requests of earlier
  presentations by the same named Clients.

After the challenge the two Clients retire (their replacement requests are dropped). With the
retirement left out, the Moderator could answer one replacement request well and the other
badly and then watch which named Client can still present. That selective-failure tagging is
inherent to any update chain whose updates the Moderator answers per session; it needs a way
to see who lost their Credential (for example an RP that knows the account), and the draft
gives the Client no way to stop it, only to notice it. The Tamarin `P_CRED` run doesn't cover
it either.

The Client's check that its Credential is under the Moderator's configured key (`finOk`)
matters here: the challenge requires both Credentials under the same configured key. A
Client that skips the check (Tamarin `NO_KEY_CHECK`) can hold a Credential under a key only
it was given, so its presentation names it.

## Assumption

`actSimAdv`: the ACT scheme is simulatable. Real Clients (with Credential keys and blinding
factors) are indistinguishable from ideal ones in which an issuance request is simulated, the
check of an issuance response is the public check of its proof, and a presentation is a fresh
nullifier, a proof simulated from the configured key and the spend context, and a simulated
replacement request. This bundles the hiding of the blinded request, the zero-knowledge of
the issuance and presentation proofs, and the freshness of the per-Credential nullifier.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Privacy.Credential

/-- Abstract ACT with its simulator. `Sec` is the Client's secret for a pending request
(Credential key and blinding factor). -/
structure ActPrivScheme (MPK Req Sec Resp Cred Ctx Nf Prf : Type) where
  /-- A fresh issuance request and its secret. -/
  clientGen : ProbComp (Sec × Req)
  /-- The Client's public check of an issuance response: its proof is under the configured
  key and the state is ok. -/
  finOk : MPK → Req → Resp → Bool
  /-- Unblinding. -/
  unblind : Sec → Req → Resp → Cred
  /-- A presentation: nullifier, proof, and the replacement request with its secret. -/
  present : MPK → Cred → Ctx → ProbComp (Nf × Prf × Sec × Req)
  /-- Simulated issuance request. -/
  simReq : ProbComp Req
  /-- Simulated presentation from the configured key and context. -/
  simPresent : MPK → Ctx → ProbComp (Nf × Prf × Req)

section Spec

variable (MPK Req Sec Resp Cred Ctx Nf Prf : Type)

/-- Queries to the honest Clients' ACT oracles. -/
inductive OQ
  | gen
  | fin (j : ℕ) (mpk : MPK) (resp : Resp)
  | status (j : ℕ)
  | present (j : ℕ) (ctx : Ctx)
  | retire (j : ℕ)

/-- Answers. -/
inductive OA
  | client (j : ℕ) (req : Req)
  | ok (b : Bool)
  | status (k : Option MPK)
  | pres (p : Option (Nf × Prf × Req))

@[reducible] def OSpec := OQ MPK Resp Ctx →ₒ OA MPK Req Nf Prf

/-- A real Client: absent (never created or retired), waiting on an issuance response, or
holding a Credential under a configured key. -/
inductive RCl
  | absent
  | pending (sec : Sec) (req : Req)
  | holds (mpk : MPK) (c : Cred)

/-- An ideal Client: no secrets. -/
inductive ICl
  | absent
  | pending (req : Req)
  | holds (mpk : MPK)

end Spec

variable {MPK Req Sec Resp Cred Ctx Nf Prf : Type}

/-- Real Clients: a count and each Client's state. -/
structure RState (MPK Req Sec Cred : Type) where
  n : ℕ
  cl : ℕ → RCl MPK Req Sec Cred

/-- Ideal Clients. -/
structure IState (MPK Req : Type) where
  n : ℕ
  cl : ℕ → ICl MPK Req

def RState.init : RState MPK Req Sec Cred := ⟨0, fun _ => .absent⟩
def IState.init : IState MPK Req := ⟨0, fun _ => .absent⟩

def RCl.key : RCl MPK Req Sec Cred → Option MPK
  | .holds k _ => some k
  | _ => none

def ICl.key : ICl MPK Req → Option MPK
  | .holds k => some k
  | _ => none

/-- Honest Clients with real secrets. -/
def realImpl (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf) :
    QueryImpl (OSpec MPK Req Resp Ctx Nf Prf) (StateT (RState MPK Req Sec Cred) ProbComp) :=
  fun q => match q with
  | .gen => do
    let s ← get
    let c ← (sch.clientGen : ProbComp (Sec × Req))
    set ({ n := s.n + 1, cl := Function.update s.cl s.n (.pending c.1 c.2) } :
      RState MPK Req Sec Cred)
    return .client s.n c.2
  | .fin j mpk resp => do
    let s ← get
    match s.cl j with
    | .pending sec req =>
      if sch.finOk mpk req resp then do
        set { s with cl := Function.update s.cl j (.holds mpk (sch.unblind sec req resp)) }
        return .ok true
      else return .ok false
    | _ => return .ok false
  | .status j => do
    let s ← get
    return .status (s.cl j).key
  | .present j ctx => do
    let s ← get
    match s.cl j with
    | .holds mpk c => do
      let p ← (sch.present mpk c ctx : ProbComp (Nf × Prf × Sec × Req))
      set { s with cl := Function.update s.cl j (.pending p.2.2.1 p.2.2.2) }
      return .pres (some (p.1, p.2.1, p.2.2.2))
    | _ => return .pres none
  | .retire j => do
    let s ← get
    set { s with cl := Function.update s.cl j .absent }
    return .ok true

/-- Ideal Clients. -/
def idealImpl (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf) :
    QueryImpl (OSpec MPK Req Resp Ctx Nf Prf) (StateT (IState MPK Req) ProbComp) :=
  fun q => match q with
  | .gen => do
    let s ← get
    let r ← (sch.simReq : ProbComp Req)
    set ({ n := s.n + 1, cl := Function.update s.cl s.n (.pending r) } : IState MPK Req)
    return .client s.n r
  | .fin j mpk resp => do
    let s ← get
    match s.cl j with
    | .pending req =>
      if sch.finOk mpk req resp then do
        set { s with cl := Function.update s.cl j (.holds mpk) }
        return .ok true
      else return .ok false
    | _ => return .ok false
  | .status j => do
    let s ← get
    return .status (s.cl j).key
  | .present j ctx => do
    let s ← get
    match (s.cl j).key with
    | some mpk => do
      let p ← (sch.simPresent mpk ctx : ProbComp (Nf × Prf × Req))
      set { s with cl := Function.update s.cl j (.pending p.2.2) }
      return .pres (some p)
    | none => return .pres none
  | .retire j => do
    let s ← get
    set { s with cl := Function.update s.cl j .absent }
    return .ok true

def realExp (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf) {α : Type}
    (B : OracleComp (OSpec MPK Req Resp Ctx Nf Prf) α) :
    ProbComp (α × RState MPK Req Sec Cred) :=
  (simulateQ (realImpl sch) B).run RState.init

def idealExp (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf) {α : Type}
    (B : OracleComp (OSpec MPK Req Resp Ctx Nf Prf) α) : ProbComp (α × IState MPK Req) :=
  (simulateQ (idealImpl sch) B).run IState.init

/-- ACT simulatability advantage of a distinguisher `B` (named assumption). -/
noncomputable def actSimAdv (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf)
    (B : OracleComp (OSpec MPK Req Resp Ctx Nf Prf) Bool) : ℝ :=
  |(Pr{let z ← realExp sch B}[z.1 = true]).toReal -
    (Pr{let z ← idealExp sch B}[z.1 = true]).toReal|

/-! ## The protocol privacy game -/

section Game

variable (MPK Req Resp Ctx Nf Prf : Type)

/-- The Moderator's queries: start a Client (its first issuance request), answer a pending
issuance request, have a Client present under a spend context, or ask for the challenge. -/
inductive Query
  | newClient
  | answer (j : ℕ) (mpk : MPK) (resp : Resp)
  | present (j : ℕ) (ctx : Ctx)
  | challenge (j0 j1 : ℕ) (ctx : Ctx)

inductive Answer
  | client (j : ℕ) (req : Req)
  | ok (b : Bool)
  | pres (p : Option (Nf × Prf × Req))
  | pair (p1 p2 : Option (Nf × Prf × Req))
  | rejected

@[reducible] def Spec := Query MPK Resp Ctx →ₒ Answer Req Nf Prf

end Game

def oq (q : OQ MPK Resp Ctx) : OracleComp (OSpec MPK Req Resp Ctx Nf Prf) (OA MPK Req Nf Prf) :=
  (OSpec MPK Req Resp Ctx Nf Prf).query q

/-- Honest Clients in world `b`. -/
def privImpl [DecidableEq MPK] (b : Bool) :
    QueryImpl (Spec MPK Req Resp Ctx Nf Prf) (OracleComp (OSpec MPK Req Resp Ctx Nf Prf)) :=
  fun q => match q with
  | .newClient => do
    let a ← oq (Req := Req) (Nf := Nf) (Prf := Prf) .gen
    match a with
    | .client j r => return .client j r
    | _ => return .rejected
  | .answer j mpk resp => do
    let a ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (.fin j mpk resp)
    match a with
    | .ok r => return .ok r
    | _ => return .rejected
  | .present j ctx => do
    let a ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp) (.present j ctx)
    match a with
    | .pres p => return .pres p
    | _ => return .rejected
  | .challenge j0 j1 ctx =>
    if j0 = j1 then return .rejected
    else do
      let a0 ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (Resp := Resp) (Ctx := Ctx) (.status j0)
      let a1 ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (Resp := Resp) (Ctx := Ctx) (.status j1)
      match a0, a1 with
      | .status (some k0), .status (some k1) =>
        if k0 = k1 then do
          let o1 ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp)
            (.present (if b then j1 else j0) ctx)
          let o2 ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp)
            (.present (if b then j0 else j1) ctx)
          let _ ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp)
            (Ctx := Ctx) (.retire j0)
          let _ ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp)
            (Ctx := Ctx) (.retire j1)
          match o1, o2 with
          | .pres p1, .pres p2 => return .pair p1 p2
          | _, _ => return .rejected
        else return .rejected
      | _, _ => return .rejected

/-! ## The ideal world does not depend on `b` -/

section Indep

variable (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf)

theorem run_status_ideal (s : IState MPK Req) (j : ℕ) :
    (simulateQ (idealImpl sch)
      (oq (Req := Req) (Nf := Nf) (Prf := Prf) (Resp := Resp) (Ctx := Ctx) (.status j))).run s =
      pure (.status (s.cl j).key, s) := by
  simp [oq, idealImpl]

theorem run_present_ideal (s : IState MPK Req) (j : ℕ) (ctx : Ctx) {mpk : MPK}
    (h : (s.cl j).key = some mpk) :
    (simulateQ (idealImpl sch)
      (oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp) (.present j ctx))).run s =
      (fun p => (OA.pres (MPK := MPK) (some p), { s with cl := Function.update s.cl j (.pending p.2.2) })) <$>
        sch.simPresent mpk ctx := by
  simp [oq, idealImpl, h]

theorem run_retire_ideal (s : IState MPK Req) (j : ℕ) :
    (simulateQ (idealImpl sch)
      (oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp) (Ctx := Ctx)
        (.retire j))).run s =
      pure (.ok true, { s with cl := Function.update s.cl j .absent }) := by
  simp [oq, idealImpl]

theorem upd4 {β : Type} (f : ℕ → β) {j0 j1 : ℕ} (h : j0 ≠ j1) (x y a : β) :
    Function.update (Function.update (Function.update (Function.update f j0 x) j1 y) j0 a) j1 a =
      Function.update (Function.update (Function.update (Function.update f j1 x) j0 y) j0 a) j1 a := by
  funext k
  by_cases h1 : k = j1
  · subst h1; simp
  by_cases h0 : k = j0
  · subst h0; simp [h1]
  simp [Function.update_of_ne h0, Function.update_of_ne h1]

theorem ideal_compose_indep [DecidableEq MPK] :
    (idealImpl sch ∘ₛ privImpl (MPK := MPK) (Req := Req) (Resp := Resp) (Ctx := Ctx) (Nf := Nf)
      (Prf := Prf) false) =
      (idealImpl sch ∘ₛ privImpl true) := by
  funext q
  cases q with
  | newClient => rfl
  | answer => rfl
  | present => rfl
  | challenge j0 j1 ctx =>
    simp only [QueryImpl.apply_compose, privImpl]
    by_cases hj : j0 = j1
    · simp only [hj, ↓reduceIte]
    simp only [hj, ↓reduceIte, Bool.false_eq_true]
    apply StateT.ext
    intro s
    simp only [simulateQ_bind, StateT.run_bind, run_status_ideal, pure_bind]
    rcases h0 : (s.cl j0).key with _ | k0
    · rfl
    rcases h1 : (s.cl j1).key with _ | k1
    · rfl
    by_cases hc : k0 = k1
    swap
    · simp only [hc, ↓reduceIte]
    subst hc
    have h1' : ∀ r : Req, (Function.update s.cl j0 (ICl.pending r) j1).key = some k0 := by
      intro r; rw [Function.update_of_ne (Ne.symm hj), h1]
    have h0' : ∀ r : Req, (Function.update s.cl j1 (ICl.pending r) j0).key = some k0 := by
      intro r; rw [Function.update_of_ne hj, h0]
    simp only [↓reduceIte, simulateQ_bind, StateT.run_bind,
      run_present_ideal sch s _ _ h0, run_present_ideal sch s _ _ h1, bind_map_left]
    refine bind_congr fun a => ?_
    have e1 := run_present_ideal sch { s with cl := Function.update s.cl j0 (ICl.pending a.2.2) }
      j1 ctx (h1' a.2.2)
    have e0 := run_present_ideal sch { s with cl := Function.update s.cl j1 (ICl.pending a.2.2) }
      j0 ctx (h0' a.2.2)
    simp only at e1 e0
    rw [e1, e0]
    simp only [bind_map_left, run_retire_ideal, pure_bind, simulateQ_pure, StateT.run_pure]
    simp only [upd4 s.cl hj]

theorem idealExp_indep [DecidableEq MPK] {α : Type} (A : OracleComp (Spec MPK Req Resp Ctx Nf Prf) α) :
    idealExp sch (simulateQ (privImpl false) A) = idealExp sch (simulateQ (privImpl true) A) := by
  unfold idealExp
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, ideal_compose_indep sch]

end Indep

section Theorems

variable [DecidableEq MPK] (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf)
  (A : OracleComp (Spec MPK Req Resp Ctx Nf Prf) Bool)

/-- The credential privacy game in world `b`. -/
def privExp (b : Bool) : ProbComp (Bool × RState MPK Req Sec Cred) :=
  realExp sch (simulateQ (privImpl b) A)

noncomputable def privAdv : ℝ :=
  |(Pr{let z ← privExp sch A false}[z.1 = true]).toReal -
    (Pr{let z ← privExp sch A true}[z.1 = true]).toReal|

/-- **Credential-chain unlinkability** (Tamarin `P_CRED`): a Moderator can't tell which of two
Clients made a presentation, beyond the ACT simulation advantage of the two distinguishers it
yields. -/
theorem cred_unlinkability :
    privAdv sch A ≤ actSimAdv sch (simulateQ (privImpl false) A) +
      actSimAdv sch (simulateQ (privImpl true) A) := by
  unfold privAdv privExp actSimAdv
  rw [idealExp_indep sch A]
  exact MoleGames.Privacy.Endorsement.tri _ _ _

end Theorems

end MoleGames.Privacy.Credential
