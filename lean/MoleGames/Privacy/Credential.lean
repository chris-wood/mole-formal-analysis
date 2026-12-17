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

The game has two ways to issue the challenge.

* `challenge`: the two Clients present and then retire (their replacement requests are
  dropped).
* `challengeCont`: the two Clients present and keep going. The Moderator sees both
  replacement requests in the hidden order and answers them with `answerPair`: one response
  for the first request it saw and one for the second. Each Client then holds its new
  Credential, or has lost it if its response failed the check.

With `challengeCont` the Moderator can answer one replacement request well and the other badly,
then see which named Client can still present. That is selective-failure tagging.
`selective_failure_links` shows that against the draft as written this links with certainty.
`cred_unlinkability` is proved for the game with the standard selective-failure rule
(`joint = true`): when the two replacement requests are not both answered well, both Clients
are treated as having lost their Credentials, so the Moderator learns only that some answer
failed, which it already knows. The draft gives the Client no way to enforce this rule; a
deployment needs some other way to stop the Moderator from seeing who lost their Credential.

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

/-- Queries to the honest Clients' ACT oracles. `presentPair jA jB ctx keep` has two Clients
holding Credentials under the same configured key present under `ctx`; with `keep` they then
wait for their replacements as a pair (first `jA`, then `jB`), and without it they retire.
`finSlots` answers the waiting pair's replacement requests one by one, `finBoth` only when both
responses pass the Clients' check, and `abortPair` has both waiting Clients give up. -/
inductive OQ
  | gen
  | fin (j : ℕ) (mpk : MPK) (resp : Resp)
  | present (j : ℕ) (ctx : Ctx)
  | presentPair (jA jB : ℕ) (ctx : Ctx) (keep : Bool)
  | finSlots (mpk : MPK) (resp0 resp1 : Resp)
  | finBoth (mpk : MPK) (resp0 resp1 : Resp)
  | abortPair

/-- Answers. -/
inductive OA
  | client (j : ℕ) (req : Req)
  | ok (b : Bool)
  | pres (p : Option (Nf × Prf × Req))
  | presPair (p : Option ((Nf × Prf × Req) × (Nf × Prf × Req)))
  | oks (ok0 ok1 : Bool)

@[reducible] def OSpec := OQ MPK Resp Ctx →ₒ OA Req Nf Prf

/-- A real Client: absent (never created, retired, or lost its Credential), waiting on an
issuance response, holding a Credential under a configured key, or waiting on a replacement as
one of the challenge pair. -/
inductive RCl
  | absent
  | pending (sec : Sec) (req : Req)
  | holds (mpk : MPK) (c : Cred)
  | locked (sec : Sec) (req : Req)

/-- An ideal Client: no secrets. A locked ideal Client's request is kept with the pair. -/
inductive ICl
  | absent
  | pending (req : Req)
  | holds (mpk : MPK)
  | locked

end Spec

variable {MPK Req Sec Resp Cred Ctx Nf Prf : Type}

/-- Real Clients: a count, each Client's state, and the challenge pair waiting on replacements,
in the order the Moderator saw their requests. -/
structure RState (MPK Req Sec Cred : Type) where
  n : ℕ
  cl : ℕ → RCl MPK Req Sec Cred
  pair : Option (ℕ × ℕ)

/-- Ideal Clients. The waiting pair carries the two simulated replacement requests. -/
structure IState (MPK Req : Type) where
  n : ℕ
  cl : ℕ → ICl MPK Req
  pair : Option (ℕ × ℕ × Req × Req)

def RState.init : RState MPK Req Sec Cred := ⟨0, fun _ => .absent, none⟩
def IState.init : IState MPK Req := ⟨0, fun _ => .absent, none⟩

def RCl.key : RCl MPK Req Sec Cred → Option MPK
  | .holds k _ => some k
  | _ => none

def ICl.key : ICl MPK Req → Option MPK
  | .holds k => some k
  | _ => none

def ICl.isLocked : ICl MPK Req → Bool
  | .locked => true
  | _ => false

section Impls

variable [DecidableEq MPK]

/-- Honest Clients with real secrets. -/
def realImpl (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf) :
    QueryImpl (OSpec MPK Req Resp Ctx Nf Prf) (StateT (RState MPK Req Sec Cred) ProbComp) :=
  fun q => match q with
  | .gen => do
    let s ← get
    let c ← (sch.clientGen : ProbComp (Sec × Req))
    set ({ n := s.n + 1, cl := Function.update s.cl s.n (.pending c.1 c.2), pair := s.pair } :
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
  | .present j ctx => do
    let s ← get
    match s.cl j with
    | .holds mpk c => do
      let p ← (sch.present mpk c ctx : ProbComp (Nf × Prf × Sec × Req))
      set { s with cl := Function.update s.cl j (.pending p.2.2.1 p.2.2.2) }
      return .pres (some (p.1, p.2.1, p.2.2.2))
    | _ => return .pres none
  | .presentPair jA jB ctx keep => do
    let s ← get
    if jA = jB then return .presPair none
    else
      match s.cl jA, s.cl jB with
      | .holds kA cA, .holds kB cB =>
        if (decide (kA = kB) && (!keep || s.pair.isNone)) = true then do
          let pA ← (sch.present kA cA ctx : ProbComp (Nf × Prf × Sec × Req))
          let pB ← (sch.present kB cB ctx : ProbComp (Nf × Prf × Sec × Req))
          set { s with
            cl := Function.update (Function.update s.cl jA
              (if keep then .locked pA.2.2.1 pA.2.2.2 else .absent)) jB
              (if keep then .locked pB.2.2.1 pB.2.2.2 else .absent),
            pair := if keep then some (jA, jB) else s.pair }
          return .presPair (some ((pA.1, pA.2.1, pA.2.2.2), (pB.1, pB.2.1, pB.2.2.2)))
        else return .presPair none
      | _, _ => return .presPair none
  | .finSlots mpk r0 r1 => do
    let s ← get
    match s.pair with
    | some (a, c) =>
      match s.cl a, s.cl c with
      | .locked sa ra, .locked sc rc => do
        set { s with
          cl := Function.update (Function.update s.cl a
            (if sch.finOk mpk ra r0 then .holds mpk (sch.unblind sa ra r0) else .absent)) c
            (if sch.finOk mpk rc r1 then .holds mpk (sch.unblind sc rc r1) else .absent),
          pair := none }
        return .oks (sch.finOk mpk ra r0) (sch.finOk mpk rc r1)
      | _, _ => return .oks false false
    | none => return .oks false false
  | .finBoth mpk r0 r1 => do
    let s ← get
    match s.pair with
    | some (a, c) =>
      match s.cl a, s.cl c with
      | .locked sa ra, .locked sc rc =>
        if (sch.finOk mpk ra r0 && sch.finOk mpk rc r1) = true then do
          set { s with
            cl := Function.update (Function.update s.cl a
              (.holds mpk (sch.unblind sa ra r0))) c (.holds mpk (sch.unblind sc rc r1)),
            pair := none }
          return .oks true true
        else return .oks (sch.finOk mpk ra r0) (sch.finOk mpk rc r1)
      | _, _ => return .oks false false
    | none => return .oks false false
  | .abortPair => do
    let s ← get
    match s.pair with
    | some (a, c) => do
      set { s with
        cl := Function.update (Function.update s.cl a .absent) c .absent
        pair := none }
      return .ok true
    | none => return .ok false

/-- Ideal Clients. -/
def idealImpl (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf) :
    QueryImpl (OSpec MPK Req Resp Ctx Nf Prf) (StateT (IState MPK Req) ProbComp) :=
  fun q => match q with
  | .gen => do
    let s ← get
    let r ← (sch.simReq : ProbComp Req)
    set ({ n := s.n + 1, cl := Function.update s.cl s.n (.pending r), pair := s.pair } :
      IState MPK Req)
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
  | .present j ctx => do
    let s ← get
    match (s.cl j).key with
    | some mpk => do
      let p ← (sch.simPresent mpk ctx : ProbComp (Nf × Prf × Req))
      set { s with cl := Function.update s.cl j (.pending p.2.2) }
      return .pres (some p)
    | none => return .pres none
  | .presentPair jA jB ctx keep => do
    let s ← get
    if jA = jB then return .presPair none
    else
      match (s.cl jA).key, (s.cl jB).key with
      | some kA, some kB =>
        if (decide (kA = kB) && (!keep || s.pair.isNone)) = true then do
          let pA ← (sch.simPresent kA ctx : ProbComp (Nf × Prf × Req))
          let pB ← (sch.simPresent kA ctx : ProbComp (Nf × Prf × Req))
          set { s with
            cl := Function.update (Function.update s.cl jA
              (if keep then .locked else .absent)) jB (if keep then .locked else .absent),
            pair := if keep then some (jA, jB, pA.2.2, pB.2.2) else s.pair }
          return .presPair (some (pA, pB))
        else return .presPair none
      | _, _ => return .presPair none
  | .finSlots mpk r0 r1 => do
    let s ← get
    match s.pair with
    | some (a, c, ra, rc) =>
      if ((s.cl a).isLocked && (s.cl c).isLocked) = true then do
        set { s with
          cl := Function.update (Function.update s.cl a
            (if sch.finOk mpk ra r0 then .holds mpk else .absent)) c
            (if sch.finOk mpk rc r1 then .holds mpk else .absent),
          pair := none }
        return .oks (sch.finOk mpk ra r0) (sch.finOk mpk rc r1)
      else return .oks false false
    | none => return .oks false false
  | .finBoth mpk r0 r1 => do
    let s ← get
    match s.pair with
    | some (a, c, ra, rc) =>
      if ((s.cl a).isLocked && (s.cl c).isLocked) = true then
        if (sch.finOk mpk ra r0 && sch.finOk mpk rc r1) = true then do
          set { s with
            cl := Function.update (Function.update s.cl a (.holds mpk)) c (.holds mpk),
            pair := none }
          return .oks true true
        else return .oks (sch.finOk mpk ra r0) (sch.finOk mpk rc r1)
      else return .oks false false
    | none => return .oks false false
  | .abortPair => do
    let s ← get
    match s.pair with
    | some (a, c, _, _) => do
      set { s with
        cl := Function.update (Function.update s.cl a .absent) c .absent
        pair := none }
      return .ok true
    | none => return .ok false

end Impls

section Exps

variable [DecidableEq MPK]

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

end Exps

/-! ## The protocol privacy game -/

section Game

variable (MPK Req Resp Ctx Nf Prf : Type)

/-- The Moderator's queries: start a Client (its first issuance request), answer a pending
issuance request, have a Client present under a spend context, ask for the challenge (the two
Clients then retire, or with `challengeCont` keep going), or answer the challenge pair's two
replacement requests in the order it saw them. -/
inductive Query
  | newClient
  | answer (j : ℕ) (mpk : MPK) (resp : Resp)
  | present (j : ℕ) (ctx : Ctx)
  | challenge (j0 j1 : ℕ) (ctx : Ctx)
  | challengeCont (j0 j1 : ℕ) (ctx : Ctx)
  | answerPair (mpk : MPK) (resp0 resp1 : Resp)

inductive Answer
  | client (j : ℕ) (req : Req)
  | ok (b : Bool)
  | pres (p : Option (Nf × Prf × Req))
  | pair (p : Option ((Nf × Prf × Req) × (Nf × Prf × Req)))
  | oks (ok0 ok1 : Bool)
  | rejected

@[reducible] def Spec := Query MPK Resp Ctx →ₒ Answer Req Nf Prf

end Game

def oq (q : OQ MPK Resp Ctx) : OracleComp (OSpec MPK Req Resp Ctx Nf Prf) (OA Req Nf Prf) :=
  (OSpec MPK Req Resp Ctx Nf Prf).query q

/-- The two challenge Clients present, in the order `jA`, `jB`. -/
def pairQ (jA jB : ℕ) (ctx : Ctx) (keep : Bool) :
    OracleComp (OSpec MPK Req Resp Ctx Nf Prf) (Answer Req Nf Prf) := do
  let a ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp)
    (.presentPair jA jB ctx keep)
  match a with
  | .presPair p => return .pair p
  | _ => return .rejected

/-- Honest Clients in world `b`. With `joint` the game uses the selective-failure rule: the
challenge pair gets its replacements only when both responses pass, and otherwise both
Clients lose their Credentials. Without it (the draft as written) each Client gets its own
response. -/
def privImpl (joint b : Bool) :
    QueryImpl (Spec MPK Req Resp Ctx Nf Prf) (OracleComp (OSpec MPK Req Resp Ctx Nf Prf)) :=
  fun q => match q with
  | .newClient => do
    let a ← oq (MPK := MPK) (Resp := Resp) (Ctx := Ctx) (Req := Req) (Nf := Nf) (Prf := Prf) .gen
    match a with
    | .client j r => return .client j r
    | _ => return .rejected
  | .answer j mpk resp => do
    let a ← oq (Ctx := Ctx) (Req := Req) (Nf := Nf) (Prf := Prf) (.fin j mpk resp)
    match a with
    | .ok r => return .ok r
    | _ => return .rejected
  | .present j ctx => do
    let a ← oq (Req := Req) (Nf := Nf) (Prf := Prf) (MPK := MPK) (Resp := Resp) (.present j ctx)
    match a with
    | .pres p => return .pres p
    | _ => return .rejected
  | .challenge j0 j1 ctx => pairQ (if b then j1 else j0) (if b then j0 else j1) ctx false
  | .challengeCont j0 j1 ctx => pairQ (if b then j1 else j0) (if b then j0 else j1) ctx true
  | .answerPair mpk r0 r1 =>
    if joint then do
      let a ← oq (Ctx := Ctx) (Req := Req) (Nf := Nf) (Prf := Prf) (.finBoth mpk r0 r1)
      match a with
      | .oks o0 o1 =>
        if (o0 && o1) = true then return .oks o0 o1
        else do
          let _ ← oq (MPK := MPK) (Resp := Resp) (Ctx := Ctx) (Req := Req) (Nf := Nf)
            (Prf := Prf) .abortPair
          return .oks o0 o1
      | _ => return .rejected
    else do
      let a ← oq (Ctx := Ctx) (Req := Req) (Nf := Nf) (Prf := Prf) (.finSlots mpk r0 r1)
      match a with
      | .oks o0 o1 => return .oks o0 o1
      | _ => return .rejected

/-! ## With the selective-failure rule, the ideal world does not depend on `b`

The two ideal worlds differ only in the order of the two Clients in the waiting pair. Swapping
that order maps one onto the other, query by query. -/

section Indep

/-- Swap the two Clients of the waiting pair (not their requests). -/
def IState.swap (s : IState MPK Req) : IState MPK Req :=
  { s with pair := s.pair.map fun p => (p.2.1, p.1, p.2.2) }

theorem upd_upd_same {β : Type} (f : ℕ → β) (a c : ℕ) (x : β) :
    Function.update (Function.update f a x) c x = Function.update (Function.update f c x) a x := by
  funext k
  by_cases ha : k = a
  · subst ha; by_cases hc : k = c
    · subst hc; simp
    · simp [Function.update_of_ne hc]
  · by_cases hc : k = c
    · subst hc; simp [Function.update_of_ne ha]
    · simp [Function.update_of_ne ha, Function.update_of_ne hc]

/-- Simulation commutes with a map on states, given that each query does. -/
theorem run_conj {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (impl1 impl2 : QueryImpl spec (StateT σ ProbComp)) (f : σ → σ)
    (h : ∀ t s, (impl1 t).run (f s) = Prod.map id f <$> (impl2 t).run s)
    (oa : OracleComp spec α) (s : σ) :
    (simulateQ impl1 oa).run (f s) = Prod.map id f <$> (simulateQ impl2 oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, h, bind_map_left,
      map_bind, Prod.map_fst, Prod.map_snd, id_eq]
    exact bind_congr fun x => ih x.1 x.2

theorem conj_bind {σ α β : Type} (f : σ → σ) {x1 x2 : StateT σ ProbComp α}
    {k1 k2 : α → StateT σ ProbComp β}
    (hx : ∀ s, x1.run (f s) = Prod.map id f <$> x2.run s)
    (hk : ∀ a s, (k1 a).run (f s) = Prod.map id f <$> (k2 a).run s) (s : σ) :
    (x1 >>= k1).run (f s) = Prod.map id f <$> (x2 >>= k2).run s := by
  simp only [StateT.run_bind, hx, bind_map_left, map_bind, Prod.map_fst, Prod.map_snd, id_eq]
  exact bind_congr fun x => hk x.1 x.2

variable [DecidableEq MPK] (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf)

local notation "Sw" => Prod.map id (IState.swap (MPK := MPK) (Req := Req))

theorem comm_gen (s : IState MPK Req) :
    (idealImpl sch (Ctx := Ctx) (Nf := Nf) (Prf := Prf) (Resp := Resp) .gen).run s.swap =
      Sw <$> (idealImpl sch .gen).run s := by
  simp [idealImpl, IState.swap]

theorem comm_fin (s : IState MPK Req) (j : ℕ) (mpk : MPK) (resp : Resp) :
    (idealImpl sch (Ctx := Ctx) (Nf := Nf) (Prf := Prf) (.fin j mpk resp)).run s.swap =
      Sw <$> (idealImpl sch (.fin j mpk resp)).run s := by
  simp only [idealImpl]
  cases h : s.cl j <;> simp [IState.swap, h]
  split_ifs <;> simp [IState.swap]

theorem comm_present (s : IState MPK Req) (j : ℕ) (ctx : Ctx) :
    (idealImpl sch (Resp := Resp) (.present j ctx)).run s.swap =
      Sw <$> (idealImpl sch (.present j ctx)).run s := by
  simp only [idealImpl]
  cases h : (s.cl j).key <;> simp [IState.swap, h]

theorem comm_pp (s : IState MPK Req) (jA jB : ℕ) (ctx : Ctx) (keep : Bool) :
    (idealImpl sch (Resp := Resp) (.presentPair jA jB ctx keep)).run s.swap =
      Sw <$> (idealImpl sch (.presentPair jB jA ctx keep)).run s := by
  simp only [idealImpl]
  by_cases hj : jA = jB
  · subst hj; simp [IState.swap]
  have hj' : jB ≠ jA := Ne.symm hj
  simp only [hj, hj', ↓reduceIte]
  cases hA : (s.cl jA).key with
  | none =>
    cases hB : (s.cl jB).key <;> simp [IState.swap, hA, hB]
  | some kA =>
    cases hB : (s.cl jB).key with
    | none => simp [IState.swap, hA, hB]
    | some kB =>
      by_cases hk : kA = kB
      · subst hk
        cases hp : s.pair <;> cases keep <;> simp [IState.swap, hA, hB, hp, upd_upd_same]
      · simp [IState.swap, hA, hB, hk, Ne.symm hk]

theorem comm_finBoth (s : IState MPK Req) (mpk : MPK) (r0 r1 : Resp) :
    (idealImpl sch (Ctx := Ctx) (Nf := Nf) (Prf := Prf) (.finBoth mpk r0 r1)).run s.swap =
      Sw <$> (idealImpl sch (.finBoth mpk r0 r1)).run s := by
  simp only [idealImpl]
  cases hp : s.pair with
  | none => simp [IState.swap, hp]
  | some p =>
    obtain ⟨a, c, ra, rc⟩ := p
    have hl : ((s.cl c).isLocked && (s.cl a).isLocked) =
        ((s.cl a).isLocked && (s.cl c).isLocked) := Bool.and_comm _ _
    by_cases hL : ((s.cl a).isLocked && (s.cl c).isLocked) = true
    · by_cases ho : (sch.finOk mpk ra r0 && sch.finOk mpk rc r1) = true
      · simp only [IState.swap, hp, Option.map_some, StateT.run_bind, StateT.run_get,
          pure_bind, hl, hL, ho, ↓reduceIte]
        simp [IState.swap, upd_upd_same s.cl c a]
      · simp only [IState.swap, hp, Option.map_some, StateT.run_bind, StateT.run_get,
          pure_bind, hl, hL, ho, ↓reduceIte]
        simp [IState.swap, hp]
    · simp only [IState.swap, hp, Option.map_some, StateT.run_bind, StateT.run_get,
        pure_bind, hl, hL, ↓reduceIte, Bool.false_eq_true]
      simp [IState.swap, hp]

theorem comm_abort (s : IState MPK Req) :
    (idealImpl sch (Ctx := Ctx) (Nf := Nf) (Prf := Prf) (Resp := Resp) .abortPair).run s.swap =
      Sw <$> (idealImpl sch .abortPair).run s := by
  simp only [idealImpl]
  cases hp : s.pair with
  | none => simp [IState.swap, hp]
  | some p =>
    obtain ⟨a, c, ra, rc⟩ := p
    simp [IState.swap, hp, upd_upd_same]

theorem conj_pure {σ α : Type} (f : σ → σ) (a : α) (s : σ) :
    (pure a : StateT σ ProbComp α).run (f s) = Prod.map id f <$> (pure a : StateT σ ProbComp α).run s := by
  simp

/-- With the selective-failure rule, each game query in world `false` from the swapped state
is world `true` from the original state, then swapped. -/
theorem comm_step (q : Query MPK Resp Ctx) (s : IState MPK Req) :
    ((idealImpl sch ∘ₛ privImpl (Req := Req) (Nf := Nf) (Prf := Prf) true false) q).run s.swap =
      Sw <$> ((idealImpl sch ∘ₛ privImpl true true) q).run s := by
  simp only [QueryImpl.apply_compose]
  cases q with
  | newClient =>
    simp only [privImpl, oq, simulateQ_bind, simulateQ_spec_query]
    refine conj_bind _ (comm_gen sch) (fun a t => ?_) s
    cases a <;> simp
  | answer j mpk resp =>
    simp only [privImpl, oq, simulateQ_bind, simulateQ_spec_query]
    refine conj_bind _ (fun t => comm_fin sch t j mpk resp) (fun a t => ?_) s
    cases a <;> simp
  | present j ctx =>
    simp only [privImpl, oq, simulateQ_bind, simulateQ_spec_query]
    refine conj_bind _ (fun t => comm_present sch t j ctx) (fun a t => ?_) s
    cases a <;> simp
  | challenge j0 j1 ctx =>
    simp only [privImpl, pairQ, oq, simulateQ_bind, simulateQ_spec_query]
    refine conj_bind _ (fun t => comm_pp sch t j0 j1 ctx false) (fun a t => ?_) s
    cases a <;> simp
  | challengeCont j0 j1 ctx =>
    simp only [privImpl, pairQ, oq, simulateQ_bind, simulateQ_spec_query]
    refine conj_bind _ (fun t => comm_pp sch t j0 j1 ctx true) (fun a t => ?_) s
    cases a <;> simp
  | answerPair mpk r0 r1 =>
    simp only [privImpl, oq, simulateQ_bind, simulateQ_spec_query, ↓reduceIte]
    refine conj_bind _ (fun t => comm_finBoth sch t mpk r0 r1) (fun a t => ?_) s
    cases a with
    | oks o0 o1 =>
      by_cases ho : (o0 && o1) = true
      · simp [ho]
      · simp only [ho, ↓reduceIte, Bool.false_eq_true, simulateQ_bind, simulateQ_spec_query]
        refine conj_bind _ (comm_abort sch) (fun _ u => ?_) t
        simp
    | _ => simp

theorem idealExp_swap {α : Type} (A : OracleComp (Spec MPK Req Resp Ctx Nf Prf) α) :
    idealExp sch (simulateQ (privImpl true false) A) =
      Sw <$> idealExp sch (simulateQ (privImpl true true) A) := by
  unfold idealExp
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  exact run_conj _ _ IState.swap (comm_step sch) A IState.init

end Indep

section Theorems

variable [DecidableEq MPK] (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf)
  (A : OracleComp (Spec MPK Req Resp Ctx Nf Prf) Bool)

/-- The credential privacy game in world `b`, with or without the selective-failure rule. -/
def privExp (joint b : Bool) : ProbComp (Bool × RState MPK Req Sec Cred) :=
  realExp sch (simulateQ (privImpl joint b) A)

noncomputable def privAdv (joint : Bool) : ℝ :=
  |(Pr{let z ← privExp sch A joint false}[z.1 = true]).toReal -
    (Pr{let z ← privExp sch A joint true}[z.1 = true]).toReal|

/-- **Credential-chain unlinkability** (Tamarin `P_CRED`), with the selective-failure rule: a
Moderator can't tell which of two Clients made a presentation, even when it then answers
their replacement requests, beyond the ACT simulation advantage of the two distinguishers it
yields. -/
theorem cred_unlinkability :
    privAdv sch A true ≤ actSimAdv sch (simulateQ (privImpl true false) A) +
      actSimAdv sch (simulateQ (privImpl true true) A) := by
  unfold privAdv privExp actSimAdv
  have h : Pr{let z ← idealExp sch (simulateQ (privImpl true false) A)}[z.1 = true] =
      Pr{let z ← idealExp sch (simulateQ (privImpl true true) A)}[z.1 = true] := by
    rw [idealExp_swap sch A, prEvent_map]
    rfl
  rw [h]
  exact MoleGames.Privacy.Endorsement.tri _ _ _

end Theorems

/-! ## Without the selective-failure rule, the Moderator links with certainty -/

section Attack

/-- Ask the honest Clients one query. -/
def askC (q : Query MPK Resp Ctx) : OracleComp (Spec MPK Req Resp Ctx Nf Prf) (Answer Req Nf Prf) :=
  (Spec MPK Req Resp Ctx Nf Prf).query q

/-- Selective-failure tagging: give two Clients Credentials, issue the challenge and let them
keep going, answer the first replacement request well and the second badly, then see whether
Client `j0` can still present. `good` and `bad` are any responses that pass and fail the
Client's check. -/
def taggingAttacker (mpk : MPK) (good bad : MPK → Req → Resp) (ctx : Ctx) :
    OracleComp (Spec MPK Req Resp Ctx Nf Prf) Bool := do
  let c0 ← askC (Nf := Nf) (Prf := Prf) .newClient
  let c1 ← askC (Nf := Nf) (Prf := Prf) .newClient
  match c0, c1 with
  | .client j0 r0, .client j1 r1 => do
    let _ ← askC (Nf := Nf) (Prf := Prf) (.answer j0 mpk (good mpk r0))
    let _ ← askC (Nf := Nf) (Prf := Prf) (.answer j1 mpk (good mpk r1))
    let p ← askC (Nf := Nf) (Prf := Prf) (.challengeCont j0 j1 ctx)
    match p with
    | .pair (some (p1, p2)) => do
      let _ ← askC (Nf := Nf) (Prf := Prf) (.answerPair mpk (good mpk p1.2.2) (bad mpk p2.2.2))
      let t ← askC (Nf := Nf) (Prf := Prf) (.present j0 ctx)
      match t with
      | .pres none => return true
      | _ => return false
    | _ => return false
  | _, _ => return false

variable [DecidableEq MPK] (sch : ActPrivScheme MPK Req Sec Resp Cred Ctx Nf Prf)
  (mpk : MPK) (good bad : MPK → Req → Resp) (ctx : Ctx)
  (hgood : ∀ k r, sch.finOk k r (good k r) = true)
  (hbad : ∀ k r, sch.finOk k r (bad k r) = false)

include hgood hbad

theorem tagging_world_false (z : Bool × RState MPK Req Sec Cred)
    (hz : z ∈ support (privExp sch (taggingAttacker mpk good bad ctx) false false)) :
    z.1 = false := by
  simp [privExp, realExp, taggingAttacker, askC, privImpl, pairQ, oq, realImpl, RState.init,
    hgood, hbad] at hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hz
  rfl

theorem tagging_world_true (z : Bool × RState MPK Req Sec Cred)
    (hz : z ∈ support (privExp sch (taggingAttacker mpk good bad ctx) false true)) :
    z.1 = true := by
  simp [privExp, realExp, taggingAttacker, askC, privImpl, pairQ, oq, realImpl, RState.init,
    hgood, hbad] at hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hz
  rfl

/-- **Selective-failure tagging links** (the draft as written): a Moderator that answers the
two replacement requests differently tells which Client presented first, with certainty,
whatever the ACT scheme is, as long as some response passes the Client's check and some
fails it. -/
theorem selective_failure_links :
    privAdv sch (taggingAttacker (Nf := Nf) (Prf := Prf) mpk good bad ctx) false = 1 := by
  unfold privAdv
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h =>
      by simp [tagging_world_false sch mpk good bad ctx hgood hbad z hz] at h,
    prEvent_eq_one_of_forall_mem_support _ _ fun z hz =>
      tagging_world_true sch mpk good bad ctx hgood hbad z hz]
  simp

end Attack

end MoleGames.Privacy.Credential
