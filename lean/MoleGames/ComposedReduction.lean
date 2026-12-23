import MoleGames.Composed
import MoleGames.Hybrid

/-!
# The composed bounds as standard assumptions

`Composed.lean` bounds each goal of the composed protocol by the probability, in the joint game,
of an event that breaks one primitive: a MAC forgery or collision, or a VOLE-ACT one-more or
honest-nullifier forgery. This file turns each of those into that primitive's own advantage.

The reductions run the other primitive themselves. Against the authenticator, `macRed` samples
the VOLE-ACT keys and answers the VOLE-ACT oracles on its own state; against VOLE-ACT, `actRed`
samples the authenticator keys and answers its oracles. To sample, a reduction flips coins, so
the games here let the adversary flip coins beside its oracles (`authExpR`, `actExpR`). Without
coin flips they are the original games (`ufAdvR_fwd`, `actOneMoreAdvR_fwd`, ...): the advantages
are the usual ones for probabilistic adversaries.

Each joint event is exactly the reduction's advantage, not just bounded by it
(`jForged_eq`, `jCollided_eq`, `jOneMore_eq`, `jHonestForged_eq`): the two key families are
independent, and each primitive's oracles touch only its own state. The `_std` theorems restate
every composed goal against these advantages.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames

section coins

variable {I K M T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq T]

/-- The authenticator game for adversaries that also flip coins. -/
def authExpR (sch : AuthScheme I K M T) {α : Type} (B : OracleComp (unifSpec + AuthSpec I M T) α) :
    ProbComp (α × AuthState I M T) := do
  let ks ← sch.keygen
  (simulateQ (withCoins (authImpl sch ks)) B).run AuthState.init

/-- Forgery advantage of a coin-flipping adversary. -/
noncomputable def ufAdvR (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (unifSpec + AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExpR sch B}[z.2.forged = true]

/-- Collision advantage of a coin-flipping adversary. -/
noncomputable def collAdvR (sch : AuthScheme I K M T) {α : Type}
    (B : OracleComp (unifSpec + AuthSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← authExpR sch B}[z.2.collided = true]

theorem authExpR_fwd (sch : AuthScheme I K M T) {α : Type} (B : OracleComp (AuthSpec I M T) α) :
    authExpR sch (simulateQ fwdR B) = authExp sch B := by
  unfold authExpR authExp
  refine bind_congr fun ks => ?_
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := authImpl sch ks) (fun t => by
    simp [withCoins, fwdR])]

/-- An adversary that flips no coins has the same advantage in both games. -/
theorem ufAdvR_fwd (sch : AuthScheme I K M T) {α : Type} (B : OracleComp (AuthSpec I M T) α) :
    ufAdvR sch (simulateQ fwdR B) = ufAdv sch B := by
  unfold ufAdvR ufAdv; rw [authExpR_fwd]

theorem collAdvR_fwd (sch : AuthScheme I K M T) {α : Type} (B : OracleComp (AuthSpec I M T) α) :
    collAdvR sch (simulateQ fwdR B) = collAdv sch B := by
  unfold collAdvR collAdv; rw [authExpR_fwd]

end coins

namespace Credential

variable {M SK Req Resp Ctx Nf Pres : Type} [DecidableEq M] [DecidableEq Nf] [DecidableEq Req]

/-- The VOLE-ACT game for adversaries that also flip coins. -/
def actExpR (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (unifSpec + ActSpec M SK Req Resp Ctx Nf Pres) α) :
    ProbComp (α × AState M Req Nf) := do
  let sks ← sch.keygen
  (simulateQ (withCoins (actImpl sch sks)) B).run AState.init

/-- One-more advantage of a coin-flipping adversary. -/
noncomputable def actOneMoreAdvR (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (unifSpec + ActSpec M SK Req Resp Ctx Nf Pres) α) : ℝ≥0∞ :=
  Pr{let z ← actExpR sch B}[z.2.oneMore = true]

/-- Honest-nullifier forgery advantage of a coin-flipping adversary. -/
noncomputable def actHonestForgeAdvR (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (unifSpec + ActSpec M SK Req Resp Ctx Nf Pres) α) : ℝ≥0∞ :=
  Pr{let z ← actExpR sch B}[z.2.honestForged = true]

theorem actExpR_fwd (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) α) :
    actExpR sch (simulateQ fwdR B) = actExp sch B := by
  unfold actExpR actExp
  refine bind_congr fun sks => ?_
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := actImpl sch sks) (fun t => by
    simp [withCoins, fwdR])]

theorem actOneMoreAdvR_fwd (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) α) :
    actOneMoreAdvR sch (simulateQ fwdR B) = actOneMoreAdv sch B := by
  unfold actOneMoreAdvR actOneMoreAdv; rw [actExpR_fwd]

theorem actHonestForgeAdvR_fwd (sch : ActScheme M SK Req Resp Ctx Nf Pres) {α : Type}
    (B : OracleComp (ActSpec M SK Req Resp Ctx Nf Pres) α) :
    actHonestForgeAdvR sch (simulateQ fwdR B) = actHonestForgeAdv sch B := by
  unfold actHonestForgeAdvR actHonestForgeAdv; rw [actExpR_fwd]

end Credential

namespace Composed

variable {M R N T I K SK Req Resp Pres : Type}
  [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
  [DecidableEq Req]

variable (msch : AuthScheme I K (Moderation.Msg R N T) T)
  (asch : Credential.ActScheme M SK Req Resp T N Pres) (fx : Moderation.Fixes)
  (keyOf : R → I) (mk : I → M) (A : OracleComp (Spec M R N T SK Req Resp Pres) Unit)

/-- The honest parties run against the adversary, as a computation over both primitives'
oracles. -/
def inner : OracleComp (JSpec M R N T I SK Req Resp Pres) (Unit × JState M R N T Req) :=
  (simulateQ (jImpl fx keyOf mk) A).run (Moderation.ModState.init R N T, ⟨[], []⟩)

/-- The reduction to the authenticator: sample the VOLE-ACT keys, answer the VOLE-ACT oracles
locally, forward the authenticator queries. -/
def macRed : OracleComp (unifSpec + AuthSpec I (Moderation.Msg R N T) T)
    ((Unit × JState M R N T Req) × Credential.AState M Req N) := do
  let sks ← simulateQ coinsL asch.keygen
  (simulateQ (localR (Credential.actImpl asch sks)) (inner fx keyOf mk A)).run
    Credential.AState.init

/-- The reduction to VOLE-ACT: sample the authenticator keys, answer the authenticator oracles
locally, forward the VOLE-ACT queries. -/
def actRed : OracleComp (unifSpec + Credential.ActSpec M SK Req Resp T N Pres)
    ((Unit × JState M R N T Req) × AuthState I (Moderation.Msg R N T) T) := do
  let ks ← simulateQ coinsL msch.keygen
  (simulateQ (localL (authImpl msch ks)) (inner fx keyOf mk A)).run AuthState.init

/-- The authenticator game against `macRed` is the composed game, regrouped. -/
theorem authExpR_macRed :
    authExpR msch (macRed asch fx keyOf mk A) =
      (fun z => ((z.1, z.2.2), z.2.1)) <$> game msch asch fx keyOf mk A := by
  unfold authExpR macRed game
  simp only [simulateQ_bind, StateT.run_bind, run_coins, bind_map_left, map_bind]
  refine bind_congr fun ks => bind_congr fun sks => ?_
  rw [run_localR]
  rfl

/-- The composed game with the two key families sampled in the other order. -/
def gameSwap : ProbComp ((Unit × JState M R N T Req) × AuthState I (Moderation.Msg R N T) T ×
    Credential.AState M Req N) := do
  let sks ← asch.keygen
  let ks ← msch.keygen
  (simulateQ (jointImpl msch ks asch sks) (inner fx keyOf mk A)).run
    (AuthState.init, Credential.AState.init)

/-- The VOLE-ACT game against `actRed` is the composed game with the keys sampled in the other
order, regrouped. -/
theorem actExpR_actRed :
    Credential.actExpR asch (actRed msch fx keyOf mk A) =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> gameSwap msch asch fx keyOf mk A := by
  unfold Credential.actExpR actRed gameSwap
  simp only [simulateQ_bind, StateT.run_bind, run_coins, bind_map_left, map_bind]
  refine bind_congr fun sks => bind_congr fun ks => ?_
  rw [run_localL]
  rfl

/-- The two key families are independent, so their order doesn't matter. -/
theorem game_swap (p : (Unit × JState M R N T Req) × AuthState I (Moderation.Msg R N T) T ×
      Credential.AState M Req N → Prop) :
    Pr{let z ← game msch asch fx keyOf mk A}[p z] =
      Pr{let z ← gameSwap msch asch fx keyOf mk A}[p z] :=
  EvalDistEq.prEvent_eq (EvalDistEq.bind_bind_swap _ _ _) p

/-- A MAC forgery in the composed game is a forgery against the authenticator. -/
theorem jForged_eq :
    jForged msch asch fx keyOf mk A = ufAdvR msch (macRed asch fx keyOf mk A) := by
  unfold jForged ufAdvR
  rw [authExpR_macRed, prEvent_map]

/-- A MAC collision in the composed game is a collision against the authenticator. -/
theorem jCollided_eq :
    jCollided msch asch fx keyOf mk A = collAdvR msch (macRed asch fx keyOf mk A) := by
  unfold jCollided collAdvR
  rw [authExpR_macRed, prEvent_map]

/-- A VOLE-ACT one-more forgery in the composed game is one against VOLE-ACT. -/
theorem jOneMore_eq :
    jOneMore msch asch fx keyOf mk A =
      Credential.actOneMoreAdvR asch (actRed msch fx keyOf mk A) := by
  unfold jOneMore Credential.actOneMoreAdvR
  rw [game_swap, actExpR_actRed, prEvent_map]

/-- A VOLE-ACT honest-nullifier forgery in the composed game is one against VOLE-ACT. -/
theorem jHonestForged_eq :
    jHonestForged msch asch fx keyOf mk A =
      Credential.actHonestForgeAdvR asch (actRed msch fx keyOf mk A) := by
  unfold jHonestForged Credential.actHonestForgeAdvR
  rw [game_swap, actExpR_actRed, prEvent_map]

/-! ## The composed goals against the standard assumptions -/

/-- S4 end to end: bounded by VOLE-ACT one-more unforgeability. -/
theorem S4_std :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ S4 keyOf mk z.1.2] ≤
      Credential.actOneMoreAdvR asch (actRed msch fx keyOf mk A) :=
  (jOneMore_eq msch asch fx keyOf mk A) ▸ S4_game msch asch fx keyOf mk A

/-- S6 end to end: bounded by VOLE-ACT honest-nullifier unforgeability. -/
theorem S6_std :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ S6 keyOf mk z.1.2] ≤
      Credential.actHonestForgeAdvR asch (actRed msch fx keyOf mk A) :=
  (jHonestForged_eq msch asch fx keyOf mk A) ▸ S6_game msch asch fx keyOf mk A

/-- S7 end to end: bounded by the authenticator's unforgeability. -/
theorem S7_std :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S7 keyOf z.1.2.1.log] ≤
      ufAdvR msch (macRed asch fx keyOf mk A) :=
  (jForged_eq msch asch fx keyOf mk A) ▸ S7_game msch asch fx keyOf mk A

/-- S8 end to end, given the spend-nonce fix: bounded by the authenticator's collision
advantage. -/
theorem S8_std (hfix : fx.spendNonce = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S8 z.1.2.1.log] ≤
      collAdvR msch (macRed asch fx keyOf mk A) :=
  (jCollided_eq msch asch fx keyOf mk A) ▸ S8_game msch asch fx keyOf mk A hfix

/-- S9 end to end, given per-RP keys or the origin fix. -/
theorem S9_std (hfix : Function.Injective keyOf ∨ fx.origin = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S9 keyOf z.1.2.1.log] ≤
      ufAdvR msch (macRed asch fx keyOf mk A) :=
  (jForged_eq msch asch fx keyOf mk A) ▸ S9_game msch asch fx keyOf mk A hfix

/-- S10b end to end. -/
theorem S10b_std :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S10b keyOf mk z.1.2.1.log] ≤
      ufAdvR msch (macRed asch fx keyOf mk A) :=
  (jForged_eq msch asch fx keyOf mk A) ▸ S10b_game msch asch fx keyOf mk A

/-- S10 end to end, given the zero-default and one-update fixes. -/
theorem S10_std (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S10 keyOf mk z.1.2.1.log] ≤
      ufAdvR msch (macRed asch fx keyOf mk A) :=
  (jForged_eq msch asch fx keyOf mk A) ▸ S10_game msch asch fx keyOf mk A hzero hone

/-- S10 end to end, given the zero-default and spend-nonce fixes. -/
theorem S10_std_nonce (hzero : fx.zeroDefault = true) (hnonce : fx.spendNonce = true) :
    Pr{let z ← game msch asch fx keyOf mk A}[¬ Moderation.S10 keyOf mk z.1.2.1.log] ≤
      ufAdvR msch (macRed asch fx keyOf mk A) + collAdvR msch (macRed asch fx keyOf mk A) := by
  rw [← jForged_eq, ← jCollided_eq]
  exact S10_game_nonce msch asch fx keyOf mk A hzero hnonce

end Composed

end MoleGames
