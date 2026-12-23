import MoleGames.Moderation.Theorems
import MoleGames.Deploy.Comap

/-!
# The moderation theorems for a concrete deployment

For any byte-level scheme `base` (a MAC, a signature scheme, a lookup table) and any injective
encoding `enc` of the moderation messages, the moderation game run with `base.comap enc` is
bounded by `base`'s own forgery and collision advantages against the translated adversary. With
the tagged encoding of `Deploy.Encoding`, or the untagged one with a key per role, an injective
`enc` is the tagged or per-role encoding after any injective serialization of the abstract
message fields.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Moderation

variable {M R N T I I' K B : Type} [DecidableEq M] [DecidableEq R] [DecidableEq N]
  [DecidableEq T] [DecidableEq I] [DecidableEq I'] [DecidableEq B]
variable (base : AuthScheme I' K B T) {enc : I × Msg R N T → I' × B}
  (henc : Function.Injective enc) (fx : Fixes) (keyOf : R → I) (mk : I → M)
  (A : Adversary M R N T)
include henc

theorem S7_deployed :
    Pr{let z ← game (base.comap enc) fx keyOf mk A}[¬ S7 keyOf z.1.2.log] ≤
      ufAdv base (simulateQ (translate enc) (reduction fx keyOf mk A)) :=
  (S7_game _ fx keyOf mk A).trans (ufAdv_comap henc base _).le

theorem S8_deployed (hfix : fx.spendNonce = true) :
    Pr{let z ← game (base.comap enc) fx keyOf mk A}[¬ S8 z.1.2.log] ≤
      collAdv base (simulateQ (translate enc) (reduction fx keyOf mk A)) :=
  (S8_game _ fx keyOf mk A hfix).trans (collAdv_comap henc base _).le

theorem S9_deployed (hfix : Function.Injective keyOf ∨ fx.origin = true) :
    Pr{let z ← game (base.comap enc) fx keyOf mk A}[¬ S9 keyOf z.1.2.log] ≤
      ufAdv base (simulateQ (translate enc) (reduction fx keyOf mk A)) :=
  (S9_game _ fx keyOf mk A hfix).trans (ufAdv_comap henc base _).le

theorem S10_deployed (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) :
    Pr{let z ← game (base.comap enc) fx keyOf mk A}[¬ S10 keyOf mk z.1.2.log] ≤
      ufAdv base (simulateQ (translate enc) (reduction fx keyOf mk A)) :=
  (S10_game _ fx keyOf mk A hzero hone).trans (ufAdv_comap henc base _).le

theorem S10b_deployed :
    Pr{let z ← game (base.comap enc) fx keyOf mk A}[¬ S10b keyOf mk z.1.2.log] ≤
      ufAdv base (simulateQ (translate enc) (reduction fx keyOf mk A)) :=
  (S10b_game _ fx keyOf mk A).trans (ufAdv_comap henc base _).le

end MoleGames.Moderation
