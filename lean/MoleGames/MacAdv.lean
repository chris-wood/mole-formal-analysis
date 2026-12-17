import MoleGames.Deps
import MoleGames.Mac

/-!
# The two HMAC assumptions, as advantages

Both are probabilities in the MAC game `macExp`. Neither is proved here: they are the named
assumptions the moderation theorems reduce to. For HMAC with independent keys both are
negligible under the usual PRF assumption on HMAC (a PRF is a MAC, and distinct inputs to a
random function collide with probability at most `q² / 2|T|`).
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames

variable {I K M T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq T]

/-- Strong UF-CMVA advantage of `B`: the probability that a verification query accepts a
message and tag pair that the tag oracle never produced under that key. HMAC is deterministic, so
this is the same as ordinary UF-CMVA. -/
noncomputable def ufAdv (sch : MacScheme I K M T) {α : Type}
    (B : OracleComp (MacSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← macExp sch B}[z.2.forged = true]

/-- Tag-collision advantage of `B`: the probability that two tag queries on different
`(key index, message)` pairs return the same tag. -/
noncomputable def collAdv (sch : MacScheme I K M T) {α : Type}
    (B : OracleComp (MacSpec I M T) α) : ℝ≥0∞ :=
  Pr{let z ← macExp sch B}[z.2.collided = true]

end MoleGames
