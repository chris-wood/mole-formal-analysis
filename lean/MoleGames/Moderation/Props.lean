import MoleGames.Moderation.Step

/-!
# Reading the security properties off the invariant

Each property holds in any state that satisfies `Inv`, possibly under a fix and unless the
MAC game's `forged` or `collided` flag is raised.
-/

namespace MoleGames.Moderation

variable {R N T I : Type} [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
variable {fx : Fixes} {keyOf : R → I} {s : ModState R N T} {q : MState I R N T}

theorem good_of_inv (h : Inv fx keyOf s q) (hf : q.forged = false) : Good fx keyOf s q :=
  h.2.2.resolve_left (by simp [hf])

theorem S5_of_inv (h : Inv fx keyOf s q) : S5 s.log := h.1.nodup

theorem S7_of_inv (h : Inv fx keyOf s q) (hf : q.forged = false) : S7 s.log := by
  refine AllPrec.imp (fun e l he => ?_) (good_of_inv h hf).acc
  cases e with
  | rpAccept r sid sc nf =>
    obtain ⟨r2, -, -, h3⟩ := he
    exact ⟨r2, h3⟩
  | _ => trivial

theorem S9_of_inv (h : Inv fx keyOf s q) (hf : q.forged = false)
    (hfix : Function.Injective keyOf ∨ fx.origin = true) : S9 s.log := by
  refine AllPrec.imp (fun e l he => ?_) (good_of_inv h hf).acc
  cases e with
  | rpAccept r sid sc nf =>
    obtain ⟨r2, h1, h2, h3⟩ := he
    have : r2 = r := by
      rcases hfix with hinj | ho
      · exact hinj h1
      · simpa [originOf, ho] using h2
    exact this ▸ h3
  | _ => trivial

theorem S8_of_inv (h : Inv fx keyOf s q) (hc : q.collided = false)
    (hfix : fx.spendNonce = true) : S8 s.log :=
  (h.2.1.resolve_left (by simp [hc])).s8 hfix

theorem S10b_of_inv (h : Inv fx keyOf s q) (hf : q.forged = false) : S10b s.log :=
  (good_of_inv h hf).upd

theorem S10_of_inv (h : Inv fx keyOf s q) (hf : q.forged = false)
    (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) : S10 s.log := by
  intro r rc hrev hok
  have hrp := h.1.zero hzero rc hok
  obtain ⟨l', hl', r', hdec⟩ := AllPrec.exists_of_mem (S10b_of_inv h hf) hrp
  have := h.1.one hone r r' rc .blocked .ok hrev (hl'.subset hdec)
  cases this

end MoleGames.Moderation
