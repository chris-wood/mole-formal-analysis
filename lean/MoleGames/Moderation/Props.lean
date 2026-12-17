import MoleGames.Moderation.Step

/-!
# Reading the security properties off the invariant

Each property holds in any state that satisfies `Inv`, possibly under a fix and unless the
MAC game's `forged` or `collided` flag is raised.
-/

namespace MoleGames.Moderation

variable {M R N T I : Type} [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
variable {fx : Fixes} {keyOf : R → I} {mk : I → M} {s : ModState R N T} {q : MState I R N T}

theorem good_of_inv (h : Inv fx keyOf mk s q) (hf : q.forged = false) : Good fx keyOf mk s q :=
  h.2.2.resolve_left (by simp [hf])

theorem S5_of_inv (h : Inv fx keyOf mk s q) : S5 keyOf mk s.log := h.1.nodup

theorem S7_of_inv (h : Inv fx keyOf mk s q) (hf : q.forged = false) : S7 keyOf s.log := by
  refine AllPrec.imp (fun e l he => ?_) (good_of_inv h hf).acc
  cases e with
  | rpAccept r sid sc nf =>
    rcases he with ⟨r2, -, -, h3⟩ | hl
    · exact Or.inl ⟨r2, h3⟩
    · exact Or.inr hl
  | _ => trivial

theorem S9_of_inv (h : Inv fx keyOf mk s q) (hf : q.forged = false)
    (hfix : Function.Injective keyOf ∨ fx.origin = true) : S9 keyOf s.log := by
  refine AllPrec.imp (fun e l he => ?_) (good_of_inv h hf).acc
  cases e with
  | rpAccept r sid sc nf =>
    rcases he with ⟨r2, h1, h2, h3⟩ | hl
    · have : r2 = r := by
        rcases hfix with hinj | ho
        · exact hinj h1
        · simpa [originOf, ho] using h2
      exact Or.inl (this ▸ h3)
    · exact Or.inr hl
  | _ => trivial

theorem S8_of_inv (h : Inv fx keyOf mk s q) (hc : q.collided = false)
    (hfix : fx.spendNonce = true) : S8 s.log :=
  (h.2.1.resolve_left (by simp [hc])).s8 hfix

theorem S10b_of_inv (h : Inv fx keyOf mk s q) (hf : q.forged = false) : S10b keyOf mk s.log :=
  (good_of_inv h hf).upd

theorem S10_of_inv (h : Inv fx keyOf mk s q) (hf : q.forged = false)
    (hzero : fx.zeroDefault = true) (hone : fx.oneUpdate = true) : S10 keyOf mk s.log := by
  intro r r1 rc hrev hok
  have hrp := h.1.zero hzero r1 rc hok
  obtain ⟨l', hl', hdec⟩ := AllPrec.exists_of_mem (S10b_of_inv h hf) hrp
  rcases hdec with ⟨r', hdec⟩ | ⟨r', hr', hm⟩
  · have := h.1.one hone r r' rc .blocked .ok hrev (hl'.subset hdec)
    cases this
  · exact ⟨r', hl'.subset hr', hm⟩

/-- With fresh spend nonces, two RP sessions never share a spend context (unless two tags
collided), so two refund decisions on one receipt come from one session, which decides once.
This gives S10 under `FIX_ZERO_DEFAULT` with `FIX_SPEND_NONCE` in place of `FIX_ONE_UPDATE`. -/
theorem S10_of_inv_nonce (h : Inv fx keyOf mk s q) (hf : q.forged = false)
    (hc : q.collided = false) (hzero : fx.zeroDefault = true) (hnonce : fx.spendNonce = true) :
    S10 keyOf mk s.log := by
  intro r r1 rc hrev hok
  have hrp := h.1.zero hzero r1 rc hok
  obtain ⟨l', hl', hdec⟩ := AllPrec.exists_of_mem (S10b_of_inv h hf) hrp
  rcases hdec with ⟨r', hdec⟩ | ⟨r', hr', hm⟩
  swap
  · exact ⟨r', hl'.subset hr', hm⟩
  exfalso
  have g := good_of_inv h hf
  have hn : NoColl fx s q := h.2.1.resolve_left (by simp [hc])
  obtain ⟨sid1, ss1, hs1, hp1⟩ := h.1.dsess r rc .blocked hrev
  obtain ⟨sid2, ss2, hs2, hp2⟩ := h.1.dsess r' rc .ok (hl'.subset hdec)
  have hne : sid1 ≠ sid2 := by
    rintro rfl
    rw [hs1, Option.some.injEq] at hs2
    subst hs2
    rw [hp1] at hp2
    cases hp2
  have ht1 := g.ver sid1 ss1 rc hs1 (Or.inr ⟨_, hp1⟩)
  have ht2 := g.ver sid2 ss2 rc hs2 (Or.inr ⟨_, hp2⟩)
  have hsc : ss1.sc = ss2.sc := by
    have := (hn.inj _ ht1 _ ht2 rfl).2
    simp only [Msg.receipt.injEq] at this
    exact this.1
  obtain ⟨hn1, -, hsp1⟩ := h.1.sess sid1 ss1 hs1
  obtain ⟨hn2, -, hsp2⟩ := h.1.sess sid2 ss2 hs2
  have := (hn.inj _ hsp1 _ hsp2 hsc).2
  simp only [Msg.spend.injEq] at this
  rw [hn1, hn2] at this
  simp [nonceOf, hnonce] at this
  exact hne this.1

end MoleGames.Moderation
