import MoleGames.Moderation.Step

/-!
# Which queries add accepted presentations

Used by the composed game (`MoleGames.Composed`), which ties the Moderators' moderation log to
their credential log: only a presentation adds an accepted presentation, and it adds exactly one
when it returns a receipt.
-/

open OracleComp OracleSpec

namespace MoleGames.Moderation

variable {M R N T I K : Type} [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]
variable (sch : AuthScheme I K (Msg R N T) T) (ks : I → K) (fx : Fixes) (keyOf : R → I) (mk : I → M)

/-- Only a presentation adds accepted presentations to the log. -/
theorem presNfs_frame (t : Query M R N T) (ht : ∀ r n o sc nf d, t ≠ .present r n o sc nf d)
    (s : ModState R N T) (q : MState I R N T)
    (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((modImpl fx keyOf mk t).run s)).run q)) :
    presNfs z.1.2.log = presNfs s.log := by
  cases t with
  | present r n o sc nf d => exact absurd rfl (ht r n o sc nf d)
  | challenge r => simp [modImpl, challengeImpl] at hz; subst_hz; rfl
  | accept sid rc =>
    simp only [modImpl, acceptImpl] at hz
    rcases hs : s.sessions sid with _ | ss <;> simp [hs] at hz
    · subst_hz; rfl
    · split_ifs at hz <;> simp at hz
      all_goals first | (subst_hz; simp) | (split_ifs at hz <;> simp at hz <;> subst_hz <;> simp)
  | refund sid st =>
    rcases hs : s.sessions sid with _ | ss
    · simp [modImpl, refundImpl, hs] at hz; subst_hz; rfl
    rcases hph : ss.phase with _ | rc | _
    · simp [modImpl, refundImpl, hs, hph] at hz; subst_hz; rfl
    swap
    · simp [modImpl, refundImpl, hs, hph] at hz; subst_hz; rfl
    by_cases hdu : fx.oneUpdate = true ∧ rc ∈ s.decided
    · simp [modImpl, refundImpl, hs, hph, hdu.1, hdu.2] at hz; subst_hz; rfl
    simp [modImpl, refundImpl, hs, hph, hdu] at hz
    subst_hz; simp
  | finalize m rc st t =>
    rcases hp : s.pending.find? (fun p => decide (mk (keyOf p.1) = m) && decide (p.2 = rc)) with
      _ | p
    · simp [modImpl, finalizeImpl, hp] at hz; subst_hz; rfl
    by_cases hv : sch.verify ks q.tagged (keyOf p.1) (Msg.refund st rc) t = true
    · simp [modImpl, finalizeImpl, hp, hv] at hz; subst_hz; simp
    · simp [modImpl, finalizeImpl, hp, hv] at hz; subst_hz; rfl
  | finalizeDefault m rc =>
    rcases hp : s.pending.find? (fun p => decide (mk (keyOf p.1) = m) && decide (p.2 = rc)) with
      _ | p
    · simp [modImpl, finalizeDefaultImpl, hp] at hz; subst_hz; rfl
    · simp [modImpl, finalizeDefaultImpl, hp] at hz; subst_hz; simp
  | corrupt r => simp [modImpl, corruptImpl] at hz; subst_hz; simp
  | forge r m =>
    by_cases hl : leakedB keyOf s.log (keyOf r) = true
    · simp [modImpl, forgeImpl, hl] at hz; subst_hz; rfl
    · simp [modImpl, forgeImpl, hl] at hz; subst_hz; rfl

/-- A presentation either returns a receipt and logs exactly one accepted presentation, or is
rejected and changes nothing. -/
theorem presNfs_present (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (d : Bool)
    (s : ModState R N T) (q : MState I R N T)
    (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks)
      ((presentImpl fx keyOf mk r n o sc nf d).run s)).run q)) :
    (∃ rc, z.1.1 = .receipt rc ∧ presNfs z.1.2.log = (r, nf) :: presNfs s.log) ∨
      (z.1.1 = .rejected ∧ z.1.2 = s) := by
  by_cases h1 : o = originOf fx r ∧ nfUsed keyOf mk s.usedNf (mk (keyOf r)) nf = false
  · obtain ⟨rfl, hnf⟩ := h1
    by_cases hv : sch.verify ks q.tagged (keyOf r) (Msg.spend n (originOf fx r)) sc = true
    · cases d
      · simp [presentImpl, hnf, hv] at hz
        subst_hz
        exact Or.inl ⟨_, rfl, by simp⟩
      · simp [presentImpl, hnf, hv] at hz
        subst_hz
        exact Or.inl ⟨_, rfl, by simp⟩
    · simp [presentImpl, hnf, hv] at hz
      subst_hz
      exact Or.inr ⟨rfl, rfl⟩
  · simp [presentImpl, h1] at hz
    subst_hz
    exact Or.inr ⟨rfl, rfl⟩

end MoleGames.Moderation
