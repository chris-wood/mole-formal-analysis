import MoleGames.Credential.Defs

/-!
# The credential invariant

`Inv s q` relates the Moderator's state to the VOLE-ACT game state. Every query preserves it,
and S4 follows from it unless the one-more flag is raised.
-/

open OracleComp OracleSpec

namespace MoleGames.Credential

variable {SK Req Resp Ctx Nf Pres : Type} [DecidableEq Nf]

/-- The credential invariant. -/
structure Inv (s : CredState Req Ctx Nf) (q : AState Nf) : Prop where
  okc : q.okIssued = okCount s.log
  nodup : (presNfs s.log).Nodup
  used : ∀ nf ∈ presNfs s.log, nf ∈ s.used
  acc : ∀ nf ∈ presNfs s.log, nf ∈ q.accepted
  bound : q.oneMore = true ∨ q.accepted.dedup.length ≤ q.okIssued

@[simp] theorem presNfs_cons (e : Event Req Ctx Nf) (l : List (Event Req Ctx Nf)) :
    presNfs (e :: l) = (match e with | .presAccept _ nf => [nf] | _ => []) ++ presNfs l := by
  cases e <;> rfl

@[simp] theorem okCount_cons (e : Event Req Ctx Nf) (l : List (Event Req Ctx Nf)) :
    okCount (e :: l) = (match e with | .credIssued _ .ok => 1 | _ => 0) + okCount l := by
  rcases e with ⟨_, _ | _⟩ | _ <;> simp [okCount]
  omega

theorem inv_init : Inv (⟨[], []⟩ : CredState Req Ctx Nf) (⟨0, [], false⟩ : AState Nf) :=
  ⟨by simp [okCount], by simp [presNfs], by simp [presNfs], by simp [presNfs], by simp⟩

theorem inv_step (sch : ActScheme SK Req Resp Ctx Nf Pres) (sk : SK)
    (t : Query Req Ctx Nf Pres) (s : CredState Req Ctx Nf) (q : AState Nf) (h : Inv s q)
    (z : (Answer Resp × CredState Req Ctx Nf) × AState Nf)
    (hz : z ∈ support ((simulateQ (actImpl sch sk) ((credImpl t).run s)).run q)) :
    Inv z.1.2 z.2 := by
  cases t with
  | issue req st =>
    simp [credImpl, aask, actImpl] at hz
    obtain ⟨r, -, rfl⟩ := hz
    refine ⟨?_, by simpa using h.nodup, by simpa using h.used, by simpa using h.acc, ?_⟩
    · cases st <;> simp [h.okc]
      omega
    · rcases h.bound with hb | hb
      · exact Or.inl hb
      · right; cases st <;> simp <;> omega
  | present ctx nf pres =>
    by_cases hu : nf ∈ s.used
    · simp [credImpl, hu] at hz; subst hz; exact h
    by_cases hv : sch.verify sk ctx nf pres = true
    · simp [credImpl, aask, actImpl, hu, hv] at hz
      subst hz
      refine ⟨by simpa using h.okc, ?_, ?_, ?_, ?_⟩
      · simp only [presNfs_cons, List.singleton_append, List.nodup_cons]
        exact ⟨fun hin => hu (h.used nf hin), h.nodup⟩
      · simp only [presNfs_cons, List.singleton_append, List.mem_cons]
        rintro x (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (h.used x hx)
      · simp only [presNfs_cons, List.singleton_append, List.mem_cons]
        rintro x (rfl | hx)
        · exact Or.inl rfl
        · exact Or.inr (h.acc x hx)
      · by_cases hb : q.okIssued < (nf :: q.accepted).dedup.length
        · left; simp [hb]
        · right; simpa using hb
    · simp [credImpl, aask, actImpl, hu, hv] at hz; subst hz; exact h

/-- S4 holds in any state satisfying the invariant, unless the one-more flag is raised. -/
theorem S4_of_inv {s : CredState Req Ctx Nf} {q : AState Nf} (h : Inv s q)
    (hq : q.oneMore = false) : S4 s.log := by
  have hb := h.bound.resolve_left (by simp [hq])
  have hsub : presNfs s.log ⊆ q.accepted.dedup := fun nf hnf => List.mem_dedup.mpr (h.acc nf hnf)
  have := (h.nodup.subperm hsub).length_le
  unfold S4 presCount
  have := h.okc
  omega

end MoleGames.Credential
