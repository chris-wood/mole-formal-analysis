import MoleGames.Credential.Defs

/-!
# The credential invariant

`Inv s q` relates the Moderator's state to the VOLE-ACT game state. Every query preserves it.
S4 follows from it unless the one-more flag is raised, and S6 unless the honest-forgery flag is
raised.
-/

open OracleComp OracleSpec

namespace MoleGames.Credential

variable {SK Req Resp Ctx Nf Pres : Type} [DecidableEq Nf] [DecidableEq Req]

/-- The credential invariant. -/
structure Inv (s : CredState Req Ctx Nf) (q : AState Req Nf) : Prop where
  okc : q.okIssued = okCount s.log
  nodup : (presNfs s.log).Nodup
  used : ∀ nf ∈ presNfs s.log, nf ∈ s.used
  acc : ∀ nf ∈ presNfs s.log, nf ∈ q.accepted
  bound : q.oneMore = true ∨ q.accepted.dedup.length ≤ q.okIssued
  hon : ∀ req nf, Event.credRequested req nf ∈ s.log → (req, nf) ∈ q.honest
  okr : ∀ req ∈ q.okReqs, Event.credIssued req .ok ∈ s.log
  s6 : q.honestForged = true ∨ ∀ r nf, (r, nf) ∈ q.honest → nf ∈ q.accepted → r ∈ q.okReqs

omit [DecidableEq Nf] [DecidableEq Req] in
@[simp] theorem presNfs_cons (e : Event Req Ctx Nf) (l : List (Event Req Ctx Nf)) :
    presNfs (e :: l) = (match e with | .presAccept _ nf => [nf] | _ => []) ++ presNfs l := by
  cases e <;> rfl

omit [DecidableEq Nf] [DecidableEq Req] in
@[simp] theorem okCount_cons (e : Event Req Ctx Nf) (l : List (Event Req Ctx Nf)) :
    okCount (e :: l) = (match e with | .credIssued _ .ok => 1 | _ => 0) + okCount l := by
  rcases e with ⟨_, _ | _⟩ | _ | _ <;> simp [okCount]
  omega

omit [DecidableEq Nf] [DecidableEq Req] in
theorem mem_presNfs {l : List (Event Req Ctx Nf)} {ctx : Ctx} {nf : Nf}
    (h : Event.presAccept ctx nf ∈ l) : nf ∈ presNfs l :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem inv_init :
    Inv (⟨[], []⟩ : CredState Req Ctx Nf) (⟨0, [], false, [], [], false⟩ : AState Req Nf) :=
  ⟨by simp [okCount], by simp [presNfs], by simp [presNfs], by simp [presNfs], by simp,
    by simp, by simp, by simp⟩

theorem inv_step (sch : ActScheme SK Req Resp Ctx Nf Pres) (sk : SK)
    (t : Query Req Ctx Nf Pres) (s : CredState Req Ctx Nf) (q : AState Req Nf) (h : Inv s q)
    (z : (Answer Req Resp × CredState Req Ctx Nf) × AState Req Nf)
    (hz : z ∈ support ((simulateQ (actImpl sch sk) ((credImpl t).run s)).run q)) :
    Inv z.1.2 z.2 := by
  cases t with
  | issue req st =>
    simp [credImpl, aask, actImpl] at hz
    obtain ⟨r, -, rfl⟩ := hz
    refine ⟨?_, by simpa using h.nodup, by simpa using h.used, by simpa using h.acc, ?_,
      ?_, ?_, ?_⟩
    · cases st <;> simp [h.okc]
      omega
    · rcases h.bound with hb | hb
      · exact Or.inl hb
      · right; cases st <;> simp <;> omega
    · intro r nf hr
      simp only [List.mem_cons, reduceCtorEq, false_or] at hr
      exact h.hon r nf hr
    · intro r hr
      cases st
      · simp only [↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h.okr r hr)
      · simp only [reduceCtorEq, ↓reduceIte] at hr
        exact List.mem_cons_of_mem _ (h.okr r hr)
    · rcases h.s6 with hf | hf
      · exact Or.inl hf
      right
      intro r nf hr ha
      have := hf r nf hr ha
      cases st
      · simp only [↓reduceIte]; exact List.mem_cons_of_mem _ this
      · simpa using this
  | present ctx nf pres =>
    by_cases hu : nf ∈ s.used
    · simp [credImpl, hu] at hz; subst hz; exact h
    by_cases hv : sch.verify sk ctx nf pres = true
    · simp [credImpl, aask, actImpl, hu, hv] at hz
      subst hz
      refine ⟨by simpa using h.okc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · intro r n hr
        simp only [List.mem_cons, reduceCtorEq, false_or] at hr
        exact h.hon r n hr
      · intro r hr
        exact List.mem_cons_of_mem _ (h.okr r hr)
      · by_cases hf : q.honestForged = true
        · left; simp [hf]
        by_cases he : ∃ e ∈ q.honest, e.2 = nf ∧ e.1 ∉ q.okReqs
        · left; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr he
        right
        have hold := h.s6.resolve_left hf
        intro r n hr ha
        rcases List.mem_cons.mp ha with rfl | ha
        · by_contra hn
          exact he ⟨(r, n), hr, rfl, hn⟩
        · exact hold r n hr ha
    · simp [credImpl, aask, actImpl, hu, hv] at hz; subst hz; exact h
  | honestRequest =>
    simp [credImpl, aask, actImpl] at hz
    obtain ⟨r, nf, -, rfl⟩ := hz
    refine ⟨by simpa using h.okc, by simpa using h.nodup, by simpa using h.used,
      by simpa using h.acc, h.bound, ?_, ?_, ?_⟩
    · intro r' n' hr
      simp only [List.mem_cons, Event.credRequested.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩ | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.hon r' n' hr)
    · intro r' hr
      exact List.mem_cons_of_mem _ (h.okr r' hr)
    · by_cases hf : q.honestForged = true
      · left; simp [hf]
      by_cases ha : nf ∈ q.accepted
      · left; simp [ha]
      right
      have hold := h.s6.resolve_left hf
      intro r' n' hr hacc
      rcases List.mem_cons.mp hr with he | hr
      · cases he; exact absurd hacc ha
      · exact hold r' n' hr hacc

/-- S4 holds in any state satisfying the invariant, unless the one-more flag is raised. -/
theorem S4_of_inv {s : CredState Req Ctx Nf} {q : AState Req Nf} (h : Inv s q)
    (hq : q.oneMore = false) : S4 s.log := by
  have hb := h.bound.resolve_left (by simp [hq])
  have hsub : presNfs s.log ⊆ q.accepted.dedup := fun nf hnf => List.mem_dedup.mpr (h.acc nf hnf)
  have := (h.nodup.subperm hsub).length_le
  unfold S4 presCount
  have := h.okc
  omega

/-- S6 holds in any state satisfying the invariant, unless the honest-forgery flag is
raised. -/
theorem S6_of_inv {s : CredState Req Ctx Nf} {q : AState Req Nf} (h : Inv s q)
    (hq : q.honestForged = false) : S6 s.log := by
  intro r nf ctx hr ha
  exact h.okr r (h.s6.resolve_left (by simp [hq]) r nf (h.hon r nf hr)
    (h.acc nf (mem_presNfs ha)))

end MoleGames.Credential
