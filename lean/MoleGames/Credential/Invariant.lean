import MoleGames.Credential.Defs

/-!
# The credential invariant

`Inv s q` relates the Moderators' state to the VOLE-ACT game state. Each VOLE-ACT state change
preserves it (`inv_issue`, `inv_verify`, `inv_accept`, `inv_honest`, `inv_leak`), so every query
does (`inv_step`). S4 follows from it unless the one-more flag is raised, and S6 unless the
honest-forgery flag is raised.

The state-change lemmas are stated on states rather than on handlers so that the composed game
(`MoleGames.Composed`) can reuse them.
-/

open OracleComp OracleSpec

namespace MoleGames.Credential

variable {M SK Req Resp Ctx Nf Pres : Type} [DecidableEq M] [DecidableEq Nf] [DecidableEq Req]

/-- The credential invariant. -/
structure Inv (s : CredState M Req Ctx Nf) (q : AState M Req Nf) : Prop where
  okr : q.okReqs = okList s.log
  lk : ∀ m, m ∈ q.leaked ↔ Event.corruptModerator m ∈ s.log
  nodup : (presNfs s.log).Nodup
  used : ∀ p ∈ presNfs s.log, p ∈ s.used
  acc : ∀ p ∈ presNfs s.log, p ∈ q.accepted
  bound : q.oneMore = true ∨
    ∀ m, m ∉ q.leaked → (at_ q.accepted m).dedup.length ≤ countAt q.okReqs m
  hon : ∀ m req nf, Event.credRequested m req nf ∈ s.log → (m, req, nf) ∈ q.honest
  s6 : q.honestForged = true ∨ ∀ m req nf, m ∉ q.leaked → (m, req, nf) ∈ q.honest →
    (m, nf) ∈ q.accepted → (m, req) ∈ q.okReqs

section LogFacts

omit [DecidableEq M] [DecidableEq Nf] [DecidableEq Req]

@[simp] theorem presNfs_cons (e : Event M Req Ctx Nf) (l : List (Event M Req Ctx Nf)) :
    presNfs (e :: l) = (match e with | .presAccept m _ nf => [(m, nf)] | _ => []) ++ presNfs l := by
  cases e <;> rfl

@[simp] theorem okList_cons (e : Event M Req Ctx Nf) (l : List (Event M Req Ctx Nf)) :
    okList (e :: l) = (match e with | .credIssued m req .ok => [(m, req)] | _ => []) ++ okList l := by
  rcases e with ⟨_, _, _ | _⟩ | _ | _ | _ <;> rfl

@[simp] theorem presNfs_nil : presNfs ([] : List (Event M Req Ctx Nf)) = [] := rfl
@[simp] theorem okList_nil : okList ([] : List (Event M Req Ctx Nf)) = [] := rfl

theorem mem_presNfs {l : List (Event M Req Ctx Nf)} {m : M} {ctx : Ctx} {nf : Nf}
    (h : Event.presAccept m ctx nf ∈ l) : (m, nf) ∈ presNfs l :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem mem_okList {l : List (Event M Req Ctx Nf)} {m : M} {req : Req} :
    (m, req) ∈ okList l ↔ Event.credIssued m req .ok ∈ l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rcases e with ⟨_, _, _ | _⟩ | _ | _ | _ <;> simp_all

end LogFacts

section Counting

omit [DecidableEq Nf] [DecidableEq Req]

theorem countAt_le_of_subperm {X : Type} [DecidableEq X] {l : List (M × X)} {m : M}
    {k : List X} (hnd : l.Nodup) (hsub : ∀ p ∈ l, p.1 = m → p.2 ∈ k) :
    countAt l m ≤ k.dedup.length := by
  unfold countAt
  have hnd' : ((l.filter fun p => decide (p.1 = m)).map Prod.snd).Nodup := by
    refine (hnd.filter _).map_on ?_
    intro a ha b hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hab
  have hs : (l.filter fun p => decide (p.1 = m)).map Prod.snd ⊆ k.dedup := by
    intro x hx
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨p, ⟨hp, hpm⟩, rfl⟩ := hx
    exact List.mem_dedup.mpr (hsub p hp hpm)
  simpa using (hnd'.subperm hs).length_le

end Counting

section Steps

variable {s : CredState M Req Ctx Nf} {q : AState M Req Nf}

theorem inv_issue (h : Inv s q) (m : M) (req : Req) (st : CState) :
    Inv { s with log := .credIssued m req st :: s.log } (q.afterIssue m req st) := by
  refine ⟨?_, ?_, by simpa using h.nodup, by simpa using h.used,
    by cases st <;> simpa [AState.afterIssue] using h.acc, ?_, ?_, ?_⟩
  · cases st <;> simp [AState.afterIssue, h.okr]
  · intro m'; simpa [AState.afterIssue] using h.lk m'
  · rcases h.bound with hb | hb
    · exact Or.inl hb
    · right
      intro m' hm'
      have := hb m' (by cases st <;> simpa [AState.afterIssue] using hm')
      cases st
      · simp only [AState.afterIssue, ↓reduceIte, countAt, List.filter_cons] at this ⊢
        split_ifs <;> simp <;> omega
      · simpa [AState.afterIssue] using this
  · intro m' r nf hr
    simp only [List.mem_cons, reduceCtorEq, false_or] at hr
    exact h.hon m' r nf hr
  · rcases h.s6 with hf | hf
    · exact Or.inl hf
    right
    intro m' r nf hm hr ha
    have := hf m' r nf (by simpa [AState.afterIssue] using hm) hr ha
    cases st <;> simp [AState.afterIssue, this]

/-- A verification changes only the VOLE-ACT side. -/
theorem inv_verify (h : Inv s q) (m : M) (nf : Nf) (b : Bool) : Inv s (q.afterVerify m nf b) := by
  cases b
  · simpa [AState.afterVerify] using h
  refine ⟨by simpa [AState.afterVerify] using h.okr, by simpa [AState.afterVerify] using h.lk,
    h.nodup, h.used, ?_, ?_, by simpa [AState.afterVerify] using h.hon, ?_⟩
  · intro p hp
    simp only [AState.afterVerify, ↓reduceIte, List.mem_cons]
    exact Or.inr (h.acc p hp)
  · by_cases hb : m ∉ q.leaked ∧ countAt q.okReqs m < (at_ ((m, nf) :: q.accepted) m).dedup.length
    · left; simp [AState.afterVerify, hb]
    rcases h.bound with hb' | hb'
    · left; simp [AState.afterVerify, hb']
    right
    intro m' hm'
    simp only [AState.afterVerify, ↓reduceIte] at hm' ⊢
    by_cases hmm : m' = m
    · subst hmm
      by_contra hlt
      exact hb ⟨hm', by omega⟩
    · have := hb' m' hm'
      simpa [at_, List.filter_cons, Ne.symm hmm] using this
  · by_cases hf : q.honestForged = true
    · left; simp [AState.afterVerify, hf]
    by_cases he : m ∉ q.leaked ∧ ∃ e ∈ q.honest, e.1 = m ∧ e.2.2 = nf ∧ (m, e.2.1) ∉ q.okReqs
    · left; simp only [AState.afterVerify, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; exact Or.inr he
    right
    have hold := h.s6.resolve_left hf
    intro m' r n hm hr ha
    simp only [AState.afterVerify, ↓reduceIte, List.mem_cons, Prod.mk.injEq] at hm hr ha ⊢
    rcases ha with ⟨rfl, rfl⟩ | ha
    · by_contra hn
      exact he ⟨hm, (m', r, n), hr, rfl, rfl, hn⟩
    · exact hold m' r n hm hr ha

/-- The Moderators record an accepted presentation of a nullifier new at that Moderator, once
VOLE-ACT has accepted it. -/
theorem inv_record (h : Inv s q) (m : M) (ctx : Ctx) (nf : Nf) (hu : (m, nf) ∉ s.used)
    (hacc : (m, nf) ∈ q.accepted) :
    Inv { s with used := (m, nf) :: s.used, log := .presAccept m ctx nf :: s.log } q := by
  refine ⟨by simpa using h.okr, by simpa using h.lk, ?_, ?_, ?_, h.bound, ?_, h.s6⟩
  · simp only [presNfs_cons, List.singleton_append, List.nodup_cons]
    exact ⟨fun hin => hu (h.used _ hin), h.nodup⟩
  · simp only [presNfs_cons, List.singleton_append, List.mem_cons]
    rintro x (rfl | hx)
    · exact Or.inl rfl
    · exact Or.inr (h.used x hx)
  · simp only [presNfs_cons, List.singleton_append, List.mem_cons]
    rintro x (rfl | hx)
    · exact hacc
    · exact h.acc x hx
  · intro m' r n hr
    simp only [List.mem_cons, reduceCtorEq, false_or] at hr
    exact h.hon m' r n hr

/-- An accepted presentation of a nullifier new at that Moderator. -/
theorem inv_accept (h : Inv s q) (m : M) (ctx : Ctx) (nf : Nf) (hu : (m, nf) ∉ s.used) :
    Inv { s with used := (m, nf) :: s.used, log := .presAccept m ctx nf :: s.log }
      (q.afterVerify m nf true) :=
  inv_record (inv_verify h m nf true) m ctx nf hu (by simp [AState.afterVerify])

theorem inv_honest (h : Inv s q) (m : M) (e : Req × Nf) :
    Inv { s with log := .credRequested m e.1 e.2 :: s.log } (q.afterHonest m e) := by
  refine ⟨by simpa [AState.afterHonest] using h.okr, ?_, by simpa using h.nodup,
    by simpa using h.used, by simpa [AState.afterHonest] using h.acc,
    by simpa [AState.afterHonest] using h.bound, ?_, ?_⟩
  · intro m'; simpa [AState.afterHonest] using h.lk m'
  · intro m' r' n' hr
    simp only [List.mem_cons, Event.credRequested.injEq] at hr
    simp only [AState.afterHonest, List.mem_cons, Prod.mk.injEq]
    rcases hr with ⟨rfl, rfl, rfl⟩ | hr
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (h.hon m' r' n' hr)
  · by_cases hf : q.honestForged = true
    · left; simp [AState.afterHonest, hf]
    by_cases ha : m ∉ q.leaked ∧ (m, e.2) ∈ q.accepted
    · left; simp [AState.afterHonest, ha]
    right
    have hold := h.s6.resolve_left hf
    intro m' r' n' hm hr hacc
    simp only [AState.afterHonest, List.mem_cons, Prod.mk.injEq] at hm hr hacc ⊢
    rcases hr with ⟨rfl, rfl, rfl⟩ | hr
    · exact absurd ⟨hm, hacc⟩ ha
    · exact hold m' r' n' hm hr hacc

theorem inv_leak (h : Inv s q) (m : M) :
    Inv { s with log := .corruptModerator m :: s.log } (q.afterLeak m) := by
  refine ⟨by simpa [AState.afterLeak] using h.okr, ?_, by simpa using h.nodup,
    by simpa using h.used, by simpa [AState.afterLeak] using h.acc, ?_, ?_, ?_⟩
  · intro m'
    simp only [AState.afterLeak, List.mem_cons, Event.corruptModerator.injEq]
    rw [h.lk m']
  · rcases h.bound with hb | hb
    · exact Or.inl hb
    · right; intro m' hm'
      simp only [AState.afterLeak, List.mem_cons, not_or] at hm' ⊢
      exact hb m' hm'.2
  · intro m' r n hr
    simp only [List.mem_cons, reduceCtorEq, false_or] at hr
    exact h.hon m' r n hr
  · rcases h.s6 with hf | hf
    · exact Or.inl hf
    · right; intro m' r n hm
      simp only [AState.afterLeak, List.mem_cons, not_or] at hm ⊢
      exact hf m' r n hm.2

end Steps

theorem inv_init : Inv (⟨[], []⟩ : CredState M Req Ctx Nf) (AState.init : AState M Req Nf) :=
  ⟨by simp [AState.init], by simp [AState.init], by simp, by simp, by simp,
    Or.inr fun m _ => by simp [AState.init, at_, countAt], by simp, by simp [AState.init]⟩

theorem inv_step (sch : ActScheme M SK Req Resp Ctx Nf Pres) (sks : M → SK)
    (t : Query M Req Ctx Nf Pres) (s : CredState M Req Ctx Nf) (q : AState M Req Nf)
    (h : Inv s q) (z : (Answer SK Req Resp × CredState M Req Ctx Nf) × AState M Req Nf)
    (hz : z ∈ support ((simulateQ (actImpl sch sks) ((credImpl t).run s)).run q)) :
    Inv z.1.2 z.2 := by
  cases t with
  | issue m req st =>
    simp [credImpl, issueImpl, aask, actImpl] at hz
    obtain ⟨r, -, rfl⟩ := hz
    exact inv_issue h m req st
  | present m ctx nf pres =>
    by_cases hu : (m, nf) ∈ s.used
    · simp [credImpl, presentImpl, hu] at hz; subst hz; exact h
    by_cases hv : sch.verify (sks m) ctx nf pres = true
    · simp [credImpl, presentImpl, aask, actImpl, hu, hv] at hz
      subst hz
      exact inv_accept h m ctx nf hu
    · simp [credImpl, presentImpl, aask, actImpl, hu, hv] at hz
      subst hz
      exact inv_verify h m nf false
  | honestRequest m =>
    simp [credImpl, honestImpl, aask, actImpl] at hz
    obtain ⟨r, nf, -, rfl⟩ := hz
    exact inv_honest h m (r, nf)
  | corruptMod m =>
    simp [credImpl, corruptImpl, aask, actImpl] at hz
    subst hz
    exact inv_leak h m

/-- S4 holds in any state satisfying the invariant, unless the one-more flag is raised. -/
theorem S4_of_inv {s : CredState M Req Ctx Nf} {q : AState M Req Nf} (h : Inv s q)
    (hq : q.oneMore = false) : S4 s.log := by
  intro m
  by_cases hc : Event.corruptModerator m ∈ s.log
  · exact Or.inr hc
  left
  have hb := h.bound.resolve_left (by simp [hq]) m (fun hm => hc ((h.lk m).mp hm))
  have hle : presCount s.log m ≤ (at_ q.accepted m).dedup.length := by
    refine countAt_le_of_subperm h.nodup fun p hp hpm => ?_
    simp only [at_, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨p, ⟨h.acc p hp, hpm⟩, rfl⟩
  unfold okCount
  rw [← h.okr]
  omega

/-- S6 holds in any state satisfying the invariant, unless the honest-forgery flag is
raised. -/
theorem S6_of_inv {s : CredState M Req Ctx Nf} {q : AState M Req Nf} (h : Inv s q)
    (hq : q.honestForged = false) : S6 s.log := by
  intro m r nf ctx hr ha
  by_cases hc : Event.corruptModerator m ∈ s.log
  · exact Or.inr hc
  left
  have := h.s6.resolve_left (by simp [hq]) m r nf (fun hm => hc ((h.lk m).mp hm))
    (h.hon m r nf hr) (h.acc _ (mem_presNfs ha))
  rw [h.okr] at this
  exact mem_okList.mp this

end MoleGames.Credential
