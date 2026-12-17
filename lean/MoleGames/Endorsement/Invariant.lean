import MoleGames.Endorsement.Defs

/-!
# The endorsement invariant

`Inv` relates the honest parties' state to the VOLE-IHAT game state. Every query preserves it.
S1/S2 follow from it unless the one-more flag is raised, and S3 unless the malleability flag
is raised, given that `challenge_digest` is injective.
-/

open OracleComp OracleSpec

namespace MoleGames.Endorsement

variable {SK PK CK Cm Sig Ctx Dig Nf Prf Mod Breq : Type}
  [DecidableEq Ctx] [DecidableEq Dig] [DecidableEq Nf] [DecidableEq Mod] [DecidableEq Breq]

/-- The endorsement invariant. -/
structure Inv (L : ℕ) (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)
    (s : EState Mod Breq Nf) (q : IState CK Ctx Dig Nf) : Prop where
  grants : q.grants = grantCount s.log
  nodup : ∀ m, (acceptsAt s.log m).Nodup
  used : ∀ m nf, nf ∈ acceptsAt s.log m → (m, nf) ∈ s.used
  acc : ∀ m nf breq, Event.redeemAccept m nf breq ∈ s.log →
    (ctxRed m, nf, digest m breq) ∈ q.accepted
  hon : ∀ j m nf breq, Event.clientRedeem j m nf breq ∈ s.log →
    (ctxRed m, nf, digest m breq) ∈ q.honest
  bound : q.oneMore = true ∨ ∀ ctx, (acceptedAt q.accepted ctx).length ≤ L * q.grants
  uniq : q.malleated = true ∨
    ((∀ h1 ∈ q.honest, ∀ h2 ∈ q.honest, h1.2.1 = h2.2.1 → h1 = h2) ∧
      ∀ a ∈ q.accepted, ∀ h ∈ q.honest, a.2.1 = h.2.1 → a = h)

@[simp] theorem acceptsAt_cons (e : Event Mod Breq Nf) (l : List (Event Mod Breq Nf)) (m : Mod) :
    acceptsAt (e :: l) m =
      (match e with | .redeemAccept m' nf _ => if m' = m then [nf] else [] | _ => []) ++
        acceptsAt l m := by
  rcases e with _ | _ | ⟨m', nf, _⟩
  · rfl
  · rfl
  · by_cases h : m' = m <;> simp [acceptsAt, h]

@[simp] theorem grantCount_cons (e : Event Mod Breq Nf) (l : List (Event Mod Breq Nf)) :
    grantCount (e :: l) = (match e with | .anchorSigned => 1 | _ => 0) + grantCount l := by
  cases e <;> simp [grantCount]
  omega

theorem mem_acceptsAt {l : List (Event Mod Breq Nf)} {m : Mod} {nf : Nf} :
    nf ∈ acceptsAt l m ↔ ∃ breq, Event.redeemAccept m nf breq ∈ l := by
  induction l with
  | nil => simp [acceptsAt]
  | cons e l ih =>
    rcases e with _ | _ | ⟨m', nf', b⟩
    · simp [ih]
    · simp [ih]
    · by_cases h : m' = m
      · subst h; simp [ih]; aesop
      · simp [h, ih]; aesop

theorem acceptedAt_cons_ne {acc : List (Ctx × Nf × Dig)} {c ctx : Ctx} {nf : Nf} {d : Dig}
    (h : c ≠ ctx) : acceptedAt ((c, nf, d) :: acc) ctx = acceptedAt acc ctx := by
  simp [acceptedAt, h]

theorem inv_init (L : ℕ) (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig) :
    Inv L ctxRed digest (⟨[], []⟩ : EState Mod Breq Nf) (IState.init : IState CK Ctx Dig Nf) := by
  refine ⟨by simp [IState.init, grantCount], by simp [acceptsAt], by simp [acceptsAt],
    by simp, by simp, Or.inr (by simp [IState.init, acceptedAt]), Or.inr (by simp [IState.init])⟩

variable (L : ℕ) (sch : IhatScheme SK PK CK Cm Sig Ctx Dig Nf Prf) (sk : SK) (pk : PK)
  (ctxRed : Mod → Ctx) (digest : Mod → Breq → Dig)

/-- Facts of the invariant that only read the log and the counters, for a step that adds an
`anchorSigned` event and one endorsement. -/
theorem inv_anchorSigned {s : EState Mod Breq Nf} {q : IState CK Ctx Dig Nf}
    (h : Inv L ctxRed digest s q) (cl : List CK) :
    Inv L ctxRed digest { s with log := .anchorSigned :: s.log }
      { q with clients := cl, grants := q.grants + 1 } := by
  refine ⟨?_, fun m => by simpa using h.nodup m, fun m nf hm => h.used m nf (by simpa using hm),
    fun m nf breq he => h.acc m nf breq (by simpa using he),
    fun j m nf breq he => h.hon j m nf breq (by simpa using he), ?_, h.uniq⟩
  · simp [h.grants]; omega
  · rcases h.bound with hb | hb
    · exact Or.inl hb
    · exact Or.inr fun ctx => (hb ctx).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem inv_grant (c : Cm) (s : EState Mod Breq Nf) (q : IState CK Ctx Dig Nf)
    (h : Inv L ctxRed digest s q) z
    (hz : z ∈ support ((simulateQ (ihatImpl L sch sk pk)
      ((endImpl (Sig := Sig) (Prf := Prf) ctxRed digest (.grant c)).run s)).run q)) :
    Inv L ctxRed digest z.1.2 z.2 := by
  simp [endImpl, iask, ihatImpl] at hz
  obtain ⟨x, -, rfl⟩ := hz
  exact inv_anchorSigned L ctxRed digest h q.clients

theorem inv_enroll (s : EState Mod Breq Nf) (q : IState CK Ctx Dig Nf)
    (h : Inv L ctxRed digest s q) z
    (hz : z ∈ support ((simulateQ (ihatImpl L sch sk pk)
      ((endImpl (Sig := Sig) (Cm := Cm) (Prf := Prf) ctxRed digest .enroll).run s)).run q)) :
    Inv L ctxRed digest z.1.2 z.2 := by
  simp [endImpl, iask, ihatImpl] at hz
  obtain ⟨x, -, rfl⟩ := hz
  exact inv_anchorSigned L ctxRed digest h _

theorem inv_clientRedeem (j : ℕ) (m : Mod) (breq : Breq) (s : EState Mod Breq Nf)
    (q : IState CK Ctx Dig Nf) (h : Inv L ctxRed digest s q) z
    (hz : z ∈ support ((simulateQ (ihatImpl L sch sk pk)
      ((endImpl (Sig := Sig) (Cm := Cm) ctxRed digest (.clientRedeem j m breq)).run s)).run q)) :
    Inv L ctxRed digest z.1.2 z.2 := by
  rcases hc : q.clients[j]? with _ | ck
  · simp [endImpl, iask, ihatImpl, hc] at hz; subst hz; exact h
  by_cases hl : q.shows.count (j, ctxRed m) < L
  swap
  · simp [endImpl, iask, ihatImpl, hc, hl] at hz; subst hz; exact h
  simp [endImpl, iask, ihatImpl, hc, hl] at hz
  obtain ⟨a, b, -, rfl⟩ := hz
  dsimp only
  refine ⟨by simpa using h.grants, fun m => by simpa using h.nodup m,
    fun m nf hm => h.used m nf (by simpa using hm),
    fun m nf breq he => h.acc m nf breq (by simpa using he), ?_, h.bound, ?_⟩
  · intro j' m' nf' b' he
    rcases List.mem_cons.mp he with he | he
    · cases he; exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (h.hon _ _ _ _ he)
  · rcases h.uniq with hm | ⟨hh, ha⟩
    · left; simp [hm]
    by_cases c1 : ∃ x ∈ q.honest, x.2.1 = a ∧ ¬x = (ctxRed m, a, digest m breq)
    · left; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr (Or.inl c1)
    by_cases c2 : ∃ x ∈ q.accepted, x.2.1 = a
    · left; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr (Or.inr c2)
    right
    simp only [not_exists, not_and, not_not] at c1 c2
    refine ⟨?_, ?_⟩
    · intro h1 hh1 h2 hh2 he
      rcases List.mem_cons.mp hh1 with rfl | hh1 <;> rcases List.mem_cons.mp hh2 with rfl | hh2
      · rfl
      · exact (c1 h2 hh2 he.symm).symm
      · exact c1 h1 hh1 he
      · exact hh h1 hh1 h2 hh2 he
    · intro a' ha' x hx he
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd he (c2 a' ha')
      · exact ha a' ha' x hx he

theorem inv_redeem (m : Mod) (nf : Nf) (prf : Prf) (breq : Breq) (s : EState Mod Breq Nf)
    (q : IState CK Ctx Dig Nf) (h : Inv L ctxRed digest s q) z
    (hz : z ∈ support ((simulateQ (ihatImpl L sch sk pk)
      ((endImpl (Sig := Sig) (Cm := Cm) ctxRed digest (.redeem m nf prf breq)).run s)).run q)) :
    Inv L ctxRed digest z.1.2 z.2 := by
  by_cases hu : (m, nf) ∈ s.used
  · simp [endImpl, hu] at hz; subst hz; exact h
  by_cases hv : sch.verify pk (ctxRed m) nf (digest m breq) prf = true
  swap
  · simp [endImpl, iask, ihatImpl, hu, hv] at hz; subst hz; exact h
  simp [endImpl, iask, ihatImpl, hu, hv] at hz
  subst hz
  dsimp only
  refine ⟨by simpa using h.grants, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m'
    by_cases hmm : m = m'
    · subst hmm
      simp only [acceptsAt_cons, ↓reduceIte, List.singleton_append, List.nodup_cons]
      exact ⟨fun hin => hu (h.used m nf hin), h.nodup m⟩
    · simpa [hmm] using h.nodup m'
  · intro m' nf' hin
    obtain ⟨b', hb'⟩ := mem_acceptsAt.mp hin
    rcases List.mem_cons.mp hb' with he | he
    · cases he; exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (h.used m' nf' (mem_acceptsAt.mpr ⟨b', he⟩))
  · intro m' nf' b' he
    rcases List.mem_cons.mp he with he | he
    · cases he; exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons_of_mem _ (h.acc _ _ _ he)
  · intro j m' nf' b' he
    rcases List.mem_cons.mp he with he | he
    · cases he
    · exact h.hon _ _ _ _ he
  · rcases h.bound with hb | hb
    · left; simp [hb]
    by_cases hc : L * q.grants <
        (acceptedAt ((ctxRed m, nf, digest m breq) :: q.accepted) (ctxRed m)).length
    · left; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hc
    · right; intro ctx
      by_cases hcc : ctxRed m = ctx
      · subst hcc; exact Nat.le_of_not_lt hc
      · rw [acceptedAt_cons_ne hcc]; exact hb ctx
  · rcases h.uniq with hm | ⟨hh, ha⟩
    · left; simp [hm]
    by_cases hc : (∃ x ∈ q.honest, x.2.1 = nf) ∧ (ctxRed m, nf, digest m breq) ∉ q.honest
    · left
      have h1 := hc.1
      have h2 := hc.2
      simp [h2, h1]
    · right; refine ⟨hh, ?_⟩
      intro a' ha' x hx he
      rcases List.mem_cons.mp ha' with rfl | ha'
      · by_cases hin : (ctxRed m, nf, digest m breq) ∈ q.honest
        · exact hh _ hin x hx he
        · exact absurd ⟨⟨x, hx, he.symm⟩, hin⟩ hc
      · exact ha a' ha' x hx he

/-- Every query preserves the endorsement invariant. -/
theorem inv_step (t : Query Mod Breq Cm Nf Prf) (s : EState Mod Breq Nf) (q : IState CK Ctx Dig Nf)
    (h : Inv L ctxRed digest s q)
    (z : (Answer Sig Nf Prf × EState Mod Breq Nf) × IState CK Ctx Dig Nf)
    (hz : z ∈ support ((simulateQ (ihatImpl L sch sk pk)
      ((endImpl ctxRed digest t).run s)).run q)) :
    Inv L ctxRed digest z.1.2 z.2 := by
  cases t with
  | grant c => exact inv_grant L sch sk pk ctxRed digest c s q h z hz
  | enroll => exact inv_enroll L sch sk pk ctxRed digest s q h z hz
  | clientRedeem j m breq => exact inv_clientRedeem L sch sk pk ctxRed digest j m breq s q h z hz
  | redeem m nf prf breq => exact inv_redeem L sch sk pk ctxRed digest m nf prf breq s q h z hz

variable {L ctxRed digest}

/-- S1 and S2 hold in any state satisfying the invariant, unless the one-more flag is raised. -/
theorem S1S2_of_inv {s : EState Mod Breq Nf} {q : IState CK Ctx Dig Nf}
    (h : Inv L ctxRed digest s q) (hq : q.oneMore = false) : S1S2 L s.log := by
  have hb := h.bound.resolve_left (by simp [hq])
  intro m
  have hsub : acceptsAt s.log m ⊆ acceptedAt q.accepted (ctxRed m) := by
    intro nf hin
    obtain ⟨b, hb⟩ := mem_acceptsAt.mp hin
    have := h.acc m nf b hb
    simp only [acceptedAt, List.mem_dedup, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨_, ⟨this, rfl⟩, rfl⟩
  calc (acceptsAt s.log m).length ≤ (acceptedAt q.accepted (ctxRed m)).length :=
        ((h.nodup m).subperm hsub).length_le
    _ ≤ L * q.grants := hb _
    _ = L * grantCount s.log := by rw [h.grants]

/-- S3a and S3b hold in any state satisfying the invariant, unless the malleability flag is
raised, given that `challenge_digest` is injective in the Moderator and the request. -/
theorem S3_of_inv {s : EState Mod Breq Nf} {q : IState CK Ctx Dig Nf}
    (h : Inv L ctxRed digest s q) (hq : q.malleated = false)
    (hdig : Function.Injective fun p : Mod × Breq => digest p.1 p.2) : S3 s.log := by
  obtain ⟨-, ha⟩ := h.uniq.resolve_left (by simp [hq])
  intro j m m2 nf breq breq2 hc hr
  have he := ha _ (h.acc m2 nf breq2 hr) _ (h.hon j m nf breq hc) rfl
  simp only [Prod.mk.injEq] at he
  have := @hdig (m2, breq2) (m, breq) he.2.2
  simp only [Prod.mk.injEq] at this
  exact this

end MoleGames.Endorsement
