import MoleGames.Moderation.Invariant

/-!
# Every oracle query preserves the moderation invariant

One lemma per honest-party handler. Each one runs the handler through the MAC oracles, which
`simp` evaluates to a single outcome once the branch conditions are fixed, and checks the
parts of `Inv` against that outcome.
-/

open OracleComp OracleSpec

namespace MoleGames.Moderation

variable {M R N T I K : Type} [DecidableEq M] [DecidableEq R] [DecidableEq N] [DecidableEq T] [DecidableEq I]

section LogFacts

theorem mem_presNfs {r : R} {nf : N} {l : List (Event R N T)} :
    (r, nf) ∈ presNfs l ↔ ∃ sc, Event.presAccept r nf sc ∈ l := by
  induction l with
  | nil => simp [presNfs]
  | cons e l ih =>
    cases e <;> simp_all [presNfs]
    aesop

theorem mem_rpAccKeys {sc : T} {nf : N} {l : List (Event R N T)} :
    (sc, nf) ∈ rpAccKeys l ↔ ∃ r sid, Event.rpAccept r sid sc nf ∈ l := by
  induction l with
  | nil => simp [rpAccKeys]
  | cons e l ih =>
    cases e <;> simp_all [rpAccKeys]
    aesop

@[simp] theorem presNfs_nil : presNfs ([] : List (Event R N T)) = [] := rfl

@[simp] theorem presNfs_cons (e : Event R N T) (l : List (Event R N T)) :
    presNfs (e :: l) =
      (match e with | .presAccept r nf _ => [(r, nf)] | _ => []) ++ presNfs l := by
  cases e <;> rfl

@[simp] theorem rpAccKeys_nil : rpAccKeys ([] : List (Event R N T)) = [] := rfl

@[simp] theorem rpAccKeys_cons (e : Event R N T) (l : List (Event R N T)) :
    rpAccKeys (e :: l) =
      (match e with | .rpAccept _ _ sc nf => [(sc, nf)] | _ => []) ++ rpAccKeys l := by
  cases e <;> rfl

end LogFacts

@[simp] theorem AuthState.afterVerify_false {X : Type} [DecidableEq X] (q : AuthState I X T)
    (i : I) (m : X) (t : T) : q.afterVerify i m t false = q := by
  cases q; simp [AuthState.afterVerify]


variable (sch : AuthScheme I K (Msg R N T) T) (ks : I → K) (fx : Fixes) (keyOf : R → I) (mk : I → M)

/-- A tag query that does not raise `collided` keeps tags injective. -/
theorem noColl_afterTag {s s' : ModState R N T} {q : MState I R N T} {i : I} {m : Msg R N T}
    {t : T} (h : q.collided = true ∨ NoColl fx s q)
    (h8 : NoColl fx s q → fx.spendNonce = true → (rpAccKeys s'.log).Nodup) :
    (q.afterTag i m t).collided = true ∨ NoColl fx s' (q.afterTag i m t) := by
  by_cases hc : (q.afterTag i m t).collided = true
  · exact Or.inl hc
  · right
    obtain ⟨hq, hnew⟩ := AuthState.afterTag_not_collided q i m (Bool.eq_false_iff.mpr hc)
    have hold : NoColl fx s q := h.resolve_left (by simp [hq])
    refine ⟨?_, h8 hold⟩
    simp only [AuthState.afterTag_tagged, List.mem_cons]
    rintro e1 (rfl | he1) e2 (rfl | he2) heq
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := hnew e2 he2 heq.symm
      exact ⟨h1.symm, h2.symm⟩
    · exact hnew e1 he1 heq
    · exact hold.inj e1 he1 e2 he2 heq

theorem noColl_afterVerify {s : ModState R N T} {q : MState I R N T} {i : I} {m : Msg R N T}
    {t : T} {b : Bool} (h : q.collided = true ∨ NoColl fx s q) :
    (q.afterVerify i m t b).collided = true ∨ NoColl fx s (q.afterVerify i m t b) := by
  rcases h with h | h
  · left; simpa using h
  · right; exact ⟨by simpa using h.inj, h.s8⟩

/-- A tag on a spend context, with the log unchanged, keeps `Good`. -/
theorem good_afterTag_spend {s s' : ModState R N T} {q : MState I R N T} {i : I} {n : ℕ}
    {o : Option R} {t : T} (hlog : s'.log = s.log)
    (hsess : ∀ sid ss, s'.sessions sid = some ss → ss.phase = .challenged ∨ s.sessions sid = some ss)
    (h : q.forged = true ∨ Good fx keyOf mk s q) :
    (q.afterTag i (Msg.spend n o) t).forged = true ∨
      Good fx keyOf mk s' (q.afterTag i (Msg.spend n o) t) := by
  rcases h with h | g
  · left; simpa using h
  · right
    refine ⟨?_, ?_, hlog ▸ g.acc, hlog ▸ g.upd, ?_⟩
    · intro i' sc nf o' t' he
      simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
        and_false, false_and, false_or] at he
      rw [hlog]; exact g.rcpt i' sc nf o' t' he
    · intro i' st rc t' he
      simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
        and_false, false_and, false_or] at he
      rw [hlog]; exact g.refund i' st rc t' he
    · intro sid ss rc hss hph
      rcases hsess sid ss hss with hc | hold
      · rw [hc] at hph; rcases hph with hph | ⟨_, hph⟩ <;> cases hph
      · exact List.mem_cons_of_mem _ (g.ver sid ss rc hold hph)

theorem inv_challenge (r : R) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((challengeImpl fx keyOf r).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  simp [challengeImpl] at hz
  subst_hz
  dsimp only
  obtain ⟨hB, hC, hG⟩ := h
  refine ⟨⟨?_, ?_, ?_, hB.nodup, hB.used, hB.zero, hB.one, hB.dec, ?_⟩, ?_, ?_⟩
  · intro sid hsid
    dsimp only at hsid ⊢
    rw [Function.update_of_ne (by omega)]
    exact hB.fresh sid (by omega)
  · intro sid ss hss
    dsimp only at hss ⊢
    by_cases hsid : sid = s.next
    · subst hsid
      simp only [Function.update_self, Option.some.injEq] at hss
      subst hss
      simp
    · rw [Function.update_of_ne hsid] at hss
      obtain ⟨h1, h2, h3⟩ := hB.sess sid ss hss
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
  · intro r' sid sc nf he
    dsimp only at he ⊢
    obtain ⟨ss, hss, h1⟩ := hB.acc r' sid sc nf he
    have hne : sid ≠ s.next := by
      rintro rfl
      simp [hB.fresh s.next le_rfl] at hss
    exact ⟨ss, by rw [Function.update_of_ne hne]; exact hss, h1⟩
  · intro r' rc st he
    obtain ⟨sid, ss, hss, hph⟩ := hB.dsess r' rc st he
    have hne : sid ≠ s.next := by
      rintro rfl
      simp [hB.fresh s.next le_rfl] at hss
    exact ⟨sid, ss, by dsimp only; rw [Function.update_of_ne hne]; exact hss, hph⟩
  · exact noColl_afterTag fx hC (fun h => h.s8)
  · refine good_afterTag_spend fx keyOf mk (s := s) rfl (fun sid ss hss => ?_) hG
    dsimp only at hss
    by_cases hsid : sid = s.next
    · subst hsid
      simp only [Function.update_self, Option.some.injEq] at hss
      exact Or.inl (by rw [← hss])
    · rw [Function.update_of_ne hsid] at hss
      exact Or.inr hss

theorem inv_present_ok {s s' : ModState R N T} {q : MState I R N T} {r : R} {n : ℕ} {sc : T}
    {nf : N} {t : T} (pre : List (Event R N T)) (h : Inv fx keyOf mk s q)
    (hnf : nfUsed keyOf mk s.usedNf (mk (keyOf r)) nf = false)
    (hpre : pre = [] ∨ pre = [.updateIssued r ⟨nf, t⟩ (defaultState fx)])
    (hnext : s'.next = s.next) (hsess : s'.sessions = s.sessions)
    (hused : s'.usedNf = (r, nf) :: s.usedNf) (hdec : s'.decided = s.decided)
    (hlog : s'.log = pre ++ Event.receiptIssued r ⟨nf, t⟩ :: Event.presAccept r nf sc :: s.log) :
    Inv fx keyOf mk s' ((q.afterVerify (keyOf r) (Msg.spend n (originOf fx r)) sc true).afterTag
      (keyOf r) (Msg.receipt sc nf (originOf fx r)) t) := by
  obtain ⟨hB, hC, hG⟩ := h
  have hsub : ∀ e ∈ s.log, e ∈ s'.log := by
    intro e he; rw [hlog]; rcases hpre with rfl | rfl <;> simp [he]
  have hmem : ∀ e ∈ s'.log, e ∈ s.log ∨ e = .presAccept r nf sc ∨
      e = .receiptIssued r ⟨nf, t⟩ ∨ e = .updateIssued r ⟨nf, t⟩ (defaultState fx) := by
    intro e he; rw [hlog] at he; rcases hpre with rfl | rfl <;> simp at he <;> tauto
  have hpres : presNfs s'.log = (r, nf) :: presNfs s.log := by
    rw [hlog]; rcases hpre with rfl | rfl <;> simp
  have hkeys : rpAccKeys s'.log = rpAccKeys s.log := by
    rw [hlog]; rcases hpre with rfl | rfl <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hsess, hnext]; exact hB.fresh
  · intro sid ss hss
    rw [hsess] at hss
    obtain ⟨h1, h2, h3⟩ := hB.sess sid ss hss
    exact ⟨h1, h2, by simp [h3]⟩
  · intro r' sid sc' nf' he
    rw [hsess]
    rcases hmem _ he with he | he | he | he
    · exact hB.acc r' sid sc' nf' he
    all_goals cases he
  · rw [hpres, List.map_cons, List.nodup_cons]
    refine ⟨fun hin => ?_, hB.nodup⟩
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hin
    have hu := hB.used p hp
    simp only [nfUsed, List.any_eq_false, decide_eq_true_eq, not_and] at hnf
    simp only [Prod.mk.injEq] at hpe
    exact hnf p hu hpe.1 hpe.2
  · rw [hpres, hused]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hB.used x hx)
  · intro hz r' rc he
    rcases hmem _ he with he | he | he | he
    · exact hsub _ (hB.zero hz r' rc he)
    · cases he
    · cases he
    · simp [defaultState, hz] at he
  · intro h1 r1 r2 rc st1 st2 he1 he2
    rcases hmem _ he1 with he1 | he1 | he1 | he1 <;> try cases he1
    rcases hmem _ he2 with he2 | he2 | he2 | he2 <;> try cases he2
    exact hB.one h1 r1 r2 rc st1 st2 he1 he2
  · intro r' rc st he
    rw [hdec]
    rcases hmem _ he with he | he | he | he <;> try cases he
    exact hB.dec r' rc st he
  · intro r' rc st he
    rw [hsess]
    rcases hmem _ he with he | he | he | he <;> try cases he
    exact hB.dsess r' rc st he
  · exact noColl_afterTag fx (noColl_afterVerify fx hC) (fun h => hkeys ▸ h.s8)
  · by_cases hf : ((q.afterVerify (keyOf r) (Msg.spend n (originOf fx r)) sc true).afterTag
      (keyOf r) (Msg.receipt sc nf (originOf fx r)) t).forged = true
    · exact Or.inl hf
    · right
      rw [AuthState.afterTag_forged] at hf
      obtain ⟨hq, -⟩ := AuthState.afterVerify_not_forged q _ _ (Bool.eq_false_iff.mpr hf)
      have g : Good fx keyOf mk s q := hG.resolve_left (by simp [hq])
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i sc' nf' o t' he
        simp only [AuthState.afterTag_tagged, AuthState.afterVerify_tagged, List.mem_cons,
          Prod.mk.injEq, Msg.receipt.injEq] at he
        rcases he with ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ | he
        · exact Or.inl ⟨r, rfl, rfl, by rw [hlog]; rcases hpre with rfl | rfl <;> simp⟩
        · rcases g.rcpt i sc' nf' o t' he with ⟨r2, h1, h2, h3⟩ | hl
          · exact Or.inl ⟨r2, h1, h2, hsub _ h3⟩
          · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · intro i st rc t' he
        simp only [AuthState.afterTag_tagged, AuthState.afterVerify_tagged, List.mem_cons,
          Prod.mk.injEq, reduceCtorEq, and_false, false_and, false_or] at he
        rcases g.refund i st rc t' he with ⟨r', h1⟩ | hl
        · exact Or.inl ⟨r', hsub _ h1⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · rw [hlog]; rcases hpre with rfl | rfl <;> simp [AccOK, g.acc]
      · rw [hlog]; rcases hpre with rfl | rfl <;> simp [S10b] <;> exact g.upd
      · intro sid ss rc hss hph
        rw [hsess] at hss
        simp only [AuthState.afterTag_tagged, AuthState.afterVerify_tagged]
        exact List.mem_cons_of_mem _ (g.ver sid ss rc hss hph)

theorem inv_present (r : R) (n : ℕ) (o : Option R) (sc : T) (nf : N) (d : Bool)
    (s : ModState R N T) (q : MState I R N T) (h : Inv fx keyOf mk s q)
    (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks)
      ((presentImpl fx keyOf mk r n o sc nf d).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  by_cases h1 : o = originOf fx r ∧ nfUsed keyOf mk s.usedNf (mk (keyOf r)) nf = false
  · obtain ⟨rfl, hnf⟩ := h1
    by_cases hv : sch.verify ks q.tagged (keyOf r) (Msg.spend n (originOf fx r)) sc = true
    · cases d
      · simp [presentImpl, hnf, hv] at hz
        subst_hz
        exact inv_present_ok fx keyOf mk _ h hnf (Or.inr rfl) rfl rfl rfl rfl rfl
      · simp [presentImpl, hnf, hv] at hz
        subst_hz
        exact inv_present_ok fx keyOf mk [] h hnf (Or.inl rfl) rfl rfl rfl rfl rfl
    · simp [presentImpl, hnf, hv] at hz
      subst_hz
      exact h
  · simp [presentImpl, h1] at hz
    subst_hz
    exact h

theorem inv_accept (sid : ℕ) (rc : Receipt N T) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((acceptImpl keyOf sid rc).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  rcases hs : s.sessions sid with _ | ss
  · simp [acceptImpl, hs] at hz; subst_hz; exact h
  by_cases hp : ss.phase = .challenged
  swap
  · simp [acceptImpl, hs, hp] at hz; subst_hz; exact h
  by_cases hv : sch.verify ks q.tagged (keyOf ss.rp) (Msg.receipt ss.sc rc.nf ss.o) rc.tag = true
  swap
  · simp [acceptImpl, hs, hp, hv] at hz; subst_hz; exact h
  simp [acceptImpl, hs, hp, hv] at hz
  subst_hz
  dsimp only
  obtain ⟨hB, hC, hG⟩ := h
  have hlt : sid < s.next := by
    by_contra hge
    simp [hB.fresh sid (by omega)] at hs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro sid' hsid'
    dsimp only at hsid' ⊢
    rw [Function.update_of_ne (by omega)]
    exact hB.fresh sid' hsid'
  · intro sid' ss' hss'
    dsimp only at hss' ⊢
    by_cases he : sid' = sid
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hss'
      subst hss'
      exact hB.sess sid' ss hs
    · rw [Function.update_of_ne he] at hss'
      exact hB.sess sid' ss' hss'
  · intro r' sid' sc' nf' he
    dsimp only at he ⊢
    rcases List.mem_cons.mp he with he | he
    · cases he
      exact ⟨_, Function.update_self .., rfl, rfl, by simp⟩
    · obtain ⟨ss', hss', h1, h2, h3⟩ := hB.acc r' sid' sc' nf' he
      have hne : sid' ≠ sid := by
        rintro rfl
        rw [hs, Option.some.injEq] at hss'
        subst hss'
        exact h3 hp
      exact ⟨ss', by rw [Function.update_of_ne hne]; exact hss', h1, h2, h3⟩
  · simpa using hB.nodup
  · simpa using hB.used
  · intro hz r' rc' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he ⊢
    exact hB.zero hz r' rc' he
  · intro h1 r1 r2 rc' st1 st2 he1 he2
    simp only [List.mem_cons, reduceCtorEq, false_or] at he1 he2
    exact hB.one h1 r1 r2 rc' st1 st2 he1 he2
  · intro r' rc' st he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dec r' rc' st he
  · intro r' rc' st he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    obtain ⟨sid', ss', hss', hph'⟩ := hB.dsess r' rc' st he
    have hne : sid' ≠ sid := by
      rintro rfl
      rw [hs, Option.some.injEq] at hss'
      subst hss'
      rw [hp] at hph'; cases hph'
    exact ⟨sid', ss', by dsimp only; rw [Function.update_of_ne hne]; exact hss', hph'⟩
  · rcases noColl_afterVerify fx (s := s) (i := keyOf ss.rp)
      (m := Msg.receipt ss.sc rc.nf ss.o) (t := rc.tag) (b := true) hC with hc | hn
    · exact Or.inl hc
    · right
      refine ⟨hn.inj, fun h8 => ?_⟩
      simp only [rpAccKeys_cons, List.cons_append, List.nil_append, List.nodup_cons]
      refine ⟨fun hin => ?_, hn.s8 h8⟩
      obtain ⟨r', sid', he⟩ := mem_rpAccKeys.mp hin
      obtain ⟨ss', hss', -, hsc, hph⟩ := hB.acc r' sid' ss.sc rc.nf he
      have hne : sid' ≠ sid := by
        rintro rfl
        rw [hs, Option.some.injEq] at hss'
        subst hss'
        exact hph hp
      obtain ⟨hn1, -, ht1⟩ := hB.sess sid ss hs
      obtain ⟨hn2, -, ht2⟩ := hB.sess sid' ss' hss'
      have := (hn.inj _ (by simpa using ht1) _ (by simpa using ht2) (by simp [hsc])).2
      simp only [Msg.spend.injEq] at this
      rw [hn1, hn2] at this
      simp [nonceOf, h8] at this
      exact hne this.1.symm
  · by_cases hf : (q.afterVerify (keyOf ss.rp) (Msg.receipt ss.sc rc.nf ss.o) rc.tag true).forged = true
    · exact Or.inl hf
    · right
      obtain ⟨hq, hin⟩ := AuthState.afterVerify_not_forged q _ _ (Bool.eq_false_iff.mpr hf)
      have g : Good fx keyOf mk s q := hG.resolve_left (by simp [hq])
      have he := hin rfl
      obtain ⟨-, hso, -⟩ := hB.sess sid ss hs
      have hsub : ∀ e ∈ s.log, e ∈ Event.rpAccept ss.rp sid ss.sc rc.nf :: s.log :=
        fun e he => List.mem_cons_of_mem _ he
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i sc nf o t he
        rcases g.rcpt i sc nf o t (by simpa using he) with ⟨r2, h1, h2, h3⟩ | hl
        · exact Or.inl ⟨r2, h1, h2, List.mem_cons_of_mem _ h3⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · intro i st rc t he
        rcases g.refund i st rc t (by simpa using he) with ⟨r', h1⟩ | hl
        · exact Or.inl ⟨r', List.mem_cons_of_mem _ h1⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · refine ⟨?_, g.acc⟩
        rcases g.rcpt _ _ _ _ _ he with ⟨r2, h1, h2, h3⟩ | hl
        · exact Or.inl ⟨r2, h1, by rw [h2, hso], h3⟩
        · exact Or.inr hl
      · exact ⟨trivial, g.upd⟩
      · intro sid' ss' rc' hss' hph'
        simp only [AuthState.afterVerify_tagged]
        dsimp only at hss'
        by_cases hne : sid' = sid
        · subst hne
          simp only [Function.update_self, Option.some.injEq] at hss'
          subst hss'
          rcases hph' with hph' | ⟨_, hph'⟩ <;> cases hph'
          exact he
        · rw [Function.update_of_ne hne] at hss'
          exact g.ver sid' ss' rc' hss' hph'

theorem inv_refund (sid : ℕ) (st : UState) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((refundImpl fx keyOf sid st).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  rcases hs : s.sessions sid with _ | ss
  · simp [refundImpl, hs] at hz; subst_hz; exact h
  rcases hph : ss.phase with _ | rc | _
  · simp [refundImpl, hs, hph] at hz; subst_hz; exact h
  swap
  · simp [refundImpl, hs, hph] at hz; subst_hz; exact h
  by_cases hdu : fx.oneUpdate = true ∧ rc ∈ s.decided
  · simp [refundImpl, hs, hph, hdu.1, hdu.2] at hz; subst_hz; exact h
  have hz' := hz
  simp [refundImpl, hs, hph, hdu] at hz'
  simp only [not_and] at hdu
  subst_hz'
  dsimp only
  obtain ⟨hB, hC, hG⟩ := h
  have hlt : sid < s.next := by
    by_contra hge
    simp [hB.fresh sid (by omega)] at hs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro sid' hsid'
    dsimp only at hsid' ⊢
    rw [Function.update_of_ne (by omega)]
    exact hB.fresh sid' hsid'
  · intro sid' ss' hss'
    dsimp only at hss' ⊢
    by_cases he : sid' = sid
    · subst he
      simp only [Function.update_self, Option.some.injEq] at hss'
      subst hss'
      obtain ⟨h1, h2, h3⟩ := hB.sess sid' ss hs
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · rw [Function.update_of_ne he] at hss'
      obtain ⟨h1, h2, h3⟩ := hB.sess sid' ss' hss'
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
  · intro r' sid' sc' nf' he
    dsimp only at he ⊢
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    obtain ⟨ss', hss', h1, h2, h3⟩ := hB.acc r' sid' sc' nf' he
    by_cases hne : sid' = sid
    · subst hne
      rw [hs, Option.some.injEq] at hss'
      subst hss'
      exact ⟨_, Function.update_self .., h1, h2, by simp⟩
    · exact ⟨ss', by rw [Function.update_of_ne hne]; exact hss', h1, h2, h3⟩
  · simpa using hB.nodup
  · simpa using hB.used
  · intro hz r' rc' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he ⊢
    exact hB.zero hz r' rc' he
  · intro h1 r1 r2 rc' st1 st2 he1 he2
    simp only [List.mem_cons, Event.rpDecides.injEq] at he1 he2
    rcases he1 with ⟨-, h1r, h1s⟩ | he1 <;> rcases he2 with ⟨-, h2r, h2s⟩ | he2
    · exact h1s.trans h2s.symm
    · exact absurd (h1r ▸ hB.dec _ _ _ he2) (hdu h1)
    · exact absurd (h2r ▸ hB.dec _ _ _ he1) (hdu h1)
    · exact hB.one h1 r1 r2 rc' st1 st2 he1 he2
  · intro r' rc' st' he
    simp only [List.mem_cons, Event.rpDecides.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩ | he
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hB.dec r' rc' st' he)
  · intro r' rc' st' he
    simp only [List.mem_cons, Event.rpDecides.injEq] at he
    rcases he with ⟨rfl, rfl, rfl⟩ | he
    · exact ⟨sid, _, Function.update_self .., rfl⟩
    · obtain ⟨sid', ss', hss', hph'⟩ := hB.dsess r' rc' st' he
      have hne : sid' ≠ sid := by
        rintro rfl
        rw [hs, Option.some.injEq] at hss'
        subst hss'
        rw [hph] at hph'; cases hph'
      exact ⟨sid', ss', by dsimp only; rw [Function.update_of_ne hne]; exact hss', hph'⟩
  · exact noColl_afterTag fx hC (fun h => by simpa using h.s8)
  · rcases hG with hf | g
    · left; simpa using hf
    · right
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i sc nf o t he
        simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq, reduceCtorEq,
          and_false, false_and, false_or] at he
        rcases g.rcpt i sc nf o t he with ⟨r2, h1, h2, h3⟩ | hl
        · exact Or.inl ⟨r2, h1, h2, List.mem_cons_of_mem _ h3⟩
        · exact Or.inr (KeyLeaked.mono keyOf (fun e he => List.mem_cons_of_mem _ he) hl)
      · intro i st' rc' t he
        simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq,
          Msg.refund.injEq] at he
        rcases he with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ | he
        · exact Or.inl ⟨ss.rp, List.mem_cons_self⟩
        · rcases g.refund i st' rc' t he with ⟨r', h1⟩ | hl
          · exact Or.inl ⟨r', List.mem_cons_of_mem _ h1⟩
          · exact Or.inr (KeyLeaked.mono keyOf (fun e he => List.mem_cons_of_mem _ he) hl)
      · exact ⟨trivial, g.acc⟩
      · exact ⟨trivial, g.upd⟩
      · intro sid' ss' rc' hss' hph'
        simp only [AuthState.afterTag_tagged]
        refine List.mem_cons_of_mem _ ?_
        dsimp only at hss'
        by_cases hne : sid' = sid
        · subst hne
          simp only [Function.update_self, Option.some.injEq] at hss'
          subst hss'
          rcases hph' with hph' | ⟨_, hph'⟩ <;> cases hph'
          exact g.ver sid' ss rc hs (Or.inl hph)
        · rw [Function.update_of_ne hne] at hss'
          exact g.ver sid' ss' rc' hss' hph'

theorem inv_finalize (m : M) (rc : Receipt N T) (st : UState) (t : T) (s : ModState R N T)
    (q : MState I R N T) (h : Inv fx keyOf mk s q)
    (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((finalizeImpl keyOf mk m rc st t).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  rcases hp : s.pending.find? (fun p => decide (mk (keyOf p.1) = m) && decide (p.2 = rc)) with
    _ | p
  · simp [finalizeImpl, hp] at hz; subst_hz; exact h
  by_cases hv : sch.verify ks q.tagged (keyOf p.1) (Msg.refund st rc) t = true
  swap
  · simp [finalizeImpl, hp, hv] at hz; subst_hz; exact h
  simp [finalizeImpl, hp, hv] at hz
  subst_hz
  dsimp only
  obtain ⟨hB, hC, hG⟩ := h
  refine ⟨⟨hB.fresh, fun sid ss hss => by simpa using hB.sess sid ss hss, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro r' sid sc nf he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.acc r' sid sc nf he
  · simpa using hB.nodup
  · simpa using hB.used
  · intro hz r' rc' he
    simp only [List.mem_cons, Event.updateIssued.injEq, reduceCtorEq, false_or,
      Event.updateFromRP.injEq] at he ⊢
    rcases he with ⟨rfl, rfl, rfl⟩ | he
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (hB.zero hz r' rc' he)
  · intro h1 r1 r2 rc' st1 st2 he1 he2
    simp only [List.mem_cons, reduceCtorEq, false_or] at he1 he2
    exact hB.one h1 r1 r2 rc' st1 st2 he1 he2
  · intro r' rc' st' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dec r' rc' st' he
  · intro r' rc' st' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dsess r' rc' st' he
  · rcases noColl_afterVerify fx (s := s) (i := keyOf p.1) (m := Msg.refund st rc) (t := t) (b := true)
      hC with hc | hn
    · exact Or.inl hc
    · exact Or.inr ⟨hn.inj, fun h8 => by simpa using hn.s8 h8⟩
  · by_cases hf : (q.afterVerify (keyOf p.1) (Msg.refund st rc) t true).forged = true
    · exact Or.inl hf
    · right
      obtain ⟨hq, hin⟩ := AuthState.afterVerify_not_forged q _ _ (Bool.eq_false_iff.mpr hf)
      have g : Good fx keyOf mk s q := hG.resolve_left (by simp [hq])
      have he := hin rfl
      have hsub : ∀ e ∈ s.log,
          e ∈ Event.updateFromRP p.1 rc st :: Event.updateIssued p.1 rc st :: s.log :=
        fun e he => by simp [he]
      refine ⟨?_, ?_, ?_, ?_, fun sid ss rc' hss hph => by simpa using g.ver sid ss rc' hss hph⟩
      · intro i sc nf o t he
        rcases g.rcpt i sc nf o t (by simpa using he) with ⟨r2, h1, h2, h3⟩ | hl
        · exact Or.inl ⟨r2, h1, h2, by simp [h3]⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · intro i st' rc' t he
        rcases g.refund i st' rc' t (by simpa using he) with ⟨r'', h1⟩ | hl
        · exact Or.inl ⟨r'', by simp [h1]⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · exact ⟨trivial, trivial, g.acc⟩
      · refine ⟨?_, trivial, g.upd⟩
        rcases g.refund _ _ _ _ he with ⟨r', hr'⟩ | hl
        · exact Or.inl ⟨r', by simp [hr']⟩
        · exact Or.inr (ModLeaked.mono keyOf mk (fun e he => by simp [he])
            (KeyLeaked.mod keyOf mk hl))

theorem inv_finalizeDefault (m : M) (rc : Receipt N T) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks)
      ((finalizeDefaultImpl fx keyOf mk m rc).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  rcases hp : s.pending.find? (fun p => decide (mk (keyOf p.1) = m) && decide (p.2 = rc)) with
    _ | p
  · simp [finalizeDefaultImpl, hp] at hz; subst_hz; exact h
  simp [finalizeDefaultImpl, hp] at hz
  subst_hz
  dsimp only
  obtain ⟨hB, hC, hG⟩ := h
  refine ⟨⟨hB.fresh, hB.sess, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r' sid sc nf he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.acc r' sid sc nf he
  · simpa using hB.nodup
  · simpa using hB.used
  · intro hz r' rc' he
    simp only [List.mem_cons, Event.updateIssued.injEq, reduceCtorEq, false_or] at he ⊢
    rcases he with ⟨-, -, hd⟩ | he
    · simp [defaultState, hz] at hd
    · exact hB.zero hz r' rc' he
  · intro h1 r1 r2 rc' st1 st2 he1 he2
    simp only [List.mem_cons, reduceCtorEq, false_or] at he1 he2
    exact hB.one h1 r1 r2 rc' st1 st2 he1 he2
  · intro r' rc' st' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dec r' rc' st' he
  · intro r' rc' st' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dsess r' rc' st' he
  · rcases hC with hc | hn
    · exact Or.inl hc
    · exact Or.inr ⟨hn.inj, fun h8 => by simpa using hn.s8 h8⟩
  · rcases hG with hf | g
    · exact Or.inl hf
    · right
      refine ⟨?_, ?_, ⟨trivial, trivial, g.acc⟩, ⟨trivial, trivial, g.upd⟩, g.ver⟩
      · intro i sc nf o t he
        rcases g.rcpt i sc nf o t he with ⟨r2, h1, h2, h3⟩ | hl
        · exact Or.inl ⟨r2, h1, h2, by simp [h3]⟩
        · exact Or.inr (KeyLeaked.mono keyOf (fun e he => by simp [he]) hl)
      · intro i st' rc' t he
        rcases g.refund i st' rc' t he with ⟨r'', h1⟩ | hl
        · exact Or.inl ⟨r'', by simp [h1]⟩
        · exact Or.inr (KeyLeaked.mono keyOf (fun e he => by simp [he]) hl)

theorem inv_corrupt (r : R) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((corruptImpl r).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  simp [corruptImpl] at hz
  subst_hz
  dsimp only
  obtain ⟨hB, hC, hG⟩ := h
  have hsub : ∀ e ∈ s.log, e ∈ Event.corruptRP r :: s.log := fun e he => List.mem_cons_of_mem _ he
  refine ⟨⟨hB.fresh, hB.sess, ?_, by simpa using hB.nodup, by simpa using hB.used, ?_, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro r' sid sc nf he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.acc r' sid sc nf he
  · intro hz r' rc' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he ⊢
    exact hB.zero hz r' rc' he
  · intro h1 r1 r2 rc' st1 st2 he1 he2
    simp only [List.mem_cons, reduceCtorEq, false_or] at he1 he2
    exact hB.one h1 r1 r2 rc' st1 st2 he1 he2
  · intro r' rc' st' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dec r' rc' st' he
  · intro r' rc' st' he
    simp only [List.mem_cons, reduceCtorEq, false_or] at he
    exact hB.dsess r' rc' st' he
  · rcases hC with hc | hn
    · exact Or.inl hc
    · exact Or.inr ⟨hn.inj, fun h8 => by simpa using hn.s8 h8⟩
  · rcases hG with hf | g
    · exact Or.inl hf
    · right
      refine ⟨?_, ?_, ⟨trivial, g.acc⟩, ⟨trivial, g.upd⟩, g.ver⟩
      · intro i sc nf o t he
        rcases g.rcpt i sc nf o t he with ⟨r2, h1, h2, h3⟩ | hl
        · exact Or.inl ⟨r2, h1, h2, hsub _ h3⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)
      · intro i st' rc' t he
        rcases g.refund i st' rc' t he with ⟨r'', h1⟩ | hl
        · exact Or.inl ⟨r'', hsub _ h1⟩
        · exact Or.inr (KeyLeaked.mono keyOf hsub hl)

theorem inv_forge (r : R) (m : Msg R N T) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((forgeImpl keyOf r m).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  by_cases hl : leakedB keyOf s.log (keyOf r) = true
  swap
  · simp [forgeImpl, hl] at hz; subst_hz; exact h
  simp [forgeImpl, hl] at hz
  subst_hz
  dsimp only
  have hk := (leakedB_iff keyOf _ _).mp hl
  obtain ⟨hB, hC, hG⟩ := h
  refine ⟨⟨hB.fresh, ?_, hB.acc, hB.nodup, hB.used, hB.zero, hB.one, hB.dec, hB.dsess⟩, ?_, ?_⟩
  · intro sid ss hss
    obtain ⟨h1, h2, h3⟩ := hB.sess sid ss hss
    exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
  · exact noColl_afterTag fx hC (fun h => h.s8)
  · rcases hG with hf | g
    · left; simpa using hf
    · right
      refine ⟨?_, ?_, g.acc, g.upd,
        fun sid ss rc hss hph => List.mem_cons_of_mem _ (g.ver sid ss rc hss hph)⟩
      · intro i sc nf o t he
        simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq] at he
        rcases he with ⟨rfl, -, -⟩ | he
        · exact Or.inr hk
        · exact g.rcpt i sc nf o t he
      · intro i st' rc' t he
        simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq] at he
        rcases he with ⟨rfl, -, -⟩ | he
        · exact Or.inr hk
        · exact g.refund i st' rc' t he

/-- Every oracle query preserves the invariant. -/
theorem inv_step (t : Query M R N T) (s : ModState R N T) (q : MState I R N T)
    (h : Inv fx keyOf mk s q) (z : (Answer R N T × ModState R N T) × MState I R N T)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((modImpl fx keyOf mk t).run s)).run q)) :
    Inv fx keyOf mk z.1.2 z.2 := by
  cases t with
  | challenge r => exact inv_challenge sch ks fx keyOf mk r s q h z hz
  | present r n o sc nf d => exact inv_present sch ks fx keyOf mk r n o sc nf d s q h z hz
  | accept sid rc => exact inv_accept sch ks fx keyOf mk sid rc s q h z hz
  | refund sid st => exact inv_refund sch ks fx keyOf mk sid st s q h z hz
  | finalize m rc st t => exact inv_finalize sch ks fx keyOf mk m rc st t s q h z hz
  | finalizeDefault m rc => exact inv_finalizeDefault sch ks fx keyOf mk m rc s q h z hz
  | corrupt r => exact inv_corrupt sch ks fx keyOf mk r s q h z hz
  | forge r m => exact inv_forge sch ks fx keyOf mk r m s q h z hz

/-- The invariant holds at the start. -/
theorem inv_init : Inv fx keyOf mk (ModState.init R N T) (AuthState.init : MState I R N T) := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ h => by simp [ModState.init] at h, fun _ _ _ _ h => by
    simp [ModState.init] at h, by simp [ModState.init], by simp [ModState.init],
    fun _ _ _ h => by simp [ModState.init] at h, fun _ _ _ _ _ _ h => by simp [ModState.init] at h,
    fun _ _ _ h => by simp [ModState.init] at h, fun _ _ _ h => by simp [ModState.init] at h⟩,
    Or.inr ⟨by simp [AuthState.init],
    fun _ => by simp [ModState.init]⟩, Or.inr ⟨by simp [AuthState.init], by simp [AuthState.init],
    by simp [ModState.init], by simp [ModState.init, S10b],
    fun _ _ _ h => by simp [ModState.init] at h⟩⟩

end MoleGames.Moderation
