import MoleGames.Requester.Defs

/-!
# Binding a MOLE payment to the requester: the proofs

Binding goes both ways, and each direction rests on different assumptions.

* **A receipt stays with its requester** (`Bound`, `binding_std`): a receipt POST is accepted only
  for the requester its challenge was issued to. Somebody who posts the receipt as another
  requester gets the RP to recompute `c' = H r k'`, which differs from `c` unless `H` collides on
  the same salt, and then the spend context fails unless the authenticator was forged. The bound
  is the authenticator's forgery advantage plus the hash-binding advantage. Nothing is assumed of
  the requester mechanism: the bound is the same for a signature and for a bearer token. What
  differs is who can authenticate as the requester.
* The same for an RP that keeps the requester next to the nonce (`binding_keep`): with certainty,
  and with nothing in the spend context.
* **The requester vouches for the receipt** (`Vouched`, `vouched_std`): a receipt POST accepted
  for an honest requester is one that requester authenticated, with that body. The bound is the
  forgery advantage against the mechanism, plus the chance that two different requests are
  covered by the same value (`coverAdv`). If the evidence doesn't cover the body, or is the same
  for every request, this fails with probability 1 (`Attack.lean`).

Each nonce also opens at most one session, with certainty (`onceEach_game`).

The reductions run the other primitive themselves, as in `ComposedReduction.lean`: against the
RP–Moderator authenticator, `authRed` samples the requesters' keys and the salts and answers the
mechanism's oracles locally; against the mechanism, `mechRed` does the same with the
authenticator. The hash and coverage reductions run the whole game and output the collision it
recorded.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Requester

variable {J E S C Hdr M T Ev K SK : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq M]
  [DecidableEq T] [DecidableEq Ev]

/-! ## Running the primitives' oracles -/

section Runs

variable (msch : AuthScheme Unit K (WMsg C T) T) (ks : Unit → K)
  (mech : AuthScheme J SK M Ev) (cks : J → SK)

theorem run_tagA (m : WMsg C T) (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) (tagA m)).run q =
      (fun t => (t, (q.1.afterTag () m t, q.2))) <$> msch.issue ks q.1.tagged () m := by
  simp [tagA, jointImpl, QueryImpl.onFst, authImpl, authTagImpl]

theorem run_verA (m : WMsg C T) (t : T) (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) (verA m t)).run q =
      pure (msch.verify ks q.1.tagged () m t,
        (q.1.afterVerify () m t (msch.verify ks q.1.tagged () m t), q.2)) := by
  simp [verA, jointImpl, QueryImpl.onFst, authImpl, authVerifyImpl]

theorem run_tagR (j : J) (m : M) (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) (tagR j m)).run q =
      (fun σ => (σ, (q.1, q.2.afterTag j m σ))) <$> mech.issue cks q.2.tagged j m := by
  simp [tagR, jointImpl, QueryImpl.onSnd, authImpl, authTagImpl]

theorem run_verR (j : J) (m : M) (σ : Ev) (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) (verR j m σ)).run q =
      pure (mech.verify cks q.2.tagged j m σ,
        (q.1, q.2.afterVerify j m σ (mech.verify cks q.2.tagged j m σ))) := by
  simp [verR, jointImpl, QueryImpl.onSnd, authImpl, authVerifyImpl]

/-- The RP's verdict on the evidence. -/
def mechCheck (q2 : RState J M Ev) (kid : J ⊕ E) (m : M) (σ : Ev) : Bool :=
  match kid with
  | .inl j => mech.verify cks q2.tagged j m σ
  | .inr _ => true

/-- The mechanism game's state after the RP's check of the evidence. -/
def mechAfter (q2 : RState J M Ev) (kid : J ⊕ E) (m : M) (σ : Ev) :
    RState J M Ev :=
  match kid with
  | .inl j => q2.afterVerify j m σ (mech.verify cks q2.tagged j m σ)
  | .inr _ => q2

theorem run_mechOk (kid : J ⊕ E) (m : M) (σ : Ev)
    (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) (mechOk (C := C) (T := T) kid m σ)).run q =
      pure (mechCheck mech cks q.2 kid m σ, (q.1, mechAfter mech cks q.2 kid m σ)) := by
  cases kid with
  | inl j => simp [mechOk, mechCheck, mechAfter, run_verR]
  | inr e => simp [mechOk, mechCheck, mechAfter]

variable (H : S → J ⊕ E → C) (rs : ℕ → S) (keep : Bool) (cover : Hdr → Body T → M)

theorem run_challenge (kid : J ⊕ E) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) ((challengeStep H rs kid).run s)).run q =
      (fun t => ((Answer.challenge s.next (H (rs s.next) kid) t,
          { s with next := s.next + 1, chal := Function.update s.chal s.next (some kid) }),
        (q.1.afterTag () (WMsg.spend s.next (H (rs s.next) kid)) t, q.2))) <$>
        msch.issue ks q.1.tagged () (WMsg.spend s.next (H (rs s.next) kid)) := by
  simp [challengeStep, run_tagA]

theorem run_moderate (n : ℕ) (c : C) (sc : T) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) ((moderateStep (E := E) (S := S) n c sc).run s)).run q =
      if msch.verify ks q.1.tagged () (WMsg.spend n c) sc = true then
        (fun t => ((Answer.receipt (some t), s),
          ((q.1.afterVerify () (WMsg.spend n c) sc true).afterTag () (WMsg.receipt sc) t, q.2))) <$>
          msch.issue ks q.1.tagged () (WMsg.receipt sc)
      else pure ((Answer.receipt none, s), q) := by
  by_cases hv : msch.verify ks q.1.tagged () (WMsg.spend n c) sc = true
  · simp [moderateStep, run_verA, run_tagA, hv]
  · simp [moderateStep, run_verA, hv]

theorem run_authn (j : J) (h : Hdr) (b : Body T) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) ((authnStep (E := E) (S := S) cover j h b).run s)).run q =
      (fun σ => ((Answer.evidence σ, { s with sent := (j, h, b) :: s.sent }),
        (q.1, q.2.afterTag j (cover h b) σ))) <$>
        mech.issue cks q.2.tagged j (cover h b) := by
  simp [authnStep, run_tagR]

/-- The outcome of a receipt POST that passed the nonce checks. -/
def postOut (s : WState J E S Hdr T) (q : AState C T × RState J M Ev) (k0 kid : J ⊕ E)
    (h : Hdr) (b : Body T) (σ : Ev) :
    (Answer C T Ev × WState J E S Hdr T) × AState C T × RState J M Ev :=
  ((if msch.verify ks q.1.tagged () (WMsg.spend b.n (H (rs b.n) kid)) b.sc &&
        msch.verify ks q.1.tagged () (WMsg.receipt b.sc) b.rc &&
        mechCheck mech cks q.2 kid (cover h b) σ
      then (Answer.posted true, accState H rs s k0 kid h b)
      else (Answer.posted false, rejState H rs s k0 kid b)),
    ((q.1.afterVerify () (WMsg.spend b.n (H (rs b.n) kid)) b.sc
        (msch.verify ks q.1.tagged () (WMsg.spend b.n (H (rs b.n) kid)) b.sc)).afterVerify ()
        (WMsg.receipt b.sc) b.rc (msch.verify ks q.1.tagged () (WMsg.receipt b.sc) b.rc),
      mechAfter mech cks q.2 kid (cover h b) σ))

theorem run_post (kid : J ⊕ E) (h : Hdr) (b : Body T) (σ : Ev) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) :
    (simulateQ (jointImpl msch ks mech cks) ((postStep H rs keep cover kid h b σ).run s)).run q =
      match s.chal b.n with
      | none => pure ((Answer.posted false, s), q)
      | some k0 =>
        if b.n ∈ s.used ∨ (keep = true ∧ kid ≠ k0) then pure ((Answer.posted false, s), q)
        else pure (postOut msch ks mech cks H rs cover s q k0 kid h b σ) := by
  rcases hc : s.chal b.n with _ | k0
  · simp [postStep, hc]
  · by_cases hu : b.n ∈ s.used ∨ (keep = true ∧ kid ≠ k0)
    · simp [postStep, hc, hu]
    · simp only [postStep, StateT.run_mk, hc, hu, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        run_verA, pure_bind, run_mechOk, simulateQ_pure, StateT.run_pure,
        AuthState.afterVerify_tagged]
      rfl

end Runs

/-! ## The invariant -/

section Invariant

variable (H : S → J ⊕ E → C) (rs : ℕ → S) (keep : Bool) (cover : Hdr → Body T → M)

/-- Facts that hold in every run. -/
structure Base (s : WState J E S Hdr T) : Prop where
  fresh : ∀ n, s.next ≤ n → s.chal n = none
  coll : ∀ w ∈ s.coll, w.2.1 ≠ w.2.2 ∧ H w.1 w.2.1 = H w.1 w.2.2
  used : ∀ e ∈ s.log, e.body.n ∈ s.used
  nodup : (s.log.map fun e => e.body.n).Nodup
  kept : keep = true → ∀ e ∈ s.log, s.chal e.body.n = some e.kid

/-- Facts that hold unless the authenticator was forged. -/
structure GoodA (s : WState J E S Hdr T) (q : AState C T) : Prop where
  spend : ∀ n c t, ((), WMsg.spend n c, t) ∈ q.tagged → ∃ k, s.chal n = some k ∧ c = H (rs n) k
  bound : ∀ e ∈ s.log, s.chal e.body.n = some e.kid ∨ s.coll ≠ []

/-- Facts that hold unless evidence was forged. -/
structure GoodR (s : WState J E S Hdr T) (q : RState J M Ev) : Prop where
  sig : ∀ j m σ, (j, m, σ) ∈ q.tagged → ∃ h b, (j, h, b) ∈ s.sent ∧ m = cover h b
  vouch : ∀ e ∈ s.log, ∀ j, e.kid = .inl j →
    ∃ h b, (j, h, b) ∈ s.sent ∧ cover e.hdr e.body = cover h b

/-- The invariant. -/
def Inv (s : WState J E S Hdr T) (q : AState C T × RState J M Ev) : Prop :=
  Base H keep s ∧ (q.1.forged = true ∨ GoodA H rs s q.1) ∧ (q.2.forged = true ∨ GoodR cover s q.2)

theorem forged_afterVerify {I M X : Type} [DecidableEq I] [DecidableEq M] [DecidableEq X]
    (q : AuthState I M X) (i : I) (m : M) (t : X) (b : Bool) (h : q.forged = true) :
    (q.afterVerify i m t b).forged = true := by
  unfold AuthState.forged AuthState.afterVerify at *
  split_ifs <;> simp_all

theorem inv_init : Inv H rs keep cover (WState.init : WState J E S Hdr T)
    ((AuthState.init, AuthState.init) : AState C T × RState J M Ev) := by
  refine ⟨⟨fun _ _ => rfl, by simp [WState.init], by simp [WState.init], by simp [WState.init],
    by simp [WState.init]⟩,
    Or.inr ⟨by simp [AuthState.init], by simp [WState.init]⟩,
    Or.inr ⟨by simp [AuthState.init], by simp [WState.init]⟩⟩

theorem collAfter_ne_nil {s : WState J E S Hdr T} {n : ℕ} {kid k0 : J ⊕ E} (h : s.coll ≠ []) :
    collAfter H rs s n kid k0 ≠ [] := by
  unfold collAfter; split_ifs <;> simp [h]

theorem collAfter_mem {s : WState J E S Hdr T} {n : ℕ} {kid k0 : J ⊕ E} {w}
    (hw : w ∈ collAfter H rs s n kid k0) :
    w ∈ s.coll ∨ (w = (rs n, kid, k0) ∧ kid ≠ k0 ∧ H (rs n) kid = H (rs n) k0) := by
  unfold collAfter at hw
  split_ifs at hw with hg
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr ⟨rfl, hg⟩
    · exact Or.inl hw
  · exact Or.inl hw

theorem base_collAfter {s : WState J E S Hdr T} (hB : Base H keep s) (n : ℕ) (kid k0 : J ⊕ E) :
    ∀ w ∈ collAfter H rs s n kid k0, w.2.1 ≠ w.2.2 ∧ H w.1 w.2.1 = H w.1 w.2.2 := by
  intro w hw
  rcases collAfter_mem H rs hw with hw | ⟨rfl, hg⟩
  · exact hB.coll w hw
  · exact hg

variable (msch : AuthScheme Unit K (WMsg C T) T) (ks : Unit → K)
  (mech : AuthScheme J SK M Ev) (cks : J → SK)

theorem inv_challenge (kid : J ⊕ E) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) (h : Inv H rs keep cover s q)
    (z : (Answer C T Ev × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks mech cks)
      ((challengeStep (M := M) (Ev := Ev) H rs kid).run s)).run q)) :
    Inv H rs keep cover z.1.2 z.2 := by
  rw [run_challenge, support_map] at hz
  obtain ⟨t, -, rfl⟩ := hz
  obtain ⟨hB, hA, hS⟩ := h
  have hfr : s.chal s.next = none := hB.fresh _ le_rfl
  refine ⟨⟨fun n hn => ?_, hB.coll, hB.used, hB.nodup, fun hk e he => ?_⟩, ?_,
    hS.imp_right fun g => ⟨g.sig, g.vouch⟩⟩
  · have hn' : n ≠ s.next := by dsimp only at hn; omega
    show Function.update s.chal s.next (some kid) n = none
    rw [Function.update_of_ne hn']
    exact hB.fresh n (by dsimp only at hn; omega)
  · have hb := hB.kept hk e he
    have hne : e.body.n ≠ s.next := fun h => by rw [h, hfr] at hb; cases hb
    show Function.update s.chal s.next (some kid) e.body.n = some e.kid
    rw [Function.update_of_ne hne]; exact hb
  · rcases hA with hf | g
    · left; simpa using hf
    · right
      refine ⟨fun n c t' he => ?_, fun e he => ?_⟩
      · simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq, WMsg.spend.injEq,
          true_and] at he
        rcases he with ⟨⟨rfl, rfl⟩, -⟩ | he
        · exact ⟨kid, by simp, rfl⟩
        · obtain ⟨k, hk, hc⟩ := g.spend n c t' he
          have hne : n ≠ s.next := fun h => by rw [h, hfr] at hk; cases hk
          exact ⟨k, by simp [Function.update_of_ne hne, hk], hc⟩
      · rcases g.bound e he with hb | hb
        · left
          have hne : e.body.n ≠ s.next := fun h => by rw [h, hfr] at hb; cases hb
          show Function.update s.chal s.next (some kid) e.body.n = some e.kid
          rw [Function.update_of_ne hne]; exact hb
        · right; exact hb

theorem inv_moderate (n : ℕ) (c : C) (sc : T) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) (h : Inv H rs keep cover s q)
    (z : (Answer C T Ev × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks mech cks)
      ((moderateStep (E := E) (S := S) n c sc).run s)).run q)) :
    Inv H rs keep cover z.1.2 z.2 := by
  rw [run_moderate] at hz
  obtain ⟨hB, hA, hS⟩ := h
  split_ifs at hz with hv
  · rw [support_map] at hz
    obtain ⟨t, -, rfl⟩ := hz
    refine ⟨hB, ?_, hS⟩
    rcases hA with hf | g
    · left
      rw [AuthState.afterTag_forged]
      exact forged_afterVerify _ _ _ _ _ hf
    · right
      refine ⟨fun n' c' t' he => ?_, g.bound⟩
      simp only [AuthState.afterTag_tagged, AuthState.afterVerify_tagged, List.mem_cons,
        Prod.mk.injEq, reduceCtorEq, false_and, and_false, false_or] at he
      exact g.spend n' c' t' he
  · rw [mem_support_pure_iff] at hz
    subst hz
    exact ⟨hB, hA, hS⟩

theorem inv_authn (j : J) (hd : Hdr) (b : Body T) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) (h : Inv H rs keep cover s q)
    (z : (Answer C T Ev × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks mech cks)
      ((authnStep (E := E) (S := S) cover j hd b).run s)).run q)) :
    Inv H rs keep cover z.1.2 z.2 := by
  rw [run_authn, support_map] at hz
  obtain ⟨σ, -, rfl⟩ := hz
  obtain ⟨hB, hA, hS⟩ := h
  refine ⟨⟨hB.fresh, hB.coll, hB.used, hB.nodup, hB.kept⟩, hA.imp_right fun g => ⟨g.spend, g.bound⟩, ?_⟩
  rcases hS with hf | g
  · left; simpa using hf
  · right
    refine ⟨fun j' m σ' he => ?_, fun e he j' hj => ?_⟩
    · simp only [AuthState.afterTag_tagged, List.mem_cons] at he
      rcases he with he | he
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        exact ⟨hd, b, List.mem_cons_self .., rfl⟩
      · obtain ⟨h', b', hm, heq⟩ := g.sig j' m σ' he
        exact ⟨h', b', List.mem_cons_of_mem _ hm, heq⟩
    · obtain ⟨h', b', hm, heq⟩ := g.vouch e he j' hj
      exact ⟨h', b', List.mem_cons_of_mem _ hm, heq⟩

/-- An accepted POST keeps `Base`. -/
theorem base_acc {s : WState J E S Hdr T} (hB : Base H keep s) {k0 kid : J ⊕ E} {hd : Hdr}
    {b : Body T} (hc : s.chal b.n = some k0) (hu : ¬(b.n ∈ s.used ∨ (keep = true ∧ kid ≠ k0))) : Base H keep (accState H rs s k0 kid hd b) := by
  refine ⟨hB.fresh, base_collAfter H rs keep hB _ _ _, fun e he => ?_, ?_,
    fun hk e he => ?_⟩
  · simp only [accState, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr (hB.used e he)
  · simp only [accState, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨e, he, hn⟩ => hu (Or.inl (hn ▸ hB.used e he)), hB.nodup⟩
  · simp only [accState, List.mem_cons] at he
    rcases he with rfl | he
    · by_contra hne
      exact hu (Or.inr ⟨hk, fun h => hne (by rw [h]; exact hc)⟩)
    · exact hB.kept hk e he

theorem inv_post (kid : J ⊕ E) (hd : Hdr) (b : Body T) (σ : Ev) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) (h : Inv H rs keep cover s q)
    (z : (Answer C T Ev × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks mech cks)
      ((postStep H rs keep cover kid hd b σ).run s)).run q)) :
    Inv H rs keep cover z.1.2 z.2 := by
  rw [run_post] at hz
  obtain ⟨hB, hA, hS⟩ := h
  rcases hc : s.chal b.n with _ | k0
  · rw [hc, mem_support_pure_iff] at hz
    subst hz; exact ⟨hB, hA, hS⟩
  rw [hc] at hz
  dsimp only at hz
  by_cases hu : b.n ∈ s.used ∨ (keep = true ∧ kid ≠ k0)
  · rw [ite_cond_eq_true _ _ (eq_true hu), mem_support_pure_iff] at hz
    subst hz; exact ⟨hB, hA, hS⟩
  rw [ite_cond_eq_false _ _ (eq_false hu), mem_support_pure_iff] at hz
  subst hz
  -- Names for the three verdicts and the two primitive states after the checks.
  set m1 := WMsg.spend b.n (H (rs b.n) kid) with hm1
  set b1 := msch.verify ks q.1.tagged () m1 b.sc with hb1
  set b2 := msch.verify ks q.1.tagged () (WMsg.receipt b.sc) b.rc with hb2
  set b3 := mechCheck mech cks q.2 kid (cover hd b) σ with hb3
  set q1 := (q.1.afterVerify () m1 b.sc b1).afterVerify () (WMsg.receipt b.sc) b.rc b2 with hq1
  set q2 := mechAfter mech cks q.2 kid (cover hd b) σ with hq2
  have hz2 : (postOut msch ks mech cks H rs cover s q k0 kid hd b σ).2 = (q1, q2) := rfl
  have hq1t : q1.tagged = q.1.tagged := by simp [hq1]
  -- If the authenticator was not forged, an accepted spend context was issued.
  have hA1 : q1.forged = false → q.1.forged = false ∧ (b1 = true → ((), m1, b.sc) ∈ q.1.tagged) := by
    intro hf
    obtain ⟨hf', -⟩ := AuthState.afterVerify_not_forged _ _ _ hf
    exact AuthState.afterVerify_not_forged _ _ _ hf'
  have hAf : q.1.forged = true → q1.forged = true := fun hf =>
    forged_afterVerify _ _ _ _ _ (forged_afterVerify _ _ _ _ _ hf)
  -- The same for the evidence.
  have hS1 : q2.forged = false → q.2.forged = false ∧
      (b3 = true → ∀ j, kid = .inl j → (j, cover hd b, σ) ∈ q.2.tagged) := by
    intro hf
    rcases kid with j | e
    · obtain ⟨hf', hm⟩ := AuthState.afterVerify_not_forged _ _ _ hf
      refine ⟨hf', fun h3 j' hj => ?_⟩
      cases hj
      exact hm h3
    · exact ⟨hf, fun _ j hj => by cases hj⟩
  have hSf : q.2.forged = true → q2.forged = true := by
    intro hf
    rcases kid with j | e
    · exact forged_afterVerify _ _ _ _ _ hf
    · exact hf
  have hq2t : q2.tagged = q.2.tagged := by
    rcases kid with j | e <;> simp [hq2, mechAfter]
  -- The RP's state: accepted or rejected.
  have hs : (postOut msch ks mech cks H rs cover s q k0 kid hd b σ).1.2 =
      if b1 && b2 && b3 then accState H rs s k0 kid hd b else rejState H rs s k0 kid b := by
    simp only [postOut]; split_ifs <;> rfl
  rw [hz2, hs]
  split_ifs with hok
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨ok1, ok2⟩, ok3⟩ := hok
    refine ⟨base_acc H rs keep hB hc hu, ?_, ?_⟩
    · by_cases hf : q1.forged = true
      · exact Or.inl hf
      · right
        obtain ⟨hf0, hmem⟩ := hA1 (by simpa using hf)
        have g := hA.resolve_left (by simp [hf0])
        obtain ⟨k, hk, hck⟩ := g.spend _ _ _ (hmem ok1)
        rw [hc] at hk; cases hk
        refine ⟨fun n c t he => ?_, fun e he => ?_⟩
        · rw [hq1t] at he; exact g.spend n c t he
        · simp only [accState, List.mem_cons] at he
          rcases he with rfl | he
          · by_cases hk : kid = k0
            · left; subst hk; exact hc
            · right
              show collAfter H rs s b.n kid k0 ≠ []
              unfold collAfter
              rw [ite_cond_eq_true _ _ (eq_true ⟨hk, hck⟩)]
              simp
          · rcases g.bound e he with hb | hb
            · exact Or.inl hb
            · exact Or.inr (collAfter_ne_nil H rs hb)
    · by_cases hf : q2.forged = true
      · exact Or.inl hf
      · right
        obtain ⟨hf0, hmem⟩ := hS1 (by simpa using hf)
        have g := hS.resolve_left (by simp [hf0])
        refine ⟨fun j m σ' he => ?_, fun e he j hj => ?_⟩
        · rw [hq2t] at he; exact g.sig j m σ' he
        · simp only [accState, List.mem_cons] at he
          rcases he with rfl | he
          · obtain ⟨h', b', hm, heq⟩ := g.sig j _ σ (hmem ok3 j hj)
            exact ⟨h', b', hm, heq⟩
          · exact g.vouch e he j hj
  · refine ⟨⟨hB.fresh, base_collAfter H rs keep hB _ _ _, hB.used, hB.nodup, hB.kept⟩, ?_, ?_⟩
    · by_cases hf : q1.forged = true
      · exact Or.inl hf
      · right
        obtain ⟨hf0, -⟩ := hA1 (by simpa using hf)
        have g := hA.resolve_left (by simp [hf0])
        refine ⟨fun n c t he => ?_, fun e he => ?_⟩
        · rw [hq1t] at he; exact g.spend n c t he
        · rcases g.bound e he with hb | hb
          · exact Or.inl hb
          · exact Or.inr (collAfter_ne_nil H rs hb)
    · by_cases hf : q2.forged = true
      · exact Or.inl hf
      · right
        obtain ⟨hf0, -⟩ := hS1 (by simpa using hf)
        have g := hS.resolve_left (by simp [hf0])
        exact ⟨fun j m σ' he => by rw [hq2t] at he; exact g.sig j m σ' he, g.vouch⟩

theorem inv_step (t : Query J E C Hdr T Ev) (s : WState J E S Hdr T)
    (q : AState C T × RState J M Ev) (h : Inv H rs keep cover s q)
    (z : (Answer C T Ev × WState J E S Hdr T) × AState C T × RState J M Ev)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks mech cks)
      ((wImpl H rs keep cover t).run s)).run q)) :
    Inv H rs keep cover z.1.2 z.2 := by
  cases t with
  | challenge kid => exact inv_challenge H rs keep cover msch ks mech cks kid s q h z hz
  | moderate n c sc => exact inv_moderate H rs keep cover msch ks mech cks n c sc s q h z hz
  | authn j hd b => exact inv_authn H rs keep cover msch ks mech cks j hd b s q h z hz
  | post kid hd b σ => exact inv_post H rs keep cover msch ks mech cks kid hd b σ s q h z hz

end Invariant

/-! ## The bounds -/

section Bounds

variable (msch : AuthScheme Unit K (WMsg C T) T) (mech : AuthScheme J SK M Ev)
  (saltGen : ProbComp (ℕ → S)) (H : S → J ⊕ E → C) (keep : Bool) (cover : Hdr → Body T → M)
  (A : Adversary J E C Hdr T Ev)

/-- Every reachable state satisfies the invariant, for the salts the game drew. -/
theorem inv_reachable (z) (hz : z ∈ support (game msch mech saltGen H keep cover A)) :
    ∃ rs, Inv H rs keep cover z.1.2 z.2 := by
  unfold game at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨cks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨rs, -, hz⟩ := hz
  exact ⟨rs, OracleComp.simulateQ_run_simulateQ_run_preservesInv (jointImpl msch ks mech cks)
    (wImpl H rs keep cover) (Inv H rs keep cover)
    (fun t s q h z hz => inv_step H rs keep cover msch ks mech cks t s q h z hz) A _ _
    (inv_init H rs keep cover) hz⟩

/-- Each nonce opens at most one session, with certainty. -/
theorem onceEach_game :
    Pr{let z ← game msch mech saltGen H keep cover A}[¬ OnceEach z.1.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
    obtain ⟨rs, h⟩ := inv_reachable msch mech saltGen H keep cover A z hz
    exact not_not.mpr h.1.nodup

/-- **An RP that keeps the requester.** If the RP compares the requester with the one it
challenged, a receipt never moves to another requester, whatever the spend context holds. -/
theorem binding_keep (hk : keep = true) :
    Pr{let z ← game msch mech saltGen H keep cover A}[¬ Bound z.1.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
    obtain ⟨rs, h⟩ := inv_reachable msch mech saltGen H keep cover A z hz
    exact not_not.mpr (h.1.kept hk)

theorem bound_of_inv {rs : ℕ → S} {s : WState J E S Hdr T} {q : AState C T × RState J M Ev}
    (h : Inv H rs keep cover s q) (hf : q.1.forged = false) (hc : s.coll = []) : Bound s := by
  intro e he
  have g := h.2.1.resolve_left (by simp [hf])
  exact (g.bound e he).resolve_right (by simp [hc])

/-- **A receipt stays with its requester**, in the game: a POST accepted for a requester other
than the one its challenge was issued to means that the authenticator was forged or that the RP's
check ran into a collision of `H`. For any salts, any coverage, any requester mechanism. -/
theorem binding_game :
    Pr{let z ← game msch mech saltGen H keep cover A}[¬ Bound z.1.2] ≤
      Pr{let z ← game msch mech saltGen H keep cover A}[z.2.1.forged = true] +
        Pr{let z ← game msch mech saltGen H keep cover A}[z.1.2.coll ≠ []] := by
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => z.2.1.forged = true ∨ z.1.2.coll ≠ []) fun z hz hn => ?_) (prEvent_or_le _ _ _)
  by_contra hfc
  simp only [not_or, Bool.not_eq_true, ne_eq, not_not] at hfc
  obtain ⟨rs, hi⟩ := inv_reachable msch mech saltGen H keep cover A z hz
  exact hn (bound_of_inv H keep cover hi hfc.1 hfc.2)

/-- An accepted POST and a different POST that an honest requester authenticated, covered by the
same value. -/
def CoverColl (s : WState J E S Hdr T) : Prop :=
  ∃ e ∈ s.log, ∃ o ∈ s.sent, (e.hdr, e.body) ≠ (o.2.1, o.2.2) ∧
    cover e.hdr e.body = cover o.2.1 o.2.2

theorem vouched_of_inv {rs : ℕ → S} {s : WState J E S Hdr T}
    {q : AState C T × RState J M Ev}
    (h : Inv H rs keep cover s q) (hf : q.2.forged = false) (hd : ¬ CoverColl cover s) :
    Vouched s := by
  intro e he j hj
  have g := h.2.2.resolve_left (by simp [hf])
  obtain ⟨h', b', hm, heq⟩ := g.vouch e he j hj
  by_cases hb : (e.hdr, e.body) = (h', b')
  · simp only [Prod.mk.injEq] at hb
    rw [hb.1, hb.2]; exact hm
  · exact absurd ⟨e, he, (j, h', b'), hm, hb, heq⟩ hd

/-- **The requester vouches for the receipt**, in the game: a POST accepted for an honest
requester that the requester didn't authenticate means that evidence was forged or that the
coverage collided. -/
theorem vouched_game :
    Pr{let z ← game msch mech saltGen H keep cover A}[¬ Vouched z.1.2] ≤
      Pr{let z ← game msch mech saltGen H keep cover A}[z.2.2.forged = true] +
        Pr{let z ← game msch mech saltGen H keep cover A}[CoverColl cover z.1.2] := by
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => z.2.2.forged = true ∨ CoverColl cover z.1.2) fun z hz hn => ?_)
    (prEvent_or_le _ _ _)
  by_contra hfc
  simp only [not_or, Bool.not_eq_true] at hfc
  obtain ⟨rs, hi⟩ := inv_reachable msch mech saltGen H keep cover A z hz
  exact hn (vouched_of_inv H keep cover hi hfc.1 hfc.2)

/-! ## Reductions to the hash and the coverage -/

/-- Hash-binding advantage of `B`: it outputs a salt and two different requesters with the same
commitment. -/
noncomputable def hashBindAdv {X : Type} (H : S → X → C) (B : ProbComp (Option (S × X × X))) :
    ℝ≥0∞ :=
  Pr{let w ← B}[∃ r x x', w = some (r, x, x') ∧ x ≠ x' ∧ H r x = H r x']

/-- The reduction to the hash: run the game and output the first collision the RP ran into. -/
def hashRed : ProbComp (Option (S × (J ⊕ E) × (J ⊕ E))) :=
  (fun z => z.1.2.coll.head?) <$> game msch mech saltGen H keep cover A

theorem coll_le :
    Pr{let z ← game msch mech saltGen H keep cover A}[z.1.2.coll ≠ []] ≤
      hashBindAdv H (hashRed msch mech saltGen H keep cover A) := by
  unfold hashBindAdv hashRed
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hne => ?_
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨rs, hi⟩ := inv_reachable msch mech saltGen H keep cover A z hz
  have hb := hi.1.coll w (by rw [hw]; exact List.mem_cons_self ..)
  exact ⟨w.1, w.2.1, w.2.2, by simp [hw], hb.1, hb.2⟩

/-- Coverage-collision advantage of `B`: it outputs two different requests that are covered by
the same value. -/
noncomputable def coverAdv (B : ProbComp (Option ((Hdr × Body T) × (Hdr × Body T)))) : ℝ≥0∞ :=
  Pr{let w ← B}[∃ p : (Hdr × Body T) × (Hdr × Body T),
    w = some p ∧ p.1 ≠ p.2 ∧ cover p.1.1 p.1.2 = cover p.2.1 p.2.2]

theorem CoverColl.pair {s : WState J E S Hdr T} (h : CoverColl cover s) :
    ∃ p : (Hdr × Body T) × (Hdr × Body T), p.1 ≠ p.2 ∧ cover p.1.1 p.1.2 = cover p.2.1 p.2.2 := by
  obtain ⟨e, -, o, -, hne, hd⟩ := h
  exact ⟨((e.hdr, e.body), (o.2.1, o.2.2)), hne, hd⟩

/-- A coverage collision found in a final state, if there is one. -/
noncomputable def findCover (s : WState J E S Hdr T) :
    Option ((Hdr × Body T) × (Hdr × Body T)) := by
  classical
  exact if h : CoverColl cover s then some (Classical.choose (CoverColl.pair cover h)) else none

/-- The reduction to the coverage: run the game and output the collision. -/
noncomputable def coverRed : ProbComp (Option ((Hdr × Body T) × (Hdr × Body T))) :=
  (fun z => findCover cover z.1.2) <$> game msch mech saltGen H keep cover A

theorem coverColl_le :
    Pr{let z ← game msch mech saltGen H keep cover A}[CoverColl cover z.1.2] ≤
      coverAdv cover (coverRed msch mech saltGen H keep cover A) := by
  unfold coverAdv coverRed
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z _ hd => ?_
  refine ⟨Classical.choose (CoverColl.pair cover hd), ?_,
    Classical.choose_spec (CoverColl.pair cover hd)⟩
  simp only [findCover, dite_cond_eq_true (eq_true hd)]

/-! ## Reductions to the two authenticators -/

/-- The reduction to the RP–Moderator authenticator: sample the requesters' keys and the
salts, answer the mechanism's oracles locally, forward the authenticator queries. -/
def authRed : OracleComp (unifSpec + AuthSpec Unit (WMsg C T) T)
    ((Unit × WState J E S Hdr T) × RState J M Ev) := do
  let cks ← simulateQ coinsL mech.keygen
  let rs ← simulateQ coinsL saltGen
  (simulateQ (localR (authImpl mech cks)) (inner H rs keep cover A)).run AuthState.init

/-- The reduction to the requester mechanism: sample the authenticator keys and the salts, answer
the authenticator oracles locally, forward the mechanism queries. -/
def mechRed : OracleComp (unifSpec + AuthSpec J M Ev)
    ((Unit × WState J E S Hdr T) × AState C T) := do
  let ks ← simulateQ coinsL msch.keygen
  let rs ← simulateQ coinsL saltGen
  (simulateQ (localL (authImpl msch ks)) (inner H rs keep cover A)).run AuthState.init

theorem authExpR_authRed :
    authExpR msch (authRed mech saltGen H keep cover A) =
      (fun z => ((z.1, z.2.2), z.2.1)) <$> game msch mech saltGen H keep cover A := by
  unfold authExpR authRed game
  simp only [simulateQ_bind, StateT.run_bind, run_coins, bind_map_left, map_bind]
  refine bind_congr fun ks => bind_congr fun cks => bind_congr fun rs => ?_
  rw [run_localR]
  rfl

/-- The game with the two key families sampled in the other order. -/
def gameSwap : ProbComp ((Unit × WState J E S Hdr T) × AState C T × RState J M Ev) := do
  let cks ← mech.keygen
  let ks ← msch.keygen
  let rs ← saltGen
  (simulateQ (jointImpl msch ks mech cks) (inner H rs keep cover A)).run
    (AuthState.init, AuthState.init)

theorem authExpR_mechRed :
    authExpR mech (mechRed msch saltGen H keep cover A) =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> gameSwap msch mech saltGen H keep cover A := by
  unfold authExpR mechRed gameSwap
  simp only [simulateQ_bind, StateT.run_bind, run_coins, bind_map_left, map_bind]
  refine bind_congr fun cks => bind_congr fun ks => bind_congr fun rs => ?_
  rw [run_localL]
  rfl

theorem game_swap (p : (Unit × WState J E S Hdr T) × AState C T × RState J M Ev → Prop) :
    Pr{let z ← game msch mech saltGen H keep cover A}[p z] =
      Pr{let z ← gameSwap msch mech saltGen H keep cover A}[p z] :=
  EvalDistEq.prEvent_eq (EvalDistEq.bind_bind_swap _ _ _) p

/-- An authenticator forgery in the game is a forgery against the authenticator. -/
theorem forgedA_eq :
    Pr{let z ← game msch mech saltGen H keep cover A}[z.2.1.forged = true] =
      ufAdvR msch (authRed mech saltGen H keep cover A) := by
  unfold ufAdvR
  rw [authExpR_authRed, prEvent_map]

/-- A forgery of evidence in the game is a forgery against the mechanism. -/
theorem forgedR_eq :
    Pr{let z ← game msch mech saltGen H keep cover A}[z.2.2.forged = true] =
      ufAdvR mech (mechRed msch saltGen H keep cover A) := by
  unfold ufAdvR
  rw [game_swap, authExpR_mechRed, prEvent_map]

/-! ## The binding theorems against standard assumptions -/

/-- **A receipt stays with its requester.** No adversary, able to authenticate as any requester
in `E`, seeing every challenge, receipt and authenticated request, and able to pay for any spend
context, gets the RP to accept a receipt for a requester other than the one its challenge was
issued to, beyond the authenticator's forgery advantage and the hash-binding advantage. Nothing is
assumed of the requester mechanism. -/
theorem binding_std :
    Pr{let z ← game msch mech saltGen H keep cover A}[¬ Bound z.1.2] ≤
      ufAdvR msch (authRed mech saltGen H keep cover A) +
        hashBindAdv H (hashRed msch mech saltGen H keep cover A) := by
  refine (binding_game msch mech saltGen H keep cover A).trans ?_
  rw [forgedA_eq]
  gcongr
  exact coll_le msch mech saltGen H keep cover A

/-- **The requester vouches for the receipt.** A receipt POST accepted for an honest requester is
one that the requester authenticated, with that body, beyond the forgery advantage against the
mechanism and the chance that two different requests are covered by the same value. -/
theorem vouched_std :
    Pr{let z ← game msch mech saltGen H keep cover A}[¬ Vouched z.1.2] ≤
      ufAdvR mech (mechRed msch saltGen H keep cover A) +
        coverAdv cover (coverRed msch mech saltGen H keep cover A) := by
  refine (vouched_game msch mech saltGen H keep cover A).trans ?_
  rw [forgedR_eq]
  gcongr
  exact coverColl_le msch mech saltGen H keep cover A

end Bounds

end MoleGames.Requester
