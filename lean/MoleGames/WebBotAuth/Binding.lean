import MoleGames.WebBotAuth.Defs

/-!
# Binding Web Bot Auth to MOLE: the proofs

Binding goes both ways, and each direction rests on different assumptions.

* **Receipt to key** (`Bound`, `binding_std`): a receipt POST is accepted only under the key id
  its challenge committed to. An attacker who strips the operator's signature and signs with its
  own key gets the RP to recompute `c' = H r t'`, which differs from `c` unless `H` collides on
  the same salt, and then the spend context fails unless the authenticator was forged. The bound
  is the authenticator's forgery advantage plus the hash-binding advantage. It needs neither the
  signature scheme nor the body digest: it holds for `cov = false` too.
* **Signature to receipt** (`Vouched`, `vouched_std`): a receipt POST accepted under an honest
  operator's key id is one that operator signed, with that body. The bound is the signature
  scheme's strong unforgeability plus the collision resistance of the body digest. It needs the
  digest: without it (`cov = false`) the attacker keeps the operator's signature and puts in its
  own receipt, and the RP accepts with probability 1 (`swap_game`).

Each nonce also opens at most one session, with certainty (`onceEach_game`).

The reductions run the other primitive themselves, as in `ComposedReduction.lean`: against the
authenticator, `authRed` samples the signing keys and the salts and answers the signature
oracles locally; against the signature scheme, `sigRed` does the same with the authenticator.
The hash and digest reductions run the whole game and output the collision it recorded.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.WebBotAuth

variable {J E S C Hdr D T Sg K SK : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq D]
  [DecidableEq T] [DecidableEq Sg]

/-! ## Running the primitives' oracles -/

section Runs

variable (msch : AuthScheme Unit K (WMsg C T) T) (ks : Unit → K)
  (ssch : AuthScheme J SK (Hdr × Option D) Sg) (sks : J → SK)

theorem run_tagA (m : WMsg C T) (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) (tagA m)).run q =
      (fun t => (t, (q.1.afterTag () m t, q.2))) <$> msch.issue ks q.1.tagged () m := by
  simp [tagA, jointImpl, QueryImpl.onFst, authImpl, authTagImpl]

theorem run_verA (m : WMsg C T) (t : T) (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) (verA m t)).run q =
      pure (msch.verify ks q.1.tagged () m t,
        (q.1.afterVerify () m t (msch.verify ks q.1.tagged () m t), q.2)) := by
  simp [verA, jointImpl, QueryImpl.onFst, authImpl, authVerifyImpl]

theorem run_tagS (j : J) (m : Hdr × Option D) (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) (tagS j m)).run q =
      (fun σ => (σ, (q.1, q.2.afterTag j m σ))) <$> ssch.issue sks q.2.tagged j m := by
  simp [tagS, jointImpl, QueryImpl.onSnd, authImpl, authTagImpl]

theorem run_verS (j : J) (m : Hdr × Option D) (σ : Sg) (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) (verS j m σ)).run q =
      pure (ssch.verify sks q.2.tagged j m σ,
        (q.1, q.2.afterVerify j m σ (ssch.verify sks q.2.tagged j m σ))) := by
  simp [verS, jointImpl, QueryImpl.onSnd, authImpl, authVerifyImpl]

/-- The RP's signature verdict. -/
def sigCheck (q2 : SState J Hdr D Sg) (kid : J ⊕ E) (m : Hdr × Option D) (σ : Sg) : Bool :=
  match kid with
  | .inl j => ssch.verify sks q2.tagged j m σ
  | .inr _ => true

/-- The signature game's state after the RP's signature check. -/
def sigAfter (q2 : SState J Hdr D Sg) (kid : J ⊕ E) (m : Hdr × Option D) (σ : Sg) :
    SState J Hdr D Sg :=
  match kid with
  | .inl j => q2.afterVerify j m σ (ssch.verify sks q2.tagged j m σ)
  | .inr _ => q2

theorem run_sigOk (kid : J ⊕ E) (m : Hdr × Option D) (σ : Sg)
    (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) (sigOk (C := C) (T := T) kid m σ)).run q =
      pure (sigCheck ssch sks q.2 kid m σ, (q.1, sigAfter ssch sks q.2 kid m σ)) := by
  cases kid with
  | inl j => simp [sigOk, sigCheck, sigAfter, run_verS]
  | inr e => simp [sigOk, sigCheck, sigAfter]

variable (H : S → J ⊕ E → C) (rs : ℕ → S) (cov : Bool) (dg : Body T → D)

theorem run_challenge (kid : J ⊕ E) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) ((challengeStep H rs kid).run s)).run q =
      (fun t => ((Answer.challenge s.next (H (rs s.next) kid) t,
          { s with next := s.next + 1, chal := Function.update s.chal s.next (some kid) }),
        (q.1.afterTag () (WMsg.spend s.next (H (rs s.next) kid)) t, q.2))) <$>
        msch.issue ks q.1.tagged () (WMsg.spend s.next (H (rs s.next) kid)) := by
  simp [challengeStep, run_tagA]

theorem run_moderate (n : ℕ) (c : C) (sc : T) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) ((moderateStep (E := E) (S := S) n c sc).run s)).run q =
      if msch.verify ks q.1.tagged () (WMsg.spend n c) sc = true then
        (fun t => ((Answer.receipt (some t), s),
          ((q.1.afterVerify () (WMsg.spend n c) sc true).afterTag () (WMsg.receipt sc) t, q.2))) <$>
          msch.issue ks q.1.tagged () (WMsg.receipt sc)
      else pure ((Answer.receipt none, s), q) := by
  by_cases hv : msch.verify ks q.1.tagged () (WMsg.spend n c) sc = true
  · simp [moderateStep, run_verA, run_tagA, hv]
  · simp [moderateStep, run_verA, hv]

theorem run_sign (j : J) (h : Hdr) (b : Body T) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) ((signStep (E := E) (S := S) cov dg j h b).run s)).run q =
      (fun σ => ((Answer.sig σ, { s with opLog := (j, h, b) :: s.opLog }),
        (q.1, q.2.afterTag j (sigMsg cov dg h b) σ))) <$>
        ssch.issue sks q.2.tagged j (sigMsg cov dg h b) := by
  simp [signStep, run_tagS]

/-- The outcome of a receipt POST that passed the nonce checks. -/
def postOut (s : WState J E S Hdr T) (q : AState C T × SState J Hdr D Sg) (k0 kid : J ⊕ E)
    (h : Hdr) (b : Body T) (σ : Sg) :
    (Answer C T Sg × WState J E S Hdr T) × AState C T × SState J Hdr D Sg :=
  ((if msch.verify ks q.1.tagged () (WMsg.spend b.n (H (rs b.n) kid)) b.sc &&
        msch.verify ks q.1.tagged () (WMsg.receipt b.sc) b.rc &&
        sigCheck ssch sks q.2 kid (sigMsg cov dg h b) σ
      then (Answer.posted true, accState H rs s k0 kid h b)
      else (Answer.posted false, rejState H rs s k0 kid b)),
    ((q.1.afterVerify () (WMsg.spend b.n (H (rs b.n) kid)) b.sc
        (msch.verify ks q.1.tagged () (WMsg.spend b.n (H (rs b.n) kid)) b.sc)).afterVerify ()
        (WMsg.receipt b.sc) b.rc (msch.verify ks q.1.tagged () (WMsg.receipt b.sc) b.rc),
      sigAfter ssch sks q.2 kid (sigMsg cov dg h b) σ))

theorem run_post (kid : J ⊕ E) (h : Hdr) (b : Body T) (σ : Sg) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) :
    (simulateQ (jointImpl msch ks ssch sks) ((postStep H rs cov dg kid h b σ).run s)).run q =
      match s.chal b.n with
      | none => pure ((Answer.posted false, s), q)
      | some k0 =>
        if b.n ∈ s.used then pure ((Answer.posted false, s), q)
        else pure (postOut msch ks ssch sks H rs cov dg s q k0 kid h b σ) := by
  rcases hc : s.chal b.n with _ | k0
  · simp [postStep, hc]
  · by_cases hu : b.n ∈ s.used
    · simp [postStep, hc, hu]
    · simp only [postStep, StateT.run_mk, hc, hu, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        run_verA, pure_bind, run_sigOk, simulateQ_pure, StateT.run_pure,
        AuthState.afterVerify_tagged]
      rfl

end Runs

/-! ## The invariant -/

section Invariant

variable (H : S → J ⊕ E → C) (rs : ℕ → S) (cov : Bool) (dg : Body T → D)

/-- Facts that hold in every run. -/
structure Base (s : WState J E S Hdr T) : Prop where
  fresh : ∀ n, s.next ≤ n → s.chal n = none
  coll : ∀ w ∈ s.coll, w.2.1 ≠ w.2.2 ∧ H w.1 w.2.1 = H w.1 w.2.2
  used : ∀ e ∈ s.log, e.body.n ∈ s.used
  nodup : (s.log.map fun e => e.body.n).Nodup

/-- Facts that hold unless the authenticator was forged. -/
structure GoodA (s : WState J E S Hdr T) (q : AState C T) : Prop where
  spend : ∀ n c t, ((), WMsg.spend n c, t) ∈ q.tagged → ∃ k, s.chal n = some k ∧ c = H (rs n) k
  bound : ∀ e ∈ s.log, s.chal e.body.n = some e.kid ∨ s.coll ≠ []

/-- Facts that hold unless a signature was forged. -/
structure GoodS (s : WState J E S Hdr T) (q : SState J Hdr D Sg) : Prop where
  sig : ∀ j m σ, (j, m, σ) ∈ q.tagged → ∃ h b, (j, h, b) ∈ s.opLog ∧ m = sigMsg cov dg h b
  vouch : ∀ e ∈ s.log, ∀ j, e.kid = .inl j →
    ∃ h b, (j, h, b) ∈ s.opLog ∧ sigMsg cov dg e.hdr e.body = sigMsg cov dg h b

/-- The invariant. -/
def Inv (s : WState J E S Hdr T) (q : AState C T × SState J Hdr D Sg) : Prop :=
  Base H s ∧ (q.1.forged = true ∨ GoodA H rs s q.1) ∧ (q.2.forged = true ∨ GoodS cov dg s q.2)

theorem forged_afterVerify {I M X : Type} [DecidableEq I] [DecidableEq M] [DecidableEq X]
    (q : AuthState I M X) (i : I) (m : M) (t : X) (b : Bool) (h : q.forged = true) :
    (q.afterVerify i m t b).forged = true := by
  unfold AuthState.forged AuthState.afterVerify at *
  split_ifs <;> simp_all

theorem inv_init : Inv H rs cov dg (WState.init : WState J E S Hdr T)
    ((AuthState.init, AuthState.init) : AState C T × SState J Hdr D Sg) := by
  refine ⟨⟨fun _ _ => rfl, by simp [WState.init], by simp [WState.init], by simp [WState.init]⟩,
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

theorem base_collAfter {s : WState J E S Hdr T} (hB : Base H s) (n : ℕ) (kid k0 : J ⊕ E) :
    ∀ w ∈ collAfter H rs s n kid k0, w.2.1 ≠ w.2.2 ∧ H w.1 w.2.1 = H w.1 w.2.2 := by
  intro w hw
  rcases collAfter_mem H rs hw with hw | ⟨rfl, hg⟩
  · exact hB.coll w hw
  · exact hg

variable (msch : AuthScheme Unit K (WMsg C T) T) (ks : Unit → K)
  (ssch : AuthScheme J SK (Hdr × Option D) Sg) (sks : J → SK)

theorem inv_challenge (kid : J ⊕ E) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) (h : Inv H rs cov dg s q)
    (z : (Answer C T Sg × WState J E S Hdr T) × AState C T × SState J Hdr D Sg)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks ssch sks)
      ((challengeStep (D := D) (Sg := Sg) H rs kid).run s)).run q)) :
    Inv H rs cov dg z.1.2 z.2 := by
  rw [run_challenge, support_map] at hz
  obtain ⟨t, -, rfl⟩ := hz
  obtain ⟨hB, hA, hS⟩ := h
  have hfr : s.chal s.next = none := hB.fresh _ le_rfl
  refine ⟨⟨fun n hn => ?_, hB.coll, hB.used, hB.nodup⟩, ?_,
    hS.imp_right fun g => ⟨g.sig, g.vouch⟩⟩
  · have hn' : n ≠ s.next := by dsimp only at hn; omega
    show Function.update s.chal s.next (some kid) n = none
    rw [Function.update_of_ne hn']
    exact hB.fresh n (by dsimp only at hn; omega)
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
    (q : AState C T × SState J Hdr D Sg) (h : Inv H rs cov dg s q)
    (z : (Answer C T Sg × WState J E S Hdr T) × AState C T × SState J Hdr D Sg)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks ssch sks)
      ((moderateStep (E := E) (S := S) n c sc).run s)).run q)) :
    Inv H rs cov dg z.1.2 z.2 := by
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

theorem inv_sign (j : J) (hd : Hdr) (b : Body T) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) (h : Inv H rs cov dg s q)
    (z : (Answer C T Sg × WState J E S Hdr T) × AState C T × SState J Hdr D Sg)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks ssch sks)
      ((signStep (E := E) (S := S) cov dg j hd b).run s)).run q)) :
    Inv H rs cov dg z.1.2 z.2 := by
  rw [run_sign, support_map] at hz
  obtain ⟨σ, -, rfl⟩ := hz
  obtain ⟨hB, hA, hS⟩ := h
  refine ⟨⟨hB.fresh, hB.coll, hB.used, hB.nodup⟩, hA.imp_right fun g => ⟨g.spend, g.bound⟩, ?_⟩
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
theorem base_acc {s : WState J E S Hdr T} (hB : Base H s) {k0 kid : J ⊕ E} {hd : Hdr}
    {b : Body T} (hu : b.n ∉ s.used) : Base H (accState H rs s k0 kid hd b) := by
  refine ⟨hB.fresh, base_collAfter H rs hB _ _ _, fun e he => ?_, ?_⟩
  · simp only [accState, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · exact Or.inl rfl
    · exact Or.inr (hB.used e he)
  · simp only [accState, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨fun ⟨e, he, hn⟩ => hu (hn ▸ hB.used e he), hB.nodup⟩

theorem inv_post (kid : J ⊕ E) (hd : Hdr) (b : Body T) (σ : Sg) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) (h : Inv H rs cov dg s q)
    (z : (Answer C T Sg × WState J E S Hdr T) × AState C T × SState J Hdr D Sg)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks ssch sks)
      ((postStep H rs cov dg kid hd b σ).run s)).run q)) :
    Inv H rs cov dg z.1.2 z.2 := by
  rw [run_post] at hz
  obtain ⟨hB, hA, hS⟩ := h
  rcases hc : s.chal b.n with _ | k0
  · rw [hc, mem_support_pure_iff] at hz
    subst hz; exact ⟨hB, hA, hS⟩
  rw [hc] at hz
  dsimp only at hz
  by_cases hu : b.n ∈ s.used
  · rw [ite_cond_eq_true _ _ (eq_true hu), mem_support_pure_iff] at hz
    subst hz; exact ⟨hB, hA, hS⟩
  rw [ite_cond_eq_false _ _ (eq_false hu), mem_support_pure_iff] at hz
  subst hz
  -- Names for the three verdicts and the two primitive states after the checks.
  set m1 := WMsg.spend b.n (H (rs b.n) kid) with hm1
  set b1 := msch.verify ks q.1.tagged () m1 b.sc with hb1
  set b2 := msch.verify ks q.1.tagged () (WMsg.receipt b.sc) b.rc with hb2
  set b3 := sigCheck ssch sks q.2 kid (sigMsg cov dg hd b) σ with hb3
  set q1 := (q.1.afterVerify () m1 b.sc b1).afterVerify () (WMsg.receipt b.sc) b.rc b2 with hq1
  set q2 := sigAfter ssch sks q.2 kid (sigMsg cov dg hd b) σ with hq2
  have hz2 : (postOut msch ks ssch sks H rs cov dg s q k0 kid hd b σ).2 = (q1, q2) := rfl
  have hq1t : q1.tagged = q.1.tagged := by simp [hq1]
  -- If the authenticator was not forged, an accepted spend context was issued.
  have hA1 : q1.forged = false → q.1.forged = false ∧ (b1 = true → ((), m1, b.sc) ∈ q.1.tagged) := by
    intro hf
    obtain ⟨hf', -⟩ := AuthState.afterVerify_not_forged _ _ _ hf
    exact AuthState.afterVerify_not_forged _ _ _ hf'
  have hAf : q.1.forged = true → q1.forged = true := fun hf =>
    forged_afterVerify _ _ _ _ _ (forged_afterVerify _ _ _ _ _ hf)
  -- The same for the signature.
  have hS1 : q2.forged = false → q.2.forged = false ∧
      (b3 = true → ∀ j, kid = .inl j → (j, sigMsg cov dg hd b, σ) ∈ q.2.tagged) := by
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
    rcases kid with j | e <;> simp [hq2, sigAfter]
  -- The RP's state: accepted or rejected.
  have hs : (postOut msch ks ssch sks H rs cov dg s q k0 kid hd b σ).1.2 =
      if b1 && b2 && b3 then accState H rs s k0 kid hd b else rejState H rs s k0 kid b := by
    simp only [postOut]; split_ifs <;> rfl
  rw [hz2, hs]
  split_ifs with hok
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨ok1, ok2⟩, ok3⟩ := hok
    refine ⟨base_acc H rs hB hu, ?_, ?_⟩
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
  · refine ⟨⟨hB.fresh, base_collAfter H rs hB _ _ _, hB.used, hB.nodup⟩, ?_, ?_⟩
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

theorem inv_step (t : Query J E C Hdr T Sg) (s : WState J E S Hdr T)
    (q : AState C T × SState J Hdr D Sg) (h : Inv H rs cov dg s q)
    (z : (Answer C T Sg × WState J E S Hdr T) × AState C T × SState J Hdr D Sg)
    (hz : z ∈ support ((simulateQ (jointImpl msch ks ssch sks)
      ((wImpl H rs cov dg t).run s)).run q)) :
    Inv H rs cov dg z.1.2 z.2 := by
  cases t with
  | challenge kid => exact inv_challenge H rs cov dg msch ks ssch sks kid s q h z hz
  | moderate n c sc => exact inv_moderate H rs cov dg msch ks ssch sks n c sc s q h z hz
  | sign j hd b => exact inv_sign H rs cov dg msch ks ssch sks j hd b s q h z hz
  | post kid hd b σ => exact inv_post H rs cov dg msch ks ssch sks kid hd b σ s q h z hz

end Invariant

/-! ## The bounds -/

section Bounds

variable (msch : AuthScheme Unit K (WMsg C T) T) (ssch : AuthScheme J SK (Hdr × Option D) Sg)
  (saltGen : ProbComp (ℕ → S)) (H : S → J ⊕ E → C) (cov : Bool) (dg : Body T → D)
  (A : Adversary J E C Hdr T Sg)

/-- Every reachable state satisfies the invariant, for the salts the game drew. -/
theorem inv_reachable (z) (hz : z ∈ support (game msch ssch saltGen H cov dg A)) :
    ∃ rs, Inv H rs cov dg z.1.2 z.2 := by
  unfold game at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sks, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨rs, -, hz⟩ := hz
  exact ⟨rs, OracleComp.simulateQ_run_simulateQ_run_preservesInv (jointImpl msch ks ssch sks)
    (wImpl H rs cov dg) (Inv H rs cov dg)
    (fun t s q h z hz => inv_step H rs cov dg msch ks ssch sks t s q h z hz) A _ _
    (inv_init H rs cov dg) hz⟩

/-- Each nonce opens at most one session, with certainty. -/
theorem onceEach_game :
    Pr{let z ← game msch ssch saltGen H cov dg A}[¬ OnceEach z.1.2] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by
    obtain ⟨rs, h⟩ := inv_reachable msch ssch saltGen H cov dg A z hz
    exact not_not.mpr h.1.nodup

theorem bound_of_inv {rs : ℕ → S} {s : WState J E S Hdr T} {q : AState C T × SState J Hdr D Sg}
    (h : Inv H rs cov dg s q) (hf : q.1.forged = false) (hc : s.coll = []) : Bound s := by
  intro e he
  have g := h.2.1.resolve_left (by simp [hf])
  exact (g.bound e he).resolve_right (by simp [hc])

/-- **Receipt-to-key binding**, in the game: a POST accepted under a key id other than the one
its challenge committed to means the authenticator was forged or the RP's check ran into a
collision of `H`. For any salts, any body coverage, any signature scheme. -/
theorem binding_game :
    Pr{let z ← game msch ssch saltGen H cov dg A}[¬ Bound z.1.2] ≤
      Pr{let z ← game msch ssch saltGen H cov dg A}[z.2.1.forged = true] +
        Pr{let z ← game msch ssch saltGen H cov dg A}[z.1.2.coll ≠ []] := by
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => z.2.1.forged = true ∨ z.1.2.coll ≠ []) fun z hz hn => ?_) (prEvent_or_le _ _ _)
  by_contra hfc
  simp only [not_or, Bool.not_eq_true, ne_eq, not_not] at hfc
  obtain ⟨rs, hi⟩ := inv_reachable msch ssch saltGen H cov dg A z hz
  exact hn (bound_of_inv H cov dg hi hfc.1 hfc.2)

/-- A collision between the body of an accepted POST and the body an operator signed. -/
def DigColl (s : WState J E S Hdr T) : Prop :=
  ∃ e ∈ s.log, ∃ o ∈ s.opLog, e.body ≠ o.2.2 ∧ dg e.body = dg o.2.2

theorem vouched_of_inv {rs : ℕ → S} {s : WState J E S Hdr T}
    {q : AState C T × SState J Hdr D Sg} (hcov : cov = true)
    (h : Inv H rs cov dg s q) (hf : q.2.forged = false) (hd : ¬ DigColl dg s) : Vouched s := by
  intro e he j hj
  have g := h.2.2.resolve_left (by simp [hf])
  obtain ⟨h', b', hm, heq⟩ := g.vouch e he j hj
  subst hcov
  simp only [sigMsg, ite_true, Prod.mk.injEq, Option.some.injEq] at heq
  obtain ⟨rfl, hdg⟩ := heq
  by_cases hb : e.body = b'
  · rw [hb]; exact hm
  · exact absurd ⟨e, he, (j, e.hdr, b'), hm, hb, hdg⟩ hd

/-- **Signature-to-receipt binding**, in the game: with the body digest covered, a POST
accepted under an honest operator's key id that the operator didn't sign with that body means a
signature was forged or the digest collided. -/
theorem vouched_game (hcov : cov = true) :
    Pr{let z ← game msch ssch saltGen H cov dg A}[¬ Vouched z.1.2] ≤
      Pr{let z ← game msch ssch saltGen H cov dg A}[z.2.2.forged = true] +
        Pr{let z ← game msch ssch saltGen H cov dg A}[DigColl dg z.1.2] := by
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => z.2.2.forged = true ∨ DigColl dg z.1.2) fun z hz hn => ?_) (prEvent_or_le _ _ _)
  by_contra hfc
  simp only [not_or, Bool.not_eq_true] at hfc
  obtain ⟨rs, hi⟩ := inv_reachable msch ssch saltGen H cov dg A z hz
  exact hn (vouched_of_inv H cov dg hcov hi hfc.1 hfc.2)

/-! ## Reductions to the hash and the digest -/

/-- Hash-binding advantage of `B`: it outputs a salt and two different key ids with the same
commitment. -/
noncomputable def hashBindAdv {X : Type} (H : S → X → C) (B : ProbComp (Option (S × X × X))) :
    ℝ≥0∞ :=
  Pr{let w ← B}[∃ r x x', w = some (r, x, x') ∧ x ≠ x' ∧ H r x = H r x']

/-- The reduction to the hash: run the game and output the first collision the RP ran into. -/
def hashRed : ProbComp (Option (S × (J ⊕ E) × (J ⊕ E))) :=
  (fun z => z.1.2.coll.head?) <$> game msch ssch saltGen H cov dg A

theorem coll_le :
    Pr{let z ← game msch ssch saltGen H cov dg A}[z.1.2.coll ≠ []] ≤
      hashBindAdv H (hashRed msch ssch saltGen H cov dg A) := by
  unfold hashBindAdv hashRed
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz hne => ?_
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨rs, hi⟩ := inv_reachable msch ssch saltGen H cov dg A z hz
  have hb := hi.1.coll w (by rw [hw]; exact List.mem_cons_self ..)
  exact ⟨w.1, w.2.1, w.2.2, by simp [hw], hb.1, hb.2⟩

/-- Collision advantage of `B` against the body digest. -/
noncomputable def digestAdv (B : ProbComp (Option (Body T × Body T))) : ℝ≥0∞ :=
  Pr{let w ← B}[∃ p : Body T × Body T, w = some p ∧ p.1 ≠ p.2 ∧ dg p.1 = dg p.2]

theorem DigColl.pair {s : WState J E S Hdr T} (h : DigColl dg s) :
    ∃ p : Body T × Body T, p.1 ≠ p.2 ∧ dg p.1 = dg p.2 := by
  obtain ⟨e, -, o, -, hne, hd⟩ := h
  exact ⟨(e.body, o.2.2), hne, hd⟩

/-- A digest collision found in a final state, if there is one. -/
noncomputable def findDig (s : WState J E S Hdr T) : Option (Body T × Body T) := by
  classical
  exact if h : DigColl dg s then some (Classical.choose (DigColl.pair dg h)) else none

/-- The reduction to the digest: run the game and output the collision. -/
noncomputable def digRed : ProbComp (Option (Body T × Body T)) :=
  (fun z => findDig dg z.1.2) <$> game msch ssch saltGen H cov dg A

theorem digColl_le :
    Pr{let z ← game msch ssch saltGen H cov dg A}[DigColl dg z.1.2] ≤
      digestAdv dg (digRed msch ssch saltGen H cov dg A) := by
  unfold digestAdv digRed
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z _ hd => ?_
  refine ⟨Classical.choose (DigColl.pair dg hd), ?_, Classical.choose_spec (DigColl.pair dg hd)⟩
  simp only [findDig, dite_cond_eq_true (eq_true hd)]

/-! ## Reductions to the two authenticators -/

/-- The reduction to the RP–Moderator authenticator: sample the signing keys and the salts,
answer the signature oracles locally, forward the authenticator queries. -/
def authRed : OracleComp (unifSpec + AuthSpec Unit (WMsg C T) T)
    ((Unit × WState J E S Hdr T) × SState J Hdr D Sg) := do
  let sks ← simulateQ coinsL ssch.keygen
  let rs ← simulateQ coinsL saltGen
  (simulateQ (localR (authImpl ssch sks)) (inner H rs cov dg A)).run AuthState.init

/-- The reduction to the signature scheme: sample the authenticator keys and the salts, answer
the authenticator oracles locally, forward the signature queries. -/
def sigRed : OracleComp (unifSpec + AuthSpec J (Hdr × Option D) Sg)
    ((Unit × WState J E S Hdr T) × AState C T) := do
  let ks ← simulateQ coinsL msch.keygen
  let rs ← simulateQ coinsL saltGen
  (simulateQ (localL (authImpl msch ks)) (inner H rs cov dg A)).run AuthState.init

theorem authExpR_authRed :
    authExpR msch (authRed ssch saltGen H cov dg A) =
      (fun z => ((z.1, z.2.2), z.2.1)) <$> game msch ssch saltGen H cov dg A := by
  unfold authExpR authRed game
  simp only [simulateQ_bind, StateT.run_bind, run_coins, bind_map_left, map_bind]
  refine bind_congr fun ks => bind_congr fun sks => bind_congr fun rs => ?_
  rw [run_localR]
  rfl

/-- The game with the two key families sampled in the other order. -/
def gameSwap : ProbComp ((Unit × WState J E S Hdr T) × AState C T × SState J Hdr D Sg) := do
  let sks ← ssch.keygen
  let ks ← msch.keygen
  let rs ← saltGen
  (simulateQ (jointImpl msch ks ssch sks) (inner H rs cov dg A)).run
    (AuthState.init, AuthState.init)

theorem authExpR_sigRed :
    authExpR ssch (sigRed msch saltGen H cov dg A) =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> gameSwap msch ssch saltGen H cov dg A := by
  unfold authExpR sigRed gameSwap
  simp only [simulateQ_bind, StateT.run_bind, run_coins, bind_map_left, map_bind]
  refine bind_congr fun sks => bind_congr fun ks => bind_congr fun rs => ?_
  rw [run_localL]
  rfl

theorem game_swap (p : (Unit × WState J E S Hdr T) × AState C T × SState J Hdr D Sg → Prop) :
    Pr{let z ← game msch ssch saltGen H cov dg A}[p z] =
      Pr{let z ← gameSwap msch ssch saltGen H cov dg A}[p z] :=
  EvalDistEq.prEvent_eq (EvalDistEq.bind_bind_swap _ _ _) p

/-- An authenticator forgery in the game is a forgery against the authenticator. -/
theorem forgedA_eq :
    Pr{let z ← game msch ssch saltGen H cov dg A}[z.2.1.forged = true] =
      ufAdvR msch (authRed ssch saltGen H cov dg A) := by
  unfold ufAdvR
  rw [authExpR_authRed, prEvent_map]

/-- A signature forgery in the game is a forgery against the signature scheme. -/
theorem forgedS_eq :
    Pr{let z ← game msch ssch saltGen H cov dg A}[z.2.2.forged = true] =
      ufAdvR ssch (sigRed msch saltGen H cov dg A) := by
  unfold ufAdvR
  rw [game_swap, authExpR_sigRed, prEvent_map]

/-! ## The binding theorems against standard assumptions -/

/-- **Receipt-to-key binding.** No adversary, holding any keys other than the honest
operators', seeing every challenge, receipt and signed request, and able to pay for any spend
context, gets the RP to accept a receipt under a key id other than the one its challenge
committed to, beyond the authenticator's forgery advantage and the hash-binding advantage. -/
theorem binding_std :
    Pr{let z ← game msch ssch saltGen H cov dg A}[¬ Bound z.1.2] ≤
      ufAdvR msch (authRed ssch saltGen H cov dg A) +
        hashBindAdv H (hashRed msch ssch saltGen H cov dg A) := by
  refine (binding_game msch ssch saltGen H cov dg A).trans ?_
  rw [forgedA_eq]
  gcongr
  exact coll_le msch ssch saltGen H cov dg A

/-- **Signature-to-receipt binding.** With the body digest in the signature, a receipt POST
accepted under an honest operator's key id carries a body that operator signed, beyond the
signature scheme's (strong) forgery advantage and the digest's collision advantage. -/
theorem vouched_std (hcov : cov = true) :
    Pr{let z ← game msch ssch saltGen H cov dg A}[¬ Vouched z.1.2] ≤
      ufAdvR ssch (sigRed msch saltGen H cov dg A) +
        digestAdv dg (digRed msch ssch saltGen H cov dg A) := by
  refine (vouched_game msch ssch saltGen H cov dg A hcov).trans ?_
  rw [forgedS_eq]
  gcongr
  exact digColl_le msch ssch saltGen H cov dg A

end Bounds

end MoleGames.WebBotAuth
