import MoleGames.AuthAdv
import MoleGames.Requester.Hiding

/-!
# A Moderator that doesn't follow the protocol, and requests without authentication

In `Binding.lean` nobody but the honest parties can produce spend contexts and receipts. With a
MAC, though, the Moderator holds the same key as the Relying Party (RP), and can produce any of
them. This file gives the adversary that key, and looks at what the commitment has to do for
requests without authentication.

## The game

The adversary is the Moderator together with every requester. It

* has the RP challenge any requester, and sees the nonce `n` and the commitment `c = H r k`;
* delivers a receipt for any issued nonce, with any commitment, as any requester.

It makes the spend context and the receipt itself, so the RP's checks of those always pass and are
left out. The only check left is that the commitment in the spend context is the one the RP
computes for the requester that delivers the receipt. The RP doesn't check that the nonce is
unused either. Both make the RP accept more, so the bound holds for the RP that does check.

Requesters are any type `R`. An RP that accepts requests without authentication takes
`R = Option X`, with `none` for all of them.

## Results

* `moderator_binding`: if every spend context has a commitment, a receipt stays with its requester
  even against this adversary, up to the probability of producing the commitment for a requester
  that the RP didn't commit to under that salt. That is the forgery advantage against `H` as a MAC
  with the salt as its key, for one MAC query per key. A salt that the adversary can compute gives
  nothing here, so the key that salts are derived from can't be the one the Moderator holds.
* `strip_game`: if spend contexts for requests without authentication have no commitment, and
  the RP takes a missing commitment to mean such a request, the Moderator strips the commitment and
  the receipt is accepted from anybody, with probability 1.
* `omission_leaks`: with the same omission, one spend context tells the Moderator whether the
  request was authenticated, with advantage 1. If every spend context has a commitment, this is a
  case of `hiding_fresh` and `hiding_prf`, which hold for any type of identifiers, so for
  `Option X`.

An RP that keeps the requester next to the nonce (`binding_keep`) needs none of this: that theorem
holds with certainty for every authenticator, also for one that anybody can forge.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Requester.Moderator

variable {S R C X : Type} [DecidableEq R] [DecidableEq C]

/-- What the adversary asks of the RP. -/
inductive Query (R C : Type)
  | challenge (k : R)
  | post (n : ℕ) (c : C) (k : R)

/-- Answers. -/
inductive Answer (C : Type)
  | challenge (n : ℕ) (c : C)
  | posted (ok : Bool)

/-- The adversary's interface. -/
@[reducible] def Spec (R C : Type) := Query R C →ₒ Answer C

/-- The RP's record. -/
structure State (R : Type) where
  /-- The next nonce. -/
  next : ℕ
  /-- The requester each challenge was issued to. The RP doesn't use it to decide. -/
  chal : ℕ → Option R
  /-- Accepted receipts, newest first: the nonce and the requester they were accepted for. -/
  log : List (ℕ × R)

/-- Initial state. -/
def State.init : State R := ⟨0, fun _ => none, []⟩

/-- The RP. Computing a commitment and checking one are the two oracles of `H` as a MAC, with the
nonce as the index of the key. -/
def rpImpl : QueryImpl (Spec R C) (StateT (State R) (OracleComp (AuthSpec ℕ R C))) := fun q =>
  match q with
  | .challenge k => StateT.mk fun s =>
      (fun c => (Answer.challenge s.next c,
        { s with next := s.next + 1, chal := Function.update s.chal s.next (some k) })) <$>
        tagQ s.next k
  | .post n c k => StateT.mk fun s =>
      match s.chal n with
      | none => pure (Answer.posted false, s)
      | some _ =>
        (fun ok => (Answer.posted ok, if ok then { s with log := (n, k) :: s.log } else s)) <$>
          verQ n k c

/-- `H` as a MAC with the salt as its key, one key per nonce. -/
def commitMac (H : S → R → C) (saltGen : ProbComp (ℕ → S)) : AuthScheme ℕ S R C :=
  AuthScheme.ofMac saltGen H

/-- The RP against the adversary, as an adversary against `commitMac`. -/
def inner (A : OracleComp (Spec R C) Unit) : OracleComp (AuthSpec ℕ R C) (Unit × State R) :=
  (simulateQ rpImpl A).run State.init

/-- The game: sample the salts, and run the RP against the adversary. -/
def game (H : S → R → C) (saltGen : ProbComp (ℕ → S)) (A : OracleComp (Spec R C) Unit) :
    ProbComp ((Unit × State R) × AuthState ℕ R C) :=
  authExp (commitMac H saltGen) (inner A)

/-- Every receipt was accepted for the requester its challenge was issued to. -/
def Bound (s : State R) : Prop := ∀ e ∈ s.log, s.chal e.1 = some e.2

/-! ## A commitment in every spend context -/

/-- The invariant. -/
structure Inv (s : State R) (q : AuthState ℕ R C) : Prop where
  fresh : ∀ n, s.next ≤ n → s.chal n = none
  tagged : ∀ n k c, (n, k, c) ∈ q.tagged → s.chal n = some k
  bound : q.forged = true ∨ Bound s

theorem inv_step (sch : AuthScheme ℕ S R C) (ks : ℕ → S) (t : Query R C) (s : State R)
    (q : AuthState ℕ R C) (h : Inv s q) (z : (Answer C × State R) × AuthState ℕ R C)
    (hz : z ∈ support ((simulateQ (authImpl sch ks) ((rpImpl t).run s)).run q)) :
    Inv z.1.2 z.2 := by
  cases t with
  | challenge k =>
    simp only [rpImpl, StateT.run_mk, simulateQ_map, StateT.run_map, run_tagQ, support_map,
      Set.mem_image] at hz
    obtain ⟨_, ⟨c, -, rfl⟩, rfl⟩ := hz
    have hfr : s.chal s.next = none := h.fresh _ le_rfl
    refine ⟨fun n hn => ?_, fun n k' c' he => ?_, h.bound.imp (by simp) fun hb e he => ?_⟩
    · dsimp only at hn ⊢
      rw [Function.update_of_ne (by omega)]
      exact h.fresh n (by omega)
    · simp only [AuthState.afterTag_tagged, List.mem_cons, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl, -⟩ | he
      · simp
      · have hk := h.tagged n k' c' he
        have hne : n ≠ s.next := fun hx => by rw [hx, hfr] at hk; cases hk
        simpa [Function.update_of_ne hne] using hk
    · have hk := hb e he
      have hne : e.1 ≠ s.next := fun hx => by rw [hx, hfr] at hk; cases hk
      simpa [Function.update_of_ne hne] using hk
  | post n c k =>
    rcases hc : s.chal n with _ | k0
    · simp only [rpImpl, StateT.run_mk, hc, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at hz
      subst hz; exact h
    · simp only [rpImpl, StateT.run_mk, hc, simulateQ_map, StateT.run_map, run_verQ, map_pure,
        mem_support_pure_iff] at hz
      subst hz
      generalize hv : sch.verify ks q.tagged n k c = v
      cases v with
      | false => simpa using h
      | true =>
        refine ⟨h.fresh, fun n' k' c' he => h.tagged n' k' c' (by simpa using he), ?_⟩
        by_cases hf : (q.afterVerify n k c true).forged = true
        · exact Or.inl hf
        · right
          obtain ⟨hf0, hm⟩ := q.afterVerify_not_forged n k (by simpa using hf)
          have hb := h.bound.resolve_left (by simp [hf0])
          intro e he
          simp only [↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he
          · exact h.tagged n k c (hm rfl)
          · exact hb e he

/-- **With a commitment in every spend context, a receipt stays with its requester even if the
Moderator doesn't follow the protocol.** The Moderator holds the key of the spend context and the
receipt. The bound is its advantage in producing the commitment for a requester that the RP
didn't commit to under that nonce's salt. -/
theorem moderator_binding (H : S → R → C) (saltGen : ProbComp (ℕ → S))
    (A : OracleComp (Spec R C) Unit) :
    Pr{let z ← game H saltGen A}[¬ Bound z.1.2] ≤ ufAdv (commitMac H saltGen) (inner A) := by
  unfold ufAdv
  refine prEvent_mono_of_support _ _ _ fun z hz hn => ?_
  unfold game authExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  have hi := OracleComp.simulateQ_run_simulateQ_run_preservesInv
    (authImpl (commitMac H saltGen) ks) rpImpl Inv
    (fun t s q h z hz => inv_step (commitMac H saltGen) ks t s q h z hz) A _ _
    ⟨fun _ _ => rfl, by simp [AuthState.init], Or.inr (by simp [Bound, State.init])⟩ hz
  exact hi.bound.resolve_right hn

/-! ## No commitment for requests without authentication -/

/-- An RP that leaves the commitment out for requests without authentication (`none`). -/
def omitted (H : S → X → C) (r : S) (x : Option X) : Option C := x.map (H r)

/-- The Moderator that has an authenticated requester `x` challenged, strips the commitment, and
delivers the receipt without authentication. -/
def stripAttacker (x : X) : OracleComp (Spec (Option X) (Option C)) Unit := do
  let a ← ((Spec (Option X) (Option C)).query (.challenge (some x)) :
    OracleComp (Spec (Option X) (Option C)) (Answer (Option C)))
  match a with
  | .challenge n _ => do
    let _ ← ((Spec (Option X) (Option C)).query (.post n none none) :
      OracleComp (Spec (Option X) (Option C)) (Answer (Option C)))
    pure ()
  | _ => pure ()

/-- **Stripping.** If a missing commitment means a request without authentication, the Moderator
turns the receipt of an authenticated requester into one that is accepted from anybody, with
probability 1. -/
theorem strip_game [DecidableEq X] (H : S → X → C) (saltGen : ProbComp (ℕ → S)) (x : X) :
    Pr{let z ← game (omitted H) saltGen (stripAttacker x)}[¬ Bound z.1.2] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold game authExp at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨ks, -, hz⟩ := hz
  simp [inner, stripAttacker, rpImpl, State.init, commitMac, omitted] at hz
  subst hz
  simp [Bound]

/-- The Moderator that asks for one spend context, for no authentication or for `x`, and looks
whether there is a commitment. -/
def omissionView (x : X) : OracleComp (Hiding.VSpec (Option X) (Option C)) Bool := do
  let p ← ((Hiding.VSpec (Option X) (Option C)).query (none, some x) :
    OracleComp (Hiding.VSpec (Option X) (Option C)) (ℕ × Option C))
  return p.2.isSome

/-- **Omission leaks.** If spend contexts for requests without authentication have no commitment,
the Moderator tells them apart from the others with advantage 1, however the salts are made. -/
theorem omission_leaks (H : S → X → C) (salt : ProbComp S) (x : X) :
    Hiding.hideAdv (omitted H) salt (omissionView x) = 1 := by
  have h0 : Pr{let z ← Hiding.hideExp (omitted H) salt false (omissionView x)}[z.1 = true] = 0 := by
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
    simp [Hiding.hideExp, omissionView, Hiding.hideImpl, Hiding.pick, omitted] at hz
    obtain ⟨_, -, rfl⟩ := hz
    simp
  have h1 : Pr{let z ← Hiding.hideExp (omitted H) salt true (omissionView x)}[z.1 = true] = 1 := by
    refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
    simp [Hiding.hideExp, omissionView, Hiding.hideImpl, Hiding.pick, omitted] at hz
    obtain ⟨_, -, rfl⟩ := hz
    simp
  unfold Hiding.hideAdv
  rw [h0, h1]
  simp

end MoleGames.Requester.Moderator
