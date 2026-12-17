import MoleGames.Basic

/-!
# Multi-key MAC games

The receipt, the spend context and the refund context in the MOLE moderation draft are HMACs
under a key that a Relying Party (RP) shares with its Moderator. We treat HMAC as a
deterministic MAC `mac : K → M → T` under keys indexed by `I` (one index per RP key, so a
shared platform key is one index used by several RPs).

The game gives the adversary two oracles:

* `tag (i, m)` returns `mac (k i) m` and records `(i, m, tag)`;
* `verify (i, m, t)` returns whether `mac (k i) m = t`.

Two flags record the two ways an adversary can win:

* `forged`: some `verify` query returned `true` on an `(i, m, t)` that the tagging oracle never
  returned (unforgeability under chosen-message and verification attack, UF-CMVA, in its strong
  form; HMAC is deterministic, so this is the same as a valid tag on a message never tagged
  under that key);
* `collided`: two tag queries on different `(i, m)` returned the same tag.

Both are named assumptions here, not proved: for HMAC they follow from HMAC being a PRF, the
collision term being a birthday bound in the tag length.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames

/-- Oracle interface of the MAC games: a tagging oracle and a verification oracle. -/
@[reducible] def MacSpec (I M T : Type) := ((I × M) →ₒ T) + ((I × M × T) →ₒ Bool)

/-- A deterministic MAC with a key per index. -/
structure MacScheme (I K M T : Type) where
  /-- Key generation: one key per index. -/
  keygen : ProbComp (I → K)
  /-- The tag function (HMAC in the drafts). -/
  mac : K → M → T

/-- State of the MAC games: what was tagged, and the two win flags. -/
structure MacState (I M T : Type) where
  /-- Every tag query so far, newest first, with its answer. -/
  tagged : List (I × M × T)
  /-- A verification query accepted a message that was never tagged under that index. -/
  forged : Bool
  /-- Two tag queries on different `(index, message)` pairs returned the same tag. -/
  collided : Bool

/-- Initial MAC game state. -/
def MacState.init {I M T : Type} : MacState I M T := ⟨[], false, false⟩

variable {I K M T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq T]

/-- The tagging oracle. -/
def macTagImpl (sch : MacScheme I K M T) (ks : I → K) :
    QueryImpl ((I × M) →ₒ T) (StateT (MacState I M T) ProbComp) := fun im => do
  let st ← get
  let t := sch.mac (ks im.1) im.2
  set ({ tagged := (im.1, im.2, t) :: st.tagged
         forged := st.forged
         collided := st.collided ||
           decide (∃ e ∈ st.tagged, e.2.2 = t ∧ (e.1 ≠ im.1 ∨ e.2.1 ≠ im.2)) } :
    MacState I M T)
  return t

/-- The verification oracle. -/
def macVerifyImpl (sch : MacScheme I K M T) (ks : I → K) :
    QueryImpl ((I × M × T) →ₒ Bool) (StateT (MacState I M T) ProbComp) := fun q => do
  let st ← get
  let b := decide (sch.mac (ks q.1) q.2.1 = q.2.2)
  set ({ tagged := st.tagged
         forged := st.forged ||
           (b && !decide ((q.1, q.2.1, q.2.2) ∈ st.tagged))
         collided := st.collided } : MacState I M T)
  return b

/-- Both MAC oracles. -/
def macImpl (sch : MacScheme I K M T) (ks : I → K) :
    QueryImpl (MacSpec I M T) (StateT (MacState I M T) ProbComp) :=
  macTagImpl sch ks + macVerifyImpl sch ks

/-- Run a MAC adversary `B`: sample the keys and answer its queries. -/
def macExp (sch : MacScheme I K M T) {α : Type} (B : OracleComp (MacSpec I M T) α) :
    ProbComp (α × MacState I M T) := do
  let ks ← sch.keygen
  (simulateQ (macImpl sch ks) B).run MacState.init

/-- Ask the tagging oracle. -/
def tagQ (i : I) (m : M) : OracleComp (MacSpec I M T) T :=
  (MacSpec I M T).query (Sum.inl (i, m))

/-- Ask the verification oracle. -/
def verQ (i : I) (m : M) (t : T) : OracleComp (MacSpec I M T) Bool :=
  (MacSpec I M T).query (Sum.inr (i, m, t))

end MoleGames

namespace MoleGames

variable {I K M T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq T]

/-- MAC game state after a tag query on `(i, m)` answered with `t`. -/
def MacState.afterTag (q : MacState I M T) (i : I) (m : M) (t : T) : MacState I M T :=
  { tagged := (i, m, t) :: q.tagged
    forged := q.forged
    collided := q.collided ||
      decide (∃ e ∈ q.tagged, e.2.2 = t ∧ (e.1 ≠ i ∨ e.2.1 ≠ m)) }

/-- MAC game state after a verification query on `(i, m, t)` answered with `b`. -/
def MacState.afterVerify (q : MacState I M T) (i : I) (m : M) (t : T) (b : Bool) :
    MacState I M T :=
  { tagged := q.tagged
    forged := q.forged || (b && !decide ((i, m, t) ∈ q.tagged))
    collided := q.collided }

@[simp] theorem run_tagQ (sch : MacScheme I K M T) (ks : I → K) (i : I) (m : M)
    (q : MacState I M T) :
    (simulateQ (macImpl sch ks) (tagQ i m)).run q =
      pure (sch.mac (ks i) m, q.afterTag i m (sch.mac (ks i) m)) := by
  simp [tagQ, macImpl, macTagImpl, MacState.afterTag]

@[simp] theorem run_verQ (sch : MacScheme I K M T) (ks : I → K) (i : I) (m : M) (t : T)
    (q : MacState I M T) :
    (simulateQ (macImpl sch ks) (verQ i m t)).run q =
      pure (decide (sch.mac (ks i) m = t),
        q.afterVerify i m t (decide (sch.mac (ks i) m = t))) := by
  simp [verQ, macImpl, macVerifyImpl, MacState.afterVerify]

section facts

variable (q : MacState I M T) (i : I) (m : M)

@[simp] theorem MacState.afterTag_tagged (t : T) :
    (q.afterTag i m t).tagged = (i, m, t) :: q.tagged := rfl
@[simp] theorem MacState.afterTag_forged (t : T) : (q.afterTag i m t).forged = q.forged := rfl
@[simp] theorem MacState.afterVerify_tagged (t : T) (b : Bool) :
    (q.afterVerify i m t b).tagged = q.tagged := rfl
@[simp] theorem MacState.afterVerify_collided (t : T) (b : Bool) :
    (q.afterVerify i m t b).collided = q.collided := rfl

/-- If a verification did not raise `forged`, it was not raised before, and an accepted
message and tag were returned by the tagging oracle under that index. -/
theorem MacState.afterVerify_not_forged {t : T} {b : Bool}
    (h : (q.afterVerify i m t b).forged = false) :
    q.forged = false ∧ (b = true → (i, m, t) ∈ q.tagged) := by
  simp only [afterVerify, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_true_eq] at h
  refine ⟨h.1, fun hb => ?_⟩
  rcases h.2 with h | h
  · simp [hb] at h
  · exact h

/-- If a tag query did not raise `collided`, it was not raised before, and no earlier tag on
a different `(index, message)` equals the new tag. -/
theorem MacState.afterTag_not_collided {t : T} (h : (q.afterTag i m t).collided = false) :
    q.collided = false ∧ ∀ e ∈ q.tagged, e.2.2 = t → e.1 = i ∧ e.2.1 = m := by
  simp only [afterTag, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and,
    not_or, not_not] at h
  exact ⟨h.1, fun e he het => h.2 e he het⟩

end facts

end MoleGames
