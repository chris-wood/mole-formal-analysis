import MoleGames.Basic

/-!
# Abstract authenticators for the spend context, receipt and refund context

The moderation draft leaves the spend context, the receipt and the refund context to the
deployment. Its examples use HMAC under a key the Relying Party (RP) shares with its Moderator,
and it names digital signatures and an out-of-band lookup (a UUID the Moderator hands out and
later looks up) as alternatives. The proofs therefore work against an abstract authenticator,
`AuthScheme`, that covers all three:

* `keygen` samples one key per index `I` (one index per RP key; a shared platform key is one
  index used by several RPs);
* `issue ks recs i m` produces a value (a tag, a signature, a handle) for the message `m` under
  index `i`. It may be randomized (signatures, fresh handles), and it may read `recs`, the
  records of everything issued so far (the Moderator's table in the lookup deployment);
* `verify ks recs i m t` checks a value. It may also read the records.

Messages are typed: the message type of the moderation game is a sum type whose constructor is
the role (spend context, receipt, refund context). How a deployment turns a typed message into
the bytes it actually MACs, signs or stores is a separate step, `AuthScheme.comap` in
`MoleGames/Deployments`, and that is where role separation is won or lost.

The game gives the adversary two oracles:

* `tag (i, m)` runs `issue` and records `(i, m, t)`;
* `verify (i, m, t)` runs `verify`.

It records two ways to win:

* a forgery: some `verify` query accepted an `(i, m, t)` that the tagging oracle never returned.
  Each forgery is stored with the earlier issue of the same value `t`, if there was one, so that
  a forgery can be classified (`AuthAdv`): a value never issued at all, a value issued for a
  message of another role, or a value issued for the same role but other contents or another
  index;
* `collided`: two tag queries on different `(i, m)` returned the same value.

Both are named assumptions about a scheme, not proved here for the abstract scheme. The
deployment files reduce them to standard assumptions for each concrete construction.
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames

/-- Oracle interface of the authenticator games: a tagging oracle and a verification oracle. -/
@[reducible] def AuthSpec (I M T : Type) := ((I × M) →ₒ T) + ((I × M × T) →ₒ Bool)

/-- An authenticator for typed messages, with one key per index. Both algorithms see the
records of what was issued so far, which the lookup deployment needs. -/
structure AuthScheme (I K M T : Type) where
  /-- Key generation: one key per index. -/
  keygen : ProbComp (I → K)
  /-- Produce a value for message `m` under index `i`. -/
  issue : (I → K) → List (I × M × T) → I → M → ProbComp T
  /-- Check a value for message `m` under index `i`. -/
  verify : (I → K) → List (I × M × T) → I → M → T → Bool

/-- A forgery: the accepted `(i, m, t)` and the index and message under which `t` had already
been issued, if any. -/
abbrev Forgery (I M T : Type) := (I × M × T) × Option (I × M)

/-- State of the authenticator games: what was issued, the forgeries, and the collision
flag. -/
structure AuthState (I M T : Type) where
  /-- Every tag query so far, newest first, with its answer. -/
  tagged : List (I × M × T)
  /-- Every verification query that accepted a message and value pair the tagging oracle never
  returned, newest first. -/
  forgeries : List (Forgery I M T)
  /-- Two tag queries on different `(index, message)` pairs returned the same value. -/
  collided : Bool

/-- Some verification accepted a message that was never tagged under that index with that
value. -/
def AuthState.forged {I M T : Type} (q : AuthState I M T) : Bool := !q.forgeries.isEmpty

/-- Initial game state. -/
def AuthState.init {I M T : Type} : AuthState I M T := ⟨[], [], false⟩

variable {I K M T : Type} [DecidableEq I] [DecidableEq M] [DecidableEq T]

/-- The earlier issue of value `t`, if any. -/
def priorIssue (tagged : List (I × M × T)) (t : T) : Option (I × M) :=
  (tagged.find? fun e => decide (e.2.2 = t)).map fun e => (e.1, e.2.1)

/-- Game state after a tag query on `(i, m)` answered with `t`. -/
def AuthState.afterTag (q : AuthState I M T) (i : I) (m : M) (t : T) : AuthState I M T :=
  { tagged := (i, m, t) :: q.tagged
    forgeries := q.forgeries
    collided := q.collided ||
      decide (∃ e ∈ q.tagged, e.2.2 = t ∧ (e.1 ≠ i ∨ e.2.1 ≠ m)) }

/-- Game state after a verification query on `(i, m, t)` answered with `b`. -/
def AuthState.afterVerify (q : AuthState I M T) (i : I) (m : M) (t : T) (b : Bool) :
    AuthState I M T :=
  { tagged := q.tagged
    forgeries := if b && !decide ((i, m, t) ∈ q.tagged)
      then ((i, m, t), priorIssue q.tagged t) :: q.forgeries else q.forgeries
    collided := q.collided }

/-- The tagging oracle. -/
def authTagImpl (sch : AuthScheme I K M T) (ks : I → K) :
    QueryImpl ((I × M) →ₒ T) (StateT (AuthState I M T) ProbComp) := fun im => do
  let st ← get
  let t ← (sch.issue ks st.tagged im.1 im.2 : ProbComp T)
  set (st.afterTag im.1 im.2 t)
  return t

/-- The verification oracle. -/
def authVerifyImpl (sch : AuthScheme I K M T) (ks : I → K) :
    QueryImpl ((I × M × T) →ₒ Bool) (StateT (AuthState I M T) ProbComp) := fun q => do
  let st ← get
  let b := sch.verify ks st.tagged q.1 q.2.1 q.2.2
  set (st.afterVerify q.1 q.2.1 q.2.2 b)
  return b

/-- Both oracles. -/
def authImpl (sch : AuthScheme I K M T) (ks : I → K) :
    QueryImpl (AuthSpec I M T) (StateT (AuthState I M T) ProbComp) :=
  authTagImpl sch ks + authVerifyImpl sch ks

/-- Run an adversary `B` against the authenticator: sample the keys and answer its queries. -/
def authExp (sch : AuthScheme I K M T) {α : Type} (B : OracleComp (AuthSpec I M T) α) :
    ProbComp (α × AuthState I M T) := do
  let ks ← sch.keygen
  (simulateQ (authImpl sch ks) B).run AuthState.init

/-- Ask the tagging oracle. -/
def tagQ (i : I) (m : M) : OracleComp (AuthSpec I M T) T :=
  (AuthSpec I M T).query (Sum.inl (i, m))

/-- Ask the verification oracle. -/
def verQ (i : I) (m : M) (t : T) : OracleComp (AuthSpec I M T) Bool :=
  (AuthSpec I M T).query (Sum.inr (i, m, t))

/-- A deterministic MAC as an authenticator: the value is `f (ks i) m`, and checking recomputes
it. The draft's HMAC examples are of this form, with `f` HMAC over an encoding of the message
(see `MoleGames/Deployments`). -/
def AuthScheme.ofMac (keygen : ProbComp (I → K)) (f : K → M → T) : AuthScheme I K M T where
  keygen := keygen
  issue ks _ i m := pure (f (ks i) m)
  verify ks _ i m t := decide (f (ks i) m = t)

@[simp] theorem AuthScheme.ofMac_keygen (kg : ProbComp (I → K)) (f : K → M → T) :
    (AuthScheme.ofMac kg f).keygen = kg := rfl
@[simp] theorem AuthScheme.ofMac_issue (kg : ProbComp (I → K)) (f : K → M → T) ks recs i m :
    (AuthScheme.ofMac kg f).issue ks recs i m = pure (f (ks i) m) := rfl
@[simp] theorem AuthScheme.ofMac_verify (kg : ProbComp (I → K)) (f : K → M → T) ks recs i m t :
    (AuthScheme.ofMac kg f).verify ks recs i m t = decide (f (ks i) m = t) := rfl

theorem run_tagQ (sch : AuthScheme I K M T) (ks : I → K) (i : I) (m : M)
    (q : AuthState I M T) :
    (simulateQ (authImpl sch ks) (tagQ i m)).run q =
      (fun t => (t, q.afterTag i m t)) <$> sch.issue ks q.tagged i m := by
  simp [tagQ, authImpl, authTagImpl]

@[simp] theorem mem_support_run_tagQ (sch : AuthScheme I K M T) (ks : I → K) (i : I) (m : M)
    (q : AuthState I M T) (z : T × AuthState I M T) :
    z ∈ support ((simulateQ (authImpl sch ks) (tagQ i m)).run q) ↔
      ∃ t ∈ support (sch.issue ks q.tagged i m), z = (t, q.afterTag i m t) := by
  rw [run_tagQ]; simp [eq_comm]

/-- `simp` writes support membership as `MonadAttach.CanReturn`; this is the tag query's
outcomes in that form. -/
@[simp] theorem canReturn_run_tagQ (sch : AuthScheme I K M T) (ks : I → K) (i : I) (m : M)
    (q : AuthState I M T) (t : T) (q' : AuthState I M T) :
    MonadAttach.CanReturn ((simulateQ (authImpl sch ks) (tagQ i m)).run q) (t, q') ↔
      MonadAttach.CanReturn (sch.issue ks q.tagged i m) t ∧ q' = q.afterTag i m t := by
  have h := mem_support_run_tagQ sch ks i m q (t, q')
  simp only [Prod.mk.injEq] at h
  refine h.trans ?_
  constructor
  · rintro ⟨t', ht', rfl, rfl⟩; exact ⟨ht', rfl⟩
  · rintro ⟨ht, rfl⟩; exact ⟨t, ht, rfl, rfl⟩

@[simp] theorem run_tagQ_ofMac (kg : ProbComp (I → K)) (f : K → M → T) (ks : I → K) (i : I)
    (m : M) (q : AuthState I M T) :
    (simulateQ (authImpl (AuthScheme.ofMac kg f) ks) (tagQ i m)).run q =
      pure (f (ks i) m, q.afterTag i m (f (ks i) m)) := by
  rw [run_tagQ]; simp

@[simp] theorem run_verQ (sch : AuthScheme I K M T) (ks : I → K) (i : I) (m : M) (t : T)
    (q : AuthState I M T) :
    (simulateQ (authImpl sch ks) (verQ i m t)).run q =
      pure (sch.verify ks q.tagged i m t,
        q.afterVerify i m t (sch.verify ks q.tagged i m t)) := by
  simp [verQ, authImpl, authVerifyImpl]

section facts

variable (q : AuthState I M T) (i : I) (m : M)

@[simp] theorem AuthState.afterTag_tagged (t : T) :
    (q.afterTag i m t).tagged = (i, m, t) :: q.tagged := rfl
@[simp] theorem AuthState.afterTag_forgeries (t : T) :
    (q.afterTag i m t).forgeries = q.forgeries := rfl
@[simp] theorem AuthState.afterTag_forged (t : T) : (q.afterTag i m t).forged = q.forged := rfl
@[simp] theorem AuthState.afterVerify_tagged (t : T) (b : Bool) :
    (q.afterVerify i m t b).tagged = q.tagged := rfl
@[simp] theorem AuthState.afterVerify_collided (t : T) (b : Bool) :
    (q.afterVerify i m t b).collided = q.collided := rfl

@[simp] theorem AuthState.afterVerify_false (t : T) : q.afterVerify i m t false = q := by
  cases q; simp [AuthState.afterVerify]

@[simp] theorem AuthState.init_forged : (AuthState.init : AuthState I M T).forged = false := rfl

/-- If a verification did not record a forgery, there was none before, and an accepted
message and value were returned by the tagging oracle under that index. -/
theorem AuthState.afterVerify_not_forged {t : T} {b : Bool}
    (h : (q.afterVerify i m t b).forged = false) :
    q.forged = false ∧ (b = true → (i, m, t) ∈ q.tagged) := by
  unfold AuthState.forged AuthState.afterVerify at h
  unfold AuthState.forged
  by_cases hb : b = true
  · subst hb
    by_cases hm : (i, m, t) ∈ q.tagged
    · simp [hm] at h; exact ⟨by simp [h], fun _ => hm⟩
    · simp [hm] at h
  · simp only [Bool.not_eq_true] at hb
    subst hb
    simp at h
    exact ⟨by simp [h], by simp⟩

/-- If a tag query did not raise `collided`, it was not raised before, and no earlier value
for a different `(index, message)` equals the new value. -/
theorem AuthState.afterTag_not_collided {t : T} (h : (q.afterTag i m t).collided = false) :
    q.collided = false ∧ ∀ e ∈ q.tagged, e.2.2 = t → e.1 = i ∧ e.2.1 = m := by
  simp only [afterTag, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and,
    not_or, not_not] at h
  exact ⟨h.1, fun e he het => h.2 e he het⟩

end facts

end MoleGames
