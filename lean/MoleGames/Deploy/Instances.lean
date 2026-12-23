import MoleGames.Deploy.Comap
import MoleGames.Deploy.Encoding

/-!
# The three deployments the draft names

Messages are the draft's wire values (`Wire`), well formed. For each deployment, the typed
authenticator is a byte-level scheme run on an encoding (`AuthScheme.comap`), and the results
say whether it has the three properties of `AuthAdv`:

| Deployment | Encoding / keys | Result |
|---|---|---|
| Shared-key MAC | label, zero octet, 2-octet lengths | reduces to MAC UF-CMVA (`macTagged_ufAdv`) |
| Shared-key MAC | the draft's untagged example | role separation broken, probability 1 (`macDraft_roleAdv`) |
| MAC, key per role | the draft's untagged example | reduces to MAC UF-CMVA (`macPerRole_ufAdv`) |
| Signature | label, zero octet, 2-octet lengths | reduces to SUF-CMA (`sigTagged_ufAdv`) |
| Signature, key per role | the draft's untagged example | reduces to SUF-CMA (`sigPerRole_ufAdv`) |
| Signature, malleable | any | `ufAdv = 1` (`sig_malleable_ufAdv`): the proofs need SUF |
| Lookup, records per role | none needed | no forgery ever (`lookup_ufAdv`), no collision with unique handles (`lookup_collAdv`) |
| Lookup, one byte table | the draft's untagged example | role separation broken, probability 1 (`lookupBytes_roleAdv`) |
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Deploy

/-- Well-formed wire values. -/
abbrev WMsg := {w : Wire // w.WF}

/-- The role of a well-formed wire value. -/
def WMsg.role (w : WMsg) : Role := w.1.role

variable {I K T : Type} [DecidableEq I] [DecidableEq T]

/-- The tagged encoding, one index per RP key. -/
def tagged (im : I × WMsg) : I × Bytes := (im.1, taggedEnc im.2.1)

/-- The draft's untagged encoding, one index per RP key. -/
def untagged (im : I × WMsg) : I × Bytes := (im.1, draftEnc im.2.1)

/-- The draft's untagged encoding with a key per role. -/
def perRole (im : I × WMsg) : (I × Role) × Bytes := ((im.1, im.2.role), draftEnc im.2.1)

theorem tagged_injective : Function.Injective (tagged (I := I)) := by
  rintro ⟨i, w, hw⟩ ⟨i', w', hw'⟩ h
  simp only [tagged, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have := taggedEnc_injective hw hw' h
  subst this; rfl

theorem perRole_injective : Function.Injective (perRole (I := I)) := by
  rintro ⟨i, w, hw⟩ ⟨i', w', hw'⟩ h
  simp only [perRole, Prod.mk.injEq, WMsg.role] at h
  obtain ⟨⟨rfl, hr⟩, h⟩ := h
  have := draftEnc_injective_of_role_eq hw hw' hr h
  subst this; rfl

/-- The colliding pair, as well-formed values. -/
def spendM : WMsg := ⟨spendW, spendW_wf⟩
/-- The colliding pair, as well-formed values. -/
def refundM : WMsg := ⟨refundW, refundW_wf⟩

/-! ## MAC -/

section mac

variable {I' : Type} [DecidableEq I'] (kg : ProbComp (I' → K)) (f : K → Bytes → T)

theorem ofMac_correct : (AuthScheme.ofMac kg f).Correct := by
  intro k _ recs i b t ht
  simp at ht ⊢; exact ht.symm

/-- Shared-key MAC with the tagged inputs: every forgery, of any of the three kinds, is a MAC
forgery. -/
theorem macTagged_ufAdv (kg : ProbComp (I → K)) {α : Type}
    (A : OracleComp (AuthSpec I WMsg T) α) :
    ufAdv ((AuthScheme.ofMac kg f).comap tagged) A =
      ufAdv (AuthScheme.ofMac kg f) (simulateQ (translate tagged) A) :=
  ufAdv_comap tagged_injective _ A

/-- Shared-key MAC with the draft's untagged inputs: a spend context MAC verifies as a refund
context MAC, whatever the MAC. -/
theorem macDraft_roleAdv (kg : ProbComp (I → K)) (i : I) :
    roleAdv WMsg.role ((AuthScheme.ofMac kg f).comap untagged)
      (confuse (T := T) i spendM refundM) = 1 :=
  roleAdv_comap_eq_one _ _ (ofMac_correct kg f) _ i _ _ draftEnc_collision.1
    (by simp [untagged, spendM, refundM, draftEnc_collision.2])

/-- MAC with a key per role and the draft's untagged inputs: every forgery is a MAC forgery. -/
theorem macPerRole_ufAdv (kg : ProbComp (I × Role → K)) {α : Type}
    (A : OracleComp (AuthSpec I WMsg T) α) :
    ufAdv ((AuthScheme.ofMac kg f).comap perRole) A =
      ufAdv (AuthScheme.ofMac kg f) (simulateQ (translate perRole) A) :=
  ufAdv_comap perRole_injective _ A

end mac

/-! ## Signatures -/

/-- A signature scheme over bytes, with a key pair per index. -/
structure SigScheme (I PK SK T : Type) where
  /-- One key pair per index. -/
  keygen : ProbComp (I → PK × SK)
  /-- Sign (may be randomized). -/
  sign : SK → Bytes → ProbComp T
  /-- Verify. -/
  verify : PK → Bytes → T → Bool

/-- A signature scheme as a byte-level authenticator. Its `ufAdv` is strong unforgeability
under chosen messages, with a verification oracle in place of the public key. -/
def SigScheme.toAuth {PK SK : Type} (sig : SigScheme I PK SK T) : AuthScheme I (PK × SK) Bytes T where
  keygen := sig.keygen
  issue ks _ i b := sig.sign (ks i).2 b
  verify ks _ i b t := sig.verify (ks i).1 b t

section sig

variable {I' PK SK : Type} [DecidableEq I']

/-- Signed with a role label: every forgery is a strong signature forgery. -/
theorem sigTagged_ufAdv (sig : SigScheme I PK SK T) {α : Type}
    (A : OracleComp (AuthSpec I WMsg T) α) :
    ufAdv (sig.toAuth.comap tagged) A = ufAdv sig.toAuth (simulateQ (translate tagged) A) :=
  ufAdv_comap tagged_injective _ A

/-- A key pair per role, the draft's untagged inputs: every forgery is a strong signature
forgery. -/
theorem sigPerRole_ufAdv (sig : SigScheme (I × Role) PK SK T) {α : Type}
    (A : OracleComp (AuthSpec I WMsg T) α) :
    ufAdv (sig.toAuth.comap perRole) A = ufAdv sig.toAuth (simulateQ (translate perRole) A) :=
  ufAdv_comap perRole_injective _ A

/-- Ask for a value on `m`, then present a mauled copy for the same `m`. -/
def maulAdv {M : Type} (maul : T → T) (i : I) (m : M) : OracleComp (AuthSpec I M T) Unit := do
  let t ← tagQ i m
  let _ ← verQ i m (maul t)
  pure ()

/-- A malleable signature (a second valid signature on the same bytes, such as ECDSA's
`s ↦ n - s`) has forgery advantage 1 in this game. The moderation proofs count such a value as a
forgery, so they need strong unforgeability (EdDSA as in RFC 8032), or the parties must key
their records by contents rather than by the value's bytes. -/
theorem sig_malleable_ufAdv (sig : SigScheme I PK SK T) (maul : T → T)
    (hm : ∀ ks ∈ support sig.keygen, ∀ i b t, t ∈ support (sig.sign (ks i).2 b) →
      sig.verify (ks i).1 b (maul t) = true ∧ maul t ≠ t) (i : I) (b : Bytes) :
    ufAdv sig.toAuth (maulAdv maul i b) = 1 := by
  unfold ufAdv
  refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
  unfold authExp at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨ks, hks, hz⟩ := hz
  simp only [maulAdv, simulateQ_bind, StateT.run_bind, mem_support_bind_iff,
    mem_support_run_tagQ, run_verQ] at hz
  obtain ⟨⟨t, q1⟩, ⟨t', ht', heq⟩, hz⟩ := hz
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp only [support_pure, Set.mem_singleton_iff, simulateQ_pure, StateT.run_pure,
    mem_support_bind_iff] at hz
  obtain ⟨_, rfl, hz⟩ := hz
  subst hz
  obtain ⟨hv, hne⟩ := hm ks hks i b t (by simpa [SigScheme.toAuth] using ht')
  simp [AuthState.forged, AuthState.afterVerify, AuthState.afterTag, AuthState.init,
    SigScheme.toAuth, hv, hne]

end sig

/-! ## Out-of-band lookup -/

/-- The out-of-band deployment: the issuer hands out a handle from `gen` (given the handles
already in use) and keeps a record of what it was for. Checking a handle for a message looks for
a record with that index, that role and those contents. No keys. -/
def lookup {M : Type} [DecidableEq M] (gen : List T → ProbComp T) : AuthScheme I Unit M T where
  keygen := pure fun _ => ()
  issue _ recs _ _ := gen (recs.map fun e => e.2.2)
  verify _ recs i m t := decide ((i, m, t) ∈ recs)

section lookup

variable {M : Type} [DecidableEq M] (gen : List T → ProbComp T)

/-- With records kept per role (a record is the typed message, so the role is part of it), a
lookup never accepts anything it did not issue: no forgery of any kind, for any adversary. -/
theorem lookup_ufAdv {α : Type} (A : OracleComp (AuthSpec I M T) α) :
    ufAdv (lookup (I := I) (M := M) gen) A = 0 := by
  unfold ufAdv authExp
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  simp only [lookup, pure_bind] at hz
  have := OracleComp.simulateQ_run_preservesInv (authImpl (lookup (I := I) (M := M) gen) _)
    (fun q : AuthState I M T => q.forged = false) ?_ A AuthState.init rfl z hz
  · simpa using this
  · rintro (⟨i, m⟩ | ⟨i, m, t⟩) q hq y hy
    · have : y ∈ support ((simulateQ (authImpl (lookup (I := I) (M := M) gen) fun _ => ())
          (tagQ i m)).run q) := by simpa [tagQ] using hy
      rw [mem_support_run_tagQ] at this
      obtain ⟨t, -, rfl⟩ := this
      simpa using hq
    · have : y ∈ support ((simulateQ (authImpl (lookup (I := I) (M := M) gen) fun _ => ())
          (verQ i m t)).run q) := by simpa [verQ] using hy
      rw [run_verQ] at this
      simp only [support_pure, Set.mem_singleton_iff] at this
      subst this
      simp only [lookup]
      by_cases hm : (i, m, t) ∈ q.tagged
      · simpa [AuthState.forged, AuthState.afterVerify, hm] using hq
      · simpa [AuthState.forged, AuthState.afterVerify, hm] using hq

/-- With handles that are never reused, no two issues share a handle. -/
theorem lookup_collAdv (hgen : ∀ used, ∀ u ∈ support (gen used), u ∉ used) {α : Type}
    (A : OracleComp (AuthSpec I M T) α) :
    collAdv (lookup (I := I) (M := M) gen) A = 0 := by
  unfold collAdv authExp
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_
  simp only [lookup, pure_bind] at hz
  have := OracleComp.simulateQ_run_preservesInv (authImpl (lookup (I := I) (M := M) gen) _)
    (fun q : AuthState I M T => q.collided = false) ?_ A AuthState.init rfl z hz
  · simpa using this
  · rintro (⟨i, m⟩ | ⟨i, m, t⟩) q hq y hy
    · have : y ∈ support ((simulateQ (authImpl (lookup (I := I) (M := M) gen) fun _ => ())
          (tagQ i m)).run q) := by simpa [tagQ] using hy
      rw [mem_support_run_tagQ] at this
      obtain ⟨t, ht, rfl⟩ := this
      have hfresh := hgen _ t ht
      simp only [AuthState.afterTag, hq, Bool.false_or, decide_eq_false_iff_not, not_exists,
        not_and]
      intro e he het
      exact absurd (List.mem_map.mpr ⟨e, he, het⟩) hfresh
    · have : y ∈ support ((simulateQ (authImpl (lookup (I := I) (M := M) gen) fun _ => ())
          (verQ i m t)).run q) := by simpa [verQ] using hy
      rw [run_verQ] at this
      simp only [support_pure, Set.mem_singleton_iff] at this
      subst this
      simpa using hq

theorem lookup_correct : (lookup (I := I) (M := Bytes) gen).Correct := by
  intro k _ recs i b t _
  simp [lookup]

/-- One shared table that stores each value's bytes and checks a handle by comparing bytes,
with the draft's untagged encoding: a spend context handle passes as a refund context. -/
theorem lookupBytes_roleAdv (i : I) :
    roleAdv WMsg.role ((lookup (I := I) (M := Bytes) gen).comap untagged)
      (confuse (T := T) i spendM refundM) = 1 :=
  roleAdv_comap_eq_one _ _ (lookup_correct gen) _ i _ _ draftEnc_collision.1
    (by simp [untagged, spendM, refundM, draftEnc_collision.2])

end lookup

end MoleGames.Deploy
