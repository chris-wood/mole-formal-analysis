import MoleGames.Requester.Attack

/-!
# What each requester mechanism gives

`binding_std` holds for every mechanism. `vouched_std` needs evidence that is hard to forge and
that covers the body. This file works out the second for the mechanisms an RP may use:

| Mechanism | Evidence covers | Vouched for |
|---|---|---|
| Message signature (RFC 9421, Web Bot Auth) that covers `content-digest` | header components and body digest | yes: signature forgery + digest collision (`vouched_signature`) |
| Client certificate, or a TLS exporter value, on the connection that carries the POST | the whole request | yes: forgery against the connection (`vouched_connection`) |
| Message signature without `content-digest`; DPoP proof (RFC 9449) | header components only | no (`headers_only_swap`) |
| Cookie or bearer token | nothing | no (`bearer_swap`) |

The third and fourth rows are not useless. `Bound` still holds, so a payment made for a requester
can only be redeemed with that requester's credential. With a bearer credential that means:
by anyone who has learned it.

It also shows what an identifier has to provide (`hashBindAdv_ident`, `same_ident_resign`).
-/

open OracleComp OracleSpec ENNReal

namespace MoleGames.Requester

variable {J E S C Hdr D T Ev K SK X : Type}
  [DecidableEq J] [DecidableEq E] [DecidableEq C] [DecidableEq Hdr] [DecidableEq D]
  [DecidableEq T] [DecidableEq Ev]

/-! ## Identifiers

The RP commits to an identifier of the requester: a key thumbprint, a certificate hash, an
exporter value, the hash of a session identifier. `ident` maps requesters to identifiers, with the
mechanism as part of the identifier. -/

/-- A commitment to the identifier of a requester. -/
def commitIdent (H₀ : S → X → C) (ident : J ⊕ E → X) (r : S) (k : J ⊕ E) : C := H₀ r (ident k)

/-- If different requesters have different identifiers, committing to the identifier is as binding
as the commitment itself. -/
theorem hashBindAdv_ident (H₀ : S → X → C) (ident : J ⊕ E → X) (hinj : Function.Injective ident)
    (B : ProbComp (Option (S × (J ⊕ E) × (J ⊕ E)))) :
    hashBindAdv (commitIdent H₀ ident) B ≤
      hashBindAdv H₀ (Option.map (fun w => (w.1, ident w.2.1, ident w.2.2)) <$> B) := by
  unfold hashBindAdv
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun w _ hw => ?_
  obtain ⟨r, x, x', rfl, hne, heq⟩ := hw
  exact ⟨r, ident x, ident x', rfl, fun h => hne (hinj h), heq⟩

/-- If requester `j` and a requester `e` of the adversary have the same identifier, the adversary
redeems `j`'s payment with probability 1. A key id that its signer may pick freely is such an
identifier, and so are identifiers of two mechanisms with nothing to tell them apart. -/
theorem same_ident_resign {M : Type} [DecidableEq M] (kg : ProbComp (Unit → K))
    (f : K → WMsg C T → T) (H₀ : S → X → C) (ident : J ⊕ E → X) (cover : Hdr → Body T → M)
    (mech : AuthScheme J SK M Ev) (j : J) (e : E) (hsame : ident (.inl j) = ident (.inr e))
    (h : Hdr) (σ : Ev) (saltGen : ProbComp (ℕ → S)) :
    Pr{let z ← game (AuthScheme.ofMac kg f) mech saltGen (commitIdent H₀ ident) false cover
      (resignAttacker (E := E) j e h σ)}[¬ Bound z.1.2] = 1 :=
  resign_game kg f _ cover mech j e (fun r => by simp only [commitIdent, hsame]) h σ saltGen

/-- An RP that puts nothing about the requester in the spend context, and doesn't keep the
requester either, lets the adversary redeem `j`'s payment with probability 1. -/
theorem unbound_resign {M : Type} [DecidableEq M] (kg : ProbComp (Unit → K))
    (f : K → WMsg C T → T) (c : C) (cover : Hdr → Body T → M)
    (mech : AuthScheme J SK M Ev) (j : J) (e : E) (h : Hdr) (σ : Ev)
    (saltGen : ProbComp (ℕ → S)) :
    Pr{let z ← game (AuthScheme.ofMac kg f) mech saltGen (fun _ _ => c) false cover
      (resignAttacker (E := E) j e h σ)}[¬ Bound z.1.2] = 1 :=
  resign_game kg f _ cover mech j e (fun _ => rfl) h σ saltGen

/-! ## Message signatures that cover the body digest -/

/-- What a message signature covers: header components and a digest of the body
(`content-digest`, RFC 9530). -/
def signatureCover (dg : Body T → D) (h : Hdr) (b : Body T) : Hdr × D := (h, dg b)

/-- Collision advantage of `B` against the body digest. -/
noncomputable def digestAdv (dg : Body T → D) (B : ProbComp (Option (Body T × Body T))) : ℝ≥0∞ :=
  Pr{let w ← B}[∃ p : Body T × Body T, w = some p ∧ p.1 ≠ p.2 ∧ dg p.1 = dg p.2]

theorem coverAdv_signature (dg : Body T → D)
    (B : ProbComp (Option ((Hdr × Body T) × (Hdr × Body T)))) :
    coverAdv (signatureCover dg) B ≤
      digestAdv dg (Option.map (fun p => (p.1.2, p.2.2)) <$> B) := by
  unfold coverAdv digestAdv
  rw [prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun w _ hw => ?_
  obtain ⟨p, rfl, hne, heq⟩ := hw
  simp only [signatureCover, Prod.mk.injEq] at heq
  exact ⟨(p.1.2, p.2.2), rfl, fun h => hne (Prod.ext heq.1 h), heq.2⟩

variable (msch : AuthScheme Unit K (WMsg C T) T) (saltGen : ProbComp (ℕ → S))
  (H : S → J ⊕ E → C) (keep : Bool) (A : Adversary J E C Hdr T Ev)

/-- **Message signatures, Web Bot Auth among them.** If the signature covers the body digest, a
receipt POST accepted for an honest signer is one that signer signed, beyond a (strong) signature
forgery and a digest collision. -/
theorem vouched_signature (sig : AuthScheme J SK (Hdr × D) Ev) (dg : Body T → D) :
    Pr{let z ← game msch sig saltGen H keep (signatureCover dg) A}[¬ Vouched z.1.2] ≤
      ufAdvR sig (mechRed msch saltGen H keep (signatureCover dg) A) +
        digestAdv dg (Option.map (fun p => (p.1.2, p.2.2)) <$>
          coverRed msch sig saltGen H keep (signatureCover dg) A) := by
  refine (vouched_std msch sig saltGen H keep (signatureCover dg) A).trans ?_
  gcongr
  exact coverAdv_signature dg _

/-! ## Authenticated connections -/

/-- What an authenticated connection covers: the whole request. -/
def connectionCover (h : Hdr) (b : Body T) : Hdr × Body T := (h, b)

/-- **Authenticated connections.** With a client certificate, or an identifier derived from the
connection itself, a receipt POST accepted for an honest requester is one it sent, beyond a forgery
against the connection. -/
theorem vouched_connection (conn : AuthScheme J SK (Hdr × Body T) Ev) :
    Pr{let z ← game msch conn saltGen H keep connectionCover A}[¬ Vouched z.1.2] ≤
      ufAdvR conn (mechRed msch saltGen H keep connectionCover A) := by
  refine (vouched_std msch conn saltGen H keep connectionCover A).trans (le_of_eq ?_)
  have h0 : coverAdv connectionCover (coverRed msch conn saltGen H keep connectionCover A) = 0 := by
    unfold coverAdv
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun w _ hw => ?_
    obtain ⟨p, -, hne, heq⟩ := hw
    exact hne heq
  rw [h0, add_zero]

/-! ## Evidence that doesn't cover the body -/

/-- What a DPoP proof covers (the method, the URI and the token), or a message signature that
leaves out `content-digest`: nothing of the body. -/
def headerCover (h : Hdr) (_ : Body T) : Hdr := h

/-- Evidence over header components alone doesn't vouch for the receipt: the body-swap attacker
succeeds with probability 1. For a DPoP proof this supposes that the RP takes the same proof
twice; an RP that remembers `jti` values leaves the attacker only the first use. -/
theorem headers_only_swap (kg : ProbComp (Unit → K)) (f : K → WMsg C T → T)
    (kgR : ProbComp (J → SK)) (g : SK → Hdr → Ev) (j : J) (h : Hdr) :
    Pr{let z ← game (AuthScheme.ofMac kg f) (AuthScheme.ofMac kgR g) saltGen H keep headerCover
      (swapAttacker (E := E) j h)}[¬ Vouched z.1.2] = 1 :=
  swap_game kg f kgR g H keep headerCover h (fun _ _ _ => rfl) saltGen j

/-- A bearer credential, such as a cookie or a bearer token: the evidence is the credential,
whatever the request. -/
def bearer {M : Type} [DecidableEq M] (kgR : ProbComp (J → Ev)) : AuthScheme J Ev M Ev :=
  AuthScheme.ofMac kgR fun t _ => t

/-- A bearer credential doesn't vouch for the receipt: whoever has seen it once can present any
receipt with it. -/
theorem bearer_swap {M : Type} [DecidableEq M] (kg : ProbComp (Unit → K))
    (f : K → WMsg C T → T) (kgR : ProbComp (J → Ev)) (cover : Hdr → Body T → M) (j : J) (h : Hdr) :
    Pr{let z ← game (AuthScheme.ofMac kg f) (bearer kgR) saltGen H keep cover
      (swapAttacker (E := E) j h)}[¬ Vouched z.1.2] = 1 :=
  swap_game kg f kgR (fun t _ => t) H keep cover h (fun _ _ _ => rfl) saltGen j

end MoleGames.Requester
