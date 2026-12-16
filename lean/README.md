# Game-based proofs of the MOLE security and privacy goals (Lean 4)

A computational model of the MOLE drafts at the pinned commit (`7440ecb`), with game-based
proofs of every goal the Tamarin model checks: the trace properties of
`model/mole_security.spthy` and the privacy properties of `model/mole_privacy.spthy`, the latter
as indistinguishability games. Where Tamarin treats HMAC and VOLE-IHAT/VOLE-ACT as perfect, here
each primitive is an abstract scheme and every bound is stated against a named assumption about
it. The top-level `README.md` describes each goal in plain language.

Scope follows the current focus: the HTTP moderation draft is primary, and only the VOLE
schemes (VOLE-IHAT, VOLE-ACT) are modeled. EC-IHAT/EC-ACT are left out, so the Tamarin
`P_CROSS_ECIHAT` linkage (an EC-IHAT finding) has no Lean counterpart.

## Framework: VCV-io

[VCV-io](https://github.com/Verified-zkEVM/VCV-io) (tag `v4.36.0`, Lean `v4.36.0`, Mathlib
`v4.36.0`). Why this one:

- It is a maintained Lean 4 library for computational, game-based proofs: oracle computations
  (`OracleComp`, `ProbComp`), handlers (`QueryImpl`, `simulateQ` with `StateT` state),
  `Pr{…}[…]` over the real output distribution, and the support/invariant lemmas used here.
- It has interop with Rust extraction (`Interop/Hax`, `Interop/Aeneas`), which is the path to
  checking `vole-mole-rs` against these definitions later (see below).
- The alternatives don't fit: SSProve and FCF are Coq, CryptoLib is Lean 3, and DyLean is a
  symbolic (Dolev-Yao) model like Tamarin, not a computational one.

## What is proved and what is assumed

Every theorem below is proved with no `sorry` and no axiom beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`); `scripts/CheckAxioms.lean` checks this in CI.
"Bound" is the adversary's success probability against the property in the game.

| Lean theorem | Tamarin lemma | Bound | Hypotheses |
|---|---|---|---|
| `Endorsement.S1S2_game` | `S1_redemption_traces_to_grant`, `S2_at_most_limit_per_moderator` | `ihatOneMoreAdv` | — |
| `Endorsement.S3_game` | `S3a_redemption_bound_to_issuance_request`, `S3b_redemption_bound_to_moderator` | `ihatMalleateAdv` | `challenge_digest` injective |
| `Credential.S4_game` | `S4_presentation_traces_to_issuance` with `H2_stored_credential_was_issued`, counted; blocked issuances add no budget | `actOneMoreAdv` | — |
| `Credential.S6_game` | `S6_revoked_credential_never_accepted`, per Credential | `actHonestForgeAdv` | — |
| `Privacy.Endorsement.H1_game` | `H1_endorsement_key_secret` | `ihatSimAdv` | — |
| `Privacy.Endorsement.unlinkability` | `P_GRANT`, `P_CROSS`, `P_MULTI` (VOLE-IHAT) | `ihatSimAdv` twice | — |
| `Privacy.Credential.cred_unlinkability` | `P_CRED` | `actSimAdv` twice | the two Clients retire after the challenge |
| `Moderation.S5_game` | `S5_one_acceptance_per_credential`, per Moderator | `0` | — |
| `Moderation.S7_game` | `S7_receipt_implies_presentation` | `ufAdv` | — |
| `Moderation.S8_game` | `S8_receipt_single_session` | `collAdv` | `FIX_SPEND_NONCE` |
| `Moderation.S9_game` | `S9_receipt_bound_to_rp` | `ufAdv` | per-RP keys (`keyOf` injective) or `FIX_ORIGIN` |
| `Moderation.S10_game` | `S10_rp_revocation_enforced` | `ufAdv` | `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE` |
| `Moderation.S10b_game` | `S10b_refund_context_integrity` | `ufAdv` | — |
| `Moderation.replay_game` | S8 attack (`shortcut.S8_receipt_single_session`) | `= 1` | `FIX_SPEND_NONCE` off |
| `Moderation.crossRP_game` | S9 attack (`shortcut_shared.S9_shared_key_cross_rp_witness`) | `= 1` | two RPs share a key, `FIX_ORIGIN` off |
| `Moderation.finalize_game` | S10 attack (`shortcut.S10_rp_revocation_enforced`) | `= 1` | `FIX_ZERO_DEFAULT` off |

For the privacy theorems the bound is on the distinguishing advantage
`|Pr[A says 1 | b = 0] − Pr[A says 1 | b = 1]|`, and for H1 on the probability that the
adversary outputs an honest Client's key.

Each security advantage is the probability that the reduction (the honest parties run as an adversary
against the primitive's own game) raises that game's win flag. These are the assumptions:

| Assumption | Primitive | Game |
|---|---|---|
| `ufAdv` | HMAC (receipt, spend context, refund context) | UF-CMVA: a verification accepts a message never tagged under that key |
| `collAdv` | HMAC | two tags on different (key, message) pairs collide |
| `ihatOneMoreAdv` | VOLE-IHAT | a redemption context sees more than `presentation_limit` accepted nullifiers per endorsement issued |
| `ihatMalleateAdv` | VOLE-IHAT | an accepted statement carries an honest Client's nullifier for a statement it didn't prove, or honest nullifiers repeat |
| `actOneMoreAdv` | VOLE-ACT | more accepted presentations than credentials issued in the `ok` state |
| `actHonestForgeAdv` | VOLE-ACT | a presentation is accepted under an honest Client's nullifier although no `ok` Credential was issued on that Client's request |
| `ihatSimAdv` | VOLE-IHAT | distinguish real honest Clients from simulated ones: grant requests simulated without the key, each redemption a fresh nullifier with a proof simulated from the public statement, and no key guess ever right. Bundles hiding of the grant commitment, zero-knowledge of the proofs and pseudorandomness of the nullifier on inputs an honest Client never repeats |
| `actSimAdv` | VOLE-ACT | distinguish real honest Clients from simulated ones: issuance requests simulated, a response checked by the public check of its proof, each presentation a fresh nullifier, a simulated proof and a simulated replacement request |

The drafts give no security proof for VOLE-IHAT or VOLE-ACT (their security considerations are
TODO), so those games are stated, not reduced further. For HMAC both advantages are negligible
if HMAC is a PRF (a PRF is a MAC; a random function's tags collide with probability at most
`q²/2|T|`); that step is standard and not formalized here.

The attacks are proved for every MAC scheme and every key: the adversary is explicit and wins
on every run.

The privacy proofs are hybrids: in the ideal world (simulated Clients) the challenge's answer
doesn't depend on the hidden bit (`ideal_compose_indep`, proved per query), so the advantage is at
most two simulation advantages. H1 is the same: in the ideal world no key guess is right.

## Modeling choices

How the model matches Tamarin's:

- Several Moderators. Each RP key belongs to one Moderator (`mk`), and each Moderator has its own
  nullifier set and its own deferred updates. S5 is per Moderator, as in Tamarin. The privacy
  games let the adversary run any number of Moderators (P_CROSS is a challenge at a second
  Moderator).
- Key compromise. `corrupt r` leaks RP `r`'s key and `forge` then lets the adversary MAC with
  it. As in Tamarin, S7 and S9 hold unless the accepting RP's key leaked earlier, and S10 and
  S10b unless the key of some RP of the issuing Moderator leaked. The Lean S7 and S9
  are slightly stronger than Tamarin's, where any leaked RP key of the Moderator excuses them. A Moderator
  compromise (Tamarin `CorruptModerator`) leaks all its RP keys, which is `corrupt` on each.
  In the privacy games the adversary already is every Anchor, Moderator and RP.

Where it is narrower than Tamarin:

- Presentation is idealized in the moderation game: the adversary picks any nullifier, and
  the Moderator accepts it if it is new there. Credential soundness (S4, S6) is proved in the
  credential game, over the same VOLE-ACT oracles, and not composed into the moderation game.
- The credential game has no compromise of the Moderator's credential key. Tamarin's S6 escape
  for `CorruptModerator` is therefore vacuous here.
- P_CRED: after the challenge, the two challenge Clients stop (their replacement requests are
  dropped). Without that, a Moderator can answer one replacement request well and the other
  badly, then watch which Client can still present. That selective-failure tagging is inherent
  to the update chain; the Tamarin `P_CRED` run doesn't cover it either. The challenge also
  requires both Credentials under the same configured Moderator key, which is the Client's key
  check (`NO_KEY_CHECK` off).
- One accept per RP session. `FIX_ONE_UPDATE` is a global "decided" list, as in the Tamarin
  `OneUpdate` restriction.
- S10 is proved under `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE`. The alternative fix through
  `FIX_SPEND_NONCE` is not proved.
- The MAC messages are a sum type, so the domain separation between receipt, spend context and
  refund context is assumed (an injective encoding), not checked against the drafts' bytes.
  The spend context leaves out the constant Moderator URL and the top-up amount.
- S3 assumes `challenge_digest` is injective (idealized collision resistance of the hash).
- The endorsement security game (S1 to S3b) models one Anchor; the privacy games and H1 let the
  adversary play any number of Anchors.
- Counted forms: S1/S2 and S4 bound counts of accepted redemptions/presentations, which is the
  computational version of Tamarin's per-trace injective lemmas.

## Layout

| File | What |
|---|---|
| `MoleGames/Mac.lean`, `MacAdv.lean` | The MAC oracle game and its two advantages. |
| `MoleGames/Moderation/Defs.lean` | Moderators, RPs and Clients with the four `FIX_*` flags and RP key compromise; the game; S5 to S10b as predicates on the event log. |
| `MoleGames/Moderation/{Invariant,Step,Props}.lean` | The invariant, its preservation by every query, and each property from it. |
| `MoleGames/Moderation/Attacks.lean` | The three attack adversaries. |
| `MoleGames/Moderation/Theorems.lean` | The probability bounds. |
| `MoleGames/Endorsement/*` | Anchor, Clients and Moderator redemption over VOLE-IHAT oracles; S1 to S3b. |
| `MoleGames/Credential/*` | Credential issuance and presentation over VOLE-ACT oracles; S4 and S6. |
| `MoleGames/Privacy/Endorsement.lean` | VOLE-IHAT simulation assumption, the unlinkability game (P_GRANT, P_CROSS, P_MULTI) and H1. |
| `MoleGames/Privacy/Credential.lean` | VOLE-ACT simulation assumption and the P_CRED game. |
| `scripts/CheckAxioms.lean` | Prints the axioms each main theorem uses. |

## Building

```
cd lean
lake exe cache get   # Mathlib build cache
lake build
lake env lean scripts/CheckAxioms.lean
```

VCV-io itself has no prebuilt cache, so the first build compiles it (several minutes).

## Toward Rust conformance

The schemes are plain Lean structures (`MacScheme`, `IhatScheme`, `ActScheme`) and the honest
parties are ordinary functions, so a Rust implementation can be connected by extracting it
with hax or Aeneas (VCV-io has `Interop/Hax` and `Interop/Aeneas`) and proving that the
extracted functions refine these handlers. The theorems then carry over to `vole-mole-rs`
under the same assumptions. That step isn't started.
