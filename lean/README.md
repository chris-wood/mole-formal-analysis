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

## The three RP–Moderator values are abstract

The moderation draft leaves the spend context, the receipt and the refund context to the
deployment: its examples use HMAC under a key the RP shares with its Moderator, and it names
signatures and an out-of-band lookup (a UUID) as alternatives. The moderation proofs are
therefore stated against an abstract authenticator (`AuthScheme` in `Auth.lean`): a randomized
`issue` and a `verify` that may both read the records of what was issued, which covers all three
constructions. Its security is `ufAdv` (a value accepted that was never issued for that message
and key) and `collAdv` (two messages got the same value).

`ufAdv` splits into the three properties a deployment has to provide (`AuthAdv.lean`,
`ufAdv_le_split`), and the `_split` theorems state the moderation bounds against them:

- `freshAdv`, unforgeability within a role: a value accepted that was never issued at all;
- `roleAdv`, role separation: a value issued as one of spend context, receipt and refund
  context accepted as another;
- `bindAdv`, binding: a value accepted for other contents of the same role, or under another key
  (another RP or Moderator).

`Deploy/` connects this to bytes. A deployment is a byte-level scheme run on an encoding of the
typed messages (`AuthScheme.comap`). If the encoding is injective, the typed scheme is exactly as
secure as the byte-level scheme against a translated adversary (`ufAdv_comap`, `collAdv_comap`),
so the `_deployed` theorems bound every moderation property by the byte-level MAC's or signature
scheme's own advantage. If the encoding sends two roles to the same bytes, role separation breaks
with probability 1 (`roleAdv_comap_eq_one`). For the three constructions the draft names:

| Deployment | Encoding / keys | Result (`Deploy/Instances.lean`) |
|---|---|---|
| Shared-key MAC | label, zero octet, 2-octet lengths (the proposed fix) | every forgery is a MAC forgery (`macTagged_ufAdv`) |
| Shared-key MAC | the draft's untagged example | role separation broken with probability 1, whatever the MAC (`macDraft_roleAdv`) |
| MAC, one key per role | the draft's untagged example | every forgery is a MAC forgery (`macPerRole_ufAdv`) |
| Signatures | label, zero octet, 2-octet lengths | every forgery is a strong signature forgery (`sigTagged_ufAdv`) |
| Signatures, one key per role | the draft's untagged example | every forgery is a strong signature forgery (`sigPerRole_ufAdv`) |
| Malleable signatures | any | forgery advantage 1 (`sig_malleable_ufAdv`): the proofs need strong unforgeability |
| Lookup, records per role | none needed | no forgery, ever (`lookup_ufAdv`); no collision if handles are never reused (`lookup_collAdv`) |
| Lookup, one table of bytes | the draft's untagged example | role separation broken with probability 1 (`lookupBytes_roleAdv`) |

The collision behind the broken rows (`Deploy/Encoding.lean`, `draftEnc_collision`): with
2-octet lengths, the spend context input for spend 1, max_top_up `77·2^16`, Moderator URL
`https://mod.example/c`, origin `https://rp.example` and a zero nonce is byte for byte a
refund context input (refund amount 1, a 77-octet receipt). The tagged encoding is injective on
well-formed values (`taggedEnc_injective`), and the untagged one is injective within each role
(`draftEnc_injective_of_role_eq`), which is why a key per role also works. This shows the
encoding admits the confusion; it is not an end-to-end attack on the protocol flow, since an
attacker would still need an honest party to produce the colliding value.

The privacy games are unchanged by any of this: in them the adversary already is every RP and
Moderator, so it holds every key and table. The constructions do differ in what they reveal to a
Moderator that doesn't collude with the RP: a lookup tells the Moderator about every spend
challenge when it is made, answered or not, while a MAC or signature shows it a spend context
only when a Client presents one. Signatures also make receipts and refund contexts checkable by
anyone who sees them.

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
| `Credential.S4_game` | `S4_presentation_traces_to_issuance` with `H2_stored_credential_was_issued`, counted, at each Moderator whose credential key didn't leak; blocked issuances add no budget | `actOneMoreAdv` | — |
| `Credential.S6_game` | `S6_revoked_credential_never_accepted`, per Credential, unless the Moderator was corrupted (Tamarin's `CorruptModerator` escape) | `actHonestForgeAdv` | — |
| `Privacy.Endorsement.H1_game` | `H1_endorsement_key_secret` | `ihatSimAdv` | — |
| `Privacy.Endorsement.unlinkability` | `P_GRANT`, `P_CROSS`, `P_MULTI` (VOLE-IHAT) | `ihatSimAdv` twice | — |
| `Privacy.Credential.cred_unlinkability` | `P_CRED`, including the challenge Clients' replacement requests | `actSimAdv` twice | the selective-failure rule (below) |
| `Privacy.Credential.selective_failure_links` | selective-failure tagging on the update chain (no Tamarin lemma) | `= 1` | the draft as written; some response passes the Client's check and some fails it |
| `Moderation.S5_game` | `S5_one_acceptance_per_credential`, per Moderator | `0` | — |
| `Moderation.S7_game` | `S7_receipt_implies_presentation` | `ufAdv` | — |
| `Moderation.S8_game` | `S8_receipt_single_session` | `collAdv` | `FIX_SPEND_NONCE` |
| `Moderation.S9_game` | `S9_receipt_bound_to_rp` | `ufAdv` | per-RP keys (`keyOf` injective) or `FIX_ORIGIN` |
| `Moderation.S10_game` | `S10_rp_revocation_enforced` | `ufAdv` | `FIX_ZERO_DEFAULT` and `FIX_ONE_UPDATE` |
| `Moderation.S10_game_nonce` | `S10_rp_revocation_enforced` | `ufAdv + collAdv` | `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE` |
| `Moderation.S10b_game` | `S10b_refund_context_integrity` | `ufAdv` | — |
| `Moderation.replay_game` | S8 attack (`shortcut.S8_receipt_single_session`) | `= 1` | `FIX_SPEND_NONCE` off |
| `Moderation.crossRP_game` | S9 attack (`shortcut_shared.S9_shared_key_cross_rp_witness`) | `= 1` | two RPs share a key, `FIX_ORIGIN` off |
| `Moderation.finalize_game` | S10 attack (`shortcut.S10_rp_revocation_enforced`) | `= 1` | `FIX_ZERO_DEFAULT` off |

The composed game (`Composed.lean`) joins the credential game to the moderation game: a Client
spends by showing a VOLE-ACT presentation that RP's Moderator checks, and only then does the
moderation presentation run. It proves every moderation goal and S4 and S6 together, with S4
and S6 now about the presentations the moderation protocol accepted:

| Lean theorem | Tamarin lemma | Bound | Hypotheses |
|---|---|---|---|
| `Composed.S4_game` | `S4_presentation_traces_to_issuance`, counted per Moderator | VOLE-ACT one-more event | — |
| `Composed.S5_game` | `S5_one_acceptance_per_credential` | `0` | — |
| `Composed.S6_game` | `S6_revoked_credential_never_accepted` | VOLE-ACT honest-forgery event | — |
| `Composed.S7_game`, `S9_game`, `S10_game`, `S10b_game` | as above | MAC forgery event | as above |
| `Composed.S8_game` | `S8_receipt_single_session` | MAC collision event | `FIX_SPEND_NONCE` |
| `Composed.S10_game_nonce` | `S10_rp_revocation_enforced` | MAC forgery or collision event | `FIX_ZERO_DEFAULT` and `FIX_SPEND_NONCE` |

Here each bound is the probability, in the joint game, of the event that breaks one primitive
(a MAC forgery or collision, a VOLE-ACT one-more or honest forgery). `ComposedReduction.lean`
turns each into that primitive's own advantage, so the `_std` theorems state every composed goal
against standard assumptions:

| Lean theorem | Bound |
|---|---|
| `Composed.S4_std` | `actOneMoreAdvR asch (actRed …)` |
| `Composed.S6_std` | `actHonestForgeAdvR asch (actRed …)` |
| `Composed.S7_std`, `S9_std`, `S10_std`, `S10b_std` | `ufAdvR msch (macRed …)` |
| `Composed.S8_std` | `collAdvR msch (macRed …)` |
| `Composed.S10_std_nonce` | `ufAdvR msch (macRed …) + collAdvR msch (macRed …)` |

The reduction to the authenticator (`macRed`) samples the VOLE-ACT keys itself and answers the
VOLE-ACT oracles on its own state; the reduction to VOLE-ACT (`actRed`) does the same with the
authenticator. To sample, a reduction flips coins, so these games let the adversary ask a coin
oracle beside the primitive's oracles (`authExpR`, `actExpR`, built with `withCoins`), the way
crypto-notes note 000222 gives its adversaries `unifSpec`. For an adversary that flips no coins
they are the original games (`ufAdvR_fwd`, `collAdvR_fwd`, `actOneMoreAdvR_fwd`,
`actHonestForgeAdvR_fwd`), so these are the usual advantages for probabilistic adversaries.

Each joint event equals the reduction's advantage exactly (`jForged_eq`, `jCollided_eq`,
`jOneMore_eq`, `jHonestForged_eq`). The generic part is in `Hybrid.lean`: running one game's
oracles locally inside a reduction gives the side-by-side run, regrouped (`run_localR`,
`run_localL`), because each primitive's oracles touch only its own state. The VOLE-ACT side also
uses that the two key families are sampled independently, so their order can be swapped.

For the privacy theorems the bound is on the distinguishing advantage
`|Pr[A says 1 | b = 0] − Pr[A says 1 | b = 1]|`, and for H1 on the probability that the
adversary outputs an honest Client's key.

Each security advantage is the probability that the reduction (the honest parties run as an adversary
against the primitive's own game) raises that game's win flag. These are the assumptions:

| Assumption | Primitive | Game |
|---|---|---|
| `ufAdv` | the authenticator for the spend context, receipt and refund context | a verification accepts a message and value that the issuing oracle never produced under that key. For HMAC this is UF-CMVA, for signatures SUF-CMA (with a verification oracle in place of the public key). Splits into `freshAdv + roleAdv + bindAdv` |
| `collAdv` | the authenticator | two values for different (key, message) pairs are equal |
| `ihatOneMoreAdv` | VOLE-IHAT | a redemption context sees more than `presentation_limit` accepted nullifiers per endorsement issued |
| `ihatMalleateAdv` | VOLE-IHAT | an accepted statement carries an honest Client's nullifier for a statement it didn't prove, or honest nullifiers repeat |
| `actOneMoreAdv` | VOLE-ACT | more accepted presentations than credentials issued in the `ok` state |
| `actHonestForgeAdv` | VOLE-ACT | a presentation is accepted under an honest Client's nullifier although no `ok` Credential was issued on that Client's request |
| `ihatSimAdv` | VOLE-IHAT | distinguish real honest Clients from simulated ones: grant requests simulated without the key, each redemption a fresh nullifier with a proof simulated from the public statement, and no key guess ever right. Bundles hiding of the grant commitment, zero-knowledge of the proofs and pseudorandomness of the nullifier on inputs an honest Client never repeats |
| `actSimAdv` | VOLE-ACT | distinguish real honest Clients from simulated ones: issuance requests simulated, a response checked by the public check of its proof, each presentation a fresh nullifier, a simulated proof and a simulated replacement request |

The drafts give no security proof for VOLE-IHAT or VOLE-ACT (their security considerations are
TODO), so those games are stated, not reduced further. For the HMAC deployment with an injective encoding both
advantages equal those of HMAC on bytes (`ufAdv_comap`), which are negligible if HMAC is a PRF (a PRF is a MAC; a random function's tags collide with probability at most
`q²/2|T|`); that step is standard and not formalized here.

The attacks are proved for every deterministic MAC (`AuthScheme.ofMac`, the draft's example
construction) and every key: the adversary is explicit and wins on every run. The replay attack
relies on equal spend parameters giving equal spend contexts, which a randomized signature or a
fresh lookup handle doesn't.

The privacy proofs are hybrids: in the ideal world (simulated Clients) the challenge's answer
doesn't depend on the hidden bit (`ideal_compose_indep`, proved per query), so the advantage is at
most two simulation advantages. In P_CRED the two ideal worlds differ only in the order of the
two waiting Clients, and swapping that order maps one onto the other query by query
(`idealExp_swap`). H1 is the same: in the ideal world no key guess is right.

## Binding Web Bot Auth to MOLE (`WebBotAuth/`)

An agent operator signs its requests with Web Bot Auth under key `K` (key id `t`). When it pays
with MOLE, the RP ties the payment to that key, following the moderator draft's flow:

1. At the challenge, the RP picks a fresh nonce `n` and a secret salt `r` (fresh, or
   `PRF(site key, n)` for a stateless RP), computes `c = H(label, t, r)`, and puts `n` and `c` in
   the spend context.
2. The Moderator checks the spend context (`n` and `c` are opaque to it) and returns a receipt
   over it, so the receipt commits to `t`.
3. The agent posts the receipt to the response URL with a Web Bot Auth signature under `K` that
   covers a digest of the body. The RP recomputes `c` from the signer's key id and `r`, checks the
   spend context and receipt, marks `n` used, and opens a session for that key id.

Binding goes both ways, and the two directions rest on different assumptions:

| Lean theorem | Goal | Bound | Hypotheses |
|---|---|---|---|
| `WebBotAuth.binding_std` | **Receipt to key** (`Bound`): every receipt POST the RP accepts is under the key id its challenge committed to, so a payment can't be stripped of its signature and re-signed under another key | `ufAdvR msch (authRed …) + hashBindAdv H (hashRed …)` | none: any salts, any signature scheme, body digest or not |
| `WebBotAuth.vouched_std` | **Signature to receipt** (`Vouched`): every receipt POST accepted under an honest operator's key id carries a body that operator signed | `ufAdvR ssch (sigRed …) + digestAdv dg (digRed …)` | the signature covers the body digest (`cov = true`) |
| `WebBotAuth.swap_game` | the body-swap attack: the attacker keeps an operator's signature and swaps in its own receipt | `= 1` | no body digest (`cov = false`); deterministic MAC and signatures |
| `WebBotAuth.onceEach_game` | each nonce opens at most one session | `0` | — |
| `WebBotAuth.Hiding.hiding_fresh` | the Moderator's view of `c` hides the key id, and two spends don't link through it | `= hideAdv` | fresh secret salts |
| `WebBotAuth.Hiding.hiding_prf` | the same for a stateless RP | `prfAdv + hideAdv + prfAdv` | `r = PRF(k, n)` with distinct nonces |

The adversary in the binding game holds any keys except the honest operators', sees every
challenge, receipt and signed request, can make the RP issue a challenge committed to any key id
(including an honest operator's, as with a replayed signed request), can pay for any spend
context (it may hold credentials, and any credential holder can be asked to pay), and can have an
honest operator sign receipt POSTs of its choosing.

Assumptions:

- `ufAdvR msch`: the spend context and receipt authenticator (`Auth.lean`, so HMAC, signatures or
  lookup, through `Deploy/` as for the moderation theorems).
- `hashBindAdv H`: nobody finds a salt `r` and key ids `t ≠ t'` with `H r t = H r t'`. The
  attacker in the protocol doesn't even see `r`, so this is stronger than needed.
- `ufAdvR ssch`: strong unforgeability of the Web Bot Auth signature scheme (Ed25519 has it).
- `digestAdv dg`: collision resistance of the body digest (`content-digest`).
- `hideAdv H`: multi-instance hiding of the salted hash (see `Hiding.lean`; it follows from
  single-instance hiding by a hybrid, and holds in the random-oracle model for salts of `κ` bits
  up to about `q·Q / 2^κ`; neither step is mechanized).
- `prfAdv F`: the salt PRF, queried at distinct nonces.

What the analysis found:

- Receipt-to-key binding needs neither the signature check nor the body digest. It comes from the
  commitment and the authenticator: an attacker who re-signs under its own key makes the RP
  recompute a different `c`, and the spend context then fails. So the RP must recompute `c` from
  the signer's key id, never take it from the body.
- The body digest is what makes the operator's signature vouch for the receipt. Without it,
  anyone who sees one signed receipt POST can attach a different receipt committed to the same
  key (`swap_game`), so the RP's record of what the operator presented can be filled with
  payments the operator never made. Binding in the first sense still holds in that attack.
- A stateful RP that stores `t` for each nonce gets receipt-to-key binding without any
  commitment. The commitment is what lets the RP stay stateless (with `r = PRF(k, n)`) and lets
  it prove to a third party, by revealing `r`, which key a payment was bound to.
- For a stateless RP, nonces must not repeat: a repeated nonce repeats `r`, so the commitment for
  the same key repeats and two spends link. With random nonces, add the birthday bound.

What it does not prove:

- **That the payer is one of the operator's own users.** An operator can forward a challenge to
  any credential holder and have them pay. This binds *operator accountability* (the payment is
  usable only under the operator's key), not *user membership*. The game models this directly:
  the adversary can pay for any spend context.
- **Operators sign with one shared key.** With a key per user, the signature itself would let the
  RP track users, whatever the commitment hides from the Moderator.
- **Later requests in the session.** The RP sets a session cookie tied to `t` and later requests
  need the cookie and `K`'s signature; the game stops at opening the session, and the step after
  is the signature scheme's unforgeability.
- **Replay of the signed POST itself.** An on-path attacker who replays the operator's own signed
  POST first gets the cookie, but the cookie is tied to `t`, so it is useless without `K`. Whether
  Web Bot Auth's nonce stops the replay is not modeled.

## Modeling choices

How the model matches Tamarin's:

- Several Moderators. Each RP key belongs to one Moderator (`mk`), and each Moderator has its own
  nullifier set and its own deferred updates. S5 is per Moderator, as in Tamarin. The privacy
  games let the adversary run any number of Moderators (P_CROSS is a challenge at a second
  Moderator).
- Key compromise. `corrupt r` leaks RP `r`'s key and `forge` then lets the adversary MAC with
  it. As in Tamarin, S7 and S9 hold unless the accepting RP's key leaked earlier, and S10 and
  S10b unless the key of some RP of the issuing Moderator leaked. The Lean S7 and S9
  are slightly stronger than Tamarin's, where any leaked RP key of the Moderator excuses them.
  A Moderator compromise (Tamarin `CorruptModerator`) leaks its credential key (`corrupt m` in
  the credential game, `corruptMod m` in the composed game) and all its RP keys (`corrupt` on
  each). S4 and S6 then hold at every other Moderator.
  In the privacy games the adversary already is every Anchor, Moderator and RP.
- Selective failure. In P_CRED the Moderator can let the two challenge Clients keep going and
  answer both replacement requests, in the order it saw them. In the draft as written each
  Client gets its own answer, so a Moderator that answers one well and the other badly learns
  which Client presented first, with certainty (`selective_failure_links`). The draft gives
  the Client no way to stop this. Unlinkability is proved under the standard selective-failure
  rule: unless both answers pass, both Clients lose their Credentials, so the Moderator learns
  only what it already knows. A deployment needs some way to keep the Moderator from seeing
  who lost a Credential for that rule to hold.

Where it is narrower than Tamarin:

- Presentation is idealized in the moderation game on its own (any new nullifier is
  accepted). The composed game removes that idealization, with the caveat on its bounds above.
- P_CRED requires both challenge Credentials under the same configured Moderator key, which is
  the Client's key check (`NO_KEY_CHECK` off).
- One accept per RP session. `FIX_ONE_UPDATE` is a global "decided" list, as in the Tamarin
  `OneUpdate` restriction.
- S10 is proved under `FIX_ZERO_DEFAULT` with either `FIX_ONE_UPDATE` or `FIX_SPEND_NONCE`.
- The moderation game's messages are a sum type. Its theorems hold for any authenticator; the
  `_deployed` theorems and `Deploy/` tie them to bytes, where role separation is a property of
  the encoding (proved for the tagged encoding, refuted for the draft's untagged example). The
  moderation game's spend context leaves out the constant Moderator URL and the top-up amount;
  `Deploy/Encoding.lean` has all the draft's fields.
- S3 assumes `challenge_digest` is injective (idealized collision resistance of the hash).
- The endorsement security game (S1 to S3b) models one Anchor; the privacy games and H1 let the
  adversary play any number of Anchors.
- Counted forms: S1/S2 and S4 bound counts of accepted redemptions/presentations, which is the
  computational version of Tamarin's per-trace injective lemmas.

## Layout

| File | What |
|---|---|
| `MoleGames/Auth.lean`, `AuthAdv.lean` | The abstract authenticator, its oracle game, its advantages and their split into the three properties. |
| `MoleGames/Deploy/Comap.lean` | A byte-level scheme on encoded messages; injective encodings preserve security, role-confusing ones break it. |
| `MoleGames/Deploy/Encoding.lean` | The draft's and the proposed byte encodings; injectivity and the cross-role collision. |
| `MoleGames/Deploy/Instances.lean` | MAC, signature and lookup deployments. |
| `MoleGames/Deploy/Moderation.lean` | The moderation theorems for a deployment with an injective encoding. |
| `MoleGames/Moderation/Defs.lean` | Moderators, RPs and Clients with the four `FIX_*` flags and RP key compromise; the game; S5 to S10b as predicates on the event log. |
| `MoleGames/Moderation/{Invariant,Step,Props}.lean` | The invariant, its preservation by every query, and each property from it. |
| `MoleGames/Moderation/Attacks.lean` | The three attack adversaries. |
| `MoleGames/Moderation/Theorems.lean` | The probability bounds, also against the three authenticator properties. |
| `MoleGames/Endorsement/*` | Anchor, Clients and Moderator redemption over VOLE-IHAT oracles; S1 to S3b. |
| `MoleGames/Credential/*` | Credential issuance and presentation over VOLE-ACT oracles, several Moderators with credential-key compromise; S4 and S6. |
| `MoleGames/Privacy/Endorsement.lean` | VOLE-IHAT simulation assumption, the unlinkability game (P_GRANT, P_CROSS, P_MULTI) and H1. |
| `MoleGames/Privacy/Credential.lean` | VOLE-ACT simulation assumption, the P_CRED game with replacement requests, and the selective-failure attack. |
| `MoleGames/Composed.lean` | The credential game and the moderation game as one game; S4 to S10b end to end. |
| `MoleGames/Hybrid.lean` | Coin oracles for reductions, and running one game's oracles locally inside a reduction. |
| `MoleGames/ComposedReduction.lean` | The reductions from the composed game to each primitive; the composed goals against standard assumptions. |
| `MoleGames/Lens.lean`, `Moderation/Frame.lean` | Helpers for the composed game: running one game's handler on its half of a joint state, and how each moderation query changes the accepted presentations. |
| `MoleGames/WebBotAuth/Defs.lean` | The Web Bot Auth and MOLE binding game: challenge with a salted commitment to the key id, Moderator, operator signing, receipt POST; `Bound`, `Vouched`, `OnceEach`. |
| `MoleGames/WebBotAuth/Binding.lean` | Its invariant, the reductions to the authenticator, the signature scheme, the hash and the body digest, and the two binding theorems. |
| `MoleGames/WebBotAuth/Attack.lean` | The body-swap attack when the signature leaves out the body digest. |
| `MoleGames/WebBotAuth/Hiding.lean` | The commitment hides the key id from the Moderator, with fresh or PRF-derived salts. |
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
