# Spec map: draft sections to the Lean model

Pinned drafts: see `analysis/pin.json` (and its `adopted_fixes`). When a draft
section below changes, these are the Lean definitions and theorems to look at
first. Paths are under `lean/MoleGames/`. Section names are as of the pin;
anchors in braces are the draft's own. `lean/README.md` gives each theorem's
bound and hypotheses.

## draft-authors-mole-anchor-protocol.md (endorsement, VOLE-IHAT)

| Section | Lean | Theorems |
|---|---|---|
| Anchor Configuration {#anchor-configuration} | `Endorsement/Defs.lean`: one Anchor key; the privacy games let the adversary run any number of Anchors | `Endorsement.S1S2_game`, `Endorsement.S3_game` |
| VOLE-IHAT Endorsement Protocol: Client-to-Anchor Request {#vole-ihat-request} | `IhatScheme` grant request (commitment and issuance proof), `endImpl` | `Privacy.Endorsement.H1_game`, `Endorsement.S1S2_game` |
| Anchor-to-Client Response {#vole-ihat-response} | `endImpl` (Anchor signs; event `anchorSigned`) | `Endorsement.S1S2_game` |
| Finalization {#vole-ihat-finalization} | `IhatScheme` finalization | `Privacy.Endorsement.H1_game` |
| Presentation Creation {#presentation-creation} | `endImpl` with the parameters `ctxRed : Mod → Ctx` (ctx_red per Moderator) and `digest : Mod → Breq → Dig` (challenge_digest); nullifier from the IHAT scheme per ctx_red and show index | `Endorsement.S1S2_game`, `Endorsement.S3_game` (needs `digest` injective); `Privacy.Endorsement.unlinkability` |
| Presentation Verification {#presentation-verification} | `ihatImpl` verification and per-context nullifier store (`acceptedAt`) | `Endorsement.S1S2_game` |
| VOLE-AT, Longfellow, POST content | not modeled | |

## draft-authors-mole-vole-ihat.md (IHAT relations)

| Section | Lean | Theorems |
|---|---|---|
| Commitment {#commitment} | `IhatScheme` commitment; hiding is part of `ihatSimAdv` | `Privacy.Endorsement.H1_game`, `unlinkability` |
| Issuance (Issue Request / Response / Finalization) | `IhatScheme` issuance; `ihatImpl` | `Endorsement.S1S2_game` |
| Redemption {#redemption} (presentation_limit, show index, late-bound ctx_red) | `ihatImpl` with limit `L`; `ihatOneMoreAdv`, `ihatMalleateAdv` | `Endorsement.S1S2_game`; `Privacy.Endorsement.unlinkability` (P_MULTI) |
| Security Considerations | the drafts give no proof; the IHAT games are assumptions (`lean/README.md`) | |

## draft-authors-mole-vole-act.md (VOLE-ACT credential)

| Section | Lean | Theorems |
|---|---|---|
| Issuance (request, response, finalization) | `Credential/Defs.lean`: `ActScheme`, `issueImpl`, states `CState.ok` / `blocked`; `Privacy/Credential.lean`: `ActPrivScheme` | `Credential.S4_game`, `Privacy.Credential.cred_unlinkability` |
| Presentation and replacement request | `presentImpl`, `honestImpl`; nullifier store per Moderator | `Credential.S4_game`, `Credential.S6_game`, `Privacy.Credential.cred_unlinkability`, `Privacy.Credential.selective_failure_links` |
| Key configuration and compromise | one credential key per Moderator; `corruptImpl` leaks it | `Credential.S4_game`, `Credential.S6_game` (hold at Moderators whose key didn't leak) |
| Security Considerations | the drafts give no proof; `actOneMoreAdv`, `actHonestForgeAdv`, `actSimAdv` are assumptions | |

## draft-authors-mole-moderator-protocol.md (moderation, Relying Party)

| Section | Lean | Theorems |
|---|---|---|
| Moderator Configuration (resource, format, consistency) | several Moderators; RP `r` uses key `keyOf r` of Moderator `mk (keyOf r)` | privacy games (consistency assumed) |
| Spend Challenge; Spend Context {#spend-context} | `Moderation/Defs.lean`: `challengeImpl`, `Msg.spend` (spend ‖ nonce ‖ origin), `nonceOf` (`FIX_SPEND_NONCE`), `originOf` (`FIX_ORIGIN`); shared platform key = non-injective `keyOf` | `Moderation.S8_game`, `S9_game`, `replay_game`, `crossRP_game` |
| Issuance | `Endorsement/*` (redemption) and `Credential/*` (issuance) | `Endorsement.S3_game`, `Credential.S4_game` |
| Presentation | `Moderation.presentImpl` (idealized: any fresh nullifier); in `Composed.lean` a real VOLE-ACT presentation | `Moderation.S5_game`, `S7_game`; `Composed.*` |
| Receipts {#receipts} | `Receipt` (nullifier, `HMAC(k_r, sc ‖ nf ‖ origin)`), `Msg.receipt`, `acceptImpl` | `Moderation.S7_game`, `S8_game`, `S9_game` |
| Update: Relying Party Initiated {#rp-initiated-update} | `refundImpl`, `finalizeImpl` | `Moderation.S10_game`, `S10_game_nonce`, `S10b_game` |
| Update: Client Initiated | `finalizeDefaultImpl`, `defaultState` (`FIX_ZERO_DEFAULT`) | `Moderation.S10_game`, `finalize_game` |
| Refund Context {#refund-context} | `Msg.refund` (state ‖ receipt); one decision per receipt (`FIX_ONE_UPDATE`) | `Moderation.S10_game`, `S10b_game` |
| Holdbacks | not modeled | |
| Authentication Scheme, HTTP Field Names | not modeled (HTTP binding; see the issue 207 review) | |

## Adjacent drafts (not modeled; read for changes that break model assumptions)

- `draft-jms-mole-protocols.md`: EC-IHAT, EC-ACT and the common challenge binding. The EC schemes are out of scope; a change to how challenge_digest or ctx_spend is bound should be checked against `digest` in the endorsement game and the spend context in the moderation game.
- `draft-ladd-mole-ec-ihat.md`, `draft-schlesinger-mole-ec-act.md`: EC schemes, out of scope.
- `draft-jms-mole-http-transport.md`: the other HTTP binding (WWW-Authenticate: Mole). Relevant to spend_context and receipt transport.
- `draft-jms-mole-architecture.md`: goals and threat model behind the theorem list and the privacy adversary.

## Modeling choices to keep in mind

- The three RP-to-Moderator MACs (spend context, receipt, refund context) are kept apart by the constructors of `Msg`, so their domain separation is assumed, not checked against the drafts' bytes.
- The fix flags model the proposed spec changes in `docs/findings.md`. The drafts as written are `Moderation.Fixes` with exactly `adopted_fixes` (in `analysis/pin.json`) set; `Fixes.draft` is no fix.
- `lean/README.md` lists where the model is narrower than the drafts.
