# Spec map: draft sections to model rules

Pinned drafts: see `analysis/pin.json`. When a draft section below changes, these
are the rules, functions and lemmas to look at first. Section names are as of
the pin; anchors in braces are the draft's own.

Security model: `model/mole_security.spthy`. Privacy model: `model/mole_privacy.spthy`.

## draft-authors-mole-anchor-protocol.md (endorsement, VOLE-IHAT)

| Section | Model | Lemmas |
|---|---|---|
| Anchor Configuration {#anchor-configuration} | `Anchor_Setup`, `Moderator_Config` (ordered Anchor Set) | S1, S3b |
| VOLE-IHAT Endorsement Protocol: Client-to-Anchor Request {#vole-ihat-request} | `Client_GrantRequest` (`com/3`, `zkIss/3`, ctx_iss = `'ctxiss'`) | H1, S1 |
| Anchor-to-Client Response {#vole-ihat-response} | `Anchor_Grant` | S1 |
| Finalization {#vole-ihat-finalization} | `Client_GrantFinalize` | H1 |
| Endorsement Presentation {#endorsement-presentation}; Presentation Creation {#vole-ihat-presentation} (derivation of ctx_red and challenge_digest moved to the Moderator draft, Issuance) | `Client_Redeem`: ctx_red = `h(<'ctxred', M>)`, challenge_digest = `h(<'redeem-issue', ctx_red, breq>)` (security model; the privacy model still uses M, equivalent), nullifier `prf(K, ctx_red, show_index)` | S2, S3a, S3b; privacy P_GRANT, P_CROSS, P_MULTI |
| Presentation Verification {#presentation-verification} | `Moderator_RedeemIssue` (`verRed` equations, `PkInSet`, nullifier store `Unique(<'nf', M, nf>)`) | S1, S2 |
| VOLE-AT, Longfellow, POST content | not modeled | |

## draft-authors-mole-vole-ihat.md (IHAT relations)

| Section | Model | Lemmas |
|---|---|---|
| Commitment {#commitment} | `com/3` (hiding + binding, no opening) | H1 |
| Issuance (Issue Request / Response / Finalization) | `zkIss/3`, `verIss` equation | S1 |
| Redemption {#redemption} (presentation_limit, show index, late-bound ctx_red) | `zkRed/7`, `verRed` equations, `s0`/`s1` = presentation_limit 2 | S2; P_MULTI |
| Security Considerations | assumptions only | |

## draft-authors-mole-moderator-protocol.md (moderation, Relying Party)

| Section | Model | Lemmas |
|---|---|---|
| Moderator Configuration (resource, format, consistency) | `Moderator_Config` (one config per Moderator, same for all Clients) | privacy (consistency assumed) |
| Spend Challenge; Spend Context {#spend-context} | `RP_SpendChallenge`: `rmac(<'spend', M, '2', '1', n, o>, k)`; flags FIX_SPEND_NONCE, FIX_ORIGIN; `RP_Setup` / `SHARED_RP_KEY` | S8, S9 |
| Issuance (ctx_red / challenge_digest derivation; `endorsements` policy; `initial_balance` not modeled) | `Client_Redeem`, `Moderator_RedeemIssue`, `Client_IssueFinalize` (`bcom`, `bmac`, `cred`) | S3a, S3b, H2 |
| Presentation | `Client_Present`, `Moderator_Present_ImmediateUpdate`, `Moderator_Present_Deferred` (`zkPres`, `verPres`, nullifier store `Unique(<'cnf', M, k>)`) | S4, S5, S6, S7 |
| Receipts {#receipts} | receipt `<nfk(k), rmac(<sc, nfk(k), o>, kRM)>`; `RP_AcceptReceipt`; `Client_GotReceipt_*` | S7, S8, S9 |
| Update: Relying Party Initiated {#rp-initiated-update} | `RP_Refund_Grant`, `RP_Refund_Revoke`, `Client_Finalize_RPInitiated`, `Moderator_Finalize_WithContext` | S10, S10b |
| Update: Client Initiated | `Client_Finalize_ClientInitiated`, `Moderator_Finalize_Default` (`defaultstate` macro, flag FIX_ZERO_DEFAULT) | S10 |
| Refund Context {#refund-context} | `rmac(<st, rcpt>, kRM)`; flag FIX_ONE_UPDATE | S10, S10b |
| Holdbacks | not modeled | |
| Authentication Scheme, HTTP Field Names | not modeled (HTTP binding; see the issue 207 review) | |

## draft-jms-mole-protocols.md (EC-IHAT, EC-ACT, common)

| Section | Model | Lemmas |
|---|---|---|
| Challenges and Contexts {#challenges-and-contexts}; Redemption Challenge Binding {#challenge-binding} | challenge_digest in `Client_Redeem` / `Moderator_RedeemIssue` | S3a, S3b |
| EC-IHAT {#ec-ihat} (Grant, Redemption) | privacy model `-DECIHAT`: fixed ctx_red `'MOLE-EC-IHAT-ctx_red-v1'`, no show index | P_CROSS_ECIHAT (known linkage) |
| EC-ACT Configuration {#ec-act-configuration} | `Moderator_Setup` (`skM`), keyed verification | H2, S4 |
| EC-ACT Redeem & Issue {#ec-act-issue} | `bcom`, `bmac`, `Client_IssueFinalize`; privacy `-DNO_KEY_CHECK` | H2; P_CRED |
| Presentation and Update {#ec-act-present}; Challenge Binding {#ec-act-challenge-binding} | `zkPres/4`, ctx_spend = `h(<'2', '1', 'ctxcred', sc>)`, replacement request `bn` | S4, S5, S6; P_CRED |
| Spending and Refunds {#ec-act-spend} | states `ok` / `blocked` abstract the balance | S6, S10 |
| Client State, Lost Refunds | not modeled | |
| Key Rotation and Discovery | not modeled (one key per Moderator) | |

## draft-ladd-mole-ec-ihat.md

Same as the EC-IHAT rows above (`-DECIHAT` in the privacy model).

## Adjacent drafts (not modeled; read for changes that break model assumptions)

- `draft-authors-mole-vole-act.md`: the VOLE-ACT credential. The model uses the EC-ACT abstraction (`zkPres`). A change to what a spend proof binds (for example challenge_digest) should be checked against `zkPres`'s arguments.
- `draft-schlesinger-mole-ec-act.md`: EC-ACT details behind `bmac`/`cred`/`zkPres`.
- `draft-jms-mole-http-transport.md`: the other HTTP binding (WWW-Authenticate: Mole). Relevant to spend_context and receipt transport.
- `draft-jms-mole-architecture.md`: goals and threat model behind the lemma list and the privacy adversary.

## Modeling choices to keep in mind

- Proof checks are pattern matches on the only terms that pass them.
- `-DSHORTCUT` hands an honest Client a Credential directly. Attacks found with it are real; the shortcut is used to find attacks fast, and proofs of the moderation lemmas in the full model mostly do not finish.
- The fix flags model the proposed spec changes in `docs/findings.md`; with no flag the model is the draft as written.
