# Findings at the pinned drafts (7440ecb, 2026-12-14)

What the model shows about the drafts as written, and the proposed fixes that
the `FIX_*` flags model. Issue sketches for the drafts repo were written from
these; nothing here has been filed by this repo's automation.

## Proved (fast tier)

Endorsement security: H1 (endorsement key stays with the Client), S1 one-more
unforgeability, S2 bounded multishow (presentation_limit 2), S3a/S3b request and
Moderator binding. Credential security: H2, S4 unforgeability, S5 one-time
presentation. Moderation: S7 receipt authenticity, S9 origin binding with per-RP
keys, S10b refund-context integrity. Privacy: P_GRANT (grant to redemption
unlinkability and Anchor hiding).

## Known attacks

1. **Receipt replay across RP sessions** (S8, run `shortcut.S8_receipt_single_session`).
   spend_context is HMAC(k, spend || max_top_up || moderator_url): no session,
   nonce or RP origin. One presentation's receipt establishes any number of RP
   sessions, and the draft lets the Client keep re-sending Mole-Spend-Receipt.
   Fix (`FIX_SPEND_NONCE`): a fresh nonce in spend_context that the RP consumes
   once; drop re-sending the receipt on later requests.

2. **Client-initiated finalize skips the RP's revoke** (S10, run `shortcut.S10_rp_revocation_enforced`).
   The RP decides to revoke, but the Client asks the Moderator to finalize
   without a refund_context and gets the default update. Fix
   (`FIX_ZERO_DEFAULT` + `FIX_ONE_UPDATE`): an update the RP did not authorise
   carries a zero refund, and there is one refund decision and one update per
   receipt. Pushing refund_context from the RP straight to the Moderator works
   only if the Moderator also withholds the default finalize.

3. **Shared platform key lets a receipt cross RPs** (S9 under `SHARED_RP_KEY`, run `shortcut_shared.S9_shared_key_cross_rp_witness`).
   When RPs on one platform share the Moderator key, a presentation made for
   one RP establishes a session at another. Fix (`FIX_ORIGIN`): the RP origin
   in spend_context and in the receipt MAC, checked by the Moderator against the
   RP named in the request; or per-RP keys. Note: the origin then reveals the RP
   to the Moderator within a platform.

4. **EC-IHAT links redemptions across Moderators** (privacy, run `priv.P_CROSS_ECIHAT`, slow tier).
   EC-IHAT's fixed ctx_red gives one nullifier per Endorsement, so two
   Moderators can link the same Client. VOLE-IHAT's per-Moderator ctx_red
   avoids this (P_CROSS for VOLE-IHAT has not finished yet).

## Spec inconsistencies (from reading, not from the model)

- ctx_red and challenge_digest are defined differently in the anchor and moderator drafts.
- POST /issue wire format differs between drafts.

## Not finished

Full-model S6, S8, S10 and exec_receipt_accepted (the shortcut runs cover the
attacks); privacy P_CROSS, P_MULTI and P_CRED (cross-Moderator VOLE-IHAT,
multishow and credential-chain unlinkability) time out at 40 minutes.

## Fixed variant (fast tier, `-DSHORTCUT -DFIXES`)

`fixed.*` runs: with all four fixes, S8 holds and the shared-key cross-RP
witness is gone, while the sanity trace (a receipt accepted end to end) still
exists. S10 under the fixes is not proved yet: Tamarin found no attack but did
not finish in 15 minutes (Dec 15), so `fixed.S10` sits in the slow tier as an
open run. These are results in the shortcut model; see `analysis/runs.json`.

## Game-based proofs (Lean, `lean/`)

A computational model of the VOLE schemes and the HTTP moderation draft, with
game-based proofs in Lean 4 (VCV-io) of every goal above. HMAC, VOLE-IHAT and
VOLE-ACT are abstract schemes and each bound is against a named assumption;
see `lean/README.md` for the table, the assumptions and where the model is
narrower than Tamarin's. The model has several Moderators and RP key
compromise, as Tamarin's does.

- Proved: H1 and S1 to S3b (VOLE-IHAT simulation, one-more and
  non-malleability; S3 also needs challenge_digest injective), S4 with H2
  counted and full per-Credential S6 (VOLE-ACT one-more and honest-nullifier
  unforgeability), S5 per Moderator (probability 0), S7 and S10b (HMAC
  unforgeability, with the leaked-key escapes).
- Privacy proved: P_GRANT, P_CROSS and P_MULTI for VOLE-IHAT (one
  indistinguishability game, bound: twice the VOLE-IHAT simulation
  advantage), and P_CRED (twice the VOLE-ACT simulation advantage). Tamarin
  has not finished P_CROSS, P_MULTI or P_CRED; the Lean results settle them
  under those assumptions, which the drafts do not yet prove.
- P_CRED caveat: the proof retires the two challenge Clients afterwards. A
  Moderator that answers one replacement request well and the other badly
  can later see which Client still presents (selective-failure tagging). The
  update chain allows this as drafted, and the Client can notice it but not
  stop it. Neither model covers it.
- Fixes proved: S8 under `FIX_SPEND_NONCE` (HMAC tag collisions), S9 with
  per-RP keys or `FIX_ORIGIN`, and S10 under `FIX_ZERO_DEFAULT` +
  `FIX_ONE_UPDATE` (HMAC unforgeability). This settles, in the computational
  model, the S10-under-fixes case Tamarin hasn't finished. The S10 fix
  through `FIX_SPEND_NONCE` alone is not proved.
- Attacks: the receipt replay (S8), shared-key cross-RP receipt (S9) and
  client finalize (S10) adversaries win with probability 1 against the draft
  with the fix off, for any MAC and any key.
- Not covered: EC-IHAT and EC-ACT (dropped), so finding 4 is Tamarin only.
  The moderation game idealizes presentations and the credential game proves
  their soundness separately; the two are not composed into one game.
