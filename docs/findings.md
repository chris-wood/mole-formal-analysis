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

5. **Selective-failure tagging on the update chain** (privacy, Lean only:
   `Privacy.Credential.selective_failure_links`). After two Clients present, the
   Moderator answers one replacement request well and the other badly, then
   sees which Client can still present. That tells it which presentation was
   whose, with certainty, whatever VOLE-ACT is. The Client can notice a bad
   answer but the draft gives it no way to hide that it lost its Credential.
   Unlinkability holds under the standard selective-failure rule (unless both
   answers pass, both Clients lose their Credentials); a deployment needs some
   way to keep the Moderator from seeing who lost a Credential. Tamarin's
   `P_CRED` run doesn't model the Moderator answering the challenge pair.

6. **The draft's example MAC inputs don't separate the three values** (Lean
   only: `Deploy.draftEnc_collision`, `Deploy.macDraft_roleAdv`,
   `Deploy.lookupBytes_roleAdv`). Under one shared key, with 2-octet lengths,
   a spend context input with real Moderator URL and origin is byte for byte a
   refund context input, so a value issued as one verifies as the other,
   whatever the MAC. This is a property of the encoding, not an end-to-end
   attack: an attacker still needs an honest party to produce the colliding
   value. The fix (a per-value label, a zero octet and 2-octet lengths, or a
   key per value) is proved to separate them (`Deploy.taggedEnc_injective`,
   `Deploy.macTagged_ufAdv`, `Deploy.macPerRole_ufAdv`). Signatures need
   strong unforgeability for the proofs (`Deploy.sig_malleable_ufAdv`), and a
   lookup with records kept per value admits no forgery at all
   (`Deploy.lookup_ufAdv`).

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
narrower than Tamarin's. The model has several Moderators, RP key
compromise and Moderator credential-key compromise, as Tamarin's does.

- Proved: H1 and S1 to S3b (VOLE-IHAT simulation, one-more and
  non-malleability; S3 also needs challenge_digest injective), S4 with H2
  counted and full per-Credential S6 (VOLE-ACT one-more and honest-nullifier
  unforgeability; both hold at every Moderator whose credential key didn't
  leak), S5 per Moderator (probability 0), S7 and S10b (HMAC
  unforgeability, with the leaked-key escapes).
- Privacy proved: P_GRANT, P_CROSS and P_MULTI for VOLE-IHAT (one
  indistinguishability game, bound: twice the VOLE-IHAT simulation
  advantage), and P_CRED (twice the VOLE-ACT simulation advantage), with the
  Moderator answering the challenge Clients' replacement requests under the
  selective-failure rule. Tamarin has not finished P_CROSS, P_MULTI or P_CRED;
  the Lean results settle them under those assumptions, which the drafts do
  not yet prove. Without that rule, finding 5 links with certainty.
- Fixes proved: S8 under `FIX_SPEND_NONCE` (HMAC tag collisions), S9 with
  per-RP keys or `FIX_ORIGIN`, and S10 under `FIX_ZERO_DEFAULT` +
  `FIX_ONE_UPDATE` (HMAC unforgeability). This settles, in the computational
  model, the S10-under-fixes case Tamarin hasn't finished. S10 is also proved
  under `FIX_ZERO_DEFAULT` + `FIX_SPEND_NONCE` (HMAC unforgeability and tag
  collisions), the other fix pair.
- Attacks: the receipt replay (S8), shared-key cross-RP receipt (S9) and
  client finalize (S10) adversaries win with probability 1 against the draft
  with the fix off, for any MAC and any key.
- Composed: one game joins the credential game to the moderation game, so a
  spend needs a VOLE-ACT presentation the Moderator accepts. S4 to S10b all
  hold in it. Its bounds are the probabilities of the events that break HMAC
  or VOLE-ACT in the joint game; the final step from each event to that
  primitive's own advantage is the standard one and isn't formalized.
- Not covered: EC-IHAT and EC-ACT (dropped), so finding 4 is Tamarin only.
