# Findings at the pinned drafts (7440ecb, 2026-12-14)

What the model shows about the drafts as written, and the proposed fixes that
the `FIX_*` flags model. Issue sketches for the drafts repo were written from
these; nothing here has been filed by this repo's automation.

The current results come from the Lean model in `lean/` (game-based proofs in
Lean 4 with VCV-io); `lean/README.md` has each theorem's bound and hypotheses.
The attacks were first found with the Tamarin model this repo used to keep,
which was retired on 2026-12-23; its results are kept as history at the end.

## Proved

HMAC, VOLE-IHAT and VOLE-ACT are abstract schemes and each bound is against a
named assumption on one of them.

- Endorsement security: H1 and S1 to S3b (VOLE-IHAT simulation, one-more and
  non-malleability; S3 also needs challenge_digest injective).
- Credential security: S4 with H2, counted, and full per-Credential S6
  (VOLE-ACT one-more and honest-nullifier unforgeability; both hold at every
  Moderator whose credential key didn't leak).
- Moderation: S5 per Moderator (probability 0), S7 and S10b (HMAC
  unforgeability, with the leaked-key escapes), S9 with per-RP keys.
- Privacy: P_GRANT, P_CROSS and P_MULTI for VOLE-IHAT (one
  indistinguishability game, bound: twice the VOLE-IHAT simulation advantage),
  and P_CRED (twice the VOLE-ACT simulation advantage), with the Moderator
  answering the challenge Clients' replacement requests under the
  selective-failure rule. Without that rule, finding 5 links with certainty.
  The drafts don't yet prove the VOLE-IHAT and VOLE-ACT assumptions these rest on.
- Composed: one game joins the credential game to the moderation game, so a
  spend needs a VOLE-ACT presentation the Moderator accepts. S4 to S10b all
  hold in it. Its bounds are the probabilities of the events that break HMAC
  or VOLE-ACT in the joint game; the final step from each event to that
  primitive's own advantage is the standard one and isn't formalized.

## Known attacks

Each is an explicit adversary in `lean/MoleGames/Moderation/Attacks.lean` that
wins with probability 1 against the draft with the fix off, for any MAC and any key.

1. **Receipt replay across RP sessions** (S8, `Moderation.replay_game`).
   spend_context is HMAC(k, spend || max_top_up || moderator_url): no session,
   nonce or RP origin. One presentation's receipt establishes any number of RP
   sessions, and the draft lets the Client keep re-sending Mole-Spend-Receipt.
   Fix (`FIX_SPEND_NONCE`): a fresh nonce in spend_context that the RP consumes
   once; drop re-sending the receipt on later requests. Proved:
   `Moderation.S8_game` (HMAC tag collisions).

2. **Client-initiated finalize skips the RP's revoke** (S10, `Moderation.finalize_game`).
   The RP decides to revoke, but the Client asks the Moderator to finalize
   without a refund_context and gets the default update. Fix
   (`FIX_ZERO_DEFAULT` + `FIX_ONE_UPDATE`): an update the RP did not authorise
   carries a zero refund, and there is one refund decision and one update per
   receipt. Proved: `Moderation.S10_game` (HMAC unforgeability), and
   `Moderation.S10_game_nonce` for `FIX_ZERO_DEFAULT` + `FIX_SPEND_NONCE`.
   Pushing refund_context from the RP straight to the Moderator works only if
   the Moderator also withholds the default finalize.

3. **Shared platform key lets a receipt cross RPs** (S9, `Moderation.crossRP_game`).
   When RPs on one platform share the Moderator key, a presentation made for
   one RP establishes a session at another. Fix (`FIX_ORIGIN`): the RP origin
   in spend_context and in the receipt MAC, checked by the Moderator against the
   RP named in the request; or per-RP keys. Proved: `Moderation.S9_game`.
   Note: the origin then reveals the RP to the Moderator within a platform.

4. **EC-IHAT links redemptions across Moderators** (privacy; found by the
   retired Tamarin model, run `priv.P_CROSS_ECIHAT`). EC-IHAT's fixed ctx_red
   gives one nullifier per Endorsement, so two Moderators can link the same
   Client. VOLE-IHAT's per-Moderator ctx_red avoids this, and the Lean
   `Privacy.Endorsement.unlinkability` proves P_CROSS for VOLE-IHAT. The Lean
   model leaves out the EC schemes, so this finding is no longer re-checked.

5. **Selective-failure tagging on the update chain** (privacy,
   `Privacy.Credential.selective_failure_links`). After two Clients present, the
   Moderator answers one replacement request well and the other badly, then
   sees which Client can still present. That tells it which presentation was
   whose, with certainty, whatever VOLE-ACT is. The Client can notice a bad
   answer but the draft gives it no way to hide that it lost its Credential.
   Unlinkability holds under the standard selective-failure rule (unless both
   answers pass, both Clients lose their Credentials); a deployment needs some
   way to keep the Moderator from seeing who lost a Credential.

## Spec inconsistencies (from reading, not from the model)

- ctx_red and challenge_digest are defined differently in the anchor and moderator drafts.
- POST /issue wire format differs between drafts.

## Not covered

- EC-IHAT and EC-ACT (dropped from the model).
- The bytes of the MAC inputs: the model keeps spend context, receipt and
  refund context apart by construction, so a collision between them under the
  one RP key is assumed away.
- The VOLE-IHAT and VOLE-ACT assumptions themselves: the drafts' security
  considerations are TODO.

## History: results from the retired Tamarin model (Dec 15-16, 2026)

A symbolic Tamarin model (`model/mole_security.spthy`, `model/mole_privacy.spthy`,
removed on 2026-12-23; see the git history before that date) modeled the
drafts at `7440ecb` with EC-ACT as the credential. It was retired because the
Lean model covers every goal it checked, models VOLE-ACT (the credential the
drafts use) and proves the goals Tamarin couldn't finish.

- Proved in its fast tier: H1, S1, S2 (presentation_limit 2), S3a, S3b, H2,
  S4, S5, S7, S9 with per-RP keys, S10b, and P_GRANT.
- Attacks found: findings 1 to 4 above (S8 replay, S10 client finalize, S9
  shared key, EC-IHAT linkage).
- With all four fixes (`-DSHORTCUT -DFIXES`): S8 held and the shared-key
  cross-RP witness was gone; S10 under the fixes did not finish in 15 minutes.
- Never finished (40-minute timeouts): full-model S6, S8, S10, P_CROSS,
  P_MULTI and P_CRED. The Lean model proves all of these.
- `@analyzer` issue test (Dec 16, issue 3 in the fork): with the
  spend_context nonce as the default, the S8 replay attack was gone; S10 timed out.
