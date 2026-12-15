## Tamarin results

| Run | Flags | Lemma | Kind | Baseline | Now | Time | Status |
|---|---|---|---|---|---|---|---|
| `sec.exec_redeem_issue` | - | exec_redeem_issue | sanity | verified | verified | 9s | same |
| `sec.H1_endorsement_key_secret` | - | H1_endorsement_key_secret | proof | verified | verified | 8s | same |
| `sec.H2_stored_credential_was_issued` | - | H2_stored_credential_was_issued | proof | verified | verified | 9s | same |
| `sec.S1_redemption_traces_to_grant` | - | S1_redemption_traces_to_grant | proof | verified | verified | 8s | same |
| `sec.S2_at_most_limit_per_moderator` | - | S2_at_most_limit_per_moderator | proof | verified | verified | 17s | same |
| `sec.S3a_redemption_bound_to_issuance_request` | - | S3a_redemption_bound_to_issuance_request | proof | verified | verified | 9s | same (wellformedness: Derivation Checks) |
| `sec.S3b_redemption_bound_to_moderator` | - | S3b_redemption_bound_to_moderator | proof | verified | verified | 5s | same |
| `sec.S4_presentation_traces_to_issuance` | - | S4_presentation_traces_to_issuance | proof | verified | verified | 10s | same |
| `sec.S5_one_acceptance_per_credential` | - | S5_one_acceptance_per_credential | proof | verified | verified | 8s | same |
| `sec.S7_receipt_implies_presentation` | - | S7_receipt_implies_presentation | proof | verified | verified | 8s | same |
| `sec.S9_receipt_bound_to_rp` | - | S9_receipt_bound_to_rp | proof | verified | verified | 8s | same (wellformedness: Derivation Checks) |
| `sec.S10b_refund_context_integrity` | - | S10b_refund_context_integrity | proof | verified | verified | 8s | same |
| `shortcut.exec_receipt_accepted` | SHORTCUT | exec_receipt_accepted | sanity | verified | verified | 197s | same |
| `shortcut.S8_receipt_single_session` | SHORTCUT | S8_receipt_single_session | attack | falsified | falsified | 15s | same (wellformedness: Derivation Checks) |
| `shortcut.S10_rp_revocation_enforced` | SHORTCUT | S10_rp_revocation_enforced | attack | falsified | falsified | 14s | same |
| `shortcut_shared.S9_shared_key_cross_rp_witness` | SHORTCUT SHARED_RP_KEY | S9_shared_key_cross_rp_witness | attack | verified | verified | 21s | same (wellformedness: Derivation Checks) |
| `fixed.exec_receipt_accepted` | SHORTCUT FIXES | exec_receipt_accepted | sanity | verified | verified | 150s | same (wellformedness: Derivation Checks) |
| `fixed.S8_receipt_single_session` | SHORTCUT FIXES | S8_receipt_single_session | fixed | verified | verified | 12s | same (wellformedness: Derivation Checks) |
| `fixed.S10_rp_revocation_enforced` | SHORTCUT FIXES | S10_rp_revocation_enforced | fixed | verified | not_finished | 900s | did not finish |
| `fixed_shared.S9_shared_key_cross_rp_witness` | SHORTCUT SHARED_RP_KEY FIXES | S9_shared_key_cross_rp_witness | fixed | falsified | falsified | 12s | same (wellformedness: Derivation Checks) |
| `priv.P_GRANT` | P_GRANT | Observational_equivalence | proof | verified | verified | 93s | same (wellformedness: Check presence of the --prove/--lemma arguments in theory, Facts occur in the left-hand-side but not in any right-hand-side, Restriction actions) |

21 runs, 1 differ from the baseline.

Kinds: proof should hold; attack is a known attack (falsified = still there); fixed is a known attack under the FIXES flags (should stay gone); sanity must find a trace; open never finished before. not_finished means timeout or out of memory, never a pass.
