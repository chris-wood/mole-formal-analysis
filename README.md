# mole-formal-analysis

A Tamarin model of the MOLE drafts
([Moderation-of-unLinkable-Endorsements/internet-drafts](https://github.com/Moderation-of-unLinkable-Endorsements/internet-drafts)),
kept in step with the drafts by a daily check, plus an `@analyzer` tag for
on-demand analysis of a spec change.

The model is maintained here. When the drafts change, Claude edits the model
from the diff (it never rebuilds it), and scripts, not Claude, decide whether
results changed.

## Layout

| Path | What |
|---|---|
| `model/mole_security.spthy` | Trace properties: endorsement (H1, S1-S3b), credentials (H2, S4-S6), moderation with a Relying Party (S7-S10b). |
| `model/mole_privacy.spthy` | Diff-equivalence: P_GRANT, P_CROSS, P_MULTI, P_CRED (+ ECIHAT, NO_KEY_CHECK). |
| `analysis/pin.json` | Drafts commit the model matches (starts at `7440ecb`, 2026-12-14). |
| `analysis/runs.json` | Every run (theory, flags, lemma, tier, timeout) and its baseline verdict. |
| `analysis/watched.json` | Draft files whose changes trigger analysis. |
| `docs/spec-map.md` | Draft section to model rule to lemma. |
| `docs/findings.md` | Known attacks and the proposed fixes. |
| `lean/` | Game-based (computational) proofs of the security properties in Lean 4 with VCV-io; see `lean/README.md`. |
| `scripts/setup-tamarin.sh` | Installs pinned Tamarin 1.10.0 and Maude 3.5.1 (checksums pinned). |
| `scripts/watch.py` | Diffs the drafts against the pin. |
| `scripts/run.py` | Runs lemmas, compares to the baseline, writes a report. |
| `.claude/skills/mole-analysis/` | The one analysis procedure used by the daily job and by `@analyzer`. |
| `fork-setup/` | The `@analyzer` workflow for a fork of the drafts repo: on an issue it proposes the spec and model change and checks soundness; on a PR it analyzes the change. |

## Flags

Security model: `SHARED_RP_KEY` (one MAC key per platform), `SHORTCUT`
(attack-finding aid; attacks found with it are real), and the proposed fixes
`FIX_SPEND_NONCE`, `FIX_ORIGIN`, `FIX_ZERO_DEFAULT`, `FIX_ONE_UPDATE`, or
`FIXES` for all four. With no fix flag the moderation rules are exactly the
drafts as written.

## Tiers and baseline

- **Fast** (every PR, daily, `@analyzer`): the security lemmas that prove in
  seconds, the known attacks under `SHORTCUT`, the same lemmas under `FIXES`,
  and P_GRANT.
- **Slow** (weekly, on demand, or the `slow-tier` label on a PR): full-model
  S6/S8/S10, P_CROSS, P_MULTI, P_CRED, and the EC-IHAT linkage.

Each run has a `kind`: `proof` (should hold), `attack` (known attack, expected
to be found), `fixed` (known attack under the fix flags, expected to be gone),
`sanity` (an exists-trace lemma that must find a trace, so a model edit that
breaks the protocol run can't pass silently), `open` (never finished).
A timeout is `not_finished` and never a pass.

## Workflows

- `check.yml`: fast tier on PRs and pushes that touch the model, scripts or baseline.
- `daily.yml`: compares the drafts' main to the pin. If a watched draft changed,
  Claude updates the model, the workflow re-runs the fast tier and opens a PR
  here with the pin bump, edits, results and draft issue text. Nothing is posted
  to the drafts repo.
- `slow.yml`: slow tier, weekly / manual / `slow-tier` label.
- `lean.yml`: builds the Lean proofs and checks that no theorem uses `sorry`.
- `analyzer.yml`: `@analyzer` on an issue or PR here. Link a drafts PR or commit
  in the comment to analyze it.

## Running locally

```
scripts/setup-tamarin.sh
export PATH="$HOME/.local/mole-tools/bin:$PATH" MAUDE_LIB="$HOME/.local/mole-tools/maude"
python3 scripts/run.py --tier fast
python3 scripts/watch.py
cd lean && lake exe cache get && lake build   # Lean proofs
```
