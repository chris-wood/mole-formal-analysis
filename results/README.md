# Results

`2026-12-15-pin-7440ecb/`: the first runs of the model (before the fix flags
were added), kept as the record the baseline in `analysis/runs.json` came from.
The large P_GRANT proof log is left out.

New results are produced by `scripts/run.py` into `out/` (ignored by git) and
shown in workflow summaries, PR bodies and @analyzer replies.

The fast-tier/ run above was made before `fixed.S10` moved to the slow tier: it ran with a 15-minute limit and did not finish (no attack found).
