# mole-formal-analysis

Lean 4 model of the MOLE drafts (game-based proofs in `lean/`) plus the automation that keeps it current.
For any analysis work, use the mole-analysis skill in .claude/skills/mole-analysis/SKILL.md.
Check the proofs with `scripts/mole check` (or `python3 scripts/check.py`); a theorem that uses `sorry` is not proved.
Nothing in this repo's automation posts to the upstream drafts repo.
