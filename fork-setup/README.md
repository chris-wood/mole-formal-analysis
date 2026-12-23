# @analyzer in your fork of the drafts repo

`mole-analyzer.yml` checks the Lean model in this repo against your fork's drafts when
the fork's owner or a collaborator writes `@analyzer` in the fork:

- **On an issue** (in its body when opened, or in a comment): Claude writes the
  spec change the issue asks for, makes the matching Lean model change, checks
  the proofs and replies on the issue with "Sound", "Not sound" or "Not
  shown", the proof results, the spec diff and the model patch. The spec change
  is pushed to the branch `analyzer/issue-<number>` in the fork. Comment
  `@analyzer` again with changes to update the same branch.
- **`@analyzer make a PR`** on that issue opens a PR from that branch into the
  fork's default branch. The reply also has a compare link that does the same.
- **On a PR** (comment or review comment): Claude analyzes the PR's spec change
  and replies on the PR. Nothing is pushed.

Every run first checks the proofs as they are (`before`), then after the change
(`after`); the status comment shows both as they run. The first run in a fork
compiles VCV-io (several minutes); later runs reuse the Lean build cache.

The model patch is not pushed to this repo; apply it here with `git apply` if
you want to keep it. Nothing touches the upstream drafts repo.

## Setup (once)

1. In the fork, add `.github/workflows/mole-analyzer.yml` (copy of this file) on
   the default branch. Comment-triggered workflows always run from the default
   branch.
   After a change to `fork-setup/mole-analyzer.yml` here, copy it to the fork
   again: the fork runs its own copy, with the scripts from this repo's main.
2. Turn on Actions in the fork: the fork's Actions tab, "I understand my
   workflows, go ahead and enable them".
3. Make a fine-grained personal access token: Resource owner you, Repository
   access only `chris-wood/mole-formal-analysis`, Permissions Contents: Read-only.
   Add it to the fork as the Actions secret `MOLE_ANALYSIS_TOKEN`.
4. Add `ANTHROPIC_API_KEY` (or `CLAUDE_CODE_OAUTH_TOKEN`, from `claude setup-token`)
   as an Actions secret in the fork.
5. Turn on Issues in the fork (Settings > General > Features); forks start with
   them off.
6. For `@analyzer make a PR`, turn on "Allow GitHub Actions to create and approve
   pull requests" (Settings > Actions > General). The compare link works without it.

## Testing

Open an issue in the fork that describes a change, for example "Bind a fresh
per-challenge nonce into spend_context so a receipt can't be replayed into a
second session", and put `@analyzer` in the body or a comment.

For a PR: make a branch in the fork, change a draft (for example drop the nonce from
spend_context, or change ctx_red), open a PR from that branch to the fork's
own main, and comment `@analyzer analyze this`. Keep the PR inside the fork:
a PR to upstream would run upstream's workflows, not yours.

The fork's main may be behind or ahead of the pin; the analysis always diffs
against `analysis/pin.json` and fetches the pinned commit from upstream if the
fork lacks it.
