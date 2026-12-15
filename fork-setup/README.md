# @analyzer in your fork of the drafts repo

`mole-analyzer.yml` runs the model in this repo against your fork's drafts when
you write `@analyzer` on an issue, PR, PR review or review comment in the fork.
On a PR it analyzes the PR head against the pinned drafts. It replies in the
same thread as `github-actions`, never commits to the fork and never touches
the upstream repo. Only people with write access to the fork can trigger it.

## Setup (once)

1. In the fork, add `.github/workflows/mole-analyzer.yml` (copy of this file) on
   the default branch. Comment-triggered workflows always run from the default
   branch.
2. Turn on Actions in the fork: the fork's Actions tab, "I understand my
   workflows, go ahead and enable them".
3. Make a fine-grained personal access token: Resource owner you, Repository
   access only `chris-wood/mole-formal-analysis`, Permissions Contents: Read-only.
   Add it to the fork as the Actions secret `MOLE_ANALYSIS_TOKEN`.
4. Add `ANTHROPIC_API_KEY` (or `CLAUDE_CODE_OAUTH_TOKEN`, from `claude setup-token`)
   as an Actions secret in the fork.

## Testing

Make a branch in the fork, change a draft (for example drop the nonce from
spend_context, or change ctx_red), open a PR from that branch to the fork's
own main, and comment `@analyzer analyze this`. Keep the PR inside the fork:
a PR to upstream would run upstream's workflows, not yours.

The fork's main may be behind or ahead of the pin; the analysis always diffs
against `analysis/pin.json` and fetches the pinned commit from upstream if the
fork lacks it.
