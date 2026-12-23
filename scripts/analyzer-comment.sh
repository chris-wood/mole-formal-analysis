#!/usr/bin/env bash
# Render the @analyzer status comment for the fork workflow.
#   analyzer-comment.sh running|done|failure|cancelled > body.md
# Run from the drafts checkout. Uses WORK, MODE, BASE, BRANCH, REPO, RUN_URL,
# MOLE_ANALYSIS_DIR, SPEC_CHANGED and GITHUB_SERVER_URL from the environment.
set -uo pipefail
state="${1:-running}"
out="${WORK:?}/out"
mode="${MODE:-}"
clip() {  # print a file, cut to keep the comment under GitHub's size limit
  if [ "$(wc -c < "$1")" -gt "$2" ]; then head -c "$2" "$1"; printf '\n... (cut; the whole file is in the run artifacts)\n'; else cat "$1"; fi
}
details() {  # details() title file limit
  [ -s "$2" ] || return 0
  printf '<details><summary>%s</summary>\n\n```diff\n' "$1"
  clip "$2" "$3"
  printf '```\n</details>\n\n'
}

# Changes so far. Issue mode: everything on the issue branch since the default
# branch, committed or not. The Lean model: the analysis checkout's working tree.
mkdir -p "$out"
if [ "$mode" = issue ]; then
  git diff "origin/$BASE" -- 'draft-*.md' > "$out/spec.patch" 2>/dev/null || : > "$out/spec.patch"
fi
if [ -n "${MOLE_ANALYSIS_DIR:-}" ] && [ -d "$MOLE_ANALYSIS_DIR/.git" ]; then
  git -C "$MOLE_ANALYSIS_DIR" diff -- lean analysis docs > "$out/model.patch" 2>/dev/null || : > "$out/model.patch"
fi

case "$state" in
  running)
    printf '**@analyzer is working on this.** [Follow the run live](%s). This comment refreshes about once a minute with the changes made so far and each proof result as it comes in.\n\n' "$RUN_URL" ;;
  done)
    if [ -s "$out/comment.md" ]; then cat "$out/comment.md"; printf '\n\n'
    else printf "**@analyzer finished without writing a reply.** What it changed is below. [Run log](%s)\n\n" "$RUN_URL"; fi ;;
  cancelled)
    printf '**@analyzer was cancelled before it finished.** What it had done is below. [Run log](%s)\n\n' "$RUN_URL" ;;
  *)
    printf '**@analyzer stopped with an error before it finished.** What it had done is below. [Run log](%s)\n\n' "$RUN_URL" ;;
esac

if [ "$state" != done ]; then
  if [ -s "$out/progress.md" ]; then printf '### Progress\n\n'; clip "$out/progress.md" 4000 | sed -e '/^[[:space:]]*$/d' -e 's/^\([^-*]\)/- \1/'; printf '\n\n'; fi
  for f in "$out"/*/progress.txt; do
    [ -s "$f" ] || continue
    printf '### Proof check: %s\n\n```\n%s\n```\n\n' "$(basename "$(dirname "$f")")" "$(tail -n 40 "$f")"
  done
fi

if [ "$mode" = issue ]; then
  if [ -s "$out/spec.patch" ]; then
    if [ "${SPEC_CHANGED:-false}" = true ]; then
      printf 'The spec change is on the branch [`%s`](%s/%s/tree/%s). ' "$BRANCH" "$GITHUB_SERVER_URL" "$REPO" "$BRANCH"
      if [ "$state" = done ]; then
        printf 'To open a PR, comment `@analyzer make a PR` here, or use [this compare link](%s/%s/compare/%s...%s?expand=1). To change the proposal, comment `@analyzer` with what to change; it updates the same branch.\n\n' "$GITHUB_SERVER_URL" "$REPO" "$BASE" "$BRANCH"
      else
        printf 'The run did not finish, so check it before you use it.\n\n'
      fi
    fi
    details "Spec changes$( [ "$state" = running ] && echo ' so far')" "$out/spec.patch" 20000
  elif [ "$state" = running ]; then
    printf 'No spec changes yet.\n\n'
  fi
fi
details "Lean model changes$( [ "$state" = running ] && echo ' so far') (apply in mole-formal-analysis with <code>git apply</code>)" "$out/model.patch" 20000
[ "$state" = running ] || printf '[Run log and artifacts](%s)\n' "$RUN_URL"
