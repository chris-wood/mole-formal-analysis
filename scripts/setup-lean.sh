#!/usr/bin/env bash
# Install elan (the Lean toolchain manager) and fetch the Mathlib build cache
# for lean/. The toolchain version comes from lean/lean-toolchain.
#   scripts/setup-lean.sh
# In GitHub Actions it also puts elan's bin directory on PATH.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if ! command -v elan > /dev/null && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
[ -n "${GITHUB_PATH:-}" ] && echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
cd "$here/../lean"
lake exe cache get
