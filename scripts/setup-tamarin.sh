#!/usr/bin/env bash
# Install the pinned Tamarin 1.10.0 and Maude 3.5.1 (Linux x86_64) into $PREFIX.
# Checksums are pinned; a changed download fails the install.
# In GitHub Actions the bin directory and MAUDE_LIB are exported to later steps.
set -euo pipefail

PREFIX="${PREFIX:-$HOME/.local/mole-tools}"
TAMARIN_URL="https://github.com/tamarin-prover/tamarin-prover/releases/download/1.10.0/tamarin-prover-1.10.0-linux64-ubuntu.tar.gz"
TAMARIN_SHA="538fe055b65f419aac4710015948f0e6a2253d2f61958c136e2d2bd67981028c"
MAUDE_URL="https://github.com/maude-lang/Maude/releases/download/Maude3.5.1/Maude-3.5.1-linux-x86_64.zip"
MAUDE_SHA="72ed1ca87e3b3d0dfc6ee1436baf154bf04c45ff97d521bec040c5e8dfc8f92c"

if [ -x "$PREFIX/bin/tamarin-prover" ] && [ -x "$PREFIX/maude/maude" ]; then
  echo "already installed in $PREFIX"
else
  tmp="$(mktemp -d)"
  trap 'rm -rf -- "$tmp"' EXIT
  curl -fsSL -o "$tmp/tamarin.tgz" "$TAMARIN_URL"
  curl -fsSL -o "$tmp/maude.zip" "$MAUDE_URL"
  echo "$TAMARIN_SHA  $tmp/tamarin.tgz" | sha256sum -c -
  echo "$MAUDE_SHA  $tmp/maude.zip" | sha256sum -c -
  mkdir -p "$PREFIX/bin" "$PREFIX/maude" "$tmp/t"
  tar -xzf "$tmp/tamarin.tgz" -C "$tmp/t"
  install -m 0755 "$tmp/t/tamarin-prover" "$PREFIX/bin/tamarin-prover"
  unzip -q -o "$tmp/maude.zip" -d "$PREFIX/maude"
  chmod +x "$PREFIX/maude/maude"
  ln -sf "$PREFIX/maude/maude" "$PREFIX/bin/maude"
fi

if [ -n "${GITHUB_PATH:-}" ]; then echo "$PREFIX/bin" >> "$GITHUB_PATH"; fi
if [ -n "${GITHUB_ENV:-}" ]; then echo "MAUDE_LIB=$PREFIX/maude" >> "$GITHUB_ENV"; fi
echo "Add to your shell: export PATH=\"$PREFIX/bin:\$PATH\" MAUDE_LIB=\"$PREFIX/maude\""
