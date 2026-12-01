#!/usr/bin/env bash
# Idempotently provide the Aeneas toolchain + Lean library used by `proofs/`.
#
#   proofs/.deps/aeneas      Aeneas Lean backend (sources + prebuilt .olean), reflink-copied
#                            from the local cache, else fetched from the GitHub release.
#   proofs/.deps/bin         `charon`, `charon-driver`, `aeneas` binaries.
#   proofs/.lake/packages    Mathlib & co. (from `lake-manifest.json`) + Mathlib .olean cache.
#
# Re-running is a no-op once everything is in place.
set -euo pipefail

AENEAS_TAG="nightly-2026.11.30-b434e6e"
AENEAS_REV="b434e6e"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DEPS="$HERE/.deps"
CACHE="${AENEAS_CACHE:-$HOME/.cache/shelf/aeneas-2026.11.30-$AENEAS_REV}"
export PATH="$HOME/.elan/bin:$PATH"

mkdir -p "$DEPS"

fetch_release() {
  # Release asset layout: aeneas-linux-x86_64.tar.gz with charon, charon-driver, aeneas,
  # backends/lean; lean-build-aeneas-*.tar.gz holds `.lake/build` of backends/lean.
  local tmp
  tmp="$(mktemp -d)"
  local base="https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG"
  curl -fsSL "$base/aeneas-linux-x86_64.tar.gz" -o "$tmp/aeneas.tar.gz"
  mkdir -p "$tmp/x"
  tar -xzf "$tmp/aeneas.tar.gz" -C "$tmp/x"
  local root
  root="$(dirname "$(find "$tmp/x" -name aeneas -type f -perm -u+x | head -n1)")"
  CACHE="$tmp/cache"
  mkdir -p "$CACHE"
  cp -a "$root/." "$CACHE/"
  local lb="lean-build-aeneas-$(uname -m)-unknown-linux-gnu.tar.gz"
  if curl -fsSL "$base/$lb" -o "$tmp/$lb"; then
    mkdir -p "$CACHE/backends/lean/.lake/build"
    tar -xzf "$tmp/$lb" -C "$CACHE/backends/lean/.lake/build"
  fi
}

if [ ! -x "$DEPS/bin/aeneas" ] || [ ! -f "$DEPS/aeneas/lakefile.lean" ]; then
  if [ ! -x "$CACHE/aeneas" ]; then
    echo "setup-aeneas: $CACHE missing, downloading $AENEAS_TAG" >&2
    fetch_release
  fi
  rm -rf "$DEPS/bin" "$DEPS/aeneas.tmp"
  mkdir -p "$DEPS/bin"
  for b in charon charon-driver aeneas; do
    cp -a --reflink=auto "$CACHE/$b" "$DEPS/bin/$b"
  done
  cp "$CACHE/rust-toolchain" "$DEPS/rust-toolchain"
  cp -a --reflink=auto "$CACHE/backends/lean" "$DEPS/aeneas.tmp"
  rm -rf "$DEPS/aeneas"
  mv "$DEPS/aeneas.tmp" "$DEPS/aeneas"
fi

cd "$HERE"
if [ ! -d .lake/packages/mathlib ]; then
  # Materialise the dependency tree pinned in lake-manifest.json (Aeneas' Mathlib pin).
  lake update aeneas >/dev/null 2>&1 || lake update
fi
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
echo "setup-aeneas: OK ($AENEAS_TAG)"
