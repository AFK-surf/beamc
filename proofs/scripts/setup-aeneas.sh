#!/usr/bin/env bash
# Idempotently provide the Aeneas toolchain + Lean library used by `proofs/`.
#
#   proofs/.deps/aeneas      Aeneas Lean backend (sources + prebuilt .olean), reflink-copied
#                            from the local cache, else fetched from the GitHub release.
#   proofs/.deps/bin         `charon`, `charon-driver`, `aeneas` binaries (on macOS also `libs/`,
#                            the dylibs the release's `aeneas` loads from beside itself).
#
# Linux x86-64 and macOS arm64 use the release assets of the same tag; their extractions are
# byte-identical (checked on the tha machines, no Xcode command line tools needed: Charon only
# runs rustc to MIR, nothing is linked).
#   proofs/.lake/packages    Mathlib & co. (from `lake-manifest.json`) + Mathlib .olean cache.
#
# Re-running is a no-op once everything is in place. `--tools-only` (what `extract.sh` needs)
# stops before the Lean dependencies.
set -euo pipefail
TOOLS_ONLY=0
[ "${1:-}" = --tools-only ] && TOOLS_ONLY=1

AENEAS_TAG="nightly-2026.11.30-b434e6e"
AENEAS_REV="b434e6e"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DEPS="$HERE/.deps"
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) ASSET=aeneas-linux-x86_64 LEAN_BUILD="x86_64-unknown-linux-gnu" ;;
  Linux-aarch64) ASSET=aeneas-linux-aarch64 LEAN_BUILD="aarch64-unknown-linux-gnu" ;;
  Darwin-arm64) ASSET=aeneas-macos-aarch64 LEAN_BUILD="arm64-apple-darwin24.6.0" ;;
  *) echo "setup-aeneas: no Aeneas release asset for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac
CACHE="${AENEAS_CACHE:-$HOME/.cache/shelf/aeneas-2026.11.30-$AENEAS_REV}"
# Copy-on-write where the filesystem has it: GNU cp reflinks, macOS cp clones with -c.
if cp --help 2>&1 | grep -q -- --reflink; then COPY=(cp -a --reflink=auto); else COPY=(cp -c -R -p); fi
export PATH="$HOME/.elan/bin:$PATH"

mkdir -p "$DEPS"

fetch_release() {
  # Release asset layout: aeneas-<os>-<arch>.tar.gz with charon, charon-driver, aeneas,
  # backends/lean (and libs/ on macOS); lean-build-aeneas-*.tar.gz holds `.lake/build` of
  # backends/lean.
  local tmp
  tmp="$(mktemp -d)"
  local base="https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG"
  curl -fsSL "$base/$ASSET.tar.gz" -o "$tmp/aeneas.tar.gz"
  mkdir -p "$tmp/x"
  tar -xzf "$tmp/aeneas.tar.gz" -C "$tmp/x"
  local root
  root="$(dirname "$(find "$tmp/x" -name aeneas -type f -perm -u+x | head -n1)")"
  CACHE="$tmp/cache"
  mkdir -p "$CACHE"
  cp -a "$root/." "$CACHE/"
  local lb="lean-build-aeneas-$LEAN_BUILD.tar.gz"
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
    "${COPY[@]}" "$CACHE/$b" "$DEPS/bin/$b"
  done
  if [ -d "$CACHE/libs" ]; then "${COPY[@]}" "$CACHE/libs" "$DEPS/bin/libs"; fi
  cp "$CACHE/rust-toolchain" "$DEPS/rust-toolchain"
  "${COPY[@]}" "$CACHE/backends/lean" "$DEPS/aeneas.tmp"
  rm -rf "$DEPS/aeneas"
  mv "$DEPS/aeneas.tmp" "$DEPS/aeneas"
fi

if [ "$TOOLS_ONLY" -eq 1 ]; then
  echo "setup-aeneas: tools OK ($AENEAS_TAG, $ASSET)"
  exit 0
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
