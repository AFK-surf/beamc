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
# installs only the binaries: it never touches `.deps/aeneas` or the Lean dependencies.
set -euo pipefail
TOOLS_ONLY=0
[ "${1:-}" = --tools-only ] && TOOLS_ONLY=1

AENEAS_TAG="nightly-2026.11.30-b434e6e"
AENEAS_REV="b434e6e"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DEPS="$HERE/.deps"
# Per platform: the release asset, the target triple of its `lean-build-aeneas-*` asset, and
# the sha256 of both (from the release API: `gh api repos/AeneasVerif/aeneas/releases/tags/<tag>
# --jq '.assets[] | "\(.name) \(.digest)"'`). Bumping AENEAS_TAG means updating all of these,
# including the macOS triple (the darwin version the release was built on: darwin24.6.0 for this tag).
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) ASSET=aeneas-linux-x86_64 LEAN_BUILD="x86_64-unknown-linux-gnu"
    SHA_ASSET=c53d0b3d90d6fc5b87aebbdb02c3bb1b62827eda8d40f9dbee0c9745e7cea0d9
    SHA_LEAN=29574647f8e571221757af29d25de30b1e5bfcbe6a87d2fbb803714cbbda6a1a ;;
  Linux-aarch64) ASSET=aeneas-linux-aarch64 LEAN_BUILD="aarch64-unknown-linux-gnu"
    SHA_ASSET=118d1efc3673f7c4c25959b2c091fd582b56e473f3a4460c9eb5857fc0d4bdce
    SHA_LEAN=52266b612f9f01ecd8ee8212039d67aac0f85fd0cecee833ee9a56236ef1be11 ;;
  Darwin-arm64) ASSET=aeneas-macos-aarch64 LEAN_BUILD="arm64-apple-darwin24.6.0"
    SHA_ASSET=cc55390e140b2a48e7fe9a219fce01bce1e4b6edfe1d25e5fa06b4956176747a
    SHA_LEAN=b30ba6b482c0ae66ed0f48b71745eb0d1a4158d92291b05f7f34036754052947 ;;
  *) echo "setup-aeneas: no Aeneas release asset for $(uname -s) $(uname -m)" >&2; exit 1 ;;
esac
CACHE="${AENEAS_CACHE:-$HOME/.cache/shelf/aeneas-2026.11.30-$AENEAS_REV}"
# Copy-on-write where the filesystem has it: GNU cp reflinks, macOS cp clones with -c.
# (Chosen by OS, not by probing `cp --help | grep -q`: under pipefail grep's early exit can make
# that pipeline fail with SIGPIPE and pick the macOS flags on Linux.)
case "$(uname -s)" in Darwin) COPY=(cp -c -R -p) ;; *) COPY=(cp -a --reflink=auto) ;; esac
export PATH="$HOME/.elan/bin:$PATH"

mkdir -p "$DEPS"

sha256_of() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
check_sha() { # check_sha <file> <expected>
  local got; got="$(sha256_of "$1")"
  if [ "$got" != "$2" ]; then
    echo "setup-aeneas: $(basename "$1"): sha256 $got, expected $2 (release asset changed?)" >&2
    exit 1
  fi
}

fetch_release() {
  # Release asset layout: aeneas-<os>-<arch>.tar.gz with charon, charon-driver, aeneas,
  # backends/lean (and libs/ on macOS); lean-build-aeneas-*.tar.gz holds `.lake/build` of
  # backends/lean.
  local tmp
  tmp="$(mktemp -d)"
  local base="https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_TAG"
  curl -fsSL "$base/$ASSET.tar.gz" -o "$tmp/aeneas.tar.gz"
  check_sha "$tmp/aeneas.tar.gz" "$SHA_ASSET"
  mkdir -p "$tmp/x"
  tar -xzf "$tmp/aeneas.tar.gz" -C "$tmp/x"
  local root
  root="$(dirname "$(find "$tmp/x" -name aeneas -type f -perm -u+x | head -n1)")"
  CACHE="$tmp/cache"
  mkdir -p "$CACHE"
  cp -a "$root/." "$CACHE/"
  local lb="lean-build-aeneas-$LEAN_BUILD.tar.gz"
  if curl -fsSL "$base/$lb" -o "$tmp/$lb"; then
    check_sha "$tmp/$lb" "$SHA_LEAN"
    mkdir -p "$CACHE/backends/lean/.lake/build"
    tar -xzf "$tmp/$lb" -C "$CACHE/backends/lean/.lake/build"
  fi
}

# `.deps/bin/TAG` records which release (and asset) the binaries come from, `.deps/aeneas.TAG`
# which one the Lean library comes from: a different one, or an install from before the stamp
# (e.g. a macOS one without `libs/`), is replaced. The two are installed apart so `--tools-only`
# never replaces the Lean library: a new copy of it carries other Lake traces, and every module of
# a tree built on the old one would then rebuild (a gate runner lost a train's whole proved.py
# budget to that rebuild after an `extract.sh` check installed the binaries).
STAMP="$AENEAS_TAG $ASSET"
# An install from before the split: `bin/TAG` stamped both. Its stamp is copied before any binary
# is replaced (a `--tools-only` run for a new release rewrites `bin/TAG`).
if [ ! -f "$DEPS/aeneas.TAG" ] && [ -f "$DEPS/aeneas/lakefile.lean" ] && [ -f "$DEPS/bin/TAG" ]; then
  cp "$DEPS/bin/TAG" "$DEPS/aeneas.TAG"
fi
LIB_STAMP="$(cat "$DEPS/aeneas.TAG" 2>/dev/null || true)"
NEED_BIN=0 NEED_LIB=0
if [ ! -x "$DEPS/bin/aeneas" ] || [ "$(cat "$DEPS/bin/TAG" 2>/dev/null)" != "$STAMP" ]; then NEED_BIN=1; fi
if [ "$TOOLS_ONLY" -eq 0 ] && { [ ! -f "$DEPS/aeneas/lakefile.lean" ] || [ "$LIB_STAMP" != "$STAMP" ]; }; then
  NEED_LIB=1
fi
if [ $((NEED_BIN + NEED_LIB)) -gt 0 ] && [ ! -x "$CACHE/aeneas" ]; then
  echo "setup-aeneas: $CACHE missing, downloading $AENEAS_TAG" >&2
  fetch_release
fi
if [ "$NEED_BIN" -eq 1 ]; then
  rm -rf "$DEPS/bin"
  mkdir -p "$DEPS/bin"
  for b in charon charon-driver aeneas; do
    "${COPY[@]}" "$CACHE/$b" "$DEPS/bin/$b"
  done
  if [ -d "$CACHE/libs" ]; then "${COPY[@]}" "$CACHE/libs" "$DEPS/bin/libs"; fi
  cp "$CACHE/rust-toolchain" "$DEPS/rust-toolchain"
  echo "$STAMP" > "$DEPS/bin/TAG"
fi
if [ "$NEED_LIB" -eq 1 ]; then
  rm -rf "$DEPS/aeneas.tmp"
  "${COPY[@]}" "$CACHE/backends/lean" "$DEPS/aeneas.tmp"
  rm -rf "$DEPS/aeneas"
  mv "$DEPS/aeneas.tmp" "$DEPS/aeneas"
  echo "$STAMP" > "$DEPS/aeneas.TAG"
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
