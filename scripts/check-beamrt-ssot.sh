#!/usr/bin/env bash
# Static SSOT gate for boxed runtime layouts and cross-crate atom names:
# Prevents a second boxed-term header layout, duplicate `BinBlob`, or duplicate
# well-known atom names table from ever sneaking back into the compiler or runtime.
#
# Rules:
# 1. Constructing boxed headers (`abi::make_header`, `term::header(`, `header(abi::HDR_`)
#    is ONLY allowed in the 5 canonical layout modules:
#      term.rs, heap.rs, map.rs, binary.rs, record.rs
# 2. Referencing `abi::HDR_*` subtags is FORBIDDEN in upper/adapter layers
#    (`nif/**`, `dist/**`, `ets/**`, `nif_bridge.rs`) and any file outside the explicit
#    canonical + read-only runtime whitelist.
# 3. `struct BinBlob` is FORBIDDEN (unify on `binary::RcBinary`).
# 4. The well-known atom names table is defined only in `beamc-core/src/abi_names.rs`.
set -euo pipefail

RT_SRC="crates/beamrt/src"
FAIL=0

fail() {
  echo "BEAMRT-SSOT VIOLATION: $1" >&2
  FAIL=1
}

# Strip single-line `//` comments so doc comments explaining the canonical layout don't false-positive.
scan_code() {
  local pattern="$1"
  grep -rnE "$pattern" "$RT_SRC" | grep -vE '^[^:]+:[0-9]+:[[:space:]]*//' || true
}

# 1. Header construction whitelist: ONLY the 5 canonical layout modules.
HEADER_CTOR_WHITELIST='^crates/beamrt/src/(term|heap|map|binary|record)\.rs:'
BAD_CTORS="$(scan_code '(abi::make_header|term::header\(|header\(abi::HDR_)' | grep -vE "$HEADER_CTOR_WHITELIST" || true)"
if [ -n "$BAD_CTORS" ]; then
  echo "$BAD_CTORS" >&2
  fail "Boxed header construction outside canonical layout modules (term/heap/map/binary/record)"
fi

# 2. `abi::HDR_*` subtag whitelist: strictly forbidden in nif/, dist/, ets/, nif_bridge.rs,
#    and any module outside the minimal canonical + read-only runtime core whitelist.
HDR_WHITELIST='^crates/beamrt/src/(term|term/compare|term/hash|heap|gc|map|binary|record|bignum|exports|prim|packet|bif|bif_apps|bif_ext)\.rs:'
BAD_HDRS="$(scan_code 'abi::HDR_[A-Z0-9_]+' | grep -vE "$HDR_WHITELIST" || true)"
if [ -n "$BAD_HDRS" ]; then
  echo "$BAD_HDRS" >&2
  fail "Direct abi::HDR_* access outside canonical/whitelisted modules (use term::boxed_view / canonical helpers)"
fi

# 3. Forbid a second `struct BinBlob` definition (single source of truth is `binary::RcBinary`).
BAD_BLOB="$(scan_code '(^|[^a-zA-Z0-9_])struct[[:space:]]+BinBlob([^a-zA-Z0-9_]|$)' || true)"
if [ -n "$BAD_BLOB" ]; then
  echo "$BAD_BLOB" >&2
  fail "Duplicate 'struct BinBlob' found; reuse binary::RcBinary"
fi

# 4. Permit imports of the atom names table while rejecting another definition.
ATOM_PATTERN='(const|static)[[:space:]]+WELL_KNOWN_(ATOMS|ATOM_NAMES)\b'
BAD_ATOMS="$(grep -rnE "$ATOM_PATTERN" crates/*/src | grep -vE '^[^:]+:[0-9]+:[[:space:]]*//|^crates/beamc-core/src/abi_names\.rs:' || true)"
if [ -n "$BAD_ATOMS" ]; then
  echo "$BAD_ATOMS" >&2
  fail "Duplicate well-known atom names outside crates/beamc-core/src/abi_names.rs"
fi

if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
echo "OK: beamrt obeys boxed-layout SSOT (canonical headers, RcBinary, WELL_KNOWN_ATOM_NAMES)."
