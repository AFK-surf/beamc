#!/bin/bash
# Runs `crates/beamrt/src/carrier.rs`'s tests under Miri, in a scratch crate that includes the
# file as it is (the runtime crate itself does not build under Miri). Needs a nightly toolchain
# with the `miri` component. Not run by CI: a manual gate, to run again whenever carrier.rs changes.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/src"
cat > "$work/Cargo.toml" <<TOML
[package]
name = "carrier-miri"
version = "0.0.0"
edition = "2021"
[workspace]
TOML
cat > "$work/src/lib.rs" <<RS
#[allow(dead_code)]
#[path = "$root/crates/beamrt/src/carrier.rs"]
mod carrier;
RS
cd "$work"
MIRIFLAGS="${MIRIFLAGS:--Zmiri-disable-isolation}" cargo +nightly miri test "$@"
