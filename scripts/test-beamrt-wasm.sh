#!/usr/bin/env bash
# Run with no arguments for the full fixture, or with 1–6 for one scenario.
# --release --no-build reuses the `runtime` profile's Wasm archives (`release` with
# `panic = "abort"`).
set -euo pipefail
cd "$(dirname "$0")/.."

target_dir="${CARGO_TARGET_DIR:-target}"
mkdir -p "$target_dir"
target_dir="$(cd "$target_dir" && pwd)"
export CARGO_TARGET_DIR="$target_dir"
fixture_dir="$PWD/crates/beamrt/tests/wasm"
out="$target_dir/beamrt-wasm-fixture"
mkdir -p "$out"

rust_root="$(rustc --print sysroot)"
rust_host="$(rustc -vV | sed -n 's/^host: //p')"
wasm_ld="${WASM_LD:-$rust_root/lib/rustlib/$rust_host/bin/gcc-ld/wasm-ld}"
wasi_lib="$rust_root/lib/rustlib/wasm32-wasip1/lib/self-contained"
wasm_clang="${WASM_CLANG:-clang}"
if [ -z "${WASM_CLANG:-}" ] &&
    ! clang --print-targets 2>/dev/null | grep -q 'wasm32' &&
    [ -x /opt/homebrew/opt/llvm@22/bin/clang ]; then
    wasm_clang=/opt/homebrew/opt/llvm@22/bin/clang
fi

profile=debug
cargo_profile=dev
runtime_profile=dev
runtime_dir=debug
rustc_lto=off
objects_only=0
no_build=0
while [ $# -gt 0 ]; do
    case "$1" in
        --release)
            shift
            profile=release
            cargo_profile=release
            runtime_profile=runtime
            runtime_dir=runtime
            case "${CARGO_PROFILE_RELEASE_LTO:-thin}" in
                off|false|OFF|FALSE) rustc_lto=off ;;
                *) rustc_lto=thin ;;
            esac
            ;;
        --objects-only)
            shift
            objects_only=1
            ;;
        --no-build)
            shift
            no_build=1
            ;;
        *)
            break
            ;;
    esac
done

if [ "$no_build" -eq 0 ]; then
    cargo build --profile "$cargo_profile" -p beamc-core -p beamc-wasm-abi
fi
rustc --edition=2021 -C "lto=$rustc_lto" \
    -L "dependency=$target_dir/$profile/deps" \
    --extern "beamc_core=$target_dir/$profile/libbeamc_core.rlib" \
    --extern "beamc_wasm_abi=$target_dir/$profile/libbeamc_wasm_abi.rlib" \
    "$fixture_dir/abi_header.rs" -o "$out/abi_header"
"$out/abi_header" "$out/fixture_abi.mjs" > "$out/fixture_abi.h"

for target in wasm32-wasip1 wasm32-unknown-unknown; do
    "$wasm_clang" --target="$target" -mtail-call -O2 \
        -Wall -Wextra -Werror -fno-strict-aliasing -I "$out" \
        -c "$fixture_dir/fixture.c" -o "$out/$target.fixture.o"
    "$wasm_clang" --target="$target" -mtail-call -I "$out" \
        -c "$fixture_dir/xret.S" -o "$out/$target.xret.o"
done
if [ "$objects_only" -eq 1 ]; then
    exit 0
fi

if [ "$no_build" -eq 0 ]; then
    cargo build --profile "$runtime_profile" -p beamrt-static --target wasm32-wasip1
    cargo build --profile "$runtime_profile" -p beamrt-static --target wasm32-unknown-unknown
fi

# Echo the complete invocation as reproducing the link is part of this test.
(
    set -x
    "$wasm_ld" --fatal-warnings --gc-sections --strip-debug --entry=_start --export-memory \
        --export=fixture_failure_line --export=fixture_phase \
        -o "$out/wasip1-command.wasm" "$wasi_lib/crt1-command.o" \
        "$out/wasm32-wasip1.fixture.o" "$out/wasm32-wasip1.xret.o" \
        "$target_dir/wasm32-wasip1/$runtime_dir/libbeamrt.a" "$wasi_lib/libc.a" "$wasi_lib/libunwind.a"

    "$wasm_ld" --fatal-warnings --gc-sections --strip-debug --no-entry --export-memory \
        --export=beamrt_wasm_init --export=beamrt_wasm_step --export=beamrt_wasm_alloc \
        --export=beamrt_wasm_free --export=beamrt_wasm_deliver --export=beamrt_wasm_exit_code \
        --export=beamrt_wasm_set_stress --export=beamrt_wasm_abi_version \
        --export=beamrt_wasm_port_exit --export=beamrt_wasm_setenv --export=beamrt_wasm_fatal \
        --export=fixture_select --export=fixture_phase \
        --export=fixture_failure_line --export=fixture_tail_calls --export=fixture_deep_links \
        --export=fixture_owner --export=fixture_name --export=fixture_port \
        -o "$out/unknown-reactor.wasm" "$out/wasm32-unknown-unknown.fixture.o" \
        "$out/wasm32-unknown-unknown.xret.o" "$target_dir/wasm32-unknown-unknown/$runtime_dir/libbeamrt.a"
)
node --no-warnings "$fixture_dir/run.mjs" "$out" "$@"
