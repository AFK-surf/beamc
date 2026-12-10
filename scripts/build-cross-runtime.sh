#!/usr/bin/env bash
# Build target-qualified libbeamrt.a archives for beamc.
set -euo pipefail
cd "$(dirname "$0")/.."

if [ "$#" -eq 0 ]; then
    set -- linux-x86_64 linux-aarch64 macos-aarch64 openbsd-x86_64 openbsd-aarch64
fi

target_dir=${CARGO_TARGET_DIR:-target}
for target do
    case "$target" in
        linux-x86_64|linux-aarch64)
            triple="${target#*-}-unknown-linux-gnu"
            std=()
            ;;
        macos-aarch64)
            triple=aarch64-apple-darwin
            std=()
            ;;
        openbsd-x86_64|openbsd-aarch64)
            triple="${target#*-}-unknown-openbsd"
            std=(-Z build-std=std,panic_abort)
            ;;
        *)
            printf 'Unknown target %s. Expected linux-x86_64, linux-aarch64, macos-aarch64, openbsd-x86_64 or openbsd-aarch64.\n' "$target" >&2
            exit 2
            ;;
    esac
    if [ "${#std[@]}" -ne 0 ]; then
        if [ ! -f "$(rustc --print sysroot)/lib/rustlib/src/rust/library/Cargo.toml" ]; then
            printf 'Install rust-src in the selected Rust toolchain before building %s.\n' "$target" >&2
            exit 1
        fi
        RUSTC_BOOTSTRAP=${RUSTC_BOOTSTRAP:-1} CARGO_PROFILE_RELEASE_PANIC=abort \
            cargo build --locked --release --lib -p beamrt-static --target "$triple" "${std[@]}"
    else
        cargo build --locked --release --lib -p beamrt-static --target "$triple"
    fi
    printf '%s %s/%s/release/libbeamrt.a\n' "$target" "$target_dir" "$triple"
done
