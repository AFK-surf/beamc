#!/usr/bin/env bash
# Run in the checkout being built. Only reuse from the other arm of this PR.
set -euo pipefail
arm=$1
other=$2
bins="$RUNNER_TEMP/bench-bins"
out="$bins/$arm"
mkdir -p "$out"

# Both profiles depend on core and wasm-abi. A missing ref or failed diff
# must result in a build, even if a partial restore left files in $out.
unchanged() {
    [[ -n "$other" ]] && git diff --quiet --no-ext-diff "$other" HEAD -- \
        Cargo.toml Cargo.lock ':(glob)rust-toolchain*' .cargo \
        crates/beamc-core crates/beamc-wasm-abi \
        ':(exclude)crates/beamc-core/tests' ':(exclude)crates/beamc-wasm-abi/tests' ':(exclude)crates/**/tests.rs' "$@"
}

case "$arm" in
    head) from="$bins/base" ;;
    base) from="$bins/head" ;;
    *) exit 2 ;;
esac

driver=1
runtime=1
# driver/build.rs embeds the exact Git tag. Rebuild on tagged revisions.
if [[ -s "$from/beamc" ]] && unchanged crates/beamc-driver crates/beamc-oracle \
    crates/beamc-wasm ':(exclude)crates/beamc-oracle/tests' &&
    tags=$(git tag --points-at HEAD --points-at "$other") && [[ -z "$tags" ]]; then
    cp "$from/beamc" "$out/beamc"
    chmod +x "$out/beamc"
    driver=0
    echo "Reused beamc from $other"
fi
if [[ -s "$from/libbeamrt.a" ]] && unchanged crates/beamrt crates/beamrt-static \
    ':(exclude)crates/beamrt/tests'; then
    cp "$from/libbeamrt.a" "$out/libbeamrt.a"
    runtime=0
    echo "Reused libbeamrt.a from $other"
fi

# Old bases used beamrt directly and/or the release profile.
package=beamrt-static
profile=runtime
target="$GITHUB_WORKSPACE/target"
rt_target="$GITHUB_WORKSPACE/target-runtime"
if [[ "$arm" == base ]]; then
    [[ -d crates/beamrt-static ]] || package=beamrt
    if ! grep -q '^\[profile\.runtime\]' Cargo.toml; then
        profile=release
        rt_target="$target"
    fi
fi

build_driver() {
    CARGO_TARGET_DIR="$target" cargo build --locked --release -p beamc-driver
    cp "$target/release/beamc" "$out/beamc"
}

build_runtime() {
    CARGO_TARGET_DIR="$rt_target" cargo build --locked --profile "$profile" -p "$package"
    cp "$rt_target/$profile/libbeamrt.a" "$out/libbeamrt.a"
}

if (( driver && runtime )) && [[ "$profile" == runtime ]]; then
    log="$RUNNER_TEMP/build-$arm"
    build_driver >"$log-driver.log" 2>&1 &
    driver_pid=$!
    build_runtime >"$log-runtime.log" 2>&1 &
    runtime_pid=$!
    rc=0
    wait "$driver_pid" || rc=1
    wait "$runtime_pid" || rc=1
    cat "$log-driver.log" "$log-runtime.log"
    exit "$rc"
fi
if (( driver )); then build_driver; fi
if (( runtime )); then build_runtime; fi
