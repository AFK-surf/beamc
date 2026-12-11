#!/bin/bash
set -u
export PATH=$HOME/.cargo/bin:$PATH
command -v cargo >/dev/null || { curl -sSf https://sh.rustup.rs | sh -s -- -y -q --profile minimal >/dev/null 2>&1; }
mkdir -p out
cargo build --release -p beamc-bench --bin verify-sym > out/build.log 2>&1 || { echo build failed; grep -E "^error" -A12 out/build.log | head -60; exit 1; }
[ -d /tmp/otp ] || { mkdir -p /tmp/otp && curl -sSfL https://builds.hex.pm/builds/otp/ubuntu-22.04/OTP-29.1.2.tar.gz | tar -xz -C /tmp/otp --strip-components=1; }
ls /tmp/otp/lib/*/ebin/*.beam > out/beams.txt
CERTIFIED=1 GC_MUT=1 target/release/verify-sym --threads $(nproc) $(cat out/beams.txt) > out/gcmut.log 2>&1
grep -E "^== |cost:|covered non|GC mutants|GC-ACCEPTED" out/gcmut.log | head -40
grep -A14 "GC-ACCEPTED" out/gcmut.log | head -120
