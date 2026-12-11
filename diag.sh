#!/bin/bash
set -u
export PATH=$HOME/.cargo/bin:$PATH
mkdir -p out
cargo build --release -p beamc-bench --bin verify-sym > out/build.log 2>&1 || { echo build failed; grep -E "^error" -A12 out/build.log | head -60; exit 1; }
[ -d /tmp/otp ] || { mkdir -p /tmp/otp && curl -sSfL https://builds.hex.pm/builds/otp/ubuntu-22.04/OTP-29.1.2.tar.gz | tar -xz -C /tmp/otp --strip-components=1; }
ls /tmp/otp/lib/*/ebin/*.beam > out/beams.txt
CERTIFIED=1 DUMP_FN="$1" target/release/verify-sym --threads 4 $(cat out/beams.txt) 2>&1 | grep -E "^### DUMP|undecided|^verify_selection" | cut -c1-1500 | head -40
