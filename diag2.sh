#!/bin/bash
set -u
export PATH=$HOME/.cargo/bin:$PATH
command -v cargo >/dev/null || { curl -sSf https://sh.rustup.rs | sh -s -- -y -q --profile minimal >/dev/null 2>&1; }
mkdir -p out
cargo build --release -p beamc-bench --bin verify-sym > out/build.log 2>&1 || { echo build failed; grep -E "^error" -A12 out/build.log | head -60; exit 1; }
[ -d /tmp/otp ] || { mkdir -p /tmp/otp && curl -sSfL https://builds.hex.pm/builds/otp/ubuntu-22.04/OTP-29.1.2.tar.gz | tar -xz -C /tmp/otp --strip-components=1; }
ls /tmp/otp/lib/*/ebin/*.beam > out/beams.txt
rm -f out/d2.tsv
CERTIFIED=1 SYM_MASK=1 SYM_VERDICTS=$PWD/out/d2.tsv target/release/verify-sym --threads $(nproc) $(cat out/beams.txt) > out/d2.log 2>&1
grep -E "^== |cost:|covered non" out/d2.log | head -20
awk -F"\t" '$1=="x86_64-linux" && $4 ~ /ABI location/' out/d2.tsv | cut -c1-1500 | grep yeccpars2_755 | head -2; awk -F"\t" '$1=="x86_64-linux" && $4 ~ /machine call without/' out/d2.tsv | head -5 | cut -c1-600 # --random-source=out/beams.txt
gzip -kf out/d2.tsv
