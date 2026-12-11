#!/bin/bash
set -u
export PATH=$HOME/.cargo/bin:$PATH
command -v cargo >/dev/null || { curl -sSf https://sh.rustup.rs | sh -s -- -y -q --profile minimal >/dev/null 2>&1; export PATH=$HOME/.cargo/bin:$PATH; }
mkdir -p out/mis
cargo build --release -p beamc-bench --bin verify-sym > out/build2.log 2>&1 || { echo build failed; exit 1; }
if [ ! -d /tmp/otp ]; then mkdir -p /tmp/otp && curl -sSfL https://builds.hex.pm/builds/otp/ubuntu-22.04/OTP-29.1.2.tar.gz | tar -xz -C /tmp/otp --strip-components=1; fi
ls /tmp/otp/lib/*/ebin/*.beam > out/beams.txt
CERTIFIED=1 SYM_MISDUMP=$PWD/out/mis target/release/verify-sym --threads $(nproc) $(cat out/beams.txt) > out/symdump.log 2>&1; echo "cert dump rc $?"
SYM_VERDICTS=$PWD/out/sym-def.tsv target/release/verify-sym --threads $(nproc) $(cat out/beams.txt) > out/sym-def.log 2>&1; echo "def rc $?"
grep -E "^== " out/sym-def.log | cut -c1-250
ls -la out/mis; tar czf out/mis.tgz -C out mis; gzip -kf out/sym-def.tsv
