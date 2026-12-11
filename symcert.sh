#!/bin/bash
# P1 spike: symbolic co-execution checker vs linear checker, certified mode, OTP-29.1.2.
set -u
export PATH=$HOME/.cargo/bin:$PATH
command -v cargo >/dev/null || { curl -sSf https://sh.rustup.rs | sh -s -- -y -q --profile minimal >/dev/null 2>&1; export PATH=$HOME/.cargo/bin:$PATH; }
mkdir -p out
nproc
cargo build --release -p beamc-bench --bin verify-sym --bin verify-selection > out/build.log 2>&1 || { echo build failed; grep -E "^error" -A12 out/build.log | head -80; exit 1; }
if [ ! -d /tmp/otp ]; then mkdir -p /tmp/otp && curl -sSfL https://builds.hex.pm/builds/otp/ubuntu-22.04/OTP-29.1.2.tar.gz | tar -xz -C /tmp/otp --strip-components=1; fi
ls /tmp/otp/lib/*/ebin/*.beam > out/beams.txt; wc -l < out/beams.txt
TIMEFORMAT='%R s'
{ time CERTIFIED=1 SYM_MASK=1 SYM_VERDICTS=$PWD/out/sym-cert.tsv target/release/verify-sym --threads $(nproc) $(cat out/beams.txt) > out/sym-cert.log 2>&1; echo "sym rc $?"; } 2>&1
grep -E "^== |cost:|covered|uncovered by first|MISMATCH" out/sym-cert.log | cut -c1-400 | head -60
{ time CERTIFIED=1 ALL_REASONS=1 target/release/verify-selection --threads $(nproc) $(cat out/beams.txt) > out/allr-cert.tsv 2> out/allr-cert.err; echo "lin rc $?"; } 2>&1
wc -l out/sym-cert.tsv out/allr-cert.tsv
gzip -kf out/sym-cert.tsv out/allr-cert.tsv; gzip -kf out/sym-cert.log
