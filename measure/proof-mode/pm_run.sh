#!/bin/bash
# Proof-mode measurement driver (never commit).
set -x
export PATH=$HOME/.cargo/bin:$PATH
command -v cargo || (curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.100.1)
nproc; uptime; rustc -V; cc --version | head -1; python3 -V
mkdir -p pm_out
{ time cargo build --release -p beamc-driver -p beamrt ; } > pm_out/build.log 2>&1 || { tail -50 pm_out/build.log; exit 1; }
ls -la target/release/beamc target/release/libbeamrt.a
uptime
PM_PAIRS=5 python3 pm_bench.py 2>&1 | tee pm_out/bench.log
uptime
rm -f pm_out/*_normal pm_out/*_proof pm_out/fasta_*.txt
cargo test --release -p beamc-driver --test proof_mode_probe -- --nocapture > pm_out/probe.log 2>&1; echo probe exit $?; grep -E "inlined|test result|panicked" pm_out/probe.log
rm -f pm_out/*_normal pm_out/*_proof pm_out/fasta_*.txt
