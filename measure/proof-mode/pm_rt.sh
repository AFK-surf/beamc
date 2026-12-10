#!/bin/bash
set -x
export PATH=$HOME/.cargo/bin:$PATH
nproc; uptime
mkdir -p pm_out
cargo build --release -p beamc-driver -p beamrt > pm_out/build_rt.log 2>&1 || { tail -30 pm_out/build_rt.log; exit 1; }
PM_PAIRS=7 python3 pm_rt.py 2>&1 | tee pm_out/rt.log
rm -f pm_out/*_normal pm_out/*_proof
