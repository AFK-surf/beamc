#!/bin/bash
set -u
export PATH=$HOME/.cargo/bin:$PATH
cargo build --release -p beamc-bench --bin verify-sym > out/build.log 2>&1 || { echo build failed; grep -E "^error" -A12 out/build.log | head -60; exit 1; }
rm -f out/gr.tsv
CERTIFIED=1 SYM_VERDICTS=$PWD/out/gr.tsv target/release/verify-sym --threads $(nproc) $(cat out/beams.txt) > out/gr.log 2>&1
grep -E "^== " out/gr.log
grep "live GC value" out/gr.tsv > out/gr-live.tsv; wc -l out/gr-live.tsv
