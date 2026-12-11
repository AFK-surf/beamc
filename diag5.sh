#!/bin/bash
set -u
bash diag2.sh 2>&1 | head -8
cp out/d2.tsv.gz out/d2-head.tsv.gz
git apply exp/pure_def.patch || { echo patch failed; exit 1; }
cargo build --release -p beamc-bench --bin verify-sym > out/build2.log 2>&1 || { echo build2 failed; grep -E "^error" -A12 out/build2.log | head -40; git apply -R exp/pure_def.patch; exit 1; }
B=$(grep megaco_text_parser_v2.beam out/beams.txt)
CERTIFIED=1 SYM_MASK=1 SYM_VERDICTS=$PWD/out/d5.tsv target/release/verify-sym --threads 2 $B 2>&1 | grep -E "^== |cost" | head -4
awk -F"\t" '$1=="x86_64-linux" && $4 ~ /mismatch/' out/d5.tsv | cut -c1-1800 | head -3
git apply -R exp/pure_def.patch
