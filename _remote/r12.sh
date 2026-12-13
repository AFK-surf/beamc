#!/bin/bash
set -uo pipefail
R=$(cd "$(dirname "$0")/.." && pwd)
export PATH=$HOME/.k2lean/lean-4.36.0-darwin_aarch64/bin:$PATH
cd $R/proofs
C=$HOME/beamc-cache/proofs
[ -d .lake/packages ] || { rm -rf .lake; cp -c -R $C/.lake .lake; }
[ -d .deps/aeneas ] || { mkdir -p .deps; cp -c -R $C/.deps/aeneas .deps/aeneas; }
cp $C/remote-manifest.json lake-manifest.json
echo "cache commit: $(cat $C/COMMIT 2>/dev/null)"
T=$(tr "\n" " " < $R/_remote/r12-targets.txt)
echo "targets: $(echo $T | wc -w)"
start=$(date +%s)
bash "$HOME/beamc-cache/bin/beamc-gate.sh" light --prio 2 --who FrontC --what "R12 integ-closed" -- bash -c "lake build $T" > $R/_remote/r12.log 2>&1
code=$?
git checkout -q lake-manifest.json 2>/dev/null
echo "exit $code elapsed $(( $(date +%s) - start ))s errors=$(grep -c '^error' $R/_remote/r12.log)"
grep -A4 '^error' $R/_remote/r12.log | head -60
tail -6 $R/_remote/r12.log
