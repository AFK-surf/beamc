#!/bin/bash
R=$(cd "$(dirname "$0")/.." && pwd)
export PATH=$HOME/.k2lean/lean-4.36.0-darwin_aarch64/bin:$PATH
cd $R/proofs
C=$HOME/beamc-cache/proofs
[ -d .lake/packages ] || { rm -rf .lake; cp -c -R $C/.lake .lake; }
[ -d .deps/aeneas ] || { mkdir -p .deps; cp -c -R $C/.deps/aeneas .deps/aeneas; }
cp $C/remote-manifest.json lake-manifest.json
start=$(date +%s)
bash "$HOME/beamc-cache/bin/beamc-gate.sh" light --prio 2 --who FrontC --what "origin $*" -- lake build "$@" > $R/_remote/leaf.log 2>&1
code=$?
echo "exit $code elapsed $(( $(date +%s) - start ))s errors=$(grep -c '^error' $R/_remote/leaf.log)"
grep -A6 '^error' $R/_remote/leaf.log | cut -c1-220 | head -80
git checkout -q lake-manifest.json
