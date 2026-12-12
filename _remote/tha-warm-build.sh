#!/bin/bash
# R14 warm mirror: clone .lake/.deps from ~/beamc-cache/proofs (APFS clonefile), then light gate build.
set -uo pipefail
R=$(cd "$(dirname "$0")/.." && pwd)
C=$HOME/beamc-cache/proofs
export PATH=$HOME/.k2lean/lean-4.36.0-darwin_aarch64/bin:$PATH
cd $R/proofs
[ -d .lake/packages ] || { rm -rf .lake; cp -c -R $C/.lake .lake; }
[ -d .deps/aeneas ] || { mkdir -p .deps; cp -c -R $C/.deps/aeneas .deps/aeneas; }
cp $C/remote-manifest.json lake-manifest.json
echo "warm-ok cache=$(cat $C/COMMIT 2>/dev/null)"
start=$(date +%s)
bash "$HOME/beamc-cache/bin/beamc-gate.sh" light --prio 2 --who G4-bsmatch --what "bs_match PendingPieces draft" -- lake build "$@" > $R/_remote/build.log 2>&1
code=$?
echo "lake exit $code elapsed $(( $(date +%s) - start ))s"
grep -c '^error: [A-Za-z]' $R/_remote/build.log
tail -4 $R/_remote/build.log
exit 0
