#!/bin/bash
# pvg-office build: one-time setup in the mirror, then lake build the given targets
set -uo pipefail
R=$(cd "$(dirname "$0")/.." && pwd)
cd $R/proofs
export PATH=$HOME/.elan/bin:$PATH
H=/home/monoid/beamc-hot-p2/1f5b131a
if [ ! -f .lake/hot-copied ]; then rm -rf .lake .deps; cp -a --reflink=auto $H/.lake .lake && cp -a --reflink=auto $H/.deps .deps && touch .lake/hot-copied; echo hot-copied; fi
if [ ! -d .deps/aeneas ]; then bash scripts/setup-aeneas.sh > $R/_remote/setup.log 2>&1 || { tail -20 $R/_remote/setup.log; exit 1; }; fi
start=$(date +%s)
LEAN_NUM_THREADS=6 nice -n 10 lake build "$@" > $R/_remote/build.log 2>&1
code=$?
echo "lake exit $code elapsed $(( $(date +%s) - start ))s"
grep -c '^error: [A-Za-z]' $R/_remote/build.log
tail -3 $R/_remote/build.log
