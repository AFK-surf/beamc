#!/bin/bash
# usage: mfb.sh <module>...  light build against tha hot cache
. ~/beamc-cache/tools/env.sh
cd proofs
C=$HOME/beamc-cache/hot/${CACHE:-cdc4d2ca27ee0a6a5ea56050bc33c8c9b054ecc9}/proofs
if [ ! -f .lake/cache-$(basename $(dirname $C)) ]; then rm -rf .lake .deps; cp -c -R $C/.lake $C/.deps . ; touch .lake/cache-$(basename $(dirname $C)); fi
cp $C/remote-manifest.json lake-manifest.json
bash ~/beamc-cache/bin/beamc-gate.sh light --prio 2 --who frontb --what "make-fun-link" -- lake build "$@" > ../mfb.log 2>&1
rc=$?
git checkout lake-manifest.json 2>/dev/null
grep -n "^error\|✖" ../mfb.log | head -20
for l in $(grep -n "^error" ../mfb.log | head -4 | cut -d: -f1); do echo "=== $l"; sed -n "${l},$((l+25))p" ../mfb.log | cut -c1-220; done
tail -3 ../mfb.log; echo rc=$rc; exit $rc
