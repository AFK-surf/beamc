#!/bin/bash
# usage: e-build.sh <module>...   light build in this mirror against the hot cache
. ~/beamc-cache/tools/env.sh
cd proofs
C=$HOME/beamc-cache/hot/${CACHE:-a7057ca0c3c9e3b1361056c935018cea9e955f70}/proofs
if [ ! -f .lake/cache-$(basename $(dirname $C)) ]; then rm -rf .lake .deps;  cp -c -R $C/.lake $C/.deps . ; touch .lake/cache-$(basename $(dirname $C)); fi
cp $C/remote-manifest.json lake-manifest.json
mods=""; for m in "$@"; do mods="$mods $m"; done
bash ~/beamc-cache/bin/beamc-gate.sh light --prio 2 --who frontb --what "E x86 kind0" -- lake build $mods > ../ebuild.log 2>&1
rc=$?
git checkout lake-manifest.json 2>/dev/null
awk "/VerifyStepAddr|VerifyX86Kind0/{p=1} p" ../ebuild.log | awk "/^(warning|error|info|trace|✔|✖|⚠)/{keep=(\$1==\"error:\")} keep" | cut -c1-600 | head -150
echo "rc=$rc"
exit $rc
