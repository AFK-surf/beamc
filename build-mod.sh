# usage: bash build-mod.sh <Module.Name> ; builds module + deps in this mirror
set -u
. ~/beamc-cache/tools/env.sh
C=$(ls -td ~/beamc-cache/hot/*/proofs | grep -v '\.tmp/' | head -1)
cd proofs
if [ ! -d .deps/aeneas ]; then cp -c -R "$C/.lake" . 2>/dev/null || cp -R "$C/.lake" .; [ -d "$C/.deps" ] && { cp -c -R "$C/.deps" . 2>/dev/null || cp -R "$C/.deps" .; }; fi
cp lake-manifest.json ../orig-manifest.json
cp "$C/remote-manifest.json" lake-manifest.json
bash ~/beamc-cache/bin/beamc-gate.sh light --who B3 --what "rule9 module $1" -- timeout 2400 lake build "$@" > ../build.log 2>&1; rc=$?
cp ../orig-manifest.json lake-manifest.json
echo "rc $rc"; grep -v '^trace' ../build.log | grep -B2 -A8 "error" | cut -c1-200 | head -60; tail -2 ../build.log
exit $rc
