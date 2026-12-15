# usage (mirror root): bash check-file.sh <file relative to proofs/>   (needs a built .lake from light-keep.sh)
set -u
. ~/beamc-cache/tools/env.sh
C=$(ls -td ~/beamc-cache/hot/*/proofs | grep -v '\.tmp/' | head -1)
cd proofs
cp lake-manifest.json ../orig-manifest.json
cp "$C/remote-manifest.json" lake-manifest.json
bash ~/beamc-cache/bin/beamc-gate.sh light --who B3 --what "rule9 check $1" -- timeout 1500 lake env lean "$1" > ../file.log 2>&1; rc=$?
cp ../orig-manifest.json lake-manifest.json
echo "rc $rc"
grep -v '^trace' ../file.log | awk '/: error/{n=10} n>0{print; n--}' | cut -c1-200 | head -120
grep -c ": error" ../file.log
exit $rc
