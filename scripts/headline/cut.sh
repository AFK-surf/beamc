#!/usr/bin/env bash
# The headline's readings b1, b2, 1-mod and prog of the CUT build (`beamc --certified --cut-switch`),
# with the definitions and denominators of the strict line. Never added to it: a build runs one
# checker, and each accepts functions the other refuses.
#
# usage: cut.sh <out-dir> <beamc> <libbeamrt.a> <otp-root> <beamc sha> <hello88 .beam>...
#   run by run.sh, once <out-dir> holds the strict measurement (functions.tsv, proved.json,
#   provenance.json are read from it)
# out:   <out-dir>/headline-cut.json and <out-dir>/summary-cut.txt (combine_cut.py), inputs in <out-dir>/cut
# exit:  0 measured. Non-zero: `cut not measured: <reason>` on stderr, and neither file is left.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out=$1 beamc=$2 rt=$3 OTP=$4 sha=$5
shift 5
stage="setup"
trap 'rc=$?; rm -f "$out"/headline-cut.json "$out"/summary-cut.txt; echo "cut not measured: $stage failed (exit $rc)" >&2; exit 1' ERR
rm -rf "$out/cut"
rm -f "$out"/headline-cut.json "$out"/summary-cut.txt
mkdir -p "$out/cut"
cd "$root"

stage="b2 (b2-census, B2_CUT_SWITCH=1)"
B2_CUT_SWITCH=1 cargo run --release -q -p beamc-bench --bin b2-census -- "$@" > "$out/cut/b2.tsv"
stage="b1 (b1.py)"
python3 "$here/b1.py" --cut-switch "$beamc" "$rt" "$OTP" "$out/cut" "$sha" "$@"
stage="programs (programs.py)"
python3 "$here/programs.py" --cut-switch "$beamc" "$rt" "$OTP" "$out/cut/programs.json"
stage="1-mod (truth.py)"
python3 "$here/truth.py" --cut-switch "$beamc" "$OTP" "$out/functions.tsv" "$out/cut/truth.json"
stage="combine (combine_cut.py)"
python3 "$here/combine_cut.py" "$out/cut/b2.tsv" "$out/cut/b1.json" "$out/cut/programs.json" "$out/cut/truth.json" \
  "$out/proved.json" "$out/provenance.json" "$out/cut/summary.txt" > "$out/cut/headline.json"
mv "$out/cut/headline.json" "$out/headline-cut.json"
mv "$out/cut/summary.txt" "$out/summary-cut.txt"
cat "$out/summary-cut.txt"
