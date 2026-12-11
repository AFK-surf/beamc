#!/usr/bin/env bash
# Headline measurement: how much of OTP 29.1.2's own .beam files the certified build compiles
# (x86-64), and how far its stage checkers get one function at a time.
#
# usage: <beamc checkout>/scripts/headline/run.sh [out-dir]
#   measures the checkout the script sits in (out-dir defaults to <checkout>/target/headline)
# env:   OTP=<OTP install root holding lib/*/ebin/*.beam> (default ~/.cache/shelf/otp-29.1.2/erlang)
#        BEAMC_SHA=<commit> when the checkout is not a git work tree (a synced copy)
#        the theorems must be checked, one of:
#        HEADLINE_PROVED=<proved.json> made by proved.py elsewhere for this same commit (its
#                         `repo_sha`), e.g. by the merge gate, which has the proofs built
#        HEADLINE_PROOFS=1 build the proofs here and check them (proved.py)
#        with neither, or with a file for another commit or one that was not checked, nothing
#        is measured (exit 2): an unchecked theorem is never reported as a 0
# out:   <out-dir>/headline.json   the measurement (see combine.py)
#        <out-dir>/functions.tsv   one row per function: name, index, module, module_info, then one
#                                  verdict per census stage (accept or reject:<class>)
#        <out-dir>/summary.txt     the one-line summary, also the last line on stdout (<= 140 chars)
# exit:  0 measured. Non-zero: not measured, and the last line on stdout and on stderr is
#        `not measured: <reason>`; nothing is left in <out-dir> that could be taken for a number.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out=${1:-$root/target/headline}
OTP=${OTP:-$HOME/.cache/shelf/otp-29.1.2/erlang}
WANT_OTP=29.1.2
WANT_MODULES=1321

stage="setup"
not_measured() {
  echo "not measured: $1" >&2
  echo "not measured: $1"
  rm -f "$out/headline.json" "$out/summary.txt"
  exit "${2:-1}"
}
trap 'not_measured "$stage failed (exit $?)"' ERR

shopt -s nullglob
beams=("$OTP"/lib/*/ebin/*.beam)
[ ${#beams[@]} -gt 0 ] || not_measured "no .beam files under $OTP/lib/*/ebin" 2
otp=$(cat "$OTP"/releases/*/OTP_VERSION 2>/dev/null | head -1 || true)
[ "$otp" = "$WANT_OTP" ] || not_measured "OTP_VERSION is '${otp:-missing}', expected $WANT_OTP" 2
[ ${#beams[@]} -eq $WANT_MODULES ] || not_measured "${#beams[@]} .beam files under $OTP/lib/*/ebin, expected $WANT_MODULES" 2
corpus=$(for b in "${beams[@]}"; do printf '%s  %s\n' "$(sha256sum < "$b" | cut -d' ' -f1)" "${b#"$OTP"/}"; done | sha256sum | cut -d' ' -f1)

[ -n "${HEADLINE_PROVED:-}" ] || [ "${HEADLINE_PROOFS:-}" = 1 ] \
  || not_measured "the theorems are not checked (set HEADLINE_PROVED=<proved.json> or HEADLINE_PROOFS=1)" 2
[ -z "${HEADLINE_PROVED:-}" ] || [ -f "$HEADLINE_PROVED" ] || not_measured "HEADLINE_PROVED=$HEADLINE_PROVED is not a file" 2

cd "$root"
if [ -n "${BEAMC_SHA:-}" ]; then
  sha=$BEAMC_SHA
else
  sha=$(git rev-parse HEAD)
  [ -z "$(git status --porcelain --untracked-files=no | head -1)" ] || sha="$sha-dirty"
fi
mkdir -p "$out"
rm -f "$out"/{headline.json,headline.json.tmp,summary.txt,raw.json,functions.tsv,truth.json,proved.json,provenance.json}

stage="census (headline bin)"
FNS="$out/functions.tsv" cargo run --release -q -p beamc-bench --bin headline -- "${beams[@]}" > "$out/raw.json"
stage="driver build"
cargo build --release -q -p beamc-driver --bin beamc
stage="certified build (truth.py)"
python3 "$here/truth.py" "$root/target/release/beamc" "$OTP" "$out/functions.tsv" "$out/truth.json"
stage="proofs (proved.py)"
if [ -n "${HEADLINE_PROVED:-}" ]; then
  cp "$HEADLINE_PROVED" "$out/proved.json"
else
  BEAMC_SHA="$sha" python3 "$here/proved.py" "$root" "$out/proved.json"
fi
why=$(python3 - "$out/proved.json" "$sha" <<'EOF'
import json, sys
p = json.load(open(sys.argv[1]))
if p.get("repo_sha") != sys.argv[2]:
    print(f"the theorems were checked for {p.get('repo_sha')}, not {sys.argv[2]}")
elif not p.get("checked"):
    print(f"the theorems are not checked: {p.get('reason')}")
EOF
)
[ -z "$why" ] || not_measured "$why" 2
stage="combine"
python3 - "$sha" "$otp" "$OTP" "$corpus" > "$out/provenance.json" <<'EOF'
import json, sys
sha, otp, root, corpus = sys.argv[1:5]
json.dump({"beamc_sha": sha, "otp_version": otp, "otp_root": root, "corpus_sha256": corpus,
           "modules": 1321, "target": "x86_64-linux", "build": "certified (beamc --certified)"}, sys.stdout)
EOF
python3 "$here/combine.py" "$out/raw.json" "$out/functions.tsv" "$out/truth.json" "$out/proved.json" \
  "$out/provenance.json" "$out/summary.txt" > "$out/headline.json.tmp"
mv "$out/headline.json.tmp" "$out/headline.json"
cat "$out/summary.txt"
