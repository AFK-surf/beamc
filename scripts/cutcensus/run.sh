#!/usr/bin/env bash
# Cut-checker census (census only; not a trusted path): every OTP module as its own program
# (the headline's per-module unit, SF #1305), the census-only SSA -> Mach certificate emitter
# (`beamc_bench::machcut`) and `certcheck_mach::check_mach` per function.
#
# usage: scripts/cutcensus/run.sh [out.tsv]
# env:   OTP=<OTP install root holding lib/*/ebin/*.beam> (default ~/.cache/shelf/otp-29.1.2/erlang)
#        JOBS=<parallel modules> (default 8)
# out:   one TSV row per function: app, name, module, module_info, lower_rt, selection, encode,
#        reflection, cut, ssa_uncovered, features (see src/bin/cutcensus.rs); then
#        `python3 scripts/cutcensus/report.py out.tsv [stage101-exclusions]`.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
out=${1:-$root/target/cutcensus.tsv}
OTP=${OTP:-$HOME/.cache/shelf/otp-29.1.2/erlang}
cd "$root"
cargo build -q --release -p beamc-bench --bin cutcensus
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
one() {
  f=$1; tmp=$2
  app=$(basename "$(dirname "$(dirname "$f")")"); m=$(basename "$f" .beam)
  if ! timeout 600 target/release/cutcensus "$f" 2>"$tmp/${app}__${m}.err" > "$tmp/${app}__${m}.raw"; then
    echo "$app $m failed" >> "$tmp/_fail"
  fi
  awk -v app="$app" '{print app "\t" $0}' "$tmp/${app}__${m}.raw" > "$tmp/${app}__${m}.tsv"
}
export -f one
ls "$OTP"/lib/*/ebin/*.beam | xargs -P "${JOBS:-8}" -I{} bash -c 'one "$1" "$2"' _ {} "$tmp"
cat "$tmp"/*.tsv > "$out"
echo "functions $(wc -l < "$out")  modules $(ls "$tmp"/*.tsv | wc -l)  failed $(cat "$tmp"/_fail 2>/dev/null | wc -l)"
