#!/usr/bin/env bash
# Headline measurement: how much of OTP 29.1.2's own .beam files the certified build compiles
# (x86-64), and how far its stage checkers get one function at a time.
#
# usage: <beamc checkout>/scripts/headline/run.sh [out-dir]
#   measures the checkout the script sits in (out-dir defaults to <checkout>/target/headline)
# env:   OTP=<OTP install root holding lib/*/ebin/*.beam> (default ~/.cache/shelf/otp-29.1.2/erlang)
#        HEADLINE_SHA=<commit>, HEADLINE_TREE=<tree> when the checkout is not a git work tree (a
#        synced copy). Their old names BEAMC_SHA and BEAMC_TREE are still read, and are then removed
#        from the environment: `beamc --certified` refuses to run with any BEAMC_ variable it does not
#        accept set (CERTIFIED-CLOSED-INPUTS), so nothing this script starts sees them
#        HEADLINE_PROOFS=1 also builds the proofs and checks the theorems (proved.py); otherwise
#        every theorem counts as unproved and the headline is 0
# out:   <out-dir>/headline.json   the measurement (see combine.py)
#        <out-dir>/functions.tsv   one row per function: name, index, module, module_info, then one
#                                  verdict per census stage (accept or reject:<class>), then every
#                                  rejection class of the function (`;`-separated, `-` for none)
#        <out-dir>/functions-alone.tsv  the same rows from the census of each module alone (build side)
#        <out-dir>/programs.json   the target-program unit: entry programs built, run and compared with erl
#        <out-dir>/libbeamrt.a     the runtime archive the programs link (its SHA-256 is baked into beamc)
#        <out-dir>/mutants.json    mutation escapes of the selection and lower_rt checkers (mutants.py)
#        <out-dir>/b2.tsv          reading (b): b2-census over hello88 (one row per function, `#` lines)
#        <out-dir>/b1/b1.json      reading (b1): hello88's certified binary, its run against erl, the gate (b1.py)
#        <out-dir>/b3/b3.json      reading (b3): where hello88 halts at the runtime gate (b3.py; needs gdb)
#        <out-dir>/b3/b3-gate-log.{json,tsv}  every call the gate would refuse, by MFA (b3.py --gate log)
#        <out-dir>/summary.txt     the one-line summary, also the last line on stdout (<= 140 chars)
#        <out-dir>/headline-cut.json, summary-cut.txt, cut/  the same readings of the CUT build
#                                  (`beamc --certified --cut-switch`), a status of its own (cut.sh)
# exit:  0 measured. 3: the headline is measured, the CUT build is not (cut.sh says why on stderr).
#        Any other: not measured, and the last line on stdout and on stderr is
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
  rm -f "$out"/{headline.json,summary.txt,headline-cut.json,summary-cut.txt}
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

cd "$root"
HEADLINE_SHA=${HEADLINE_SHA:-${BEAMC_SHA:-}}
export HEADLINE_TREE=${HEADLINE_TREE:-${BEAMC_TREE:-}}
unset BEAMC_SHA BEAMC_TREE
if [ -n "$HEADLINE_SHA" ]; then
  sha=$HEADLINE_SHA
else
  sha=$(git rev-parse HEAD)
  [ -z "$(git status --porcelain --untracked-files=no | head -1)" ] || sha="$sha-dirty"
fi
mkdir -p "$out"
rm -rf "$out"/alone "$out"/b1 "$out"/cut; rm -f "$out"/{headline-cut.json,summary-cut.txt,b2.tsv,headline.json,headline.json.tmp,summary.txt,raw.json,functions.tsv,functions-alone.tsv,truth.json,proved.json,provenance.json,mutants.json,programs.json,mutants-selection.json,mutants-selection.tsv,mutants-lower_rt.log}

stage="census (headline bin)"
FNS="$out/functions.tsv" cargo run --release -q -p beamc-bench --bin headline -- "${beams[@]}" > "$out/raw.json"
stage="census of each module alone (headline bin)"
# The build side's selection verdicts (combine.py): each .beam as its own program, as the
# single-module certified build compiles it.
mkdir -p "$out/alone"
printf '%s\n' "${beams[@]}" | xargs -P "$(nproc)" -I{} sh -c \
  'FNS="$1/alone/$(basename "$2" .beam).tsv" "$3" "$2" > /dev/null' _ "$out" {} "$root/target/release/headline"
cat "$out"/alone/*.tsv > "$out/functions-alone.tsv"
rm -r "$out/alone"
stage="mutation escapes: selection (selection-mutants)"
cargo run --release -q -p beamc-bench --bin selection-mutants -- --target linux-x86_64 \
  --escapes "$out/mutants-selection.tsv" "${beams[@]}" > "$out/mutants-selection.json"
stage="mutation escapes: lower_rt (stackmap_checker_mutants_corpus)"
# The test asserts missed == 0: a non-zero exit with a report line is a measurement (mutants.py).
lrt_rc=0
# Only lib/*/ebin, the census's modules (a recursive walk of lib/ also finds common_test's proper_ext).
BEAMC_MUTATION_DIRS=$(printf '%s:' "$OTP"/lib/*/ebin) cargo test --release -q -p beamc-driver --test stackmap_check_tests \
  stackmap_checker_mutants_corpus -- --ignored --nocapture > "$out/mutants-lower_rt.log" 2>&1 || lrt_rc=$?
python3 "$here/mutants.py" "$out/mutants-selection.json" "$out/mutants-lower_rt.log" "$lrt_rc" \
  "$WANT_MODULES" > "$out/mutants.json"
stage="runtime build"
cargo build --profile runtime -q -p beamrt-static
# The archive every program below links: a copy, so the bytes whose hash is baked into beamc are
# the bytes it links.
rt="$out/libbeamrt.a"
cp "$root/target/runtime/libbeamrt.a" "$rt"
stage="driver build"
# A certified executable links only the runtime archive and the clang / ld.lld whose SHA-256
# (and the linkers' paths) are baked into beamc when it is built (CERTIFIED-CLOSED-INPUTS,
# crates/beamc-driver/build.rs), as release.yml does. The BEAMC_CERTIFIED_* variables are set on
# this one command only: the certified build refuses to run with a BEAMC_ variable it does not
# accept in its own environment.
clang=$(command -v clang || true)
lld=$(command -v ld.lld || true)
# A distribution's versioned LLVM (Debian's lld-19: /usr/lib/llvm-19/bin/ld.lld, no ld.lld on PATH)
# keeps ld.lld beside its clang.
if [ -z "$lld" ] && [ -n "$clang" ] && [ -x "$(dirname "$(readlink -f "$clang")")/ld.lld" ]; then
  lld=$(dirname "$(readlink -f "$clang")")/ld.lld
fi
[ -n "$clang" ] && [ -n "$lld" ] || not_measured "clang or ld.lld not found: no certified executable can be built" 2
BEAMC_CERTIFIED_RUNTIME_SHA256=$(sha256sum "$rt" | cut -d' ' -f1) \
BEAMC_CERTIFIED_CLANG=$clang \
BEAMC_CERTIFIED_CLANG_SHA256=$([ -z "$clang" ] || sha256sum "$(readlink -f "$clang")" | cut -d' ' -f1) \
BEAMC_CERTIFIED_LLD=$lld \
BEAMC_CERTIFIED_LLD_SHA256=$([ -z "$lld" ] || sha256sum "$(readlink -f "$lld")" | cut -d' ' -f1) \
  cargo build --release -q -p beamc-driver --bin beamc
stage="target programs (programs.py)"
python3 "$here/programs.py" "$root/target/release/beamc" "$rt" "$OTP" "$out/programs.json"
stage="certified build (truth.py)"
python3 "$here/truth.py" "$root/target/release/beamc" "$OTP" "$out/functions.tsv" "$out/truth.json"
stage="reading (b): b2-census on hello88"
# (b1) and (b2) of reading (b): the certified build over hello88 (hello88.txt), function by function.
rm -rf "$out/hello88"; mkdir -p "$out/hello88"
"$OTP/bin/erlc" -o "$out/hello88" "$here/programs/hello.erl"
h88=()
while read -r m; do
  case "$m" in ''|'#'*) continue ;; esac
  if [ "$m" = hello ]; then h88+=("$out/hello88/hello.beam"); continue; fi
  f=("$OTP"/lib/*/ebin/"$m".beam)
  [ ${#f[@]} -eq 1 ] || not_measured "hello88: ${#f[@]} files for module $m under $OTP/lib/*/ebin" 2
  h88+=("${f[0]}")
done < "$here/hello88.txt"
# `B2_CUT_SWITCH=1` would measure the `--cut-switch` build (cut.sh does); reading (b) of this line is of the
# strict one (`Stmt.endToEndStrict`).
env -u B2_CUT_SWITCH cargo run --release -q -p beamc-bench --bin b2-census -- "${h88[@]}" > "$out/b2.tsv"
stage="reading (b1): hello88's certified binary run against erl (b1.py)"
# b1 = binary ∧ exit 0 ∧ stdout == erl ∧ gate 0 (lead 12-15), the first condition that fails named.
python3 "$here/b1.py" "$root/target/release/beamc" "$rt" "$OTP" "$out/b1" "$sha" "${h88[@]}"
stage="reading (b3): hello88 under the runtime gate (b3.py)"
# (b3): where hello88's production build halts once the runtime's certified gate is on, measured on
# this commit (its F0_BUILTINS), not a stored file.
command -v gdb > /dev/null || not_measured "gdb not found: b3 needs it" 2
python3 "$here/b3.py" "$root/target/release/beamc" "$rt" "$OTP" "$out/b3" "$sha" "${h88[@]}"
stage="reading (b3): every call the gate would refuse (b3.py --gate log)"
python3 "$here/b3.py" --gate log "$root/target/release/beamc" "$rt" "$OTP" "$out/b3" "$sha" "${h88[@]}"
stage="proofs (proved.py)"
python3 "$here/proved.py" "$root" "$out/proved.json"
stage="combine"
python3 - "$sha" "$otp" "$OTP" "$corpus" > "$out/provenance.json" <<'EOF'
import json, sys
sha, otp, root, corpus = sys.argv[1:5]
json.dump({"beamc_sha": sha, "otp_version": otp, "otp_root": root, "corpus_sha256": corpus,
           "modules": 1321, "target": "x86_64-linux", "build": "certified (beamc --certified)"}, sys.stdout)
EOF
python3 "$here/combine.py" "$out/raw.json" "$out/functions.tsv" "$out/truth.json" "$out/proved.json" \
  "$out/provenance.json" "$out/mutants.json" "$out/summary.txt" "$out/functions-alone.tsv" "$out/programs.json" \
  "$out/b2.tsv" "$out/b3/b3.json" "$out/b1/b1.json" > "$out/headline.json.tmp"
mv "$out/headline.json.tmp" "$out/headline.json"
# The CUT build, last: a failure there leaves the headline above as measured.
cut_rc=0
bash "$here/cut.sh" "$out" "$root/target/release/beamc" "$rt" "$OTP" "$sha" "${h88[@]}" || cut_rc=3
cat "$out/summary.txt"
exit "$cut_rc"
