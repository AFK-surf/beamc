#!/bin/bash
# CUT-RT-EVIDENCE (#1923): the MachEv row check on certified images, the strict build's and the
# `--cut-switch` build's. As twin.sh, it probes a twin of the image `beamc --certified` wrote, and only when twin_gate.py finds
# the certified image's segments in it. Which runtime entries a certified image can call is read, not assumed:
#   reached      PROGRAMS below, each built both ways and probed: the calls of every entry of `abi_names/native_thunk.rs`;
#   not reached  cutnot.erl, a function per other entry, refused by both builds: b2-census says of each function which
#                entries it would call and what refuses it.
# An entry that no image calls is untested, never passed.
#
# usage: tools/machev-probe/cutrt.sh    (from the repository root; x86-64 Linux; needs clang, ld.lld, gdb, erlc, nm, readelf)
# writes <out>/cutrt/cutrt.tsv: build, program, entry, linked | absent, probed calls, returns, failed clauses (a program a build
#        refuses: build, program, its rows, refused, the error); and census.tsv: entry, build, called | refused, by or through what
# exit: 0 every entry a program is there for was called, and no clause failed; 3 a clause failed; 1 a twin is not the certified
#       image; 2 not measured
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/cutrt
rm -rf "$out" && mkdir -p "$out/cap" "$out/wd"
die() { echo "cutrt: $*"; exit 2; }
python3 "$here/test_cutrt.py" || die "test_cutrt.py failed"
. "$here/twinbuild.sh"
(cd "$root" && cargo build --release -q -p beamc-bench --bin sm-dump --bin b2-census) || die "sm-dump, b2-census build failed"
(cd "$root" && CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_OPT_LEVEL=0 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
  cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") || die "debug-info runtime build failed"
# program, the builds that have to take it (none: one that does is measured all the same), the rows it is there for
# (thunk.applyMfaPacked in cutalloc, cutyield, cutint and cutwide is the `halt/2` that ends them: a wrong answer raises before it)
PROGRAMS="cutrows cut rt.Yield,grow,thunk.applyMfaPacked
cutpacked strict,cut thunk.applyMfaPacked
cutbif strict,cut thunk.bifDirect
cutraise strict,cut rt.Raise
cutret cut thunk.bifDirect,thunk.applyMfaPacked
cutheap cut grow,rt.Raise,thunk.applyMfaPacked
cutdeep cut thunk.applyMfaPacked
cutexit cut thunk.bifDirect
cuthd cut thunk.bifDirect,thunk.applyMfaPacked
cutbad cut thunk.applyMfaPacked
cutcmp cut rt.BifCmp
cutord cut rt.BifCmp
cuttry none thunk.bifDirect
cutfun cut rt.MakeFun
cutapp cut rt.MakeFun,rt.ApplyFun
cutdyn cut rt.ApplyMfa
cutdynbad cut rt.ApplyMfa
cutdynundef cut rt.ApplyMfa
cutdynexit cut rt.ApplyMfa
cutdynname cut rt.ApplyMfa
cutdynnone cut rt.ApplyMfa
cutsend cut rt.Send,thunk.applyMfaPacked
cutarith cut rt.BifAdd,rt.BifSub,thunk.applyMfaPacked
cutalloc cut rt.GcAlloc,thunk.applyMfaPacked
cutyield cut thunk.bifDirect,thunk.applyMfaPacked
cutint cut thunk.bifDirect,thunk.applyMfaPacked
cutwide cut thunk.bifDirect,thunk.applyMfaPacked
cutlate cut thunk.bifDirect"
certified() { # driver, build, program, output
  local switch=(); [ "$2" = cut ] && switch=(--cut-switch)
  env -i PATH=/usr/bin:/bin HOME="$HOME" "$out/beamc-$1" --certified "${switch[@]}" --target x86_64-linux --emit exe \
    --runtime "$rt" --entry "$3:main/0" -o "$4" "$out/wd/$3.beam"
}
erlc -o "$out/wd" "$here"/{cutrows,cutpacked,cutbif,cutraise,cutret,cutheap,cutdeep,cutexit,cutbad,cutcmp,cutord,cuttry,cutfun,cutapp,cutsend,cutdyn,cutdynbad,cutdynundef,cutdynexit,cutdynname,cutdynnone,cutarith,cutalloc,cutyield,cutint,cutwide,cutlate,cutnot}.erl "$here/cuthd.S" || die "erlc"
"$out/beamc-cert" --target x86_64-linux --emit exe --keep-symbols --runtime "$target/machev-dw/runtime/libbeamrt.a" --entry cutrows:main/0 \
  -o "$out/dw.exe" "$out/wd/cutrows.beam" > "$out/dw-build.log" 2>&1 || { tail -5 "$out/dw-build.log"; die "debug-info build failed"; }
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; die "layout.py failed"; }

refusal() { grep -m1 '^beamc: compile error' "$1" | tr '\t' ' '; } # the driver's own refusal; a crash has none

tsv=$out/cutrt.tsv; : > "$tsv"
status=0
measure() { # build, program, rows
  local d="$out/$1-$2" rc=0
  mkdir -p "$d"
  certified cert "$1" "$2" "$d/cert.exe" > "$d/build.log" 2>&1
  if [ ! -f "$d/cert.exe" ]; then
    local why; why=$(refusal "$d/build.log") || { tail -5 "$d/build.log"; echo "no image, and the driver did not refuse the program"; return 2; }
    echo "refused: $why"
    printf '%s\t%s\t%s\trefused\t%s\t-\t-\n' "$1" "$2" "$3" "$why" >> "$tsv"; return 4
  fi
  certified twin "$1" "$2" "$d/twin.exe" > "$d/twin-build.log" 2>&1 || { tail -5 "$d/twin-build.log"; echo "the twin build failed"; return 2; }
  mv "$out/cap"/* "$d/"
  python3 "$here/twin_gate.py" "$d/cert.exe" "$d/twin.exe" "$d/symfile" -o "$d/gate.json" || return 1
  python3 "$here/globals.py" "$d/symfile" "$d/globals.json" "$d/atoms.bin" && python3 "$here/sm-extract.py" "$d/symfile" "$d/sm.bin" > /dev/null &&
    "$target/release/sm-dump" "$d/sm.bin" > "$d/sm.json" &&
    python3 "$here/funtab-extract.py" "$d/symfile" "$d/funtab.json" || { echo "the image's tables were not read"; return 2; }
  (cd "$d" && PROBE_CERT_IMAGE=1 PROBE_OUT="$d/events.jsonl" PROBE_ERR="$d/probe.err" PROBE_SM="$d/sm.json" PROBE_LAYOUT="$out/layout.json" \
    PROBE_GLOBALS="$d/globals.json" PROBE_STACK=4096 timeout 600 gdb -q -batch -ex "symbol-file $d/symfile" -x "$here/probe.py" --args "$d/twin.exe" > "$d/gdb.log" 2>&1) ||
    { tail -5 "$d/gdb.log"; echo "gdb failed"; return 2; }
  [ ! -s "$d/probe.err" ] || { cat "$d/probe.err"; return 2; }
  python3 "$here/check.py" "$here/rows.json" "$d/events.jsonl" --stackmap "$d/sm.json" --atoms "$d/atoms.bin" --globals "$d/globals.json" --funtab "$d/funtab.json" \
    --certified-image any > "$d/check.txt" 2>&1 || rc=$?
  case "$rc" in 0|3|4) ;; *) tail -5 "$d/check.txt"; echo "check.py failed ($rc)"; return 2;; esac
  python3 "$here/cutrt.py" image "$1" "$2" "$3" "$d" "$root/crates/beamc-core/src/abi_names/native_thunk.rs" | tee -a "$tsv"
  [ "${PIPESTATUS[0]}" = 0 ] || return 2
  [ "$rc" = 0 ] || { grep '^## ' "$d/check.txt"; return 3; }
}
while read -r prog builds rows; do
  for b in strict cut; do
    echo "=== $b $prog"
    rc=0; measure "$b" "$prog" "$rows" || rc=$?
    case "$rc" in
      0) ;;
      4) case ",$builds," in *",$b,"*) echo "cutrt: the $b build has to take $prog"; status=2;; esac;;
      1) status=1;;
      *) [ "$status" = 1 ] || [ "$status" = 2 ] || status=$rc;;
    esac
  done
done <<< "$PROGRAMS"
echo "=== what refuses the entries no image calls (cutnot.erl)"
for b in strict cut; do
  s=0; [ "$b" = cut ] && s=1
  if certified cert "$b" cutnot "$out/cutnot.exe" > "$out/cutnot-$b.log" 2>&1; then echo "cutrt: the $b build takes cutnot.erl"; status=2
  elif ! refusal "$out/cutnot-$b.log" > /dev/null; then echo "cutrt: the $b build did not refuse cutnot.erl, it failed"; status=2; fi
  B2_CUT_SWITCH=$s "$target/release/b2-census" "$out/wd/cutnot.beam" > "$out/census-$b.txt" 2>&1
done
python3 "$here/cutrt.py" summary "$tsv" "$out/census-strict.txt" "$out/census-cut.txt" "$root/crates/beamc-core/src/abi_names/native_thunk.rs" > "$out/census.tsv" || status=2
cat "$out/census.tsv"
exit $status
