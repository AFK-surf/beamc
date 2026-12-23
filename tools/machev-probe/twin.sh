#!/bin/bash
# Twin-image probe of a certified build: LINK-DATA (TCB-LINK LINK-DATA, LINK-DATA-PROBE) and
# LIT-AREA-LOADED (LIT-AREA-LOADED-CERT) measured on a certified image (lead's ruling 12-18 14:02 /
# 22:38; both rows closed on twinlit, ruling (b) 12-19 23:52).
#
# A certified build (CERTIFIED-CLOSED-INPUTS) refuses --keep-symbols, --emit obj and the probes'
# dump variables, and links only with the clang and ld.lld baked into beamc; nothing of that is
# loosened here. Instead beamc is built twice from the same tree with the same baked runtime and
# clang SHA-256: `beamc-cert` with the real ld.lld, `beamc-twin` with twin-ld.lld (this script
# writes it) baked as its ld.lld. The wrapper execs the same ld.lld:
#   twin image   the certified link's arguments plus -Map (the probe runs this image);
#   symbol file  the same arguments without --strip-all, another output path (for gdb's symbol
#                lookup only, never run);
# and keeps a copy of the object the link read (program.o) and of its arguments.
# twin_gate.py then requires the twin image's PT_LOAD segments (headers and bytes) to be the
# certified image's, the symbol file to differ from it only in e_shoff / e_shnum / e_shstrndx and
# the build-id, and every literal symbol to sit in a shared segment; a failed gate is "not
# measured", never a weaker reading. The literal areas are decoded from program.o by the checker's
# own decoder (beamc-bench obj-lit-areas), and linkdata.py runs on the twin image.
#
# usage: tools/machev-probe/twin.sh [hello88|f0|twinlit|twinbif]   (from the repository root; needs clang,
#        ld.lld, gdb, erl / erlc, nm, readelf)
# Also C30 (U-RT-SEPARATED-LITERALS): probe.py on the twin image keeps the literal areas apart from
# the process's regions and proc.off at the first beamrt_call_xentry and at every probed return.
# exit: 0 both rows measured, all agree; 3 a disagreement (or a gate clause of check.py failed); 4 unreached (the certified build
#       refuses the program, or the image has no literal symbol / an empty area); 1 the gate
#       failed; 2 the probe could not run. twinlit and twinbif have to compare the return of the thunk they
#       call (A1); hello88 and f0 do not, their 0 says nothing of A1 unless c30-check.txt counts a return.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
target=${CARGO_TARGET_DIR:-$root/target}
out=${MACHEV_PROBE_OUT:-$target/machev-probe}/twin
prog=${1:-hello88}
rm -rf "$out" && mkdir -p "$out/cap" "$out/wd"
die() { echo "twin: $*"; exit 2; }
clang=$(command -v clang) || die "no clang"
lld=$(command -v ld.lld) || die "no ld.lld"
sha() { sha256sum "$(readlink -f "$1")" | cut -d' ' -f1; }
cat > "$out/twin-ld.lld" <<EOF
#!/bin/sh
# twin.sh's ld.lld (a certified link runs it with an empty environment: paths are fixed here)
printf '%s\n' "\$@" > "$out/cap/lld-argv.txt"
for a in "\$@"; do case "\$a" in */program.o) cp "\$a" "$out/cap/program.o";; esac; done
"$lld" "\$@" "-Map=$out/cap/twin.map" || exit \$?
prev=; for a in "\$@"; do shift; [ "\$prev" = -o ] && a="$out/cap/symfile"; prev=\$a; [ "\$a" = --strip-all ] || set -- "\$@" "\$a"; done
exec "$lld" "\$@"
EOF
chmod +x "$out/twin-ld.lld"
(cd "$root" && cargo build --profile runtime -q -p beamrt-static) || die "runtime build failed"
rt=$target/runtime/libbeamrt.a
build() { # baked ld.lld, copy to
  (cd "$root" && BEAMC_CERTIFIED_RUNTIME_SHA256=$(sha "$rt") BEAMC_CERTIFIED_CLANG=$clang \
    BEAMC_CERTIFIED_CLANG_SHA256=$(sha "$clang") BEAMC_CERTIFIED_LLD=$1 BEAMC_CERTIFIED_LLD_SHA256=$(sha "$1") \
    cargo build --release -q -p beamc-driver --bin beamc) || die "beamc build failed"
  cp "$target/release/beamc" "$2"
}
build "$lld" "$out/beamc-cert"
build "$out/twin-ld.lld" "$out/beamc-twin"
(cd "$root" && cargo build --release -q -p beamc-bench --bin obj-lit-areas) || die "obj-lit-areas build failed"

# (erl may print warnings, e.g. a missing libsctp, on stdout: take the marked line)
# Self-check of obj-lit-areas (E P2 on #1957): on a production build of twinlit.erl (small enough
# that its literal stream stays unpacked), the areas decoded from the linked object equal the
# driver's own dump of the areas the checker decoded (BEAMC_DUMP_LITERAL_AREAS): ro and storage
# word for word, both non-empty. (`pure_offset` is the dump's pre-glue offset, reported only.)
mkdir -p "$out/self/ldmap" && ln -sf "$here/ld-map.sh" "$out/self/ldmap/cc"
ldmap=$(cd "$out/self/ldmap" && pwd)
erlc -o "$out/self" "$here/twinlit.erl" || die "erlc twinlit"
PATH="$ldmap:$PATH" LITPROBE_MAP="$out/self/t.map" LITPROBE_OBJ="$out/self/linked.o" BEAMC_DUMP_LITERAL_AREAS="$out/self/dump.json" \
  "$out/beamc-cert" --target x86_64-linux --emit exe --keep-symbols --entry twinlit:main/0 --runtime "$rt" \
  -o "$out/self/t.exe" "$out/self/twinlit.beam" > "$out/self/build.log" 2>&1 || { tail -5 "$out/self/build.log"; die "self-check build failed"; }
"$target/release/obj-lit-areas" "$out/self/linked.o" > "$out/self/obj.json" || die "self-check: obj-lit-areas fails on the production object"
python3 - "$out/self/dump.json" "$out/self/obj.json" <<'PY' || die "self-check: obj-lit-areas disagrees with the driver's dump"
import json, sys
d, o = (json.load(open(p)) for p in sys.argv[1:3])
same = d["ro"] == o["ro"] and d["storage"] == o["storage"]
refs = sum(1 for e in d["storage"] if "imm" not in e)
print(f"#SELFCHECK obj-lit-areas {'agrees' if same else 'DISAGREES'} with BEAMC_DUMP_LITERAL_AREAS: ro {len(d['ro'])} words, "
      f"storage {len(d['storage'])} words ({refs} references); pure_offset dump {d['pure_offset']} object {o['pure_offset']}")
sys.exit(0 if same and d["ro"] and d["storage"] else 1)
PY
otp=$(erl -noshell -eval 'io:format("~nOTPROOT=~s~n", [code:root_dir()]), halt().' | tr -d '\r' | sed -n 's/^OTPROOT=//p')
[ -d "$otp/lib" ] || die "no OTP root ($otp)"
entry=any # the builtin thunk C35 must see called
case "$prog" in
  hello88)
    erlc -o "$out/wd" "$root/scripts/headline/programs/hello.erl" || die "erlc"
    ins=()
    while read -r m; do
      case "$m" in ''|'#'*) continue;; esac
      if [ "$m" = hello ]; then ins+=("$out/wd/hello.beam"); else f=("$otp"/lib/*/ebin/"$m".beam); ins+=("${f[0]}"); fi
    done < "$root/scripts/headline/hello88.txt"
    args=(--entry init:boot/1 --keep-boot "$otp/bin/start.boot" --keep-module hello
          --boot-arg -noshell --boot-arg -s --boot-arg hello --boot-arg main --boot-arg -s --boot-arg init --boot-arg stop);;
  f0) ins=("$root/tests/fixtures/f0/f0.beam"); args=(--entry f0:f/0);;
  # lead's ruling (b) 12-19 23:52: the certified rows close on twinlit, a program the certified
  # build accepts that holds pointer literals (ConstLiteral, #2003)
  # twinlit's builtin call is packed; twinbif's goes through the direct thunk (C35)
  twinlit|twinbif) erlc -o "$out/wd" "$here/$prog.erl" || die "erlc"; ins=("$out/wd/$prog.beam"); args=(--entry "$prog:main/0")
    entry=packed; [ "$prog" = twinbif ] && entry=direct;;
  *) die "unknown program $prog";;
esac
for f in "${ins[@]}"; do [ -f "$f" ] || die "missing input $f"; done
for v in cert twin; do
  env -i PATH=/usr/bin:/bin HOME="$HOME" "$out/beamc-$v" --certified --target x86_64-linux --emit exe \
    --runtime "$rt" "${args[@]}" -o "$out/$v.exe" "${ins[@]}" > "$out/$v-build.log" 2>&1
  echo "$v build: exit $?"
done
if [ ! -f "$out/cert.exe" ]; then
  echo "#TWIN unreached: the certified build refuses $prog: $(grep -m1 'error' "$out/cert-build.log")"
  exit 4
fi
[ -f "$out/twin.exe" ] || { tail -5 "$out/twin-build.log"; die "the twin build failed where the certified one did not"; }
echo "twin link arguments (the certified link's; the twin adds -Map, the symbol file drops --strip-all):"
sed 's/^/  /' "$out/cap/lld-argv.txt"
python3 "$here/twin_gate.py" "$out/cert.exe" "$out/twin.exe" "$out/cap/symfile" -o "$out/gate.json" || exit 1
# unreached only when the image has no literal symbol (gate's count); with literal symbols every
# later failure is an error of the probe (E P2 on #1957), not a reason to call the rows unreached
nlit=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["symbols"]["literal_symbols"])' "$out/gate.json")
if [ "$nlit" = 0 ]; then echo "#TWIN unreached: no literal symbol in $prog's image"; exit 4; fi
"$target/release/obj-lit-areas" "$out/cap/program.o" > "$out/areas.json" || die "the literal areas of $prog's object do not decode"
python3 -c 'import json,sys; a=json.load(open(sys.argv[1])); sys.exit(0 if a["ro"] and a["storage"] else 1)' "$out/areas.json" || {
  echo "#TWIN unreached: an empty literal area in $prog ($(python3 -c 'import json,sys; a=json.load(open(sys.argv[1])); print("ro", len(a["ro"]), "storage", len(a["storage"]))' "$out/areas.json"))"; exit 4; }
(cd "$out/wd" && python3 "$here/linkdata.py" --obj "$out/cap/program.o" --map "$out/cap/twin.map" \
  --map-obj '\S+/program\.o' --exe "$out/twin.exe" --symfile "$out/cap/symfile" --areas "$out/areas.json" \
  -o "$out/linkdata.json") | tee "$out/linkdata.txt"
status=${PIPESTATUS[0]}
if grep -q "nothing measured\|an empty literal area" "$out/linkdata.txt"; then
  echo "#TWIN unreached: $(grep -m1 'nothing measured\|an empty literal area' "$out/linkdata.txt")"
  exit 4
fi
# C30 (U-RT-SEPARATED-LITERALS) on the certified image: probe.py runs the twin image (gdb reads the
# symbol file's symbols) with the literal areas of program.o; layout.py reads the Process offsets
# from the same runtime built with debug info, linked into a production build of the same inputs
(cd "$root" && CARGO_PROFILE_RUNTIME_DEBUG=2 CARGO_PROFILE_RUNTIME_OPT_LEVEL=0 CARGO_PROFILE_RUNTIME_LTO=off CARGO_PROFILE_RUNTIME_CODEGEN_UNITS=16 \
  cargo build --profile runtime -q -p beamrt-static --target-dir "$target/machev-dw") || die "debug-info runtime build failed"
"$out/beamc-cert" --target x86_64-linux --emit exe --keep-symbols --runtime "$target/machev-dw/runtime/libbeamrt.a" "${args[@]}" \
  -o "$out/dw.exe" "${ins[@]}" > "$out/dw-build.log" 2>&1 || { tail -5 "$out/dw-build.log"; die "debug-info build failed"; }
LAYOUT_OUT="$out/layout.json" gdb -q -batch -x "$here/layout.py" "$out/dw.exe" > "$out/layout.log" 2>&1 || { cat "$out/layout.log"; die "layout.py failed"; }
# U-IMAGE-LINKED, U-LINK-RESOLVE: the twin image in the running process against program.o
(cd "$out/wd" && python3 "$here/linkimage.py" --obj "$out/cap/program.o" --map "$out/cap/twin.map" \
  --map-obj '\S+/program\.o' --exe "$out/twin.exe" --symfile "$out/cap/symfile" \
  --runtime "$rt" --layout "$out/layout.json" -o "$out/linkimage.json") | tee "$out/linkimage.txt"
case "${PIPESTATUS[0]}" in 0) ;; 3) exit 3;; *) die "linkimage.py did not measure";; esac
# U-LINK-REST: all the link took from libbeamrt.a, on the symbol file (the gate: the certified image's bytes)
python3 "$here/linkrest.py" --map "$out/cap/twin.map" --exe "$out/cap/symfile" --runtime "$rt" --run "$out/twin.exe" -o "$out/linkrest.json" | tee "$out/linkrest.txt"
case "${PIPESTATUS[0]}" in 0) ;; 3) exit 3;; *) die "linkrest.py did not compare";; esac
(cd "$out/wd" && PROBE_OUT="$out/c30-events.jsonl" PROBE_ERR="$out/c30-probe.err" PROBE_LAYOUT="$out/layout.json" PROBE_STACK=4096 \
  PROBE_LITAREAS="$out/areas.json" PROBE_CERT_IMAGE=1 gdb -q -batch -ex "symbol-file $out/cap/symfile" -x "$here/probe.py" --args "$out/twin.exe" > "$out/c30-gdb.log" 2>&1)
grep -q c30entry "$out/c30-events.jsonl" 2>/dev/null || { cat "$out/c30-probe.err" 2>/dev/null; die "C30: the probe recorded no beamrt_call_xentry"; }
python3 "$here/globals.py" "$out/cap/symfile" "$out/c30-globals.json" "$out/c30-atoms.bin" || die "the image's atom table was not read"
python3 "$here/check.py" "$here/rows.json" "$out/c30-events.jsonl" --litareas --atoms "$out/c30-atoms.bin" --certified-image "$entry" > "$out/c30-check.txt" 2>&1
st=$?
grep -E '^- C3[05]|^- exit clause A1|(C3[05]|A1) not observed|C3[05] GATE' "$out/c30-check.txt" | sed 's/^/#TWIN /'
grep -qE "(C3[05]|A1) not observed|exit clause A1 not checked" "$out/c30-check.txt" && exit 2
grep -q "C3[05] GATE" "$out/c30-check.txt" && exit 3
# 3: a clause failed that is only reported; 4: a gate clause, C30 / C35 or another; else check.py itself failed
case "$st" in
  0) ;;
  3) echo "#TWIN $(grep -c '^## ' "$out/c30-check.txt") clauses failed that are only reported:"; grep '^## ' "$out/c30-check.txt";;
  4) grep '^## ' "$out/c30-check.txt"; echo "#TWIN a gate clause failed, see $out/c30-check.txt"; exit 3;;
  *) tail -5 "$out/c30-check.txt"; die "check.py failed on the certified image ($st)";;
esac
exit $status
