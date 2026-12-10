#!/usr/bin/env bash
# V3 cache (Route B P3): byte identity and cold / warm wall time, two compilers side by side.
#
#   scripts/bench-v3-cache.sh BASE_BEAMC NEW_BEAMC OUT_DIR [RUNS]
#
# Corpora: the OTP stdlib (closed world) and the repository fixtures, each with the warm
# fixture module `warm_mod` (base variant), and the same program with `warm_mod`'s body edited
# (`warm_fixtures/body`), the edit-compile loop's warm rebuild.
#
# Byte identity, on linux-x86_64, linux-aarch64 and macos-aarch64, for both programs: the new
# compiler's object without a cache, through a cold cache, and the edited program through the
# cache the base program filled (V3 hits for every unchanged function), all equal the base
# compiler's object without a cache.
#
# Timing (host target, BEAMC_THREADS=4, RUNS runs each, the two compilers interleaved): cold
# (empty cache: build the base program) and warm (a copy of the cache the base program filled:
# build the edited program). Reports median and min wall seconds and the new/base ratio.
#
# Any failed build or byte mismatch exits non-zero. Writes OUT_DIR/bench-v3-cache.md.
set -euo pipefail

if (($# < 3)); then
    echo "usage: $0 BASE_BEAMC NEW_BEAMC OUT_DIR [RUNS]" >&2
    exit 2
fi
BASE_BIN=$(realpath "$1")
NEW_BIN=$(realpath "$2")
OUT=$3
RUNS=${4:-5}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OTP_LIB=${OTP_LIB:-$HOME/.cache/shelf/otp-29.1.2/erlang/lib}
HOST_TARGET=${HOST_TARGET:-linux-x86_64}
TARGETS=(linux-x86_64 linux-aarch64 macos-aarch64)
export BEAMC_THREADS=4

shopt -s nullglob
STDLIB=("$OTP_LIB"/stdlib-*/ebin/*.beam)
if ((${#STDLIB[@]} < 50)); then
    echo "error: no OTP stdlib under $OTP_LIB (set OTP_LIB)" >&2
    exit 2
fi
FIX=(
    "$ROOT"/tests/fixtures/arith.beam
    "$ROOT"/tests/fixtures/data_ops.beam
    "$ROOT"/tests/fixtures/proc_ring.beam
    "$ROOT"/tests/fixtures/native_rec.beam
    "$ROOT"/crates/beamc-core/tests/fixtures/features.beam
    "$ROOT"/crates/beamc-core/tests/fixtures/xa.beam
    "$ROOT"/crates/beamc-core/tests/fixtures/xb.beam
    "$ROOT"/crates/beamc-driver/tests/v3_fixtures/v3_user.beam
    "$ROOT"/crates/beamc-driver/tests/v3_fixtures/base/v3_mod.beam
)
WARM_BASE=$ROOT/crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam
WARM_BODY=$ROOT/crates/beamc-driver/tests/warm_fixtures/body/warm_mod.beam
for f in "${FIX[@]}" "$WARM_BASE" "$WARM_BODY"; do
    [[ -f $f ]] || { echo "error: missing $f" >&2; exit 2; }
done

rm -rf "$OUT"
mkdir -p "$OUT"
REPORT=$OUT/bench-v3-cache.md

# build BIN TARGET OUT_OBJ CACHE_DIR|"" FILES...
build() {
    local bin=$1 target=$2 out=$3 cache=$4
    shift 4
    local args=(--target "$target" --emit obj -o "$out")
    [[ -n $cache ]] && args+=(--cache-dir "$cache")
    if ! "$bin" "${args[@]}" "$@" 2>"$out.err"; then
        echo "error: build failed: $bin ${args[*]} (${#@} files)" >&2
        tail -20 "$out.err" >&2
        exit 1
    fi
}

same() {
    if ! cmp -s "$1" "$2"; then
        echo "error: bytes differ: $1 vs $2 ($3)" >&2
        exit 1
    fi
}

now() { date +%s.%N; }

{
    echo "# V3 cache: byte identity and cold / warm wall time"
    echo
    echo "- base compiler: \`$BASE_BIN\` ($(stat -c %s "$BASE_BIN") bytes)"
    echo "- new compiler: \`$NEW_BIN\` ($(stat -c %s "$NEW_BIN") bytes)"
    echo "- host: $(uname -srm), $(nproc) cores, load $(cut -d' ' -f1-3 /proc/loadavg)"
    echo "- BEAMC_THREADS=$BEAMC_THREADS, $RUNS runs per cell"
    echo "- stdlib: ${#STDLIB[@]} modules + warm_mod; fixtures: ${#FIX[@]} modules + warm_mod"
    echo
    echo "## Byte identity"
    echo
    echo "| corpus | target | base off | new off | new cold | new warm (edited) | result |"
    echo "|---|---|---:|---:|---:|---:|---|"
} >"$REPORT"

run_identity() {
    local name=$1 target=$2
    shift 2
    local -a prog_a=("$@" "$WARM_BASE") prog_b=("$@" "$WARM_BODY")
    local d=$OUT/id/$name/$target
    mkdir -p "$d"
    build "$BASE_BIN" "$target" "$d/base-a.o" "" "${prog_a[@]}"
    build "$BASE_BIN" "$target" "$d/base-b.o" "" "${prog_b[@]}"
    build "$NEW_BIN" "$target" "$d/new-a.o" "" "${prog_a[@]}"
    build "$NEW_BIN" "$target" "$d/new-b.o" "" "${prog_b[@]}"
    build "$NEW_BIN" "$target" "$d/new-cold-a.o" "$d/cache" "${prog_a[@]}"
    build "$NEW_BIN" "$target" "$d/new-warm-b.o" "$d/cache" "${prog_b[@]}"
    same "$d/base-a.o" "$d/new-a.o" "$name $target: new compiler, no cache"
    same "$d/base-b.o" "$d/new-b.o" "$name $target: new compiler, no cache (edited)"
    same "$d/base-a.o" "$d/new-cold-a.o" "$name $target: cold cache"
    same "$d/base-b.o" "$d/new-warm-b.o" "$name $target: warm cache (edited program)"
    echo "| $name | $target | $(stat -c %s "$d/base-a.o") | $(stat -c %s "$d/new-a.o") | $(stat -c %s "$d/new-cold-a.o") | $(stat -c %s "$d/new-warm-b.o") | identical |" >>"$REPORT"
}

for target in "${TARGETS[@]}"; do
    run_identity stdlib "$target" "${STDLIB[@]}"
    run_identity fixtures "$target" "${FIX[@]}"
done

median() { sort -g | awk '{a[NR]=$1} END {print (NR%2) ? a[(NR+1)/2] : (a[NR/2]+a[NR/2+1])/2}'; }
minimum() { sort -g | head -1; }

{
    echo
    echo "## Wall time ($HOST_TARGET, seconds)"
    echo
    echo "| corpus | case | base median | new median | new/base | base min | new min |"
    echo "|---|---|---:|---:|---:|---:|---:|"
} >>"$REPORT"

run_timing() {
    local name=$1
    shift
    local -a prog_a=("$@" "$WARM_BASE") prog_b=("$@" "$WARM_BODY")
    local d=$OUT/time/$name
    mkdir -p "$d"
    # Seed one cache per compiler with the base program (the warm runs copy it).
    for who in base new; do
        local bin=$BASE_BIN
        [[ $who == new ]] && bin=$NEW_BIN
        build "$bin" "$HOST_TARGET" "$d/$who-seed.o" "$d/$who-seed" "${prog_a[@]}"
    done
    local -a cold_base=() cold_new=() warm_base=() warm_new=()
    for ((r = 0; r < RUNS; r++)); do
        for who in base new; do
            local bin=$BASE_BIN
            [[ $who == new ]] && bin=$NEW_BIN
            rm -rf "$d/c"
            local t0 t1
            t0=$(now)
            build "$bin" "$HOST_TARGET" "$d/$who-cold.o" "$d/c" "${prog_a[@]}"
            t1=$(now)
            if [[ $who == base ]]; then cold_base+=("$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.4f", b - a}')"); else cold_new+=("$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.4f", b - a}')"); fi
            rm -rf "$d/w"
            cp -a "$d/$who-seed" "$d/w"
            t0=$(now)
            build "$bin" "$HOST_TARGET" "$d/$who-warm.o" "$d/w" "${prog_b[@]}"
            t1=$(now)
            if [[ $who == base ]]; then warm_base+=("$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.4f", b - a}')"); else warm_new+=("$(awk -v a="$t0" -v b="$t1" 'BEGIN {printf "%.4f", b - a}')"); fi
        done
    done
    same "$d/base-cold.o" "$d/new-cold.o" "$name timing: cold objects"
    same "$d/base-warm.o" "$d/new-warm.o" "$name timing: warm objects"
    local case
    for case in cold warm; do
        local -n xb=${case}_base xn=${case}_new
        local mb mn nb nn
        mb=$(printf '%s\n' "${xb[@]}" | median)
        mn=$(printf '%s\n' "${xn[@]}" | median)
        nb=$(printf '%s\n' "${xb[@]}" | minimum)
        nn=$(printf '%s\n' "${xn[@]}" | minimum)
        printf '| %s | %s | %.3f | %.3f | %+.1f%% | %.3f | %.3f |\n' "$name" "$case" "$mb" "$mn" \
            "$(awk -v n="$mn" -v b="$mb" 'BEGIN {printf "%.4f", (n / b - 1) * 100}')" "$nb" "$nn" >>"$REPORT"
        echo "$name $case base: ${xb[*]}" >>"$OUT/raw-times.txt"
        echo "$name $case new: ${xn[*]}" >>"$OUT/raw-times.txt"
    done
}

run_timing stdlib "${STDLIB[@]}"
run_timing fixtures "${FIX[@]}"

echo >>"$REPORT"
echo "Raw times: \`raw-times.txt\`." >>"$REPORT"
cat "$REPORT"
