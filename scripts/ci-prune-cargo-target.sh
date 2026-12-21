#!/usr/bin/env bash
# Keeps a CI Cargo cache to what the current build uses (CI only; GNU coreutils).
#
#   ci-prune-cargo-target.sh mark  [TARGET_DIR] [wasm]   after restoring the cache, before building
#   ci-prune-cargo-target.sh prune [TARGET_DIR] [wasm]   after the last Cargo command, before saving
#
# The daily cache is restored from the previous day's and saved again, so without pruning
# every unit that any earlier commit built stays in it for good. Cargo reads the fingerprint
# of every unit in the build graph, fresh or not, so a unit whose fingerprint nobody read
# since `mark` is not part of this build. With relatime, reading a fingerprint moves its
# access time past the epoch set by `mark`. The CI rustc wrapper puts incremental state
# in build/<package>/<hash>/incremental. Prune it only with its unit: fresh units never
# open that state. Drop the old shared profile directories on the same pass.
# Anything else is kept. If no unit was read at all (atime not updated, or a layout this
# script does not know), it removes nothing.
set -euo pipefail

mode=${1:?usage: ci-prune-cargo-target.sh mark|prune [TARGET_DIR] [wasm]}
target=${2:-target}

kib() { if (($#)); then du -sk "$@" | awk '{s += $1} END {print s + 0}'; else echo 0; fi; }
mib() { awk -v k="$1" 'BEGIN {printf "%.1f MiB", k / 1024}'; }

# Each profile needs its own read evidence. An active host build says
# nothing about a restored target that Cargo didn't visit this time.
profile() (
profile_dir="$target/$1"
stamp="$profile_dir/.ci-prune-stamp"
[[ -d "$profile_dir/build" ]] || exit 0
echo "$profile_dir"
case "$mode" in
mark)
    rm -f "$stamp"
    # A read must move the access time past the mark on this filesystem.
    probe="$profile_dir/.ci-prune-probe"
    echo probe > "$probe"
    touch -a -d @0 "$probe"
    cat "$probe" > /dev/null
    if [[ $(stat -c %X "$probe") -eq 0 ]]; then
        rm -f "$probe"
        echo "reads do not update the access time here; pruning disabled"
        exit 0
    fi
    rm -f "$probe"
    find "$profile_dir/build" -mindepth 4 -maxdepth 4 -path '*/fingerprint/*' -type f \
        -exec touch -a -d @0 {} +
    date +%s > "$stamp"
    echo "marked $(find "$profile_dir/build" -mindepth 2 -maxdepth 2 -type d 2>/dev/null | wc -l) units," \
         "$(kib "$profile_dir") KiB in $profile_dir"
    ;;
prune)
    [[ -f "$stamp" ]] || { echo "no mark; nothing to prune"; exit 0; }
    rm -f "$stamp"
    before=$(kib "$profile_dir")
    used=() unused=()
    kept_incr=0 dropped_incr=0
    for unit in "$profile_dir"/build/*/*/; do
        unit=${unit%/}
        [[ -d "$unit/fingerprint" ]] || continue
        read_file=$(find "$unit/fingerprint" -maxdepth 1 -type f -newerat @1 -print -quit)
        if [[ -n $read_file ]]; then
            used+=("$unit")
            if [[ -d "$unit/incremental" ]]; then ((kept_incr += 1)); fi
        else
            unused+=("$unit")
            if [[ -d "$unit/incremental" ]]; then ((dropped_incr += 1)); fi
        fi
    done
    if [[ ${#used[@]} -eq 0 ]]; then
        echo "no unit fingerprint was read; keeping everything ($(mib "$before"))"
        exit 0
    fi
    legacy=()
    for dir in "$profile_dir/deps" "$profile_dir/.fingerprint" "$profile_dir/incremental"; do
        [[ -e "$dir" ]] && legacy+=("$dir")
    done
    echo "units: ${#used[@]} read, ${#unused[@]} unread ($(mib "$(kib "${unused[@]}")"))"
    echo "units with incremental state: active=$kept_incr unused=$dropped_incr"
    echo "legacy profile directories: ${legacy[*]:-none} ($(mib "$(kib "${legacy[@]}")"))"
    if [[ ${CI_PRUNE_DRY_RUN:-} == 1 ]]; then
        echo "dry run: $(mib "$before") in $profile_dir, nothing removed"
        exit 0
    fi
    rm -rf -- "${unused[@]}" "${legacy[@]}"
    echo "$profile_dir: $(mib "$before") -> $(mib "$(kib "$profile_dir")")"
    ;;
*)
    echo "usage: ci-prune-cargo-target.sh mark|prune [TARGET_DIR] [wasm]" >&2
    exit 2
    ;;
esac
)
case ${3:-debug} in
debug) profile debug ;;
wasm)
    profile release
    profile runtime
    profile "$(rustc -vV | sed -n 's/^host: //p')/runtime"
    profile wasm32-wasip1/runtime
    profile wasm32-unknown-unknown/runtime
    profile wasm32-unknown-unknown/debug
    # test-beamrt-wasm.sh regenerates these outside Cargo on every run.
    if [[ $mode == prune && ${CI_PRUNE_DRY_RUN:-} != 1 ]]; then
        rm -rf -- "$target/beamrt-wasm-fixture"
    fi
    ;;
*) echo "unknown profile set: $3" >&2; exit 2 ;;
esac
