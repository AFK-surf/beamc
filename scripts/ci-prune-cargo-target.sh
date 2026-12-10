#!/usr/bin/env bash
# Keeps a CI Cargo cache to what the current build uses (CI only; GNU coreutils).
#
#   ci-prune-cargo-target.sh mark  [TARGET_DIR]   after restoring the cache, before building
#   ci-prune-cargo-target.sh prune [TARGET_DIR]   after the last Cargo command, before saving
#
# The daily cache is restored from the previous day's and saved again, so without pruning
# every unit that any earlier commit built stays in it for good. Cargo reads the fingerprint
# of every unit in the build graph, fresh or not, so a unit whose fingerprint nobody read
# since `mark` is not part of this build. `mark` sets the access time of the fingerprints and
# of rustc's incremental session files to the epoch; with relatime the next read updates it.
# `prune` then removes:
#   - each unit directory (build/<package>/<hash>) whose fingerprint was not read,
#   - incremental directories (incremental/<crate>-<id>) that rustc did not open, and
#   - the per-profile directories of the layout before build-dir units (deps, .fingerprint),
#     which Cargo no longer reads.
# Anything else is kept. If no unit was read at all (atime not updated, or a layout this
# script does not know), it removes nothing.
set -euo pipefail

mode=${1:?usage: ci-prune-cargo-target.sh mark|prune [TARGET_DIR]}
target=${2:-target}
profile_dir="$target/debug"
stamp="$target/.ci-prune-stamp"

kib() { if (($#)); then du -sk "$@" | awk '{s += $1} END {print s + 0}'; else echo 0; fi; }
mib() { awk -v k="$1" 'BEGIN {printf "%.1f MiB", k / 1024}'; }

case "$mode" in
mark)
    [[ -d "$profile_dir" ]] || { echo "no $profile_dir; nothing to mark"; exit 0; }
    # A read must move the access time past the mark on this filesystem.
    probe="$target/.ci-prune-probe"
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
        -exec touch -a -d @0 {} + 2>/dev/null || true
    if [[ -d "$profile_dir/incremental" ]]; then
        find "$profile_dir/incremental" -mindepth 3 -maxdepth 3 -type f -exec touch -a -d @0 {} +
    fi
    date +%s > "$stamp"
    echo "marked $(find "$profile_dir/build" -mindepth 2 -maxdepth 2 -type d 2>/dev/null | wc -l) units," \
         "$(kib "$target") KiB in $target"
    ;;
prune)
    [[ -f "$stamp" ]] || { echo "no mark; nothing to prune"; exit 0; }
    rm -f "$stamp"
    before=$(kib "$target")
    used=() unused=()
    for unit in "$profile_dir"/build/*/*/; do
        unit=${unit%/}
        [[ -d "$unit/fingerprint" ]] || continue
        if [[ -n $(find "$unit/fingerprint" -maxdepth 1 -type f -newerat @1 -print -quit) ]]; then
            used+=("$unit")
        else
            unused+=("$unit")
        fi
    done
    if [[ ${#used[@]} -eq 0 ]]; then
        echo "no unit fingerprint was read; keeping everything ($(mib "$before"))"
        exit 0
    fi
    stale_incremental=()
    for dir in "$profile_dir"/incremental/*/; do
        dir=${dir%/}
        [[ -d "$dir" ]] || continue
        [[ -n $(find "$dir" -mindepth 2 -maxdepth 2 -type f -newerat @1 -print -quit) ]] \
            || stale_incremental+=("$dir")
    done
    legacy=()
    for dir in "$profile_dir/deps" "$profile_dir/.fingerprint"; do
        [[ -e "$dir" ]] && legacy+=("$dir")
    done
    echo "units: ${#used[@]} read, ${#unused[@]} unread ($(mib "$(kib "${unused[@]}")"))"
    echo "incremental: ${#stale_incremental[@]} unopened directories ($(mib "$(kib "${stale_incremental[@]}")"))" \
         "of $(find "$profile_dir/incremental" -mindepth 1 -maxdepth 1 -type d 2>/dev/null | wc -l)"
    echo "pre-build-dir layout: ${legacy[*]:-none} ($(mib "$(kib "${legacy[@]}")"))"
    if [[ ${CI_PRUNE_DRY_RUN:-} == 1 ]]; then
        echo "dry run: $(mib "$before") in $target, nothing removed"
        exit 0
    fi
    rm -rf -- "${unused[@]}" "${stale_incremental[@]}" "${legacy[@]}"
    echo "$target: $(mib "$before") -> $(mib "$(kib "$target")")"
    ;;
*)
    echo "usage: ci-prune-cargo-target.sh mark|prune [TARGET_DIR]" >&2
    exit 2
    ;;
esac
