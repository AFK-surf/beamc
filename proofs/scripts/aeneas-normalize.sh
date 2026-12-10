# Sourced by the extraction scripts: an `aeneas` wrapper that drops the line numbers from the
# `Source: '<file>', lines a:b-c:d` comments of the generated Lean. The comments keep the file,
# but a line shift in an unrelated part of that file no longer makes a slice stale.
#
# Output cache. An Aeneas run reads exactly one `.llbc` (Charon's output) plus its version and
# flags; `scripts/extract-inputs.py digest` hashes the three (the `.llbc` normalized: no embedded
# sources, no source positions). The normalized output of a successful run is kept under
# $AENEAS_OUTPUT_CACHE (default ~/.cache/beamc-aeneas-out, `AENEAS_OUTPUT_CACHE=` disables it)
# and restored instead of running Aeneas when the same input comes again: after main moves or a
# rebase, only the slices (and Mach sub-slices) whose extracted Rust items changed run Aeneas.
# With $EXTRACT_INPUTS_LOG set, every run appends "<slice>/<llbc> <digest>" to it.
EXTRACT_INPUTS_PY="${EXTRACT_INPUTS_PY:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/extract-inputs.py}"
export EXTRACT_INPUTS_PY
aeneas() {
  local rc=0 dest="" prev="" arg llbc="" digest="" hit=0
  local cache="${AENEAS_OUTPUT_CACHE-$HOME/.cache/beamc-aeneas-out}"
  for arg in "$@"; do
    if [ "$prev" = -dest ]; then dest="$arg"; fi
    case "$arg" in *.llbc) llbc="$arg" ;; esac
    prev="$arg"
  done
  if [ -n "$llbc" ] && [ -f "$llbc" ]; then
    digest=$(command python3 "$EXTRACT_INPUTS_PY" digest "$llbc" "$(command aeneas -version)" -- "$@" | awk '{print $2}')
  fi
  if [ -n "$digest" ] && [ -n "$cache" ] && [ -n "$dest" ] && [ -f "$cache/$digest.tar.gz" ]; then
    rm -rf "$dest" && mkdir -p "$dest" && tar -xzf "$cache/$digest.tar.gz" -C "$dest" && hit=1
    if [ "$hit" -eq 1 ]; then
      echo "aeneas: output restored from $cache/$digest.tar.gz (same input as an earlier run)"
      touch "$cache/$digest.tar.gz"
    fi
  fi
  if [ "$hit" -eq 0 ]; then
    command aeneas "$@" || rc=$?
    if [ -n "$dest" ] && [ -d "$dest" ]; then
      find "$dest" -name '*.lean' -exec perl -pi -e "s/^(\s*Source: '[^']*'), lines [0-9:-]+/\$1/" {} +
    fi
    if [ "$rc" -eq 0 ] && [ -n "$digest" ] && [ -n "$cache" ] && [ -n "$dest" ] && [ -d "$dest" ]; then
      mkdir -p "$cache" &&
        tar -czf "$cache/$digest.tar.gz.$$" -C "$dest" . && mv -f "$cache/$digest.tar.gz.$$" "$cache/$digest.tar.gz"
      find "$cache" -name '*.tar.gz' -mtime +14 -delete 2>/dev/null || true
    fi
  fi
  if [ "$rc" -eq 0 ] && [ -n "$digest" ] && [ -n "${EXTRACT_INPUTS_LOG:-}" ]; then
    echo "${EXTRACT_SLICE:-?}/$(basename "$llbc" .llbc) $digest" >>"$EXTRACT_INPUTS_LOG"
  fi
  return "$rc"
}
export -f aeneas
