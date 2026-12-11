# Sourced by the extraction scripts: an `aeneas` wrapper that drops the line numbers from the
# `Source: '<file>', lines a:b-c:d` comments of the generated Lean. The comments keep the file,
# but a line shift in an unrelated part of that file no longer makes a slice stale.
#
# Output cache (a speed-up only: a hit is byte-for-byte what a fresh run would give, and no
# check relies on it). An Aeneas run reads exactly one `.llbc` (Charon's output) plus its binary
# and flags; `scripts/extract-inputs.py digest` hashes them together with this file and itself
# (the `.llbc` normalized: no embedded sources, spans keep their file but no line/column). A run
# that exits 0 and prints no `Error` is stored under $AENEAS_OUTPUT_CACHE (default
# ~/.cache/beamc-aeneas-out; one full extraction is a few tens of MB; entries unused for 14 days
# are dropped) as its normalized output plus its complete output text, which a hit prints again,
# so the callers' exit-status and `grep Error` checks see the same thing. A hit is used only when
# `-dest` does not exist yet or is empty. `AENEAS_OUTPUT_CACHE=` disables the cache;
# `extract.sh --check` always runs without it. With $EXTRACT_INPUTS_LOG set, every successful
# run appends "<slice>/<llbc> <digest>" to it. With EXTRACT_INPUTS_MODE=check
# (`extract.sh --check-inputs` / `--affected-since`) it records the digest and runs nothing.
EXTRACT_INPUTS_PY="${EXTRACT_INPUTS_PY:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/extract-inputs.py}"
export EXTRACT_INPUTS_PY
aeneas() {
  local rc=0 dest="" prev="" arg llbc="" digest="" portable="" hit=0 out="" entry="" tmp="" line=""
  local cache="${AENEAS_OUTPUT_CACHE-$HOME/.cache/beamc-aeneas-out}"
  for arg in "$@"; do
    if [ "$prev" = -dest ]; then dest="$arg"; fi
    case "$arg" in *.llbc) llbc="$arg" ;; esac
    prev="$arg"
  done
  if [ -n "$llbc" ] && [ -f "$llbc" ] && { [ -n "$cache" ] || [ -n "${EXTRACT_INPUTS_LOG:-}" ]; }; then
    if line=$(command python3 "$EXTRACT_INPUTS_PY" digest "$llbc" "$(type -P aeneas)" -- "$@"); then
      read -r _ digest portable <<<"$line"
    fi
    if [ -z "$portable" ]; then
      # A run without a digest is recorded as broken, so no check or comparison can pass over it.
      echo "aeneas-normalize: no input digest for $llbc" >&2
      digest=""
      if [ -n "${EXTRACT_INPUTS_LOG:-}" ]; then
        echo "${EXTRACT_SLICE:-?}/$(basename "$llbc" .llbc) !digest-failed" >>"$EXTRACT_INPUTS_LOG"
      fi
      if [ "${EXTRACT_INPUTS_MODE:-}" = check ]; then return 1; fi
    fi
  fi
  if [ "${EXTRACT_INPUTS_MODE:-}" = check ]; then
    # `extract.sh --check-inputs` / `--affected-since`: record the input digest, run nothing.
    if [ -n "$digest" ] && [ -n "${EXTRACT_INPUTS_LOG:-}" ]; then
      echo "${EXTRACT_SLICE:-?}/$(basename "$llbc" .llbc) $portable" >>"$EXTRACT_INPUTS_LOG"
    fi
    return 0
  fi
  [ -n "$digest" ] && [ -n "$cache" ] && entry="$cache/$digest"
  if [ -n "$entry" ] && [ -n "$dest" ] && [ -f "$entry/out.tar.gz" ] && [ -f "$entry/log" ] &&
     { [ ! -e "$dest" ] || [ -z "$(ls -A "$dest" 2>/dev/null)" ]; }; then
    mkdir -p "$dest" && tar -xzf "$entry/out.tar.gz" -C "$dest" && hit=1
    if [ "$hit" -eq 1 ]; then
      cat "$entry/log"
      touch "$entry"
      if [ -n "${EXTRACT_INPUTS_LOG:-}" ]; then
        echo "${EXTRACT_SLICE:-?}/$(basename "$llbc" .llbc) $portable" >>"$EXTRACT_INPUTS_LOG"
      fi
      return 0
    fi
  fi
  out=$(mktemp "${TMPDIR:-/tmp}/aeneas-out.XXXXXX")
  command aeneas "$@" >"$out" 2>&1 || rc=$?
  cat "$out"
  if [ -n "$dest" ] && [ -d "$dest" ]; then
    find "$dest" -name '*.lean' -exec perl -pi -e "s/^(\s*Source: '[^']*'), lines [0-9:-]+/\$1/" {} +
  fi
  if [ "$rc" -eq 0 ] && [ -n "$entry" ] && [ -n "$dest" ] && [ -d "$dest" ] && ! grep -q 'Error' "$out"; then
    mkdir -p "$cache"
    if tmp=$(mktemp -d "$cache/.tmp.XXXXXX"); then
      if tar -czf "$tmp/out.tar.gz" -C "$dest" . && cp "$out" "$tmp/log"; then
        rm -rf "$entry" && mv "$tmp" "$entry" || rm -rf "$tmp"
      else
        rm -rf "$tmp"
      fi
    fi
    find "$cache" -mindepth 1 -maxdepth 1 -name '.tmp.*' -mmin +720 -exec rm -rf {} + 2>/dev/null || true
    find "$cache" -mindepth 1 -maxdepth 1 ! -name '.tmp.*' -mtime +14 -exec rm -rf {} + 2>/dev/null || true
  fi
  rm -f "$out"
  if [ "$rc" -eq 0 ] && [ -n "$digest" ] && [ -n "${EXTRACT_INPUTS_LOG:-}" ]; then
    echo "${EXTRACT_SLICE:-?}/$(basename "$llbc" .llbc) $portable" >>"$EXTRACT_INPUTS_LOG"
  fi
  return "$rc"
}
export -f aeneas
