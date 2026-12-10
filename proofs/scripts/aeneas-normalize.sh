# Sourced by the extraction scripts: an `aeneas` wrapper that drops the line numbers from the
# `Source: '<file>', lines a:b-c:d` comments of the generated Lean. The comments keep the file,
# but a line shift in an unrelated part of that file no longer makes a slice stale.
aeneas() {
  local rc=0 dest="" prev="" arg
  command aeneas "$@" || rc=$?
  for arg in "$@"; do
    if [ "$prev" = -dest ]; then dest="$arg"; fi
    prev="$arg"
  done
  if [ -n "$dest" ] && [ -d "$dest" ]; then
    find "$dest" -name '*.lean' -exec perl -pi -e "s/^(\s*Source: '[^']*'), lines [0-9:-]+/\$1/" {} +
  fi
  return "$rc"
}
export -f aeneas
