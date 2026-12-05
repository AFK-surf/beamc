#!/usr/bin/env bash
# Extract just the two production placement kernels and reuse the Opt SSA types.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export PATH="$repo/proofs/.deps/bin:$PATH"
export CARGO_TARGET_DIR="$work/target"

(cd "$repo/crates/beamc-core" &&
  charon cargo --preset=aeneas --sysroot default \
    --start-from crate::lower_rt::block_reds_cost \
    --start-from crate::lower_rt::hoist_reds \
    --include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone' \
    --dest-file "$work/lower-rt.llbc")
aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$work/out" \
  -subdir BeamcCore/LowerRt -namespace BeamcCore.LowerRt "$work/lower-rt.llbc"

python3 - "$work/out/BeamcCore/LowerRt/Funs.lean" "$work/Funs.lean" <<'PY'
import re
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text()
namespace = "namespace BeamcCore.LowerRt\n\n"
end = "end BeamcCore.LowerRt\n"
header, body = source.split(namespace, 1)
assert body.endswith(end)
chunks = re.split(r"(?=^/-- \[)", body.removesuffix(end), flags=re.M)
names = (
    "block_reds_cost_loop.body", "block_reds_cost_loop", "block_reds_cost",
    "hoist_reds_loop.body", "hoist_reds_loop", "hoist_reds",
)
selected = []
for chunk in chunks:
    declaration = re.search(r"^def lower_rt\.([^\s]+)", chunk, re.M)
    if declaration:
        selected.append((declaration[1], chunk))
assert [name for name, _ in selected] == list(names)
assert header.count("public import BeamcCore.LowerRt.Types\n") == 1
header = header.replace("public import BeamcCore.LowerRt.Types\n", "public import BeamcCore.Opt.Funs\n")
Path(sys.argv[2]).write_text(
    header + namespace + "open BeamcCore.Opt\n\n" + "".join(chunk for _, chunk in selected) + end
)
PY

case "$#" in
  0) cp "$work/Funs.lean" "$here/Funs.lean" ;;
  1) test "$1" = --check && diff -u "$here/Funs.lean" "$work/Funs.lean" ;;
  *) exit 2 ;;
esac
