#!/usr/bin/env bash
# Extract production reduction and shape kernels using the Opt SSA types.
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --check ) ]]; then
  printf 'Usage: %s [--check]\n' "${0##*/}" >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../../.." && pwd)
deps="$repo/proofs/.deps"
toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$deps/rust-toolchain")
if [[ -z "$toolchain" ]]; then
  printf '%s\n' 'extract.sh: missing channel in proofs/.deps/rust-toolchain' >&2
  exit 1
fi
export RUSTUP_TOOLCHAIN="$toolchain"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export PATH="$deps/bin:$HOME/.cargo/bin:$PATH"
export CARGO_TARGET_DIR="$work/target"

(cd "$repo/crates/beamc-core" &&
  charon cargo --preset=aeneas --sysroot default \
    --start-from crate::lower_rt::verify_cycle_reductions \
    --opaque crate::lower_rt::collect_edges \
    --start-from crate::lower_rt::block_reds_cost \
    --start-from crate::lower_rt::hoist_reds \
    --include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone' \
    --dest-file "$work/lower-rt.llbc")
aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$work/out" \
  -subdir BeamcCore/LowerRt -namespace BeamcCore.LowerRt "$work/lower-rt.llbc"

python3 - "$work/out/BeamcCore/LowerRt" "$work/Funs.lean" <<'PY'
import re
import sys
from pathlib import Path

generated = Path(sys.argv[1])
namespace = "namespace BeamcCore.LowerRt\n\n"
end = "end BeamcCore.LowerRt\n"


def split(path):
    header, body = path.read_text().split(namespace, 1)
    assert body.endswith(end)
    return header, re.split(r"(?=^/-- \[)", body.removesuffix(end), flags=re.M)


def select(chunks, declaration, names):
    selected = []
    for chunk in chunks:
        match = re.search(rf"^{declaration} ([^\s]+)", chunk, re.M)
        if match and match[1] in names:
            selected.append((match[1], chunk))
    assert [name for name, _ in selected] == list(names)
    return [chunk.rstrip() for _, chunk in selected]


# collect_edges currently fails Aeneas's borrow-context join. Parameterize only that
# call, keeping the production verifier and its loops as emitted. The exported kernel
# can be proved against the edge-collection contract without assuming any axioms.
external = generated / "FunsExternal_Template.lean"
stubs = re.findall(r"^axiom ([^\s]+)", external.read_text(), re.M)
assert stubs == ["alloc.string.String.Insts.CoreConvertFromShared0Str.from",
                 "lower_rt.collect_edges"], stubs
_, types = split(generated / "Types.lean")
selected_types = select(types, "structure", ("lower_rt.EdgeList",))
header, functions = split(generated / "Funs.lean")
names = ["lower_rt.err"]
for stem in (
    "first_reds_check", "verify_cycle_reductions_loop0", "verify_cycle_reductions_loop1",
    "verify_cycle_reductions_loop2", "verify_cycle_reductions_loop3", "verify_cycle_reductions_loop4",
    "verify_cycle_reductions_loop5_loop0", "verify_cycle_reductions_loop5",
):
    if stem == "first_reds_check":
        names.extend(("lower_rt.first_reds_check_loop.body", "lower_rt.first_reds_check_loop",
                      "lower_rt.first_reds_check"))
    else:
        names.extend((f"lower_rt.{stem}.body", f"lower_rt.{stem}"))
names.extend(("lower_rt.verify_cycle_reductions", "lower_rt.block_reds_cost_loop.body",
              "lower_rt.block_reds_cost_loop", "lower_rt.block_reds_cost",
              "lower_rt.hoist_reds_loop.body", "lower_rt.hoist_reds_loop", "lower_rt.hoist_reds"))
selected = select(functions, "def", names)
idx = names.index("lower_rt.verify_cycle_reductions")
wrapper = selected[idx]
signature = "def lower_rt.verify_cycle_reductions\n"
original_call = "let e ← lower_rt.collect_edges f"
assert wrapper.count(signature) == wrapper.count(original_call) == 1
selected[idx] = wrapper.replace(
    signature, signature + "  (collectEdges : ssa.SsaFunction → Result lower_rt.EdgeList)\n"
).replace(original_call, "let e ← collectEdges f")
imports = "public import BeamcCore.LowerRt.Types\npublic import BeamcCore.LowerRt.FunsExternal\n"
assert header.count(imports) == 1
header = header.replace(imports, "public import BeamcCore.Opt.Stages\n")
header = header.split("/- You can remove the following line", 1)[0]
Path(sys.argv[2]).write_text(
    header + namespace + "open BeamcCore.Opt\n\n" +
    "\n\n".join(selected_types + selected) + "\n\n" + end
)
PY

(cd "$repo/crates/beamc-core" &&
  charon cargo --preset=aeneas --sysroot default \
    --start-from crate::lower_rt::verify_function_shape \
    --include 'core::option::{impl core::clone::Clone for core::option::Option<_>}::clone' \
    --dest-file "$work/shape.llbc")
aeneas -backend lean -split-files -no-progress-bar -sequential -dest "$work/shape-out" \
  -subdir BeamcCore/LowerRt -namespace BeamcCore.LowerRt "$work/shape.llbc"
python3 "$here/project-shape.py" "$work/shape-out/BeamcCore/LowerRt" "$work/Shape.lean"

if [[ $# -eq 1 ]]; then
  diff -u "$here/Funs.lean" "$work/Funs.lean"
  diff -u "$here/Shape.lean" "$work/Shape.lean"
else
  cp "$work/Funs.lean" "$here/Funs.lean"
  cp "$work/Shape.lean" "$here/Shape.lean"
fi
