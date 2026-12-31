"""Link the generated lift slice against the canonical Beam and Opt models."""

from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from project_common import EXTERNAL


generated, reg_layout, core, destination = map(Path, sys.argv[1:])
namespace = "namespace BeamcCore.Lift\n"
end = "end BeamcCore.Lift\n"

unexpected = sorted(path.name for path in reg_layout.parent.glob("*_Template.lean"))
if unexpected:
    raise SystemExit(f"Unexpected register-layout external templates: {', '.join(unexpected)}")

declaration = re.compile(
    r"^(?:@\[[^\n]+\] )?(?:def|impl_def|structure|inductive|abbrev|instance)(?:[ \t]+|\n[ \t]+)([^\s:{(]+)",
    re.M,
)


def register_layout_group(source):
    # max_reg_in calls itself from a list scan. The -loops-to-rec translation
    # expresses both recursive calls directly, so Lean can check monotonicity.
    group = re.search(
        r"^mutual\s*(?=/-- \[beamc_core::ssa::lift::max_reg_in\]).*?^end\n",
        source,
        flags=re.M | re.S,
    )
    if group is None or "def ssa.lift.max_reg_in\n" not in group[0]:
        raise SystemExit("Missing generated mutual recursion for max_reg_in")
    return group


def split_declarations(body):
    """Keep mutual declarations together when deciding who owns each definition."""
    groups = []
    mutual = False
    for chunk in re.split(r"(?=^/--)", body, flags=re.M):
        if mutual:
            groups[-1] += chunk
        elif chunk.strip():
            groups.append(chunk)
        for line in chunk.splitlines():
            if line == "mutual":
                mutual = True
            elif line == "end":
                mutual = False
    if mutual:
        raise SystemExit("Unclosed mutual declaration in generated model")
    return groups


def definitions(directory, filenames):
    return {
        declaration_name
        for filename in filenames
        for declaration_name in declaration.findall((directory / filename).read_text())
    }


def algebraic_shapes(path):
    declarations = {}
    source = re.sub(r"^end [\w.]+\n?\Z", "", path.read_text(), flags=re.M)
    for chunk in re.split(r"(?=^/--)", source, flags=re.M):
        match = re.search(r"^(?:structure|inductive) (\S+)", chunk, re.M)
        if match:
            declarations[match[1]] = " ".join(chunk[match.start():].split())
    return declarations


# Canonical types are shared directly, so a second slice cannot register a
# second global discriminant instance for the same Rust enum.
beam = core / "Beam"
opt = core / "Opt"
abi = core / "Abi"
abi_names = definitions(abi, ("Types.lean", "Funs.lean"))
beam_names = definitions(beam, ("Types.lean", "TypesExternal.lean", "Funs.lean", "FunsExternal.lean"))
canonical = (
    beam_names
    | definitions(opt, ("Types.lean", "Funs.lean", "FunsExternal.lean"))
    | abi_names
)
canonical_shapes = {}
for directory in (opt, abi, beam):
    canonical_shapes.update(algebraic_shapes(directory / "Types.lean"))
for name, shape in algebraic_shapes(generated / "Types.lean").items():
    if name in canonical_shapes and canonical_shapes[name] != shape:
        raise SystemExit(f"Lift type does not match the canonical definition of {name}")

for kind in ("TypesExternal", "FunsExternal"):
    template = generated / f"{kind}_Template.lean"
    model = core / "Lift" / f"{kind}.lean"
    emitted = set(EXTERNAL.findall(template.read_text())) if template.exists() else set()
    implemented = set(declaration.findall(model.read_text())) if model.exists() else set()
    required = emitted - canonical
    missing = required - implemented
    if missing:
        raise SystemExit(f"Unresolved Lift externals in {template.name}: {', '.join(sorted(missing))}")
    unused = implemented - required
    if unused:
        raise SystemExit(f"Unused Lift externals in {model.name}: {', '.join(sorted(unused))}")

for filename in ("Types.lean", "Funs.lean"):
    header, body = (generated / filename).read_text().split("\n" + namespace, 1)
    if not body.endswith(end):
        raise SystemExit(f"Unexpected Lift namespace boundary in {filename}")
    if filename == "Funs.lean":
        original = register_layout_group(body)
        recursive = register_layout_group(reg_layout.read_text())
        body = body[:original.start()] + recursive[0] + body[original.end():]
    kept = []
    for chunk in split_declarations(body.removesuffix(end)):
        names = set(declaration.findall(chunk))
        # Beam lowers loops to recursive functions, so their bodies live in
        # the canonical loop definitions rather than separate .body helpers.
        beam_loop_bodies = {
            name for name in names
            if name.startswith("beam.") and name.endswith(".body")
            and name.removesuffix(".body") in beam_names
        }
        reused = (names & canonical) | beam_loop_bodies
        if reused:
            if names - reused:
                raise SystemExit(f"Lift declaration group mixes existing and fresh symbols: {names}")
            continue
        if not names:
            raise SystemExit(f"Unexpected Lift declaration fragment in {filename}: {chunk[:100]}")
        # Both imported slices can contain an ABI helper. Use the frozen Abi
        # translation consistently when the canonical ABI exports that name.
        chunk = re.sub(
            r"(?<![\w.])abi\.[\w.]+",
            lambda match: "beamc_core." + match[0] if match[0] in abi_names else match[0],
            chunk,
        )
        if "ssa.lift.FnLift.lift_bif" in names:
            # This branch loses the type annotation on its local Option.
            chunk = chunk.replace(
                "core.option.Option.is_none none",
                "core.option.Option.is_none (none : Option ssa.BlockId)",
            )
        if names & {"ssa.atoms.merge_names_loop.body", "ssa.atoms.merge_pairs_loop.body"}:
            # The branch stores the Rust bool for use after the comparison.
            chunk = chunk.replace("let take_left ←", "let take_left : Bool ←")
        if "ssa.bifs.BIF_ROWS" in names:
            # Give the generated list literal's elaborator room for all rows.
            chunk = "set_option maxRecDepth 8192 in\n" + chunk
        kept.append("\n".join(line.rstrip() for line in chunk.rstrip().splitlines()))
    if filename == "Types.lean":
        header = header.replace(
            "public import Aeneas\n",
            "public import BeamcCore.Beam.Funs\n"
            "public import BeamcCore.Opt.Funs\n"
            "public import BeamcCore.Abi.Funs\n",
        )
    if filename == "Funs.lean" and (core / "Lift" / "FunsExternal.lean").exists():
        if "public import BeamcCore.Lift.FunsExternal\n" not in header:
            header = header.replace(
                "public import BeamcCore.Lift.Types\n",
                "public import BeamcCore.Lift.Types\npublic import BeamcCore.Lift.FunsExternal\n",
            )
    (destination / filename).write_text(
        header.rstrip() + "\n\n" + namespace + "\nopen beamc_core BeamcCore.Opt\n\n"
        + "\n\n".join(kept) + ("\n\n" if kept else "") + end
    )
