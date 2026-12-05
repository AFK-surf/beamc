"""Reuse the canonical ABI, Encode, Opt and LowerRt declarations in the Mach extraction."""

from pathlib import Path
import re
import sys


DECL = re.compile(
    r"^(?:@\[[^\n]+\] )?"
    r"(?:def|impl_def|structure|inductive|abbrev|instance)\s+([^\s:{(]+)",
    re.M,
)
EXTERNAL = re.compile(r"^axiom\s+([^\s:{(]+)", re.M)
MACH_NAMESPACE = "namespace BeamcCore.Mach\n"
MACH_END = "end BeamcCore.Mach\n"


def split_groups(body):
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
        raise SystemExit("Unclosed mutual declaration group")
    return groups


def declarations(group):
    matches = list(DECL.finditer(group))
    for i, match in enumerate(matches):
        end = matches[i + 1].start() if i + 1 < len(matches) else len(group)
        body = group[match.start():end]
        # Opt qualifies Bool to avoid the Rust ValType.Bool constructor.
        # LowerRt qualifies ABI symbols because its slice does not open beamc_core.
        body = body.replace("beamc_core.abi.", "abi.")
        yield match[1], " ".join(body.replace("_root_.Bool", "Bool").split())


def canonical_declarations(core):
    files = (
        "Abi/Types", "Abi/Funs", "Encode/Types", "Encode/Funs",
        "Opt/Types", "Opt/FunsExternal", "Opt/Funs",
        "Opt/StagesTypes", "Opt/StagesExternal", "Opt/Stages",
        "LowerRt/Funs",
    )
    canonical = {}
    for name in files:
        source = (core / f"{name}.lean").read_text()
        source = re.sub(r"^end [\w.]+\n?\Z", "", source, flags=re.M)
        for group in split_groups(source):
            for symbol, body in declarations(group):
                if symbol in canonical and canonical[symbol] != body:
                    raise SystemExit(f"Conflicting canonical declarations of {symbol}")
                canonical[symbol] = body
    return canonical


def project(generated, core, destination):
    canonical = canonical_declarations(core)
    for template in generated.glob("*_Template.lean"):
        missing = set(EXTERNAL.findall(template.read_text())) - canonical.keys()
        if missing:
            raise SystemExit(f"Unresolved Mach externals in {template.name}: {sorted(missing)}")

    for filename in ("Types.lean", "Funs.lean"):
        header, body = (generated / filename).read_text().split("\n" + MACH_NAMESPACE, 1)
        if not body.endswith(MACH_END):
            raise SystemExit(f"Unexpected Mach namespace boundary in {filename}")
        kept = []
        for group in split_groups(body.removesuffix(MACH_END)):
            declared = dict(declarations(group))
            if not declared:
                raise SystemExit(f"Unexpected Mach declaration fragment: {group[:100]}")
            reused = declared.keys() & canonical.keys()
            if reused and reused != declared.keys():
                raise SystemExit(f"Mixed canonical and new Mach declarations: {sorted(declared)}")
            for name in reused:
                if declared[name] != canonical[name]:
                    raise SystemExit(f"Mach declaration differs from canonical {name}")
            if not reused:
                # Encode also exports a CompileError. The Mach projection uses
                # the Opt representation shared with the SSA pipeline.
                group = re.sub(r"(?<![\w.:])CompileError\b", "BeamcCore.Opt.CompileError", group)
                if any(name.startswith("mach.validate_regalloc_w_loop0") for name in declared):
                    # The register slice binder shadows the alloc.vec namespace.
                    group = re.sub(r"(?<![\w.])alloc\b(?!\.)", "gprAlloc", group)
                kept.append("\n".join(line.rstrip() for line in group.rstrip().splitlines()))

        if filename == "Types.lean":
            header = header.replace(
                "public import Aeneas\n",
                "public import BeamcCore.Abi.Funs\n"
                "public import BeamcCore.Encode.Funs\n"
                "public import BeamcCore.LowerRt.Funs\n",
            )
        else:
            header = header.replace("public import BeamcCore.Mach.FunsExternal\n", "")
        (destination / filename).write_text(
            header.rstrip() + "\n\n" + MACH_NAMESPACE
            + "\nopen beamc_core BeamcCore.Opt BeamcCore.LowerRt\n\n" + "\n\n".join(kept)
            + "\n\n" + MACH_END
        )


if __name__ == "__main__":
    project(*map(Path, sys.argv[1:]))
