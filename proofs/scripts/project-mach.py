"""Project Mach onto the existing compiler and string models."""

from pathlib import Path
import re
import sys


DECL = re.compile(
    r"^(?:@\[[^\n]+\] )?"
    r"(?:def|impl_def|structure|inductive|abbrev|instance)\s+([^\s:{(]+)",
    re.M,
)
EXTERNAL = re.compile(r"^axiom\s+([^\s:{(]+)", re.M)
WITNESS_REF = re.compile(r"(?<![\w.])witness\.(?:PhysLoc|FuncRegAllocWitness)\b(?P<instance>\.Insts\b)?")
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


def qualify_mach_abi_refs(source, symbols):
    # Opt also exports some mach.* register tables copied from the frozen ABI slice.
    declaration_starts = {match.start(1) for match in DECL.finditer(source)}

    def qualify(match):
        if match.start() in declaration_starts:
            return match[0]
        if match[0] in symbols:
            return f"beamc_core.{match[0]}"
        return match[0]

    return re.sub(r"(?<![\w.])mach\.(\w+)", qualify, source)


def opt_mach_symbols(core):
    return {
        symbol
        for file in ("Opt/Types.lean", "Opt/Funs.lean")
        for group in split_groups((core / file).read_text())
        for symbol, _ in declarations(group)
        if symbol.startswith("mach.")
    }


def canonical_declarations(core):
    # This list follows the imports used by the projected Mach slice.
    # RegCheckExt and BsmExt are separate proof-facing modules; BsmExt
    # also has names already provided by the canonical Opt slice.
    files = (
        "Abi/Types", "Abi/Funs", "Encode/Types", "Encode/FunsExternal", "Encode/Funs",
        "Opt/Types", "Opt/FunsExternal", "Opt/Funs",
        "Opt/StagesTypes", "Opt/StagesExternal", "Opt/Stages",
        "LowerRt/Funs", "Lift/FunsExternal", "Mach/FunsExternal",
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
    # Opt exports its String shims in its own namespace. The remaining Beam
    # models are already visible through Opt/FunsExternal.
    beam = (core / "Beam/FunsExternal.lean").read_text()
    for group in split_groups(beam):
        for symbol, body in declarations(group):
            if symbol not in canonical:
                canonical[symbol] = body
    return canonical


def abi_symbols(core):
    return {
        symbol
        for file in ("Abi/Types.lean", "Abi/Funs.lean")
        for group in split_groups((core / file).read_text())
        for symbol, _ in declarations(group)
    }


def qualify_abi_refs(source, symbols):
    # Some SSA slices also export ABI constants. Resolve Mach's references to
    # the frozen ABI slice without relying on the order of open namespaces.
    def qualify(match):
        if f"abi.{match[1]}" in symbols:
            return f"beamc_core.{match[0]}"
        return match[0]

    return re.sub(r"(?<![\w.])abi\.(\w+)", qualify, source)


def qualify_witness_refs(source):
    # A field or binder named witness can shadow the Opt witness namespace.
    declaration_starts = {match.start(1) for match in DECL.finditer(source)}

    def qualify(match):
        if match.start() in declaration_starts:
            return match[0]
        namespace = "Mach" if match["instance"] else "Opt"
        return f"BeamcCore.{namespace}.{match[0]}"

    return WITNESS_REF.sub(qualify, source)


def compatible_partial_eq_instance(canonical_body, slice_body):
    # A partial `--opaque` slice may only call `==` on a canonical type whose
    # canonical `PartialEq` instance defines both `eq` and `ne`.
    if "core.cmp.PartialEq" not in canonical_body or not slice_body.endswith(" }"):
        return False
    prefix = slice_body[:-2]
    return canonical_body.startswith(prefix + " ne :=")


def project(generated_dirs, core, destination):
    canonical = canonical_declarations(core)
    abi = abi_symbols(core)
    mach_abi_overlap = abi & opt_mach_symbols(core)
    seen = dict(canonical)
    external_names = set()
    kept_by_file = {"Types.lean": [], "Funs.lean": []}
    headers = {}

    for generated in generated_dirs:
        slice_externals = {
            symbol
            for template in generated.glob("*_Template.lean")
            for symbol in EXTERNAL.findall(template.read_text())
        }
        missing = slice_externals - seen.keys()
        if missing:
            raise SystemExit(
                f"Unresolved Mach externals in {generated}: {sorted(missing)}"
            )
        external_names |= slice_externals & canonical.keys()

        for filename in ("Types.lean", "Funs.lean"):
            header, body = (generated / filename).read_text().split("\n" + MACH_NAMESPACE, 1)
            if not body.endswith(MACH_END):
                raise SystemExit(f"Unexpected Mach namespace boundary in {generated / filename}")
            headers.setdefault(filename, header)
            for group in split_groups(body.removesuffix(MACH_END)):
                declared = dict(declarations(group))
                if not declared:
                    raise SystemExit(f"Unexpected Mach declaration fragment: {group[:100]}")
                reused = declared.keys() & seen.keys()
                if reused and reused != declared.keys():
                    raise SystemExit(f"Mixed canonical and new Mach declarations: {sorted(declared)}")
                for name in reused:
                    if declared[name] != seen[name] and not compatible_partial_eq_instance(
                        seen[name], declared[name]
                    ):
                        raise SystemExit(
                            f"Mach declaration differs from canonical {name} in {generated / filename}"
                        )
                if not reused:
                    # Encode also exports a CompileError. The Mach projection uses
                    # the Opt representation shared with the SSA pipeline.
                    group = re.sub(r"(?<![\w.:])CompileError\b", "BeamcCore.Opt.CompileError", group)
                    if any(name.startswith("mach.validate_regalloc_w_loop0") for name in declared):
                        # The register slice binder shadows the alloc.vec namespace.
                        group = re.sub(r"(?<![\w.])alloc\b(?!\.)", "gprAlloc", group)
                    group = qualify_abi_refs(group, abi)
                    group = qualify_mach_abi_refs(group, mach_abi_overlap)
                    group = qualify_witness_refs(group)
                    kept_by_file[filename].append(
                        "\n".join(line.rstrip() for line in group.rstrip().splitlines())
                    )
                    seen.update(declared)

    external_imports = []
    for module in ("Encode", "Lift", "Mach"):
        model = (core / f"{module}/FunsExternal.lean").read_text()
        model_names = {symbol for group in split_groups(model) for symbol, _ in declarations(group)}
        if external_names & model_names:
            external_imports.append(f"public import BeamcCore.{module}.FunsExternal\n")

    for filename in ("Types.lean", "Funs.lean"):
        header = headers[filename]
        if filename == "Types.lean":
            header = header.replace(
                "public import Aeneas\n",
                "public import BeamcCore.Abi.Funs\n"
                "public import BeamcCore.Encode.Funs\n"
                "public import BeamcCore.LowerRt.Funs\n",
            )
        else:
            externals = "".join(external_imports)
            header = header.replace("public import BeamcCore.Mach.FunsExternal\n", externals)
        (destination / filename).write_text(
            header.rstrip() + "\n\n" + MACH_NAMESPACE
            + "\nopen beamc_core BeamcCore.Opt BeamcCore.LowerRt\n\n"
            + "\n\n".join(kept_by_file[filename])
            + "\n\n" + MACH_END
        )


if __name__ == "__main__":
    if len(sys.argv) < 4:
        raise SystemExit("usage: project-mach.py <raw_dir>... <core_dir> <dest_dir>")
    *raw_dirs, core_dir, dest_dir = map(Path, sys.argv[1:])
    project(raw_dirs, core_dir, dest_dir)
