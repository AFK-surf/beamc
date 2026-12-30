"""Project the post-encoding validator slice (`encode::verify`, V1.7c) onto the existing
compiler and string models: keep only the declarations no earlier slice emits."""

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
MACH_NAMESPACE = "namespace BeamcCore.Verify\n"
MACH_END = "end BeamcCore.Verify\n"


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
        # Slices that `open Result` write `ok`, the others `Result.ok`: the same constructor.
        body = body.replace("Result.ok ", "ok ")
        yield match[1], " ".join(body.replace("_root_.Bool", "Bool").split())


def canonical_declarations(core):
    # This list follows the imports used by the projected Mach slice.
    # RegCheckExt and BsmExt are separate proof-facing modules; BsmExt
    # also has names already provided by the canonical Opt slice.
    files = (
        "Abi/Types", "Abi/Funs", "Encode/Types", "Encode/FunsExternal", "Encode/Funs",
        "Opt/Types", "Opt/FunsExternal", "Opt/Funs",
        "Opt/StagesTypes", "Opt/StagesExternal", "Opt/Stages",
        "LowerRt/Funs", "Lift/FunsExternal", "Mach/FunsExternal", "Mach/Types", "Mach/Funs",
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


MODEL_DECL = re.compile(r"^(?:def|opaque|structure|abbrev|inductive)\s+([^\s:{(]+)", re.M)


def verify_models(core):
    """Names the hand-written Verify models define: Rust std functions (definitions) and the
    production encoder items the validator still calls (`opaque` constants, no axioms)."""
    names = set()
    for model in ("FunsExternal.lean", "TypesExternal.lean"):
        names |= set(MODEL_DECL.findall((core / "Verify" / model).read_text()))
    return names


OPAQUE_DECL = re.compile(r"^opaque\s+([^\s:{(]+)", re.M)


def check_opaque_rules(core):
    """The `opaque` constants of the Verify models are exactly the functions and types the
    OPAQUE_RULES rows of scripts/check-verify-extractable.sh name (column 3): a new unextracted
    production call cannot be modelled without a counted row."""
    declared = set()
    for model in ("FunsExternal.lean", "TypesExternal.lean"):
        declared |= set(OPAQUE_DECL.findall((core / "Verify" / model).read_text()))
    script = (core.parent.parent / "scripts" / "check-verify-extractable.sh").read_text()
    body = re.search(r"^OPAQUE_RULES=\((.*?)^\)", script, re.S | re.M)
    if body is None:
        raise SystemExit("no OPAQUE_RULES array in scripts/check-verify-extractable.sh")
    listed = set()
    for row in re.findall(r'^\s*"([^"]+)"\s*$', body.group(1), re.M):
        cols = row.split("|")
        if len(cols) != 4:
            raise SystemExit(f"OPAQUE_RULES row is not id|what|functions|items: {row}")
        listed |= set(cols[2].split())
    if declared != listed:
        raise SystemExit(
            "opaque declarations of BeamcCore/Verify do not match OPAQUE_RULES: "
            f"not counted {sorted(declared - listed)}, listed but not opaque {sorted(listed - declared)}"
        )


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
    check_opaque_rules(core)
    canonical = canonical_declarations(core)
    abi = abi_symbols(core)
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
        models = verify_models(core)
        if missing - models:
            raise SystemExit(
                f"Unresolved externals in {generated}: {sorted(missing - models)}; define them in "
                "BeamcCore/Verify/FunsExternal.lean or TypesExternal.lean"
            )
        external_names |= slice_externals & canonical.keys()

        for filename in ("Types.lean", "Funs.lean"):
            header, body = (generated / filename).read_text().split("\n" + MACH_NAMESPACE, 1)
            if not body.endswith(MACH_END):
                raise SystemExit(f"Unexpected Verify namespace boundary in {generated / filename}")
            headers.setdefault(filename, header)
            for group in split_groups(body.removesuffix(MACH_END)):
                raw = dict(declarations(group))
                qgroup = qualify_witness_refs(qualify_abi_refs(group, abi))
                qgroup = re.sub(r"(?<![\w.:])CompileError\b", "BeamcCore.Opt.CompileError", qgroup)
                qualified = dict(declarations(qgroup))
                declared = raw
                if not declared:
                    raise SystemExit(f"Unexpected Verify declaration fragment: {group[:100]}")
                reused = declared.keys() & seen.keys()
                if reused and reused != declared.keys():
                    raise SystemExit(f"Mixed canonical and new Verify declarations: {sorted(declared)}")
                for name in reused:
                    if qualified.get(name) == seen[name]:
                        continue
                    if declared[name] != seen[name] and not compatible_partial_eq_instance(
                        seen[name], declared[name]
                    ):
                        raise SystemExit(
                            f"Verify declaration differs from canonical {name} in {generated / filename}"
                        )
                if not reused:
                    # Encode also exports a CompileError. The Mach projection uses
                    # the Opt representation shared with the SSA pipeline.
                    group = re.sub(r"(?<![\w.:])CompileError\b", "BeamcCore.Opt.CompileError", group)
                    if any(name.startswith("mach.validate_regalloc_w_loop0") for name in declared):
                        # The register slice binder shadows the alloc.vec namespace.
                        group = re.sub(r"(?<![\w.])alloc\b(?!\.)", "gprAlloc", group)
                    group = qualify_abi_refs(group, abi)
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
                "public import BeamcCore.LowerRt.Funs\n"
                "public import BeamcCore.Mach.Funs\n",
            )
        else:
            externals = "".join(external_imports)
            header = header.replace(
                "public import BeamcCore.Verify.FunsExternal\n",
                "public import BeamcCore.Verify.FunsExternal\n" + externals,
            )
        (destination / filename).write_text(
            header.rstrip() + "\n\n" + MACH_NAMESPACE
            + "\nopen beamc_core BeamcCore.Opt BeamcCore.LowerRt BeamcCore.Mach\n\n"
            + "\n\n".join(kept_by_file[filename])
            + "\n\n" + MACH_END
        )


if __name__ == "__main__":
    if len(sys.argv) < 4:
        raise SystemExit("usage: project-verify.py <raw_dir>... <core_dir> <dest_dir>")
    *raw_dirs, core_dir, dest_dir = map(Path, sys.argv[1:])
    project(raw_dirs, core_dir, dest_dir)
