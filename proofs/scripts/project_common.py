"""Shared declaration and external-template checks for Lean extraction and projection."""

import re


DECL = re.compile(
    r"^(?:@\[[^\n]+\] )?"
    r"(?:def|impl_def|structure|inductive|abbrev|instance)\s+([^\s:{(]+)",
    re.M,
)
EXTERNAL = re.compile(r"^axiom\s+([^\s:{(]+)", re.M)
WITNESS_REF = re.compile(r"(?<![\w.])witness\.(?:PhysLoc|FuncRegAllocWitness)\b(?P<instance>\.Insts\b)?")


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


def abi_symbols(core):
    return {
        symbol
        for file in ("Abi/Types.lean", "Abi/Funs.lean")
        for group in split_groups((core / file).read_text())
        for symbol in DECL.findall(group)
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


def check_external_models(model_dir, templates):
    """Report every requested external absent from its hand-written slice model."""
    missing = []
    for template in templates:
        model = model_dir / (template.name.removesuffix("_Template.lean") + ".lean")
        source = model.read_text()
        for name in EXTERNAL.findall(template.read_text()):
            if not re.search(rf"^(?:def|structure|abbrev|inductive) {re.escape(name)}( |$)", source, re.M):
                missing.append(f"extract.sh: proofs/BeamcCore/{model_dir.name}/{model.name} does not define {name}")
    if missing:
        raise SystemExit("\n".join(missing))


if __name__ == "__main__":
    from pathlib import Path
    import sys

    model_dir, *templates = map(Path, sys.argv[1:])
    check_external_models(model_dir, templates)
