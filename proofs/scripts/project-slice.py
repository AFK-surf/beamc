"""Link a generated slice against the canonical translations of the types it uses.

Usage: project-slice.py <generated BeamcCore/<Dir>> <proofs/BeamcCore> <destination> <namespace>

Used for `reflect` (`beam::take_reflection_chunks`). Such a slice translates every type its
functions (and any opaque calls) mention. Those types
already have one canonical translation in a stage slice; a second one would be a different Lean
type. So every generated type declaration that a stage slice already declares is dropped (after
checking it has the same shape), and every use of such a type is qualified with the namespace
of its canonical declaration. What remains are the orchestration's own declarations: the two
traits it is generic over and the function itself. The opaque stage calls stay unqualified:
the slice's hand-written `FunsExternal.lean` defines them (as the stage slices' functions).
"""

from pathlib import Path
import re
import sys

from project_common import EXTERNAL

generated, core, destination = map(Path, sys.argv[1:4])
NAMESPACE = sys.argv[4]
SLICE_DIR = generated.name

declaration = re.compile(
    r"^(?:@\[[^\n]+\]\s*\n?)?(?:def|structure|inductive|abbrev|opaque)(?:[ \t]+|\n[ \t]+)([^\s:{(]+)",
    re.M,
)

# (directory, files, namespace), in order of preference when a name is declared twice
# (`CompileError` is translated by both the Beam and the Opt slices; every stage but decoding
# uses Opt's, and `FunsExternal.lean` converts the decoder's).
SOURCES = [
    ("Opt", ("Types.lean", "StagesTypes.lean"), "BeamcCore.Opt"),
    ("Mach", ("Types.lean",), "BeamcCore.Mach"),
    ("Lift", ("Types.lean", "TypesExternal.lean"), "BeamcCore.Lift"),
    ("Beam", ("Types.lean", "TypesExternal.lean"), "beamc_core"),
    ("Encode", ("Types.lean",), "beamc_core"),
    ("Abi", ("Types.lean",), "beamc_core"),
    ("Verify", ("Types.lean", "TypesExternal.lean"), "BeamcCore.Verify"),
    ("Attach", ("Types.lean",), "BeamcCore.Attach"),
    # `mach_verify::cert` types: the certcheck slice reaches them through `check_func_struct`;
    # a second translation would clash on Aeneas' global `instDiscriminant*` names (`VLoc`).
    ("MachVerify", ("Types.lean",), "BeamcCore.MachVerify"),
]


def chunks(text):
    return [c for c in re.split(r"(?=^/--)", text, flags=re.M) if c.strip()]


def shape(chunk, name):
    """The declaration text, whitespace-normalized and with namespace qualifiers removed (the
    stage slices' projections qualify the types they reuse from another slice)."""
    m = re.search(r"^(?:structure|inductive|def|abbrev) " + re.escape(name) + r"\b", chunk, re.M)
    body = chunk[m.start():] if m else chunk
    # The last declaration of a file carries the file's closing `end <namespace>`.
    body = re.sub(r"\nend [\w.]+\s*$", "\n", body)
    body = re.sub(r"(?<![\w.])(?:beamc_core|BeamcCore\.\w+)\.", "", body)
    return " ".join(body.split())


IMPORTS = {
    "Opt": "BeamcCore.Opt.Stages",
    "Mach": "BeamcCore.Mach.Funs",
    "Lift": "BeamcCore.Lift.Funs",
    "Beam": "BeamcCore.Beam.Funs",
    "Encode": "BeamcCore.Encode.Types",
    "Abi": "BeamcCore.Abi.Funs",
    "Verify": "BeamcCore.Verify.Funs",
    "Attach": "BeamcCore.Attach.Funs",
    "MachVerify": "BeamcCore.MachVerify.Funs",
}

canonical = {}  # name -> (namespace, shape)
home = {}  # name -> directory of its canonical declaration
for directory, files, namespace in SOURCES:
    if directory == SLICE_DIR:
        continue
    for filename in files:
        path = core / directory / filename
        if not path.exists():
            continue
        for chunk in chunks(path.read_text()):
            for name in declaration.findall(chunk):
                if name not in canonical:
                    canonical[name] = (namespace, shape(chunk, name))
                    home[name] = directory


def split_file(path):
    text = path.read_text()
    header, body = text.split("\nnamespace " + NAMESPACE + "\n", 1)
    if not body.endswith("end " + NAMESPACE + "\n"):
        raise SystemExit(f"{path.name}: unexpected namespace boundary")
    return header, body.removesuffix("end " + NAMESPACE + "\n")


IDENT = re.compile(r"(?<![\w.«])[A-Za-z_][\w]*(?:\.[A-Za-z_][\w]*)*")


def qualify_lines(chunk, repl):
    """Qualify the names of `chunk` with `repl`, keeping Lean's layout: a qualifier lengthens its
    line, so a continuation line aligned under a token after it (`| … => let i ← …` then `ok …`)
    is moved right by as much as that token moved. Each line is shifted relative to the nearest
    preceding line that is less indented (its parent): the parent's new column of the line's
    original indentation."""
    out = []
    parents = []  # (original indent, original line, new line, original -> new column, shift)
    for line in chunk.split("\n"):
        if not line.strip():
            out.append(line)
            continue
        indent = len(line) - len(line.lstrip(" "))
        while parents and parents[-1][0] >= indent:
            parents.pop()
        shift = 0
        if parents and re.match(r"\S", parents[-1][1][indent:indent + 1]) and \
                parents[-1][1][indent - 1:indent] in (" ", "\t"):
            # aligned under a token of its parent: keep it aligned
            shift = parents[-1][3](indent) - indent
        elif parents:
            # otherwise keep the parent's own shift (a nested block moves with its parent)
            shift = parents[-1][4]
        pieces, cols, last, grown = [], [], 0, 0
        for m in IDENT.finditer(line):
            new = repl(m)
            pieces.append(line[last:m.start()])
            pieces.append(new)
            last = m.end()
            if len(new) != len(m.group(0)):
                grown += len(new) - len(m.group(0))
                cols.append((m.end(), grown))
        pieces.append(line[last:])
        new_line = " " * shift + "".join(pieces)

        def to_new(c, cols=tuple(cols), shift=shift):
            g = 0
            for end, total in cols:
                if end <= c:
                    g = total
            return c + shift + g

        out.append(new_line)
        parents.append((indent, line, new_line, to_new, shift))
    return "\n".join(out)


template = generated / "FunsExternal_Template.lean"
externals = set(EXTERNAL.findall(template.read_text())) if template.exists() else set()
model = core / SLICE_DIR / "FunsExternal.lean"
implemented = set(declaration.findall(model.read_text())) if model.exists() else set()
if externals != implemented:
    raise SystemExit(
        f"{SLICE_DIR} externals: generated " + ", ".join(sorted(externals))
        + " but FunsExternal.lean defines " + ", ".join(sorted(implemented))
    )

# Every name the slice declares itself (a constructor of a canonical type is qualified like
# its type, but a fresh function named under such a type, e.g. a derived `...Insts...eq`, is not).
fresh = set()
for filename in ("Types.lean", "Funs.lean"):
    fresh |= set(declaration.findall((generated / filename).read_text()))

used = set()
outputs = {}
for filename in ("Types.lean", "Funs.lean"):
    header, body = split_file(generated / filename)
    kept = []
    for chunk in chunks(body):
        names = declaration.findall(chunk)
        if filename == "Types.lean" and names and all(n in canonical for n in names):
            for n in names:
                ns, canon = canonical[n]
                if canon != shape(chunk, n):
                    raise SystemExit(f"{SLICE_DIR} type {n} differs from its canonical translation in {ns}")
            continue
        if any(n in canonical for n in names):
            raise SystemExit(f"{SLICE_DIR} declaration group mixes canonical and fresh symbols: {names}")
        # Do not qualify the declared names themselves nor the opaque stage calls.
        protected = set(names) | externals
        # In Lean 4, declaring `pfx.rest` shadows a top-level `rest` in the same namespace
        # (e.g. `ssa_sym.ssa.type_test_code` calling `ssa.type_test_code` becomes self-recursive).
        shadowed = {
            ".".join(parts[i:])
            for n in names
            for parts in (n.split("."),)
            for i in range(1, len(parts))
            if ".".join(parts[i:]) in fresh
        } - protected
        def repl(m, protected=protected, shadowed=shadowed):
            name = m.group(0)
            if name in protected:
                return name
            if name in canonical:
                used.add(home[name])
                return canonical[name][0] + "." + name
            # A constructor (or field) of a canonical type: `mach.MachOp.Label`.
            owner = name.rsplit(".", 1)[0] if "." in name else ""
            if owner in canonical and name not in fresh:
                used.add(home[owner])
                return canonical[owner][0] + "." + name
            if name in shadowed:
                return NAMESPACE + "." + name
            return name
        chunk = qualify_lines(chunk, repl)
        kept.append("\n".join(line.rstrip() for line in chunk.rstrip().splitlines()))
    if filename == "Funs.lean":
        if model.exists():
            header = header.replace(
                f"public import BeamcCore.{SLICE_DIR}.Types\n",
                f"public import BeamcCore.{SLICE_DIR}.Types\npublic import BeamcCore.{SLICE_DIR}.FunsExternal\n",
            )
    outputs[filename] = (header, kept)

# The Types module imports the canonical slices whose types the slice uses; a slice with a
# hand-written `FunsExternal.lean` imports what that model needs itself.
types_header, types_kept = outputs["Types.lean"]
outputs["Types.lean"] = (
    types_header.replace(
        "public import Aeneas\n",
        "".join(f"public import {IMPORTS[d]}\n" for d in sorted(used)) or "public import Aeneas\n",
    ),
    types_kept,
)
for filename, (header, kept) in outputs.items():
    (destination / filename).write_text(
        header.rstrip() + "\n\nnamespace " + NAMESPACE + "\n\n"
        + "\n\n".join(kept) + ("\n\n" if kept else "") + "end " + NAMESPACE + "\n"
    )
