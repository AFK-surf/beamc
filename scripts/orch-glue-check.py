#!/usr/bin/env python3
"""Each definition of `proofs/BeamcCore/Orch/FunsExternal.lean` is the extracted translation of the Rust
function it stands for (`META-EXTRACT-ORCH`). Text only, no Lean; `scripts/orch-diff.py` is the run.

The orch slice translates `compile_program_with` with its stage calls `--opaque`, and that hand-written
file says what each of them is. Required:
* the stage definitions are exactly the `--opaque` paths of `extract_orch` (`proofs/scripts/extract.sh`);
* each is `def P := BeamcCore.<Slice>.P`, the same path P, or the wrapper that calls it once with its own
  parameters in order, returns `Ok` unchanged and copies `CompileError` field by field;
* that slice has one definition of P, headed with the Rust path it was translated from;
* anything else is one of the named `String` models, the same name at the root or in the Opt slice.
exit: 0 good, 1 not.
"""
import glob, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
GLUE = "proofs/BeamcCore/Orch/FunsExternal.lean"
MODELS = {
    "alloc.string.String.Insts.CoreCloneClone.clone": "BeamcCore.Opt.",
    "alloc.string.String.Insts.CoreConvertFromShared0Str.from": "_root_.",
    "alloc.string.String.Insts.CoreCmpPartialEqString.eq": "_root_.",
}
CLONE = re.compile(r"crate::ssa::\{impl core::clone::Clone for crate::ssa::(\w+)\}")
WRAPPER = re.compile(
    r"(?P<params>(?:\(\w+ : [^()]*(?:\([^()]*\)[^()]*)*\) )*): Result \(core\.result\.Result .+ BeamcCore\.Opt\.CompileError\) := do "
    r"let r ← (?P<target>[\w.]+)(?P<args>(?: \w+)*) match r with "
    r"\| \.Ok (?P<ok>\w+) => ok \(\.Ok (?P=ok)\) "
    r"\| \.Err e => ok \(\.Err \{ stage := e\.stage, message := e\.message \}\)")


def lean_name(path):
    """The Lean name and the Rust heading of an `--opaque` path."""
    m = CLONE.fullmatch(path)
    if m:
        t = m.group(1)
        return f"ssa.{t}.Insts.CoreCloneClone.clone", f"beamc_core::ssa::{{impl core::clone::Clone for beamc_core::ssa::{t}}}::clone"
    return path.removeprefix("crate::").replace("::", "."), path.replace("crate::", "beamc_core::", 1)


def opaque_paths(extract):
    body = re.search(r"^extract_orch\(\) \{\n(.*?)^\}", extract, re.S | re.M).group(1)
    return [m.group(1) or m.group(2) for m in re.finditer(r"--opaque (?:'([^']+)'|(\S+))", body)]


def code(text):
    """Lean source without its comments, read from the left as Lean does: `--` to the end of the line, `/-` to its own
    `-/`, one inside another. (A string literal would be read wrong; `definitions` takes no `"`.)"""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth:
            if two == "-/":
                depth, i = depth - 1, i + 1
                out.append(" ")
            i += 1
        elif two == "--":
            i = (text + "\n").index("\n", i)
        else:
            out.append(text[i])
            i += 1
    return "".join(out) + " /-" * depth


def definitions(glue):
    """{name: the rest of the definition, on one line} and what is neither a definition nor the file's frame"""
    text = code(glue)
    head, _, body = text.partition("namespace BeamcCore.Orch")
    body, _, tail = body.partition("end BeamcCore.Orch")
    parts = re.split(r"^(?=\S)", body, flags=re.M)
    defs, bad = {}, []
    for line in head.split("\n") + tail.split("\n"):
        if not re.fullmatch(r"\s*|module|public import BeamcCore\.[\w.]+|@\[expose\] public section|open Aeneas Aeneas\.Std Result", line):
            bad.append(f"unexpected outside the namespace: {line.strip()}")
    for p in parts:
        p = " ".join(p.split())
        if not p:
            continue
        m = re.match(r"def (\S+) (.*)", p)
        if not m or m.group(1) in defs or '"' in p or "/-" in p:
            bad.append(f"not one plain definition: {p[:90]}")
        else:
            defs[m.group(1)] = m.group(2)
    return defs, bad


def slice_headings(directory):
    """{name: the headings of its definitions} over a slice's files"""
    out = {}
    for f in sorted(glob.glob(os.path.join(ROOT, "proofs", directory, "*.lean"))):
        for m in re.finditer(r"(?:/-- \[([^\n]*)\]:?((?:(?!-/).)*)-/\n)?(?:@\[[^\n]*\]\n)?(?:noncomputable )?def ([^\s:({\[]+)", open(f).read(), re.S):
            out.setdefault(m.group(3), []).append(m.group(1))
    return out


def check(glue, opaque, headings):
    defs, bad = definitions(glue)
    want = dict(map(lean_name, opaque))
    if len(want) != len(opaque):
        bad.append("extract_orch names a path twice")
    for n in sorted(set(want) - set(defs)):
        bad.append(f"{n}: --opaque in extract_orch, no definition")
    for n, body in defs.items():
        if n in MODELS:
            if body != f":= {MODELS[n]}{n}":
                bad.append(f"{n}: is not {MODELS[n]}{n}")
            continue
        if n not in want:
            bad.append(f"{n}: defined, but not --opaque in extract_orch")
            continue
        alias = re.fullmatch(r":= ([\w.]+)", body)
        wrap = WRAPPER.fullmatch(body)
        if alias:
            target = alias.group(1)
        elif wrap:
            target = wrap.group("target")
            params = re.findall(r"\((\w+) : ", wrap.group("params"))
            if params != wrap.group("args").split() or len(set(params)) != len(params):
                bad.append(f"{n}: calls the stage with {wrap.group('args').split()}, its parameters are {params}")
        else:
            bad.append(f"{n}: neither the stage function nor the CompileError wrapper")
            continue
        m = re.fullmatch(r"(?:BeamcCore\.(\w+)|(beamc_core))\." + re.escape(n), target)
        if not m:
            bad.append(f"{n}: is {target}, another path")
            continue
        found = headings(f"BeamcCore/{m.group(1) or 'Beam'}").get(n, [])
        if found != [want[n]]:
            bad.append(f"{n}: {target} is not the one translation of {want[n]} (headings {found})")
    return bad


def self_test(glue, opaque, headings):
    """One change each; every one must be refused."""
    stage = "BeamcCore.Verify.encode.verify.verify_encoded_layout"
    changes = [
        ("another function of the same type", f":= {stage}\n", f":= {stage}_other\n"),
        ("the uncertified validator", ":=\n  " + stage + "_certified", ":=\n  " + stage),
        ("another slice", "BeamcCore.Mach.mach.select_and_validate_mode", "BeamcCore.MachVerify.mach.select_and_validate_mode"),
        ("arguments swapped", "check_narrow prog lifted certified", "check_narrow lifted prog certified"),
        ("a constant argument", "check_fragment modules certified", "check_fragment modules true"),
        ("a refusal accepted", "| .Err e => ok (.Err { stage := e.stage, message := e.message })\n\n/-- `beam::take", "| .Err e => ok (.Ok ())\n\n/-- `beam::take"),
        ("the fields swapped", "stage := e.stage, message := e.message", "stage := e.message, message := e.stage"),
        ("a definition missing", "def opt.wf.check_function := BeamcCore.Opt.opt.wf.check_function\n", ""),
        ("one more definition", "end BeamcCore.Orch", "def opt.other := BeamcCore.Opt.opt.other\n\nend BeamcCore.Orch"),
        ("an axiom", "end BeamcCore.Orch", "axiom a : False\n\nend BeamcCore.Orch"),
        ("an attribute", "def opt.optimize_program", "@[implemented_by other]\ndef opt.optimize_program"),
        ("an instance after the namespace", "end BeamcCore.Orch", "end BeamcCore.Orch\ninstance : Inhabited Nat := ⟨1⟩"),
        ("code between two line comments that look like a block", "end BeamcCore.Orch", "-- /-\naxiom a : False\n-- -/\n\nend BeamcCore.Orch"),
        ("code after a nested block", "end BeamcCore.Orch", "/- a /- b -/ c -/ axiom a : False\n\nend BeamcCore.Orch"),
        ("another String model", ":=\n  _root_.alloc.string.String.Insts.CoreCmpPartialEqString.eq", ":= fun _ _ => ok true"),
    ]
    for what, old, new in changes:
        if old not in glue:
            sys.exit(f"orch-glue-check self-test: {what}: the text to change is gone")
        if not check(glue.replace(old, new, 1), opaque, headings):
            sys.exit(f"orch-glue-check self-test: {what}: accepted")
    if not check(glue, opaque + ["crate::opt::other"], headings) or not check(glue, opaque[1:], headings):
        sys.exit("orch-glue-check self-test: another --opaque list accepted")
    return len(changes) + 2


def main():
    glue = open(os.path.join(ROOT, GLUE)).read()
    opaque = opaque_paths(open(os.path.join(ROOT, "proofs/scripts/extract.sh")).read())
    cache = {}

    def headings(directory):
        if directory not in cache:
            cache[directory] = slice_headings(directory)
        return cache[directory]

    bad = check(glue, opaque, headings)
    for b in bad:
        print(f"{GLUE}: {b}")
    if bad:
        sys.exit(1)
    n = self_test(glue, opaque, headings)
    print(f"orch-glue-check: {len(opaque)} stage functions and {len(MODELS)} String models are their own translations; {n} changes refused")


if __name__ == "__main__":
    main()
