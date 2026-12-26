#!/usr/bin/env python3
"""Which extracted functions the programs of `scripts/stage-diff.py` execute, and which none does
(`U-AENEAS-BREADTH`).

  stage-cover.py --dir D [--programs L...] [--each] [--reach R [--out F.tsv | --check F.tsv]]

The execution is measured in Rust: `beamc-fuzz-helper stage-cover`, built with `-C instrument-coverage`, runs on
each program the stages the Lean runner runs, on the same inputs, and counts nothing else. That a function
runs in Lean where it runs in Rust is inferred (the extraction keeps the calls, and `stage-diff.py` finds the
stages' values equal), not counted in Lean.

An extracted function is found by the Rust path in its `/-- [path] -/` comment. The result has, per slice, the
functions executed and not, and the share of their code regions executed. A function counts as executed when a program entered it, whatever branches it took.
Rust's coverage has no function for a constant or a derived
impl (`constant`, `derived`); any other it has none for is `unmatched`. `--each` also prints how many functions each
program adds to those before it.

`--reach R` sorts what was not executed, or is unmatched, by who can reach it. R is written by `CERT_REACH_OUT=R lake env lean
DiffFuzzMain/CertReach.lean` in `proofs/`. A function's scope is the first of these that reaches it:
  certified  the certified build in the mode `Stmt.endToEnd` speaks of
  cut        the certified build with CUT_SWITCH, which that statement excludes
  default    the default build
  none       none of them
The state `guarded` is that of a function the certified build cannot run, for the reason `scripts/stage-guarded.tsv` gives in each of its
modes that reaches it: with CUT_SWITCH `check_program_cut` runs in place of the linear check, so a reason of one may not hold in the other.
One with a reason in only one of the two keeps its state, and its scope is the mode without one.
The state `orch-diff` is that of a function only the runs of `scripts/orch-diff.py` execute: it compares the program or refusal
`compile_program_with` gives, and with it what these functions answer.
Exit 4: the certified x86-64 route executes a function R does not have, other than UNDER_DECLARED, or stage-guarded.tsv is wrong.
`--out F` writes them all, `--check F` compares them with F (scripts/stage-uncovered.tsv) and exits 3 if they differ.
F names the trees it was measured on; `--check` does not compare that line: other code may give the same list.
Needs `llvm-profdata`, `llvm-cov` and `llvm-cxxfilt` of rustc's LLVM version on PATH.
"""
import argparse, collections, glob, importlib.util, json, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rust_debug import ROOT  # noqa: E402

spec = importlib.util.spec_from_file_location("stage_diff", os.path.join(ROOT, "scripts/stage-diff.py"))
stage_diff = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stage_diff)
orch_diff = stage_diff.orch_diff

HEAD = re.compile(r"/-- \[([^\]]+(?:\][^\n\]]+)*)\](?::[^\n]*)?\n(?:[^/]|/(?!-))*?-/\s*(?:@\[[^\]]*\]\s*)*"
                  r"(?:(?:noncomputable|partial|irreducible)\s+)*(def|irreducible_def|opaque|inductive|structure|abbrev)\s+(\S+)")


# Derived impls: rustc instruments none of them.
DERIVED = re.compile(r"<.* as (?:core::(?:clone::Clone|cmp::(?:PartialEq|Eq|PartialOrd|Ord)|default::Default|fmt::Debug|marker::\w+)).*>::\w+$")


# What the certified route executes and Lean does not have: the validator calls these through `encode::native::cold_copies`'s
# `Sites::with_tables` and `Sites::sync`, which Lean only declares.
UNDER_DECLARED = {"<beamc_core::encode::native::flow::Flow>::new",
                  *(f"beamc_core::encode::native::flow::{f}" for f in ("bind_pos", "label_of", "label_positions"))}


# `const fn`s that make a table when the compiler is built: `stage-diff.py`'s stage `strict_table` compares the table.
IN_TABLE = {f"beamc_core::mach_verify::linear::table::{f}" for f in ("e", "framed", "opt")}


MEASURED = "# Measured on the git trees: "


def executed(path):
    """The path to look for in Rust's coverage: a closure runs in its function, and the nested functions of one name that
    `direct_bif`'s macro makes (`find#3`) are one there: `--tables` runs them all."""
    path = path.replace("BeamcCore.Opt.", "")
    m = re.match(r"<\{?(.*?)\}?::\{closure.*>::\w+$", path)
    if m:
        path = re.sub(r"\}::(\w+)::\{impl .*", r">::\1", "<" + m[1]) if "}::" in m[1] else m[1]
    return re.sub(r"#\d+$", "", path)


def lean_path(path):
    """`a::{a::T}::f` -> `<a::T>::f`, `a::{impl a::Tr<X> for a::T}::f` -> `<a::T as a::Tr<X>>::f`."""
    path = re.sub(r"\s+", " ", path)
    m = re.match(r"(?:[\w:]*::)?\{(?:impl (.+?) for )?(.+)\}::(.+)$", path)
    if not m:
        return path
    trait, ty, rest = m.groups()
    return f"<{ty} as {trait}>::{rest}" if trait else f"<{ty}>::{rest}"


def rust_path(name):
    """A demangled name without its type arguments' instance and closure parts."""
    return re.sub(r"::<[^<>]*(?:<[^<>]*>[^<>]*)*>$", "", re.sub(r"::\{closure[^}]*\}.*$", "", name))


def bare(path):
    """Generic arguments off, for the paths that name them differently."""
    prev = None
    while prev != path:
        prev, path = path, re.sub(r"(?<=\w)(?:::)?<[^<>]*>", "", path)
    return path


def extracted():
    """{slice: {rust path: [Lean names]}} of the extracted functions; a loop belongs to its function."""
    out = collections.defaultdict(dict)
    for p in sorted(glob.glob(os.path.join(ROOT, "proofs/BeamcCore/**/*.lean"), recursive=True)):
        rel = os.path.relpath(p, os.path.join(ROOT, "proofs/BeamcCore"))
        if "External" in rel or "Types" in rel:
            continue
        name = os.path.dirname(rel) + ("" if rel.endswith("/Funs.lean") else "/" + os.path.basename(rel)[:-5])
        text = open(p, encoding="utf-8").read()
        space = re.search(r"^namespace (\S+)", text, re.M)[1]
        for path, form, lean in HEAD.findall(text):
            if form in ("def", "irreducible_def"):
                out[name].setdefault(lean_path(path), []).append(f"{space}.{lean}")
    return out


def trees():
    """The git trees of the code measured, `+` after one with changes that are not committed."""
    git = lambda *w: subprocess.run(["git", *w], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
    return ", ".join(f"{d} {git('rev-parse', 'HEAD:' + d)}{'+' * bool(git('status', '--porcelain', '--', d))}"
                     for d in ("crates/beamc-core", "proofs/BeamcCore"))


def build(a):
    env = {**os.environ, "CARGO_TARGET_DIR": f"{a.dir}/target", "RUSTFLAGS": "-C instrument-coverage --cfg coverage_run",
           "LLVM_PROFILE_FILE": f"{a.dir}/build.profraw"}  # the build scripts are instrumented too
    subprocess.run(["cargo", "build", "--locked", "-q", "--release", "--features", "stages"], check=True, env=env, cwd=os.path.join(ROOT, "tools/diff-fuzz/beamc-fuzz-helper"))
    return f"{a.dir}/target/release/beamc-fuzz-helper"


def functions(helper, profile):
    """{rust path: (executed, regions executed, regions)} of beamc-core"""
    got = json.loads(subprocess.run(["llvm-cov", "export", "-skip-expansions", "-instr-profile", profile, helper],
                                    check=True, capture_output=True, text=True).stdout)["data"][0]["functions"]
    names = subprocess.run(["llvm-cxxfilt"], input="\n".join(f["name"].split(":")[-1] for f in got), check=True,
                           capture_output=True, text=True).stdout.splitlines()
    out = {}
    for f, name in zip(got, names):
        if "beamc_core" not in name:
            continue
        # a region is (line, column, end line, end column, count, file, expanded file, kind); kind 0 is code
        spans = {tuple(r[:4]): r[4] for r in f["regions"] if r[7] == 0}
        run, known = out.get(rust_path(name), (False, {}))
        out[rust_path(name)] = (run or f["count"] > 0, {s: known.get(s, 0) + spans.get(s, 0) for s in {**known, **spans}})
    return {k: (run, sum(c > 0 for c in s.values()), len(s)) for k, (run, s) in out.items()}


def orchestration(a, helper):
    """`functions` of `compile_program_with` over the programs that `orch-diff.py` compares."""
    raws, profile = [], f"{a.dir}/orch.profdata"
    for i, line in enumerate(open(os.path.join(ROOT, "scripts/orch-programs.txt"))):
        if line.split() and not line.startswith("#"):
            raws.append(f"{a.dir}/orch{i}.profraw")
            subprocess.run([helper, "orch-trace"] + [orch_diff.module_path(w) for w in line.split()], check=True, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, env={**os.environ, "LLVM_PROFILE_FILE": raws[-1]})
    subprocess.run(["llvm-profdata", "merge", "-sparse", *raws, "-o", profile], check=True)
    for raw in raws:
        os.remove(raw)
    return functions(helper, profile)


def measure(a, helper, name, flags):
    """`functions` over all the programs."""
    profile = f"{a.dir}/{name}.profdata"
    if os.path.exists(profile):
        os.remove(profile)
    seen = 0
    for line in [l for p in a.programs for l in open(p)]:
        if not line.split() or line.startswith("#"):
            continue
        options, words = stage_diff.split_line(line)
        raw = f"{a.dir}/run.profraw"
        subprocess.run([helper, "stage-cover"] + flags + options + [orch_diff.module_path(w) for w in words], check=True,
                       env={**os.environ, "LLVM_PROFILE_FILE": raw})
        subprocess.run(["llvm-profdata", "merge", "-sparse", raw] + [profile] * os.path.exists(profile) + ["-o", profile + ".new"], check=True)
        os.replace(profile + ".new", profile)
        if a.each and not flags:
            now = sum(run for run, _, _ in functions(helper, profile).values())
            print(f"  {now:5} (+{now - seen}) {line.strip()}", flush=True)
            seen = now
    return functions(helper, profile)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dir", required=True)
    ap.add_argument("--programs", nargs="+", default=[os.path.join(ROOT, f"scripts/stage-programs{s}.txt") for s in ("", "-slow")])
    ap.add_argument("--reach")
    ap.add_argument("--out")
    ap.add_argument("--check")
    ap.add_argument("--each", action="store_true")
    a = ap.parse_args()
    a.dir = os.path.abspath(a.dir)
    os.makedirs(a.dir, exist_ok=True)
    helper = build(a)
    rust = measure(a, helper, "all", [])
    loose = {}
    for k, v in rust.items():
        loose[bare(k)] = tuple(max(x) for x in zip(v, loose.get(bare(k), v)))
    rows, total, regions = [], collections.Counter(), []
    print(f"{'slice':22} {'functions':>9} {'executed':>9} {'not':>6} {'constant':>9} {'derived':>8} {'unmatched':>9} {'regions':>8}")
    for name, funcs in extracted().items():
        c = collections.Counter()
        for path, lean in funcs.items():
            hit = rust.get(path) or loose.get(bare(executed(path)))
            if hit is None:
                state = "constant" if re.search(r"::[A-Z][A-Z0-9_]*$", path) else "derived" if DERIVED.match(path) else "unmatched"
            else:
                state = "executed" if hit[0] else "constant" if path in IN_TABLE else "not executed"
            c[state] += 1
            if hit:
                c["done"] += hit[1]
                c["regions"] += hit[2]
                regions.append((lean, *hit[1:]))
            if state in ("not executed", "unmatched"):
                rows.append((name, state, path, lean))
        total += c
        print(f"{name:22} {len(funcs):9} {c['executed']:9} {c['not executed']:6} {c['constant']:9} {c['derived']:8} {c['unmatched']:9} {100 * c['done'] // max(1, c['regions']):7}%")
    print(f"#STAGECOVER executed {total['executed']}, not executed {total['not executed']}, constant {total['constant']}, "
          f"derived {total['derived']}, unmatched {total['unmatched']}, "
          f"regions {total['done']} / {total['regions']}")
    if not total["executed"]:
        sys.exit("stage-cover: nothing executed")
    if a.reach:
        reach = collections.defaultdict(set)
        for line in open(a.reach, encoding="utf-8"):
            mode, name = line.rstrip("\n").split("\t")
            # with the function a loop or its body is of: `f_loop.body`, `f_loop0`
            reach[mode].update((name, re.sub(r"_loop\d*(\.body)?$", "", name)))
        modes = ("certified", "cut", "default")
        # not `encode`: those runs have the production encoder in them, which Lean does not run
        orch = {bare(k) for k, v in orchestration(a, helper).items() if v[0] and "::encode::" not in k}
        guarded = collections.defaultdict(set)
        for ms, names, *_ in stage_diff.guarded():
            for m in ms.split(","):
                guarded[m].update(g.replace("<", "<beamc_core::") if g[0] == "<" else "beamc_core::" + g for g in names.split())
        if not all(reach[m] for m in modes):
            sys.exit(f"stage-cover: {a.reach} lacks a mode")
        reached = [(name, state, [m for m in modes if reach[m] & set(lean)], path) for name, state, path, lean in rows]
        rows, used = [], set()
        for name, state, ms, path in reached:
            unexplained = [m for m in ms if m != "default" and path not in guarded[m]]
            if bare(executed(path)) in orch:
                state, unexplained = "orch-diff", []
            else:
                used.update((m, path) for m in ms)
                if ms and ms[0] != "default" and not unexplained:
                    state = "guarded"
            rows.append((name, state, (unexplained or ms or ["none"])[0], path))
        rows.sort()
        if lost := {(m, path) for m in guarded for path in guarded[m]} - used:
            print("stage-cover: stage-guarded.tsv names what is executed, not extracted or not reached in that mode:", *sorted(lost))
            sys.exit(4)
        # what the certified route executes for x86-64 has to be in `certified`, or the walk left out a branch wrongly
        ran = {bare(k) for k, v in measure(a, helper, "certified", ["--certified"]).items() if v[0]}
        copies = collections.defaultdict(set)  # a function two slices translate has a Lean name in each
        for funcs in extracted().values():
            for path, lean in funcs.items():
                copies[bare(path)].update(lean)
        lost = sorted(path for path in ran & set(copies) if not reach["certified"] & copies[path])
        print(f"  the certified route executes {len(ran)} functions; not in {a.reach}: {len(lost)}")
        if set(lost) != UNDER_DECLARED:
            print("\n".join(f"    {f}" for f in sorted(set(lost) ^ UNDER_DECLARED)[:40]))
            print("stage-cover: they are not the ones UNDER_DECLARED names")
            sys.exit(4)
        inside = [(n, m) for lean, n, m in regions if reach["certified"] & set(lean)]
        print(f"  of the code regions of the functions in scope `certified`, {sum(n for n, _ in inside)} of {sum(m for _, m in inside)} are executed")
        for (state, scope), n in sorted(collections.Counter(r[1:3] for r in rows).items()):
            print(f"  {state}, {scope}: {n}")
        text = ("# Extracted functions no program of scripts/stage-programs*.txt executes; written by scripts/stage-cover.py, which says\n"
                "# what the columns are. Constants and derived impls are not listed.\n"
                f"{MEASURED}{trees()}\n")
        text += "".join("\t".join(r) + "\n" for r in [("slice", "state", "scope", "function"), *rows])
        if a.out:
            with open(a.out, "w") as f:
                f.write(text)
        if a.check:
            old, new = ({l for l in t.splitlines() if not l.startswith(MEASURED)} for t in (open(a.check).read(), text))
            for mark, lines in ("-", old - new), ("+", new - old):
                for line in sorted(lines)[:20]:
                    print(f"  {mark} {line}")
            if old != new:
                print(f"stage-cover: {a.check} is not current: {len(old - new)} lines gone, {len(new - old)} new")
                sys.exit(3)


if __name__ == "__main__":
    main()
