#!/usr/bin/env python3
"""The headline theorem's whole proof, checked again by two kernels that are not Lean's C++ one
(`U-LEAN-RECHECK`, `TCB-LEAN`). `#print axioms` does not do this: it reports no axiom for a false theorem put into the
environment without the kernel (`scripts/kernel-recheck-controls.lean.txt`).

  cd proofs && lake build <the module that declares the theorem>
  python3 scripts/kernel-recheck.py --dir D [--tools T] [--keep]

The theorem and its statement are the `headline` row of `BeamcProofs/Top/General.stages.tsv`. `leanexport`
(in the Lean toolchain) writes the theorem and every declaration it uses, down to Lean's and Mathlib's, as
text; nothing of the `.olean` files is trusted after that. They have to be the ones of these sources
(`lake build --no-build`). Then:
  * the export holds the theorem, stated as exactly that constant, and no axiom but propext,
    Classical.choice and Quot.sound, both read from the export;
  * nanoda and con-ron accept every declaration of it, and their counts are the export's;
  * the controls: both accept `Controls.accepted`; both refuse, for the type of the proof, `Controls.refused`
    and the real export with the theorem's proof replaced by another one; the axiom check refuses
    `Controls.namesake`, which nanoda accepts; and exporting a name that does not exist fails.

The checkers are built once from the commits below into T (default ~/.cache/shelf/lean-kernels-<commits>)
and run offline after that. The toolchain's own nanoda (0.4.17) overflows its stack on this proof, and its
con-ron refuses `Controls.accepted`; so a change of a commit has to pass the controls again, as every
run does.
Only this theorem's closure is checked: a theorem nothing in it uses (`BeamcProofsExtra`) is not.
exit: 0 checked; 3 refused, or the wrong theorem or axioms; 2 not checked (no current build, no export, no
checker, a control that failed for another reason).
"""
import argparse, collections, json, os, re, shutil, subprocess, sys, time

PROOFS = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
# nanoda: a third party's, in Rust. con-ron: in Rust, by the Lean organisation, ported from con-leche, a checker
# written in Lean; the authors state a proof that con-leche accepts no proof of `False`. Neither is Lean's C++
# kernel; both read the same export, so `leanexport` is common to them. Only con-ron compares the statements of
# the three axioms with the standard ones: nanoda allows them by name.
CHECKERS = {
    "nanoda": ("https://github.com/ammkrn/nanoda_lib", "7aa17cf6d5aca6a298db935f5a317076db2d1e25", "nanoda_bin"),
    "con-ron": ("https://github.com/leanprover/con-ron", "204009c7a601a060ccbbfb5c823013f36bf48591", "con-ron"),
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONTROLS = "KernelRecheck.Controls"
JOBS = min(12, os.cpu_count() or 1)


class NotChecked(Exception):
    pass


class Refused(Exception):
    pass


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def tools(where):
    """The checkers' binaries, built from their commits if they are not there yet."""
    out = {}
    for name, (url, commit, binary) in CHECKERS.items():
        src = os.path.join(where, name)
        path = os.path.join(src, "target/release", binary)
        if not os.path.exists(path):
            os.makedirs(src, exist_ok=True)
            for cmd in (["git", "init", "-q"], ["git", "fetch", "-q", "--depth", "1", url, commit],
                        ["git", "checkout", "-q", "--detach", "FETCH_HEAD"], ["cargo", "build", "-q", "--release", "--locked"]):
                p = run(cmd, cwd=src)
                if p.returncode:
                    raise NotChecked(f"{name}: {' '.join(cmd)}: {p.stderr.strip()[-400:]}")
        head = run(["git", "rev-parse", "HEAD"], cwd=src).stdout.strip()
        if head != commit or run(["git", "status", "--porcelain", "-uno"], cwd=src).stdout.strip():
            raise NotChecked(f"{name}: {src} is not a clean {commit}")
        out[name] = path
    return out


def export(modules, theorem, path, env):
    """`leanexport` exits 0 after a panic (an unknown name), with an export of nothing: any message fails."""
    with open(path, "w") as f:
        p = subprocess.run(["lake", "env", "leanexport", *modules, "--", theorem], cwd=PROOFS, stdout=f,
                           stderr=subprocess.PIPE, text=True, env=env)
    if p.returncode or p.stderr.strip():
        raise NotChecked(f"leanexport {theorem}: exit {p.returncode}: {p.stderr.strip()[:400]}")


KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")


def read(path):
    """The export's names, its declarations by kind, and what the checkers are to count. A name is the tuple of
    its parts: joined with dots, an axiom whose one part is `Classical.choice` reads as the standard one."""
    names, count, axioms, theorems, consts = {0: ()}, collections.Counter(), [], {}, {}
    with open(path, encoding="utf-8") as f:
        for line in f:
            if line.startswith('{"in":'):
                d = json.loads(line)
                part = d["str"] if "str" in d else d["num"]
                names[d["in"]] = (*names[part["pre"]], part["str"] if "str" in d else part["i"])
            elif line.startswith('{"const":'):
                d = json.loads(line)
                consts[d["ie"]] = (d["const"]["name"], d["const"]["us"])
            else:
                kind = line[2:line.index('"', 2)]
                if kind not in KINDS:
                    continue
                d = json.loads(line)[kind]
                count[kind] += 1
                if kind == "axiom":
                    axioms.append(d["name"])
                elif kind == "thm":
                    theorems[d["name"]] = (d["type"], d["value"])
                elif kind == "inductive":
                    for part in ("types", "ctors", "recs"):
                        count["inductive " + part] += len(d[part])
                    count["unsafe"] += any(t["isUnsafe"] for t in d["types"])
                elif kind in ("def", "opaque"):
                    count["unsafe"] += d["safety"] != "safe" if kind == "def" else d["isUnsafe"]
    records = sum(count[k] for k in KINDS)
    each = records - count["inductive"] + sum(count["inductive " + p] for p in ("types", "ctors", "recs"))
    return {"names": names, "count": count, "axioms": [names[a] for a in axioms], "consts": consts,
            "theorems": {names[n]: v for n, v in theorems.items()}, "records": records, "each": each}


def parts(name):
    return tuple(name.split("."))


def expect(got, theorem, statement):
    if parts(theorem) not in got["theorems"]:
        raise Refused(f"the export has no theorem {theorem}")
    name, levels = got["consts"].get(got["theorems"][parts(theorem)][0], (None, None))
    if statement and (name is None or got["names"][name] != parts(statement) or levels):
        raise Refused(f"{theorem} is not stated as {statement}")
    allowed = {parts(a) for a in AXIOMS}
    if set(got["axioms"]) - allowed or len(got["axioms"]) != len(set(got["axioms"])):
        raise Refused(f"axioms {got['axioms']}")
    if got["count"]["unsafe"]:
        raise Refused(f"{got['count']['unsafe']} unsafe declarations")


def check(name, binary, path):
    """(accepted, how many declarations the checker says it checked, its words, seconds). A checker that neither
    accepts nor refuses (a signal, its exit code for bad usage, an export it does not support) has checked nothing."""
    t = time.time()
    if name == "nanoda":
        config = path + ".nanoda.json"
        with open(config, "w") as f:
            json.dump({"export_file_path": path, "use_stdin": False, "num_threads": JOBS, "stack_size_bytes": 4 << 30,
                       "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True, "nat_extension": True,
                       "string_extension": True, "pp_to_stdout": False, "print_axioms": False, "print_success_message": True}, f)
        p, refused = run([binary, config]), 101  # a type error is a panic
        m = re.search(r"^Checked (\d+) declarations with no errors$", p.stdout, re.M)
    else:
        p, refused = run([binary, "--verified", f"--jobs={JOBS}", path]), 1  # 2: declined; 3: bad usage or input
        m = re.search(r"accepted (\d+) declarations \(--verified\)", p.stdout + p.stderr)
    said = " ".join(l for l in (p.stdout + p.stderr).splitlines() if l.strip() and "RUST_BACKTRACE" not in l)[:300]
    if p.returncode not in (0, refused) or (p.returncode == 0) != (m is not None):
        raise NotChecked(f"{name}: exit {p.returncode}: {said}")
    return p.returncode == 0, int(m.group(1)) if m else 0, said, time.time() - t


def accept(binaries, path, got, what):
    for name, binary in binaries.items():
        ok, n, said, secs = check(name, binary, path)
        if not ok:
            raise Refused(f"{name} refuses {what}: {said}")
        # con-ron counts the export's records, nanoda each type, constructor and recursor of an inductive record
        want = got["records"] if name == "con-ron" else got["each"]
        if n != want:
            raise Refused(f"{name} checked {n} declarations of {what}, the export has {want}")
        print(f"  {name}: accepts {what}: {n} declarations, {secs:.0f} s", flush=True)


def refuse(binaries, path, theorem, what):
    """Both refuse the export for the type of a proof, con-ron naming `theorem`; not for a file they cannot read."""
    why = {"nanoda": "assertion failed: self.def_eq(", "con-ron": f"rejected: type mismatch in theorem [at theorem {theorem},"}
    for name, binary in binaries.items():
        ok, _, said, secs = check(name, binary, path)
        if ok:
            raise Refused(f"control: {name} accepts {what}")
        if why[name] not in said:
            raise NotChecked(f"control: {name} on {what}, not a type error: {said}")
        print(f"  {name}: refuses {what} ({secs:.0f} s): {said[:140]}", flush=True)


def headline():
    with open(os.path.join(PROOFS, "BeamcProofs/Top/General.stages.tsv"), encoding="utf-8") as f:
        rows = [l.rstrip("\n").split("\t") for l in f if l.startswith("headline\t")]
    if len(rows) != 1:
        raise NotChecked(f"General.stages.tsv has {len(rows)} headline rows")
    theorem, statement = rows[0][1:3]
    decl = re.compile(r"^theorem (?:[\w.']*\.)?" + re.escape(theorem.rsplit(".", 1)[1]) + r"\b", re.M)
    modules = []
    for d, _, files in os.walk(os.path.join(PROOFS, "BeamcProofs")):
        for f in files:
            if f.endswith(".lean") and decl.search(open(os.path.join(d, f), encoding="utf-8").read()):
                modules.append(os.path.relpath(os.path.join(d, f), PROOFS)[:-5].replace(os.sep, "."))
    if len(modules) != 1:
        raise NotChecked(f"{theorem} is declared in {modules}")
    return modules[0], theorem, statement


def controls(a, binaries, env):
    """The controls that need no build of the proofs."""
    os.makedirs(f"{a.dir}/KernelRecheck", exist_ok=True)
    source = f"{a.dir}/KernelRecheck/Controls.lean"
    shutil.copyfile(os.path.join(PROOFS, "scripts/kernel-recheck-controls.lean.txt"), source)
    p = run(["lake", "env", "lean", "-R", a.dir, "-o", source.replace(".lean", ".olean"), source], cwd=PROOFS)
    if p.returncode:
        raise NotChecked(f"{source}: {(p.stdout + p.stderr)[:400]}")
    env = {**env, "LEAN_PATH": a.dir}  # `lake env` keeps what is in LEAN_PATH
    good, bad = f"{a.dir}/accepted.ndjson", f"{a.dir}/refused.ndjson"
    export([CONTROLS], f"{CONTROLS}.accepted", good, env)
    got = read(good)
    expect(got, f"{CONTROLS}.accepted", None)
    if len(got["axioms"]) != len(AXIOMS):
        raise Refused(f"control: accepted uses {got['axioms']}, not the three axioms")
    accept(binaries, good, got, "Controls.accepted")
    export([CONTROLS], f"{CONTROLS}.refused", bad, env)
    if read(bad)["axioms"]:
        raise Refused("control: refused uses an axiom, so `#print axioms` would find it")
    refuse(binaries, bad, f"{CONTROLS}.forged", "Controls.refused, a false theorem with no axiom")
    export([CONTROLS], f"{CONTROLS}.namesake", bad, env)
    try:
        expect(read(bad), f"{CONTROLS}.namesake", None)
    except Refused as e:
        print(f"  this script: refuses Controls.namesake, whose axiom only prints as a standard one: {e}")
    else:
        raise Refused("control: an axiom named «Classical.choice» passes for Classical.choice")
    try:
        export([CONTROLS], f"{CONTROLS}.missing", bad, env)
    except NotChecked:
        print("  leanexport: a name that does not exist fails")
    else:
        raise Refused("control: exporting a name that does not exist passed")


def compact(d):
    """One record as `leanexport` writes it, so that a changed one differs in nothing else."""
    return json.dumps(d, separators=(",", ":"), ensure_ascii=False) + "\n"


def swap_proof(path, out, got, theorem):
    """The export with `theorem`'s proof replaced by that of the theorem before it."""
    mine = got["theorems"][parts(theorem)]
    other = next(v for n, v in reversed(list(got["theorems"].items())) if n != parts(theorem) and v[0] != mine[0])
    changed = 0
    with open(path, encoding="utf-8") as f, open(out, "w", encoding="utf-8") as g:
        for line in f:
            if line.startswith('{"thm":'):
                d = json.loads(line)
                if got["names"][d["thm"]["name"]] == parts(theorem):
                    if compact(d) != line:
                        raise NotChecked(f"{theorem} is not written as {compact(d)[:80]}")
                    d["thm"]["value"] = other[1]
                    line, changed = compact(d), changed + 1
            g.write(line)
    if changed != 1:
        raise NotChecked(f"{theorem} is {changed} times in the export")


def sources():
    """The commit these sources are, for the result line; a copy without `.git` has none."""
    head = run(["git", "rev-parse", "HEAD"], cwd=PROOFS)
    if head.returncode:
        return "no git"
    return head.stdout.strip() + (" with changes" if run(["git", "status", "--porcelain"], cwd=PROOFS).stdout.strip() else " clean")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dir", required=True, help="scratch directory (the export is over 1 GB)")
    ap.add_argument("--tools", default=os.path.expanduser(
        "~/.cache/shelf/lean-kernels-" + "-".join(c[1][:8] for c in CHECKERS.values())))
    ap.add_argument("--controls", action="store_true", help="only the controls that need no build of the proofs")
    ap.add_argument("--keep", action="store_true", help="keep the exports")
    a = ap.parse_args()
    a.dir = os.path.abspath(a.dir)
    os.makedirs(a.dir, exist_ok=True)
    env = {**os.environ, "LEAN_ABORT_ON_PANIC": "1"}
    whole, changed = f"{a.dir}/headline.ndjson", f"{a.dir}/changed.ndjson"
    try:
        binaries = tools(a.tools)
        controls(a, binaries, env)
        if a.controls:
            return print("#KERNELRECHECK controls only")
        module, theorem, statement = headline()
        p = run(["lake", "build", "--no-build", module], cwd=PROOFS)
        if p.returncode:
            raise NotChecked(f"{module} is not built from these sources: {(p.stdout + p.stderr).strip()[-300:]}")
        t = time.time()
        export([module], theorem, whole, env)
        print(f"  leanexport: {theorem}, {os.path.getsize(whole) / 1e9:.2f} GB, {time.time() - t:.0f} s", flush=True)
        got = read(whole)
        expect(got, theorem, statement)
        accept(binaries, whole, got, theorem)
        swap_proof(whole, changed, got, theorem)
        refuse(binaries, changed, theorem, f"{theorem} with another theorem's proof")
        c = got["count"]
        print("  the export: " + ", ".join(f"{k} {c[k]}" for k in KINDS) +
              f"; its inductive records hold {c['inductive types']} types, {c['inductive ctors']} constructors, {c['inductive recs']} recursors")
        print(f"#KERNELRECHECK {theorem} : {statement}, declarations {got['records']} / {got['each']}, axioms {len(got['axioms'])}, "
              + ", ".join(f"{n} {v[1][:8]}" for n, v in CHECKERS.items()) + f", sources {sources()}")
    except Refused as e:
        print(f"kernel-recheck: REFUSED: {e}")
        sys.exit(3)
    except Exception as e:  # NotChecked, or what nobody expected
        print(f"kernel-recheck: not checked: {type(e).__name__}: {e}")
        sys.exit(2)
    finally:
        if not a.keep:
            for p in (whole, changed):
                if os.path.exists(p):
                    os.remove(p)


if __name__ == "__main__":
    main()
