#!/usr/bin/env python3
"""Every extracted stage of the compiler, run in Lean on real modules and compared with the Rust stage
(`U-AENEAS-BREADTH`, `TCB-AENEAS`): decoding, the reflection chunks, the lifter, the optimizer, `lower_rt`,
selection for both targets, and the certified build's checks.

  stage-diff.py check   --dir D [--programs scripts/stage-programs.txt] [--jobs N] [--target-dir T]
or its three steps:
  stage-diff.py cases   --dir D [--programs scripts/stage-programs.txt] [--target-dir T]
  stage-diff.py run     --dir D [--jobs N]
  stage-diff.py compare --dir D
  stage-diff.py --self-test
`cases` builds the helper that runs Rust (in T, for cargo), `run` the Lean runner, so neither is ever an old one. T has to be a
directory of its own: the build has the feature `stages`.

A line of the list is one program, as in `scripts/orch-programs.txt`; `--cut` before it also runs the cut
check, which takes Lean some ten seconds a function; `--certs` with it that check of certificates changed one at a time
(`mutants.rs`, `odd_certs`), for small programs; `--seeds 1,2` also runs the strict check and the encoding validator on
programs and images changed by those seeds (`mutants.rs`); `--glued` also the checks of the object with the startup glue.
`--object` is only those checks, for programs too large for the other stages. `--plain 0,1` also runs the encoding validator without the certified build's restrictions, on the plain encoding with a step changed
by each seed but 0. `--ssa 1,2` also runs the certified build's stages on
decoded, lifted and lowered programs made from those seeds, and `check_narrow` with the first `select_val` changed in each way
that it asks about. `--tables` alone is the table of direct builtins, the inflater on
streams of its own, and the functions of Rust's library that Lean has by hand. `cases` runs the Rust stages
(`beamc-fuzz-helper stage-trace`); `compare` requires of every program that Lean answered every stage Rust
ran and no other, and gave the same value, the same refusal with the same message, or a panic where Rust
panics. Every run also has a control: CONTROL with one extracted function changed (`StageRunner.lean`'s `--broken`),
where `compare` requires a difference in exactly the stages CONTROL_DIFFERS.
`stage-programs-slow.txt` has the programs that take Lean minutes: selection there is slow on large functions.
The stages in NOT_RUN are the exception: they need the encoder, which is not extracted.
exit: 0 all the same; 3 a difference; anything else: not compared (a run that failed, a control that did not
differ, or a stage no program accepted by it, or refused by it, was compared at).
"""
import argparse, collections, importlib.util, json, os, subprocess, sys, tempfile
from concurrent import futures

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rust_debug import ROOT, parse, struct_names, where  # noqa: E402

spec = importlib.util.spec_from_file_location("orch_diff", os.path.join(ROOT, "scripts/orch-diff.py"))
orch_diff = importlib.util.module_from_spec(spec)
spec.loader.exec_module(orch_diff)

# The encoding validator re-emits steps with encoder functions Lean only declares: in the default build's
# encoding some steps, for AArch64 every function.
HELPER = os.path.join(ROOT, "tools/diff-fuzz/beamc-fuzz-helper")
NOT_RUN = {"cert.a64.verify", "prod.x86.verify", "prod.a64.verify"}

CONTROL = "crates/beamc-driver/tests/e2e_fixtures/e2e_nrec_a.beam"
CONTROL_DIFFERS = {"cert.x86.select", "cert.x86.verify", "cert.a64.select", "prod.x86.select", "prod.a64.select"}

# What the list has to have compared, unless `--partial`: every stage with a value (or accepted) at least once, and what only
# answers yes or no also refused at least once.
ODD_SELECTS = ["key_unsigned_wide", "key_int_wide", "key_literal", "label_zero", "label_kind", "no_pair", "one_pair", "odd_items", "fail_zero", "subject_constant", "no_list", "two_operands"]
# The programs `mutants.rs` changes for one check of the cut route each, and the code that check refuses with.
ODD_CUTS = {"cert.x86.cut_csr_base": 60, "cert.x86.cut_jump_table": 74, "cert.x86.cut_bif_cmp_raw": 60, "cert.x86.cut_heap_check": 60, "cert.x86.cut_stub_words": 60, "cert.x86.cut_exc_key": 42, "cert.x86.cut_leaf_frame": 74}
# The certificates, and programs with them, `mutants::odd_certs` changes for the cut check, and the code of a refusal.
ODD_CERTS = {"cert.x86.cert_fact": 40, "cert.x86.cert_operation": 40, "cert.x86.cert_unlisted": 43, "cert.x86.cert_div": 74, "cert.x86.cert_fmul": 74,
             "cert.x86.cert_to_float": 48, "cert.x86.cert_root_imm": 42, "cert.x86.cert_shl": 41,
             **{f"cert.x86.cert_{row}": 41 for row in ("type", "type_inv", "hdr", "termcmp", "saturate", "weq", "imm_ne")}}
CUT = ("cert.x86.cut", "cert.x86.cert_")
# The programs with a tail call while a `try` of its frame is open, one for each of the five opcodes: the extracted lifter has the check once for each.
OPEN_TAILS = [f"cert.lift@cv_tail_{call}.changed" for call in ("call", "only", "ext", "ext_only", "apply")]
# Two programs that differ in the builtin they call directly, and the code of any refusal by the producer: outside `ADMITTED` (#2384) the
# cut is refused, admitted it is accepted, so the call is the reason.
NOT_ADMITTED, ADMITTED, REFUSED_CUT = "cert.x86.cut@cv_refused.beam", "cert.x86.cut@cv_admitted.beam", 70
ISAS = [f"{route}.{isa}" for route in ("cert", "prod") for isa in ("x86", "a64")]
ACCEPTS = ["bif_table", "inflate", "cert.macho.tables", "library_ints", "library_texts", "library_pairs", "sort", "strict_table", "object_tables", "object_tables_deflated", "cert.x86.packed_tables", "cert.x86.plain_verify", "prod.x86.plain_verify", "cert.ssa_lift", "cert.ssa_verify", "cert.ssa_wf", "cert.ssa_narrow", "cert.ssa_lower", "cert.ssa_prod_lower", "cert.odd_select.key_unsigned", "cert.odd_select.subject_typed", "cert.odd_select.subject_y", "cert.odd_select.subject_typed_y", "cert.ssa_made.x86.select", "cert.ssa_made.x86.strict", "cert.ssa_changed.x86.select",
           "cert.x86.glued_tables", "cert.x86.glued_literals", "decode", "strip", "fragment", "cert.lift", "cert.narrow", "cert.wf", "cert.lower", "prod.lift", "prod.optimize", "prod.lower",
           "cert.x86.match_ctx", "cert.a64.match_ctx", "cert.x86.strict", "cert.a64.strict", "cert.x86.cut", "cert.x86.cert_setcc", "cert.x86.cert_weq", "cert.x86.cert_imm_ne", "cert.x86.verify",
           *(f"{i}.{s}" for i in ISAS for s in ("select", "tables", "literals"))]
REFUSES = ["cert.x86.odd_register", "cert.x86.plain_verify", "cert.ssa_lift", "cert.ssa_verify", "cert.ssa_wf", "cert.ssa_narrow", "cert.ssa_lower", "cert.ssa_made.x86.select", "cert.ssa_made.x86.strict", "cert.ssa_changed.x86.select", "cert.ssa_changed.x86.strict",
           "fragment", "cert.narrow", "cert.wf", "cert.x86.strict", "cert.a64.strict", "cert.x86.cut", *ODD_CUTS, *ODD_CERTS, "cert.x86.verify",
           "cert.x86.mutant_strict", "cert.x86.mutant_verify", "cert.x86.mutant_image_verify",
           *(f"cert.odd_select.{what}" for what in ODD_SELECTS),
           *(f"{i}.{s}_changed" for i in ISAS for s in ("tables", "literals"))]


def kind(name):
    """`decode.3` -> `decode`: a stage's name without the module's index or the seed."""
    return ".".join(w for w in name.split(".") if not w.isdigit())


def outcome(name, v):
    """`Ok`, `Err` or `Panic`; the cut check answers `Ok((function, code))`, and accepts with code 0."""
    if name.startswith(CUT) and isinstance(v, dict) and v["Ok"][1]:
        return "Err"
    return next(iter(v)) if isinstance(v, dict) else v


def guarded():
    """The rows of stage-guarded.tsv: modes, functions, stage[@program], message or code, why."""
    return [l.rstrip("\n").split("\t") for l in open(os.path.join(ROOT, "scripts/stage-guarded.tsv")) if l.strip() and l[0] != "#"]


def split_line(line):
    """A program of the lists: options (`--cut`, `--seeds 1,2`; `stage_trace.rs` reads them), then its modules."""
    words = line.split()
    n = 0
    while n < len(words) and words[n].startswith("--"):
        n += 2 if words[n] in ("--seeds", "--ssa", "--plain") else 1
    return words[:n], words[n:]


def make_case(helper, line, structs, cases, rust):
    """Runs the Rust stages on one program of the list, and writes the Lean run's input and Rust's answers."""
    options, words = split_line(line)
    paths = [orch_diff.module_path(w) for w in words]
    out = subprocess.run([helper, "stage-trace"] + options + paths, check=True, capture_output=True, text=True).stdout
    inputs, stages = {}, {}
    for row in out.splitlines():
        name, _, value = row.partition(" ")
        if name.startswith("IN."):
            inputs[name[3:]] = parse(value, structs)
        else:
            stages[name] = parse(value, structs)
    case = "+".join(os.path.basename(w) for w in words) + (" mutants" if {"--seeds", "--ssa", "--plain"} & {*options} else "" if words else "tables")
    modules = [] if "--object" in options else [list(open(p, "rb").read()) for p in paths]
    cases.write(json.dumps({"id": case, "modules": modules, "in": inputs}) + "\n")
    rust.write(json.dumps({"id": case, "stages": stages}) + "\n")


def make_cases(a):
    subprocess.run(["cargo", "build", "--locked", "-q", "--release", "--features", "stages", "--target-dir", os.path.abspath(a.target_dir)], check=True, cwd=HELPER)
    helper = os.path.join(a.target_dir, "release/beamc-fuzz-helper")
    structs = struct_names()
    os.makedirs(a.dir, exist_ok=True)
    with open(a.programs) as f:
        lines = [l for l in f if l.split() and not l.startswith("#")]
    for name, programs in (("", lines), ("control-", [CONTROL])):
        with open(f"{a.dir}/{name}cases.jsonl", "w") as cases, open(f"{a.dir}/{name}rust.jsonl", "w") as rust:
            for line in programs:
                make_case(helper, line, structs, cases, rust)
    print(f"{len(lines)} programs")


def run_lean(a):
    """The Lean runner on each case, `--jobs` at a time; the answers in the cases' order."""
    # never an old runner: it would compare the code it was built of
    subprocess.run(["lake", "build", "stage_runner"], check=True, cwd=os.path.join(ROOT, "proofs"), stdout=subprocess.DEVNULL)
    runner = os.path.join(ROOT, "proofs/.lake/build/bin/stage_runner")
    with tempfile.TemporaryDirectory(dir=a.dir) as tmp, open(f"{a.dir}/cases.jsonl") as cases:
        n = 0
        for n, line in enumerate(cases, 1):
            with open(f"{tmp}/{n}.in", "w") as f:
                f.write(line)

        def one(i):
            return subprocess.run([runner, f"{tmp}/{i}.in", f"{tmp}/{i}.out"], capture_output=True, text=True)

        p = subprocess.run([runner, "--broken", f"{a.dir}/control-cases.jsonl", f"{a.dir}/control-lean.jsonl"], capture_output=True, text=True)
        if p.returncode:
            print(f"stage-diff: the control did not run: {p.stderr.strip()[-300:]}")
            sys.exit(2)
        failed = 0
        with futures.ThreadPoolExecutor(a.jobs) as pool, open(f"{a.dir}/lean.jsonl", "w") as out:
            for i, p in enumerate(pool.map(one, range(1, n + 1)), 1):
                print(p.stdout, end="", flush=True)
                if p.returncode:
                    failed += 1
                    print(f"case {i}: the runner exits {p.returncode}: {p.stderr.strip()[-300:]}", flush=True)
                else:
                    out.write(open(f"{tmp}/{i}.out").read())
    if failed or not n:
        print(f"stage-diff: {failed} of {n} cases did not run")
        sys.exit(2)


def compare(rust, lean):
    """(differences, {stage: Counter of outcomes}, {stage, and stage@program: messages it refused with})"""
    bad, table, refusals = [], collections.defaultdict(collections.Counter), collections.defaultdict(set)
    for r in rust:
        l = next(lean, None)
        if l is None or l["id"] != r["id"]:
            bad.append(f"{r['id']}: no Lean run")
            break
        for name in list(r["stages"]) + [n for n in l["stages"] if n not in r["stages"]]:
            if name in NOT_RUN:
                table[name]["not run"] += 1
            elif name not in l["stages"] or name not in r["stages"]:
                bad.append(f"{r['id']}: {name} ran only in {'Rust' if name in r['stages'] else 'Lean'}")
            else:
                w = where(r["stages"][name], l["stages"][name])
                table[kind(name)][outcome(name, r["stages"][name])] += 1
                if isinstance(r["stages"][name], dict) and "Err" in r["stages"][name]:
                    for at in (kind(name), f"{kind(name)}@{r['id']}"):
                        refusals[at].add(r["stages"][name]["Err"])
                if name == "cert.x86.cut" and isinstance(r["stages"][name], dict):
                    refusals[f"{name}@{r['id']}"].add(r["stages"][name]["Ok"][1])
                # A program the cut check refuses unchanged does not show which check refuses the changed one.
                if name != "cert.x86.cut" and name.startswith(CUT) and outcome(name, r["stages"][name]) == "Err" and outcome("cert.x86.cut", r["stages"].get("cert.x86.cut")) == "Ok":
                    refusals[kind(name)].add(r["stages"][name]["Ok"][1])
                if w:
                    bad.append(f"{r['id']}: {name}: Rust / Lean differ at {w}")
    if next(lean, None) is not None:
        bad.append("Lean ran programs Rust did not")
    return bad, table, refusals


def control(rust, broken):
    differ = {name for name in {**rust["stages"], **broken["stages"]}
              if name not in NOT_RUN and rust["stages"].get(name) != broken["stages"].get(name)}
    if differ != CONTROL_DIFFERS:
        print(f"stage-diff: the control with a changed function differs at {sorted(differ)}")
        sys.exit(2)
    print(f"  control: with cond_invertible changed, {broken['id']} differs at {', '.join(sorted(differ))}")


def self_test():
    row = {"id": "m", "stages": {"decode.0": {"Ok": {"atoms": ["m"]}}, "cert.narrow": {"Err": "wide"}, "cert.lower": "Panic",
                                 "prod.x86.verify": {"Ok": []}}}
    same = {"id": "m", "stages": {k: v for k, v in row["stages"].items() if k not in NOT_RUN}}
    bad, table, _ = compare([row], iter([same]))
    assert not bad and table["decode"]["Ok"] == table["cert.narrow"]["Err"] == table["cert.lower"]["Panic"] == 1, bad
    for change in ({"decode.0": {"Ok": {"atoms": ["n"]}}}, {"cert.narrow": {"Err": "other"}}, {"cert.narrow": {"Ok": None}},
                   {"cert.lower": {"Ok": 1}}, {"IN.cert.extra": "unreadable"}):
        assert len(compare([row], iter([{"id": "m", "stages": {**same["stages"], **change}}]))[0]) == 1, change
    dropped = {k: v for k, v in same["stages"].items() if k != "cert.narrow"}
    assert compare([row], iter([{"id": "m", "stages": dropped}]))[0]
    assert compare([row], iter([]))[0] and compare([], iter([same]))[0]
    for code, counted in ((0, {60}), (60, set())):
        cut = {"id": "m", "stages": {"cert.x86.cut": {"Ok": [3, code]}, "cert.x86.cut_csr_base": {"Ok": [0, 60]}, "cert.x86.cut_jump_table": {"Ok": [3, 0]}}}
        _, table, refusals = compare([cut], iter([cut]))
        assert table["cert.x86.cut_csr_base"]["Err"] == table["cert.x86.cut_jump_table"]["Ok"] == 1 and refusals["cert.x86.cut_csr_base"] == counted
        cert = {"id": "m", "stages": {"cert.x86.cut": {"Ok": [3, code]}, "cert.x86.cert_type.0.1": {"Ok": [0, 41]}, "cert.x86.cert_type.1.0": {"Ok": [3, 0]}}}
        _, table, refusals = compare([cut | cert], iter([cut | cert]))
        assert table["cert.x86.cert_type"] == {"Ok": 1, "Err": 1} and refusals["cert.x86.cert_type"] == ({41} if counted else set())
    panics = {"id": "m", "stages": {"cert.x86.cut": "Panic"}}
    assert not compare([panics], iter([panics]))[0]
    assert all(len(row) == 5 and {*row[0].split(",")} <= {"certified", "cut"} for row in guarded())
    print("stage-diff self-test: ok")


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("cases")
    c.add_argument("--target-dir", default=os.path.join(HELPER, "target"))
    c.add_argument("--programs", default=os.path.join(ROOT, "scripts/stage-programs.txt"))
    c.add_argument("--dir", required=True)
    r = sub.add_parser("run")
    r.add_argument("--dir", required=True)
    k = sub.add_parser("check", parents=[c], add_help=False)
    m = sub.add_parser("compare")
    m.add_argument("--dir", required=True)
    for x in (m, k):
        x.add_argument("--partial", action="store_true", help="a list that need not reach every stage")
    for x in (r, k):
        x.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    a = ap.parse_args()
    if a.cmd in ("cases", "check"):
        make_cases(a)
    if a.cmd in ("run", "check"):
        run_lean(a)
    if a.cmd in ("cases", "run"):
        return
    with open(f"{a.dir}/control-rust.jsonl") as f, open(f"{a.dir}/control-lean.jsonl") as g:
        control(json.loads(f.readline()), json.loads(g.readline()))
    rust, lean = ((json.loads(l) for l in open(f"{a.dir}/{f}.jsonl")) for f in ("rust", "lean"))
    bad, table, refusals = compare(rust, lean)
    for name, seen in table.items():
        print(f"  {name:20} " + ", ".join(f"{k} {v}" for k, v in sorted(seen.items())))
    compared = sum(v for seen in table.values() for k, v in seen.items() if k != "not run")
    print(f"#STAGEDIFF stages compared {compared}, programs {sum(table['fragment'].values())}, differences {len(bad)}")
    for b in bad[:40]:
        print("  " + b)
    if bad:
        sys.exit(3)
    if not a.partial:
        missing = [f"{k}: never accepted" for k in ACCEPTS if not table[k]["Ok"]] + [f"{k}: never refused" for k in REFUSES if not table[k]["Err"]]
        missing += [f"{at}: never refused with '{message}'" for _, _, at, message, _ in guarded() if at != "-" and not any(message == str(m) if isinstance(m, int) else message in m for m in refusals[at])]
        for modes, _, at, *_ in guarded():
            if modes == "cut" and at.startswith("cert.x86.verify@"):
                program = at.split("@")[1]
                missing += [f"{at}: refused by {stage} before" for stage in ("fragment", "cert.lift", "cert.narrow", "cert.wf") if refusals[f"{stage}@{program}"]]
                missing += [f"{at}: the cut check does not accept its program"] if refusals[f"cert.x86.cut@{program}"] != {0} else []
        missing += [f"{k}: never refused with code {code}" for k, code in {**ODD_CUTS, **ODD_CERTS}.items() if code not in refusals[k]]
        missing += [f"{at}: not refused for the open handler" for at in OPEN_TAILS if not any("tail call inside an exception handler region" in m for m in refusals[at])]
        missing += [f"{at}: {sorted(refusals[at])} instead of {code}" for at, code in ((NOT_ADMITTED, REFUSED_CUT), (ADMITTED, 0)) if refusals[at] != {code}]
        if missing:
            print("stage-diff: not every stage was compared: " + "; ".join(missing))
            sys.exit(2)


if __name__ == "__main__":
    main()
