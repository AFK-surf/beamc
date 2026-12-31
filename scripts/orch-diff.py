#!/usr/bin/env python3
"""The certified build's orchestration as Lean has it, run and compared with the Rust one (`META-EXTRACT-ORCH`;
it closed `U-ORCH-GLUE`). `proofs/DiffFuzzMain/OrchRunner.lean` runs the extracted `compile_program_with` with the
hand-written glue of `BeamcCore/Orch/FunsExternal.lean`; the production ends, which are not extracted,
answer there with what they answered in the Rust run (`beamc-fuzz-helper orch-trace`).

  orch-diff.py cases   --helper <beamc-fuzz-helper> --dir D [--programs scripts/orch-programs.txt]
  (cd proofs && lake env lean --run DiffFuzzMain/OrchRunner.lean D/cases.jsonl D/lean.jsonl)
  orch-diff.py compare --dir D
  orch-diff.py --self-test
(scripts/orch-check.sh runs all of it.)

Each program of the list that reaches the encoder is run once as it is and once with each change to
the ends' answers (`beamc_core::orch_trace::Change`); a line that starts with `--cut` is run in the certified build with
CUT-SWITCH, on the certificates of the Rust run. `compare` requires, case by case: the same reflection chunks taken
from each module, the same selected program, the same validated image, neither the encoder nor the reflection end called where the Rust
run did not call it, and the same result: the image, or a refusal with the same message. Not compared: a refusal's stage,
what `extra_external` is given, and whether it is called where Rust does not. A `--cut` program is listed for its MakeFun, so
it must be accepted as it is, and refused with `CUT_WANT`'s message when a fun row is changed: the same answer on both sides is not enough.
exit: 0 all the same; 3 a difference; 2 unreadable input, or nothing compared.
"""
import argparse, json, os, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rust_debug import ROOT, parse, struct_names, where  # noqa: E402


# What a `--cut` program must answer, by change: None is an accepted image, a string the message of the refusal.
CUT_WANT = {"None": None, "FunRow": "reflection atoms or local fun table differ from the program's"}


def answer(v):
    """`Ok(..)` as it is, `Err(CompileError)` as its message (the stage is a `&'static str`)."""
    return {"Err": v["Err"]["message"]} if isinstance(v, dict) and "Err" in v else v


def module_path(word):
    if not word.startswith("otp:"):
        return os.path.join(ROOT, word)
    ask = f'[F] = filelib:wildcard(code:lib_dir() ++ "/*/ebin/{word[4:]}.beam"), io:format("~ts", [F]), halt().'
    return subprocess.run(["erl", "-noshell", "-eval", ask], check=True, capture_output=True, text=True).stdout


def trace_args(line):
    """The arguments of `orch-trace` for a line of the list"""
    return [w if w == "--cut" else module_path(w) for w in line.split()]


def make_cases(a):
    structs = struct_names()
    os.makedirs(a.dir, exist_ok=True)
    n = 0
    with open(f"{a.dir}/cases.jsonl", "w") as cases, open(f"{a.dir}/rust.jsonl", "w") as rust:
        for line in open(a.programs):
            words = line.split()
            if not words or line.startswith("#"):
                continue
            name, args = "+".join(os.path.basename(w) for w in words), trace_args(line)
            modules = [list(open(p, "rb").read()) for p in args if p != "--cut"]
            out = subprocess.run([a.helper, "orch-trace"] + args, check=True, capture_output=True, text=True).stdout
            for block in out.split("CASE ")[1:]:
                rows = block.splitlines()
                got = {k: parse(v, structs) for k, _, v in (r.partition(" ") for r in rows[1:])}
                case = f"{name}:{rows[0]}"
                encoded, reflected = answer(got["ENCODED"]), answer(got["REFLECTED"])
                cases.write(json.dumps({"id": case, "modules": modules, "extra": got["EXTRA"] or [], "cut_certs": got["CERTS"],
                                        "encoded": encoded, "reflected": reflected}) + "\n")
                rust.write(json.dumps({"id": case, "recorded": got["RECORDED"], "mach": got["MACH"], "validated": got["VALIDATED"],
                                       "uncalled": None, "result": answer(got["RESULT"])}) + "\n")
                n += 1
    print(f"{n} cases")


def compare(rust, lean):
    """(differences, counts) of two lists of case results"""
    bad, count = [], {"cases": 0, "accepted": 0, "refused": 0, "refused before the encoder": 0, "functions": 0}
    if [r["id"] for r in rust] != [r["id"] for r in lean]:
        bad.append(f"the runs have different cases ({len(rust)} / {len(lean)})")
    for r, l in zip(rust, lean):
        count["cases"] += 1
        ok = isinstance(r["result"], dict) and "Ok" in r["result"]
        count["accepted" if ok else "refused"] += 1
        count["refused before the encoder"] += r["mach"] is None
        count["functions"] += len(r["mach"]["functions"]) if r["mach"] else 0
        change = r["id"].rpartition(":")[2]
        if r["id"].startswith("--cut+") and change in CUT_WANT:
            want = CUT_WANT[change]
            if not ok if want is None else r["result"] != {"Err": want}:
                bad.append(f"{r['id']}: not {want or 'accepted'!r}")
        w = where(r, l)
        if w:
            bad.append(f"{r['id']}: Rust / Lean differ at {w}")
    return bad, count


def self_test():
    structs = {"P", "Id", "Reloc"}
    got = parse(r'Some(P { id: Id(3), ops: [Ret, Label(6), MovRI { dst: 0, imm: -7 }, FrameExit { frame: 8 }], '
                r'e: [(1, 2, Id(3))], s: "a\"\u{e9}\n", b: true, o: None })', structs)
    want = {"id": 3, "ops": ["Ret", {"Label": 6}, {"MovRI": [0, -7]}, {"FrameExit": 8}], "e": [[1, [2, 3]]], "s": 'a"é\n', "b": True, "o": None}
    assert got == want, got
    row = {"id": "x:None", "recorded": [[[1], []]], "mach": {"functions": [{"ops": ["Ret"]}]}, "validated": {"text": [1, 2]},
           "uncalled": None, "result": {"Ok": {"text": [1, 2]}}}
    assert compare([row], [row])[0] == []
    for change in ({"result": {"Err": "refused"}}, {"mach": None}, {"validated": {"text": [1, 3]}}, {"recorded": []},
                   {"uncalled": "encode"}, {"mach": {"functions": [{"ops": ["Trap"]}]}}, {"result": "panic"}):
        assert compare([row], [{**row, **change}])[0], change
    assert compare([row], [])[0]
    for change, good, wrong in (("None", row["result"], [{"Err": "refused"}]),
                                ("FunRow", {"Err": CUT_WANT["FunRow"]}, [row["result"], {"Err": "refused"}])):
        for result, n in [(good, 0)] + [(w, 1) for w in wrong]:
            case = {**row, "id": f"--cut+x:{change}", "result": result}
            assert len(compare([case], [case])[0]) == n, case
    print("orch-diff self-test: ok")


def main():
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("cases")
    c.add_argument("--helper", required=True)
    c.add_argument("--programs", default=os.path.join(ROOT, "scripts/orch-programs.txt"))
    c.add_argument("--dir", required=True)
    sub.add_parser("compare").add_argument("--dir", required=True)
    a = ap.parse_args()
    if a.cmd == "cases":
        return make_cases(a)
    rust, lean = ([json.loads(l) for l in open(f"{a.dir}/{f}.jsonl")] for f in ("rust", "lean"))
    bad, count = compare(rust, lean)
    print("#ORCHDIFF " + ", ".join(f"{k} {v}" for k, v in count.items()) + f", differences {len(bad)}")
    for b in bad[:40]:
        print("  " + b)
    if bad:
        sys.exit(3)
    if not count["accepted"] or not count["refused"]:
        print("orch-diff: no accepted, or no refused case: nothing compared")
        sys.exit(2)


if __name__ == "__main__":
    main()
