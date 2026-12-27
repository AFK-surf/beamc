#!/usr/bin/env python3
"""The CUT build's line of the headline (`cut.sh`), status `beamc/headline-cut`.

usage: combine_cut.py <b2.tsv> <b1.json> <programs.json> <truth.json> <proved.json> <provenance.json> <summary.txt>
  writes headline-cut.json on stdout and the one-line summary (<= 140 characters) to <summary.txt>:
  `thm … · b1 … · b2 N/M | 1-mod N/M (k fn) · prog N/M · mut esc not measured | CUT build, x86-64`

Each reading is defined as in combine.py, of `beamc --certified --cut-switch`. An input that was
measured on the strict build is refused, as combine.py refuses a CUT one.
- thm: the same `endToEnd_all`; its second half, `Stmt.endToEndCut`, is the one about this build;
- b2: one function at a time. The checks `check_program_cut` makes of the program as a whole are
  beside it (`program_checks`), never taken off it. When one refuses a function b2 counts, or the
  program itself, the summary says so: `b2 N(-K calls)/M` for K functions of N that the call check
  refuses, `b2 N(header refused)/M` (or `sigs`, `calls`) for a refusal of the program;
- mut esc: not measured. The strict line's escapes are of `linear_check`, not of this checker;
- b3 (the production build) and hv (rows judged for the strict line) are not read here.
"""
import json, re, sys

b2_p, b1_p, prog_p, truth_p, proved_p, prov_p, summary_p = sys.argv[1:8]
b1, programs, truth, proved, prov = (json.load(open(p)) for p in (b1_p, prog_p, truth_p, proved_p, prov_p))
for name, said in (("b1.json", b1["program"]), ("programs.json", programs["definition"]), ("truth.json", truth["driver"])):
    if "--cut-switch" not in said:
        sys.exit(f"combine_cut: {name} was not measured with --cut-switch")

counts, classes, checks, calls, census_b1 = {}, {}, {}, [], None
for line in open(b2_p):
    c = line.rstrip("\n").split("\t")
    if c[0] == "#count":
        counts[c[1]] = int(c[2])
    elif c[0] == "#cut":
        classes[c[1]] = int(c[2])
    elif c[0] == "#cut_program":
        checks[c[1]] = c[2]
    elif c[0] == "#cut_calls":
        calls.append({"function": c[1], "in_b2": c[2] == "b2"})
    elif c[0] == "#b1":
        census_b1 = c[1]
if not classes or set(checks) != {"sigs", "header", "calls"}:
    sys.exit("combine_cut: b2.tsv was not measured with B2_CUT_SWITCH=1, or lacks the program's checks")
if not {"functions", "b2", "fn_only"} <= set(counts) or census_b1 is None:
    sys.exit("combine_cut: b2.tsv has no #count functions, b2, fn_only or no #b1")
if b1.get("failed") not in (None, "binary", "exit", "stdout", "gate") or bool(b1.get("yes")) != (b1.get("failed") is None):
    sys.exit("combine_cut: b1.json is neither yes nor a named failure")

pm = truth["modules"]
thm = "proved" if proved["headline_proved"] else "unproved" if proved["checked"] else "pending" if proved.get("pending") else "unchecked"
json.dump({
    "build": "beamc --certified --cut-switch",
    "theorem": {
        "headline_proved": proved["headline_proved"], "reason": proved["reason"],
        "definition": "endToEnd_all at this commit (proved.json). For this build it says Stmt.endToEndCut: x86-64 "
                      "only, under the premises of the strict half's x86-64 part with FixedModelCut in place of "
                      "FixedModel, and one more, FetchCommuteAtBoot",
    },
    "b1": {**b1, "census_verdict": census_b1},
    "b2": {
        "functions": counts["b2"], "of": counts["functions"], "fn_only": counts["fn_only"],
        "stages": {k[len("stage:"):]: v for k, v in counts.items() if k.startswith("stage:")},
        "classes": classes, "program_checks": checks, "calls_refused": calls,
        "definition": "as the strict line's b2, with check_function_cut for linear_check_certified; program_checks: "
                      "what check_program_cut asks of the whole program (parameter counts, cut_header, cut_calls), "
                      "listed and never taken off b2",
    },
    "per_module_certified": {
        "modules": pm["compiled"], "of": pm["total"], "functions": pm["functions_compiled"], "definition": pm["definition"],
        "modules_compiled": sorted(u["unit"][len("mod:"):] for u in pm["units"] if u["compiled"]),
    },
    # as combine.py: a rejected program compiles no function
    "otp_whole": {**truth["otp"], **({} if truth["otp"]["compiled"] else {"functions": 0, "modules": 0})},
    "truth": truth,
    "programs": programs,
    "mutation_escapes": None,
    "provenance": {**prov, "build": "certified, CUT (beamc --certified --cut-switch)"},
}, sys.stdout, ensure_ascii=False, indent=1)
print()

refused = [f"{k} refused" for k in ("sigs", "header") if checks[k] != "ok"]
in_b2 = sum(c["in_b2"] for c in calls)
if in_b2:
    refused.append(f"-{in_b2} calls")
elif checks["calls"] != "ok" and not calls:
    refused.append("calls refused")
def b2_s(note):
    return f"{counts['b2']}{'(' + note + ')' if note else ''}/{counts['functions']}"
gate_at = b1.get("gate_at") or "?"
b1_s = "yes" if b1["failed"] is None else f"no({b1['failed']})"
if b1["failed"] == "gate":
    b1_s = "no(gate@{})".format(re.sub(r"^builtin ", "", gate_at))
def line(b1_text, fn, esc="not measured", note=", ".join(refused)):
    return (f"thm {thm} · b1 {b1_text} · b2 {b2_s(note)} | 1-mod {pm['compiled']}/{pm['total']}{fn} · "
            f"prog {programs['passed']}/{programs['total']} · mut esc {esc} | CUT build, x86-64")
# What gives way at 140 characters (a commit status): the 1-module world's function count, then the
# module of what b1's gate refused, then the words of `mut esc`, then which of
# the program's checks refused.
b1_short = re.sub(r"@[^:@ )]+:", "@", b1_s)
for summary in (line(b1_s, f" ({pm['functions_compiled']} fn)"), line(b1_s, ""), line(b1_short, ""), line(b1_short, "", "n/a"),
                line(b1_short, "", "n/a", "refused" if refused else "")):
    if len(summary) <= 140:
        break
else:
    sys.exit(f"combine_cut: summary longer than 140 characters: {summary}")
with open(summary_p, "w") as f:
    f.write(summary + "\n")
