#!/usr/bin/env python3
"""Put the headline measurement together (`run.sh`).

usage: combine.py <raw.json> <functions.tsv> <truth.json> <proved.json> <provenance.json> <mutants.json>
                  <summary.txt>
  writes headline.json on stdout and the one-line summary (<= 140 characters) to <summary.txt>.

Two numbers, named for what they are:
- headline: functions (module_info/0,1 excluded) of OTP that the certified build really compiles
  (`truth.py`: the driver's `beamc --certified`, i.e. core `compile_program_certified`, on all of
  OTP as one program), counted only when the top theorem `certifiedObligations_all` is proved at
  this commit (`proved.py`). Otherwise 0, with the reasons.
- upper_bound_counterfactual: functions every stage checker the census measures accepts, one
  function at a time (`beamc_bench::headline`). The certified build is all or nothing, so this is
  NOT what it compiles: it is how far the stage checkers would let it get.
Beside them, `mutation_escapes` (`mutants.py`): mutants the selection and lower_rt checkers accept.
"""
import collections, json, sys

raw_p, fns_p, truth_p, proved_p, prov_p, mut_p, summary_p = sys.argv[1:8]
raw = json.load(open(raw_p))
truth = json.load(open(truth_p))
proved = json.load(open(proved_p))
prov = json.load(open(prov_p))
mut = json.load(open(mut_p))

census = [s["stage"] for s in raw["stages"]]
per_function = {s["stage"]: s["per_function"] for s in raw["stages"]}

# Every stage of the certified build, as named in `proofs/BeamcProofs/Top/General.stages.tsv`
# (V5), whether the certified build runs it and how the census measures it. A stage of the
# proof table that is not listed here is reported as unknown and blocks nothing it cannot block:
# the headline depends only on the driver's result and the `headline` row.
ON_PATH = {
    "decode": True, "fragment": True, "reflection": True, "lift": True, "wf": True,
    "opt": False,  # the certified build does not run the optimizer (`certified_build_skips_the_optimizer`)
    "lower_rt": True, "selection": True, "encode": True, "link": True, "compose": True,
}
NOT_MEASURED_WHY = {
    "fragment": "the compiler does not decide InFragment yet",
    "link": "decided by the driver (verify_object_tables): only in the driver result",
    "compose": "a property of the whole pipeline: no checker to run",
    "opt": "not on the certified path",
}

rows = []
for line in open(fns_p):
    c = line.rstrip("\n").split("\t")
    rows.append({"module": c[2], "module_info": c[3] == "1", "v": dict(zip(census, c[4:]))})
if len(rows) != raw["functions"]:
    sys.exit(f"combine: functions.tsv has {len(rows)} rows, the census {raw['functions']}")
fns = [r for r in rows if not r["module_info"]]
n = len(fns)
modules_all = sorted({r["module"] for r in rows})
modules_fn = sorted({r["module"] for r in fns})


def modules_accepting(pred):
    """Modules all of whose functions, module_info/0,1 included, satisfy pred."""
    ok = collections.defaultdict(lambda: True)
    for r in rows:
        ok[r["module"]] &= pred(r)
    return sum(1 for m in modules_all if ok[m])


stage_names = list(ON_PATH)
for s in proved.get("stages", {}):
    if s not in stage_names and s != "headline":
        stage_names.append(s)
stages = []
cumulative = lambda r: True
for name in stage_names:
    st = {"stage": name, "on_certified_path": ON_PATH.get(name), "measured": name in census,
          "proved": proved.get("stages", {}).get(name, False),
          "proof_rows": [{k: x[k] for k in ("lemma", "proved", "why")}
                         for x in proved.get("rows", []) if x["stage"] == name]}
    if name in census:
        acc = lambda r, name=name: r["v"][name] == "accept"
        prev = cumulative
        cumulative = lambda r, prev=prev, acc=acc: prev(r) and acc(r)
        rej = collections.Counter(r["v"][name][len("reject:"):] for r in fns if not acc(r))
        st.update({
            "per_function": per_function[name],
            "functions_accepted": sum(1 for r in fns if acc(r)),
            "functions_rejected": sum(1 for r in fns if not acc(r)),
            "functions_accepted_by_this_and_every_earlier_measured_stage": sum(1 for r in fns if cumulative(r)),
            "modules_fully_accepted": modules_accepting(acc),
            "top_rejections": [{"class": k, "functions": v} for k, v in rej.most_common(15)],
        })
    else:
        st["not_measured_reason"] = NOT_MEASURED_WHY.get(name, "not in the census")
    stages.append(st)

upper_fn = sum(1 for r in fns if all(r["v"][s] == "accept" for s in census))
upper_mod = modules_accepting(lambda r: all(r["v"][s] == "accept" for s in census))

whole = truth["otp"]
reasons = []
if not whole["compiled"]:
    reasons.append(f"the certified build does not compile OTP as one program: {whole['message']}")
if not proved["headline_proved"]:
    why = proved["reason"] or next((x["why"] for x in proved["rows"] if x["stage"] == "headline"), "unproved")
    reasons.append(f"certifiedObligations_all is not proved at this commit: {why}")
counted = not reasons
headline = {
    "functions": whole["functions"] if counted else 0,
    "modules": whole["modules"] if counted else 0,
    "definition": "functions of OTP (module_info/0,1 excluded) the certified build (beamc --certified, "
                  "core compile_program_certified) compiles with OTP as one program, counted only when "
                  "certifiedObligations_all is proved at this commit (axioms only propext, Classical.choice, "
                  "Quot.sound)",
    "why_zero": reasons,
}
out = {
    "headline": headline,
    "truth": truth,
    "upper_bound_counterfactual": {
        "functions": upper_fn,
        "modules": upper_mod,
        "definition": "functions (module_info/0,1 excluded) that every stage checker the census measures "
                      "(" + ", ".join(census) + ") accepts, one function at a time; modules all of whose "
                      "functions (module_info/0,1 included) do. NOT the certified build's result: the "
                      "certified build is all or nothing for the whole program",
        "stages_not_measured": [s["stage"] for s in stages if not s["measured"] and s["on_certified_path"]],
    },
    "proofs": {k: proved[k] for k in ("table", "checked", "reason", "headline_proved")},
    "stages": stages,
    "mutation_escapes": mut,
    "counts": {
        "modules_input": raw["modules_input"],
        "modules_with_functions_besides_module_info": len(modules_fn),
        "functions": n,
        "functions_with_module_info": len(rows),
        "note": "modules_input counts .beam files; a module whose only functions are module_info/0,1 "
                "has no function in the function counts",
    },
    "seconds": raw["seconds"],
    "provenance": prov,
}
json.dump(out, sys.stdout, ensure_ascii=False, indent=1)
print()

t = truth["apps"]
summary = "headline {} · OTP certified build {} · apps {}/{} · per-fn upper {}/{} ({:.2f}%) · thm {} · mut esc {}/{} · x86-64".format(
    headline["functions"], "ok" if whole["compiled"] else "rejected", t["compiled"], t["total"],
    upper_fn, n, 100.0 * upper_fn / n if n else 0.0, "proved" if proved["headline_proved"] else "unproved" if proved["checked"] else "unchecked",
    mut["selection"]["escapes"], mut["lower_rt"]["escapes"])
if len(summary) > 140:
    sys.exit(f"combine: summary longer than 140 characters: {summary}")
with open(summary_p, "w") as f:
    f.write(summary + "\n")
