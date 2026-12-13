#!/usr/bin/env python3
"""Put the headline measurement together (`run.sh`).

usage: combine.py <raw.json> <functions.tsv> <truth.json> <proved.json> <provenance.json> <mutants.json>
                  <summary.txt> <functions-alone.tsv> <programs.json>
  writes headline.json on stdout and the one-line summary (<= 140 characters) to <summary.txt>.

Two numbers, named for what they are:
- headline: modules of OTP the certified build really compiles, each alone as one program, and
  their functions (module_info/0,1 excluded): `per_module_certified` below (`truth.py` units
  `mod:<m>`, the driver's `beamc --certified`, i.e. core `compile_program_certified`), counted
  only when the top theorem `endToEnd_all` is proved at this commit (`proved.py`). Otherwise 0,
  with the reason. All of OTP as one program is a column beside it (`otp_whole`, summary
  `otp whole ok/k fn` or `otp whole rejected`), not the headline.
- upper_bound_counterfactual: functions every stage checker the census measures accepts, one
  function at a time (`beamc_bench::headline`). The certified build is all or nothing, so this is
  NOT what it compiles: it is how far the stage checkers would let it get.
- per_module_certified: modules of OTP the certified build compiles each alone as one program
  (`truth.py` unit `mod:<m>`; calls to other modules are external, `linkExternal`), and their
  functions. While the driver refuses `--certified` for want of the selection validator this is 0;
  `build_side` then counts the modules the same path compiles with that refusal lifted AND whose
  every function (module_info/0,1 included) the selection checker accepts in the census of that
  module alone (`functions-alone.tsv`: the same census run on each .beam by itself, so a call to
  another module is lowered as the single-module build lowers it, not resolved in OTP). What
  the build side already gets through: an upper bound on the headline while the theorem is not
  closed, never counted in it.
- programs (`programs.py`): entry programs (programs.tsv) the certified build makes into an
  executable that runs and prints what `erl` prints on the same entry: k of n, every entry's
  verdict and the build's own message when it refuses.
Beside them, `mutation_escapes` (`mutants.py`): mutants the selection and lower_rt checkers accept
(summary `mut esc S/s, L/l`: selection escapes S of s mutants, lower_rt escapes L of l mutants;
both are measured or the whole headline is not measured, so `0/1.6M` is a count, never a gap),
and `unlock` (greedy): which rejection class, fixed next, makes the most modules / applications
fully accepted by the census (every class of every function, `functions.tsv`'s last column).
No number here includes the lift stage: the census lists it but only runs lift_program, with no
lift fragment check (NOT_CHECKED); the summary says so (`per-module N/M (k fn, no lift)`).
Since the driver no longer refuses `--certified` (the strict linear checker runs in the certified
build), per-module is what the driver compiles; build_side stays in the JSON beside it, with
`build_side_equals_driver` saying whether the two module sets agree.
"""
import collections, json, sys

raw_p, fns_p, truth_p, proved_p, prov_p, mut_p, summary_p, alone_p, prog_p = sys.argv[1:10]
raw = json.load(open(raw_p))
truth = json.load(open(truth_p))
proved = json.load(open(proved_p))
prov = json.load(open(prov_p))
mut = json.load(open(mut_p))
programs = json.load(open(prog_p))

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
# Stages the census lists but does not check: its verdict is Accept for every function the front
# end gets through (`headline.rs`, `program("lift", Verdict::Accept)`), not a stage checker's.
# They count as not measured, and every number here is "without" them.
NOT_CHECKED = {
    "lift": "the census only runs lift_program: no lift fragment check (allowlist) is wired, so "
            "every function that lifts counts as accepted; every number here excludes the lift stage",
}

rows = []
for line in open(fns_p):
    c = line.rstrip("\n").split("\t")
    if len(c) != 5 + len(census):
        sys.exit(f"combine: functions.tsv row with {len(c)} columns, expected {5 + len(census)}: {c[0]}")
    classes = [] if c[-1] == "-" else c[-1].split(";")
    rows.append({"module": c[2], "module_info": c[3] == "1", "v": dict(zip(census, c[4:-1])),
                 "classes": classes})
    if bool(classes) == all(v == "accept" for v in c[4:-1]):
        sys.exit(f"combine: functions.tsv classes disagree with the verdicts: {c[0]}")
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
    st = {"stage": name, "on_certified_path": ON_PATH.get(name), "measured": name in census and name not in NOT_CHECKED,
          "proved": proved.get("stages", {}).get(name, False),
          "proof_rows": [{k: x[k] for k in ("lemma", "proved", "why")}
                         for x in proved.get("rows", []) if x["stage"] == name]}
    if name in census and name not in NOT_CHECKED:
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
        st["not_measured_reason"] = NOT_CHECKED.get(name) or NOT_MEASURED_WHY.get(name, "not in the census")
    stages.append(st)

# A stage left in NOT_CHECKED after the census starts checking it would hide its rejections.
for s in NOT_CHECKED:
    if s in census and any(r["v"][s] != "accept" for r in rows):
        sys.exit(f"combine: the census now rejects functions at {s}; remove it from NOT_CHECKED")
checked = [s for s in census if s not in NOT_CHECKED]
upper_fn = sum(1 for r in fns if all(r["v"][s] == "accept" for s in checked))
upper_mod = modules_accepting(lambda r: all(r["v"][s] == "accept" for s in checked))

# Greedy unlock table. A module is unlocked once every rejection class of every one of its
# functions (module_info/0,1 included) is fixed; an application once all its modules are.
app_of = {u["unit"][len("mod:"):]: u["app"] for u in truth["modules"]["units"]}
blockers = collections.defaultdict(set)
fn_count = collections.Counter()
for r in rows:
    blockers[r["module"]].update(r["classes"])
    if not r["module_info"]:
        fn_count[r["module"]] += 1
apps_mods = collections.defaultdict(list)
for m in modules_all:
    apps_mods[app_of[m]].append(m)
class_modules = collections.Counter(c for m in modules_all for c in blockers[m])
fixed = set()
unlocked = {m for m in modules_all if not blockers[m]}
apps_done = {a for a, ms in apps_mods.items() if all(m in unlocked for m in ms)}
unlock_rows = []
for _ in range(10):
    best = None
    for c in sorted(class_modules):
        if c in fixed:
            continue
        f2 = fixed | {c}
        new_m = [m for m in modules_all if m not in unlocked and blockers[m] <= f2]
        u2 = unlocked | set(new_m)
        new_a = [a for a, ms in apps_mods.items() if a not in apps_done and all(m in u2 for m in ms)]
        key = (len(new_m), len(new_a), sum(fn_count[m] for m in new_m), class_modules[c])
        if best is None or key > best[0]:
            best = (key, c, new_m, new_a)
    if best is None:
        break
    key, c, new_m, new_a = best
    fixed.add(c)
    unlocked |= set(new_m)
    apps_done |= set(new_a)
    unlock_rows.append({
        "class": c, "modules_unlocked": len(new_m), "apps_unlocked": sorted(new_a),
        "functions_unlocked": key[2], "modules_blocked_by_class": class_modules[c],
        "modules_cumulative": len(unlocked), "apps_cumulative": len(apps_done),
        "example_modules": sorted(new_m)[:5]})

# The build side's selection verdicts: the census of each module alone, the program the
# single-module build compiles (a call to another module is not resolved there).
sel_col = 4 + census.index("selection")
sel_ok = {}
for line in open(alone_p):
    c = line.rstrip("\n").split("\t")
    if len(c) != 5 + len(census):
        sys.exit(f"combine: functions-alone.tsv row with {len(c)} columns, expected {5 + len(census)}: {c[0]}")
    sel_ok[c[2]] = sel_ok.get(c[2], True) and c[sel_col] == "accept"
if set(sel_ok) != set(modules_all):
    sys.exit(f"combine: functions-alone.tsv covers {len(sel_ok)} modules, the census {len(modules_all)}")
build_side = sorted(u["unit"][len("mod:"):] for u in truth["modules"]["units"]
                    if u["compiled_without_selection_check"] and sel_ok[u["unit"][len("mod:"):]])

whole = truth["otp"]
pm = truth["modules"]
reasons = []
if not proved["headline_proved"]:
    why = proved["reason"] or next((x["why"] for x in proved["rows"] if x["stage"] == "headline"), "unproved")
    reasons.append(f"endToEnd_all is not proved at this commit: {why}")
counted = not reasons
headline = {
    "functions": pm["functions_compiled"] if counted else 0,
    "modules": pm["compiled"] if counted else 0,
    "of": pm["total"],
    "definition": "modules of OTP the certified build (beamc --certified, core "
                  "compile_program_certified) compiles each alone as one program, and their functions "
                  "(module_info/0,1 excluded): per_module_certified, not its build side. Counted only when "
                  "endToEnd_all is proved at this commit (axioms only propext, Classical.choice, "
                  "Quot.sound)",
    "why_zero": reasons,
}
otp_whole = {
    "compiled": whole["compiled"],
    "functions": whole["functions"] if whole["compiled"] else 0,
    "modules": whole["modules"] if whole["compiled"] else 0,
    "message": whole["message"],
    "definition": "all of OTP as one program through the certified build (beamc --certified): "
                  "compiled or rejected, and the functions (module_info/0,1 excluded) it compiles. "
                  "A column beside the headline, never counted in it",
}
out = {
    "headline": headline,
    "otp_whole": otp_whole,
    "truth": truth,
    "upper_bound_counterfactual": {
        "functions": upper_fn,
        "modules": upper_mod,
        "definition": "functions (module_info/0,1 excluded) that every stage checker the census measures "
                      "(" + ", ".join(checked) + "; lift not checked) accepts, one function at a time; modules all of whose "
                      "functions (module_info/0,1 included) do. NOT the certified build's result: the "
                      "certified build is all or nothing for the whole program",
        "stages_not_measured": [s["stage"] for s in stages if not s["measured"] and s["on_certified_path"]],
    },
    "proofs": {**{k: proved[k] for k in ("table", "checked", "reason", "headline_proved")},
               **{k: proved.get(k) for k in ("tree", "statement_sha256", "statement_pinned", "pending", "checked_by")}},
    "stages": stages,
    "per_module_certified": {
        "modules": truth["modules"]["compiled"],
        "of": truth["modules"]["total"],
        "functions": truth["modules"]["functions_compiled"],
        "build_side": {
            "modules": len(build_side),
            "functions": sum(fn_count[m] for m in build_side),
            "definition": "modules the certified path compiles alone with the selection validator's "
                          "refusal lifted (compiled_without_selection_check) and whose every function "
                          "(module_info/0,1 included) linear_check accepts in the census (functions: "
                          "module_info/0,1 excluded). The selection verdicts come from the census of "
                          "the module alone (functions-alone.tsv), the program the single-module build "
                          "compiles: a call to another module is not resolved to its definition there",
            "modules_list": build_side,
            "build_side_equals_driver": build_side == sorted(
                u["unit"][len("mod:"):] for u in truth["modules"]["units"] if u["compiled"]),
        },
        "definition": truth["modules"]["definition"] + "; functions exclude module_info/0,1. The "
                      "headline once endToEnd_all is proved; build_side is an upper bound beside it, "
                      "never counted",
        "modules_compiled": sorted(u["unit"][len("mod:"):] for u in truth["modules"]["units"] if u["compiled"]),
    },
    "unlock": {
        "definition": "greedy: each row fixes the one rejection class (census, every class of every "
                      "function) that makes the most further modules fully accepted (ties: applications, "
                      "functions, modules the class appears in). Counted on the census "
                      "(" + ", ".join(checked) + "; fragment, lift and link not measured); a function's "
                      "selection classes are those of its production lowering when the certified "
                      "lower_rt rejects it, so fixing a class can reveal others",
        "modules_fully_accepted_now": sum(1 for m in modules_all if not blockers[m]),
        "rows": unlock_rows,
        "top_classes_by_modules": [{"class": c, "modules": k} for c, k in class_modules.most_common(15)],
    },
    "programs": programs,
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

def si(n):
    """A mutant count in the summary: 1613958 -> 1.6M, 2640 -> 2.6k."""
    return f"{n / 1e6:.1f}M" if n >= 10**6 else f"{n / 1e3:.1f}k" if n >= 10**3 else str(n)


t = truth["apps"]
# Proved: the headline is the per-module count, said once. Unproved: headline 0 and the
# per-module column (no lift: the census does not check the lift fragment).
lead = ("headline {}/{} ({} fn) · thm proved".format(headline["modules"], headline["of"], headline["functions"])
        if counted else "headline 0 · thm {} · per-module {}/{} ({} fn, no lift)".format(
            "unproved" if proved["checked"] else "pending" if proved.get("pending") else "unchecked", pm["compiled"], pm["total"], pm["functions_compiled"]))
# The whole-OTP build is all or nothing: rejected compiles 0 functions, so only ok carries a count.
summary = "{} · apps {}/{} · otp whole {} · prog {}/{} · mut esc {}/{}, {}/{}".format(
    lead, t["compiled"], t["total"],
    "ok/{} fn".format(otp_whole["functions"]) if whole["compiled"] else "rejected",
    programs["passed"], programs["total"],
    mut["selection"]["escapes"], si(mut["selection"]["result"]["mutants"]),
    mut["lower_rt"]["escapes"], si(mut["lower_rt"]["result"]["mutants"]))
if len(summary) > 140:
    sys.exit(f"combine: summary longer than 140 characters: {summary}")
with open(summary_p, "w") as f:
    f.write(summary + "\n")
