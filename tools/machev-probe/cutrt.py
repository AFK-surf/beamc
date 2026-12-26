#!/usr/bin/env python3
"""cutrt.sh's tables: what the certified images call of `abi_names/native_thunk.rs`, and what refuses the rest.

usage: cutrt.py image <build> <program> <rows> <dir> <native_thunk.rs>      a line per entry; exit 1 when a call of one of
                                                                            `rows` was not probed, or one was not judged,
                                                                            or a fun or a comparison was not decided
       cutrt.py summary <cutrt.tsv> <census strict> <census cut> <native_thunk.rs>   a line per entry; exit 1 when one is
                                                                            neither called nor refused by either build
"""
import collections
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from nc_rows import NC_BARRIERS  # noqa: E402

# No instruction of the compiler calls these two (README, C33): no function can be written for them.
NO_CALLER = {"BifDiv", "BifRem"}


def entries(path):
    """[(name, symbol)] of the macro's lines `Name => symbol[, helper];`."""
    return re.findall(r"^\s*(\w+) => (beamrt_\w+)[,;]", open(path).read(), re.M)


def callees():
    """entry symbol -> row (probe.py SYMS)."""
    syms = dict(re.findall(r'^\s*"(beamrt_\w+)": "([\w.]+)",', open(os.path.join(HERE, "probe.py")).read(), re.M))
    return {**syms, **{sym: callee for callee, sym in NC_BARRIERS.values()}}


# check.py's counts of what C16 / C17 could not decide of a fun, by the words in their names (check.py puts some of the names
# together, `repr_note`), not by its table OBSERVED, which can lose one: none of them fails a clause
NOT_DECIDED = re.compile("undecided|incomplete|not-covered|beyond-max-args|listed-undef")


def funs_not_decided(check, calls, returns):
    """What check.txt leaves open of the funs the image made or applied: a count whose name NOT_DECIDED finds, a return of MakeFun that
    C16 did not compare with the image's row and with the arity of its function, or a call of MakeFun that did not return
    (it always does, but where the runtime ends the instance: certified::gate_local_fun)."""
    out = []
    for clause, callee in (("C16", "rt.MakeFun"), ("C17", "rt.ApplyFun")):
        line = re.search(r"^- %s %s: (.*)$" % (clause, re.escape(callee)), check, re.M)
        n = {k: int(v) for k, v in (kv.rsplit(" ", 1) for kv in line.group(1).split(", "))} if line else {}
        out += ["%s %s %d" % (callee, k, n[k]) for k in sorted(n) if n[k] and NOT_DECIDED.search(k)]
        if callee == "rt.MakeFun":
            out += ["%s: %d calls, %d returns" % (callee, calls[callee], returns[callee])] if calls[callee] != returns[callee] else []
            out += ["%s: %d returns, %s %d" % (callee, returns[callee], k, n.get(k, 0))
                    for k in ("c16-checked", "funidx-checked", "funidx-arity-checked") if n.get(k, 0) != returns[callee]]
    return out


def cmps_not_decided(check, calls):
    """What check.txt leaves open of the image's BifCmp calls (C29's line): a call without a model answer to compare, an operand or a
    stack not read, no equal or no unequal answer, or none on the slow path. C29 fails no clause for any of them."""
    if not calls["rt.BifCmp"]:
        return []
    line = re.search(r"^- C29 termCmp rt\.BifCmp +calls (\d+): order (\d+) \((.*?)\), exact (\d+) \(eq (\d+), ne (\d+), .*slow path (\d+), .*$", check, re.M)
    if not line:
        return ["rt.BifCmp: no C29 line"]
    n, order, _, exact, eq, ne, slow = (int(x) if x.isdigit() else x for x in line.groups())
    out = ["rt.BifCmp: %d calls, %d returns judged" % (calls["rt.BifCmp"], order + exact)] if not calls["rt.BifCmp"] == n == order + exact else []
    out += ["rt.BifCmp: no %s" % w for w, k in (("equal answer", eq), ("unequal answer", ne), ("slow path", slow)) if not k]
    return out + ["rt.BifCmp: undecided %s" % u for u in re.findall(r"undecided (\d+)", line.group(0)) if int(u)]


def image(build, program, rows, d, src):
    names = {l.split()[-1] for l in subprocess.run(["nm", os.path.join(d, "symfile")], capture_output=True, text=True, check=True).stdout.splitlines()}
    calls, returns = collections.Counter(), collections.Counter()
    for l in open(os.path.join(d, "events.jsonl")):
        e = json.loads(l)
        # the probe stops at the thunk and at the function it runs for Yield and Raise: the thunk's own call is no call of the image
        if "callee" in e and not e["site"].startswith("beamrt_"):
            calls[e["callee"]] += 1
            returns[e["callee"]] += e["post"] is not None
    check = open(os.path.join(d, "check.txt")).read()
    failed = {c: n for c, n in re.findall(r"^- (\S+)\s+events\s+\d+.*?hard-failures (\d+)", check, re.M)}
    row = callees()
    for name, sym in entries(src):
        c = row.get(sym)
        print("\t".join((build, program, name, "linked" if sym in names else "absent", *(
            ("not probed", "-", "-") if c is None else (str(calls[c]), str(returns[c]), failed.get(c, "not judged") if calls[c] else "-")))))
    unjudged = sorted(c for c in calls if calls[c] and c in row.values() and c not in failed)
    if unjudged:
        print("cutrt: %s: check.txt has no verdict on %s" % (program, ", ".join(unjudged)), file=sys.stderr)
    missing = [r for r in rows.split(",") if not calls[r]]
    if missing:
        print("cutrt: %s is there for %s, which it did not call" % (program, ", ".join(missing)), file=sys.stderr)
    undecided = funs_not_decided(check, calls, returns) + cmps_not_decided(check, calls)
    if undecided:
        print("cutrt: %s: not decided: %s" % (program, "; ".join(undecided)), file=sys.stderr)
    return 1 if missing or unjudged or undecided else 0


def census(path):
    """entry symbol -> [(function, what refuses it)] of cutnot.erl's functions (b2-census)."""
    lines = [l.rstrip("\n").split("\t") for l in open(path)]
    at = {k: i for i, k in enumerate(next(l for l in lines if l[0] == "name"))}
    out = collections.defaultdict(list)
    for l in lines:
        if l[0].startswith("cutnot:") and l[at["module_info"]] == "0":
            why = [k + " " + l[at[k]] for k in ("narrow", "lower_rt", "selection", "unmodeled_relocs") if l[at[k]] not in ("-", "accept")]
            for sym in l[at["thunks"]].split(";"):
                out[sym].append((l[0].split(":", 1)[1], why))
    return out


def summary(tsv, strict, cut, src):
    called, programs, row = collections.defaultdict(list), collections.defaultdict(list), callees()
    for l in open(tsv):
        build, program, name, state, calls, returns, failed = l.rstrip("\n").split("\t")
        if state == "refused":
            for r in name.split(","):
                programs[build, r].append("%s.erl: %s" % (program, calls))
        elif calls.isdigit() and int(calls):
            called[build, name].append("%s: %s calls, %s returns, %s failed" % (program, calls, returns, failed))
    rc, refused = 0, {"strict": census(strict), "cut": census(cut)}
    for name, sym in entries(src):
        for build in ("strict", "cut"):
            why = sorted((w for w in refused[build][sym] if w[1]), key=lambda w: len("".join(w[1])))
            if called[build, name]:
                said = "called\t" + "; ".join(called[build, name])
            elif programs[build, row.get(sym)]:
                said = "refused\t" + "; ".join(programs[build, row[sym]])
            elif why:
                said = "refused\tcutnot:%s: %s" % (why[0][0], "; ".join(why[0][1]))
            elif name in NO_CALLER:
                said = "no caller\tno instruction of the compiler calls it"
            else:
                said, rc = "unknown\tneither called nor refused", 1
            print("%s\t%s\t%s" % (name, build, said))
    return rc


if __name__ == "__main__":
    sys.exit({"image": image, "summary": summary}[sys.argv[1]](*sys.argv[2:]))
