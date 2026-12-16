"""C16 / C17 negative control (U-RT-FUN-ROWS): `check.fun_check` on recorded MakeFun / ApplyFun
events (`fun-fixture.jsonl`, the fields the clauses read) passes them, and turns its clause red on
each altered copy. No gdb: `python3 tools/machev-probe/test_fun_check.py` (run.sh runs it first)."""
import collections, copy, json, os, sys

sys.set_int_max_str_digits(0)
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check  # noqa: E402

lines = [json.loads(l) for l in open(os.path.join(here, "fun-fixture.jsonl"))]
head, evs = lines[0], lines[1:]
atoms = ["?"] * (1 + max(int(k) for k in head["atoms"]))
for k, v in head["atoms"].items():
    atoms[int(k)] = v
EXC_ERROR = head["excError"]


# The image's local fun table (funtab-extract.py) for the recorded run: one row per recorded
# descriptor, at code start 0 (so the key is the absolute x-entry), with the descriptor's module,
# name and index. The clause compares the run against it; the alterations below change the table.
FUNTAB = {"code_start": 0, "rows": {}}
for e in evs:
    for side, k in (("post", "fun_out"), ("pre", "fun_in")):
        fe = ((e[side].get(k) or {}).get("fun") or {}).get("entry")
        if fe and fe["code"]:
            FUNTAB["rows"][(fe["code"], fe["num_free"])] = (fe["module"] >> 6, fe["name"] >> 6, fe["index"])


def run(events, funtab=FUNTAB):
    stats, fails, ids = collections.Counter(), [], {}
    for e in events:
        check.fun_check(e, stats, lambda cl, msg: fails.append(cl), atoms, ids, EXC_ERROR, funtab)
    return stats, fails


def by(name, events):
    return next(e for e in events if e["name"] == name)


errors = []
stats, fails = run(evs)
if fails:
    errors.append("recorded events fail: %r" % fails)
for key in ("c16-checked", "funidx-checked", "c17-local", "c17-badarity", "c17-badfun", "c17-export-row-not-covered"):
    if not any(k[1] == key and n > 0 for k, n in stats.items()):
        errors.append("recorded events: no %s" % key)
if any(k[1] in ("fun-undecided", "c16-module-undecided", "fun-regions-incomplete", "funidx-undecided") for k in stats):
    errors.append("recorded events undecided: %r" % dict(stats))


def fo(e):
    return e["post"]["fun_out"]


def fi(e):
    return e["pre"]["fun_in"]


def region_lo(e, r):
    return int(fo(e)["regions"][r][0]) + 64


MUTATIONS = [
    # (name, event, alteration, the clause that must turn red)
    ("capture swapped", "makefun3", lambda e: fo(e)["fun"]["caps"].reverse(), "C16 makeFun captures"),
    ("header capture count", "makefun3", lambda e: fo(e)["fun"].__setitem__("header_arity", 3), "C16 makeFun cell"),
    ("FunEntry arity", "makefun3", lambda e: fo(e)["fun"]["entry"].__setitem__("arity", 9), "C16 makeFun FunEntry"),
    ("FunEntry code", "makefun1", lambda e: fo(e)["fun"]["entry"].__setitem__("code", 0), "C16 makeFun FunEntry"),
    ("FunEntry module another atom", "makefun0",
     lambda e: fo(e)["fun"]["entry"].__setitem__("module", (12 << 6) | 0x0B), "C16 makeFun module"),
    ("descriptor in young", "makefun3", lambda e: fo(e)["fun"]["entry"].__setitem__("addr", region_lo(e, "young")), "C16 OffSeparated"),
    ("descriptor in stack", "makefun3", lambda e: fo(e)["fun"]["entry"].__setitem__("addr", region_lo(e, "stack")), "C16 OffSeparated"),
    ("descriptor in ctx", "makefun0", lambda e: fo(e)["fun"]["entry"].__setitem__("addr", int(fo(e)["regions"]["ctx"][0])), "C16 OffSeparated"),
    ("wrong entry returned", "local3", lambda e: fo(e).__setitem__("rax", fo(e)["rax"] + 4), "C17 applyFun entry"),
    ("capture missing", "local3", lambda e: fo(e)["x"].__setitem__(-1, ["int", 6]), "C17 applyFun x registers"),
    ("argument changed", "local3", lambda e: fo(e)["x"].__setitem__(0, ["int", 6]), "C17 applyFun x registers"),
    ("allocates", "local3", lambda e: fo(e).__setitem__("heap_top", fo(e)["heap_top"] + 16), "C17 applyFun allocates"),
    ("descriptor in young (apply)", "local3",
     lambda e: fi(e)["fun"]["entry"].__setitem__("addr", region_lo(e, "young")), "C17 OffSeparated"),
    ("badarity Args", "badarity", lambda e: fo(e)["excReason"][1][1][1][1].__setitem__(1, ["int", 7]), "C17 applyFun badarity"),
    ("badarity other fun", "badarity", lambda e: fo(e)["reason_fun"]["entry"].__setitem__("addr", 8), "C17 applyFun badarity"),
    ("badarity returns", "badarity", lambda e: fo(e).__setitem__("rax", 8), "C17 applyFun badarity"),
    ("badarity class throw", "badarity", lambda e: fo(e).__setitem__("excClass", 1), "C17 applyFun badarity class"),
    ("badfun reason badarity", "badfun", lambda e: fo(e)["excReason"][1].__setitem__(0, ["atom", 12]), "C17 applyFun badfun"),
    ("badfun class exit", "badfun", lambda e: fo(e).__setitem__("excClass", 3), "C17 applyFun badfun class"),
]

for name, ev, alter, clause in MUTATIONS:
    events = copy.deepcopy(evs)
    alter(by(ev, events))
    _, f = run(events)
    if clause not in f:
        errors.append("%s: %s not red (got %r)" % (name, clause, f))

# the same x-entry with another (module, index) across two calls: funIndexAt is not a function
events = copy.deepcopy(evs)
twin = copy.deepcopy(by("makefun3", events))
fo(twin)["fun"]["entry"]["index"] += 1
_, f = run(events + [twin])
if "C16 funIndexAt" not in f:
    errors.append("same x-entry, other index: C16 funIndexAt not red (got %r)" % f)

# an HDR_FUN without a FullRepr (code 0) is the row's no-behaviour case, not a passing badfun
events = copy.deepcopy(evs)
fi(by("badarity", events))["fun"]["entry"]["code"] = 0
st, f = run(events)
if not any(k[1] == "c17-fun-no-repr-row-not-covered" for k in st) or st[("rt.ApplyFun", "c17-badfun")] != 1:
    errors.append("code-0 closure not counted apart: %r %r" % (dict(st), f))

# the image side (`Image.funIndexOf`): the run's index against another row +20, or no row
key3 = next(k for k in FUNTAB["rows"] if k[1] == 3)
TABLE_ALTERATIONS = [
    ("image row other index", lambda t: t.__setitem__(key3, t[key3][:2] + (t[key3][2] + 1,)), ["C16 funIndexAt image", "C17 funIndexAt image"]),
    ("image row other name", lambda t: t.__setitem__(key3, (t[key3][0], t[key3][1] + 1, t[key3][2])), ["C16 funIndexAt image", "C17 funIndexAt image"]),
    ("no image row", lambda t: t.pop(key3), ["C16 funIndexAt image", "C17 funIndexAt image"]),
]
for name, alter, clauses in TABLE_ALTERATIONS:
    t = {"code_start": 0, "rows": dict(FUNTAB["rows"])}
    alter(t["rows"])
    _, f = run(copy.deepcopy(evs), t)
    for clause in clauses:
        if clause not in f:
            errors.append("%s: %s not red (got %r)" % (name, clause, f))
# the run's descriptor carries another index than the image's row (the table unchanged)
events = copy.deepcopy(evs)
fo(by("makefun3", events))["fun"]["entry"]["index"] += 1
_, f = run(events)
if "C16 funIndexAt image" not in f:
    errors.append("descriptor other index: C16 funIndexAt image not red (got %r)" % f)
# no table: counted undecided, not passed
st, _ = run(copy.deepcopy(evs), None)
if not st[("rt.MakeFun", "funidx-undecided")] or st[("rt.MakeFun", "funidx-checked")]:
    errors.append("no table not counted undecided: %r" % dict(st))

for e in errors:
    print("FAIL", e)
print("test_fun_check: %d alterations, %s" % (len(MUTATIONS) + len(TABLE_ALTERATIONS) + 4, "ok" if not errors else "%d failed" % len(errors)))
sys.exit(1 if errors else 0)
