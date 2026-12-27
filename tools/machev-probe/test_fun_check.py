"""C16 / C17 negative control (U-RT-FUN-ROWS): `check.fun_check` on recorded MakeFun / ApplyFun
events (`fun-fixture.jsonl`, the fields the clauses read) passes them, and turns its clause red on
each altered copy. No gdb: `python3 tools/machev-probe/test_fun_check.py` (run.sh runs it first)."""
import collections, copy, json, os, re, struct, sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check  # noqa: E402
import linetab  # noqa: E402

lines = [json.loads(l) for l in open(os.path.join(here, "fun-fixture.jsonl"))]
head, evs = lines[0], lines[1:]
atoms = ["?"] * (1 + max(int(k) for k in head["atoms"]))
for k, v in head["atoms"].items():
    atoms[int(k)] = v
atoms.append("call_on_load_function")  # erlang:call_on_load_function/1, a builtin outside ADMITTED
EXC_ERROR = head["excError"]


# The image's local fun table (funtab-extract.py) for the recorded run: one row per recorded
# descriptor, at code start 0 (so the key is the absolute x-entry), with the descriptor's module,
# name and index, the arity of the recorded x-entry symbol (its parameters less num_free), and no module: the symbol names it. The clause compares the run against it; the alterations below change the table.
FUNTAB = {"code_start": 0, "rows": {}}
for e in evs:
    for side, k in (("post", "fun_out"), ("pre", "fun_in")):
        fe = ((e[side].get(k) or {}).get("fun") or {}).get("entry")
        if fe and fe["code"]:
            FUNTAB["rows"][(fe["code"], fe["num_free"])] = (
                fe["module"] >> 6, fe["name"] >> 6, fe["index"],
                int(re.match(r"beamx__.+__(\d+)__f\d+ ", fe["code_sym"]).group(1)) - fe["num_free"], None)


# The image's export rows for the recorded run (check.export_map): one per export event answered with a
# compiled entry, at that address
CODE_START = 0x555555600000
EXPORT_ROWS = [[e["pre"]["fun_in"]["fun"]["m"] >> 6, e["pre"]["fun_in"]["fun"]["f"] >> 6, e["pre"]["fun_in"]["a2"],
                e["post"]["fun_out"]["rax"] - CODE_START] for e in evs if e["name"] == "export"]
EXPORTS = check.export_map(EXPORT_ROWS, CODE_START)


def run(events, funtab=FUNTAB, exports=EXPORTS):
    stats, fails, ids = collections.Counter(), [], {}
    for e in events:
        check.fun_check(e, stats, lambda cl, msg: fails.append(cl), atoms, ids, EXC_ERROR, funtab, exports)
    return stats, fails


def by(name, events):
    return next(e for e in events if e["name"] == name)


errors = []
stats, fails = run(evs)
if fails:
    errors.append("recorded events fail: %r" % fails)
for key in ("c16-checked", "funidx-checked", "c17-local", "c17-badarity", "c17-badfun", "c17-export-entry",
            "c17-export-addr", "c17-none-undef", "c17-export-builtin", "c17-export-badarity", "c17-export-undef"):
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
    ("cell off its word", "makefun3", lambda e: fo(e)["fun"].__setitem__("cell", fo(e)["fun"]["cell"] + 4), "C16 makeFun cell"),
    ("descriptor in the constant area", "makefun3",
     lambda e: fo(e).__setitem__("lit", {"ro": [fo(e)["fun"]["entry"]["addr"] + 32, fo(e)["fun"]["entry"]["addr"] + 64]}),
     "C16 OffSeparated constant area"),
    ("descriptor in the constant area (apply)", "local3",
     lambda e: fo(e).__setitem__("lit", {"storage": [fi(e)["fun"]["entry"]["addr"] - 8, fi(e)["fun"]["entry"]["addr"] + 8]}),
     "C17 OffSeparated constant area"),
    # the export's own symbol (gdb's dotted alias, no arity) at another address than its row
    ("export entry of another arity", "export", lambda e: fo(e).__setitem__("rax", fo(e)["rax"] + 0x40), "C17 applyFun export entry address"),
    ("header capture count", "makefun3", lambda e: fo(e)["fun"].__setitem__("header_arity", 3), "C16 makeFun cell"),
    ("FunEntry arity", "makefun3", lambda e: fo(e)["fun"]["entry"].__setitem__("arity", 9), "C16 makeFun FunEntry"),
    ("FunEntry code", "makefun1", lambda e: fo(e)["fun"]["entry"].__setitem__("code", 0), "C16 makeFun FunEntry"),
    ("FunEntry module another atom", "makefun0",
     lambda e: fo(e)["fun"]["entry"].__setitem__("module", (12 << 6) | 0x0B), "C16 makeFun module"),
    ("x-entry of another module, as gdb dots it", "makefun0",
     lambda e: fo(e)["fun"]["entry"].__setitem__("code_sym", "beamx.other.lf_5fadd.2.f51 in section .text"), "C16 makeFun module"),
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
    # C17's export arm (FullRepr.exportFun, resolveMfa)
    ("export other entry", "export", lambda e: fo(e).__setitem__("rax_sym", "beamx.sfrows.loop in section .text"),
     "C17 applyFun export entry"),
    ("export argument changed", "export", lambda e: fo(e)["x"].__setitem__(0, ["int", 8]), "C17 applyFun export x registers"),
    ("export builtin through an entry", "export_builtin",
     lambda e: fo(e).__setitem__("rax_sym", "beamx.erlang.get_module_info in section .text"), "C17 applyFun export order"),
    ("export badarity other fun", "export_badarity",
     lambda e: fo(e)["reason_fun"].__setitem__("f", (43 << 6) | 0x0B), "C17 applyFun export badarity"),
    ("export badarity Args", "export_badarity",
     lambda e: fo(e)["excReason"][1][1][1][1].__setitem__(1, ["int", 7]), "C17 applyFun export badarity"),
    ("export badarity class throw", "export_badarity", lambda e: fo(e).__setitem__("excClass", 1),
     "C17 applyFun export badarity class"),
    ("export applied with 257 arguments", "export", lambda e: fi(e).__setitem__("a2", 257), "C17 applyFun arity past xMax"),
    ("export undef class exit", "export_undef", lambda e: fo(e).__setitem__("excClass", 3), "C17 applyFun export raise class"),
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

# an HDR_FUN without a FullRepr (code 0) is the row's no-behaviour case, not a passing badfun: counted apart and red
events = copy.deepcopy(evs)
fi(by("badarity", events))["fun"]["entry"]["code"] = 0
st, f = run(events)
if not any(k[1] == "c17-fun-no-repr-row-not-covered" for k in st) or st[("rt.ApplyFun", "c17-badfun")] != 1:
    errors.append("code-0 closure not counted apart: %r %r" % (dict(st), f))
if "C17 applyFun fun FullRepr" not in f:
    errors.append("code-0 closure: C17 applyFun fun FullRepr not red (got %r)" % f)

# the image side (`Image.funIndexOf`): the run's index against another row +20, or no row
key3 = next(k for k in FUNTAB["rows"] if k[1] == 3)
TABLE_ALTERATIONS = [
    ("image row other index", lambda t: t.__setitem__(key3, t[key3][:2] + (t[key3][2] + 1,) + t[key3][3:]), ["C16 funIndexAt image", "C17 funIndexAt image"]),
    ("image row other name", lambda t: t.__setitem__(key3, (t[key3][0], t[key3][1] + 1) + t[key3][2:]), ["C16 funIndexAt image", "C17 funIndexAt image"]),
    ("image function of another arity", lambda t: t.__setitem__(key3, t[key3][:3] + (t[key3][3] + 1,) + t[key3][4:]), ["C16 funIndexAt image", "C17 funIndexAt image"]),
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
# the runtime gives the closure the arity the call gives it, and that is not the image's function's: every other
# clause of C16 holds of it
events = copy.deepcopy(evs)
wrong = by("makefun3", events)
fi(wrong)["a2"] += 1
fo(wrong)["fun"]["entry"]["arity"] += 1
_, f = run([wrong])
if f != ["C16 funIndexAt image"]:
    errors.append("arity not the image's function's: C16 funIndexAt image alone not red (got %r)" % f)
# a row whose arity no symbol gives: undecided
st, f = run(copy.deepcopy(evs), {"code_start": 0, "rows": {k: v[:3] + (None, None) for k, v in FUNTAB["rows"].items()}})
if f or not st[("rt.MakeFun", "funidx-undecided")] or st[("rt.MakeFun", "funidx-arity-checked")]:
    errors.append("no arity in the row not counted undecided: %r %r" % (dict(st), f))
# no table: counted undecided, not passed
st, _ = run(copy.deepcopy(evs), None)
if not st[("rt.MakeFun", "funidx-undecided")] or st[("rt.MakeFun", "funidx-checked")]:
    errors.append("no table not counted undecided: %r" % dict(st))

# the image's export table: a row with another address, or none, is red; without the table or the code
# start the entry is undecided (check.py OBSERVED: run.sh red), never passed
(XM, XF, XA, XE), = EXPORT_ROWS
EXPORT_ALTERATIONS = [
    ("export row other entry", [[XM, XF, XA, XE + 0x40]], CODE_START, "C17 applyFun export entry address"),
    ("export row of another arity only", [[XM, XF, XA + 1, XE]], CODE_START, "C17 applyFun exportOf none"),
    ("no export row", [], CODE_START, "C17 applyFun exportOf none"),
    ("no code start", EXPORT_ROWS, None, None),
    ("no export table", None, CODE_START, None),
]
for name, rows, start, clause in EXPORT_ALTERATIONS:
    st, f = run(copy.deepcopy(evs), exports=check.export_map(rows, start))
    ok = clause in f if clause else not f and st[("rt.ApplyFun", "c17-export-addr-undecided")] == 1 and not st[("rt.ApplyFun", "c17-export-addr")]
    if not ok:
        errors.append("%s: fails %r, stats %r" % (name, f, dict(st)))
# a listed export answered undef is counted apart from a missing one
ex = by("export_undef", evs)["pre"]["fun_in"]
st, f = run(copy.deepcopy(evs), exports=check.export_map(EXPORT_ROWS + [[ex["fun"]["m"] >> 6, ex["fun"]["f"] >> 6, ex["a2"], 0x40]], CODE_START))
if f or st[("rt.ApplyFun", "c17-export-listed-undef")] != 1 or st[("rt.ApplyFun", "c17-none-undef")]:
    errors.append("listed export answered undef: fails %r, stats %r" % (f, dict(st)))

# the export arm's not-covered / count-only cases: each counted under its own key, none red
COUNTED = [
    ("export cell with arity word 300", "export", lambda e: fi(e)["fun"].__setitem__("arity_word", (300 << 4) | 0xF),
     "c17-export-no-repr-row-not-covered"),
    ("admitted builtin raising", "export_builtin",
     lambda e: (fo(e).__setitem__("rax", 0), fo(e).__setitem__("excClass", 1)), "c17-export-builtin-raised"),
    ("builtin outside ADMITTED", "export_builtin",
     lambda e: fi(e)["fun"].__setitem__("f", (len(atoms) - 1) << 6 | 0x0B), "c17-export-nonadmitted-builtin-row-not-covered"),
]
for name, ev, alter, key in COUNTED:
    events = copy.deepcopy(evs)
    alter(by(ev, events))
    st, f = run(events)
    if st[("rt.ApplyFun", key)] != 1 or f:
        errors.append("%s: not counted as %s alone (%r %r)" % (name, key, dict(st), f))

# an export of erlang:apply/2,3 is unwrapped by resolveUnwrapped (C17 delegates to unwrap_check)
events = copy.deepcopy(evs)
ex = by("export_badarity", events)
fi(ex)["fun"].update({"m": (25 << 6) | 0x0B, "f": (77 << 6) | 0x0B, "arity_word": (2 << 4) | 0xF})
fi(ex)["uw"] = [{"n": 2, "cells": 0, "nil": False}]
atoms_apply = atoms + ["?"] * max(0, 78 - len(atoms))
atoms_apply[77] = "apply"
st, ids, f = collections.Counter(), {}, []
for e in events:
    check.fun_check(e, st, lambda cl, msg: f.append(cl), atoms_apply, ids, EXC_ERROR)
if st[("rt.ApplyFun", "c26-uw-badarg-improper")] != 1 or "C26 applyMfa unwrap badarg" not in f:
    errors.append("export of erlang:apply/2 did not run unwrap_check: %r %r" % (dict(st), f))

# a local closure past CTX_X_MAX_ARGS (300 captures): `resolve_local_fun` raises
# system_limit (exports.rs:1810-1813); counted and checked, red when it returns an entry or another
# reason
atoms_sl = atoms + ["?"] * max(0, 91 - len(atoms))
atoms_sl[90] = "system_limit"
def system_limit_run(rax, reason):
    events = copy.deepcopy(evs)
    e = by("local3", events)
    fi(e)["fun"]["caps"] = (fi(e)["fun"]["caps"] * 300)[:300]
    fo(e).update({"rax": rax, "excClass": EXC_ERROR, "excReason": reason})
    st, f = collections.Counter(), []
    for ev in events:
        check.fun_check(ev, st, lambda cl, msg: f.append(cl), atoms_sl, {}, EXC_ERROR)
    return st, f
st, f = system_limit_run(0, ["atom", 90])
if st[("rt.ApplyFun", "c17-system-limit")] != 1 or f:
    errors.append("system_limit closure not passed: %r %r" % (dict(st), f))
for name, rax, reason in (("system_limit returning an entry", 0x1234, ["atom", 90]),
                          ("system_limit with another reason", 0, ["atom", 12])):
    _, f = system_limit_run(rax, reason)
    if "C17 applyFun system_limit" not in f:
        errors.append("%s: C17 applyFun system_limit not red (got %r)" % (name, f))

# the dotted form of the module's own symbol is decided, and passes
e = copy.deepcopy(by("makefun0", evs))
fo(e)["fun"]["entry"]["code_sym"] = "beamx.%s.lf_5fadd.2.f51 in section .text" % check.sym_module(fo(e)["fun"]["entry"]["code_sym"])
st, f = run([e])
if f or st[("rt.MakeFun", "c16-module-undecided")] or not st[("rt.MakeFun", "c16-checked")]:
    errors.append("dotted x-entry symbol: %r %r" % (dict(st), f))

# an image without the x-entry's symbol (a certified one): the module is the fun table's `module`, the line table's
e = copy.deepcopy(by("makefun0", evs))
fe = fo(e)["fun"]["entry"]
fe["code_sym"] = "No symbol matches %d." % fe["code"]
for name, module, want in (("its module", fe["module"] >> 6, (1, 0, 0)), ("another module", 12, (1, 0, 1)), ("no module", None, (0, 1, 0))):
    key = (fe["code"], fe["num_free"])
    st, f = run([e], {"code_start": 0, "rows": {**FUNTAB["rows"], key: FUNTAB["rows"][key][:4] + (module,)}})
    got = (st[("rt.MakeFun", "c16-module-line-table")], st[("rt.MakeFun", "c16-module-undecided")], f.count("C16 makeFun module"))
    if got != want or len(f) != want[2]:
        errors.append("no symbol, the line table gives %s: %r %r, not %r" % (name, got, f, want))

# an image with both: the line table's module has to be the symbol's
e = by("makefun0", evs)
fe = fo(e)["fun"]["entry"]
for name, module, want in (("its module", fe["module"] >> 6, []), ("another module", 12, ["C16 makeFun module line table"]), ("no atom", 1 << 20, ["C16 makeFun module line table"])):
    key = (fe["code"], fe["num_free"])
    st, f = run([e], {"code_start": 0, "rows": {**FUNTAB["rows"], key: FUNTAB["rows"][key][:4] + (module,)}})
    if f != want or st[("rt.MakeFun", "c16-module-both")] != 1:
        errors.append("a symbol, the line table gives %s: %r %r, not %r" % (name, dict(st), f, want))

# linetab.py on the two forms encode/pcln.rs writes: m1:f2/3 at 0x10, m1:f4/0 at 0x40 (two rows), m5:f6/1 at 0x2008
ROWS, FUNS = ((0x10, 0), (0x40, 0), (0x48, 7), (0x2008, 0)), ((0, 1, 2, 3), (1, 1, 4, 0), (3, 5, 6, 1))
def line_table(paged, funs=FUNS, first=(0, 3, 3, 4)):
    t = struct.pack("<4I", len(ROWS), linetab.COMPACT_PCLN | (linetab.PAGED_PCLN if paged else 0) | 2, len(funs), 0)
    if paged:
        t += struct.pack("<5I", 3, *first) + b"".join(struct.pack("<I", (pc & 0xFFF) << 20 | line) for pc, line in ROWS)
    else:
        t += b"".join(struct.pack("<2I", *row) for row in ROWS)
    return t + b"".join(struct.pack("<3I2H", *f, 0) for f in funs) + struct.pack("<2I", 1, 5)
WANT = {0x10: (1, 2, 3), 0x40: (1, 4, 0), 0x2008: (5, 6, 1)}
for paged in (True, False):
    if linetab.function_entries(line_table(paged)) != WANT:
        errors.append("line table (paged %s): %r" % (paged, linetab.function_entries(line_table(paged))))
if linetab.function_entries(struct.pack("<2I", 4, linetab.PAGED_PCLN | 2) + bytes(64)) is not None:
    errors.append("a packed line table is read as a plain one")
for name, t in (("a byte short", line_table(True)[:-1]), ("a word long", line_table(False) + bytes(4)), ("a run past the rows", line_table(True, FUNS[:2] + ((4, 5, 6, 1),))),
                ("runs out of order", line_table(True, (FUNS[1], FUNS[0], FUNS[2]))), ("a page directory that ends early", line_table(True, first=(0, 3, 3, 3)))):
    try:
        errors.append("line table, %s: read as %r" % (name, linetab.function_entries(t)))
    except (ValueError, struct.error):
        pass
# x-entries at 0x100: mov rdi,[r15+0x78]; mov r10,[r15+0x100]; mov [r11+8],r10; jmp
MOVS = bytes.fromhex("498b7f78" "4d8b9700010000" "4d895308")
jmp = lambda to, movs=MOVS: movs + b"\xe9" + struct.pack("<i", to - (0x100 + len(movs) + 5))
for name, code, want in (("three moves", jmp(0x40), (1, 4, 0)), ("no parameter", jmp(0x2008, b""), (5, 6, 1)), ("into a function", jmp(0x48), None),
                         ("an add first", jmp(0x40, bytes.fromhex("4983c708")), None), ("a move of registers", jmp(0x40, bytes.fromhex("4889c7")), None),
                         ("cut short", jmp(0x40)[:-1], None)):
    if linetab.xentry_function(code, 0x100, WANT) != want:
        errors.append("x-entry, %s: %r, not %r" % (name, linetab.xentry_function(code, 0x100, WANT), want))

for e in errors:
    print("FAIL", e)
if __name__ == "__main__":
    print("test_fun_check: %d alterations, %s" % (len(MUTATIONS) + len(TABLE_ALTERATIONS) + len(EXPORT_ALTERATIONS) + len(COUNTED) + 31, "ok" if not errors else "%d failed" % len(errors)))
if errors or __name__ == "__main__":
    sys.exit(1 if errors else 0)
