"""C26 negative control (U-RT-APPLYMFA-TERMS): `check.applymfa_terms_check` (CallRt ApplyMfa, the
dynamic M:F(Args)) and `check.c26_packed_check` (applyMfaPacked's undef arm) pass the runtime's
answers and turn their clause red on each altered copy; so does `check.unwrap_check` for what
`erlang:apply/2,3` unwraps to. The events carry only the words the clauses
read. No gdb: `python3 tools/machev-probe/test_c26_check.py` (run.sh runs it first)."""
import collections, copy, os, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check  # noqa: E402

ATOMS = ["undef", "badarg", "lists", "reverse", "sfrows", "nothing_here", "erlang", "get_module_info", "apply", "call_on_load_function"]
EXC_ERROR, EXC_THROW = 0x8B, 0x4B
A = {n: i for i, n in enumerate(ATOMS)}


def atom(n):
    return (A[n] << 6) | 0x0B


def small(i):
    return (i << 4) | 0xF


def call(m, f, arity, x, rax, rax_sym=None, cls=0, reason=None, x_after=None):
    return {"callee": "rt.ApplyMfa",
            "pre": {"fun_in": {"a1": m, "a2": f, "a3": arity, "x": x, "m_value": None, "f_value": None}},
            "post": {"fun_out": {"rax": rax, "rax_sym": rax_sym, "x": x if x_after is None else x_after,
                                 "excClass": cls, "excReason": reason,
                                 "regions": {"stack": [0, 8], "young": [8, 16]}}}}


ARGS = [["cons", ["int", 1], ["cons", ["int", 2], ["nil"]]]]
CASES = {
    # a computed module: lists:reverse/1's x-entry, x0 unchanged
    "export": call(atom("lists"), atom("reverse"), 1, ARGS, 0x401000, "beamx__lists__reverse__1"),
    # an admitted builtin through beamc_xret
    "builtin": call(atom("erlang"), atom("get_module_info"), 1, [["atom", A["sfrows"]]], 0x402000, "beamc_xret"),
    # no such export: 0, error:undef
    "undef": call(atom("sfrows"), atom("nothing_here"), 1, [["int", 1]], 0, None, EXC_ERROR, ["atom", A["undef"]]),
    # a non-atom module: 0, error:badarg (before the arity)
    "badarg": call(small(42), atom("reverse"), 0, [], 0, None, EXC_ERROR, ["atom", A["badarg"]]),
    # a non-atom function at an arity past xMax: still badarg (bad_apply comes first)
    "badarg-xmax": call(atom("lists"), small(1), 300, [], 0, None, EXC_ERROR, ["atom", A["badarg"]]),
    # an arity at CTX_X_MAX_ARGS: 0, error:undef
    "undef-xmax": call(atom("lists"), atom("reverse"), 256, [], 0, None, EXC_ERROR, ["atom", A["undef"]]),
}
EXPECT = {"export": "c26-export-entry", "builtin": "c26-export-builtin", "undef": "c26-export-undef",
          "badarg": "c26-badarg", "badarg-xmax": "c26-badarg", "undef-xmax": "c26-undef-xmax"}


def run_terms(e, exports=None):
    stats, fails = collections.Counter(), []
    check.fun_check(e, stats, lambda cl, msg: fails.append(cl), ATOMS, {}, EXC_ERROR, None, exports)
    return stats, fails


errors = []
for name, e in CASES.items():
    st, f = run_terms(copy.deepcopy(e))
    if f or st[("rt.ApplyMfa", EXPECT[name])] != 1:
        errors.append("%s: fails %r, stats %r" % (name, f, dict(st)))


def fo(e):
    return e["post"]["fun_out"]


MUTATIONS = [
    ("badarg as throw", "badarg", lambda e: fo(e).__setitem__("excClass", EXC_THROW), "C26 applyMfa terms badarg"),
    ("badarg answered undef", "badarg", lambda e: fo(e).__setitem__("excReason", ["atom", A["undef"]]), "C26 applyMfa terms badarg"),
    ("badarg returning an entry", "badarg-xmax", lambda e: fo(e).__setitem__("rax", 0x401000), "C26 applyMfa terms badarg"),
    ("undef past xMax answered badarg", "undef-xmax", lambda e: fo(e).__setitem__("excReason", ["atom", A["badarg"]]),
     "C26 applyMfa terms undef past xMax"),
    ("undef past xMax returning", "undef-xmax", lambda e: fo(e).__setitem__("rax", 0x401000), "C26 applyMfa terms undef past xMax"),
    ("undef as throw", "undef", lambda e: fo(e).__setitem__("excClass", EXC_THROW), "C26 applyMfa terms export raise class"),
    ("another export's entry", "export", lambda e: fo(e).__setitem__("rax_sym", "beamx__lists__nth__2"), "C26 applyMfa terms export entry"),
    ("another export's dotted alias", "export", lambda e: fo(e).__setitem__("rax_sym", "beamx.lists.nth"), "C26 applyMfa terms export entry"),
    ("argument changed", "export", lambda e: fo(e).__setitem__("x", [["nil"]]), "C26 applyMfa terms export x registers"),
    ("admitted builtin through an export", "builtin",
     lambda e: fo(e).__setitem__("rax_sym", "beamx__erlang__get_module_info__1"), "C26 applyMfa terms export order"),
]
for name, ev, alter, clause in MUTATIONS:
    e = copy.deepcopy(CASES[ev])
    alter(e)
    _, f = run_terms(e)
    if clause not in f:
        errors.append("%s: %s not red (fails %r)" % (name, clause, f))

# gdb's dotted alias of an x-entry, names escaped (`beamx.init.get_5fargument`): the same export
st, f = run_terms(call(atom("sfrows"), atom("nothing_here"), 1, [["int", 1]], 0x401000, "beamx.sfrows.nothing_5fhere"))
if f or st[("rt.ApplyMfa", "c26-export-entry")] != 1:
    errors.append("dotted alias: fails %r, stats %r" % (f, dict(st)))

# `erlang:apply/2,3` through the dynamic thunk (`check.unwrap_check`): what the probe read of each level, and the answer of
# the call it unwraps to. Each answer passes and is counted as its case; each altered one is red
ATOMS += ["system_limit", "badarity", "badfun", "erl_eval"]
A.update({n: i for i, n in enumerate(ATOMS)})
I = lambda *ns: [["int", n] for n in ns]
AT = lambda n: ["atom", A[n]]


def lst(xs):
    out = ["nil"]
    for x in reversed(xs):
        out = ["cons", x, out]
    return out


def mf(m, f, xs, cells=None, nil=True):
    return {"n": 3, "m": m, "f": f, "cells": len(xs) if cells is None else cells, "nil": nil, "x": xs if nil else None}


def fn(fun, xs, fun_value=None, cells=None, nil=True):
    return {"n": 2, "fun": fun, "fun_value": fun_value, "cells": len(xs) if cells is None else cells, "nil": nil, "x": xs if nil else None}


ENTRY = {"addr": 0x9000, "code": 0x403000, "module": atom("sfrows"), "name": atom("reverse"), "arity": 1, "num_free": 2, "index": 0, "uniq": 0, "code_sym": None}
LOCAL = {"kind": "fun", "cell": 0x100, "header_arity": 3, "entry": ENTRY, "caps": I(7, 8), "caps_dec": None}
EXPORT = lambda m, f, n: {"kind": "export", "cell": 0x200, "header_arity": 3, "m": atom(m), "f": atom(f), "arity_word": small(n)}
APPLY = lambda n, xs: mf(atom("erlang"), atom("apply"), xs)


def uw(steps, rax, rax_sym=None, reason=None, x_after=None, reason_fun=None):
    e = call(atom("erlang"), atom("apply"), steps[0]["n"], [None] * steps[0]["n"], rax, rax_sym, EXC_ERROR if reason else 0, reason, x_after or [])
    e["pre"]["fun_in"].update(uw=steps, heap_top=0x500, gc=3)
    fo(e).update(heap_top=0x500, gc=3, reason_fun=reason_fun)
    return e


REV = mf(atom("lists"), atom("reverse"), ARGS)
REVX = "beamx__lists__reverse__1"
LONG = I(*range(17))
two = lambda tag, a, b: ["tuple", [AT(tag), ["tuple", [a, b]]]]
FUN = ["other", "fun"]
UW = {
    "export-entry": uw([REV], 0x401000, REVX, x_after=ARGS),
    "nested": uw([APPLY(3, [None] * 3), REV], 0x401000, REVX, x_after=ARGS),
    "export-xextra": uw([mf(atom("lists"), atom("reverse"), LONG)], 0x401000, "beamx__lists__reverse__17", x_after=LONG),
    "export-builtin": uw([mf(atom("erlang"), atom("get_module_info"), I(1))], 0x402000, "beamc_xret"),
    "export-builtin-raised": uw([mf(atom("erlang"), atom("get_module_info"), I(1))], 0, reason=AT("badarg")),
    "export-undef": uw([mf(atom("sfrows"), atom("nothing_here"), I(1))], 0, reason=AT("undef")),
    "export-badarity": uw([fn(EXPORT("lists", "reverse", 1), I(1, 2))], 0, reason=two("badarity", FUN, lst(I(1, 2))), reason_fun=EXPORT("lists", "reverse", 1)),
    "local": uw([fn(LOCAL, I(1))], 0x403000, x_after=I(1, 7, 8)),
    "badarity": uw([fn(LOCAL, I(1, 2))], 0, reason=two("badarity", FUN, lst(I(1, 2))), reason_fun=LOCAL),
    "badfun": uw([fn({"kind": "immediate"}, I(1), AT("lists"))], 0, reason=["tuple", [AT("badfun"), AT("lists")]]),
    "badarg-mf": uw([mf(small(42), atom("reverse"), [], 1024, False)], 0, reason=AT("badarg")),
    "badarg-improper": uw([mf(atom("lists"), atom("reverse"), [], 2, False)], 0, reason=AT("badarg")),
    "system-limit-list": uw([fn(LOCAL, [], cells=1024, nil=False)], 0, reason=AT("system_limit")),
    "undef-xmax": uw([mf(atom("lists"), atom("reverse"), I(*range(256)))], 0, reason=AT("undef")),
}
for name, e in UW.items():
    st, f = run_terms(copy.deepcopy(e))
    if f or st[("rt.ApplyMfa", "c26-uw-" + name)] != 1 or st[("rt.ApplyMfa", "c26-uw-undecided")] or st[("rt.ApplyMfa", "fun-undecided")]:
        errors.append("erlang:apply, %s: fails %r, stats %r" % (name, f, dict(st)))
# the same answers of a call beamrt makes past x15 and xMax: a fun of 256 arguments is `badarity`
st, f = run_terms(uw([fn(LOCAL, I(*range(256)))], 0, reason=two("badarity", FUN, lst(I(*range(256)))), reason_fun=LOCAL))
if f or st[("rt.ApplyMfa", "c26-uw-badarity")] != 1:
    errors.append("erlang:apply, a fun and 256 arguments: fails %r, stats %r" % (f, dict(st)))
U = "C26 applyMfa unwrap "
UW_MUTATIONS = [
    ("export-entry", {"rax_sym": "beamx__lists__nth__2"}, U + "export entry"),
    ("export-entry", {"x": [["nil"]]}, U + "export x registers"),
    ("nested", {"x": [["nil"]]}, U + "export x registers"),
    ("export-xextra", {"x": LONG[:16] + I(99)}, U + "export x registers"),
    ("export-builtin", {"rax_sym": "beamx__erlang__get_5fmodule_5finfo__1"}, U + "export order"),
    ("export-undef", {"excClass": EXC_THROW}, U + "export raise class"),
    ("export-badarity", {"excReason": two("badarity", FUN, lst(I(1)))}, U + "export badarity"),
    ("local", {"x": I(1, 8, 7)}, U + "x registers"),
    ("local", {"rax": 0x403040}, U + "entry"),
    ("local", {"heap_top": 0x508}, U + "allocates"),
    ("badarity", {"excReason": two("badarity", FUN, lst(I(2, 1)))}, U + "badarity"),
    ("badarity", {"excReason": AT("undef")}, U + "badarity"),
    ("badfun", {"excReason": ["tuple", [AT("badfun"), AT("undef")]]}, U + "badfun"),
    ("badarg-mf", {"excReason": AT("system_limit")}, U + "badarg"),
    ("badarg-improper", {"rax": 0x401000}, U + "badarg"),
    ("system-limit-list", {"excReason": AT("badarg")}, U + "system_limit"),
    ("undef-xmax", {"excReason": AT("system_limit")}, U + "undef"),
    ("undef-xmax", {"excClass": EXC_THROW}, U + "undef"),
]
for name, upd, clause in UW_MUTATIONS:
    e = copy.deepcopy(UW[name])
    fo(e).update(upd)
    _, f = run_terms(e)
    if clause not in f:
        errors.append("erlang:apply, %s with %r: %s not red (fails %r)" % (name, list(upd), clause, f))
# nothing read, a word unread, a level missing: undecided, never passed
for name, steps in (("nothing read", None), ("a word unread", [{"unread": True}]), ("a level missing", [APPLY(3, [None] * 3)])):
    e = copy.deepcopy(UW["export-entry"]); e["pre"]["fun_in"]["uw"] = steps
    st, f = run_terms(e)
    if f or st[("rt.ApplyMfa", "c26-uw-undecided")] != 1:
        errors.append("erlang:apply, %s: fails %r, stats %r" % (name, f, dict(st)))

# what the probe reads (funcells.unwrapped), on a made-up memory
import funcells, termfp  # noqa: E402
MEM, TOP = {}, [0x10000]


def put(*words):
    at = TOP[0]
    for i, w in enumerate(words):
        MEM[at + 8 * i] = w
    TOP[0] += 8 * len(words)
    return at


def mem_list(ws, tail=0x1B):
    for w in reversed(ws):
        tail = put(w, tail) | 1
    return tail


termfp.rd, termfp.rd64 = (lambda a, n: None), MEM.get
funcells.rd, funcells.rd64, funcells.where, funcells.APPLY = (lambda a, n: None), MEM.get, (lambda a: None), (atom("erlang"), atom("apply"))
E, P2 = funcells.APPLY
read = lambda f, *xs, m=E: funcells.unwrapped(m, f, len(xs), list(xs))
export2 = put(3 << 6 | 0x1C, E, P2, small(2)) | 2
inner = mem_list([atom("lists"), atom("reverse"), mem_list([small(5)])])
short = lambda steps: steps and [(s.get("n"), s.get("cells"), s.get("nil")) if "unread" not in s else "unread" for s in steps]
deep = inner
for _ in range(9):
    deep = mem_list([E, P2, deep])
for name, got, want in (
        ("one level", short(read(P2, atom("lists"), atom("reverse"), mem_list([small(5)]))), [(3, 1, True)]),
        ("two levels", short(read(P2, E, P2, inner)), [(3, 3, True), (3, 1, True)]),
        ("through an export fun of apply/2", short(read(P2, export2, mem_list([small(1), mem_list([])]))), [(2, 2, True), (2, 0, True)]),
        ("that export fun with three arguments", short(read(P2, export2, inner)), [(2, 3, True)]),
        ("improper", short(read(P2, E, P2, mem_list([small(1), small(2)], small(3)))), [(3, 2, False)]),
        ("1,024 cells", short(read(P2, E, P2, mem_list([small(1)] * 1030))), [(3, 1024, False)]),
        ("another function", read(atom("reverse"), small(1), small(2)), None),
        ("unreadable", short(read(P2, E, P2, 0xDEAD0001)), ["unread"]),
        ("too deep", short(read(P2, E, P2, deep))[-1:], ["unread"]),
        ("the values", read(P2, atom("lists"), atom("reverse"), mem_list([small(5), 0x1B]))[0]["x"], [["int", 5], ["nil"]])):
    if got != want:
        errors.append("funcells.unwrapped, %s: %r" % (name, got))


# the image's export rows with the run's code start (check.export_map): sfrows:reverse/1 at 0x401000
EXPORTS = check.export_map([[A["sfrows"], A["reverse"], 1, 0x1000]], 0x400000)


def packed(arity, rax, cls, reason, m="sfrows", f="nothing_here", exports=EXPORTS, rax_sym=None):
    stats, fails = collections.Counter(), []
    key = (arity << 32) | (A[f] << 16) | A[m]
    check.c26_packed_check({"callee": "thunk.applyMfaPacked", "post": {"rax_sym": rax_sym}}, key, rax, cls, reason, stats,
                           lambda cl, msg: fails.append(cl), ATOMS, EXC_ERROR, exports)
    stats.pop(("thunk.applyMfaPacked", "c26-packed"), None)  # the count of calls (test_gates.py)
    return stats, fails


P = "thunk.applyMfaPacked"
for name, args, kw, key in (
        ("packed exportOf none undef", (1, 0, EXC_ERROR, atom("undef")), {}, "c26-packed-none-undef"),
        ("packed undef past xMax", (300, 0, EXC_ERROR, atom("undef")), {}, "c26-packed-undef-xmax"),
        ("packed undef, no table", (1, 0, EXC_ERROR, atom("undef")), {"exports": None}, "c26-packed-none-undecided"),
        ("packed listed export answered undef", (1, 0, EXC_ERROR, atom("undef")), {"f": "reverse"}, "c26-packed-listed-undef"),
        ("packed export's own entry", (1, 0x401000, 0, 0), {"f": "reverse", "rax_sym": "beamx__sfrows__reverse__1"}, "c26-packed-export-entry"),
        ("packed export's dotted alias", (1, 0x401000, 0, 0), {"f": "reverse", "rax_sym": "beamx.sfrows.reverse"}, "c26-packed-export-entry"),
        ("packed export, the module not loaded yet", (1, 0x401000, 0, 0), {"f": "reverse", "rax_sym": "beamx.error_5fhandler.undefined_5ffunction"}, "c26-packed-undefined-function"),
        ("packed runtime BIF raising", (1, 0, EXC_ERROR, atom("badarg")), {"m": "erlang", "f": "call_on_load_function"},
         "c26-packed-nonadmitted-builtin-row-not-covered")):
    st, f = packed(*args, **kw)
    if f or st[(P, key)] != 1:
        errors.append("%s: fails %r, stats %r" % (name, f, dict(st)))
for name, args, kw, clause in (
        ("packed undef as throw", (1, 0, EXC_THROW, atom("undef")), {}, "C26 applyMfaPacked undef class"),
        ("packed undef as throw, no table", (1, 0, EXC_THROW, atom("undef")), {"exports": None}, "C26 applyMfaPacked undef class"),
        ("packed export returning another function's entry", (1, 0x401000, 0, 0), {"f": "reverse", "rax_sym": "beamx__sfrows__id__1"}, "C26 applyMfaPacked export entry"),
        ("packed export returning its entry of another arity", (1, 0x401000, 0, 0), {"f": "reverse", "rax_sym": "beamx__sfrows__reverse__2"}, "C26 applyMfaPacked export entry"),
        ("packed export through beamc_xret", (1, 0x402000, 0, 0), {"f": "reverse", "rax_sym": "beamc_xret"}, "C26 applyMfaPacked export entry"),
        ("packed export answered badarg", (1, 0, EXC_ERROR, atom("badarg")), {"f": "reverse"}, "C26 applyMfaPacked export entry"),
        ("packed export's own symbol at another address", (1, 0x401040, 0, 0), {"f": "reverse", "rax_sym": "beamx.sfrows.reverse"}, "C26 applyMfaPacked export entry address"),
        ("packed missing export returning an entry", (1, 0x401000, 0, 0), {"rax_sym": "beamx__sfrows__id__1"}, "C26 applyMfaPacked exportOf none"),
        ("packed past xMax returning", (300, 0x401000, 0, 0), {}, "C26 applyMfaPacked undef past xMax"),
        ("packed past xMax answered badarg", (256, 0, EXC_ERROR, atom("badarg")), {}, "C26 applyMfaPacked undef past xMax"),
        ("packed missing function through beamc_xret", (1, 0x402000, 0, 0), {"rax_sym": "beamc_xret"}, "C26 applyMfaPacked exportOf none"),
        ("packed missing function answered badarg", (1, 0, EXC_ERROR, atom("badarg")), {}, "C26 applyMfaPacked exportOf none")):
    _, f = packed(*args, **kw)
    if clause not in f:
        errors.append("%s: %s not red (fails %r)" % (name, clause, f))
# a runtime BIF outside ADMITTED returning a compiled entry (call_on_load_function/1 starts the
# -on_load function): counted, not the row's
st, f = packed(1, 0x401000, 0, 0, m="erlang", f="call_on_load_function", rax_sym="beamx__sfrows__id__1")
if f or st[(P, "c26-packed-nonadmitted-builtin-row-not-covered")] != 1:
    errors.append("packed runtime BIF entry: fails %r, stats %r" % (f, dict(st)))
# an admitted builtin's own exception: no clause of C26 reads it
st, f = packed(1, 0, EXC_THROW, atom("badarg"), m="erlang", f="get_module_info")
if f or sum(st.values()):
    errors.append("packed admitted builtin raise: fails %r, stats %r" % (f, dict(st)))

# C26 terms, the export's own row: its address passes, another address under the same dotted alias
# (gdb's names have no arity) is red; no row or no code start is undecided, never passed
LISTS = [[A["lists"], A["reverse"], 1, 0x1000]]
for name, exports, rax, key, red in (
        ("own address", check.export_map(LISTS, 0x400000), 0x401000, "c26-export-addr", []),
        ("another arity's address", check.export_map(LISTS, 0x400000), 0x401040, "c26-export-addr", ["C26 applyMfa terms export entry address"]),
        ("the table has another address", check.export_map([[*LISTS[0][:3], 0x1040]], 0x400000), 0x401000, "c26-export-addr",
         ["C26 applyMfa terms export entry address"]),
        ("no code start", check.export_map(LISTS, None), 0x401000, "c26-export-addr-undecided", []),
        ("no table", None, 0x401000, "c26-export-addr-undecided", [])):
    e = copy.deepcopy(CASES["export"]); fo(e).update(rax=rax, rax_sym="beamx.lists.reverse")
    st, f = run_terms(e, exports)
    if f != red or st[("rt.ApplyMfa", key)] != 1:
        errors.append("terms export, %s: fails %r, stats %r" % (name, f, dict(st)))

# an address at no symbol (all compiled code of a certified image): the row's address alone decides it, and without one it is
# red. An image with symbols (no `--certified-image`) has none such: red, whatever the address
NAMELESS = "No symbol matches 4198400."
for name, addr, rax, image, red in (
        ("own address", 0x400000, 0x401000, ["--certified-image", "any"], []),
        ("another address", 0x400000, 0x401040, ["--certified-image", "any"], ["export entry address"]),
        ("no code start", None, 0x401000, ["--certified-image", "any"], ["export entry"]),
        ("own address, an image with symbols", 0x400000, 0x401000, [], ["export entry"])):
    argv, sys.argv = sys.argv, sys.argv[:1] + image
    e = copy.deepcopy(CASES["export"]); fo(e).update(rax=rax, rax_sym=NAMELESS)
    _, f = run_terms(e, check.export_map(LISTS, addr))
    if f != ["C26 applyMfa terms " + x for x in red]:
        errors.append("terms export at no symbol, %s: fails %r" % (name, f))
    _, f = packed(1, rax, 0, 0, f="reverse", exports=check.export_map([[A["sfrows"], A["reverse"], 1, 0x1000]], addr), rax_sym=NAMELESS)
    if f != ["C26 applyMfaPacked " + x for x in red]:
        errors.append("packed export at no symbol, %s: fails %r" % (name, f))
    sys.argv = argv

# C26 terms with the export table: a missing export answered with an entry is red, its undef counted
st, f = run_terms(copy.deepcopy(CASES["undef"]), EXPORTS)
if f or st[("rt.ApplyMfa", "c26-none-undef")] != 1:
    errors.append("terms exportOf none: fails %r, stats %r" % (f, dict(st)))
for name, upd in (("an entry", dict(rax=0x401000, rax_sym="beamx__sfrows__nothing_5fhere__1", excClass=0, excReason=None)),
                  ("beamc_xret", dict(rax=0x402000, rax_sym="beamc_xret", excClass=0, excReason=None)),
                  ("badarg", dict(excReason=["atom", A["badarg"]]))):
    e = copy.deepcopy(CASES["undef"]); fo(e).update(upd)
    _, f = run_terms(e, EXPORTS)
    if "C26 applyMfa terms exportOf none" not in f:
        errors.append("terms missing function answered %s: not red (fails %r)" % (name, f))

for e in errors:
    print("test_c26_check: " + e)
if errors:
    sys.exit(1)
print("test_c26_check: %d recorded answers pass, %d alterations turn C26 red" % (len(CASES) + len(UW) + 17, len(MUTATIONS) + len(UW_MUTATIONS) + 23))
