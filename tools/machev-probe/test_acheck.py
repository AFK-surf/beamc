"""Negative control of C1 to C5, C8, C10, C16 to C18, C21, C22, C25, C26 and C33 to C36 on AArch64 (aprobe.py, acheck.py): a real run is never red, so the
right and wrong calls of test_c33_check.py, test_c34_check.py and test_c35_check.py are written as aprobe.py
writes them and must be judged the same; a call of every row of rows-a64.json is changed in each place a clause of it
reads; and a record that is no measurement must end acheck.py with 2.
No gdb: `python3 tools/machev-probe/test_acheck.py` (linkrest-a64.sh runs it first)."""
import collections, copy, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import acheck, check, test_c33_check as c33, test_c34_check as c34, test_c35_check as c35, test_fun_check as c16  # noqa: E402

SP = c33.SP
END = {"end": 1, "ended": {}, "exit": 0, "errors": 0, "first": []}
ATOMS = c35.ATOMS + ["infinity", "apply", "m", "f", "undef"]
HEAP = [[[0x9000, 0xA000], [0xB000, 0xC000]], [[0xD000, 0xE000], None]]  # young and old, before and after
ADMITTED = {"erlang:exit/1": False}
OFF, REGS = acheck.ROWS["abi"]["ctxOff"], ["x%d" % i for i in range(31)]


def record(callee, pre, post, site="beam.m.f + 4"):
    return {"id": 1, "callee": callee, "ra": 1, "site": site, "ctx": 1, "pre": pre, "post": post, "why": "returned"}


def end(x, sp=SP, stk=(c33.LO, c33.HI), pe="00", switches=5, **more):
    ctx = b"".join((0x1000 + 0x10 * i).to_bytes(8, "little") for i in range(max(OFF.values()) // 8 + 1))
    return {"sp": sp, "pc": 1, "x": {**{r: 0x5000 + 0x100 * i for i, r in enumerate(REGS)}, **x}, "stk": list(stk), "pe": pe,
            "switches": switches, "ctx": ctx.hex(), "xextra": {"x_extra": c33.LO, "stack_lo": c33.LO, "buf": "h"}, **more}


def collecting(callee, changed=0, bad=()):
    """A call of `callee` with what aprobe.py records of one that may collect: CSR 0 a root, its stack compared, and a
    root moved in a stack slot, in a register and in a younger frame's save slot."""
    c5 = lambda: {f: {"word": 0x1000 + 2 * OFF[f], "fp": "f"} for f in check.C5_EXC}
    roots = lambda *w: {"c21": [{"depth": 0, "off": 8, "word": w[0], "fp": "a"}, {"depth": 1, "off": 72, "word": 0x1F, "fp": "i"}],
                        "c21r": [{"csr": 0, "word": w[1], "fp": "b"}], "c10": [{"csr": 1, "off": 48, "depth": 1, "raoff": 56, "word": w[2], "fp": "c"}]}
    lists = lambda w: {k: {"ord 0": [w, "t"]} for k in check.procroots.LISTS}
    lists = lambda w, f=lists: dict(f(w), roots={})
    pre = end({}, c36=lists(0x9201), **roots(0x9001, 0x9101, 0xB002), c21_other=0, c21_truncated=False, c5=c5(), c5_heap=HEAP[0], c18={"base": SP, "len": 64, "truncated": False, "chain": True, "root_slots": 1})
    post = end({}, c36=lists(0xD301), **roots(0xD001, 0xD101, 0xD202), c5=c5(), c5_heap=HEAP[1], c5_collected=True, c18={"changed_roots": changed, "bad": list(bad), "bad_count": len(bad)})
    if callee in ("rt.ApplyFun", "rt.ApplyMfa"):
        pre["x"].update(x2=1, x3=1)  # of one argument, x0, which the row writes: no live x register to read
    return dict(record(callee, pre, post), roots={"model": [0], "real": [0], "complete": True})


def of_rows():
    """(what, call, the clauses that must be red) for each row, one place changed in each."""
    for callee, row in sorted(acheck.ROW.items()):
        def call(reg=None, field=None, by=8, **more):
            e = collecting(callee, **more) if row["collects"] else record(callee, end({}), end({}))
            if callee == "grow":
                e["post"]["x"]["x30"] = e["pre"]["x"]["x10"]
            if reg:
                at = e["post"] if reg in ("sp", "pc") else e["post"]["x"]
                at[reg] += by
            if field:
                w = bytearray.fromhex(e["post"]["ctx"])
                w[OFF[field]] ^= 1
                e["post"]["ctx"] = w.hex()
            return e
        kept = [f for f in OFF if f not in row["ctxWrites"] and f not in check.C5_EXC and not (row["collects"] and f[1:].isdigit())]
        yield callee + " as it was", call(), []
        yield callee + " back elsewhere", call("pc"), ["C1 resume"]
        yield callee + " back with another SP", call("sp"), ["C1 resume"]
        yield callee + " back with another ctx", call("x28"), ["C2 ctxReg"]
        for f in kept:
            yield callee + " " + f, call(field=f), ["C5 ctxFrame"]
        yield callee + " what it writes", call(field=row["ctxWrites"][0]), []
        for k in row["regsKept"]:
            yield callee + " x%d" % k, call("x%d" % k), ["C4 regsKept"]
        if row["collects"] and "x1" not in row["ctxWrites"]:
            yield callee + " x1, which a collection may move", call(field="x1"), []
        yield callee + " CSR 0", call("x19"), [] if row["collects"] else ["C3 csrs"]
        yield callee + " CSR 1", call("x20"), ["C3 csrs (collects: moved CSR not a machRoots PhysReg root)" if row["collects"] else "C3 csrs"]
        if row["collects"]:
            yield callee + " roots of the stack", call(changed=2), []
            yield callee + " another word of the stack", call(bad=[[24, "00" * 8, "11" * 8]]), ["C18 RtWritable"]
            if "excTrace" not in row["ctxWrites"]:
                e = call()
                e["post"]["c5"]["excTrace"]["fp"] = "g"
                yield callee + " the trace another term", e, ["C5 ctxFrame-relocatable (term changed)"]
    e = record("rt.Prim", end({}), end({"x19": 0}))
    yield "a thunk with no row", e, []
    yield "a thunk with no row, another SP", dict(e, post=end({}, sp=SP + 16)), ["C1 resume"]
    yield "a thunk with no row, another ctx", dict(e, post=end({"x28": 8})), ["C2 ctxReg"]


def live(e):
    """The live x registers as aprobe.py records them: as terms, a pointer the same one wherever it points."""
    for s in (e["pre"], e["post"]):
        for i in range(min(acheck.live_x(e, acheck.ROW[e["callee"]]), 16)):
            w = check.words(s["ctx"])[OFF["x%d" % i] // 8]
            s["c5"]["x%d" % i] = {"word": w, "fp": "I%x" % w if w & 3 == 3 else "p"}
    return e


def of_roots():
    """(what, call, the clauses that must be red): C21 and C10 on one root wrong after a collection, C8 on ctx."""
    slot, reloc, saved = "C21 R-GC-1", "C21 RelocFn", "C10 R-GC-CSR"
    def call(callee="rt.Yield", kind=None, i=0, pre=None, regs=(), ctx=(), entered=None, **new):
        e = collecting(callee)
        if kind:
            e["post"][kind][i].update(new)
            e["pre"][kind][i].update(pre or {})
        e["pre"]["x"].update(regs)
        e["post"]["entered"] = entered
        for f, was, now in ctx:
            for s, w in ((e["pre"], was), (e["post"], now)):
                b = bytearray.fromhex(s["ctx"])
                b[OFF[f]:OFF[f] + 8] = w.to_bytes(8, "little")
                s["ctx"] = b.hex()
        return live(e)
    for kind, red, old in (("c21", slot, 0x9001), ("c21r", slot, 0x9101), ("c10", saved, 0xB002)):
        yield kind + " another term", call(kind=kind, fp="z"), [red]
        yield kind + " no term any more", call(kind=kind, fp=None), [red]
        yield kind + " left as it was, in what was evacuated", call(kind=kind, word=old), [red]
        e = call(kind=kind, word=old)
        e["post"]["c5_collected"] = False
        yield kind + " as it was, and nothing collected", e, []
        yield kind + " as it was, outside what was evacuated", call(kind=kind, word=0xF001, pre={"word": 0xF001}), []
    e = call(kind="c10", word=0xB002)
    e["post"]["c5_heap"] = [HEAP[1][0], HEAP[0][1]]
    yield "c10 as it was, in an old block that a young collection leaves", e, []
    yield "one word at two roots, moved apart", call(kind="c21r", pre={"word": 0x9001}), [reloc]
    yield "one word at two roots, moved as one", call(kind="c21r", pre={"word": 0x9001}, word=0xD001), []
    yield "an immediate another word", call(kind="c21", i=1, word=0x2F), [reloc]
    yield "ctx: an immediate kept", call(ctx=[("excReason", 0x1F, 0x1F)]), []
    yield "ctx: an immediate changed", call(ctx=[("excReason", 0x1F, 0x2F)]), ["C8 Relocated(immediate root)", reloc]
    packed = lambda m, f, n: ATOMS.index(m) | ATOMS.index(f) << 16 | n << 32
    x = lambda i: [("x%d" % i, 0x1F, 0x2F)]
    call3 = {"x1": packed("m", "f", 3)}
    term, stale = "C5 ctxFrame-relocatable (term changed)", "C5 ctxFrame-relocatable (stale)"
    both = ["C8 Relocated(immediate root)", reloc, term]
    atom = lambda a: ATOMS.index(a) << 6 | 0x0B
    for callee, regs in (("rt.ApplyFun", {"x2": 3}), ("rt.ApplyMfa", {"x1": atom("m"), "x2": atom("f"), "x3": 3})):
        yield callee + ": a live immediate changed", call(callee, regs=regs, ctx=x(2)), both
        yield callee + ": one that is not live", call(callee, regs=regs, ctx=x(3)), []
        yield callee + ": a live one moved", call(callee, regs=regs, ctx=[("x1", 0x9041, 0xD041)]), []
        yield callee + ": a live one left in what was evacuated", call(callee, regs=regs, ctx=[("x1", 0x9041, 0x9041)]), [stale]
        e = call(callee, regs=regs, ctx=[("x1", 0x9041, 0xD041)])
        e["post"]["c5"]["x1"]["fp"] = "q"
        yield callee + ": a live one another term", e, [term]
    yield "rt.ApplyMfa: erlang:apply/2 unwrapped", call("rt.ApplyMfa", regs={"x1": atom("erlang"), "x2": atom("apply"), "x3": 2}, ctx=x(1)), []
    yield "x: the last live one", call("thunk.applyMfaPacked", regs=call3, ctx=x(2)), both
    yield "x: the first not live", call("thunk.applyMfaPacked", regs=call3, ctx=x(3)), []
    yield "x: the one the row writes", call("thunk.applyMfaPacked", regs=call3, ctx=x(0)), []
    yield "x: a live one and a slot, moved apart", call("thunk.applyMfaPacked", regs=call3, ctx=[("x1", 0x9001, 0xD009)]), [reloc]
    yield "x: a module that loads first", call("thunk.applyMfaPacked", regs=call3, ctx=x(1), entered="beamx.error_5fhandler.undefined_5ffunction"), []
    yield "x: erlang:apply/2 unwrapped", call("thunk.applyMfaPacked", regs={"x1": packed("erlang", "apply", 2)}, ctx=x(1)), []
    yield "x: another's apply/2", call("thunk.applyMfaPacked", regs={"x1": packed("m", "apply", 2)}, ctx=x(1)), both
    extra = lambda e, when, **new: dict(e, **{when: dict(e[when], xextra=dict(e[when]["xextra"], **new))})
    pin, buf = "C22 XExtraSep pin", "C22 x_extra buffer frame"
    for when in ("pre", "post"):
        yield "x_extra elsewhere, " + when, extra(call(), when, x_extra=c33.LO + 8), [pin]
    yield "the overflow registers changed", extra(call(), "post", buf="g"), [buf]
    yield "the overflow registers changed, no collection", extra(record("rt.Raise", end({}), end({})), "post", buf="g"), [buf]
    yield "ApplyFun writes them", extra(call("rt.ApplyFun"), "post", buf="g"), []
    for callee, regs in (("thunk.applyMfaPacked", lambda n: {"x1": packed("m", "f", n)}),
                         ("rt.ApplyMfa", lambda n: {"x1": ATOMS.index("m") << 6 | 0x0B, "x2": ATOMS.index("f") << 6 | 0x0B, "x3": n})):
        yield callee + " 17 arguments, the last of them moved", extra(call(callee, regs=regs(17)), "post", buf="g"), []
        yield callee + " 16 arguments, the overflow registers changed", extra(call(callee, regs=regs(16)), "post", buf="g"), [buf]


def of_funs():
    """(what, call, the clauses that must be red): test_fun_check.py's calls, right and with one place altered."""
    def call(e):
        given, n = e["pre"]["fun_in"], {"x1": 1, "x2": 1, "x3": 1}
        out = collecting(e["callee"])
        out["pre"].update(fun_in=given, x=dict(out["pre"]["x"], **n))
        out["post"].update(fun_out=e["post"]["fun_out"])
        return out
    for e in c16.evs:
        yield e["name"], call(e), []
    for name, which, alter, clause in c16.MUTATIONS:
        if "arity past xMax" in clause:
            continue  # that one is C17's only
        e = copy.deepcopy(c16.by(which, c16.evs))
        alter(e)
        yield name, call(e), [clause]


def of_packed():
    """(what, call, the clauses that must be red): C25 and C26 on a packed call of m:f with 17 arguments."""
    key = ATOMS.index("m") | ATOMS.index("f") << 16
    def call(n=17, entered="beamx.m.f", x0=0x401000, change=lambda a, b: None):
        side = lambda w: {"arity": n, "x_extra": c33.LO, "words": [w] + [7] * 239, "fp": ["t"], "x": [["int", i] for i in range(n)]}
        e = collecting("thunk.applyMfaPacked")
        e["pre"].update(xx=side(0x9041))
        e["post"].update(xx=side(0xD041), entered=entered)
        e["pre"]["x"]["x1"], e["post"]["x"]["x0"] = key | n << 32, x0
        change(e["pre"]["xx"], e["post"]["xx"])
        return live(e)
    def put(k, i, v):
        return lambda a, b: b[k].__setitem__(i, v)
    yield "17 arguments, the last of them moved", call(), []
    yield "17, x3 another term", call(change=put("x", 3, ["nil"])), ["C25 applyMfa export args"]
    yield "17, x16 another term", call(change=put("x", 16, ["nil"])), ["C25 applyMfa export args"]
    yield "17, a word past the roots", call(change=put("words", 1, 8)), ["C25 x_extra past the roots"]
    yield "17, the root another term", call(change=put("fp", 0, "u")), ["C25 x_extra root (term)"]
    yield "17, the buffer elsewhere", call(change=lambda a, b: b.update(x_extra=8)), ["C25 x_extra pin"]
    yield "17, another function's entry", call(entered="beamx.m.g"), ["C26 applyMfaPacked export entry"]
    yield "17, its own at another address", call(x0=0x401040), ["C26 applyMfaPacked export entry address"]
    yield "18, no such export, an entry", call(n=18), ["C26 applyMfaPacked exportOf none"]


def of_c33(s):
    stk = s.get("stk") or [None, None]
    return end({"x0": 0}, s["regs"]["rsp"], stk[:2], switches=(s.get("rt") or {}).get("context_switches", 5))


def of_c34(e, infinity):
    # the atom `infinity` of these cases is another word than ATOMS has
    word = lambda w: (ATOMS.index("infinity") << 6) | 0x0B if w == infinity else w
    a, b = e["pre"], e["post"]
    blocked = any(p[2] == check.RW_BLOCK for p in b["rw"]["polls"])
    return record(e["callee"], end({"x1": word(a["regs"]["rsi"]), "x2": a["regs"]["rdx"]}, pe=a["pe"], mq=a["mq"]),
                  end({"x0": b["regs"]["rax"]}, pe=b["pe"], mq=b["mq"], switches=5 + blocked))


def judged(e, atoms=ATOMS, by=("C33", "C34", "C35")):
    stats, fails = acheck.judge([e], atoms, c35.DBIF, ADMITTED)
    return stats, [f[0] for f in fails if f[0].split()[0] in by]


def run(records, *options):
    with tempfile.TemporaryDirectory() as tmp:
        events, atoms = os.path.join(tmp, "e.jsonl"), os.path.join(tmp, "atoms.bin")
        with open(events, "w") as f:
            f.writelines(json.dumps(r) + "\n" for r in records)
        names, table, at = [a.encode() for a in ATOMS], b"", 0
        for a in names:
            table, at = table + at.to_bytes(4, "little") + len(a).to_bytes(4, "little"), at + len(a)
        with open(atoms, "wb") as f:
            f.write(len(names).to_bytes(4, "little") + bytes(4) + table + b"".join(names))
        p = subprocess.run([sys.executable, os.path.join(HERE, "acheck.py"), events, "--atoms", atoms, *options], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def main():
    bad, n = [], collections.Counter()

    def expect(what, ok, got):
        n[what.split(":")[0]] += 1
        if not ok:
            bad.append("%s: %s" % (what, got))

    for name, pre, post, want, undecided, *site in c33.CASES:
        if site or "thunk_ra" in pre:
            continue  # a helper's body: aprobe.py stops at thunks only
        stats, fails = judged(record("rt.Yield", of_c33(pre), of_c33(post)))
        expect("C33: " + name, fails == want and bool(stats[("rt.Yield", "c33-undecided")]) == undecided, (fails, dict(stats)))
    off = record("rt.Yield", end({}), end({"x0": 0}, sp=c33.OS), site="beamrt_call_xentry + 84")
    expect("C33: SP on the scheduler's stack, back to the landing", judged(off)[1] == ["C33 GATE SP in the stack"], judged(off))
    for name, e in c34.RIGHT:
        stats, fails = judged(of_c34(e, c34.INF))
        expect("C34: " + name, not fails and stats[(e["callee"], "c34")], (fails, dict(stats)))
    for name, e, clause in c34.WRONG:
        fails = judged(of_c34(e, c34.INF))[1]
        expect("C34: " + name, any(f.startswith("C34 GATE") and clause in f for f in fails), fails)
    for name, sem, word, atoms, red, _, undecided in c35.CASES:
        callee = "thunk.bifDirect" if sem == c35.D else "thunk.applyMfaPacked"
        # the call may never return: it is judged all the same
        stats, fails = judged(record(callee, end({"x1": word, "x2": 0}), None), atoms)
        expect("C35: " + name, len(fails) == red and stats[(callee, "c35-undecided")] == undecided, (fails, dict(stats)))

    for name, e, want in of_rows():
        stats, fails = judged(e, by=("C1", "C2", "C3", "C4", "C5", "C18"))
        expect("rows: " + name, fails == want and not [w for w in acheck.unmeasured(stats, [e, END], ()) if "C35" not in w and "C26" not in w], (fails, dict(stats)))

    for name, e, want in of_roots():
        stats, fails = judged(e, by=("C1", "C2", "C3", "C4", "C5", "C8", "C10", "C18", "C21", "C22"))
        expect("roots: " + name, sorted(set(fails)) == sorted(want) and not [w for w in acheck.unmeasured(stats, [e, END], ()) if "C35" not in w and "C26" not in w], (fails, dict(stats)))

    start = {"code_start": c16.CODE_START}
    table = [[*k, *v] for k, v in ((((code - c16.CODE_START), n), row) for (code, n), row in c16.FUNTAB["rows"].items())]
    for name, e, want in of_funs():
        fails = [f[0] for f in acheck.judge([start, e], c16.atoms, c35.DBIF, ADMITTED, c16.EXPORT_ROWS, table)[1] if f[0].split()[0] in ("C16", "C17")]
        expect("funs: " + name, fails == want if not want else want[0] in fails, fails)
        if not want and e["callee"] == "rt.MakeFun":
            # no symbol for the x-entry: undecided without the line table's module (funtab-extract.py reads none here), judged with it
            e = copy.deepcopy(e)
            fe = e["post"]["fun_out"]["fun"]["entry"]
            fe["code_sym"] = "No symbol matches %d." % fe["code"]
            for module, key in ((None, "c16-module-undecided"), (fe["module"] >> 6, "c16-module-line-table")):
                stats, fails = acheck.judge([start, e], c16.atoms, c35.DBIF, ADMITTED, c16.EXPORT_ROWS, [row[:-1] + [module] for row in table])
                expect("funs: %s without a symbol, %s" % (name, key), stats[("rt.MakeFun", key)] == 1 and not [f for f in fails if f[0].startswith("C16")], (fails, dict(stats)))
    exports = [[ATOMS.index("m"), ATOMS.index("f"), 17, 0x1000]]
    for name, e, want in of_packed():
        stats, fails = acheck.judge([{"code_start": 0x400000}, e], ATOMS, c35.DBIF, ADMITTED, exports, table)
        fails = [f[0] for f in fails if f[0].split()[0] in ("C25", "C26")]
        expect("packed: " + name, fails == want and stats[(e["callee"], "c25")] == 1 and stats[(e["callee"], "c26-packed")] == 1, (fails, dict(stats)))

    good = collecting("rt.Yield")
    rooted = copy.deepcopy(good)
    for s, w in ((rooted["pre"], 0x9201), (rooted["post"], 0xD301)):
        s["c36"]["roots"] = {"0": [w, "t"]}
    restore = {"event": 1, "csr": 0, "reg": 0xD001, "slot": 0xD001, "fp_before": "a", "fp_reg": "a", "word_pre": 0x9001, "word_post": 0xD001}
    restored = lambda **new: [good, {"c10restore": dict(restore, **new)}, END]
    no_term = dict(good, pre=dict(good["pre"], c21=[dict(c, fp=None) for c in good["pre"]["c21"]]))
    moved = dict(good, post=dict(good["post"], stk=[c33.LO, c33.HI + 4096]))
    another_sp = dict(good, post=dict(good["post"], sp=SP + 16, c18={"undecided": "returned on another SP"}))
    no_stack = dict(good, post=dict(good["post"], c18={"undecided": "stack unreadable after"}))
    half_walked = dict(good, pre=dict(good["pre"], c18=dict(good["pre"]["c18"], chain=False)))
    no_queue = record("rt.RecvNext", end({}, mq=None), end({"x0": 0}, mq=None))
    for name, records, options, want in (
            ("a sound record", [good, END], (), 0), ("a term in the runtime's root stack", [good, rooted, END], (), 2), ("a moved bound", [good, moved, END], (), 3),
            ("a record cut short", [good], (), 2), ("a red one cut short", [moved], (), 3), ("nothing", [], (), 2),
            ("no call", [END], (), 2), ("no call returned", [dict(good, post=None), END], (), 2),
            ("an error in the probe", [good, dict(END, errors=1)], (), 2), ("the program failed", [good, dict(END, exit=1)], (), 2),
            ("the program was killed", [good, dict(END, exit=None)], (), 2), ("a queue not read", [good, no_queue, END], (), 2),
            ("a call open when another came", [good, dict(good, post=None, why="another call"), END], (), 2),
            ("a call that ended its process, whose address another has", [good, dict(good, post=None, why="another process"), END], (), 0),
            ("a call back with another SP", [good, another_sp, END], (), 3), ("a stack not compared", [good, no_stack, END], (), 2),
            ("a stack not walked to its end", [good, half_walked, END], (), 2),
            ("a call that ended its process", [good, dict(good, post=None, why="the end"), END], (), 0),
            ("a register restored", restored(), (), 0), ("a register restored, its slot used again", restored(slot=0), (), 0),
            ("a register restored to what it was before", restored(reg=0x9001), (), 3),
            ("a register restored to another term", restored(fp_reg="b"), (), 3), ("a register restored, not read", restored(fp_reg=None), (), 2),
            ("a root not read", [good, no_term, END], (), 2), ("x_extra not read", [dict(good, post=dict(good["post"], xextra=None)), END], (), 2),
            ("a call that its row has always return", [good, dict(record("rt.RecvNext", end({}), None), why="the end"), END], (), 2),
            ("rows not reached", [good, END], ("--rows",), 2), ("cases not reached", [good, END], ("--recv-rows",), 2)):
        rc, out = run(records, *options)
        expect("record: " + name, rc == want, "exit %d, not %d: %s" % (rc, want, out[-600:]))
    for b in bad:
        print("FAIL " + b)
    if bad:
        sys.exit(1)
    print("test_acheck: " + ", ".join("%s %d" % kv for kv in n.items()) + ", judged on AArch64's record as on x86-64's")


if __name__ == "__main__":
    main()
