"""Negative control of C1 to C5, C18, C33, C34 and C35 on AArch64 (aprobe.py, acheck.py): a real run is never red, so the
right and wrong calls of test_c33_check.py, test_c34_check.py and test_c35_check.py are written as aprobe.py
writes them and must be judged the same; a call of every row of rows-a64.json is changed in each place a clause of it
reads; and a record that is no measurement must end acheck.py with 2.
No gdb: `python3 tools/machev-probe/test_acheck.py` (linkrest-a64.sh runs it first)."""
import collections, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import acheck, check, test_c33_check as c33, test_c34_check as c34, test_c35_check as c35  # noqa: E402

SP = c33.SP
END = {"end": 1, "ended": {}, "exit": 0, "errors": 0, "first": []}
ATOMS = c35.ATOMS + ["infinity"]
ADMITTED = {"erlang:exit/1": False}
OFF, REGS = acheck.ROWS["abi"]["ctxOff"], ["x%d" % i for i in range(31)]


def record(callee, pre, post, site="beam.m.f + 4"):
    return {"id": 1, "callee": callee, "ra": 1, "site": site, "ctx": 1, "pre": pre, "post": post, "why": "returned"}


def end(x, sp=SP, stk=(c33.LO, c33.HI), pe="00", switches=5, **more):
    ctx = b"".join((0x1000 + 0x10 * i).to_bytes(8, "little") for i in range(max(OFF.values()) // 8 + 1))
    return {"sp": sp, "pc": 1, "x": {**{r: 0x5000 + 0x100 * i for i, r in enumerate(REGS)}, **x}, "stk": list(stk), "pe": pe,
            "switches": switches, "ctx": ctx.hex(), **more}


def collecting(callee, changed=0, bad=()):
    """A call of `callee` with what aprobe.py records of one that may collect: CSR 0 a root, its stack compared."""
    c5 = lambda: {f: {"word": 0x1000 + 2 * OFF[f], "fp": "f"} for f in check.C5_EXC}
    pre = end({}, c5=c5(), c5_heap=None, c18={"base": SP, "len": 64, "truncated": False, "chain": True, "root_slots": 1})
    post = end({}, c5=c5(), c5_heap=None, c5_collected=True, c18={"changed_roots": changed, "bad": list(bad), "bad_count": len(bad)})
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
        expect("rows: " + name, fails == want and not [w for w in acheck.unmeasured(stats, [e, END], ()) if "C35" not in w], (fails, dict(stats)))

    good = collecting("rt.Yield")
    moved = dict(good, post=dict(good["post"], stk=[c33.LO, c33.HI + 4096]))
    another_sp = dict(good, post=dict(good["post"], sp=SP + 16, c18={"undecided": "returned on another SP"}))
    no_stack = dict(good, post=dict(good["post"], c18={"undecided": "stack unreadable after"}))
    half_walked = dict(good, pre=dict(good["pre"], c18=dict(good["pre"]["c18"], chain=False)))
    no_queue = record("rt.RecvNext", end({}, mq=None), end({"x0": 0}, mq=None))
    for name, records, options, want in (
            ("a sound record", [good, END], (), 0), ("a moved bound", [good, moved, END], (), 3),
            ("a record cut short", [good], (), 2), ("a red one cut short", [moved], (), 3), ("nothing", [], (), 2),
            ("no call", [END], (), 2), ("no call returned", [dict(good, post=None), END], (), 2),
            ("an error in the probe", [good, dict(END, errors=1)], (), 2), ("the program failed", [good, dict(END, exit=1)], (), 2),
            ("the program was killed", [good, dict(END, exit=None)], (), 2), ("a queue not read", [good, no_queue, END], (), 2),
            ("a call open when another came", [good, dict(good, post=None, why="another call"), END], (), 2),
            ("a call that ended its process, whose address another has", [good, dict(good, post=None, why="another process"), END], (), 0),
            ("a call back with another SP", [good, another_sp, END], (), 3), ("a stack not compared", [good, no_stack, END], (), 2),
            ("a stack not walked to its end", [good, half_walked, END], (), 2),
            ("a call that ended its process", [good, dict(good, post=None, why="the end"), END], (), 0),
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
