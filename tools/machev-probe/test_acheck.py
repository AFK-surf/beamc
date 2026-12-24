"""Negative control of C33, C34 and C35 on AArch64 (aprobe.py, acheck.py): a real run is never red, so the
right and wrong calls of test_c33_check.py, test_c34_check.py and test_c35_check.py are written as aprobe.py
writes them and must be judged the same; and a record that is no measurement must end acheck.py with 2.
No gdb: `python3 tools/machev-probe/test_acheck.py` (linkrest-a64.sh runs it first)."""
import collections, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import acheck, check, test_c33_check as c33, test_c34_check as c34, test_c35_check as c35  # noqa: E402

SP = c33.SP
END = {"end": 1, "ended": {}, "exit": 0, "errors": 0, "first": []}
ATOMS = c35.ATOMS + ["infinity"]
ADMITTED = {"erlang:exit/1": False}


def record(callee, pre, post, site="beam.m.f + 4"):
    return {"id": 1, "callee": callee, "ra": 1, "site": site, "ctx": 1, "pre": pre, "post": post, "why": "returned"}


def end(x, sp=SP, stk=(c33.LO, c33.HI), pe="00", switches=5, **more):
    return {"sp": sp, "x": x, "stk": list(stk), "pe": pe, "switches": switches, **more}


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


def judged(e, atoms=ATOMS):
    stats, fails = acheck.judge([e], atoms, c35.DBIF, ADMITTED)
    return stats, [f[0] for f in fails]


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

    good = record("rt.Yield", end({}), end({"x0": 0}))
    moved = record("rt.Yield", end({}), end({"x0": 0}, stk=(c33.LO, c33.HI + 4096)))
    no_queue = record("rt.RecvNext", end({}, mq=None), end({"x0": 0}, mq=None))
    for name, records, options, want in (
            ("a sound record", [good, END], (), 0), ("a moved bound", [good, moved, END], (), 3),
            ("a record cut short", [good], (), 2), ("a red one cut short", [moved], (), 3), ("nothing", [], (), 2),
            ("no call", [END], (), 2), ("no call returned", [dict(good, post=None), END], (), 2),
            ("an error in the probe", [good, dict(END, errors=1)], (), 2), ("the program failed", [good, dict(END, exit=1)], (), 2),
            ("the program was killed", [good, dict(END, exit=None)], (), 2), ("a queue not read", [good, no_queue, END], (), 2),
            ("a call open when another came", [good, dict(good, post=None, why="another call"), END], (), 2),
            ("a call back with another SP", [good, dict(good, post=None, why="the end", sp_there=SP + 16), END], (), 2),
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
