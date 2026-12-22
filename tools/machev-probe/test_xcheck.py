"""Negative control of the x-entry check (xprobe.py, xcheck.py): xcheck's exit code on written records,
and heap_walk's `xsep` on a small memory. No gdb: `python3 tools/machev-probe/test_xcheck.py` (xrun.sh runs
it first)."""
import json, os, struct, subprocess, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
HEAP = ("youngHp", "args", "entered_valid", "fresh", "offMem", "literalsMem", "offSep", "binsMem", "binsSep", "xsep", "world",
        "peekedNone", "mailbox")


def xcheck(change):
    checks = {c: True for c in HEAP + ("noExit", "stack_exact")}
    for k, v in change.items():
        if v == "absent":
            del checks[k]
        else:
            checks[k] = v
    row = {"entry": "beamx.m.f", "arity": 1, "caller": "boot_entry", "sp": 0, "region": [0, 0], "stack_limit": 0, "heap": [0, 0],
           "checks": checks}
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl") as f:
        f.write(json.dumps(row) + "\n")
        f.flush()
        p = subprocess.run([sys.executable, os.path.join(HERE, "xcheck.py"), f.name, "--expect-layout", "--expect-heap"],
                           stdout=subprocess.PIPE, text=True)
    return p.returncode


def xprobe():
    """xprobe.py's functions and the memory they read, from the file's text before its breakpoints (the file runs gdb when loaded)."""
    src = open(os.path.join(HERE, "xprobe.py"), encoding="utf-8").read()
    gdb = types.ModuleType("gdb")
    gdb.MemoryError = type("MemoryError", (Exception,), {})
    sys.modules["gdb"] = gdb
    env = {"__file__": os.path.join(HERE, "xprobe.py"), "__name__": "xprobe"}
    os.environ["XPROBE_OUT"] = os.devnull
    exec(compile(src[:src.index("class Entry(")], "xprobe.py", "exec"), env)
    mem = {}

    class Inferior:
        def read_memory(self, a, n):
            try:
                return bytes(struct.pack("<Q", mem[i & ~7])[i & 7] for i in range(a, a + n))
            except KeyError:
                raise gdb.MemoryError()
    env["inf"] = Inferior()
    return env, mem


def main():
    bad = 0
    cases = [("every clause held", {}, 0)]
    for c in ("xsep", "peekedNone", "args"):
        cases += [("%s failed" % c, {c: False}, 3), ("%s undecided" % c, {c: None}, 1)]
    cases += [("%s not read" % c, {c: "absent"}, 1) for c in ("peekedNone", "world", "args")]
    for name, change, want in cases:
        got = xcheck(change)
        if got != want:
            print("FAIL %s: exit %d, not %d" % (name, got, want)); bad += 1
    # young [0x1000, 0x2000), the buffer [0x8000, 0x8780), the stack [0x8780, 0x9000), ctx at 0xa000
    env, mem = xprobe()
    walk = env["heap_walk"]
    small = 0x1F
    where = lambda base: walk([base + 1], 0x1000, 0x1800, 0x2000, 0x8780, 0x9000, 0xA000, [], 0x8000)[0]
    for name, base, held in (("a cons before the buffer", 0x7FF0, True), ("one that reaches into it", 0x7FF8, False),
                             ("one at its end", 0x8770, False), ("a cons elsewhere", 0xB000, True)):
        mem.clear()
        mem.update({base: small, base + 8: small})
        got = where(base)
        if got["xsep"] is not held or not all(v for k, v in got.items() if k != "xsep"):
            print("FAIL %s: %s" % (name, got)); bad += 1
    # a refc binary at 0xb000 whose RcBinary or payload lies in the buffer
    for name, rc, data, held in (("a binary apart", 0xC000, 0xD000, True), ("its RcBinary in the buffer", 0x8100, 0xD000, False),
                                 ("its payload in the buffer", 0xC000, 0x8100, False)):
        mem.clear()
        mem.update({0xB000: (3 << 6) | 0x20, 0xB008: 8, 0xB010: rc, 0xB018: 0, rc + 32: data, data: 0})
        got = walk([0xB002], 0x1000, 0x1800, 0x2000, 0x8780, 0x9000, 0xA000, [], 0x8000)[0]
        if got["xsep"] is not held or not all(v for k, v in got.items() if k != "xsep"):
            print("FAIL %s: %s" % (name, got)); bad += 1
    # the buffer's place: ctx at 0xa000, its x_extra word after the 16 x registers
    ctx, size, place = 0xA000, env["CTX_SIZE"], env["buffer_placed"]
    mem.clear()
    mem[ctx + size] = 0x8000
    for name, args, held in (("the buffer in its place", (ctx, 0x8000, 0x8780, 0x9000, 0x1000, 0x2000), True),
                             ("x_extra elsewhere", (ctx, 0x8008, 0x8780, 0x9000, 0x1000, 0x2000), False),
                             ("the young words in the buffer", (ctx, 0x8000, 0x8780, 0x9000, 0x1000, 0x8008), False)):
        if place(*args) is not held:
            print("FAIL %s" % name); bad += 1
    # ... and a ctx that reaches into it
    low = 0x8000 - size + 8
    mem[low + size] = 0x8000
    if place(low, 0x8000, 0x8780, 0x9000, 0x1000, 0x2000):
        print("FAIL the ctx words in the buffer"); bad += 1
    # the arguments: x0..x15 in ctx, then the buffer, one word each
    mem.clear()
    mem[ctx + size] = 0x8000
    mem.update({ctx + env["CTX"]["xRegs"] + 8 * i: 100 + i for i in range(16)})
    mem.update({0x8000 + 8 * i: 116 + i for i in range(4)})
    for n in (0, 1, 16, 17, 20):
        if env["entry_args"](ctx, n) != list(range(100, 100 + n)):
            print("FAIL %d arguments: %s" % (n, env["entry_args"](ctx, n))); bad += 1
    if bad:
        sys.exit(1)
    print("test_xcheck: %d exit codes, 7 heap layouts, 4 places of the buffer, 5 argument counts" % len(cases))


if __name__ == "__main__":
    main()
