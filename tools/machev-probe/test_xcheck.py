"""Negative control of the x-entry check (xprobe.py, xcheck.py): xcheck's exit code on written records,
and heap_walk's `xsep` on a small memory. No gdb: `python3 tools/machev-probe/test_xcheck.py` (xrun.sh runs
it first)."""
import glob, json, os, re, struct, subprocess, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
HEAP = ("youngHp", "args", "entered_valid", "fresh", "offMem", "literalsMem", "offSep", "binsMem", "binsSep", "xsep", "world",
        "peekedNone", "mailbox")


def xcheck(change, tables=(), opts=(), **fields):
    checks = {c: True for c in HEAP + ("noExit", "stack_exact")}
    for k, v in change.items():
        if v == "absent":
            del checks[k]
        else:
            checks[k] = v
    row = {"entry": "beamx.m.f", "arity": 1, "caller": "boot_entry", "sp": 0, "region": [0, 0], "stack_limit": 0, "heap": [0, 0],
           "checks": checks, **fields}
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl") as f:
        for t in tables:
            f.write(json.dumps({"error": "x"} if t is None else {"tables": t, "entry": "beamx.m.f", "caller": "boot_entry"}) + "\n")
        f.write(json.dumps(row) + "\n")
        f.flush()
        p = subprocess.run([sys.executable, os.path.join(HERE, "xcheck.py"), f.name, "--expect-layout", "--expect-heap", *opts],
                           stdout=subprocess.PIPE, text=True)
    return p.returncode


def heap_walk():
    """xprobe.heap_walk, from the file's text before its breakpoints (the file runs gdb when loaded)."""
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
    return env["heap_walk"], mem


def users(files):
    """The functions of beamrt's source that name `call_xentry` or `beamrt_call_xentry`: `file:function`, by
    the nearest `fn` above. The probe tells a spawn by its trampoline, which any native entry function that
    ends in `call_xentry` would show, so which functions there are is read here."""
    found = set()
    for name, text in files.items():
        fn = "-"
        for line in text.split("\n"):
            line = line.split("//")[0]
            m = re.search(r"\bfn (\w+)", line)
            fn = m.group(1) if m else fn
            if re.search(r"\b(beamrt_)?call_xentry\b", line):
                found.add("%s:%s" % (name, fn))
    return found


# the three start paths, the two definitions, and two functions of exports.rs's tests
USERS = {"exports.rs:apply_entry", "exports.rs:boot_entry", "stdio.rs:user_entry", "exports.rs:call_xentry",
         "asm_ctx.rs:beamrt_call_xentry", "exports.rs:resume", "exports.rs:restart_enters_like_boot"}


def main():
    bad = 0
    src = os.path.join(HERE, "../../crates/beamrt/src")
    files = {os.path.relpath(p, src): open(p, encoding="utf-8").read() for p in glob.glob(src + "/**/*.rs", recursive=True)}
    more = {**files, "new.rs": 'extern "C" fn fourth(ctx: *mut C) -> u64 {\n    unsafe { crate::exports::call_xentry(ctx, 0) }\n}\n'}
    for name, got, want in (("the source", users(files), USERS), ("a fourth function", users(more), USERS | {"new.rs:fourth"})):
        if got != want:
            print("FAIL callers of call_xentry, %s: %s" % (name, sorted(got ^ want))); bad += 1
    cases = [("every clause held", {}, 0)]
    for c in ("xsep", "peekedNone", "args"):
        cases += [("%s failed" % c, {c: False}, 3), ("%s undecided" % c, {c: None}, 1)]
    cases += [("%s not read" % c, {c: "absent"}, 1) for c in ("peekedNone", "world", "args")]
    for name, change, want in cases:
        got = xcheck(change)
        if got != want:
            print("FAIL %s: exit %d, not %d" % (name, got, want)); bad += 1
    # the counts of the global stores: at the first entry, then at a later one
    none, some = dict.fromkeys(("ets_by_tid", "ets_by_name", "ets_by_owner", "pterm"), 0), {"ets_by_tid": 2, "ets_by_name": 1, "ets_by_owner": 1, "pterm": 3}
    stores = [("nothing first, all later", [none, some], 0, 0), ("nothing at any entry", [none, none], 0, 1), ("no entry read", [], 1, 1),
              ("an error first", [None, none, some], 1, 1)]
    stores += [("%s at the first entry" % k, [dict(none, **{k: 1}), some], 4, 4) for k in none]
    stores += [("%s never" % k, [none, dict(some, **{k: 0})], 0, 1) for k in none]
    for name, seen, want, used in stores:
        for opt, w in (("--expect-tables", want), ("--expect-tables-used", used)):
            got = xcheck({}, seen, [opt])
            if got != w:
                print("FAIL %s (%s): exit %d, not %d" % (name, opt, got, w)); bad += 1
    # how the run was started, and what could not be decided of it
    clo = [{"code": 0, "module": 0, "name": 0, "num_free": 0, "index": 0}]
    starts = [("the program's entry", {}, 0), ("a spawn", {"caller": "beamrt_process_trampoline"}, 0),
              ("a request to the I/O server", {"caller": "beamrt::stdio::user_entry"}, 0), ("another path", {"caller": "beamrt::nif::call"}, 4),
              ("an arity the symbols do not give", {"arity": None}, 1), ("a closure and no fun table", {"closures": clo}, 1)]
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        f.write(json.dumps({"rows": None, "why": "none"}))
        f.flush()
        for name, fields, want in starts:
            got = xcheck({}, opts=["--expect-starts", "--funtab", f.name], **fields)
            if got != want:
                print("FAIL %s: exit %d, not %d" % (name, got, want)); bad += 1
    # a closure among the arguments against the image's row: module, name, index and the function's arity
    good = {"code": 0x40, "module": (7 << 6) | 0x0B, "name": (8 << 6) | 0x0B, "num_free": 1, "index": 3, "arity": 2}
    row = [0x40, 1, 7, 8, 3, 2]
    for name, change, rows, want in (("a closure of the image", {}, [row], 0), ("a closure of another arity", {"arity": 3}, [row], 3),
                                     ("a closure without a row", {"code": 0x48}, [row], 3), ("a closure whose arity no symbol gives", {}, [row[:5] + [None]], 3)):
        with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
            f.write(json.dumps({"rows": rows}))
            f.flush()
            got = xcheck({}, opts=["--expect-starts", "--funtab", f.name], closures=[dict(good, code=0x1000 + dict(good, **change)["code"], **{k: v for k, v in change.items() if k != "code"})], code_start=0x1000)
        if got != want:
            print("FAIL %s: exit %d, not %d" % (name, got, want)); bad += 1
    # the calls of the boot promise: one entry for each arity, all as `entered` has them
    call = lambda n: {"entry": "beamx.m.a%d" % n, "arity": n, "x": [0x1F] * n, "caller": "beamrt_process_trampoline", "mbox_len": 0,
                      "sp": 0, "region": [0, 0], "stack_limit": 0, "heap": [0, 0], "checks": dict.fromkeys(HEAP + ("noExit", "stack_exact"), True)}
    calls = [("every call", lambda rs: rs, 0), ("no call of 255 arguments", lambda rs: rs[:-1], 4), ("no call of none", lambda rs: rs[1:], 4),
             ("one call twice", lambda rs: rs + [rs[7]], 4), ("an argument short", lambda rs: rs[:20] + [dict(rs[20], arity=19, x=[0x1F] * 19)] + rs[21:], 4),
             ("a clause failed", lambda rs: [dict(rs[0], checks=dict(rs[0]["checks"], xsep=False))] + rs[1:], 4),
             ("a clause undecided", lambda rs: [dict(rs[0], checks=dict(rs[0]["checks"], args=None))] + rs[1:], 4),
             ("a message waiting", lambda rs: [dict(rs[0], mbox_len=1)] + rs[1:], 4),
             ("another path", lambda rs: [dict(rs[0], caller="boot_entry")] + rs[1:], 4)]
    for name, change, want in calls:
        with tempfile.NamedTemporaryFile("w", suffix=".jsonl") as f:
            f.write("".join(json.dumps(r) + "\n" for r in change([call(n) for n in range(256)])))
            f.flush()
            got = subprocess.run([sys.executable, os.path.join(HERE, "xcheck.py"), f.name, "--expect-calls", "m"], stdout=subprocess.DEVNULL).returncode
        if got != want:
            print("FAIL %s: exit %d, not %d" % (name, got, want)); bad += 1
    # young [0x1000, 0x2000), the buffer [0x8000, 0x8780), the stack [0x8780, 0x9000), ctx at 0xa000
    walk, mem = heap_walk()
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
    if bad:
        sys.exit(1)
    print("test_xcheck: %d exit codes, %d of the global stores, %d of the starts, %d of the calls, 7 heap layouts, the %d functions that name call_xentry" % (len(cases), 2 * len(stores), len(starts), len(calls), len(USERS)))


if __name__ == "__main__":
    main()
