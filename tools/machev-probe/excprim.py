"""C37 (U-RT-EXC-PRIMS): `RowSem.prim`, a handler's `GetException` and `ReRaise`, and `Raise` (CallRt Prim,
`beamrt_prim_thunk(ctx, desc, nargs)`). What probe.py reads at such a call and at its return, and what check.py
compares. No gdb: memory comes from `rd`."""
import struct, zlib

GET_EXCEPTION, RE_RAISE, RAISE = 18, 22, 23  # encode PRIM_GET_EXCEPTION / PRIM_RE_RAISE / PRIM_RAISE
BRANCH_ONLY = 1 << 32             # abi_names PRIM_BRANCH_ONLY
CLASSES = {1: "throw", 2: "error", 3: "exit"}  # abi.rs EXC_*
ENTRY = 16                        # PrimTableEntry, its first word the opcode


def prim_ops(rd, addr):
    """The opcode of every descriptor of the image's `beamc_prim_table` at `addr`, in order, None when it is not read: a
    header {count, extra} and the rows, or with extra = 1 (PACKED_PRIM_TABLE) blocks of them, deflated or raw."""
    head = rd(addr, 8)
    if head is None:
        return None
    count, extra = struct.unpack("<II", head)
    if extra == 1:
        packed = rd(addr + 8, 16)
        if packed is None:
            return None
        entries, blobs = struct.unpack_from("<II", packed)
        recs = rd(addr + 24, 12 * entries)
        if recs is None:
            return None
        pay, rows = addr + 24 + 12 * entries + 16 * blobs, b""
        for i in range(entries):
            raw_len, off, ln = struct.unpack_from("<III", recs, 12 * i)
            chunk = rd(pay + off, ln & ~(1 << 31))
            if chunk is None:
                return None
            chunk = chunk if ln & (1 << 31) else zlib.decompress(chunk)
            if len(chunk) != raw_len:
                return None
            rows += chunk
    else:
        rows = rd(addr + 8, ENTRY * count)
    if rows is None or len(rows) != ENTRY * count:
        return None
    return [struct.unpack_from("<I", rows, ENTRY * i)[0] for i in range(count)]


def elements(w, rd):
    """The words of the tuple `w`, None when it is none."""
    if w & 3 != 2:
        return None
    head = rd(w - 2, 8)
    if head is None:
        return None
    h = struct.unpack("<Q", head)[0]
    if h & 0x3F or h >> 6 > 8:
        return None
    raw = rd(w + 6, 8 * (h >> 6))
    return None if raw is None else list(struct.unpack("<%dQ" % (h >> 6), raw))


def side(ctx_hex, off, rd, fp, decode):
    """The exception fields and x0..x2, each word with its fingerprint, the elements of x0 and x2, and the kinds of what
    follows the class in each. `fp`: a boxed word as a term, None when it is not read in full."""
    ctx = bytes.fromhex(ctx_hex)
    at = lambda f: struct.unpack_from("<Q", ctx, off[f])[0]
    note = lambda w: [w, fp(w) if w & 3 in (1, 2) else None]
    out = {"class": at("excClass"), "reason": note(at("excReason"))}
    for f in ("x0", "x1", "x2"):
        out[f] = note(at(f))
    for f in ("x0", "x2"):
        es = elements(at(f), rd)
        out[f + "_elems"] = es
        out[f + "_rest"] = None if es is None else [decode(w) for w in es[2:4]]
    return out


def same(a, b):
    """Are two noted words one term? None: not decided."""
    if a[0] & 3 not in (1, 2) or b[0] & 3 not in (1, 2):
        return a[0] == b[0]
    return None if a[1] is None or b[1] is None else a[1] == b[1]


def check(e, atoms, allows, marks, stats, fail):
    """C37: one call of the two primitives. `atoms`: the image's atom table; `allows`: is a node kind one FullRepr has;
    `marks`: the atoms seen as the raw trace's mark, over the whole run."""
    c = e["callee"]
    p, q = e["pre"].get("prim"), (e["post"] or {}).get("prim")
    if p is None or q is None or atoms is None or allows is None:
        stats[(c, "c37-undecided")] += 1
        return
    op, rax = p["op"], e["post"]["regs"]["rax"]
    a, b = p["at"], q
    name = lambda w: atoms[w >> 6] if w & 0x3F == 0x0B and w >> 6 < len(atoms) else None

    def term(what, x, y):
        r = same(x, y)
        if r is None:
            stats[(c, "c37-undecided")] += 1
        elif not r:
            fail("C37 " + what, "%#x is not the term %#x was" % (y[0], x[0]))

    def raw_trace(what, s, f):
        """The class of the raw trace in `f`, None when it is none; what it holds, counted."""
        es = s[f + "_elems"]
        if es is None or len(es) not in (3, 4):
            fail("C37 raw trace", "%s: %s is no tuple of three or four elements" % (what, f))
            return None
        # the runtime interns the mark at first use, so the image's own table does not have it
        if es[0] & 0x3F != 0x0B or name(es[0]) not in (None, "$beamrt_raw_stacktrace"):
            fail("C37 raw trace mark", "%s: %#x" % (what, es[0]))
        marks.add(es[0])
        if len(marks) > 1:
            fail("C37 raw trace mark", "%s: %s in one run" % (what, ", ".join("%#x" % m for m in sorted(marks))))
        for d in s[f + "_rest"]:
            if d is None or d.get("truncated"):
                stats[(c, "c37-undecided")] += 1
                continue
            no = sorted({k[0] for k in d["kinds"] if not allows(k[0], k[1], d["kinds"])})
            if no:
                fail("C37 raw trace FullRepr", "%s: an element with %s" % (what, ", ".join(no)))
        top = {k[0] for k in (s[f + "_rest"][0] or {"kinds": []})["kinds"] if not k[1]}
        for k in sorted(top):
            stats[(c, "c37-trace-" + k)] += 1
        if len(es) == 4:
            stats[(c, "c37-trace-frame")] += 1
        return name(es[1])

    if op == GET_EXCEPTION:
        stats[(c, "c37-get")] += 1
        cls = CLASSES.get(a["class"])
        if p["nargs"] & ~BRANCH_ONLY != 0:
            fail("C37 argument count", "GetException called with %#x" % p["nargs"])
        if cls is None:
            fail("C37 pre", "GetException with no exception pending (class word %#x)" % a["class"])
            return
        if rax != 1:
            fail("C37 result", "GetException returned %#x" % rax)
        if name(b["x0"][0]) != cls:
            fail("C37 class", "x0 = %#x (%s), pending %s" % (b["x0"][0], name(b["x0"][0]), cls))
        term("reason", a["reason"], b["x1"])
        got = raw_trace("GetException", b, "x2")
        if got is not None and got != cls:
            fail("C37 class", "the raw trace says %s, pending %s" % (got, cls))
        if q["gc"] != p["gc"]:
            stats[(c, "c37-collected")] += 1
    elif op == RE_RAISE:
        stats[(c, "c37-reraise")] += 1
        if p["nargs"] & ~BRANCH_ONLY != 2:
            fail("C37 argument count", "ReRaise called with %#x" % p["nargs"])
        if rax != 0:
            fail("C37 result", "ReRaise returned %#x" % rax)
        cls = raw_trace("ReRaise", a, "x0")
        if CLASSES.get(b["class"]) is None or cls is not None and CLASSES[b["class"]] != cls:
            fail("C37 class", "class word %#x pending, the raw trace said %s" % (b["class"], cls))
        term("reason", a["x1"], b["reason"])
        if q["gc"] != p["gc"]:
            fail("C37 collects", "ReRaise collected")
    elif op == RAISE:
        stats[(c, "c37-raise")] += 1
        if p["nargs"] & ~BRANCH_ONLY != 1:
            fail("C37 argument count", "Raise called with %#x" % p["nargs"])
        if rax != 0:
            fail("C37 result", "Raise returned %#x" % rax)
        if CLASSES.get(b["class"]) is None:
            fail("C37 class", "class word %#x pending after Raise" % b["class"])
        term("reason", a["x0"], b["reason"])
        if q["gc"] != p["gc"]:
            fail("C37 collects", "Raise collected")
    else:
        stats[(c, "c37-undecided")] += 1
