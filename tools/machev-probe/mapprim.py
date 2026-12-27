"""C38 (ADMITTED_PRIMS map rows): `HasMapFields` (8), `MapGetElements` (11),
`MapPutAssoc` (12), and `MapPutExact` (13) through `beamrt_prim_thunk(ctx, desc, nargs)`.
Pure check module (no gdb)."""

HAS_MAP_FIELDS, MAP_GET_ELEMENTS, MAP_PUT_ASSOC, MAP_PUT_EXACT = 8, 11, 12, 13
MAP_OPS = (HAS_MAP_FIELDS, MAP_GET_ELEMENTS, MAP_PUT_ASSOC, MAP_PUT_EXACT)
BRANCH_ONLY = 1 << 32
CLASSES = {1: "throw", 2: "error", 3: "exit"}


def check(e, stats, fail):
    """Check one `rt.Prim` event whose opcode is in `MAP_OPS`."""
    c = e["callee"]
    p, q = e["pre"].get("prim"), (e["post"] or {}).get("prim")
    if p is None or q is None:
        stats[(c, "c38-undecided")] += 1
        return
    op = p["op"]
    if op not in MAP_OPS:
        return
    raw_nargs = p["nargs"]
    nargs = raw_nargs & ~BRANCH_ONLY
    branch_only = bool(raw_nargs & BRANCH_ONLY)
    rax = e["post"]["regs"]["rax"]
    a, b = p["at"], q

    if op == HAS_MAP_FIELDS:
        stats[(c, "c38-has-fields")] += 1
        if nargs < 1:
            fail("C38 argument count", "HasMapFields called with %d args" % nargs)
        if rax not in (0, 1):
            fail("C38 result", "HasMapFields returned %#x" % rax)
        if b["class"] != a["class"]:
            fail("C38 exception", "HasMapFields changed pending class %#x -> %#x" % (a["class"], b["class"]))
        if b["gc"] != p["gc"]:
            fail("C38 collects", "HasMapFields collected")
    elif op == MAP_GET_ELEMENTS:
        stats[(c, "c38-get-elements")] += 1
        if nargs < 2:
            fail("C38 argument count", "MapGetElements called with %d args" % nargs)
        if rax not in (0, 1):
            fail("C38 result", "MapGetElements returned %#x" % rax)
        if rax == 1:
            if b["class"] != a["class"]:
                fail("C38 exception", "MapGetElements succeeded but changed pending class %#x -> %#x" % (a["class"], b["class"]))
        elif branch_only:
            stats[(c, "c38-get-miss-branch")] += 1
            if b["class"] != a["class"]:
                fail("C38 exception", "MapGetElements branch-only miss raised class %#x" % b["class"])
        else:
            stats[(c, "c38-get-miss-exc")] += 1
            if CLASSES.get(b["class"]) != "error":
                fail("C38 class", "MapGetElements fail left pending class %#x" % b["class"])
        if b["gc"] != p["gc"]:
            fail("C38 collects", "MapGetElements collected")
    elif op in (MAP_PUT_ASSOC, MAP_PUT_EXACT):
        name = "MapPutAssoc" if op == MAP_PUT_ASSOC else "MapPutExact"
        stats[(c, "c38-put-assoc" if op == MAP_PUT_ASSOC else "c38-put-exact")] += 1
        if nargs < 3 or nargs % 2 != 1:
            fail("C38 argument count", "%s called with %d args" % (name, nargs))
        if rax not in (0, 1):
            fail("C38 result", "%s returned %#x" % (name, rax))
        if rax == 1:
            if b["class"] != a["class"]:
                fail("C38 exception", "%s succeeded but changed pending class %#x -> %#x" % (name, a["class"], b["class"]))
            if b["x0"][0] & 3 != 2:
                fail("C38 result type", "%s x0 = %#x is not a boxed map" % (name, b["x0"][0]))
        else:
            stats[(c, "c38-put-err")] += 1
            if CLASSES.get(b["class"]) != "error":
                fail("C38 class", "%s fail left pending class %#x" % (name, b["class"]))
        if b["gc"] != p["gc"]:
            stats[(c, "c38-collected")] += 1
