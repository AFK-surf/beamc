"""C37 negative control (U-RT-EXC-PRIMS): `excprim.check` passes what beamrt leaves at a GetException and at a ReRaise and turns
its clause red on each altered copy, and `excprim.prim_ops` reads both forms of the primitive table. No gdb:
`python3 tools/machev-probe/test_c37_check.py` (run.sh runs it first)."""
import collections, copy, struct, sys, os, zlib

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import excprim  # noqa: E402

ATOMS = ["throw", "error", "exit", "oops"]
atom = lambda i: i << 6 | 0x0B
MARK, BOX = atom(900), 0x1002
imm = lambda w: [w, None]
BIN = {"kinds": [["heapbin", False]]}
FRAME = {"kinds": [["tuple", False], ["atom", True]]}


def get(cls=2, elems=None, rest=(BIN,)):
    es = [MARK, atom(1), 0x2002] if elems is None else elems
    at = {"class": cls, "reason": [BOX, "r"], "x0": imm(0), "x1": imm(0), "x2": imm(0), "x0_elems": None, "x0_rest": None, "x2_elems": None, "x2_rest": None}
    after = dict(at, **{"class": 0, "x0": imm(atom(1)), "x1": [BOX + 64, "r"], "x2": [0x3002, "t"], "x2_elems": es, "x2_rest": list(rest), "gc": 1})
    return {"callee": "rt.Prim", "pre": {"prim": {"op": 18, "nargs": 0, "gc": 0, "at": at}}, "post": {"regs": {"rax": 1}, "prim": after}}


def reraise():
    at = {"class": 0, "reason": imm(0), "x0": [0x3002, "t"], "x1": imm(atom(3)), "x2": imm(0), "x0_elems": [MARK, atom(1), 0x2002, 0x4002],
          "x0_rest": [BIN, FRAME], "x2_elems": None, "x2_rest": None}
    after = dict(at, **{"class": 2, "reason": imm(atom(3)), "gc": 1})
    return {"callee": "rt.Prim", "pre": {"prim": {"op": 22, "nargs": 2, "gc": 1, "at": at}}, "post": {"regs": {"rax": 0}, "prim": after}}


def run(*events):
    stats, fails, marks = collections.Counter(), [], set()
    for e in events:
        excprim.check(e, ATOMS, lambda k, nested, kinds: k != "record?", marks, stats, lambda cl, msg: fails.append(cl))
    return {k: v for (_, k), v in stats.items()}, sorted(set(fails))


def changed(e, path, value):
    e = copy.deepcopy(e)
    d = e
    for k in path[:-1]:
        d = d[k]
    d[path[-1]] = value
    return e


A, B = ("pre", "prim"), ("post", "prim")
RED = [
    ("GetException, another result", changed(get(), ("post", "regs", "rax"), 0), "C37 result"),
    ("GetException, another class atom", changed(get(), B + ("x0",), imm(atom(0))), "C37 class"),
    ("GetException, a class that is no atom", changed(get(), B + ("x0",), imm(0x2F)), "C37 class"),
    ("GetException, another class in the trace", get(elems=[MARK, atom(2), 0x2002]), "C37 class"),
    ("GetException, another reason", changed(get(), B + ("x1",), [BOX, "s"]), "C37 reason"),
    ("GetException, none pending", changed(get(), A + ("at", "class"), 0), "C37 pre"),
    ("GetException, operands", changed(get(), A + ("nargs",), 1), "C37 argument count"),
    ("GetException, a trace of two elements", get(elems=[MARK, atom(1)], rest=()), "C37 raw trace"),
    ("GetException, a trace that is no tuple", changed(get(), B + ("x2_elems",), None), "C37 raw trace"),
    ("GetException, a mark of another name", get(elems=[atom(3), atom(1), 0x2002]), "C37 raw trace mark"),
    ("GetException, a mark that is no atom", get(elems=[0x2F, atom(1), 0x2002]), "C37 raw trace mark"),
    ("GetException, an element FullRepr has no constructor for", get(rest=({"kinds": [["record?", False]]},)), "C37 raw trace FullRepr"),
    ("ReRaise, another result", changed(reraise(), ("post", "regs", "rax"), 1), "C37 result"),
    ("ReRaise, another class", changed(reraise(), B + ("class",), 3), "C37 class"),
    ("ReRaise, none pending after it", changed(reraise(), B + ("class",), 0), "C37 class"),
    ("ReRaise, another reason", changed(reraise(), B + ("reason",), imm(atom(2))), "C37 reason"),
    ("ReRaise, no raw trace", changed(reraise(), A + ("at", "x0_elems"), None), "C37 raw trace"),
    ("ReRaise, one operand", changed(reraise(), A + ("nargs",), 1), "C37 argument count"),
    ("ReRaise, a collection", changed(reraise(), B + ("gc",), 2), "C37 collects"),
]


def table():
    """The two forms of the table give the same opcodes; one cut short gives none."""
    ops = [7, 18, 22, 1] * 300
    rows = b"".join(struct.pack("<IIII", o, 0, 0, 0) for o in ops)
    plain = struct.pack("<II", len(ops), 0) + rows
    blocks, pay, recs = [rows[:16 * 1000], rows[16 * 1000:]], b"", b""
    for i, b in enumerate(blocks):
        z = zlib.compress(b) if i == 0 else b
        recs += struct.pack("<III", len(b), len(pay), len(z) | (i << 31))
        pay += z
    packed = struct.pack("<II", len(ops), 1) + struct.pack("<IIII", 2, 1, len(rows), 9) + recs + b"\0" * 16 + pay
    bad = []
    for name, img in (("plain", plain), ("packed", packed)):
        rd = lambda a, n, img=img: img[a - 64:a - 64 + n] if a - 64 + n <= len(img) else None
        cut = lambda a, n, img=img: img[a - 64:a - 64 + n] if a - 64 + n < len(img) else None
        if excprim.prim_ops(rd, 64) != ops:
            bad.append("the %s table is misread" % name)
        if excprim.prim_ops(cut, 64) is not None:
            bad.append("a %s table cut short is read" % name)
    return bad


def main():
    bad = table()
    st, f = run(get(), reraise())
    want = {"c37-get": 1, "c37-reraise": 1, "c37-collected": 1, "c37-trace-heapbin": 2, "c37-trace-frame": 1}
    if f or st != want:
        bad.append("beamrt's own answers: %s %s" % (st, f))
    for name, e, clause in RED:
        f = run(e)[1]
        if clause not in f:
            bad.append("%s: %s, not %s" % (name, f, clause))
    if "C37 raw trace mark" not in run(get(), get(elems=[atom(901), atom(1), 0x2002]))[1]:
        bad.append("two marks in one run pass")
    for name, e in (("a reason not read in full", changed(get(), B + ("x1",), [BOX, None])), ("a call without its words", changed(get(), ("pre", "prim"), None)),
                    ("an element not read in full", get(rest=({"kinds": [], "truncated": True},)))):
        st, f = run(e)
        if f or not st.get("c37-undecided"):
            bad.append("%s is not undecided: %s %s" % (name, st, f))
    if bad:
        sys.exit("test_c37_check: " + "; ".join(bad))
    print("test_c37_check: beamrt's answers pass, %d altered ones are red" % (len(RED) + 1))


if __name__ == "__main__":
    main()
