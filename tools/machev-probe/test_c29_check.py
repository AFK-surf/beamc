"""C29 negative control (U-RT-BIFCMP, `RowSem.termCmp`): `cmpval` reads operands from a synthetic
heap and answers `compareTerm` / `exactEq` as the model does (each case's expected answer is the
model's, from Spec/FullCompare.lean and Spec/FullValue.lean), and `check.c29_check` passes a call
whose result word is that answer and turns red on each way a call can break the row: a wrong
order or equality, a non-canonical word, a written stack word at or above the call's SP, a written
ctx field other than the four the slow path stores. An answer the model leaves undefined is
undecided, not passed or failed. No gdb: `python3 tools/machev-probe/test_c29_check.py` (run.sh
runs it first)."""
import collections, copy, os, struct, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check, cmpval  # noqa: E402


class Heap:
    """Words at 8-aligned addresses; objects allocated upward from 0x1000."""
    def __init__(self):
        self.mem, self.top = {}, 0x1000

    def alloc(self, words):
        p = self.top
        for i, w in enumerate(words):
            self.mem[p + 8 * i] = w & (2 ** 64 - 1)
        self.top += 8 * len(words) + 8
        return p

    def word(self, a):
        return self.mem.get(a)

    def rd(self, a, n):
        out = b""
        for base in range((a // 8) * 8, a + n, 8):
            w = self.mem.get(base)
            if w is None:
                return None
            out += struct.pack("<Q", w)
        off = a % 8
        return out[off:off + n]

    def bytes_words(self, data):
        data = data + b"\0" * (-len(data) % 8)
        return [struct.unpack_from("<Q", data, i)[0] for i in range(0, len(data), 8)]


def hdr(sub, arity):
    return arity << 6 | sub


def small(i):
    return (i << 4) | 0xF


def atom(i):
    return (i << 6) | 0x0B


def boxed(p):
    return p + 2


LIMIT = 1000
H = Heap()
NAMES = ["false", "true", "apple", "banana", "zebra"]


def cons(h, t):
    return H.alloc([h, t]) + 1


def lst(*xs):
    t = 0x1B
    for x in reversed(xs):
        t = cons(x, t)
    return t


def tup(*xs):
    return boxed(H.alloc([hdr(0x00, len(xs))] + list(xs)))


def flt(bits):
    return boxed(H.alloc([hdr(0x18, 1), bits]))


def big(v):
    m, ls = abs(v), []
    while m:
        ls.append(m & (2 ** 64 - 1)); m >>= 64
    return boxed(H.alloc([hdr(0x0C if v < 0 else 0x08, len(ls))] + ls))


def hbin(data):
    return boxed(H.alloc([hdr(0x24, 1), 8 * len(data)] + H.bytes_words(data)))


def subbin(orig, off_bits, size_bits):
    return boxed(H.alloc([hdr(0x28, 3), size_bits, off_bits, orig]))


def ref2(i):
    return boxed(H.alloc([hdr(0x10, 2), i, 0]))


def amap():
    return boxed(H.alloc([hdr(0x2C, 1), 0]))


def leaf(k, x):
    return H.alloc([k, x]) + 1


def fmap(*kvs):
    n = len(kvs)
    return boxed(H.alloc([hdr(0x2C, 1 + 2 * n), small(n << 2)] + [k for k, _ in kvs] + [x for _, x in kvs]))


def hmap(size, *children):
    """A HAMT root; a child is a leaf or a node (`map.rs`; the bitmap is not read)."""
    return boxed(H.alloc([hdr(0x2C, 2 + len(children)), small(0xFF << 2 | 2), small(size)] + list(children)))


def inner(*children):
    return boxed(H.alloc([hdr(0x2C, 1 + len(children)), small(0xFF << 2 | 1)] + list(children)))


def collision(*kvs):
    return boxed(H.alloc([hdr(0x2C, 1 + 2 * len(kvs)), small(len(kvs) << 2 | 3)] + [w for kv in kvs for w in kv]))


def fun():
    return boxed(H.alloc([hdr(0x14, 1), 0]))


def v(w):
    return cmpval.tree(w, H.word, H.rd, LIMIT)


def nested(i):
    return tup(fmap((atom(1), small(i)), (small(7), lst(small(i)))))


ONE_F = 0x3FF0000000000000  # 1.0
NAN = 0x7FF8000000000000
INF = 0x7FF0000000000000
# (lhs, rhs, compareTerm, exactEq): the model's answers
CASES = [
    ("small < small", small(1), small(2), "lt", False),
    ("small = small", small(7), small(7), "eq", True),
    ("bignum > small", big(2 ** 70), small(5), "gt", False),
    ("negative bignum < small", big(-2 ** 70), small(-5), "lt", False),
    ("1 == 1.0 in order, not =:=", small(1), flt(ONE_F), "eq", False),
    ("1.0 < 2", flt(ONE_F), small(2), "lt", False),
    ("NaN: order undefined", flt(NAN), small(0), None, False),
    ("inf: order undefined", flt(INF), flt(INF), None, True),
    ("number < atom", small(9), atom(0), "lt", False),
    ("atoms by name", atom(4), atom(2), "gt", False),
    ("atom without a name: undefined", atom(2), atom(99), None, False),
    ("atom = atom", atom(99), atom(99), "eq", True),
    ("tuple by size first", tup(small(9)), tup(small(1), small(1)), "lt", False),
    ("tuple elements in order", tup(small(1), atom(4)), tup(small(1), atom(2)), "gt", False),
    ("tuple < nil < cons", tup(), 0x1B, "lt", False),
    ("nil < cons", 0x1B, lst(small(1)), "lt", False),
    ("list prefix is smaller", lst(small(1)), lst(small(1), small(2)), "lt", False),
    ("lists equal", lst(small(1), atom(3)), lst(small(1), atom(3)), "eq", True),
    ("improper tails compared", cons(small(1), small(2)), cons(small(1), small(3)), "lt", False),
    ("cons < bitstring", lst(), hbin(b""), "lt", False),
    ("binaries bytewise", hbin(b"ab"), hbin(b"b"), "lt", False),
    ("binary prefix is smaller", hbin(b"ab"), hbin(b"abc"), "lt", False),
    ("sub-binary = heap binary of the same bits", subbin(hbin(b"xabc"), 8, 24), hbin(b"abc"), "eq", True),
    ("an undecided pair after a deciding one", tup(small(1), flt(NAN)), tup(small(2), small(0)), "lt", False),
    ("an undecided pair before a deciding one", tup(flt(NAN), small(1)), tup(small(0), small(2)), None, False),
    ("refs: one value", ref2(5), ref2(5), "eq", True),
    ("refs: two values, order undefined", ref2(5), ref2(6), None, False),
    ("ref < tuple", ref2(5), tup(), "lt", False),
    ("two maps of no known layout: undecided", amap(), amap(), None, None),
    ("empty maps", fmap(), fmap(), "eq", True),
    ("flat maps equal, other storage order", fmap((small(1), atom(2)), (atom(3), small(4))),
     fmap((atom(3), small(4)), (small(1), atom(2))), "eq", True),
    ("flat maps: a value differs, order undefined", fmap((small(1), atom(2))), fmap((small(1), atom(3))), None, False),
    ("flat maps: a key differs", fmap((small(1), atom(2))), fmap((small(2), atom(2))), None, False),
    ("flat maps: sizes differ", fmap((small(1), atom(2))), fmap(), None, False),
    ("maps: 1 and 1.0 are two keys", fmap((small(1), atom(2))), fmap((flt(ONE_F), atom(2))), None, False),
    ("maps: 1 and 1.0 are two values", fmap((atom(2), small(1))), fmap((atom(2), flt(ONE_F))), None, False),
    ("HAMT maps equal: a leaf, an inner node, a collision node, in another order",
     hmap(4, leaf(small(1), atom(1)), inner(leaf(small(2), nested(5))), collision((small(3), atom(3)), (small(4), atom(4)))),
     hmap(4, collision((small(4), atom(4)), (small(3), atom(3))), leaf(small(2), nested(5)), leaf(small(1), atom(1))), "eq", True),
    ("HAMT maps: a value inside a collision node differs", hmap(2, collision((small(3), atom(3)), (small(4), atom(4)))),
     hmap(2, collision((small(3), atom(3)), (small(4), atom(3)))), None, False),
    ("HAMT maps: a key inside an inner node differs", hmap(1, inner(leaf(small(2), atom(1)))),
     hmap(1, inner(leaf(small(9), atom(1)))), None, False),
    ("HAMT size other than its leaves: undecided", hmap(2, leaf(small(1), atom(1))), hmap(2, leaf(small(1), atom(1))), None, None),
    ("maps as keys, equal", fmap((nested(1), atom(1)), (small(1), atom(2))), fmap((small(1), atom(2)), (nested(1), atom(1))), "eq", True),
    ("maps as keys, unequal", fmap((nested(1), atom(1))), fmap((nested(2), atom(1))), None, False),
    ("a closure as a value: undecided", fmap((small(1), fun())), fmap((small(1), fun())), None, None),
    ("a closure as a key: undecided", fmap((fun(), small(1))), fmap((fun(), small(1))), None, None),
    ("equal maps, then a deciding pair", tup(fmap((small(1), atom(2))), small(1)), tup(fmap((small(1), atom(2))), small(2)), "lt", False),
    ("map > tuple", amap(), tup(small(1)), "gt", False),
    ("long list, no recursion", lst(*[small(i) for i in range(400)]), lst(*[small(i) for i in range(399)] + [small(400)]), "lt", False),
]


def ev(a, b, exact, rax, stack_edit=None, ctx_edit=None, slow=False):
    off = ROWS["abi"]["ctxOff"]
    ctx = bytearray(8 * (max(off.values()) // 8 + 1))
    for i in range(0, len(ctx), 8):
        struct.pack_into("<Q", ctx, i, 0x1000 + i)
    post = bytearray(ctx)
    if slow:
        struct.pack_into("<Q", post, off["savedPc"], 0x4242)
        struct.pack_into("<Q", post, off["redsLeft"], 77)
    if ctx_edit:
        ctx_edit(post, off)
    stk = bytes(range(64))
    pstk = bytearray(stk[8:])
    if stack_edit:
        stack_edit(pstk)
    return {"callee": "rt.BifCmp", "id": 1, "site": "", "ra": 0x4242,
            "pre": {"bifcmp": {"exact": exact, "a": v(a), "b": v(b)}, "stack": stk.hex(), "ctx": bytes(ctx).hex(),
                    "regs": {"rsp": 0x7000}},
            "post": {"regs": {"rax": rax, "rsp": 0x7008}, "stack": bytes(pstk).hex(), "ctx": bytes(post).hex()}}


def run(e):
    stats, fails = collections.Counter(), []
    check.c29_check(e, NAMES, ROWS["abi"]["ctxOff"], stats, lambda cl, msg: fails.append((cl, msg)))
    return stats, fails


ROWS = __import__("json").load(open(os.path.join(here, "rows.json")))


def main():
    bad = 0
    for name, a, b, o, q in CASES:
        got_o, got_q = cmpval.compare(v(a), v(b), NAMES), cmpval.exact_eq(v(a), v(b))
        if (got_o, got_q) != (o, q):
            print("FAIL %s: compareTerm %r exactEq %r, the model says %r %r" % (name, got_o, got_q, o, q)); bad += 1
        # the reversed comparison: the opposite order, the same equality
        rev = {"lt": "gt", "gt": "lt"}.get(o, o)
        if cmpval.compare(v(b), v(a), NAMES) != rev and not (o is None):
            print("FAIL %s reversed: %r" % (name, cmpval.compare(v(b), v(a), NAMES))); bad += 1
        # c29_check: the right word passes, every other word is red; an undefined answer is counted
        if o is not None:
            for r in (0, 1, (1 << 64) - 1, 2):
                st, fl = run(ev(a, b, 0, r))
                if (r == cmpval.canon(o)) == bool(fl):
                    print("FAIL %s: order word %#x -> %r" % (name, r, fl)); bad += 1
        else:
            st, fl = run(ev(a, b, 0, 0))
            if fl or not st[("rt.BifCmp", "c29-order-undecided")]:
                print("FAIL %s: undecided order not counted: %r %r" % (name, fl, st)); bad += 1
        if q is not None:
            for r in (0, 1, 2):
                st, fl = run(ev(a, b, 1, r))
                if (r == (0 if q else 1)) == bool(fl):
                    print("FAIL %s: exact word %#x -> %r" % (name, r, fl)); bad += 1
    a, b = small(1), small(2)
    alters = [
        ("stack word at the return address changed", dict(stack_edit=lambda s: s.__setitem__(0, 0xEE)), True),
        ("stack word deep in the frame changed", dict(stack_edit=lambda s: s.__setitem__(40, 0xEE)), True),
        ("excReason written", dict(ctx_edit=lambda c, o: struct.pack_into("<Q", c, o["excReason"], 1)), True),
        ("x3 written", dict(ctx_edit=lambda c, o: struct.pack_into("<Q", c, o["x3"], 1)), True),
        ("heapLimit written", dict(ctx_edit=lambda c, o: struct.pack_into("<Q", c, o["heapLimit"], 1)), True),
        ("slow path: savedPc / redsLeft written", dict(slow=True), False),
        ("heapTop / savedSp written", dict(ctx_edit=lambda c, o: (struct.pack_into("<Q", c, o["heapTop"], 1), struct.pack_into("<Q", c, o["savedSp"], 1))), False),
    ]
    for name, kw, red in alters:
        st, fl = run(ev(a, b, 0, (1 << 64) - 1, **kw))
        if bool(fl) != red:
            print("FAIL %s: %r" % (name, fl)); bad += 1
    st, _ = run(ev(a, b, 0, (1 << 64) - 1, slow=True))
    if not st[("rt.BifCmp", "c29-slow")]:
        print("FAIL slow path not counted"); bad += 1
    if bad:
        sys.exit(1)
    print("test_c29_check: %d value cases, %d alterations: every alteration red, every model answer passes" % (len(CASES), len(alters)))


if __name__ == "__main__":
    main()
