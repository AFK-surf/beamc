"""C29 (U-RT-BIFCMP, `RowSem.termCmp`): the operands of a `CallRt BifCmp` as values, and the
model's answer on them: `FullVal.compareTerm` (Spec/FullCompare.lean) and `FullVal.exactEq`
(Spec/FullValue.lean). No gdb: probe.py passes its memory readers, test_c29_check.py a synthetic
heap.

`tree(w, word, rd, limit)` is the operand's value as a JSON tree, read from the heap at the call:
  ["int", n]                small or bignum (`keycanon.key_canon`'s reading: sign from the header)
  ["float", bits]           the binary64 bits
  ["atom", i]               the atom index (its name is the linked atom table's, `names`)
  ["nil"]
  ["cons", h, t]
  ["tuple", [e, ...]]
  ["bits", size, hexbits]   a bitstring (heap, refc or sub binary alike: `key_canon`'s bits)
  ["ent", rank, canon]      a pid / port (immediate or external), a reference (two- or four-word,
                            resource, external) or an export fun: `key_canon`'s string, one value
                            exactly when the strings are equal
  ["map", [[k, v], ...], kind]  a map's bindings in storage order, `kind` "flat" or "hamt" (the
                            layout, no part of the value)
  ["opaque", rank, kind]    a local closure, a native record or a map whose layout is not
                            `map.rs`'s: the rank is known, the value is not read
None when a word is unreadable, a node kind has no rank (other headers, other immediates) or the
term has more than `limit` nodes.

`compare(a, b, names)` is `compareTerm names a b` where the probe can decide it: an
`Ordering` ("lt" / "eq" / "gt") or None (undecided, counted, never red). Undecided: a value the
model leaves undefined (NaN / infinite floats, an atom with no name in `names`, two refs / funs
that are not one value) and, on the probe's side, two pids or two ports that are not one value (the
model orders them by serial / number / node / creation, which this reading does not split out), two
closures, two native records. Two maps are "eq" when they are one value (`exactEq`); otherwise the
model leaves their order undefined. `exact_eq(a, b)` likewise (True / False / None); two maps by
their bindings, whatever their storage order (`equalBindings`). Both are iterative over an explicit work stack, in the model's order (`lex`: the first pair that is not
`eq` decides, an undecided pair before it leaves the whole undecided)."""
import keycanon

# `FullCompare.lean` `rank`
R_NUM, R_ATOM, R_REF, R_FUN, R_PORT, R_PID, R_TUPLE, R_RECORD, R_MAP, R_NIL, R_CONS, R_BITS = range(12)
MAX_MAP_NEST = 32  # maps inside map keys, past which a key is not named
OPAQUE = {0x2C: (R_MAP, "map"), 0x14: (R_FUN, "closure"), 0x30: (R_RECORD, "record")}


def leaf(w, word, rd, limit):
    """A non-cons, non-tuple term as a tree node (None: no rank, or unreadable)."""
    if w & 3 == 3:
        if w & 0xF == 0xF:
            return ["int", (w - (1 << 64) if w >> 63 else w) >> 4]
        if w == 0x1B:
            return ["nil"]
        if w & 0x3F == 0x0B:
            return ["atom", w >> 6]
        if w & 0x3F == 0x03:
            return ["ent", R_PID, "w%x;" % w]
        if w & 0x3F == 0x07:
            return ["ent", R_PORT, "w%x;" % w]
        return None
    if w & 3 != 2:
        return None
    hw = word(w - 2)
    if hw is None:
        return None
    if hw & 0x3F in OPAQUE:
        r, k = OPAQUE[hw & 0x3F]
        return ["opaque", r, k]
    c = keycanon.key_canon(w, word, rd, limit)
    if c is None:
        return None
    body = c[1:-1]
    if c[0] == "i":
        return ["int", int(body)]
    if c[0] == "f":
        return ["float", int(body, 16)]
    if c[0] == "b":
        size, hx = body.split(":")
        return ["bits", int(size), hx]
    rank = {"e": R_FUN, "r": R_REF, "p": R_PID, "o": R_PORT}.get(c[0])
    return None if rank is None else ["ent", rank, c]


def map_entries(w, word, limit):
    """The `(key, value)` words of the map at `w` in storage order and its layout ("flat" / "hamt"),
    by `map.rs`'s layouts as FullRepr.flatMap / .hamtMap state them; None for any other shape, an
    unreadable word or more than `limit` children."""
    p = w - 2
    hw, m = word(p), word(p + 8)
    if hw is None or m is None or m & 0xF != 0xF:
        return None
    ar, mv = hw >> 6, m >> 4
    words = lambda a, n: [word(a + 8 * i) for i in range(n)]
    if mv & 3 == 0:
        n = mv >> 2
        if ar != 1 + 2 * n or n > limit:
            return None
        ws = words(p + 16, 2 * n)
        return None if None in ws else (list(zip(ws[:n], ws[n:])), "flat")
    size = word(p + 16)
    if mv & 3 != 2 or ar < 2 or size is None or size & 0xF != 0xF:
        return None
    kv, work, seen = [], [(p + 24, ar - 2)], 0
    while work:
        a, c = work.pop()
        seen += c
        if seen > limit:
            return None
        for ch in words(a, c):
            if ch is None:
                return None
            q = ch - (ch & 3)
            if ch & 3 == 1:
                ws = words(q, 2)
                if None in ws:
                    return None
                kv.append(tuple(ws))
                continue
            if ch & 3 != 2:
                return None
            qh, qm = word(q), word(q + 8)
            if qh is None or qm is None or qh & 0x3F != 0x2C or qm & 0xF != 0xF:
                return None
            qa, qv = qh >> 6, qm >> 4
            if qv & 3 == 1:
                work.append((q + 16, qa - 1))
            elif qv & 3 == 3 and qa == 1 + 2 * (qv >> 2):
                ws = words(q + 16, 2 * (qv >> 2))
                if None in ws:
                    return None
                kv += zip(ws[0::2], ws[1::2])
            else:
                return None
    return (kv, "hamt") if size >> 4 == len(kv) else None


def tree(w, word, rd, limit):
    root = [None]
    work, n = [(w, root, 0)], 0
    while work:
        w, slot, i = work.pop()
        n += 1
        if n > limit or w is None:
            return None
        if w & 3 == 1:
            hd, tl = word(w - 1), word(w + 7)
            if hd is None or tl is None:
                return None
            node = ["cons", None, None]
            slot[i] = node
            work += [(tl, node, 2), (hd, node, 1)]
            continue
        if w & 3 == 2:
            hw = word(w - 2)
            if hw is None:
                return None
            if hw & 0x3F == 0x00:
                ar = hw >> 6
                es = [None] * ar
                slot[i] = ["tuple", es]
                work += [(word(w - 2 + 8 + 8 * j), es, j) for j in reversed(range(ar))]
                continue
            if hw & 0x3F == 0x2C:
                m = map_entries(w, word, limit)
                if m is not None:
                    es = [[None, None] for _ in m[0]]
                    slot[i] = ["map", es, m[1]]
                    for e, (kw, vw) in zip(es, m[0]):
                        work += [(vw, e, 1), (kw, e, 0)]
                    continue
        node = leaf(w, word, rd, limit)
        if node is None:
            return None
        slot[i] = node
    return root[0]


def rank(v):
    k = v[0]
    if k in ("int", "float"):
        return R_NUM
    if k in ("ent", "opaque"):
        return v[1]
    return {"atom": R_ATOM, "tuple": R_TUPLE, "nil": R_NIL, "cons": R_CONS, "bits": R_BITS, "map": R_MAP}[k]


def scaled_float(bits):
    """`FullCompare.lean` `scaledFloat`: the finite binary64 value times 2^1074; None for NaN / inf."""
    e, f = (bits >> 52) & 2047, bits & ((1 << 52) - 1)
    if e == 2047:
        return None
    m = f if e == 0 else ((1 << 52) + f) << (e - 1)
    return -m if bits >> 63 & 1 else m


def _ord(a, b):
    return "lt" if a < b else "gt" if a > b else "eq"


def _bits(v):
    size = v[1]
    return format(int(v[2], 16), "0%db" % size) if size else ""


def ident(v, nest=0):
    """A string that is one per value (`exactEq`), of a tree node: a map key's name. None when it
    holds a value the probe does not read (an opaque node) or maps nested past `MAX_MAP_NEST`."""
    out, work = [], [v]
    while work:
        x = work.pop()
        if isinstance(x, str):
            out.append(x)
            continue
        k = x[0]
        if k == "cons":
            out.append("(")
            work += [")", x[2], x[1]]
        elif k == "tuple":
            out.append("{%d:" % len(x[1]))
            work.append("}")
            work += reversed(x[1])
        elif k == "map":
            if nest >= MAX_MAP_NEST:
                return None
            es = [(ident(kv[0], nest + 1), ident(kv[1], nest + 1)) for kv in x[1]]
            if any(a is None or b is None for a, b in es):
                return None
            out.append("#%d{%s}" % (len(es), "".join(a + "=" + b + ";" for a, b in sorted(es))))
        elif k == "opaque":
            return None
        else:
            out.append(repr(x))
    return "".join(out)


def compare(a, b, names):
    """`compareTerm names a b`: "lt" / "eq" / "gt", or None (undecided)."""
    if a is None or b is None:
        return None
    work = [(a, b)]
    while work:
        x, y = work.pop()
        o = _ord(rank(x), rank(y))
        if o != "eq":
            return o
        k, l = x[0], y[0]
        if k in ("int", "float") and l in ("int", "float"):
            sx = x[1] << 1074 if k == "int" else scaled_float(x[1])
            sy = y[1] << 1074 if l == "int" else scaled_float(y[1])
            if sx is None or sy is None:
                return None
            o = _ord(sx, sy)
        elif k == "atom":
            if x[1] == y[1]:
                o = "eq"
            elif x[1] < len(names) and y[1] < len(names):
                o = _ord(names[x[1]], names[y[1]])
            else:
                return None
        elif k == "nil":
            o = "eq"
        elif k == "cons":
            work += [(x[2], y[2]), (x[1], y[1])]
            continue
        elif k == "tuple":
            o = _ord(len(x[1]), len(y[1]))
            if o == "eq":
                work += list(zip(reversed(x[1]), reversed(y[1])))
                continue
        elif k == "bits":
            o = _ord(_bits(x), _bits(y))
        elif k == "ent" and l == "ent" and x[2] == y[2]:
            o = "eq"
        elif k == "map" and l == "map" and exact_eq(x, y):
            o = "eq"
        else:
            # same rank, not one value: refs / funs / maps (the model's `exactEq` fallback: none),
            # pids / ports (ordered by the model, not split out here), closures, records
            return None
        if o != "eq":
            return o
    return "eq"


def exact_eq(a, b):
    """`FullVal.exactEq a b`: True / False, or None (undecided)."""
    if a is None or b is None:
        return None
    work, undecided = [(a, b)], False
    while work:
        x, y = work.pop()
        if x[0] != y[0]:
            return False
        k = x[0]
        if k == "cons":
            work += [(x[2], y[2]), (x[1], y[1])]
        elif k == "tuple":
            if len(x[1]) != len(y[1]):
                return False
            work += list(zip(x[1], y[1]))
        elif k == "map":
            if len(x[1]) != len(y[1]):
                return False
            xs, ys = ({ident(e[0]): e[1] for e in m[1]} for m in (x, y))
            if None in xs or None in ys:
                undecided = True
            elif xs.keys() != ys.keys():
                return False
            else:
                work += [(xs[i], ys[i]) for i in xs]
        elif k == "opaque":
            if x[2] != y[2]:
                return False
            undecided = True
        elif x != y:
            return False
    return None if undecided else True


def canon(o):
    """`MachEv.termCmpCanon`: the result word `cmp_impl` returns for an order."""
    return {"lt": (1 << 64) - 1, "eq": 0, "gt": 1}[o]
