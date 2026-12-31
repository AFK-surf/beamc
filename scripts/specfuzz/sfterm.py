"""Text term format shared by the generator, the OTP driver, the Lean runner and the comparer.

  I<dec>            integer            F<16 hex>        float, IEEE-754 binary64 bits
  P<k>:<d>          integer 2^k + d, k > 0 (arguments only, inlinebif_gen.py)
  A<hex>            atom (UTF-8 hex)   N                []
  L(h,t)            [h|t]              T(e1,...)        tuple
  M(k1,v1,...)      map                B<bits>:<hex>    bitstring, padded with zero bits
  R(m,n,e,f1,v1,...) native record #m:n{f1 = v1, ...}; e is the atom true when exported
  Raw CoreSSA registers (Lean side only): i<dec> (i64), f<16 hex> (f64), b0 / b1 (bool).
"""

import struct


class _Typed:
    """Equality and hashing that also compare the term type: a 2-tuple is not a cons,
    an atom is not a Python string."""

    def __eq__(self, o):
        return type(o) is type(self) and super().__eq__(o)

    def __ne__(self, o):
        return not self.__eq__(o)

    def __hash__(self):
        return hash((type(self).__name__, super().__hash__()))


class Atom(_Typed, str):
    pass


class Float:
    __slots__ = ("bits",)

    def __init__(self, bits):
        self.bits = bits & (2**64 - 1)

    @staticmethod
    def of(x):
        return Float(struct.unpack("<Q", struct.pack("<d", x))[0])

    def value(self):
        return struct.unpack("<d", struct.pack("<Q", self.bits))[0]

    def __eq__(self, o):
        return isinstance(o, Float) and o.bits == self.bits

    def __hash__(self):
        return hash(("F", self.bits))

    def __repr__(self):
        return f"F{self.bits:016x}"


class Nil:
    __slots__ = ()

    def __eq__(self, o):
        return isinstance(o, Nil)

    def __hash__(self):
        return hash("N")

    def __repr__(self):
        return "N"


NIL = Nil()


class Cons(_Typed, tuple):
    """(head, tail)"""


class Tup(_Typed, tuple):
    pass


class Map(_Typed, frozenset):
    """Frozen set of (key, value) pairs; keys are unique."""

    def __new__(cls, pairs=()):
        pairs = list(pairs)
        keys = [k for k, _ in pairs]
        if len(set(keys)) != len(keys):
            raise ValueError(f"map with duplicate keys: {pairs!r}")
        return super().__new__(cls, pairs)


class Rec:
    """A native record: module, name, exported flag and a field -> value map."""
    __slots__ = ("mod", "name", "exported", "fields")

    def __init__(self, mod, name, exported, fields):
        self.mod, self.name, self.exported = Atom(mod), Atom(name), bool(exported)
        fields = list(fields)
        if len({k for k, _ in fields}) != len(fields):
            raise ValueError(f"record with duplicate fields: {fields!r}")
        self.fields = frozenset((Atom(k), v) for k, v in fields)

    def _key(self):
        return (self.mod, self.name, self.exported, self.fields)

    def __eq__(self, o):
        return isinstance(o, Rec) and o._key() == self._key()

    def __hash__(self):
        return hash(("R",) + self._key())

    def __repr__(self):
        return encode(self)


class Bits:
    __slots__ = ("n", "data")

    def __init__(self, n, data):
        self.n, self.data = n, bytes(data)

    def __eq__(self, o):
        return isinstance(o, Bits) and (o.n, o.data) == (self.n, self.data)

    def __hash__(self):
        return hash(("B", self.n, self.data))

    def __repr__(self):
        return f"B{self.n}:{self.data.hex()}"


class Raw:
    """A CoreSSA register value (i64 / f64 / bool), never a BEAM term."""
    __slots__ = ("kind", "v")

    def __init__(self, kind, v):
        self.kind, self.v = kind, v

    def __eq__(self, o):
        return isinstance(o, Raw) and (o.kind, o.v) == (self.kind, self.v)

    def __hash__(self):
        return hash((self.kind, self.v))

    def __repr__(self):
        return encode(self)


def plist(items, tail=None):
    t = tail if tail is not None else NIL
    for x in reversed(items):
        t = Cons((x, t))
    return t


def encode(t):
    if isinstance(t, bool):
        raise TypeError("use Atom('true') for BEAM booleans")
    if isinstance(t, int):
        return f"I{t}"
    if isinstance(t, Float):
        return f"F{t.bits:016x}"
    if isinstance(t, Atom):
        return "A" + t.encode().hex()
    if isinstance(t, Nil):
        return "N"
    if isinstance(t, Cons):
        return f"L({encode(t[0])},{encode(t[1])})"
    if isinstance(t, Tup):
        return "T(" + ",".join(encode(e) for e in t) + ")"
    if isinstance(t, Map):
        return "M(" + ",".join(f"{encode(k)},{encode(v)}" for k, v in sorted(t, key=lambda kv: encode(kv[0]))) + ")"
    if isinstance(t, Bits):
        return f"B{t.n}:{t.data.hex()}"
    if isinstance(t, Rec):
        items = [t.mod, t.name, Atom("true" if t.exported else "false")]
        for k, v in sorted(t.fields, key=lambda kv: encode(kv[0])):
            items += [k, v]
        return "R(" + ",".join(encode(x) for x in items) + ")"
    if isinstance(t, Raw):
        if t.kind == "i":
            return f"i{t.v}"
        if t.kind == "f":
            return f"f{t.v:016x}"
        return "b1" if t.v else "b0"
    raise TypeError(repr(t))


def decode(s):
    t, i = _dec(s, 0)
    if i != len(s):
        raise ValueError(f"trailing input at {i}: {s!r}")
    return t


def decode_many(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        t, i = _dec(s, i)
        while i < len(s) and s[i] == " ":
            i += 1
        out.append(t)
    return out


_HEX = "0123456789abcdef"


def _word(s, i, allowed):
    j = i
    while j < len(s) and s[j] in allowed:
        j += 1
    return s[i:j], j


def _args(s, i):
    assert s[i] == "(", (s, i)
    i += 1
    out = []
    if s[i] == ")":
        return out, i + 1
    while True:
        t, i = _dec(s, i)
        out.append(t)
        if s[i] == ")":
            return out, i + 1
        assert s[i] == ",", (s, i)
        i += 1


def _dec(s, i):
    c = s[i]
    if c == "I" or c == "i":
        w, j = _word(s, i + 1, "-0123456789")
        return (int(w) if c == "I" else Raw("i", int(w))), j
    if c == "F" or c == "f":
        w, j = _word(s, i + 1, _HEX)
        if len(w) != 16:
            raise ValueError(f"float needs 16 hex digits: {s!r}")
        return (Float(int(w, 16)) if c == "F" else Raw("f", int(w, 16))), j
    if c == "b":
        return Raw("b", s[i + 1] == "1"), i + 2
    if c == "A":
        w, j = _word(s, i + 1, _HEX)
        return Atom(bytes.fromhex(w).decode()), j
    if c == "N":
        return NIL, i + 1
    if c == "L":
        (h, t), j = _args(s, i + 1)
        return Cons((h, t)), j
    if c == "T":
        es, j = _args(s, i + 1)
        return Tup(es), j
    if c == "M":
        es, j = _args(s, i + 1)
        if len(es) % 2:
            raise ValueError(f"odd map entry list: {s!r}")
        return Map(zip(es[0::2], es[1::2])), j
    if c == "R":
        es, j = _args(s, i + 1)
        if len(es) < 3 or len(es) % 2 == 0 or not all(isinstance(x, Atom) for x in es[:3] + es[3::2]):
            raise ValueError(f"bad record: {s!r}")
        return Rec(es[0], es[1], es[2] == Atom("true"), zip(es[3::2], es[4::2])), j
    if c == "B":
        n, j = _word(s, i + 1, "0123456789")
        assert s[j] == ":"
        w, j = _word(s, j + 1, _HEX)
        if len(w) != 2 * ((int(n) + 7) // 8):
            raise ValueError(f"bitstring payload length: {s!r}")
        return Bits(int(n), bytes.fromhex(w)), j
    raise ValueError(f"bad term at {i}: {s!r}")


def _selftest():
    """Every pair of distinct term kinds compares unequal, also when the payloads coincide."""
    samples = [1, Float(0x3FF0000000000000), Atom("a"), NIL, Cons((1, NIL)), Tup([1, NIL]),
               Map([(1, NIL)]), Bits(8, b"\x01"), Raw("i", 1), Raw("f", 0x3FF0000000000000),
               Raw("b", True), Tup([]), Map([]), Bits(0, b""), Atom(""),
               Rec("m", "r", True, [("x", 1)]), Rec("m", "r", False, [("x", 1)])]
    for i, a in enumerate(samples):
        assert decode(encode(a)) == a, a
        for j, b in enumerate(samples):
            assert (a == b) == (i == j), (a, b)
            assert (a != b) == (i != j), (a, b)
    for bad in ["M(I1,I2,I1,I3)", "M(I1)", "B9:01", "F3ff", "L(I1)"]:
        try:
            decode(bad)
        except (ValueError, AssertionError, IndexError):
            continue
        raise AssertionError(f"accepted {bad}")


if __name__ == "__main__":
    _selftest()
    print("sfterm self-test ok")
