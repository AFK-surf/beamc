#!/usr/bin/env python3
"""Generate the seeded case corpus: one `Id\tPrim\tArgs` line per case.

Prim is the textual form of a `Spec.Prim` constructor that SpecFuzz/Main.lean parses
(see PRIMS below); Args are sfterm-encoded operands.
"""

import argparse
import random
import struct

from sfterm import NIL, Atom, Bits, Float, Map, Tup, encode, plist

# ---------------------------------------------------------------- value pools

INT_EDGES = sorted({
    0, 1, -1, 2, -2, 7, 255, 256, -256, 2**31 - 1, -2**31, 2**32,
    2**53 - 1, 2**53, 2**53 + 1, 2**53 + 2, 2**54 + 1, 2**54 + 3,
    2**59 - 1, 2**59, -2**59, -2**59 - 1, 2**60, 2**62,
    2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64 - 1, 2**64, 2**64 + 1, -2**64,
    2**117 + 2**64 + 1, 2**117 + 2**64, 2**117 + 2**63, 2**117 + 2**63 + 1,
    2**128 + 2**75 + 1, 2**200 + 1,
    2**1023, 2**1024 - 2**970, 2**1024 - 2**970 - 1, 2**1024 - 2**971, 2**1024 - 1, 2**1024,
    -(2**1024 - 2**970), -(2**1024), 2**1100,
})


def f(x):
    return Float.of(x)


FLOAT_EDGES = [
    Float(0), Float(1 << 63), f(1.0), f(-1.0), f(0.5), f(1.5), f(2.5), f(0.1), f(-0.1),
    Float(1), Float((1 << 63) | 1), Float(0x000FFFFFFFFFFFFF), Float(0x0010000000000000),
    Float(0x7FEFFFFFFFFFFFFF), Float(0xFFEFFFFFFFFFFFFF), f(2.0**53), f(2.0**53 + 2),
    f(2.0**63), f(-2.0**63), f(2.0**64), f(2.0**59), f(-2.0**59), f(9007199254740993.0),
    f(1e300), f(-1e300), f(1e-300), f(3.4028235677973366e38), f(3.4028234663852886e38),
    f(65504.0), f(65520.0), f(1.000732421875), f(1.0 + 2**-52), f(2**-1074 * 3),
]

ATOMS = [Atom(a) for a in ["a", "b", "ok", "true", "false", "zzz", "aa", "", "A", "é", "ü€"]]


def rand_int(rng):
    k = rng.random()
    if k < 0.35:
        return rng.choice(INT_EDGES) + rng.choice([0, 0, 0, 1, -1])
    if k < 0.6:
        return rng.randint(-1000, 1000)
    bits = rng.choice([30, 58, 59, 60, 62, 63, 64, 65, 100, 128, 200, 500, 1000, 1023, 1024, 1025])
    n = rng.getrandbits(bits)
    return -n if rng.random() < 0.5 else n


def rand_float(rng):
    k = rng.random()
    if k < 0.35:
        return rng.choice(FLOAT_EDGES)
    if k < 0.6:
        return f(rng.uniform(-1000, 1000))
    while True:
        bits = rng.getrandbits(64)
        if (bits >> 52) & 0x7FF != 0x7FF:
            return Float(bits)


def rand_number(rng):
    return rand_int(rng) if rng.random() < 0.55 else rand_float(rng)


def rand_bits(rng, maxbits=40):
    n = rng.randint(0, maxbits)
    nb = (n + 7) // 8
    data = bytearray(rng.getrandbits(8) for _ in range(nb))
    if n % 8:
        data[-1] &= (0xFF << (8 - n % 8)) & 0xFF
    return Bits(n, data)


def rand_term(rng, depth=2):
    k = rng.randrange(10 if depth > 0 else 5)
    if k == 0:
        return rand_int(rng)
    if k == 1:
        return rand_float(rng)
    if k == 2:
        return rng.choice(ATOMS)
    if k == 3:
        return NIL
    if k == 4:
        return rand_bits(rng, 24)
    if k == 5:
        return Tup([rand_term(rng, depth - 1) for _ in range(rng.randint(0, 3))])
    if k == 6:
        items = [rand_term(rng, depth - 1) for _ in range(rng.randint(1, 3))]
        return plist(items, rand_term(rng, 0) if rng.random() < 0.2 else None)
    if k == 7:
        n = rng.randint(0, 3)
        return Map({rand_term(rng, 0): rand_term(rng, depth - 1) for _ in range(n)}.items())
    return rand_number(rng)


def mirror(rng, t):
    """A term that is likely ==/=:= related to t (for comparison tests)."""
    if isinstance(t, int) and abs(t) < 2**1023 and rng.random() < 0.7:
        return Float.of(float(t))
    if isinstance(t, Float):
        v = t.value()
        if v == int(v) and rng.random() < 0.7:
            return int(v)
    return t


# ---------------------------------------------------------------- per-prim cases

def arith_pairs(rng, n):
    out = []
    edges = INT_EDGES + FLOAT_EDGES
    for a in edges[::3]:
        for b in edges[1::4]:
            out.append([a, b])
    while len(out) < n:
        a = rand_number(rng) if rng.random() < 0.9 else rand_term(rng, 1)
        b = rand_number(rng) if rng.random() < 0.9 else rand_term(rng, 1)
        out.append([a, b])
    return out


def compare_pairs(rng, n):
    out = []
    for _ in range(n):
        a = rand_term(rng)
        r = rng.random()
        b = mirror(rng, a) if r < 0.35 else (rand_term(rng) if r < 0.8 else rand_number(rng))
        out.append([a, b])
    return out


def gen_typetests(rng, scale, add):
    """BEAM type-test instructions on BEAM terms (funs, pids, ports and references have no
    term syntax here, so only their negative cases are covered)."""
    tests = ["integer", "float", "number", "pid", "reference", "port", "binary", "list",
             "function", "boolean", "bitstring", "atom", "nil", "nonEmptyList", "tuple", "map"]
    for _ in range(25 * scale):
        for t in tests:
            add(f"typeTest {t}", [rand_term(rng, 2) if rng.random() < 0.8 else rng.choice(ATOMS + [NIL, Bits(7, b"\x02")])])
        tag = rng.choice(["a", "ok", "true"])
        n = rng.randint(1, 4)
        cand = rng.choice([Tup([Atom(tag)] + [rand_term(rng, 0) for _ in range(n - 1)]),
                           Tup([Atom(tag)] + [rand_term(rng, 0) for _ in range(rng.randint(0, 4))]),
                           Tup([rand_term(rng, 0) for _ in range(n)]), rand_term(rng, 1)])
        add(f"typeTest taggedTuple:{n}:{tag}", [cand])
        add("typeTest functionArity", [rand_term(rng, 1), rng.choice([0, 1, -1, 2**64, Atom("a")])])


def gen_floats_bits_tuples(rng, scale, add):
    """Float-register arithmetic, UTF and float matching, literal-all binaries and
    set_tuple_element."""
    from sfterm import Raw
    for _ in range(80 * scale):
        a, b = rand_float(rng), rand_float(rng)
        for op in ["add", "sub", "mul", "div"]:
            add(f"floatArith {op}", [Raw("f", a.bits), Raw("f", (b if rng.random() < 0.9 else Float(0)).bits)])
        add("floatNegate", [Raw("f", a.bits)])
        add("floatLoad", [a])
        n = rng.randint(1, 4)
        add(f"tupleSet {rng.randrange(n)}", [Tup([rand_term(rng, 0) for _ in range(n)]), rand_term(rng, 0)])
    def utf_bytes():
        cp = codepoint(rng)
        k = rng.random()
        if k < 0.5 and 0 <= cp <= 0x10FFFF and not 0xD800 <= cp <= 0xDFFF:
            enc = rng.choice(["utf-8", "utf-16-be", "utf-16-le", "utf-32-be", "utf-32-le"])
            data = chr(cp).encode(enc)
        else:
            data = bytes(rng.getrandbits(8) for _ in range(rng.randint(0, 5)))
        return data
    for _ in range(300 * scale):
        toks, sizes, data, nbits = [], [], b"", None
        for _ in range(rng.randint(1, 2)):
            k = rng.random()
            e = rng.choice(["big", "little"])
            if k < 0.45:
                toks.append(rng.choice(["utf8", "utf16:" + e, "utf32:" + e, "skiputf8"]))
                data += utf_bytes()
            else:
                u = rng.choice([1, 1, 8, 2])
                toks.append(f"float:{u}:{e}")
                sizes.append(rng.choice([16, 32, 64, 64, 0, 8, 128, 2, 4]) // (u if u > 1 else 1)
                             if rng.random() < 0.9 else rng.choice([Atom("all"), -1, 2**64]))
                w = rng.choice([16, 32, 64])
                data += rng.getrandbits(w).to_bytes(w // 8, "big")
        if rng.random() < 0.15:
            nbits = len(data) * 8 - rng.randint(1, 7)
        toks.append(rng.choice(["tail", "ensure:0", "binall:8", "binall:1"]))
        n = len(data) * 8 if nbits is None or nbits < 0 else nbits
        subject = Bits(n, data)
        if n % 8:
            b = bytearray(data[:(n + 7) // 8])
            b[-1] &= (0xFF << (8 - n % 8)) & 0xFF
            subject = Bits(n, bytes(b))
        add("bsMatch " + " ".join(toks), [subject] + sizes)


def gen_records(rng, scale, add):
    """Native record access, creation and update against the layouts of sfcases.erl and
    sfrec.erl. Operands that the compiler guards with a record test first
    (`updateNativeRecord`, `getRecordElements`) are drawn from inputs passing that test."""
    from sfterm import Rec
    small = lambda: rand_term(rng, 0)
    def rec():
        k = rng.randrange(6)
        if k == 0:
            return Rec("sfcases", "pt", True, [("x", small()), ("y", small())])
        if k == 1:
            return Rec("sfrec", "pt", True, [("x", small()), ("y", small())])
        if k == 2:
            return Rec("sfrec", "hid", False, [("a", small())])
        if k == 3:
            return Rec("other", "pt", True, [("x", small()), ("y", small()), ("z", small())])
        if k == 4:
            return Rec("other", "q", rng.random() < 0.5, [("x", small())])
        return rand_term(rng, 1)
    def subset(fields):
        return [f for f in fields if rng.random() < 0.6] or [rng.choice(fields)]
    for _ in range(40 * scale):
        for ref in ["any", "local:pt", "remote:sfrec:pt"]:
            add(f"getRecordField {ref} {rng.choice(['x', 'y', 'a', 'z'])}", [rec()])
        fs = rng.choice([["x"], ["x", "y"], ["y", "x"]])  # a local create must set x (erlc)
        add(f"putRecordNew sfcases:pt {' '.join(fs)}", [small() for _ in fs])
        fs = subset(["x", "y", "z"])
        add(f"putRecordNew sfrec:pt {' '.join(fs)}", [small() for _ in fs])
        fs = subset(["x", "y"])
        # `R#pt{...}` is compiled behind `is_native_record R, sfcases, pt`, so only such
        # records reach put_record (the test itself belongs to the type-test prims).
        add(f"putRecordUpd sfcases:pt {' '.join(fs)}",
            [Rec("sfcases", "pt", True, [("x", small()), ("y", small())])] + [small() for _ in fs])
        fs = subset(["x", "y", "z"])
        add(f"putRecordUpd sfrec:pt {' '.join(fs)}",
            [Rec("sfrec", "pt", True, [("x", small()), ("y", small())])] + [small() for _ in fs])
        exported = rng.choice([Rec("sfcases", "pt", True, [("x", small()), ("y", small())]),
                               Rec("sfrec", "pt", True, [("x", small()), ("y", small())]),
                               Rec("other", "q", True, [("x", small())])])
        fs = subset(["x", "y", "z"])
        add(f"updateNativeRecord {' '.join(fs)}", [exported] + [small() for _ in fs])
        add(f"getRecordElements {' '.join(subset(['x', 'y']))}",
            [Rec("sfcases", "pt", True, [("x", small()), ("y", small())])])


def gen_private_records(add):
    """Field access to another module's private native record (`sfrec:hid`): the local form
    matches by name only (OTP reads the field), the remote form requires an exported
    definition (OTP `{badrecord, R}`)."""
    from sfterm import Rec
    for a in [1, NIL, Atom("x")]:
        hid = Rec("sfrec", "hid", False, [("a", a)])
        add("getRecordField local:hid a", [hid])
        add("getRecordField remote:sfrec:hid a", [hid])
        add("getRecordField any a", [hid])


def gen(seed, scale, structural=True):
    rng = random.Random(seed)
    cases = []

    def add(prim, args):
        cases.append((prim, args))

    for op in ["add", "sub", "mul"]:
        for a in arith_pairs(rng, 150 * scale):
            add(op, a)
    for op in ["intDiv", "intRem"]:
        for a, b in arith_pairs(rng, 80 * scale):
            add(op, [a, b])
            if isinstance(a, int) and isinstance(b, int) and b != 0:
                add(op, [b, a])
    for op in ["lt", "ge", "eq", "ne", "neExact"]:
        for a in compare_pairs(rng, 120 * scale):
            add(f"cmp {op}", a)
    for a in compare_pairs(rng, 120 * scale):
        add("exact", a)
    for x in INT_EDGES + FLOAT_EDGES:
        add("floatFromTerm", [x])
        add("isFloat", [x])
    for _ in range(100 * scale):
        add("floatFromTerm", [rand_number(rng) if rng.random() < 0.9 else rand_term(rng, 1)])
        add("isFloat", [rand_term(rng, 1)])
    if structural:
        gen_structural(rng, scale, add)
        gen_bits(rng, scale, add)
        gen_oracle(rng, scale, add)
        gen_internal(rng, scale, add)
        gen_typetests(random.Random(seed + 5), scale, add)
        # Appended with its own seed so that adding prims keeps the earlier ids stable.
        gen_floats_bits_tuples(random.Random(seed + 1), scale, add)
        gen_records(random.Random(seed + 2), scale, add)
        gen_private_records(add)
        gen_edges(random.Random(seed + 6), scale, add)
    return cases


def gen_edges(rng, scale, add):
    """Edge values the mutation test found missing: type tests on {}, [], <<>> and friends,
    and map updates of keys already present (assoc and exact, repeated keys)."""
    from sfterm import Map, Float
    edges = [Tup([]), NIL, Bits(0, b""), Bits(1, b"\x80"), Map([]), 0, Float.of(0.0), Float.of(-0.0),
             Atom(""), Atom("true"), Atom("false"), Tup([Atom("a"), Atom("b"), Atom("c")])]
    tests = ["integer", "float", "number", "binary", "list", "boolean", "bitstring", "atom", "nil",
             "nonEmptyList", "tuple", "map"]
    for v in edges:
        for t in tests:
            add(f"typeTest {t}", [v])
        add("typeTest taggedTuple:0:a", [v])
    for n in range(1, 6):
        add(f"tupleGet {n - 1}", [Tup([rand_term(rng, 0) for _ in range(n)])])
    for _ in range(20 * scale):
        keys = [rand_term(rng, 0) for _ in range(rng.randint(1, 3))]
        m = Map([(k, rand_term(rng, 0)) for k in keys])
        k = rng.choice(keys)
        add("putMapAssoc", [m, k, rand_term(rng, 0)])
        add("putMapExact", [m, k, rand_term(rng, 0)])
        add("putMapAssoc", [m, k, 1, k, 2])
        add("putMapExact", [m, k, 1, k, 2])


def map_term(rng):
    keys = [rand_term(rng, 0) for _ in range(rng.choice([0, 1, 2, 3, 5, 33, 40]))]
    return Map({k: rand_term(rng, 0) for k in keys}.items())


def gen_structural(rng, scale, add):
    for _ in range(40 * scale):
        n = rng.randint(1, 5)
        t = Tup([rand_term(rng, 1) for _ in range(n)])
        add(f"tupleGet {rng.randrange(n)}", [t])
        add("makeTuple", [rand_term(rng, 1) for _ in range(rng.randint(0, 4))])
        lst = rand_term(rng, 2)
        if not isinstance(lst, type(plist([1]))):
            lst = plist([rand_term(rng, 1)], rand_term(rng, 1) if rng.random() < 0.3 else None)
        add("consHead", [lst])
        add("consTail", [lst])
    for _ in range(80 * scale):
        m = map_term(rng) if rng.random() < 0.9 else rand_term(rng, 1)
        present = sorted((k for k, _ in m), key=encode) if isinstance(m, Map) else []
        def key():
            if present and rng.random() < 0.6:
                k = rng.choice(present)
                return mirror(rng, k) if rng.random() < 0.2 else k
            return rand_term(rng, 0)
        for op in ["putMapAssoc", "putMapExact"]:
            p = rng.randint(0, 3)
            args = [m]
            for _ in range(p):
                args += [key(), rand_term(rng, 0)]
            add(op, args)
        for op in ["getMapElements", "hasMapFields"]:
            add(op, [m] + [key() for _ in range(rng.randint(0 if op == "hasMapFields" else 1, 4))])


def rand_size(rng, maxv=72):
    r = rng.random()
    if r < 0.85:
        return rng.choice([0, 1, 7, 8, 9, 15, 16, 31, 32, 33, 63, 64, 65, rng.randint(0, maxv)])
    if r < 0.93:
        return rng.choice([-1, 2**59, 2**64, Float.of(8.0), Atom("all")])
    return rng.randint(0, maxv)


def float_width(rng):
    return rng.choice([16, 32, 64, 64, 0, 8, 128, Atom("all")])


def codepoint(rng):
    return rng.choice([0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF,
                       0x10000, 0x10FFFF, 0x110000, -1, rng.randint(0, 0x10FFFF)])


def gen_bits(rng, scale, add):
    for _ in range(400 * scale):
        toks, args = [], []
        for _ in range(rng.randint(1, 3)):
            k = rng.random()
            e = rng.choice(["big", "little"])
            if k < 0.35:
                u = rng.choice([1, 1, 1, 8, 3, 16])
                hint = "default" if rng.random() < 0.15 else "var"
                toks.append(f"integer:{u}:{e}:{hint}")
                v = rand_int(rng) if rng.random() < 0.95 else rand_term(rng, 0)
                if hint == "default":
                    u = 1
                    toks[-1] = f"integer:1:{e}:default"
                args += [v, 8 if hint == "default" else rand_size(rng, 72 // u + 1)]
            elif k < 0.6:
                hint = "default" if rng.random() < 0.2 else "var"
                toks.append(f"float:1:{e}:{hint}")
                v = rand_number(rng) if rng.random() < 0.95 else rand_term(rng, 0)
                args += [v, 64 if hint == "default" else float_width(rng)]
            elif k < 0.8:
                hint = "all" if rng.random() < 0.5 else "var"
                u = rng.choice([1, 8, 8] if hint == "all" else [1, 8, 8, 3])
                toks.append(f"binary:{u}:{hint}")
                v = rand_bits(rng, 40) if rng.random() < 0.95 else rand_term(rng, 0)
                args += [v, Atom("all") if hint == "all" else rand_size(rng, 48 // u + 1)]
            elif k < 0.87:
                toks.append(rng.choice(["utf8", "utf16:" + e, "utf32:" + e]))
                args.append(codepoint(rng))
            elif k < 0.93:
                toks.append("binary:8:all")
                args += [rand_bits(rng, 24) if rng.random() < 0.9 else rand_term(rng, 0), Atom("all")]
            else:
                toks.append("string:" + bytes(rng.getrandbits(8) for _ in range(rng.randint(1, 3))).hex())
        add("bsCreateBin " + " ".join(toks), args)
    for _ in range(300 * scale):
        toks, sizes = [], []
        for _ in range(rng.randint(1, 3)):
            k = rng.random()
            if k < 0.6:
                u = rng.choice([1, 1, 8, 3])
                toks.append(f"int:{u}:{rng.choice(['big', 'little'])}:{rng.choice(['signed', 'unsigned'])}")
                sizes.append(rand_size(rng, 40 // u + 1))
            elif k < 0.85:
                u = rng.choice([1, 8])
                toks.append(f"bin:{u}")
                sizes.append(rand_size(rng, 32 // u + 1))
            else:
                u = rng.choice([1, 8])
                toks.append(f"skip:{u}")
                sizes.append(rand_size(rng, 16))
        # OTP matches the whole subject: without a tail segment the rest must be empty.
        toks.append("tail" if rng.random() < 0.7 else "ensure:0")
        subject = rand_bits(rng, 96) if rng.random() < 0.95 else rand_term(rng, 0)
        add("bsMatch " + " ".join(toks), [subject] + sizes)


# Oracle BIFs by OTP 29 stdlib static frequency (beam_disasm over stdlib/ebin).
# kind: arguments drawn from i = integers, n = numbers, t = any term, l = list,
# T = tuple, m = map, b = bitstring, a = atom, s = small nonnegative int.
ORACLE_BIFS = [
    ("element", "sT"), ("hd", "l"), ("length", "l"), ("band", "ii"), ("byte_size", "b"),
    ("bsr", "is"), ("bsl", "is"), ("tuple_size", "T"), ("div", "ii"), ("bxor", "ii"),
    ("map_get", "tm"), ("binary_part", "bss"), (">=", "tt"), ("=:=", "tt"), ("bor", "ii"),
    ("rem", "ii"), ("-", "n"), ("and", "tt"), ("tl", "l"), ("bit_size", "b"), ("map_size", "m"),
    ("is_map_key", "tm"), ("abs", "n"), ("float", "n"), ("trunc", "n"), ("round", "n"),
    ("ceil", "n"), ("floor", "n"), ("/", "nn"), ("max", "tt"), ("min", "tt"), ("bnot", "i"),
    ("not", "t"), ("or", "tt"), ("xor", "tt"), ("==", "tt"), ("/=", "tt"), ("<", "tt"),
    ("=<", "tt"), (">", "tt"), ("=/=", "tt"), ("+", "n"), ("setelement", "sTt"),
    ("tuple_to_list", "T"), ("list_to_tuple", "l"), ("atom_to_list", "a"),
    ("integer_to_list", "i"), ("integer_to_binary", "i"), ("++", "lt"), ("--", "ll"),
    ("size", "t"), ("is_integer", "t"), ("is_atom", "t"),
]
ORACLE_GUARDS = [
    ("is_integer", 1), ("is_list", 1), ("is_tuple", 1), ("is_binary", 1), ("is_atom", 1),
    ("is_map", 1), ("is_float", 1), ("is_number", 1), ("is_bitstring", 1), ("is_boolean", 1),
    ("is_pid", 1), ("is_function", 1), ("is_function", 2),
]


def oracle_arg(rng, kind):
    if rng.random() < 0.1:
        return rand_term(rng, 1)  # ill-typed operand
    if kind == "i":
        return rand_int(rng)
    if kind == "s":
        return rng.choice([0, 1, 2, 3, 5, 63, 64, 65, 200, -1, rng.randint(0, 10)])
    if kind == "n":
        return rand_number(rng)
    if kind == "l":
        return plist([rand_term(rng, 1) for _ in range(rng.randint(0, 4))])
    if kind == "T":
        return Tup([rand_term(rng, 1) for _ in range(rng.randint(0, 4))])
    if kind == "m":
        return map_term(rng)
    if kind == "b":
        return rand_bits(rng, 40)
    if kind == "a":
        return rng.choice(ATOMS)
    return rand_term(rng, 2)


def gen_oracle(rng, scale, add):
    for fn, kinds in ORACLE_BIFS:
        for _ in range(30 * scale):
            args = [oracle_arg(rng, k) for k in kinds]
            if fn in ("map_get", "is_map_key") and isinstance(args[1], Map) and args[1] and rng.random() < 0.6:
                args[0] = rng.choice(sorted(args[1], key=lambda kv: encode(kv[0])))[0]
            add(f"bif {fn} {len(kinds)}", args)
    for fn, n in ORACLE_GUARDS:
        for _ in range(20 * scale):
            args = [rand_term(rng, 1)] + ([rng.choice([0, 1, 2, rand_term(rng, 0)])] if n == 2 else [])
            if fn == "is_record" and rng.random() < 0.5:
                args = [Tup([rng.choice(ATOMS)] + [rand_term(rng, 0) for _ in range(rng.randint(0, 2))]),
                        rng.choice(ATOMS)]
            add(f"guard {fn} {n}", args)


I64_EDGES = [0, 1, -1, 2, -2, 3, 2**31, -2**31, 2**32 - 1, 2**59 - 1, -2**59, 2**59, -2**59 - 1,
             2**62, -2**62, 2**63 - 1, -2**63, -2**63 + 1, 3037000499, 3037000500, -3037000500]


def rand_i64(rng):
    if rng.random() < 0.5:
        return rng.choice(I64_EDGES)
    return rng.randint(-2**63, 2**63 - 1) >> rng.choice([0, 0, 4, 20, 33, 50, 60])


def gen_internal(rng, scale, add):
    """CoreSSA representation prims on raw registers (sfterm Raw): compared with the Erlang
    operation they refine. A spec failure where the exact result leaves the raw domain is
    the deoptimisation exit and counts as agreement (see compare.py)."""
    from sfterm import Raw
    for _ in range(60 * scale):
        a, b = rand_i64(rng), rand_i64(rng)
        for op in ["checkedI64 add", "checkedI64 sub", "checkedI64 mul", "intDivRaw", "intRemRaw",
                   "cmpI64Lt", "cmpI64Eq", "cmpI64LtTerm", "cmpI64EqTerm"]:
            add(op, [Raw("i", a), Raw("i", b if rng.random() < 0.9 else a)])
        add("boxI64", [Raw("i", a)])
        add("unboxI64", [rand_int(rng)])
        x = rand_float(rng)
        add("floatBox", [Raw("f", x.bits)])
        add("floatUnbox", [x])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--seed", type=int, default=20261210)
    ap.add_argument("--scale", type=int, default=1)
    ap.add_argument("-o", "--out", required=True)
    a = ap.parse_args()
    with open(a.out, "w") as fh:
        for i, (prim, args) in enumerate(gen(a.seed, a.scale)):
            fh.write(f"{i}\t{prim}\t{' '.join(encode(x) for x in args)}\n")


if __name__ == "__main__":
    main()
