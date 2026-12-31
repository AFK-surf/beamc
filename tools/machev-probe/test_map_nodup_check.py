"""`ks.Nodup` negative control (FullRepr.flatMap / .hamtMap): `keycanon.keys_nodup` on a synthetic
heap. Two keys that are one `FullVal` in different layouts (a heap binary and a sub-binary or refc
binary of the same bits, a small and a bignum of the same value, a two-word and a four-word
reference of the same `refWordsVal`) are a duplicate (False: probe.py decodes the map as `map?`,
red); different values are not (True); a key whose value is not named is undecided (None). The
runtime deduplicates map keys, so no Erlang program reaches the red path. No gdb:
`python3 tools/machev-probe/test_map_nodup_check.py` (run.sh runs it first)."""
import os, struct, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import keycanon  # noqa: E402

LIMIT = 1000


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


def heap_bin(h, data):
    ws = h.bytes_words(data)
    return boxed(h.alloc([hdr(0x24, 1 + len(ws)), len(data) * 8] + ws))


def refc_bin(h, data):
    payload = h.alloc(h.bytes_words(data))
    rc = h.alloc([1, 0, len(data), len(data), payload])  # OffHeapHeader (2 words), len, cap, data at +32
    return boxed(h.alloc([hdr(0x20, 2), len(data), rc]))


def sub_bin(h, orig, bit_off, bit_size):
    return boxed(h.alloc([hdr(0x28, 3), bit_size, bit_off, orig]))


def bignum(h, v):
    limbs = []
    while v:
        limbs.append(v & (2 ** 64 - 1)); v >>= 64
    return boxed(h.alloc([hdr(0x08, len(limbs))] + limbs))


def ref2(h, ident):
    return boxed(h.alloc([hdr(0x10, 2), ident, 0x3]))


def ref4(h, ws):
    w = ws + [0] * (5 - len(ws))
    return boxed(h.alloc([hdr(0x10, 4), w[0] | w[1] << 32, 0, w[2] | w[3] << 32, w[4] | len(ws) << 32]))


def ext_ref(h, node, creation, ws):
    return boxed(h.alloc([hdr(0x3C, 2 + len(ws)), atom(node), small(creation)] + [small(x) for x in ws]))


def fun(h):
    return boxed(h.alloc([hdr(0x14, 1), 0x9000]))


def check(name, h, keys, want):
    got = keycanon.keys_nodup(keys, h.word, h.rd, LIMIT)
    print("%-62s %s" % (name, {True: "distinct", False: "duplicate (red)", None: "undecided"}[got]))
    assert got is want, "%s: keys_nodup %r, expected %r" % (name, got, want)


def main():
    h = Heap()
    abc = heap_bin(h, b"abc")
    xabcx = heap_bin(h, b"xabcx")
    # red: one FullVal, different layouts
    check("heap binary <<\"abc\">> / sub-binary of <<\"xabcx\">> at bit 8", h, [abc, sub_bin(h, xabcx, 8, 24)], False)
    check("heap binary <<\"abc\">> / refc binary <<\"abc\">>", h, [abc, refc_bin(h, b"abc")], False)
    check("sub-binary at bit 4 of <<16#0a,16#bc,16#d0>> / <<16#ab,16#cd>>", h,
          [sub_bin(h, heap_bin(h, b"\x0a\xbc\xd0"), 4, 16), heap_bin(h, b"\xab\xcd")], False)
    check("small 5 / bignum 5", h, [small(5), bignum(h, 5)], False)
    check("ref2 id 2^32+7 / ref4 words [7, 1]", h, [ref2(h, 2 ** 32 + 7), ref4(h, [7, 1])], False)
    check("ref2 id 9 / ref4 words [9, 0, 0] (trailing zeros)", h, [ref2(h, 9), ref4(h, [9, 0, 0])], False)
    check("tuple {<<\"abc\">>, 5} / tuple {sub-binary, bignum 5}", h,
          [boxed(h.alloc([hdr(0x00, 2), abc, small(5)])),
           boxed(h.alloc([hdr(0x00, 2), sub_bin(h, xabcx, 8, 24), bignum(h, 5)]))], False)
    # control: different values
    check("heap binary <<\"abc\">> / <<\"abd\">>", h, [abc, heap_bin(h, b"abd")], True)
    check("sub-binary 24 bits / 23 bits of the same bytes", h, [sub_bin(h, xabcx, 8, 24), sub_bin(h, xabcx, 8, 23)], True)
    check("small 5 / small 6 / bignum 2^70", h, [small(5), small(6), bignum(h, 2 ** 70)], True)
    check("ref2 id 7 / ref4 words [7, 1]", h, [ref2(h, 7), ref4(h, [7, 1])], True)
    check("ref2 id 7 / external ref [7] of node atom 3", h, [ref2(h, 7), ext_ref(h, 3, 1, [7])], True)
    check("external ref [7] creation 1 / creation 2", h, [ext_ref(h, 3, 1, [7]), ext_ref(h, 3, 2, [7])], True)
    # undecided: a closure key
    check("closure key", h, [fun(h), small(1)], None)
    print("map Nodup negative control: ok")


main()
