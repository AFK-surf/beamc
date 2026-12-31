"""Self-contained deterministic unit tests for the fast paths of probe.py, termfp.py and frames.py (no gdb required).

Covers:
- `fingerprint` with cross-page objects, `_FP_SPAN_CACHE` invalidation on mutation/unmapped
  pages, and byte accounting.
- `bulk_word_reader` including spans above the 64 MiB bulk cap.
- `walk_frame_chain`, `_csr_reg_roots_from_frames`, `_csr_caller_roots_from_frames`, `c18_enter`
  and `c18_leave`, explicitly checking the `C18_DEPTH == FRAME_CAP + 1` boundary.
- `Entry._stop` early tail-jump dedup calling `purge_restores(rsp, r15)` before returning.
"""
import hashlib
import os
import random
import re
import struct
import sys
import types
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import termfp  # noqa: E402

PROBE_SRC = ""
for _name in ("termfp.py", "frames.py", "probe.py"):
    with open(os.path.join(HERE, _name), encoding="utf-8") as _f:
        PROBE_SRC += _f.read() + "\n"
MASK = (1 << 64) - 1
BASE = 0x10000
CTX_ADDR = 0x5000000


def _extract_fn(name):
    m = re.search(rf"^def {name}\(.*?(?=^\S)", PROBE_SRC, re.S | re.M)
    assert m, f"function {name} not found"
    return m.group(0)


def _extract_class(name):
    m = re.search(rf"^class {name}\b.*?(?=^\S)", PROBE_SRC, re.S | re.M)
    assert m, f"class {name} not found"
    return m.group(0)


def _make_mem():
    mem = {}

    def rd(addr, n):
        out = bytearray()
        end = addr + n
        while addr < end:
            page = mem.get(addr >> 12)
            if page is None:
                return None
            off = addr & 4095
            take = min(4096 - off, end - addr)
            out.extend(page[off:off + take])
            addr += take
        return bytes(out)

    def rd64(addr):
        raw = rd(addr, 8)
        return None if raw is None else struct.unpack("<Q", raw)[0]

    def wr(addr, data):
        for i, b in enumerate(data):
            page = mem.get((addr + i) >> 12)
            if page is not None:
                page[(addr + i) & 4095] = b

    def w64(addr, val):
        wr(addr, struct.pack("<Q", val & MASK))

    def alloc_heap(n_pages):
        mem.clear()
        for i in range(n_pages):
            mem[(BASE >> 12) + i] = bytearray(4096)

    return mem, rd, rd64, wr, w64, alloc_heap


def _load_probe(rd, rd64):
    g = dict(
        struct=struct,
        hashlib=hashlib,
        rd=rd,
        rd64=rd64,
        MASK=MASK,
        LAYOUT={"stack_lo": 0, "stack_hi": 8},
        c18_pre={},
        C18_DROP=False,
        C18_MAX=1 << 20,
        CODE_START=0,
        PUSH=8,
        SM={},
        FRAME_CAP=4096,
        C18_DEPTH=4096,
        DEC_LIMIT=20000,
    )
    for line in re.findall(r"^(?:_IMM\w+|_FP_\w+|_BULK\w+) = .*$", PROBE_SRC, re.M):
        exec(line, g)
    for name in (
        "_fp_coalesce_pages",
        "_fp_span_store",
        "_fp_span_verify",
        "term_reader",
        "bulk_word_reader",
        "fingerprint",
        "_csr_caller_roots_from_frames",
        "_csr_reg_roots_from_frames",
        "walk_frame_chain",
        "csr_caller_roots",
        "stack_root_slots",
        "c18_enter",
        "c18_leave",
    ):
        exec(_extract_fn(name), g)
    return g


# header subtag -> its letter, how many words before its terms
_WALKED = {0x2C: ("m", 1), 0x14: ("f", 1), 0x1C: ("p", 0), 0x30: ("n", 0), 0x34: ("x", 0), 0x38: ("x", 0), 0x3C: ("x", 0)}


# Self-contained reference implementations matching pre-optimization probe.py semantics.
def _ref_fingerprint(w, rd, rd64, dec_limit):
    def word(addr):
        return rd64(addr)

    h, work, n, kinds = hashlib.sha256(), [w], 0, set()
    while work:
        w = work.pop()
        n += 1
        if n > dec_limit:
            return None
        t = w & 3
        if t == 3 or t == 0:
            h.update(b"I%x;" % w)
            continue
        p = w - t
        if t == 1:
            hd, tl = word(p), word(p + 8)
            if hd is None or tl is None:
                return None
            h.update(b"C")
            work += [tl, hd]
            continue
        hw = word(p)
        if hw is None:
            return None
        sub, ar = hw & 0x3F, hw >> 6
        if sub == 0x00:
            if n + len(work) + ar > dec_limit:
                return None
            h.update(b"T%d" % ar)
            es = [word(p + 8 + 8 * i) for i in range(ar)]
            if any(e is None for e in es):
                return None
            work += reversed(es)
        elif sub == 0x24:
            bits = rd64(p + 8)
            if bits is None:
                return None
            data = rd(p + 16, (bits + 7) // 8) if bits else b""
            if data is None:
                return None
            h.update(b"B%d:" % bits + data)
        elif sub == 0x20:
            sz, rc = rd64(p + 8), rd64(p + 16)
            start = None if sz is None or rc is None else rd64(rc + 32)
            data = None if start is None else rd(start, sz)
            if data is None:
                return None
            h.update(b"R%d:%x:" % (sz, rc) + data)
            kinds.add("o")
        elif sub == 0x28:
            sz, off, orig = rd64(p + 8), rd64(p + 16), rd64(p + 24)
            if orig is None:
                return None
            h.update(b"S%d:%d" % (sz or 0, off or 0))
            work.append(orig)
        elif sub == 0x10 and ar == 2:
            ws = rd(p, 24)
            if ws is None:
                return None
            h.update(b"F" + ws)
            kinds.add("r")
        elif sub in _WALKED:
            if n + len(work) + ar > dec_limit:
                return None
            kind, raw = _WALKED[sub]
            es = [word(p + 8 + 8 * i) for i in range(ar)]
            if any(e is None for e in es):
                return None
            h.update(b"K%x:%d:" % (sub, ar))
            if raw and ar:
                h.update(b"%x;" % es.pop(0))
            kinds.add(kind)
            work += reversed(es)
        elif sub in (0x18, 0x08, 0x0C, 0x10, 0x04):
            ws = rd(p, 8 * (1 + ar)) if ar < 1 << 21 else None
            if ws is None:
                return None
            h.update(b"X" + ws)
            if sub in (0x10, 0x04):
                kinds.add("x")
        else:
            h.update(b"O%x:%d" % (sub, ar))
            kinds.add("~")
    return h.hexdigest()[:16] + "".join(sorted(kinds))


def _ref_stack_slot_roots(sm, code_start, frame_cap, ra, stk_at, base):
    out, pc, sp = [], ra - code_start, base
    for depth in range(frame_cap + 1):
        r = sm.get(pc)
        if r is None:
            break
        if depth == frame_cap:
            out.append((depth, None, -1))
            break
        for lk, rk, sl in r[2]:
            if lk == 1:
                out.append((depth, sp + sl, rk))
        nra = stk_at(sp + r[1])
        if nra is None:
            break
        pc, sp = nra - code_start, sp + r[1] + 8
    return out


def _ref_csr_reg_roots(sm, code_start, frame_cap, ra, stk_at, base):
    frames, pc, sp = [], ra - code_start, base
    for _ in range(frame_cap):
        r = sm.get(pc)
        if r is None:
            break
        mask = next((sl for lk, _rk, sl in r[2] if lk == 2), 0)
        frames.append((r, sp, mask))
        nra = stk_at(sp + r[1])
        if nra is None:
            break
        pc, sp = nra - code_start, sp + r[1] + 8
    out = set()
    saved_mask = 0
    for r, _bsp, mask in frames:
        for lk, rk, k in r[2]:
            if lk == 0 and not (saved_mask >> k & 1):
                out.add((k, rk))
        saved_mask |= mask
    return sorted(out)


def _ref_c18_enter(g, eid, s, ra):
    rd, rd64 = g["rd"], g["rd64"]
    layout = g["LAYOUT"]
    rsp, ctx = s["regs"]["rsp"], s["regs"]["r15"]
    lo, hi = rd64(ctx + layout["stack_lo"]), rd64(ctx + layout["stack_hi"])
    base = rsp + 8
    if lo is None or hi is None or not (lo <= base <= hi):
        return {"undecided": "call SP outside [stack_lo, stack_hi)"}, None
    n = min(hi - base, g["C18_MAX"])
    raw = rd(base, n) if n else b""
    if raw is None:
        return {"undecided": "stack unreadable"}, None
    roots, stop = g["stack_root_slots"](ra, lambda o: rd64(rsp + o), 8)
    if roots is None:
        return {"undecided": stop}, None
    ci = {}
    allowed = set(roots) | {
        off for _k, off, _j, _ra in g["csr_caller_roots"](ra, lambda o: rd64(rsp + o), 8, g["C18_DEPTH"], ci)
    }
    if stop is None and not ci.get("complete"):
        stop = "CSR save-slot walk incomplete"
    out = {"base": base, "len": n, "truncated": n < hi - base, "chain": stop is None, "root_slots": len(allowed)}
    if stop is not None:
        out["chain_stop"] = stop
    return out, (base, raw, allowed)


def _ref_c18_leave(rd, c18_drop, pre, s):
    base, raw, allowed = pre
    if s["regs"]["rsp"] != base:
        return {"undecided": "returned on another SP"}
    now = rd(base, len(raw))
    if now is None:
        return {"undecided": "stack unreadable after"}
    n8 = len(raw) - len(raw) % 8
    bad, at_roots = [], 0
    for o in range(0, n8, 8):
        if raw[o:o + 8] != now[o:o + 8]:
            if o + 8 in allowed and not (c18_drop and at_roots == 0 and not bad):
                at_roots += 1
            else:
                bad.append([o + 8, raw[o:o + 8].hex(), now[o:o + 8].hex()])
    return {"changed_roots": at_roots, "bad": bad[:16], "bad_count": len(bad)}


class ProbeFastpathTest(unittest.TestCase):
    def _build_random_heap(self, rng, w64, wr, size, objs):
        p = BASE + rng.choice([0, 8, 4080, 4088])
        ptrs = []
        end = BASE + size
        imm = lambda: (rng.getrandbits(rng.choice([4, 20, 58])) << 4) | rng.choice([15, 11, 3, 7])
        val = lambda: (
            rng.choice(ptrs[-6:]) if ptrs and rng.random() < 0.45
            else (rng.choice(ptrs) if ptrs and rng.random() < 0.1 else imm())
        )
        if rng.random() < 0.6:
            tl = imm()
            for _ in range(rng.randrange(1, 600)):
                if p + 16 >= end:
                    break
                w64(p, imm() if rng.random() < 0.97 else val())
                w64(p + 8, tl)
                tl = p + 1
                p += 16
            if tl & 3 in (1, 2):
                ptrs.append(tl)
        for _ in range(objs):
            if p + 800 >= end:
                break
            k = rng.randrange(11)
            if k < 3:
                w64(p, val())
                w64(p + 8, val())
                ptrs.append(p + 1)
                p += 16
                continue
            if k == 3:
                a = rng.choice([0, 1, 2, 5, 40])
                w64(p, a << 6)
                for i in range(a):
                    w64(p + 8 + 8 * i, val())
                sz = 8 + 8 * a
            elif k == 4:
                b = rng.choice([0, 3, 8, 777, 4000])
                w64(p, (1 + (b + 63) // 64) << 6 | 0x24)
                w64(p + 8, b)
                wr(p + 16, rng.randbytes((b + 7) // 8))
                sz = 16 + (b + 63) // 64 * 8
            elif k == 5:
                w64(p, 3 << 6 | 0x20)
                w64(p + 8, n := rng.choice([0, 1, 200]))
                w64(p + 16, p + 32)  # the object and its bytes, right after the cell
                w64(p + 64, p + 72)
                wr(p + 72, rng.randbytes(n))
                sz = 72 + n + 7 & ~7
            elif k == 6:
                w64(p, 3 << 6 | 0x28)
                w64(p + 8, rng.randrange(99))
                w64(p + 16, 3)
                w64(p + 24, val())
                sz = 32
            elif k == 7:
                w64(p, 2 << 6 | 0x10)
                w64(p + 8, rng.getrandbits(50))
                w64(p + 16, rng.getrandbits(50))
                sz = 24
            elif k > 8:
                a = rng.choice([1, 2, 9])
                w64(p, a << 6 | rng.choice(list(_WALKED)))
                for i in range(a):
                    w64(p + 8 + 8 * i, val())
                sz = 8 + 8 * a
            else:
                a = rng.choice([1, 2, 9, 70])
                w64(p, a << 6 | rng.choice([0x18, 8, 0x0C, 4, 0x2D]))
                for i in range(a):
                    w64(p + 8 + 8 * i, rng.getrandbits(64))
                sz = 8 + 8 * a
            ptrs.append(p + 2)
            p += sz
        return ptrs, p

    def test_fingerprint_and_span_cache_parity(self):
        rng = random.Random(2279)
        mem, rd, rd64, wr, w64, alloc_heap = _make_mem()
        g = _load_probe(rd, rd64)
        for _ in range(18):
            npg = rng.choice([4, 12, 32])
            alloc_heap(npg)
            ptrs, top = self._build_random_heap(rng, w64, wr, npg * 4096, rng.choice([5, 40, 120]))
            if not ptrs:
                continue
            lim = rng.choice([1, 2, 3, 7, 50, 511, 512, 1000, 20000])
            g["DEC_LIMIT"] = lim
            g["_FP_SPAN_CACHE"].clear()
            g["_FP_SPAN_BYTES"][0] = 0
            g["_FP_SPAN_MAX_TOTAL_BYTES"] = rng.choice([8192, 65536]) if rng.random() < 0.3 else 16 << 20
            g["_FP_SPAN_MIN_NODES"] = rng.choice([1, 20, 512])
            roots = rng.sample(ptrs, min(len(ptrs), 12)) + ptrs[-3:] + [(rng.getrandbits(60) << 4) | 15]
            for _stop in range(4):
                tw = g["term_reader"]()
                cache = {}
                for w in roots + roots[:3]:
                    self.assertEqual(g["fingerprint"](w, tw, cache), _ref_fingerprint(w, rd, rd64, lim))
                self.assertEqual(sum(e[3] for e in g["_FP_SPAN_CACHE"].values()), g["_FP_SPAN_BYTES"][0])
                r = rng.random()
                if r < 0.55 and top > BASE:
                    for _ in range(rng.choice([1, 4])):
                        a = (BASE + rng.randrange(0, top - BASE)) & ~7
                        v = rd64(a)
                        if v is not None and v & 3 == 3:
                            w64(a, v ^ (1 << rng.randrange(4, 60)))
                elif r < 0.65 and mem:
                    mem.pop(rng.choice(list(mem)))

    def _list_with(self, w64, first, n):
        """A list of `n` immediates at BASE after the element `first`: at least 2 * n + 3 nodes."""
        tl = 0x3F  # any immediate ends the list
        for i in range(n):
            w64(BASE + 16 * i, (i << 4) | 15)
            w64(BASE + 16 * i + 8, tl)
            tl = BASE + 16 * i + 1
        w64(BASE + 16 * n, first)
        w64(BASE + 16 * n + 8, tl)
        return BASE + 16 * n + 1

    def test_span_cache_hit_reads_every_word_again(self):
        # A term kept in `_FP_SPAN_CACHE` is hit while its memory is the same, and is walked again
        # after one changed word: a head in a page of the walk, or a byte of a binary's data in a
        # page the walk itself never read.
        mem, rd, rd64, _wr, w64, alloc_heap = _make_mem()
        g = _load_probe(rd, rd64)
        alloc_heap(16)
        verify, hits = g["_fp_span_verify"], []

        def counted(*args):
            res = verify(*args)
            hits.append(res is not None)
            return res

        g["_fp_span_verify"] = counted
        bin_at = BASE + 8 * 4096
        w64(bin_at, (1 + 1000) << 6 | 0x24)
        w64(bin_at + 8, 64000)
        lst = self._list_with(w64, bin_at + 2, 600)
        fp = lambda: g["fingerprint"](lst, g["term_reader"](), {})
        first = fp()
        self.assertIn(lst, g["_FP_SPAN_CACHE"])
        self.assertTrue(g["_FP_SPAN_CACHE"][lst][2], "the binary's data is kept as a read of its own")
        self.assertEqual(fp(), first)
        self.assertEqual(hits, [False, True])
        for addr in (BASE + 16 * 300, bin_at + 16 + 5000):
            before = fp()
            hits.clear()
            w64(addr, rd64(addr) ^ 0x100)
            after = fp()
            self.assertEqual(hits, [False], hex(addr))
            self.assertNotEqual(after, before, hex(addr))
            self.assertEqual(after, _ref_fingerprint(lst, rd, rd64, g["DEC_LIMIT"]), hex(addr))
        mem.pop((bin_at + 5000) >> 12)
        self.assertIsNone(fp())

    def test_a_change_of_content_is_seen_in_every_kind(self):
        # One bit of any word or byte of a term of each kind, the first word of a map and of a closure and the last byte
        # of a binary among them, is another fingerprint; `altered` (the negative control) reads such a one of each
        # kind, and leaves the memory, the readers and the caches as they were.
        _mem, rd, rd64, wr, w64, alloc_heap = _make_mem()
        alloc_heap(4)
        num = lambda i: i << 4 | 15
        inner, obj, data = BASE + 0x800, BASE + 0x900, BASE + 0x1100
        w64(inner, num(1))
        w64(inner + 8, 0x1B)
        w64(obj + 32, data)
        wr(data, bytes(range(200)))
        lst = inner + 1
        cases = [  # kind, header subtag, words, the words not to change
            ("r", 0x10, [77, 88], ()), ("x", 0x10, [1, 2, 3, 4], ()), ("x", 0x04, [obj], ()),
            ("m", 0x2C, [num(2), num(3), num(4), lst, num(5)], ()), ("f", 0x14, [0x7777, num(1), lst, num(9)], ()),
            ("p", 0x1C, [num(1), num(2), num(3)], ()), ("n", 0x30, [num(1), lst, num(6)], ()),
            ("x", 0x34, [0x4B, num(5), num(0), num(7)], ()), ("x", 0x38, [0x4B, num(5), num(7)], ()),
            ("x", 0x3C, [0x4B, num(7), num(5), num(6)], ()), ("o", 0x20, [200, obj, num(0)], (1, 2)),
        ]
        old = termfp.rd, termfp.rd64
        termfp.rd, termfp.rd64 = rd, rd64
        try:
            for letter, sub, words, skip in cases:
                w64(BASE, len(words) << 6 | sub)
                for i, w in enumerate(words):
                    w64(BASE + 8 + 8 * i, w)
                fp = lambda: termfp.fingerprint(BASE + 2)
                first = fp()
                self.assertEqual(first[16:], letter, (sub, first))
                at = [BASE + 8 + 8 * i for i in range(len(words)) if i not in skip]
                at += [inner] if lst in words else []
                at += [data, data + 192] if letter == "o" else []
                for a in at:
                    w64(a, rd64(a) ^ 0x40)
                    self.assertNotEqual(fp(), first, (letter, hex(a)))
                    w64(a, rd64(a) ^ 0x40)
                other = termfp.altered(BASE + 2, letter)
                self.assertIsNotNone(other)
                self.assertNotEqual(other, first)
                self.assertEqual(other[16:], letter)
                self.assertEqual((fp(), termfp.rd, termfp.rd64, termfp._FP_AT), (first, rd, rd64, [None]))
                self.assertIsNone(termfp.altered(BASE + 2, "r" if letter != "r" else "m"))
            self.assertEqual({c[0] for c in cases}, set(termfp.KINDS))
            # a longer binary than is read: its size and address, marked
            w64(BASE, 3 << 6 | 0x20)
            w64(BASE + 8, termfp._FP_PAYLOAD_MAX + 1)
            w64(BASE + 16, obj)
            self.assertEqual(termfp.fingerprint(BASE + 2)[16:], "~")
        finally:
            termfp.rd, termfp.rd64 = old

    def test_list_nodes_count_to_the_limit(self):
        # n + 1 cells, n + 1 heads and the end of the list are 2 * n + 3 nodes: none is free.
        _mem, rd, rd64, _wr, w64, alloc_heap = _make_mem()
        g = _load_probe(rd, rd64)
        alloc_heap(4)
        lst = self._list_with(w64, 15, 20)
        for lim in range(1, 50):
            g["DEC_LIMIT"] = lim
            got = g["fingerprint"](lst, g["term_reader"](), {})
            self.assertEqual(got, _ref_fingerprint(lst, rd, rd64, lim), lim)
            self.assertEqual(got is None, lim < 43, lim)

    def test_walk_frame_chain_random_and_c18_leave_parity(self):
        rng = random.Random(227901)
        mem, rd, rd64, _wr, w64, alloc_heap = _make_mem()
        g = _load_probe(rd, rd64)
        for _ in range(40):
            cap = rng.choice([64, 70, 90])
            dep = rng.choice([1, 2, 8, 63, 64, 65, 70, 71, 72, 90, 91, 92, 100])
            g["FRAME_CAP"] = cap
            g["C18_DEPTH"] = dep
            alloc_heap(40)
            sp = BASE + 8 * rng.randrange(1, 40)
            sm = {}
            rows = []
            for i in range(rng.choice([1, 2, 5, 30])):
                mask = rng.choice([0, 0, rng.randrange(256)])
                frame_sz = 8 * rng.randrange(8, 30)
                rr = (
                    ([(2, 0, mask)] if rng.random() < 0.8 else [])
                    + [(1, rng.choice([0, 0, 1, 2]), 8 * rng.randrange(20)) for _ in range(rng.randrange(4))]
                    + [(0, rng.choice([0, 0, 1]), rng.randrange(8)) for _ in range(rng.randrange(3))]
                )
                sm[100 + i] = (100 + i, frame_sz, rr)
                rows.append(100 + i)
            g["SM"] = sm
            length = max(0, rng.choice([0, 1, 2, cap, cap + 1, dep - 1, dep, dep + 1, rng.randrange(130)]))
            rsp = sp
            ra = rng.choice(rows) if length else 5
            pc = ra
            x = 8
            for i in range(length):
                frame_sz = sm[pc][1]
                nx = rng.choice(rows) if i + 1 < length else 5
                w64(rsp + x + frame_sz, nx)
                pc = nx
                x += frame_sz + 8
            hi = rsp + x + 64
            if rng.random() < 0.15 and length:
                mem.pop((rsp + rng.randrange(8, x)) >> 12, None)
            mem[CTX_ADDR >> 12] = bytearray(4096)
            w64(CTX_ADDR, BASE)
            w64(CTX_ADDR + 8, hi)
            at = lambda q: rd64(rsp + q)
            tw = g["term_reader"]()
            wk = g["walk_frame_chain"](ra, lambda q: tw(rsp + q), 8, max(cap + 1, dep))
            fr = wk["frames"]
            sl = (
                [(d, s + l, rk) for d, (r, s, _m) in enumerate(fr[:cap]) for lk, rk, l in r[2] if lk == 1]
                + ([(cap, None, -1)] if wk["c21_truncated"] else [])
            )
            self.assertEqual(sl, _ref_stack_slot_roots(sm, 0, cap, ra, at, 8), (cap, dep, length))
            self.assertEqual(
                g["_csr_reg_roots_from_frames"](fr[:cap]),
                _ref_csr_reg_roots(sm, 0, cap, ra, at, 8),
                (cap, dep, length),
            )
            self.assertEqual(
                g["_csr_caller_roots_from_frames"](fr[:64]),
                g["csr_caller_roots"](ra, at, 8),
                (cap, dep, length),
            )
            s = {"regs": {"rsp": rsp, "r15": CTX_ADDR}}
            g["c18_pre"].clear()
            got = g["c18_enter"](1, rsp, CTX_ADDR, wk)
            want, pre = _ref_c18_enter(g, 1, s, ra)
            self.assertEqual(got, want, (cap, dep, length))
            self.assertEqual(g["c18_pre"].get(1), pre, (cap, dep, length))
            if 1 in g["c18_pre"]:
                al = list(pre[2])
                for _ in range(rng.choice([0, 1, 3, 20])):
                    q = rng.choice(al) if al and rng.random() < 0.5 else 8 * rng.randrange(1, max(2, (hi - rsp) // 8))
                    w64(rsp + q, rng.getrandbits(64))
                g["C18_DROP"] = rng.random() < 0.3
                s2 = {"regs": {"rsp": rsp + 8}}
                self.assertEqual(g["c18_leave"](1, rsp + 8), _ref_c18_leave(rd, g["C18_DROP"], pre, s2))

    def test_c18_depth_frame_cap_plus_one_boundary(self):
        # Explicit regression test for C18_DEPTH == FRAME_CAP + 1 (caps set by the test, 64 and 4096).
        mem, rd, rd64, _wr, w64, alloc_heap = _make_mem()
        g = _load_probe(rd, rd64)
        for cap, dep in ((64, 65), (4096, 4097)):
            for length, break_last_ra in ((cap, False), (cap + 1, False), (cap + 1, True), (cap + 2, False)):
                frame_sz = 16
                stride = frame_sz + 8  # 24 bytes per frame
                n_pages = ((length + 8) * stride) // 4096 + 6
                alloc_heap(n_pages)
                sm = {100: (100, frame_sz, [(1, 0, 8)])}
                g["SM"] = sm
                g["FRAME_CAP"] = cap
                g["C18_DEPTH"] = dep
                # Align rsp so the final frame's saved return address sits at a page start;
                # dropping that page leaves frame cap-1's return address readable.
                last_ra_off = 8 + (length - 1) * stride + frame_sz
                rsp = BASE + 4096 + ((4096 - (last_ra_off & 4095)) & 4095)
                off = 8
                for i in range(length):
                    nx = 100 if i + 1 < length else 5
                    w64(rsp + off + frame_sz, nx)
                    off += stride
                g["C18_MAX"] = 1 << 20
                if break_last_ra:
                    last_ra_addr = rsp + last_ra_off
                    self.assertEqual(last_ra_addr & 4095, 0)
                    mem.pop(last_ra_addr >> 12, None)
                    # Keep c18_enter's stack snapshot strictly before the unmapped page so it
                    # reaches the frame walk and reports the unreadable return address.
                    g["C18_MAX"] = last_ra_off - 8
                hi = rsp + off + 64
                mem[CTX_ADDR >> 12] = bytearray(4096)
                w64(CTX_ADDR, BASE)
                w64(CTX_ADDR + 8, hi)
                tw = g["term_reader"]()
                wk = g["walk_frame_chain"](100, lambda q: tw(rsp + q), 8, max(cap + 1, dep))
                at = lambda q: rd64(rsp + q)
                sl = (
                    [(d, s + l, rk) for d, (r, s, _m) in enumerate(wk["frames"][:cap]) for lk, rk, l in r[2] if lk == 1]
                    + ([(cap, None, -1)] if wk["c21_truncated"] else [])
                )
                self.assertEqual(sl, _ref_stack_slot_roots(sm, 0, cap, 100, at, 8), (cap, dep, length, break_last_ra))
                s = {"regs": {"rsp": rsp, "r15": CTX_ADDR}}
                g["c18_pre"].clear()
                got = g["c18_enter"](1, rsp, CTX_ADDR, wk)
                want, pre = _ref_c18_enter(g, 1, s, 100)
                self.assertEqual(got, want, (cap, dep, length, break_last_ra))
                self.assertEqual(g["c18_pre"].get(1), pre, (cap, dep, length, break_last_ra))
                if length >= cap + 1:
                    self.assertTrue(wk["c21_truncated"])
                    self.assertEqual(len(wk["frames"]), cap + 1)
                    if break_last_ra:
                        self.assertIn("return address unreadable", got["chain_stop"])
                    else:
                        self.assertIn(f"deeper than {dep} frames", got["chain_stop"])

    def test_bulk_word_reader_including_over_cap(self):
        mem, rd, rd64, _wr, w64, alloc_heap = _make_mem()
        g = _load_probe(rd, rd64)
        alloc_heap(8)
        addrs = [BASE + 8, BASE + 4096 + 16, BASE + 7 * 4096]
        for i, a in enumerate(addrs):
            w64(a, 0x1234_0000 + i)
        # Normal bulk path.
        br = g["bulk_word_reader"](addrs, g["term_reader"]())
        for a in addrs:
            self.assertEqual(br(a), rd64(a))
        # More than one chunk: every word comes from its own chunk's bytes, none from the fallback.
        chunk = g["_BULK_CHUNK"]
        alloc_heap(2 * chunk // 4096 + 2)
        wide = [BASE + 8, BASE + chunk - 8, BASE + chunk + 24, BASE + 2 * chunk + 40]
        for i, a in enumerate(wide):
            w64(a, 0x5678_0000 + i)

        def no_fallback(addr):
            raise AssertionError("word %#x read apart" % addr)

        br_wide = g["bulk_word_reader"](wide, no_fallback)
        for a in wide:
            self.assertEqual(br_wide(a), rd64(a))
        # Over the 64 MiB span cap: must fall back cleanly without scanning 64+ MiB.
        far = BASE + (65 << 20)
        mem[far >> 12] = bytearray(4096)
        w64(far, 0xCAFE_BABE)
        word = g["term_reader"]()
        br_far = g["bulk_word_reader"]([addrs[0], far], word)
        self.assertIs(br_far, word)
        self.assertEqual(br_far(addrs[0]), rd64(addrs[0]))
        self.assertEqual(br_far(far), 0xCAFE_BABE)

    def test_entry_early_dedup_calls_purge_restores(self):
        purged = []
        mem, rd, rd64, _wr, w64, alloc_heap = _make_mem()
        alloc_heap(2)
        rsp = BASE + 0x100
        ra = 0x401234
        r15 = CTX_ADDR
        w64(rsp, ra)

        class FakeFrame:
            def read_register(self, name):
                return {"rsp": rsp, "r15": r15}[name]

        class FakeGdb:
            class Breakpoint:
                pass

            @staticmethod
            def selected_frame():
                return FakeFrame()

        g = dict(
            gdb=FakeGdb,
            struct=struct,
            rd=rd,
            MASK=MASK,
            counter=[0],
            LIMIT=100,
            SPEC_ROWS=set(),
            pending={ra: [(7, "rt.Yield", r15, rsp + 8, {})]},
            FRAMES=types.SimpleNamespace(purge_restores=lambda s, c: purged.append((s, c))),
            snap=lambda _fr: (_ for _ in ()).throw(AssertionError("snap() must not run on dedup hit")),
        )
        exec(_extract_class("Entry"), g)
        entry = object.__new__(g["Entry"])
        entry.callee = "rt.Yield"
        self.assertFalse(entry._stop())
        self.assertEqual(purged, [(rsp, r15)])
        self.assertEqual(g["counter"], [0])

    def test_u64_oob_guard_and_decode_diagnostics(self):
        import io
        mem, rd_mem, rd64_mem, _wr, w64, alloc_heap = _make_mem()
        alloc_heap(2)

        class FakeMemoryError(Exception):
            pass

        calls = []

        class FakeInf:
            def read_memory(self, addr, n):
                calls.append((addr, n))
                if addr < 0 or n < 0 or addr + n > (1 << 64):
                    raise OverflowError("int too big to convert")
                if addr == 0xDEAD0000:
                    raise OverflowError("int too big to convert")
                raw = rd_mem(addr, n)
                if raw is None:
                    raise FakeMemoryError("unreadable")
                return raw

        err = io.StringIO()
        g = dict(
            gdb=types.SimpleNamespace(MemoryError=FakeMemoryError),
            sys=types.SimpleNamespace(stderr=err),
            os=os,
            re=re,
            struct=struct,
            inf=FakeInf(),
            MAPS_OUT=None,
            DEC_LIMIT=20000,
            HDR={0x00: "tuple"},
            _U64_LIMIT=1 << 64,
            _OOB_SEEN=set(),
            _OOB_CTX=[None],
            _DIRECT_BIFS={0: ("erlang:integer_to_binary", 1)},
        )
        for name in ("_load_direct_bifs", "_bif_diag", "_report_oob", "rd", "rd64", "term_reader", "decode", "_decode_walk"):
            exec(_extract_fn(name), g)

        # Direct rd() guards out-of-range without calling inferior.
        self.assertIsNone(g["rd"](-8, 8))
        self.assertIsNone(g["rd"](0x1000, -1))
        self.assertIsNone(g["rd"](1 << 64, 8))
        self.assertIsNone(g["rd"]((1 << 64) - 4, 8))
        self.assertEqual(calls, [])
        # OverflowError from GDB is caught and returned as None.
        self.assertIsNone(g["rd"](0xDEAD0000, 8))
        self.assertEqual(calls, [(0xDEAD0000, 8)])

        # termfp.term_reader().word() guards out-of-range before calling rd/rd64.
        old = termfp.rd, termfp.rd64
        seen = []
        termfp.rd = lambda a, n: seen.append((a, n))
        termfp.rd64 = lambda a: seen.append((a, 8))
        try:
            tw = termfp.term_reader()
            self.assertIsNone(tw(-8))
            self.assertIsNone(tw(1 << 64))
            self.assertIsNone(tw((1 << 64) - 4))
            self.assertEqual(seen, [])
        finally:
            termfp.rd, termfp.rd64 = old

        # Non-nested -7 (0xFFFFFFFFFFFFFFF9) and -3 (0xFFFFFFFFFFFFFFFD).
        diag = g["_bif_diag"]("thunk.bifDirect", (0 << 20) | 1, "arg2")
        for bad_w in (0xFFFFFFFFFFFFFFF9, 0xFFFFFFFFFFFFFFFD):
            res = g["decode"](bad_w, (1, "arg2"), diag=diag)
            self.assertTrue(res["truncated"])
            # Second call with same inputs is deduplicated.
            res2 = g["decode"](bad_w, (1, "arg2"), diag=diag)
            self.assertTrue(res2["truncated"])
        lines = err.getvalue().splitlines()
        self.assertEqual(len(lines), 3, lines)
        self.assertIn("callee=thunk.bifDirect", lines[0])
        self.assertIn("key=0x1 bif_id=0 bif=erlang:integer_to_binary/1", lines[0])
        self.assertIn("slot=arg2", lines[0])
        self.assertIn("nested=False", lines[0])
        self.assertIn("w=0xfffffffffffffff9", lines[0])
        self.assertIn("addr=0x10000000000000000", lines[0])
        self.assertIn("w=0xfffffffffffffffd", lines[1])
        self.assertIn("addr=0xfffffffffffffffc", lines[1])
        self.assertIn("w=0xfffffffffffffffd", lines[2])
        self.assertIn("addr=0x10000000000000004", lines[2])

        # Nested -7 and -3 inside cons cells.
        err.seek(0)
        err.truncate(0)
        w64(BASE, 0xFFFFFFFFFFFFFFF9)
        w64(BASE + 8, 0xFFFFFFFFFFFFFFFD)
        res_nested = g["decode"](BASE + 1, (2, "arg2"), diag=diag)
        self.assertTrue(res_nested["truncated"])
        self.assertEqual(res_nested["kinds"], [["cons", False]])
        nlines = err.getvalue().splitlines()
        self.assertEqual(len(nlines), 3, nlines)
        for line in nlines:
            self.assertIn("nested=True", line)
            self.assertIn("slot=arg2", line)

        # Normal in-range term emits zero diagnostics.
        err.seek(0)
        err.truncate(0)
        w64(BASE + 16, 0x1F)
        w64(BASE + 24, 0x1B)
        ok_res = g["decode"](BASE + 17, (3, "arg0"), diag=diag)
        self.assertFalse(ok_res["truncated"])
        self.assertEqual(err.getvalue(), "")

        # aprobe.py, xprobe.py, orc/orc.py rd() guards.
        for rel in ("aprobe.py", "xprobe.py", "orc/orc.py"):
            with open(os.path.join(HERE, rel), encoding="utf-8") as f:
                src = f.read()
            m = re.search(r"^def rd\(.*?(?=^\S)", src, re.S | re.M)
            self.assertIsNotNone(m, rel)
            ns = dict(gdb=types.SimpleNamespace(MemoryError=FakeMemoryError), inf=FakeInf())
            exec(m.group(0), ns)
            calls.clear()
            self.assertIsNone(ns["rd"](-1, 8), rel)
            self.assertIsNone(ns["rd"](1 << 64, 8), rel)
            self.assertIsNone(ns["rd"]((1 << 64) - 4, 8), rel)
            self.assertEqual(calls, [], rel)
            self.assertIsNone(ns["rd"](0xDEAD0000, 8), rel)


if __name__ == "__main__":
    unittest.main()
