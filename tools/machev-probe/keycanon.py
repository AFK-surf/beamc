"""C9 / ROW-REPR: map keys as values for `ks.Nodup` (FullRepr.flatMap / .hamtMap). No gdb: probe.py
passes its memory readers, test_map_nodup_check.py a synthetic heap."""

# `ks.Nodup` of FullRepr.flatMap / .hamtMap: a map key as its `FullVal` (Sim/FullRepr.lean), so two
# keys are one value exactly when their strings are equal: integers by value (small or bignum),
# floats by bits, atoms, [], local pids / ports by word, cells and tuples element by element,
# bitstrings by bit size and bits (heap, refc or sub binary alike), an export by M / F / arity,
# references by (node, creation, refWordsVal) as EntityAt names them (two-word id, four-word words,
# resource [lo, hi, 0xFFFFFFFF], external words; `extNode m = m + 1`), external pids / ports by
# (node, creation, id). None (undecided) for a closure, a map, any other header or an unreadable
# word. Iterative, at most `limit` nodes. `word(addr)` reads a 64-bit word, `rd(addr, n)`
# n bytes (None when unreadable): gdb memory in probe.py, a dict in test_map_nodup_check.py.
def key_canon(w, word, rd, limit):
    def rws(ws):
        v = 0
        for x in reversed(ws):
            v = v * 2 ** 32 + x
        return v
    def uint(iw):
        if iw & 0xF == 0xF:
            return iw >> 4
        if iw & 3 == 2 and word(iw - 2) == (1 << 6 | 0x08):
            return word(iw + 6)
        return None
    out, work, n = [], [w], 0
    while work:
        w = work.pop()
        if isinstance(w, str):
            out.append(w); continue
        n += 1
        if n > limit or w is None:
            return None
        t = w & 3
        if t == 3:
            out.append("i%d;" % ((w - (1 << 64) if w >> 63 else w) >> 4) if w & 0xF == 0xF else "w%x;" % w); continue
        if t == 0:
            return None
        p = w - t
        if t == 1:
            out.append("c("); work += [")", word(p + 8), word(p)]; continue
        hw = word(p)
        if hw is None:
            return None
        sub, ar = hw & 0x3F, hw >> 6
        if sub == 0x00:
            out.append("t%d(" % ar); work.append(")")
            work += [word(p + 8 + 8 * i) for i in reversed(range(ar))]
        elif sub in (0x08, 0x0C):
            ls = [word(p + 8 + 8 * i) for i in range(ar)]
            if any(x is None for x in ls):
                return None
            v = sum(x << (64 * i) for i, x in enumerate(ls))
            out.append("i%d;" % (-v if sub == 0x0C else v))
        elif sub == 0x18:
            f = word(p + 8)
            if f is None:
                return None
            out.append("f%x;" % f)
        elif sub in (0x24, 0x20, 0x28):
            # bitstring: (bit size, bits), `binary.rs` `parts` over a sub-binary chain
            size, off = None, 0
            while sub == 0x28:
                sz, ow, orig = word(p + 8), word(p + 16), word(p + 24)
                if sz is None or ow is None or orig is None or ow >> 62 & 1 or orig & 3 != 2:
                    return None
                size = sz if size is None else size
                off += ow; p = orig - 2
                hw = word(p)
                if hw is None:
                    return None
                sub = hw & 0x3F
            if sub == 0x24:
                bits, base = word(p + 8), p + 16
            elif sub == 0x20:
                nb, rc = word(p + 8), word(p + 16)
                base = word(rc + 32) if rc is not None else None
                bits = nb * 8 if nb is not None else None
            else:
                return None
            if bits is None or base is None:
                return None
            size = bits if size is None else size
            nbytes = (off % 8 + size + 7) // 8
            raw = rd(base + off // 8, nbytes) if nbytes else b""
            if raw is None:
                return None
            v = int.from_bytes(raw, "big") >> (nbytes * 8 - off % 8 - size) if nbytes else 0
            out.append("b%d:%x;" % (size, v & ((1 << size) - 1)))
        elif sub == 0x1C:
            m, f, a = word(p + 8), word(p + 16), word(p + 24)
            if m is None or f is None or a is None:
                return None
            out.append("e%x:%x:%x;" % (m, f, a))
        elif sub == 0x10 and ar == 2:
            i = word(p + 8)
            if i is None:
                return None
            out.append("r0:0:%d;" % i)
        elif sub == 0x10 and ar == 4:
            w01, w23, w4n = word(p + 8), word(p + 24), word(p + 32)
            if w01 is None or w23 is None or w4n is None or not 1 <= w4n >> 32 <= 5:
                return None
            ws = [w01 & 0xFFFFFFFF, w01 >> 32, w23 & 0xFFFFFFFF, w23 >> 32, w4n & 0xFFFFFFFF][:w4n >> 32]
            out.append("r0:0:%d;" % rws(ws))
        elif sub == 0x04 and ar == 2:
            oh = word(p + 8)
            rid = word(oh + 40) if oh is not None else None
            if rid is None:
                return None
            out.append("r0:0:%d;" % rws([rid & 0xFFFFFFFF, rid >> 32, 0xFFFFFFFF]))
        elif sub == 0x3C and 3 <= ar <= 7:
            ws = [word(p + 8 + 8 * i) for i in range(ar)]
            if any(x is None for x in ws) or ws[0] & 0x3F != 0x0B or any(x & 0xF != 0xF for x in ws[1:]):
                return None
            out.append("r%d:%d:%d;" % ((ws[0] >> 6) + 1, ws[1] >> 4, rws([x >> 4 for x in ws[2:]])))
        elif sub in (0x34, 0x38) and ar == 3:
            m, iw, c = word(p + 8), word(p + 16), word(p + 24)
            i = uint(iw) if iw is not None else None
            if m is None or i is None or c is None or m & 0x3F != 0x0B or c & 0xF != 0xF:
                return None
            out.append("%s%d:%d:%d;" % ("p" if sub == 0x34 else "o", (m >> 6) + 1, c >> 4, i))
        else:
            return None
    return "".join(out)


def keys_nodup(keys, word, rd, limit):
    """True: the keys are pairwise different values; False: two are one value; None: a key's value
    is not named (undecided)."""
    ck = [key_canon(k, word, rd, limit) for k in keys]
    if any(c is None for c in ck):
        return None
    return len(ck) == len(set(ck))
