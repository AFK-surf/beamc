"""The value of a term as a hash, independent of where it lives: one copy for probe.py (x86-64) and aprobe.py
(AArch64). No gdb: the probe sets `rd`, `rd64` (memory, None where it is not readable) and DEC_LIMIT (nodes)."""
import hashlib, struct

rd = rd64 = None
DEC_LIMIT = 20000

# What a term holds, letters after the 16 digits of its hash: a map, a closure, an export fun, a native record, an
# off-heap binary (its bytes are compared), a two-word reference, any other identity with a header (a reference of four
# words, a resource, a pid, port or reference of another node); `~` where something is known by its kind and size only.
KINDS = {"r": "two-word reference", "m": "map", "f": "closure", "p": "export fun", "n": "native record", "o": "off-heap binary", "x": "other identity"}
# An off-heap binary of more bytes is compared by its size and address, `~`.
_FP_PAYLOAD_MAX = 1 << 24
# For the negative control: where the last walk found content of each kind that can be another, None when not asked.
_FP_AT = [None]

# C10 (R-GC-CSR): the value of a term, independent of where it lives: immediates by word,
# binaries by size and bytes, cells and other boxes by their contents (iterative, bounded by
# DEC_LIMIT nodes; None when truncated or unreadable). Compared before and after a collection.
_IMM_FP_CACHE = {}
_IMM_BYTES_CACHE = {}
_FP_CACHE_CAP = 65536
_FP_MISS = object()
_BULK_CHUNK = 1 << 20
# Byte-verified cross-stop cache for large terms (only entries >= 512 nodes, <= 8 MiB each,
# <= 16 MiB / 64 entries total). Every hit verifies every touched byte against live inferior memory.
_FP_SPAN_CACHE = {}
_FP_SPAN_BYTES = [0]
_FP_SPAN_MAX_ENTRIES = 64
_FP_SPAN_MAX_ENTRY_BYTES = 8 << 20
_FP_SPAN_MAX_TOTAL_BYTES = 16 << 20
_FP_SPAN_MIN_NODES = 512

def term_reader():
    """Read nearby heap words together, only for one traversal while the inferior is stopped."""
    pages = {}
    u64 = struct.unpack_from

    def word(addr):
        base = addr & ~4095
        if base not in pages:
            pages[base] = rd(base, 4096)
        page = pages[base]
        # A block may straddle an unreadable region even when the word is readable.
        if page is None or addr - base > 4096 - 8:
            return rd64(addr)
        return u64("<Q", page, addr - base)[0]

    word.pages = pages
    word.stop_spans = {}
    return word

def _fp_coalesce_pages(touched):
    bases = sorted(touched)
    spans = []
    total = 0
    i = 0
    nb = len(bases)
    while i < nb:
        lo = bases[i]
        parts = [touched[lo]]
        end = lo + 4096
        i += 1
        while i < nb and bases[i] == end:
            parts.append(touched[bases[i]])
            end += 4096
            i += 1
        blob = parts[0] if len(parts) == 1 else b"".join(parts)
        total += len(blob)
        if total > _FP_SPAN_MAX_ENTRY_BYTES:
            return None, total
        spans.append((lo, blob))
    return spans, total

def _fp_span_store(w0, res, touched, raws):
    spans, total = _fp_coalesce_pages(touched)
    if spans is None:
        return
    # Keep only raw reads not already covered by a verified 4 KiB page.
    extra = []
    for a, raw in raws:
        pb = a & ~4095
        if pb in touched and a + len(raw) <= pb + 4096:
            continue
        total += len(raw)
        if total > _FP_SPAN_MAX_ENTRY_BYTES:
            return
        extra.append((a, raw))
    old = _FP_SPAN_CACHE.pop(w0, None)
    if old is not None:
        _FP_SPAN_BYTES[0] -= old[3]
    while _FP_SPAN_CACHE and (
        len(_FP_SPAN_CACHE) >= _FP_SPAN_MAX_ENTRIES
        or _FP_SPAN_BYTES[0] + total > _FP_SPAN_MAX_TOTAL_BYTES
    ):
        ev = _FP_SPAN_CACHE.pop(next(iter(_FP_SPAN_CACHE)))
        _FP_SPAN_BYTES[0] -= ev[3]
    _FP_SPAN_CACHE[w0] = (res, spans, extra, total)
    _FP_SPAN_BYTES[0] += total

def _fp_span_verify(w0, stop_spans=None):
    ent = _FP_SPAN_CACHE.get(w0)
    if ent is None:
        return None
    res, spans, extra, _total = ent
    for lo, saved in spans:
        n = len(saved)
        if stop_spans is not None:
            key = (lo, n)
            cur = stop_spans.get(key)
            if cur is None:
                cur = rd(lo, n)
                stop_spans[key] = cur if cur is not None else False
            elif cur is False:
                cur = None
        else:
            cur = rd(lo, n)
        if cur != saved:
            _FP_SPAN_CACHE.pop(w0, None)
            _FP_SPAN_BYTES[0] -= ent[3]
            return None
    for a, saved in extra:
        if rd(a, len(saved)) != saved:
            _FP_SPAN_CACHE.pop(w0, None)
            _FP_SPAN_BYTES[0] -= ent[3]
            return None
    # Refresh insertion order (LRU).
    _FP_SPAN_CACHE[w0] = _FP_SPAN_CACHE.pop(w0)
    return res

def bulk_word_reader(addrs, fallback_word):
    """Read 8-byte words across `addrs` via 1 MiB span reads while the inferior is stopped."""
    if not addrs:
        return fallback_word
    lo = min(addrs)
    hi = max(addrs) + 8
    if hi - lo <= 4096 or hi - lo > (64 << 20):
        return fallback_word
    chunks = []
    pos = lo
    while pos < hi:
        n = min(_BULK_CHUNK, hi - pos)
        chunks.append((pos, pos + n, rd(pos, n)))
        pos += n
    u64 = struct.unpack_from
    if len(chunks) == 1:
        c_lo, c_hi, buf = chunks[0]
        if buf is None:
            return fallback_word
        def word1(addr):
            if c_lo <= addr and addr + 8 <= c_hi:
                return u64("<Q", buf, addr - c_lo)[0]
            return fallback_word(addr)
        return word1
    n_chunks = len(chunks)
    def wordN(addr):
        idx = (addr - lo) // _BULK_CHUNK
        if 0 <= idx < n_chunks:
            c_lo, c_hi, buf = chunks[idx]
            if buf is not None and c_lo <= addr and addr + 8 <= c_hi:
                return u64("<Q", buf, addr - c_lo)[0]
        return fallback_word(addr)
    return wordN

def fingerprint(w, word=None, fp_cache=None):
    t0 = w & 3
    if t0 == 3 or t0 == 0:
        cached = _IMM_FP_CACHE.get(w)
        if cached is not None:
            return cached
        ib = _IMM_BYTES_CACHE.get(w)
        if ib is None:
            ib = b"I%x;" % w
            if len(_IMM_BYTES_CACHE) < _FP_CACHE_CAP:
                _IMM_BYTES_CACHE[w] = ib
        res = hashlib.sha256(ib).hexdigest()[:16]
        if len(_IMM_FP_CACHE) < _FP_CACHE_CAP:
            _IMM_FP_CACHE[w] = res
        return res
    if fp_cache is not None:
        cached = fp_cache.get(w)
        if cached is not None:
            return None if cached is _FP_MISS else cached
    w0 = w
    if word is None:
        word = term_reader()
    pages = getattr(word, "pages", None)
    stop_spans = getattr(word, "stop_spans", None)
    if pages is not None:
        hit = _fp_span_verify(w0, stop_spans)
        if hit is not None:
            if fp_cache is not None and len(fp_cache) < _FP_CACHE_CAP:
                fp_cache[w0] = hit
            return hit
    h, work, n, kinds, at = hashlib.sha256(), [w], 0, set(), _FP_AT[0]
    buf = []
    append = buf.append
    update = h.update
    pop = work.pop
    w_append = work.append
    imm_bytes = _IMM_BYTES_CACHE
    u64 = struct.unpack_from
    track = pages is not None
    touched = {} if track else None
    raws = [] if track else None
    cacheable = track
    last_pb = -1
    last_pg = None
    def rword(addr):
        nonlocal last_pb, last_pg, cacheable
        if track:
            apb = addr & ~4095
            aoff = addr - apb
            if aoff <= 4088:
                if apb != last_pb:
                    pg = pages.get(apb)
                    if pg is None and apb not in pages:
                        pg = rd(apb, 4096)
                        pages[apb] = pg
                    last_pb = apb
                    last_pg = pg
                    if pg is None:
                        cacheable = False
                    elif cacheable:
                        touched[apb] = pg
                if last_pg is not None:
                    return u64("<Q", last_pg, aoff)[0]
            cacheable = False
        return word(addr)
    def fail():
        if fp_cache is not None and len(fp_cache) < _FP_CACHE_CAP:
            fp_cache[w0] = _FP_MISS
        return None
    while work:
        w = pop()
        n += 1
        if n > DEC_LIMIT:
            return fail()
        t = w & 3
        if t == 1:
            p = w - 1
            while True:
                if track:
                    pb = p & ~4095
                    off = p - pb
                    if off <= 4080:
                        if pb != last_pb:
                            pg = pages.get(pb)
                            if pg is None and pb not in pages:
                                pg = rd(pb, 4096)
                                pages[pb] = pg
                            last_pb = pb
                            last_pg = pg
                            if pg is None:
                                cacheable = False
                            elif cacheable:
                                touched[pb] = pg
                        if last_pg is not None:
                            hd, tl = u64("<QQ", last_pg, off)
                        else:
                            hd, tl = word(p), word(p + 8)
                            cacheable = False
                    else:
                        hd, tl = word(p), word(p + 8)
                        cacheable = False
                else:
                    hd, tl = word(p), word(p + 8)
                if hd is None or tl is None:
                    return fail()
                append(b"C")
                ht = hd & 3
                if ht == 3 or ht == 0:
                    ib = imm_bytes.get(hd)
                    if ib is None:
                        ib = b"I%x;" % hd
                        if len(imm_bytes) < _FP_CACHE_CAP:
                            imm_bytes[hd] = ib
                    append(ib)
                    n += 1
                    if n > DEC_LIMIT:
                        return fail()
                    if len(buf) >= 4096:
                        update(b"".join(buf)); buf.clear()
                    if (tl & 3) == 1:
                        n += 1
                        if n > DEC_LIMIT:
                            return fail()
                        p = tl - 1
                        continue
                    w_append(tl)
                    break
                w_append(tl)
                w_append(hd)
                if len(buf) >= 4096:
                    update(b"".join(buf)); buf.clear()
                break
            continue
        if t == 3 or t == 0:
            ib = imm_bytes.get(w)
            if ib is None:
                ib = b"I%x;" % w
                if len(imm_bytes) < _FP_CACHE_CAP:
                    imm_bytes[w] = ib
            append(ib)
            if len(buf) >= 4096:
                update(b"".join(buf)); buf.clear()
            continue
        p = w - t
        if track:
            pb = p & ~4095
            off = p - pb
            if off <= 4088:
                if pb != last_pb:
                    pg = pages.get(pb)
                    if pg is None and pb not in pages:
                        pg = rd(pb, 4096)
                        pages[pb] = pg
                    last_pb = pb
                    last_pg = pg
                    if pg is None:
                        cacheable = False
                    elif cacheable:
                        touched[pb] = pg
                hw = u64("<Q", last_pg, off)[0] if last_pg is not None else word(p)
                if last_pg is None:
                    cacheable = False
            else:
                hw = word(p)
                cacheable = False
        else:
            hw = word(p)
        if hw is None:
            return fail()
        sub, ar = hw & 0x3F, hw >> 6
        if sub == 0x00:
            # Every queued term and each tuple element costs at least one node.
            # Beyond the limit the traversal can only return None.
            if n + len(work) + ar > DEC_LIMIT:
                return fail()
            append(b"T%d" % ar)
            es = [rword(p + 8 + 8 * i) for i in range(ar)]
            if any(e is None for e in es):
                return fail()
            work += reversed(es)
        elif sub == 0x24:  # heap binary: bit size, then the data words
            bits = rword(p + 8)
            if bits is None:
                return fail()
            data = rd(p + 16, (bits + 7) // 8) if bits else b""
            if data is None:
                return fail()
            if cacheable and bits:
                raws.append((p + 16, data))
            append(b"B%d:" % bits + data)
        elif sub == 0x20:  # refc binary: byte size, the RcBinary's address (the same object), the bytes
            sz, rc = rword(p + 8), rword(p + 16)
            if sz is None or rc is None:
                return fail()
            append(b"R%d:%x:" % (sz, rc))
            if sz > _FP_PAYLOAD_MAX:
                kinds.add("~")
            else:
                start = rword(rc + 32)
                data = None if start is None else rd(start, sz) if sz else b""
                if data is None:
                    return fail()
                if cacheable and sz:
                    raws.append((start, data))
                append(data)
                kinds.add("o")
                if at is not None and sz:
                    at.setdefault("o", start)
        elif sub == 0x28:  # sub-binary: size, offset, original
            sz, off, orig = rword(p + 8), rword(p + 16), rword(p + 24)
            if orig is None:
                return fail()
            append(b"S%d:%d" % (sz or 0, off or 0)); w_append(orig)
        elif sub == 0x10 and ar == 2:
            # a local reference in the runtime's two-word layout `[hdr(HDR_REF, 2)][id][owner]`
            # (`heap.rs` `make_ref`): raw words, no pointers (U-RT-REF-PORT, the collection half);
            # marked `r` so check.py can count the refs a collection moved and compared strongly
            ws = rd(p, 24)
            if ws is None:
                return fail()
            if cacheable:
                raws.append((p, ws))
            append(b"F" + ws); kinds.add("r")
            if at is not None:
                at.setdefault("r", p + 8)
        elif sub in (0x2C, 0x14, 0x1C, 0x30, 0x34, 0x38, 0x3C):
            # map (flat, HAMT node), closure, export fun, native record, pid / port / reference of another node: terms
            # (`heap.rs` boxed_child_words), but for the first word of a map (its kind and size) and of a closure (its
            # FunEntry), compared as it is
            if n + len(work) + ar > DEC_LIMIT:
                return fail()
            es = [rword(p + 8 + 8 * i) for i in range(ar)]
            if any(e is None for e in es):
                return fail()
            append(b"K%x:%d:" % (sub, ar))
            kind = {0x2C: "m", 0x14: "f", 0x1C: "p", 0x30: "n"}.get(sub, "x")
            kinds.add(kind)
            raw = 1 if sub in (0x2C, 0x14) and ar else 0
            if raw:
                append(b"%x;" % es[0])
            if at is not None:
                # the last immediate: of a flat map a value, of a closure what it captured
                for i in range(ar - 1, raw - 1, -1):
                    if es[i] & 3 == 3 and es[i] != 0x1B:
                        at.setdefault(kind, p + 8 + 8 * i)
                        break
            work += reversed(es[raw:])
        elif sub in (0x18, 0x08, 0x0C, 0x10, 0x04):
            # float, bignum, a reference of four words, a resource (its object's address): raw words, no pointers
            # into the heap
            ws = rd(p, 8 * (1 + ar)) if 8 * ar <= _FP_PAYLOAD_MAX else None
            if ws is None:
                return fail()
            if cacheable:
                raws.append((p, ws))
            append(b"X" + ws)
            if sub in (0x10, 0x04):
                kinds.add("x")
                if at is not None:
                    at.setdefault("x", p + 8)
        else:
            # a header this decoder does not know: only the kind and size are compared (marked: such a
            # term is checked weakly)
            append(b"O%x:%d" % (sub, ar)); kinds.add("~")
        if len(buf) >= 4096:
            update(b"".join(buf)); buf.clear()
    if buf:
        update(b"".join(buf))
    res = h.hexdigest()[:16] + "".join(sorted(kinds))
    if fp_cache is not None and len(fp_cache) < _FP_CACHE_CAP:
        fp_cache[w0] = res
    if cacheable and n >= _FP_SPAN_MIN_NODES and touched:
        _fp_span_store(w0, res, touched, raws)
    return res


def altered(w, kind):
    """The negative control: the fingerprint `w` would have were one bit of the content of a `kind` in it another (an
    immediate of a map, a closure, a record or an export; a byte of a binary; the id of a reference). The memory is
    not touched, only what is read of it. None when `w` holds no such content."""
    global rd, rd64
    kept, reads = (dict(_FP_SPAN_CACHE), _FP_SPAN_BYTES[0]), (rd, rd64)

    def read(addr, n):
        raw = reads[0](addr, n)
        if raw is None or not addr <= at < addr + n:
            return raw
        return raw[:at - addr] + bytes([raw[at - addr] ^ 0x40]) + raw[at - addr + 1:]

    def read64(addr):
        raw = read(addr, 8)
        return None if raw is None else struct.unpack("<Q", raw)[0]

    try:
        _FP_SPAN_CACHE.clear()  # a hit walks nothing
        _FP_AT[0] = {}
        fingerprint(w)
        at, _FP_AT[0] = _FP_AT[0].get(kind), None
        if at is None:
            return None
        _FP_SPAN_CACHE.clear()
        rd, rd64 = read, read64
        return fingerprint(w)
    finally:
        rd, rd64 = reads
        _FP_AT[0] = None
        _FP_SPAN_CACHE.clear()
        _FP_SPAN_CACHE.update(kept[0])
        _FP_SPAN_BYTES[0] = kept[1]


MATCH_CTX_FLAG = 1 << 62  # term_layout::MATCH_CTX_FLAG in SUB_BIN_OFFSET (word 2, p+16)


def match_ctx_orig_fp(w, word, cache=None):
    """Fingerprint a match_ctx's immutable parts (HDR_SUB_BIN 0x28, MATCH_CTX_FLAG, and orig term),
    ignoring only SUB_BIN_SIZE (p+8) and the low 62 position bits of SUB_BIN_OFFSET (p+16).
    Returns None unless `w` is a boxed HDR_SUB_BIN with MATCH_CTX_FLAG set and readable orig."""
    if w is None or (w & 3) != 2:
        return None
    p = w - 2
    hw = word(p)
    if hw is None or (hw & 0x3F) != 0x28:
        return None
    off = word(p + 16)
    if off is None or not (off & MATCH_CTX_FLAG):
        return None
    orig = word(p + 24)
    if orig is None:
        return None
    ofp = fingerprint(orig, word, cache)
    if ofp is None:
        return None
    return "mc:" + ofp
