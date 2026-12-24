"""The value of a term as a hash, independent of where it lives: one copy for probe.py (x86-64) and aprobe.py
(AArch64). No gdb: the probe sets `rd`, `rd64` (memory, None where it is not readable) and DEC_LIMIT (nodes)."""
import hashlib, struct

rd = rd64 = None
DEC_LIMIT = 20000

# C10 (R-GC-CSR): the value of a term, independent of where it lives: immediates by word,
# binaries by bit size and bytes, cells and other boxes by their contents (iterative, bounded by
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
    h, work, n, opaque, ref = hashlib.sha256(), [w], 0, [False], [False]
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
        elif sub == 0x20:  # refc binary: byte size, RcBinary address (payload not read: same object)
            sz, rc = rword(p + 8), rword(p + 16)
            append(b"R%d:%x" % (sz or 0, rc or 0))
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
            append(b"F" + ws); ref[0] = True
        elif sub in (0x18, 0x08, 0x0C):  # float, bignum: raw words, no pointers
            ws = rd(p, 8 * (1 + min(ar, 64)))
            if ws is None:
                return fail()
            if cacheable:
                raws.append((p, ws))
            append(b"X" + ws)
        else:
            # maps, funs, exports, other refs, resources, records, external ids: their payload holds
            # pointers whose layout this decoder does not know, so only the kind and size are
            # compared (marked: such a term is checked weakly)
            append(b"O%x:%d" % (sub, ar)); opaque[0] = True
        if len(buf) >= 4096:
            update(b"".join(buf)); buf.clear()
    if buf:
        update(b"".join(buf))
    res = h.hexdigest()[:16] + ("r" if ref[0] else "") + ("~" if opaque[0] else "")
    if fp_cache is not None and len(fp_cache) < _FP_CACHE_CAP:
        fp_cache[w0] = res
    if cacheable and n >= _FP_SPAN_MIN_NODES and touched:
        _fp_span_store(w0, res, touched, raws)
    return res
