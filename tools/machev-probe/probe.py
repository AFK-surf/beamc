"""gdb -q -batch -x probe.py --args <exe built with --keep-symbols>   (env PROBE_OUT, PROBE_ERR)
External probe: breakpoints at the entries of the five MachEv rows and at each return address;
one JSON line per call with the registers, ProcessCtx words and stack top before and after."""
import collections, gdb, json, os, re, struct, traceback, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import keycanon  # noqa: E402  (map keys as values, `ks.Nodup`; no gdb, unit-tested)
from statics import static_at  # noqa: E402  (beamrt's statics)
import cmpval  # noqa: E402  (C29: BifCmp operands as values, compareTerm / exactEq; no gdb, unit-tested)
# C15 decodes bignums up to the 65535-limb limit (~1.26M decimal digits)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
ERR = open(os.environ.get('PROBE_ERR', 'probe.err'), 'w')
OUT = open(os.environ.get("PROBE_OUT", "events.jsonl"), "w")
SYMS = {
    "beamrt_yield": "rt.Yield",
    "beamrt_yield_thunk": "rt.Yield",
    "beamrt_raise": "rt.Raise",
    "beamrt_raise_thunk": "rt.Raise",
    "beamrt_call_bif_direct": "thunk.bifDirect",
    "beamrt_apply_mfa_packed_thunk": "thunk.applyMfaPacked",
    "beamrt_grow_stack_thunk": "grow",
    # C15: the Spec rows (`RtKind.specValue`, `MachEv.specFnOf`), the slow paths of Term + - *
    "beamrt_bif_add": "rt.BifAdd",
    "beamrt_bif_sub": "rt.BifSub",
    "beamrt_bif_mul": "rt.BifMul",
    # R-RT-GcAlloc (`MachEv.abiTable`, collects since #1603), the collection on a failed heap
    # check: C1-C5 / C8 / C10 / C18 like the other collecting rows
    "beamrt_gc_alloc_thunk": "rt.GcAlloc",
    # C16 / C17 (U-RT-FUN-ROWS): RowSem.makeFun / applyFun (#1631)
    "beamrt_make_fun_thunk": "rt.MakeFun",
    "beamrt_apply_fun_thunk": "rt.ApplyFun",
    # C26 (U-RT-APPLYMFA-TERMS (2)): CallRt ApplyMfa, the dynamic M:F(Args) of CallApply /
    # TailCallApply (`beamrt_apply_mfa_thunk(ctx, M, F, Arity)`). ApplyMfaPacked and an ApplyFun of
    # an export fun tail-jump into it: `Entry._stop` drops that second entry of the same call
    # (for non-SPEC_ROWS, right before `snap()` after `purge_restores(rsp, r15)`; and as a fallback
    # before `pending.setdefault`, "same call reached a second entry symbol": a pending call of the
    # same ctx whose return slot is this one, any row), so an rt.ApplyMfa event is a compiled call
    # of the thunk.
    "beamrt_apply_mfa_thunk": "rt.ApplyMfa",
    # B1 (RT-BLOCKING-THUNK): CallRt RecvWait (`beamrt_recv_wait_thunk` -> the blocking_thunk!
    # `beamrt_recv_wait`, which re-runs `recv_wait_impl` after each BLOCK, the process switched out)
    "beamrt_recv_wait_thunk": "rt.RecvWait",
    # C34 (U-RT-CALLS, `RowSem.recvPeek` / `recvNext` / `recvRemove`)
    "beamrt_recv_peek_thunk": "rt.RecvPeek",
    "beamrt_recv_next_thunk": "rt.RecvNext",
    "beamrt_recv_remove_thunk": "rt.RecvRemove",
    # RowSat's machine clauses only (C1 / C2 / C4 / C5 and the memory clauses): RowSem.send itself is U-RT-CALLS'
    "beamrt_send_thunk": "rt.Send",
}
RECV_ROWS = {"rt.RecvPeek", "rt.RecvNext", "rt.RecvRemove", "rt.RecvWait"}
# C28 (R-RT-NC-VIEW): the checker's non-collecting barriers (`B_BIFCMP`, certcheck_mach.rs), rows
# rows.json does not carry: C28 / C20 / C22 / C24 only (nc_rows.py, one list with check.py)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nc_rows import NC_BARRIERS as _NCB  # noqa: E402
SYMS.update({sym: callee for callee, sym in _NCB.values()})
NC_STAR = {callee for callee, _ in _NCB.values()}
REGS_BY_NO = {0: "rax", 1: "rcx", 2: "rdx", 3: "rbx", 4: "rsp", 5: "rbp", 6: "rsi", 7: "rdi", 8: "r8", 9: "r9", 10: "r10", 11: "r11", 12: "r12", 13: "r13", 14: "r14", 15: "r15"}
REGS = ["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15","rip"]
CTX_BYTES = 0x68 + 8 * 16
# C22 (XEXTRA-PIN-PROBE): ProcessCtx.x_extra, the word after the x registers (abi.rs
# CTX_OFF_X_EXTRA = 0x68 + CTX_X_REG_COUNT * 8), and its buffer of CTX_X_EXTRA_COUNT words
CTX_OFF_X_EXTRA = CTX_BYTES
X_EXTRA_COUNT = 240

def xextra_state(ctx):
    """The x_extra pin and a digest of its 240-word buffer, with the Process's stack_lo (layout.py)."""
    import hashlib
    xe = rd64(ctx + CTX_OFF_X_EXTRA)
    lo = rd64(ctx + LAYOUT["stack_lo"]) if LAYOUT is not None and "stack_lo" in LAYOUT else None
    buf = rd(xe, 8 * X_EXTRA_COUNT) if xe else None
    return {"x_extra": xe, "stack_lo": lo, "buf": hashlib.sha1(buf).hexdigest() if buf is not None else None}
# C25 (U-APPLY-MFA-XEXTRA): an ApplyMfaPacked call of packed arity past x15. RowSem.applyMfa
# (MachEv.lean `applyMfa`) reads argument j through `xWord` (j >= xRegs: `x_extra[j - 16]`) and the
# row roots `x_extra[0..arity-16)` (liveX = arity) and writes no buffer word (bufWrites false).
# The probe keeps the 240 buffer words, the terms of x0..arity-1 and a fingerprint of each rooted
# buffer word, at the call and at its return.
def xx_state(ctx_addr, arity, ctx_hex, word=None, fp_cache=None):
    xe = rd64(ctx_addr + CTX_OFF_X_EXTRA)
    raw = rd(xe, 8 * X_EXTRA_COUNT) if xe else None
    words = list(struct.unpack("<%dQ" % X_EXTRA_COUNT, raw)) if raw is not None else None
    n = max(0, min(arity, CTX_X_MAX_ARGS) - 16)
    fps = None if words is None else [fingerprint(w, word, fp_cache) if (w & 3) in (1, 2) else None for w in words[:n]]
    return {"arity": arity, "x_extra": xe, "words": words, "fp": fps,
            "x": x_values(ctx_hex, min(arity, CTX_X_MAX_ARGS), ctx_addr)}
_ROWS = json.load(open(os.environ.get("PROBE_ROWS", os.path.join(os.path.dirname(os.path.abspath(__file__)), "rows.json"))))
CTXOFF = _ROWS["abi"]["ctxOff"]
STACK_BYTES = int(os.environ.get("PROBE_STACK", "512"))
MASK = (1 << 64) - 1
inf = None
pending = {}
counter = [0]
symcache = {}
LIMIT = int(os.environ.get("PROBE_LIMIT", "200000"))

def rd(addr, n):
    try:
        return bytes(inf.read_memory(addr, n))
    except gdb.MemoryError:
        return None

def snap(fr=None):
    if fr is None:
        fr = gdb.selected_frame()
    r = {k: int(fr.read_register(k)) & MASK for k in REGS}
    ctx = rd(r["r15"], CTX_BYTES)
    stk = rd(r["rsp"], STACK_BYTES)
    out = {"regs": r, "ctx": ctx.hex() if ctx else None, "stack": stk.hex() if stk else None}
    # the process's pending exit at every runtime entry and return (check.py's exit clause)
    if LAYOUT is not None and "pending_exit" in LAYOUT:
        pb = rd(r["r15"] + LAYOUT["pending_exit"], LAYOUT["pending_exit_bytes"])
        out["pe"] = pb.hex() if pb else None
        if "id" in LAYOUT:
            out["pid"] = rd64(r["r15"] + LAYOUT["id"])
            # F1 (R-RT-FETCH-LOCAL): fetch_signals calls on this process so far (C12Fetch counts)
            out["fetches"] = c12_fetches.get(out["pid"], 0)
    # C33 (RowSat's stackTop / stackLo): the process's stack reservation at every entry and return,
    # and the SP its thunk saved
    if LAYOUT is not None and "stack_hi" in LAYOUT:
        out["stk"] = [rd64(r["r15"] + LAYOUT["stack_lo"]), rd64(r["r15"] + LAYOUT["stack_hi"]), rd64(r["r15"] + CTXOFF["savedSp"])]
    return out

def where(pc):
    if pc not in symcache:
        try:
            s = gdb.execute("info symbol %d" % pc, to_string=True).strip()
        except gdb.error:
            s = "?"
        symcache[pc] = s
    return symcache[pc]


# C9: the term a result word stands for, decoded from the live heap at the return (gdb memory
# reads), as the kinds of its nodes: each node one (kind, under_a_cell) pair. Kinds follow the
# tagged-term layout of beamc_core::abi / proofs Spec/Value.lean (TAG_PRIMARY_* in the low 2
# bits; immediates small 0xF/4, atom 0x0B/6, nil 0x1B, pid 0x03/6, port 0x07/6; headers makeHeader(subtag,
# arity) = arity << 6 | subtag). check.py decides FullRepr on them with the constructor lists
# RowExport.lean exports; kinds no constructor covers (map, fun, other headers, other
# immediates) are their own names.
DEC_LIMIT = int(os.environ.get("PROBE_DECODE_LIMIT", "20000"))
HDR = {0x00: "tuple", 0x04: "resourcebin", 0x08: "bignum", 0x0C: "bignum", 0x10: "ref", 0x14: "fun",
       0x18: "float", 0x1C: "export", 0x20: "refcbin", 0x24: "heapbin", 0x28: "subbin", 0x2C: "map",
       0x30: "nativerecord", 0x34: "extpid", 0x38: "extport", 0x3C: "extref"}  # abi.rs HDR_*

def rd64(a):
    b = rd(a, 8)
    return None if b is None else struct.unpack("<Q", b)[0]

# C32 (U-RT-MAP, `MapWF`): the words of every map argument and result, for beamrt's own functions to
# judge (mapwf.py, crates/beamrt/examples/map_wf.rs): each decoded term with a map node, its memory
# as the decoder read it (keys in full, `keycanon`) and the map words. PROBE_MAPS names the file.
MAPS_OUT = open(os.environ["PROBE_MAPS"], "w") if os.environ.get("PROBE_MAPS") else None

def maps_note(label, maps, words, blobs, undecided):
    mem = {}
    for a in words:
        b = rd(a, 8)
        if b is not None:
            mem[a] = b
    runs = []
    for a in sorted(mem):
        if runs and runs[-1][0] + len(runs[-1][1]) == a:
            runs[-1][1] += mem[a]
        elif not runs or a >= runs[-1][0] + len(runs[-1][1]):
            runs.append([a, bytearray(mem[a])])
    for a, n in blobs:
        b = rd(a, n)
        if b is not None:
            runs.append([a, b])
    lits = [LIT[0][k] for k in sorted(LIT[0])] if LIT[0] else None
    MAPS_OUT.write(json.dumps({"id": label[0], "side": label[1], "maps": maps, "undecided": undecided, "lits": lits,
                               "mem": [[a, bytes(b).hex()] for a, b in runs]}) + "\n")

def decode(w, label=None):
    """Kinds of the nodes of the term `w` stands for: {"kinds": [[kind, nested], ...] (deduplicated),
    "truncated": more than DEC_LIMIT nodes or an unreadable word}."""
    plain_word = term_reader()
    word, rdk = plain_word, rd
    kinds, work, n, trunc, exports = set(), [(w, False)], 0, False, set()
    maps, words, blobs = [], set(), []
    if MAPS_OUT is not None and label is not None:
        # every word and byte range the decoder reads
        def word(a, plain=word):
            words.add(a)
            return plain(a)
        def rdk(a, k):
            blobs.append((a, k))
            return rd(a, k)
    while work:
        w, nested = work.pop()
        n += 1
        if n > DEC_LIMIT:
            trunc = True; break
        t = w & 3
        if t == 3:
            k = ("small" if w & 0xF == 0xF else "nil" if w == 0x1B else
                 "atom" if w & 0x3F == 0x0B else "pid" if w & 0x3F == 0x03 else
                 "port" if w & 0x3F == 0x07 else "immediate?")
            kinds.add((k, nested)); continue
        if t == 0:
            kinds.add(("header-word", nested)); continue
        p = w - t
        if t == 1:
            hd, tl = word(p), word(p + 8)
            if hd is None or tl is None:
                trunc = True; continue
            kinds.add(("cons", nested)); work += [(hd, True), (tl, True)]; continue
        hw = word(p)
        if hw is None:
            trunc = True; continue
        k = HDR.get(hw & 0x3F, "header?%#x" % (hw & 0x3F))
        if k == "tuple":
            kinds.add(("tuple", nested))
            # Each queued child costs at least one node. C9 treats a truncated
            # traversal as undecided regardless of its partial set of kinds.
            if n + len(work) + (hw >> 6) > DEC_LIMIT:
                trunc = True; break
            for i in range(hw >> 6):
                e = word(p + 8 + 8 * i)
                if e is None:
                    trunc = True; break
                work.append((e, True))
        elif k == "fun":
            # FullRepr.closure: the descriptor's code word non-zero, its module word an atom, the
            # captures FullRepr themselves (walked as nested nodes)
            # and the descriptor's arity word holding `num_free` = the cell's capture count in its
            # upper half (`arity + caps.length * 2^32`)
            fe = plain_word(p + 8)
            code = plain_word(fe) if fe is not None else None
            mod = plain_word(fe + 8) if fe is not None else None
            aw = plain_word(fe + 24) if fe is not None else None
            if code is None or mod is None or aw is None:
                trunc = True; continue
            ok = code != 0 and mod & 0x3F == 0x0B and aw >> 32 == max((hw >> 6) - 1, 0) and hw >> 6 >= 1
            kinds.add(("fun" if ok else "fun?", nested))
            for i in range(max((hw >> 6) - 1, 0)):
                e = plain_word(p + 16 + 8 * i)
                if e is None:
                    trunc = True; break
                work.append((e, True))
        elif k == "ref":
            # FullRepr.entity / EntityAt.ref2: the runtime's two-word layout `[hdr(HDR_REF, 2)][id][owner]`
            # (`heap.rs` `make_ref`); EntityAt.ref4: the four-word layout of `make_local_ref_words`,
            # `[w01][0][w23][w4 | n << 32]` with 1 <= n <= 5; any other arity is "ref?"
            if hw >> 6 == 2:
                kinds.add(("ref", nested))
            elif hw >> 6 == 4:
                w4n = plain_word(p + 32)
                if w4n is None:
                    trunc = True; continue
                kinds.add(("ref4" if 1 <= w4n >> 32 <= 5 else "ref?", nested))
            else:
                kinds.add(("ref?", nested))
        elif k == "resourcebin":
            # EntityAt.resource: `[hdr(HDR_RESOURCE_BIN, 2)][*ResourceHdr][aux]` (`make_resource_box`), its
            # identity the header's `ref_id` at offset 40 (`resource.rs`, `FullRepr` `resourceRefIdOffset`)
            oh = plain_word(p + 8)
            rid = plain_word(oh + 40) if oh is not None else None
            if rid is None:
                trunc = True; continue
            kinds.add(("resource" if hw >> 6 == 2 else "resource?", nested))
        elif k == "extref":
            # EntityAt.extRef: `[hdr(HDR_EXT_REF, 2 + n)][node atom][creation small][n u32 smalls]`, 1 <= n <= 5
            n_w = (hw >> 6) - 2
            ws = [plain_word(p + 8 + 8 * i) for i in range(2 + max(n_w, 0))]
            if any(x is None for x in ws):
                trunc = True; continue
            small32 = lambda x: x & 0xF == 0xF and 0 <= x >> 4 < 2 ** 32
            ok = 1 <= n_w <= 5 and ws[0] & 0x3F == 0x0B and all(small32(x) for x in ws[1:])
            kinds.add(("extref" if ok else "extref?", nested))
        elif k in ("extpid", "extport"):
            # EntityAt.extPid / extPort: `[hdr(_, 3)][node atom][id: small or one-limb bignum][creation small]`
            m, iw, cw_ = plain_word(p + 8), plain_word(p + 16), plain_word(p + 24)
            if m is None or iw is None or cw_ is None:
                trunc = True; continue
            if iw & 0xF == 0xF:
                id_ok = (iw >> 63) == 0
            elif iw & 3 == 2:
                bh = plain_word(iw - 2)
                if bh is None:
                    trunc = True; continue
                id_ok = bh == (1 << 6 | 0x08)
            else:
                id_ok = False
            ok = (hw >> 6 == 3 and m & 0x3F == 0x0B and id_ok and cw_ & 0xF == 0xF
                  and 0 <= cw_ >> 4 < 2 ** 32)
            kinds.add((k if ok else k + "?", nested))
        elif k == "export":
            # FullRepr.exportFun: header arity 3, atoms, arity small below 256
            m, f, aw = plain_word(p + 8), plain_word(p + 16), plain_word(p + 24)
            if m is None or f is None or aw is None:
                trunc = True; continue
            ok = (hw >> 6 == 3 and m & 0x3F == 0x0B and f & 0x3F == 0x0B and aw & 0xF == 0xF
                  and aw >> 4 < 256)
            kinds.add(("export" if ok else "export?", nested))
            if ok:
                # the export's names (atom indices) and arity, for R-RT-BIF-APPLYFREE (check.py)
                exports.add((m >> 6, f >> 6, aw >> 4))
        elif k == "subbin":
            offw, orig = plain_word(p + 16), plain_word(p + 24)
            rh = plain_word(orig - 2) if orig is not None and orig & 3 == 2 else None
            if offw is None or rh is None:
                trunc = True; continue
            root = HDR.get(rh & 0x3F)
            # a match context (MATCH_CTX_FLAG, bit 62 of the offset word) or a non-binary root is
            # not a sub-binary FullRepr's subBinary covers
            kinds.add(("subbin" if root in ("heapbin", "refcbin") and not offw >> 62 & 1 else "subbin?", nested))
        elif k == "map":
            # FullRepr.flatMap / .hamtMap (`map.rs` layouts, `meta` the small `x << 2 | kind`): flat
            # `[hdr(1 + 2n)][meta n<<2|0][k0..][v0..]`; HAMT root `[hdr(2 + c)][meta bitmap<<2|2]
            # [size][c children]`, a child `q + 1` a `[K|V]` leaf or `q + 2` an inner node
            # `[hdr(1 + c)][meta bitmap<<2|1][children]` or a collision node `[hdr(1 + 2n)]
            # [meta n<<2|3][k0 v0 ..]`; keys and values are walked as nested nodes. Any other shape,
            # a root `size` other than its leaves' count, or two keys of equal value (`ks.Nodup`,
            # `key_canon`) is "map?"
            m = word(p + 8)
            if m is None:
                trunc = True; continue
            ar, mv = hw >> 6, m >> 4
            kv, ok, mk = [], m & 0xF == 0xF, "map?"
            if ok and mv & 3 == 0:
                nn = mv >> 2
                ok = ar == 1 + 2 * nn
                if ok:
                    ws = [word(p + 16 + 8 * i) for i in range(2 * nn)]
                    if any(x is None for x in ws):
                        trunc = True; continue
                    kv = list(zip(ws[:nn], ws[nn:])); mk = "flatmap"
            elif ok and mv & 3 == 2 and ar >= 2:
                size = word(p + 16)
                if size is None:
                    trunc = True; continue
                nodes, bad = [(p + 24, ar - 2)], False   # (first child address, child count)
                while nodes and not bad:
                    a, c = nodes.pop()
                    n += 1
                    if n + c > DEC_LIMIT:
                        trunc = True; break
                    for i in range(c):
                        ch = word(a + 8 * i)
                        if ch is None:
                            trunc = True; break
                        q = ch - (ch & 3)
                        if ch & 3 == 1:
                            kw, vw = word(q), word(q + 8)
                            if kw is None or vw is None:
                                trunc = True; break
                            kv.append((kw, vw))
                        elif ch & 3 == 2:
                            qh, qm = word(q), word(q + 8)
                            if qh is None or qm is None:
                                trunc = True; break
                            qa, qv = qh >> 6, qm >> 4
                            if qh & 0x3F != 0x2C or qm & 0xF != 0xF:
                                bad = True; break
                            if qv & 3 == 1:
                                nodes.append((q + 16, qa - 1))
                            elif qv & 3 == 3 and qa == 1 + 2 * (qv >> 2):
                                ws = [word(q + 16 + 8 * j) for j in range(2 * (qv >> 2))]
                                if any(x is None for x in ws):
                                    trunc = True; break
                                kv += list(zip(ws[0::2], ws[1::2]))
                            else:
                                bad = True; break
                        else:
                            bad = True; break
                    if trunc:
                        break
                if trunc:
                    break
                ok = not bad and size & 0xF == 0xF and size >> 4 == len(kv)
                mk = "hamtmap"
            else:
                ok = False
            if ok:
                # `ks.Nodup`: the keys as values (key_canon); a key whose value the probe cannot
                # name (a closure, a map key, an unreadable word) leaves the term undecided
                maps.append(w)
                nd = keycanon.keys_nodup([kw for kw, _ in kv], word, rdk, DEC_LIMIT)
                if nd is None:
                    trunc = True; break
                ok = nd
            kinds.add((mk if ok else "map?", nested))
            if n + len(work) + 2 * len(kv) > DEC_LIMIT:
                trunc = True; break
            for kw, vw in kv:
                work += [(kw, True), (vw, True)]
        else:
            kinds.add((k, nested))
    if maps and label is not None and MAPS_OUT is not None:
        maps_note(label, maps, words, blobs, trunc)
    return {"kinds": sorted([list(x) for x in kinds]), "truncated": trunc,
            "exports": sorted([list(x) for x in exports])}

RESULT_ROWS = {"thunk.bifDirect", "thunk.applyMfaPacked"}

# C15 (Spec rows, rt-row-family §6 "Spec kinds"): the operands at the first entry and the answer at
# the final return, as full values (not kinds): check.py's C15 renders them as sfterm lines and
# compares with `Prim.eval` (proofs/SpecFuzz/Main.lean), never with a Python rewrite of the rule.
SPEC_ROWS = {"rt.BifAdd": "add", "rt.BifSub": "sub", "rt.BifMul": "mul"}
FUN_ROWS = {"rt.MakeFun", "rt.ApplyFun", "rt.ApplyMfa"}

def value(w):
    """The value of term `w` as a JSON tree: ["int", n] (small or bignum), ["float", bits],
    ["atom", index], ["nil"], ["cons", h, t], ["tuple", [..]], ["other", kind] for every other node
    (binaries, maps, funs, pids, ...: an arithmetic operand of such a kind is a non-number, and
    `Prim.eval .add` raises `badarith` on any non-number whatever it holds,
    `mixedArithmetic_none_of_nonNumber`), None when truncated or unreadable. Iterative (explicit
    work stack, DEC_LIMIT nodes)."""
    word = term_reader()
    root = [None]
    work, n = [(w, root, 0)], 0
    while work:
        w, slot, i = work.pop()
        n += 1
        if n > DEC_LIMIT:
            return None
        t = w & 3
        if t == 3:
            if w & 0xF == 0xF:
                v = w if w < 1 << 63 else w - (1 << 64)
                slot[i] = ["int", v >> 4]
            elif w == 0x1B:
                slot[i] = ["nil"]
            elif w & 0x3F == 0x0B:
                slot[i] = ["atom", w >> 6]
            else:
                slot[i] = ["other", "immediate"]
            continue
        if t == 0:
            return None
        p = w - t
        if t == 1:
            hd, tl = word(p), word(p + 8)
            if hd is None or tl is None:
                return None
            node = ["cons", None, None]
            slot[i] = node
            work += [(tl, node, 2), (hd, node, 1)]
            continue
        hw = word(p)
        if hw is None:
            return None
        k = HDR.get(hw & 0x3F)
        ar = hw >> 6
        if k == "tuple":
            es = [None] * ar
            slot[i] = ["tuple", es]
            for j in range(ar - 1, -1, -1):
                e = word(p + 8 + 8 * j)
                if e is None:
                    return None
                work.append((e, es, j))
        elif k == "bignum":
            raw = rd(p + 8, 8 * ar) if ar else b""
            if raw is None:
                # Preserve the word-wise result if the bulk read failed.
                limbs = [word(p + 8 + 8 * j) for j in range(ar)]
                if any(limb is None for limb in limbs):
                    return None
                raw = struct.pack("<%dQ" % ar, *limbs)
            mag = int.from_bytes(raw, "little")
            slot[i] = ["int", -mag if hw & 0x3F == 0x0C else mag]
        elif k == "float":
            b = word(p + 8)
            if b is None:
                return None
            slot[i] = ["float", b]
        else:
            slot[i] = ["other", k or "header"]
    return root[0]

def yield_reason(ctx):
    """`Process::yield_reason` of the process whose ctx is `ctx` (`from_ctx`: same address)."""
    if LAYOUT is None or "yield_reason" not in LAYOUT:
        return None
    return rd64(ctx + LAYOUT["yield_reason"])
COLLECTING = {k for k, v in _ROWS["rows"].items() if v["collects"]} | {"rt.GcAlloc", "rt.RecvWait"}

# C10 (R-GC-CSR): the value of a term, independent of where it lives: immediates by word,
# binaries by bit size and bytes, cells and other boxes by their contents (iterative, bounded by
# DEC_LIMIT nodes; None when truncated or unreadable). Compared before and after a collection.
import hashlib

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

# The StackMap (sm.json from sm-dump, PROBE_SM) and the CSR save layout (rows.json `arch.csrs`;
# the save slot of CSR index k in a frame of size F saving n CSRs is body SP + F - 8 * (n - i),
# i = k's rank among the saved ones, MachEv `Arch.x86.csrSaveSlotOffset`).
SM = None
if os.environ.get("PROBE_SM"):
    _smj = json.load(open(os.environ["PROBE_SM"]))
    SM = {r[0]: r for r in _smj["rows"]}
CODE_START = None

FRAME_CAP = 4096  # frames C21 walks (the collector walks the whole chain); a longer chain is reported truncated (C10 walks 64)

def _csr_caller_roots_from_frames(frames):
    out = []
    latest = [None] * 8
    for j, (r, bsp, mask) in enumerate(frames):
        if j >= 1:
            for (lk, rk, k) in r[2]:
                if lk == 0 and 0 <= k < 8:
                    hit = latest[k]
                    if hit is not None:
                        out.append((k, hit[0][k], j, hit[1]))
        if mask:
            saved = [b for b in range(8) if mask >> b & 1]
            n_saved = len(saved)
            ra_off = bsp + r[1]
            offs = {}
            for i, b in enumerate(saved):
                offs[b] = ra_off - 8 * (n_saved - i)
            entry = (offs, ra_off)
            for b in saved:
                latest[b] = entry
    return out

def _csr_reg_roots_from_frames(frames):
    out = set()
    saved_mask = 0
    for r, _bsp, mask in frames:
        for (lk, rk, k) in r[2]:
            if lk == 0 and not (saved_mask >> k & 1):
                out.add((k, rk))
        saved_mask |= mask
    return sorted(out)

def walk_frame_chain(ra, stk_at, base, limit):
    """Walk compiled frames once with SM while stopped; covers C21, C10 and C18 boundaries."""
    if SM is None or CODE_START is None:
        return {"frames": None, "c21_truncated": False, "c18_stop": "no stack map", "c18_complete": False}
    frames, pc, sp = [], ra - CODE_START, base
    c21_truncated = False
    c18_stop = None
    c18_complete = False
    c18_decided = False
    for depth in range(limit):
        if depth == C18_DEPTH and not c18_decided:
            c18_stop = "deeper than %d frames (stopped at SP%+d)" % (C18_DEPTH, sp - 8)
            c18_complete = False
            c18_decided = True
        r = SM.get(pc)
        if r is None:
            if not c18_decided:
                c18_stop = None
                c18_complete = True
                c18_decided = True
            break
        if depth == FRAME_CAP:
            c21_truncated = True
            if C18_DEPTH <= FRAME_CAP:
                break
        mask = next((sl for (lk, rk, sl) in r[2] if lk == 2), 0)
        frames.append((r, sp, mask))
        nra = stk_at(sp + r[1])
        if nra is None:
            if not c18_decided:
                c18_stop = "return address unreadable at SP%+d" % (sp + r[1] - 8)
                c18_complete = False
                c18_decided = True
            break
        pc, sp = nra - CODE_START, sp + r[1] + 8
    else:
        if not c18_decided:
            c18_stop = "deeper than %d frames (stopped at SP%+d)" % (C18_DEPTH, sp - 8)
            c18_complete = False
    return {"frames": frames, "c21_truncated": c21_truncated, "c18_stop": c18_stop, "c18_complete": c18_complete}

def csr_caller_roots(ra, stk_at, base, depth=64, info=None):
    """Caller-frame CSR roots that a younger frame saved, at a call whose return address is `ra`
    (`stk_at(off)` reads the stack word at SP + off, SP the call's SP after the push): a list of
    (csr index, slot address, frame depth). The current activation's body SP is SP + 8."""
    if SM is None or CODE_START is None:
        return []
    frames, pc, sp = [], ra - CODE_START, base
    complete = False
    for _ in range(depth):
        r = SM.get(pc)
        if r is None:
            complete = True  # out of compiled code: the chain ends here
            break
        mask = next((sl for (lk, rk, sl) in r[2] if lk == 2), 0)
        frames.append((r, sp, mask))
        nra = stk_at(sp + r[1])
        if nra is None:
            break
        pc, sp = nra - CODE_START, sp + r[1] + 8
    if info is not None:
        info["complete"] = complete
    return _csr_caller_roots_from_frames(frames)

# C18 (RT-COLLECT-DIFF, RT-COLLECT-CONTRACT (I), `RtWritable`): a collecting thunk writes the
# process stack only below the call's SP (its pushed return address, the suspend switch frame) or
# at a root location `machRoots` lists. At the entry the probe copies the process stack from the
# call's SP (the entry RSP + 8) up to `Process.stack_hi` and lists the root slots: each frame's
# StackMap `StackSlot` roots (on that frame's SP: the call's SP, then caller SP + frame + 8) and
# the save slots of caller CSR roots a younger frame saved (`frameLoc`, `csr_caller_roots`). At the
# return it reads the same bytes again; a changed 8-byte word at another address is red. The
# other clauses of `RtWritable` (ctx words the row writes, memory outside the process stack and
# ctx) need nothing here: C5 is the ctx frame rule, the rest is unconstrained.
C18_MAX = int(os.environ.get("PROBE_C18_MAX", str(1 << 20)))
C18_DEPTH = int(os.environ.get("PROBE_C18_DEPTH", "4096"))
# Negative control (MACHEV_PROBE_C18_DROP_ROOT=1): leave the first root slot a call's thunk
# writes out of the allowed set, so that write must turn C18 red (the clause can fail on a real run).
C18_DROP = os.environ.get("MACHEV_PROBE_C18_DROP_ROOT") == "1"
c18_pre = {}

def stack_root_slots(ra, stk_at, base):
    """(slot offsets from the entry RSP, chain complete) of the StackMap `StackSlot` roots of the
    frame at a call returning to `ra` and of every caller frame, walked as `csr_caller_roots`."""
    if SM is None or CODE_START is None:
        return None, "no stack map"
    out, pc, sp = set(), ra - CODE_START, base
    for _ in range(C18_DEPTH):
        r = SM.get(pc)
        if r is None:
            return out, None  # out of compiled code: the chain ends here (boot frame)
        for (lk, rk, sl) in r[2]:
            if lk == 1:
                out.add(sp + sl)
        nra = stk_at(sp + r[1])
        if nra is None:
            return out, "return address unreadable at SP%+d" % (sp + r[1] - 8)
        pc, sp = nra - CODE_START, sp + r[1] + 8
    return out, "deeper than %d frames (stopped at SP%+d)" % (C18_DEPTH, sp - 8)

def c18_enter(eid, s, ra, walk):
    rsp, ctx = s["regs"]["rsp"], s["regs"]["r15"]
    if LAYOUT is None or "stack_hi" not in LAYOUT:
        return {"undecided": "no Process layout"}
    lo, hi = rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])
    base = rsp + 8
    if lo is None or hi is None or not (lo <= base <= hi):
        return {"undecided": "call SP outside [stack_lo, stack_hi)"}
    n = min(hi - base, C18_MAX)
    raw = rd(base, n) if n else b""
    if raw is None:
        return {"undecided": "stack unreadable"}
    frames = walk["frames"]
    if frames is None:
        return {"undecided": walk["c18_stop"]}
    c18_frames = frames[:C18_DEPTH]
    roots = {sp + sl for r, sp, _mask in c18_frames for (lk, _rk, sl) in r[2] if lk == 1}
    stop = walk["c18_stop"]
    allowed = roots | {off for (_k, off, _j, _ra) in _csr_caller_roots_from_frames(c18_frames)}
    if stop is None and not walk["c18_complete"]:
        stop = "CSR save-slot walk incomplete"
    c18_pre[eid] = (base, raw, allowed)
    out = {"base": base, "len": n, "truncated": n < hi - base, "chain": stop is None, "root_slots": len(allowed)}
    if stop is not None:
        out["chain_stop"] = stop
    return out

def c18_leave(eid, s):
    pre = c18_pre.pop(eid, None)
    if pre is None:
        return None
    base, raw, allowed = pre
    if s["regs"]["rsp"] != base:
        return {"undecided": "returned on another SP"}
    now = rd(base, len(raw))
    if now is None:
        return {"undecided": "stack unreadable after"}
    n8 = len(raw) - len(raw) % 8
    if raw == now or (n8 != len(raw) and raw[:n8] == now[:n8]):
        return {"changed_roots": 0, "bad": [], "bad_count": 0}
    bad, at_roots = [], 0
    for c in range(0, n8, 4096):
        end = min(c + 4096, n8)
        if raw[c:end] == now[c:end]:
            continue
        for o in range(c, end, 8):
            if raw[o:o + 8] != now[o:o + 8]:
                # offsets are from the entry RSP, as the root slots are
                if o + 8 in allowed and not (C18_DROP and at_roots == 0 and not bad):
                    at_roots += 1
                else:
                    bad.append([o + 8, raw[o:o + 8].hex(), now[o:o + 8].hex()])
    return {"changed_roots": at_roots, "bad": bad[:16], "bad_count": len(bad)}


# C10, the restore: once the younger frame that saved the caller's CSR returns (its FrameExit
# reloaded the register from the save slot), the register holds the slot's current word, which
# stands for the same term as before the collection. One-shot breakpoints at that frame's return
# address, matched by the SP the return lands on.
CSR_REGS = [REGS_BY_NO[r] for r in _ROWS["arch"]["csrs"]]
restores = {}
restore_bps = {}

class Restore(gdb.Breakpoint):
    def __init__(self, addr):
        super().__init__("*%d" % addr, internal=True)
        self.addr = addr
    def stop(self):
        try:
            fr = gdb.selected_frame()
            rsp = int(fr.read_register("rsp")) & MASK
            ctx = int(fr.read_register("r15")) & MASK
            for key in [k for k in restores if k[0] == self.addr and k[1] == rsp and k[3] == ctx]:
                csr, slot, fp, eid, w_pre, w_post = restores.pop(key)
                reg = int(fr.read_register(CSR_REGS[csr])) & MASK
                OUT.write(json.dumps({"c10restore": {"event": eid, "csr": csr, "reg": reg,
                    "slot": rd64(slot), "fp_before": fp, "fp_reg": fingerprint(reg),
                    "word_pre": w_pre, "word_post": w_post}}) + "\n")
        except Exception:
            ERR.write('restore %x\n' % self.addr + traceback.format_exc()); ERR.flush()
        return False

def purge_restores(rsp, ctx):
    """Drop armed restores whose frame is already gone (an exception unwound it, or it left by
    another path): their landing SP is at or below the SP of a call made now."""
    for key in [k for k in restores if k[1] <= rsp and k[3] == ctx]:
        restores.pop(key)
        abandoned[0] += 1

abandoned = [0]

def arm_restore(eid, sp0, c, ctx, post_word):
    ra_addr = sp0 + c["raoff"]
    ra = rd64(ra_addr)
    if ra is None:
        return
    key = (ra, (ra_addr + 8) & MASK, c["csr"], ctx)
    if key in restores:
        return
    restores[key] = (c["csr"], sp0 + c["off"], c["fp"], eid, c["word"], post_word)
    if ra not in restore_bps:
        restore_bps[ra] = Restore(ra)


# C10 stale roots: the collector must update a root it moved. Which region a collection evacuated
# is read from the process (`from_ctx`: the ctx pointer is the `Process`), its young block
# `[ptr, heap_top)` and its old block, by field name from the runtime's debug info (the probe
# build carries it; without it nothing here is decided and C10 counts the roots undecided).
# Whether a collection ran during a call: `beamrt::gc::collect_inner` hits counted around it. Every
# collection of a process runs `collect_inner` (gc.rs: `collect`'s two calls and its own retry are
# its only callers) and it always evacuates the young block (a minor or a major pass); the entries
# around it (`collect_at_call`, `collect_wanted_at_call`, `collect_at_suspend`, `collect`) may
# return without collecting (`mapped_stack` false, `gc_wanted` false, a trap / dirty / NIF call
# deferring it with `defer_gc`), so a hit there is no collection.
gc_hits = {}

class GcCount(gdb.Breakpoint):
    """Collections per process: the first argument of the collector entries is the `Process`,
    whose address is its ctx's (`from_ctx`)."""
    def stop(self):
        try:
            p = int(gdb.selected_frame().read_register("rdi")) & MASK
            gc_hits[p] = gc_hits.get(p, 0) + 1
        except Exception:
            pass
        return False

LAYOUT = json.load(open(os.environ["PROBE_LAYOUT"])) if os.environ.get("PROBE_LAYOUT") else None

def heap_bounds(ctx):
    """((young lo, heap top), (old lo, old hi) or None), from the Process at `ctx` with the offsets
    layout.py read from the runtime's debug info; None without them."""
    if LAYOUT is None:
        return None
    try:
        yptr = rd64(ctx + LAYOUT["young_ptr"])
        htop = rd64(ctx + CTXOFF["heapTop"])
        tag, optr, owords = (rd64(ctx + LAYOUT[k]) for k in ("old_tag", "old_ptr", "old_words"))
        old = (optr, optr + 8 * owords) if tag != 0 and optr else None
        return ((yptr, htop), old)
    except Exception:
        return None

# C28 (R-RT-NC-VIEW, `RowSat`'s non-collecting branch, `HeapView.Le`): across a call of a row that
# does not collect, every word the heap view reads before the call reads the same after it, and
# every binary payload keeps its published bytes. The view (`MachEv.heapView`) is the young words
# `[young start, heap register)`, else `proc.off`, else the constant area (read-only `.rodata`,
# not read here). `proc.off` is the runtime's own list of the process heap outside the young
# generation, as `gc.rs`'s apart assertion walks it: the old block up to `old_top`, the chunks of
# `frags`, `overflow`, every `survivors` fragment and every queued message's fragment
# (`MsgQueue::visit_messages`). The binaries are the refc binaries of the same walk's MSO lists
# (`heap.mso`, `heap.old_mso`, each fragment chunk's `CompactFragMso`), each up to its published
# length `RcBinary.used` (rc + 40, without the APPENDING bit). The probe records every range with
# a SHA-1 at the call and, at the return, the ranges again plus the pre ranges re-hashed.
NC_ROWS = {k for k, v in _ROWS["rows"].items() if not v["collects"]} | NC_STAR
C28_ON = LAYOUT is not None and "mbox_nodes_ptr" in LAYOUT
C28_MAX = 1 << 20  # chunks / MSO entries / messages walked per call: more is undecided
THE_NON_VALUE = int(_ROWS["consts"]["theNonValue"], 0)
APPENDING = 1 << 63

def c28_sha(lo, nbytes):
    if nbytes == 0:
        return hashlib.sha1(b"").hexdigest()
    b = rd(lo, nbytes)
    return hashlib.sha1(b).hexdigest() if b is not None else None

def c28_vec(ptr_at, len_at):
    """The words of a Vec<*mut u64> whose pointer / length words are at these addresses."""
    p, n = rd64(ptr_at), rd64(len_at)
    if p is None or n is None or n > C28_MAX:
        return None
    b = rd(p, 8 * n) if n else b""
    return None if b is None else [w for (w,) in struct.iter_unpack("<Q", b)]

def c28_chain(tail_addr):
    """([data, bytes] of every chunk, MSO entries of every chunk, chunks whose MSO is a boxed
    Vec) of the HeapFrag whose `tail`
    word is at `tail_addr` (`HeapFrag::ranges`, `mso_objects`); None when unreadable."""
    tail = rd64(tail_addr)
    if tail is None:
        return None
    chunks, mso, many = [], [], 0
    if not tail:
        return chunks, mso, many
    cur = rd64(tail + LAYOUT["mbuf_next"])
    while len(chunks) < C28_MAX:
        if cur is None:
            return None
        ub, m = rd(cur + LAYOUT["mbuf_used"], 4), rd64(cur + LAYOUT["mbuf_mso"])
        if ub is None or m is None:
            return None
        chunks.append([cur + LAYOUT["mbuf_hdr_bytes"], 8 * struct.unpack("<I", ub)[0]])
        if m & 1:  # CompactFragMso "many": a boxed Vec<*mut u64>
            ents = c28_vec(m - 1 + LAYOUT["vec_ptr"], m - 1 + LAYOUT["vec_len"])
            if ents is None:
                return None
            mso += ents
            many += 1
        elif m:
            mso.append(m)
        if cur == tail:
            return chunks, mso, many
        cur = rd64(cur + LAYOUT["mbuf_next"])
    return None

def pterm_tails(ctx):
    """[kind, address of the storage's `tail` word] of every persistent_term slab the process may hold
    a borrowed term of (`pterm.rs` `borrowable`): none before it has borrowed one; then the slabs of
    the current snapshot whose key or value lies in the slab itself ("pterm"), and those retired since
    the generation it recorded ("pterm-retired"). None when a part is unreadable, or a thread is
    changing the store or the retired slabs at this stop (what it took out may be in neither)."""
    b = rd(ctx + LAYOUT["literal_borrower"], 1)
    if b is None or b[0] > 1:
        return None
    if not b[0]:
        return []
    sto = static_at(LAYOUT["pterm_sym"], LAYOUT["pterm_bytes"])
    ret = static_at(LAYOUT["pterm_retired_sym"], LAYOUT["pterm_retired_static_bytes"])
    if rd(sto + LAYOUT["pterm_writer"], 4) != bytes(4) or rd(ret + LAYOUT["pterm_retired_lock"], 4) != bytes(4):
        return None
    seen, snap = rd64(ctx + LAYOUT["literal_generation"]), rd64(sto + LAYOUT["pterm_ptr"])
    if seen is None or not snap:
        return None
    n, entries = rd64(snap + LAYOUT["pterm_slots_len"]), rd64(snap + LAYOUT["pterm_len"])
    sz = LAYOUT["pterm_slot_bytes"]
    if n is None or n > C28_MAX:
        return None
    t = rd(rd64(snap + LAYOUT["pterm_slots_ptr"]), n * sz) if n else b""
    if t is None:
        return None
    tags = t[LAYOUT["pterm_slot_tag"]::sz]
    arcs = [("pterm", struct.unpack_from("<Q", t, i * sz + LAYOUT["pterm_slot_slab"])[0]) for i, tag in enumerate(tags) if tag < 2]
    if len(arcs) != entries or any(tag > 2 for tag in tags):
        return None
    m, sz = rd64(ret + LAYOUT["pterm_retired_len"]), LAYOUT["pterm_retired_bytes"]
    if m is None or m > C28_MAX:
        return None
    t = rd(rd64(ret + LAYOUT["pterm_retired_ptr"]), m * sz) if m else b""
    if t is None:
        return None
    word = lambda i, k: struct.unpack_from("<Q", t, i * sz + LAYOUT[k])[0]
    arcs += [("pterm-retired", word(i, "pterm_retired_slab")) for i in range(m) if word(i, "pterm_retired_gen_of") > seen]
    out = []
    for kind, a in arcs:
        slab = a + LAYOUT["pterm_arc_data"]
        key, value, lo, hi = [rd64(slab + LAYOUT["pslab_" + k]) for k in ("key", "value", "lo", "hi")]
        if None in (key, value, lo, hi):
            return None
        if any(w & 3 in (1, 2) and lo <= w & ~3 < hi for w in (key, value)):
            out.append([kind, slab + LAYOUT["pslab_tail"]])
    return out

def mbox_frag_tails(ctx):
    """The `frags` slot address of every queued message (`MsgQueue::visit_messages`: both lanes
    from their head nodes, skipping THE_NON_VALUE markers); None when unreadable."""
    nodes, nn = rd64(ctx + LAYOUT["mbox_nodes_ptr"]), rd64(ctx + LAYOUT["mbox_nodes_len"])
    frags, fn_ = rd64(ctx + LAYOUT["mbox_frags_ptr"]), rd64(ctx + LAYOUT["mbox_frags_len"])
    if None in (nodes, nn, frags, fn_) or nn > C28_MAX or fn_ != nn:
        return None
    sz, out = LAYOUT["scan_node_bytes"], []
    for head in (0, 1):
        if head >= nn:
            return None
        nb = rd(nodes + head * sz + LAYOUT["scan_node_next"], 4)
        if nb is None:
            return None
        idx, steps = struct.unpack("<I", nb)[0], 0
        while idx != 0xFFFFFFFF:
            steps += 1
            if idx >= nn or steps > nn:
                return None
            term, nb = rd64(nodes + idx * sz), rd(nodes + idx * sz + LAYOUT["scan_node_next"], 4)
            if term is None or nb is None:
                return None
            if term != THE_NON_VALUE:
                out.append(frags + 8 * idx)
            idx = struct.unpack("<I", nb)[0]
    return out

def mq_state(ctx, word=None, fp_cache=None):
    """C34: the process's `MsgQueue` (mailbox.rs): each lane's nodes from its head in link order, as
    [node index, word, term fingerprint] (a receive marker holds THE_NON_VALUE, no fingerprint), the
    two cursors, the peeked lane and its successor, and the two lengths. None when unread."""
    if LAYOUT is None or "mbox_cur_ord" not in LAYOUT:
        return None
    nodes, nn = rd64(ctx + LAYOUT["mbox_nodes_ptr"]), rd64(ctx + LAYOUT["mbox_nodes_len"])
    sz, nxo = LAYOUT["scan_node_bytes"], LAYOUT["scan_node_next"]
    if nodes is None or nn is None or not 2 <= nn <= C28_MAX:
        return None
    b = rd(nodes, nn * sz)
    if b is None:
        return None
    out = {"len": rd64(ctx + LAYOUT["mbox_len"]), "prio_len": rd64(ctx + LAYOUT["mbox_prio_len"])}
    for head, lane in ((0, "prio"), (1, "ord")):
        idx, out[lane] = struct.unpack_from("<I", b, head * sz + nxo)[0], []
        while idx != 0xFFFFFFFF:
            if idx >= nn or len(out[lane]) > nn:
                return None
            w = struct.unpack_from("<Q", b, idx * sz)[0]
            out[lane].append([idx, w, None if w == THE_NON_VALUE else fingerprint(w, word, fp_cache)])
            idx = struct.unpack_from("<I", b, idx * sz + nxo)[0]
    for k in ("cur_prio", "cur_ord", "peeked", "peeked_next"):
        v = rd(ctx + LAYOUT["mbox_" + k], 4)
        if v is None:
            return None
        out[k] = struct.unpack("<I", v)[0]
    return out

def nc_view(ctx, hp):
    """The heap view's ranges and binaries at this stop, each with its SHA-1; None when any part
    of it could not be read (C28 undecided)."""
    yl = rd64(ctx + LAYOUT["young_ptr"])
    if yl is None:
        return None
    v = {"young_lo": yl, "hp": hp, "ranges": [], "bins": [], "cells": [], "mso_other": 0}
    if yl <= hp:
        v["ranges"].append(["young", yl, hp - yl])
    hb = heap_bounds(ctx)
    if hb is None:
        return None
    if hb[1] is not None:
        olo, ohi = hb[1]
        otop = rd64(ctx + LAYOUT["old_top"])
        if otop is None or not olo <= otop <= ohi:
            return None
        v["ranges"].append(["old", olo, otop - olo])
    tails = [("frags", ctx + LAYOUT["frags"]), ("overflow", ctx + LAYOUT["overflow"])]
    sv = c28_vec(ctx + LAYOUT["survivors_ptr"], ctx + LAYOUT["survivors_len"])
    mt = mbox_frag_tails(ctx)
    pt = pterm_tails(ctx)
    heap_mso = c28_vec(ctx + LAYOUT["mso_ptr"], ctx + LAYOUT["mso_len"])
    old_mso = c28_vec(ctx + LAYOUT["old_mso_ptr"], ctx + LAYOUT["old_mso_len"])
    if sv is None or mt is None or heap_mso is None or old_mso is None or pt is None:
        return None
    # survivors is a Vec<HeapFrag>: each element is one fragment's `tail` word
    sp = rd64(ctx + LAYOUT["survivors_ptr"])
    tails += [("survivor", sp + 8 * i) for i in range(len(sv))] + [("message", t) for t in mt] + pt
    mso = heap_mso + old_mso
    # where the MSO entries came from (check.py reports it: which paths a run reached)
    v["mso_src"] = {"heap": len(heap_mso), "old": len(old_mso), "chunk": 0, "pterm": 0, "chunk_many": 0}
    for kind, t in tails:
        ch = c28_chain(t)
        if ch is None:
            return None
        v["ranges"] += [[kind, a, n] for a, n in ch[0]]
        mso += ch[1]
        v["mso_src"]["pterm" if kind.startswith("pterm") else "chunk"] += len(ch[1])
        v["mso_src"]["chunk_many"] += ch[2]
    rcs = {}
    for e in mso:
        hw = rd64(e) if e else None
        if hw is None or hw & 0x3F != 0x20:
            v["mso_other"] += 1  # a resource, or an entry no longer a refc binary cell
            continue
        size, rc = rd64(e + 8), rd64(e + 16)
        if size is None or not rc:
            return None
        v["cells"].append([e, rc, size])
        if rc not in rcs:
            data, used = rd64(rc + 32), rd64(rc + 40)
            if data is None or used is None:
                return None
            rcs[rc] = [rc, data, used & ~APPENDING]
    v["bins"] = list(rcs.values())
    for r in v["ranges"]:
        r.append(c28_sha(r[1], r[2]))
    for b in v["bins"]:
        b.append(c28_sha(b[1], b[2]))
    return v

def nc_rehash(pre):
    """The pre call's ranges and binary prefixes (to their pre `used`), read again now."""
    def bin_again(b):
        d = rd64(b[0] + 32)
        return None if d is None else c28_sha(d, b[2])
    return {"ranges": [c28_sha(r[1], r[2]) for r in pre["ranges"]], "bins": [bin_again(b) for b in pre["bins"]]}

# C30 (U-RT-SEPARATED-LITERALS, `MachEv.OffSeparated` over the constant area): the program's literal
# areas `beamc_pure_literals` (.rodata) and `beamc_literal_storage` (.bss), each as many words as
# obj-lit-areas decoded from beamc's object as linked (PROBE_LITAREAS: its JSON, `ro` / `storage`),
# at the run-time address gdb resolves for the symbol. At the first `beamrt_call_xentry` the probe
# reads both areas and compares them with the decoded words (`imm` as it is, a reference as its
# area's address + offset): the measured literal words; then the areas, and at every probed return,
# check.py keeps them apart from the young block, the stack, ctx and `proc.off` (`off_chunks`).
LITAREAS = json.load(open(os.environ["PROBE_LITAREAS"])) if os.environ.get("PROBE_LITAREAS") else None
LIT = [None]

def lit_ranges():
    """{"ro": [lo, hi], "storage": [lo, hi]} at run time (an empty area has none); raises when a
    non-empty area's symbol does not resolve."""
    out = {}
    for k, sym in (("ro", "beamc_pure_literals"), ("storage", "beamc_literal_storage")):
        n = len(LITAREAS[k])
        if n:
            lo = int(gdb.parse_and_eval("(unsigned long)&'%s'" % sym))
            out[k] = [lo, lo + 8 * n]
    return out

def lit_words(rg):
    """[words read, words that differ from the decoded areas, unreadable] for both areas."""
    n = bad = unread = 0
    for k, (lo, hi) in rg.items():
        for i, e in enumerate(LITAREAS[k]):
            w = rd64(lo + 8 * i)
            if w is None:
                unread += 1
                continue
            n += 1
            want = e if k == "ro" else e["imm"] if "imm" in e else rg["ro" if e["readonly"] else "storage"][0] + e["offset"]
            if w != want % (1 << 64):
                bad += 1
    return [n, bad, unread]

def off_chunks(ctx):
    """`proc.off`'s blocks as the runtime lists them (gc.rs apart assertion, as C28's walk): the
    old block, the chunks of `frags`, `overflow`, every `survivors` fragment, every queued message's
    fragment and every persistent_term slab it may have borrowed from, [kind, lo, hi, first and last word readable]; None when any part is unreadable."""
    if LAYOUT is None or "mbox_nodes_ptr" not in LAYOUT:
        return None
    ends = lambda lo, hi: hi <= lo or (rd64(lo) is not None and rd64(hi - 8) is not None)
    out = []
    hb = heap_bounds(ctx)
    if hb is None:
        return None
    if hb[1] is not None:
        out.append(["old", hb[1][0], hb[1][1], ends(*hb[1])])
    sv = c28_vec(ctx + LAYOUT["survivors_ptr"], ctx + LAYOUT["survivors_len"])
    mt = mbox_frag_tails(ctx)
    pt = pterm_tails(ctx)
    if sv is None or mt is None or pt is None:
        return None
    sp = rd64(ctx + LAYOUT["survivors_ptr"])
    tails = [("frags", ctx + LAYOUT["frags"]), ("overflow", ctx + LAYOUT["overflow"])] + \
        [("survivor", sp + 8 * i) for i in range(len(sv))] + [("message", t) for t in mt] + pt
    for kind, t in tails:
        ch = c28_chain(t)
        if ch is None:
            return None
        out += [[kind, lo, lo + n, ends(lo, lo + n)] for lo, n in ch[0] if n]
    return out

# C31 (U-RT-SEPARATED, `RowSat`'s BinsInMem / BinsSeparated): the off-heap binaries the process
# reaches, as the runtime lists them (the MSO walk of C28: `heap.mso`, `heap.old_mso` and every
# fragment and persistent_term chunk's `CompactFragMso`), each [rc, data, used, static, header readable, payload's
# first and last byte readable]; `static`: the payload lies inside the executable's own mapping
# (`EXE_MAP`), which only `RcBinary::from_static` (an embedded file, `prim_file` static_binary)
# makes. None when the walk could not be read.
EXE_MAP = []

def exe_mapping():
    """The address ranges the probed executable's file is mapped at (`info proc mappings`)."""
    exe = os.path.realpath(gdb.current_progspace().filename)
    out = []
    for l in gdb.execute("info proc mappings", to_string=True).splitlines():
        p = l.split()
        if len(p) >= 5 and p[0].startswith("0x") and os.path.realpath(p[-1]) == exe:
            out.append((int(p[0], 16), int(p[1], 16)))
    return out

def bins_state(ctx):
    if LAYOUT is None or "mbox_nodes_ptr" not in LAYOUT:
        return None
    heap_mso = c28_vec(ctx + LAYOUT["mso_ptr"], ctx + LAYOUT["mso_len"])
    old_mso = c28_vec(ctx + LAYOUT["old_mso_ptr"], ctx + LAYOUT["old_mso_len"])
    sv = c28_vec(ctx + LAYOUT["survivors_ptr"], ctx + LAYOUT["survivors_len"])
    mt = mbox_frag_tails(ctx)
    pt = pterm_tails(ctx)
    if heap_mso is None or old_mso is None or sv is None or mt is None or pt is None:
        return None
    mso = heap_mso + old_mso
    sp = rd64(ctx + LAYOUT["survivors_ptr"])
    for t in [ctx + LAYOUT["frags"], ctx + LAYOUT["overflow"]] + [sp + 8 * i for i in range(len(sv))] + mt + [t for _, t in pt]:
        ch = c28_chain(t)
        if ch is None:
            return None
        mso += ch[1]
    out, seen = [], set()
    for e in mso:
        hw = rd64(e) if e else None
        if hw is None:
            return None  # an MSO entry the probe cannot read: undecided, never skipped
        if hw & 0x3F != 0x20:
            continue  # a resource, or an entry no longer a refc binary cell
        rc = rd64(e + 16)
        if rc is None:
            return None
        if not rc or rc in seen:
            continue
        seen.add(rc)
        hdr = rd(rc, 40)
        data, used = (struct.unpack_from("<Q", hdr, 32)[0], None) if hdr else (None, None)
        u = rd64(rc + 40)
        used = None if u is None else u & ~APPENDING
        ok = data is not None and used is not None and (used == 0 or (rd(data, 1) is not None and rd(data + used - 1, 1) is not None))
        static = data is not None and any(lo <= data < hi for lo, hi in EXE_MAP)
        out.append([rc, data, used, static, hdr is not None, ok])
    return out

class XEntry(gdb.Breakpoint):
    """C30 at the first `beamrt_call_xentry(ctx, entry)`: the literal areas resolved and read, and
    the entered process's regions and `proc.off`."""
    def stop(self):
        try:
            ctx = int(gdb.parse_and_eval("$rdi")) & MASK
            rg = lit_ranges()
            LIT[0] = rg
            reg = fun_regions(ctx)
            hl = rd64(ctx + CTXOFF["heapLimit"])
            if hl is not None:
                reg["young_limit"] = hl
            OUT.write(json.dumps({"c30entry": {"lit": rg, "words": lit_words(rg), "regions": reg, "off": off_chunks(ctx)}}) + "\n")
        except Exception:
            ERR.write("c30 xentry\n" + traceback.format_exc()); ERR.flush()
        self.enabled = False
        return False

# C11 / rt-rows (rt-row family §6): Process words and global counters at a result-row call's entry
# and return (offsets from layout.py; global addresses from run.sh's PROBE_GLOBALS, nm of the
# probed executable), and the signals this thread sent: calls of every `beamrt::scheduler::send*`
# function that has a symbol of its own (`send`, `send_with`, `send_exit`, `send_exit_signal`,
# `send_external`, ...: messages, exits, spawn replies), or of
# `beamrt::mailbox::SignalQueue::push` where it is not inlined.
GLOBALS = json.load(open(os.environ["PROBE_GLOBALS"])) if os.environ.get("PROBE_GLOBALS") else {}
signals = collections.Counter()
SIGNALS_ON = [False]

class SigCount(gdb.Breakpoint):
    def stop(self):
        signals[gdb.selected_thread().num] += 1
        return False

ATOMS_SEEN = [0]

def atoms_note(table, n):
    """C32: the atoms created at run time since the last look (`atom.rs` `Inner.names`, `&'static str`s
    from atom `first_id` on), a record {"atom": the first one's id, "names": [hex, ...]} of PROBE_MAPS.
    A name that is not read ends the record; the next look starts there."""
    first, ptr = rd64(table + LAYOUT["atoms_first_id"]), rd64(table + LAYOUT["atoms_names_ptr"])
    if n is None or first is None or ptr is None:
        return
    names = []
    for i in range(ATOMS_SEEN[0], n):
        p, k = rd64(ptr + 16 * i), rd64(ptr + 16 * i + 8)
        b = b"" if k == 0 else rd(p, k) if p is not None and k is not None and k <= 1020 else None  # 255 characters
        if b is None:
            break
        names.append(bytes(b).hex())
    if names:
        MAPS_OUT.write(json.dumps({"atom": first + ATOMS_SEEN[0], "names": names}) + "\n")
        ATOMS_SEEN[0] += len(names)

def rtstate(ctx):
    st = {"gc_hits": gc_hits.get(ctx, 0)}
    if SIGNALS_ON[0]:
        st["signals"] = signals[gdb.selected_thread().num]
    if LAYOUT is not None and "gc_count" in LAYOUT:
        for k in ("gc_count", "context_switches", "reductions", "mbox_len", "dict_len", "monitors_len"):
            st[k] = rd64(ctx + LAYOUT[k])
        b = rd(ctx + LAYOUT["trap_exit"], 1); st["trap_exit"] = b[0] if b else None
        nb = rd(ctx + LAYOUT["name"], LAYOUT["name_bytes"]); st["name"] = nb.hex() if nb else None
        pb = rd(ctx + LAYOUT["pending_exit"], LAYOUT["pending_exit_bytes"]); st["pending_exit"] = pb.hex() if pb else None
        st["young_ptr"] = rd64(ctx + LAYOUT["young_ptr"])
    bias = CODE_START - GLOBALS["beamc_code_start"] if "beamc_code_start" in GLOBALS else None
    if bias is not None:
        for k in ("pterm_retired_gen", "ets_next_tid"):
            if k in GLOBALS:
                st[k] = rd64(GLOBALS[k] + bias)
        if "atoms_table" in GLOBALS and LAYOUT is not None and "atoms_names_len" in LAYOUT:
            st["atoms_dynamic"] = rd64(GLOBALS["atoms_table"] + bias + LAYOUT["atoms_names_len"])
            if MAPS_OUT is not None:
                atoms_note(GLOBALS["atoms_table"] + bias, st["atoms_dynamic"])
    return st

def arg_shallow(w):
    """[w, the first element word of `w` when it is a 2-tuple, -1 when `w` is not one, None when
    unreadable] (argument rows' `ArgPat::Pair`; check.py matches the patterns)."""
    if w & 3 == 2:
        hw = rd64(w - 2)
        if hw is None:
            return [w, None]
        if hw == (2 << 6 | 0x00):
            return [w, rd64(w - 2 + 8)]
    return [w, -1]

def args_of(ctx_hex, n, ctx_addr, eid=None):
    """C9 / ROW-REPR: the node kinds of x0..x(n-1), the arguments of a call of arity n (x16 on from
    `ctx.x_extra`, as `xWord` reads them; truncated when the buffer is not there or unreadable)."""
    ctx = bytes.fromhex(ctx_hex)
    n = min(n, CTX_X_MAX_ARGS)
    extra = (rd64(ctx_addr + CTX_OFF_X_EXTRA) or 0) if n > 16 else 0
    out = []
    for i in range(n):
        if i < 16:
            w = struct.unpack_from("<Q", ctx, CTXOFF["x%d" % i])[0]
        else:
            w = rd64(extra + 8 * (i - 16)) if extra else None
        out.append({"kinds": [], "truncated": True} if w is None else decode(w, None if eid is None else (eid, "arg%d" % i)))
    return out


# C16 / C17: a fun term's cell (`heap::make_fun_from_x`): header `1 + nfree` with subtag
# HDR_FUN, the interned `FunEntry` pointer, the captures; the descriptor's words at the offsets
# `program.rs:209-217` asserts (code +0, module +8, name +16, arity u32 +24, num_free u32 +28,
# index u32 +32, uniq u32 +36: `FullRepr.closure` reads the index from the low half).
def fun_cell(w):
    t = w & 3
    if t != 2:
        return {"kind": "immediate" if t == 3 else "list" if t == 1 else "header-word"}
    p = w - 2
    hw = rd64(p)
    if hw is None:
        return {"kind": "unreadable"}
    sub = hw & 0x3F
    if sub == 0x1C:
        # HDR_EXPORT (`term.rs:17`, `heap.rs` `make_export`): header arity 3, the module atom, the
        # function atom, the arity as a small (FullRepr.exportFun)
        return {"kind": "export", "cell": p, "header_arity": hw >> 6, "m": rd64(p + 8),
                "f": rd64(p + 16), "arity_word": rd64(p + 24)}
    if sub != 0x14:
        return {"kind": HDR.get(sub, "header?%#x" % sub)}
    ar = hw >> 6
    e = rd64(p + 8)
    cw_ = [rd64(p + 16 + 8 * i) for i in range(max(ar - 1, 0))]
    caps = [value(w) for w in cw_]
    # ROW-REPR: each capture's node kinds (check.py judges them with fr_allows)
    caps_dec = [{"kinds": [], "truncated": True} if w is None else decode(w) for w in cw_]
    fe = None
    if e is not None:
        raw = rd(e, 40)
        if raw is not None:
            code, module, name, arity, nfree, index, uniq = struct.unpack("<QQQIIII", raw)
            fe = {"addr": e, "code": code, "module": module, "name": name, "arity": arity,
                  "num_free": nfree, "index": index, "uniq": uniq, "code_sym": where(code) if code else None}
    return {"kind": "fun", "cell": p, "header_arity": ar, "entry": fe, "caps": caps, "caps_dec": caps_dec}

def tuple_elem(w, i, arity):
    """Word i of the boxed tuple w when w is a tuple of that arity, else None."""
    if w is None or w & 3 != 2:
        return None
    hw = rd64(w - 2)
    if hw is None or hw & 0x3F != 0x00 or hw >> 6 != arity:
        return None
    return rd64(w - 2 + 8 + 8 * i)

def fun_regions(ctx):
    """The allocations OffSeparated keeps a FunEntry apart from (R-RT-SEPARATED): `ctx` itself, the
    young block and the old block (layout.py offsets) and the process stack reservation
    `[Process.stack_lo, Process.stack_hi)`."""
    out = {"ctx": [ctx, ctx + CTX_BYTES]}
    hb = heap_bounds(ctx)
    if hb is not None:
        yw = rd64(ctx + LAYOUT["young_words"])
        out["young"] = [hb[0][0], hb[0][0] + 8 * yw] if yw else list(hb[0])
        if hb[1] is not None:
            out["old"] = list(hb[1])
    if LAYOUT is not None and "stack_lo" in LAYOUT:
        lo, hi = rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])
        if lo is not None and hi is not None:
            out["stack"] = [lo, hi]
    return out

# `ctx.x_extra` (CTX_OFF_X_EXTRA above, the word after the x registers, outside the CTX_BYTES
# snapshot): the x registers from 16 on, as `Process::x` reads them (process.rs:1132-1140;
# MachEv `xWord` / `xExtraWord`); null until a process first needs them (`beamrt_ensure_x_extra`).
# The pin is read from the live ctx (it is never written again once set, XExtraSep).
CTX_X_MAX_ARGS = 256

def x_values(ctx_hex, n, ctx_addr=None):
    ctx = bytes.fromhex(ctx_hex)
    extra = (rd64(ctx_addr + CTX_OFF_X_EXTRA) or 0) if n > 16 and ctx_addr is not None else 0
    def x(i):
        if i < 16:
            return value(struct.unpack_from("<Q", ctx, CTXOFF["x%d" % i])[0])
        if not extra:
            return None
        w = rd64(extra + 8 * (i - 16))
        return None if w is None else value(w)
    return [x(i) for i in range(n)]

ret_misses = collections.Counter()
class Ret(gdb.Breakpoint):
    def __init__(self, addr):
        super().__init__("*%d" % addr, internal=True)
        self.addr = addr
    def stop(self):
        try:
            return self._stop()
        except Exception:
            ERR.write('ret %x\n' % self.addr + traceback.format_exc()); ERR.flush()
            return False
    def _stop(self):
        lst = pending.get(self.addr, [])
        # the return address of a prologue's grow call is the prologue's own continuation, which
        # every later call of that function passes: pair by r15 / rsp (two register reads) before
        # the full snapshot, else deep recursion (sfrows:stack_exit_rows/0) costs a snapshot per call
        fr = gdb.selected_frame()
        r15, rsp = int(fr.read_register("r15")) & MASK, int(fr.read_register("rsp")) & MASK
        if not any(p[2] == r15 and (p[3] == rsp or p[1] in SPEC_ROWS) for p in lst):
            ret_misses[self.addr] += 1
            return False
        s = snap(fr)
        for i, (eid, sym, r15, rsp, pre) in enumerate(lst):
            # a Spec row that suspended (BifMul's trap) may come back on another stack position;
            # a process has at most one Spec call in flight, so its ctx alone pairs it
            if r15 == s["regs"]["r15"] and (rsp == s["regs"]["rsp"] or sym in SPEC_ROWS):
                del lst[i]
                fp_word = term_reader()
                fp_cache = {}
                if pre.get("c5") and s["ctx"]:
                    ctx = bytes.fromhex(s["ctx"])
                    c5 = {}
                    for f in pre["c5"]:
                        w = struct.unpack_from("<Q", ctx, CTXOFF[f])[0]
                        c5[f] = {"word": w, "fp": fingerprint(w, fp_word, fp_cache)}
                    s["c5"] = c5
                    s["c5_collected"] = gc_hits.get(s["regs"]["r15"], 0) > pre.get("c5_gc", 0)
                    s["c5_heap"] = heap_bounds(s["regs"]["r15"])
                if pre.get("c21r"):
                    s["c21r"] = [{"word": s["regs"][CSR_REGS[c["csr"]]], "fp": fingerprint(s["regs"][CSR_REGS[c["csr"]]], fp_word, fp_cache)} for c in pre["c21r"]]
                pre_c21 = pre.get("c21") or []
                pre_c10 = pre.get("c10") or []
                slot_word = None
                sp_pre = s["regs"]["rsp"] - 8
                if pre_c21 or pre_c10:
                    slot_addrs = [sp_pre + c["off"] for c in pre_c21] + [sp_pre + c["off"] for c in pre_c10]
                    slot_word = bulk_word_reader(slot_addrs, fp_word)
                if pre.get("c21") or pre.get("c21r"):
                    s["c21_collected"] = gc_hits.get(s["regs"]["r15"], 0) > pre.get("c21_gc", 0)
                    s["c21_heap"] = heap_bounds(s["regs"]["r15"])
                    # the same slots after the call (SP is 8 higher after the return)
                    c21_out = []
                    for c in pre_c21:
                        w = slot_word(sp_pre + c["off"])
                        c21_out.append({"word": w, "fp": fingerprint(w, fp_word, fp_cache)})
                    s["c21"] = c21_out
                if pre.get("c10"):
                    s["c10_collected"] = gc_hits.get(s["regs"]["r15"], 0) > pre.get("c10_gc", 0)
                    s["c10_heap"] = heap_bounds(s["regs"]["r15"])
                    # the same slots after the collection (SP is 8 higher after the return)
                    c10_out = []
                    for c in pre_c10:
                        w = slot_word(sp_pre + c["off"])
                        c10_out.append({"word": w, "fp": fingerprint(w, fp_word, fp_cache)})
                    s["c10"] = c10_out
                    for c, cq in zip(pre_c10, s["c10"]):
                        arm_restore(eid, sp_pre, c, s["regs"]["r15"], cq["word"])
                if sym in SPEC_ROWS:
                    rax = s["regs"]["rax"]
                    if rax == 0x13 and s["ctx"]:
                        ctx = bytes.fromhex(s["ctx"])
                        s["spec_out"] = {"raised": struct.unpack_from("<Q", ctx, CTXOFF["excClass"])[0],
                                         "reason": value(struct.unpack_from("<Q", ctx, CTXOFF["excReason"])[0])}
                    else:
                        s["spec_out"] = {"value": value(rax)}
                    s["spec_blocks"] = spec_blocks.pop(s["regs"]["r15"], [])
                if sym in FUN_ROWS and s["ctx"]:
                    ctx = bytes.fromhex(s["ctx"])
                    fi = pre.get("fun_in", {})
                    nx = fi.get("n", 0)
                    if sym == "rt.ApplyFun" and fi.get("fun", {}).get("kind") == "fun":
                        nx += max(fi["fun"]["header_arity"] - 1, 0)
                    s["fun_out"] = {"rax": s["regs"]["rax"], "rax_sym": where(s["regs"]["rax"]) if s["regs"]["rax"] else None,
                                    "x": x_values(s["ctx"], min(nx, CTX_X_MAX_ARGS), s["regs"]["r15"]),
                                    "excClass": struct.unpack_from("<Q", ctx, CTXOFF["excClass"])[0],
                                    "excReason": value(struct.unpack_from("<Q", ctx, CTXOFF["excReason"])[0]),
                                    "heap_top": s["regs"]["r13"],
                                    "gc": gc_hits.get(s["regs"]["r15"], 0),
                                    "regions": fun_regions(s["regs"]["r15"]), "lit": LIT[0]}
                    if sym == "rt.MakeFun":
                        s["fun_out"]["fun"] = fun_cell(s["regs"]["rax"])
                    else:
                        # {badarity, {Fun, Args}}: the Fun in the reason read as a cell (the decoder
                        # renders funs by kind only), compared with the applied one by C17
                        fw = tuple_elem(tuple_elem(struct.unpack_from("<Q", ctx, CTXOFF["excReason"])[0], 1, 2), 0, 2)
                        s["fun_out"]["reason_fun"] = fun_cell(fw) if fw is not None else None
                # C22 (XEXTRA-PIN-PROBE) at the return; C23 (RowSem.gcAlloc.3) the room GcAlloc leaves
                s["xextra"] = xextra_state(s["regs"]["r15"])
                if pre.get("xx") and s["ctx"]:
                    s["xx"] = xx_state(s["regs"]["r15"], pre["xx"]["arity"], s["ctx"], fp_word, fp_cache)
                if sym == "rt.GcAlloc" and s["ctx"]:
                    s["gc_room"] = {"words": pre["regs"]["rsi"], "heap_top": s["regs"]["r13"],
                                    "heap_limit": struct.unpack_from("<Q", bytes.fromhex(s["ctx"]), CTXOFF["heapLimit"])[0]}
                # C20 (R-RT-SEPARATED, U-RT-SEPARATED): the process's allocations at every return
                s["regions"] = fun_regions(s["regs"]["r15"])
                if s["ctx"]:
                    s["regions"]["young_limit"] = struct.unpack_from("<Q", bytes.fromhex(s["ctx"]), CTXOFF["heapLimit"])[0]
                if LIT[0] is not None:
                    s["off"] = off_chunks(s["regs"]["r15"])
                s["bins"] = bins_state(s["regs"]["r15"])
                ob = s["regions"].get("old")
                if ob is not None:
                    # OffInMem for the old block: its first and last words are readable
                    s["regions"]["old_readable"] = ob[1] <= ob[0] or (rd64(ob[0]) is not None and rd64(ob[1] - 8) is not None)
                if sym in RECV_ROWS:
                    s["mq"] = mq_state(s["regs"]["r15"], fp_word, fp_cache)
                if sym == "rt.RecvWait" and pre.get("rw0") is not None:
                    ctx = s["regs"]["r15"]; i0 = pre["rw0"]
                    s["rw"] = {"polls": rw_polls.get(ctx, [])[i0:]}
                    s["rt"] = rtstate(ctx)
                if sym in RESULT_ROWS:
                    s["rt"] = rtstate(s["regs"]["r15"])
                if sym in RESULT_ROWS and s["ctx"]:
                    # the words RowSem reads the result from (check.py picks which one applies)
                    ctx = bytes.fromhex(s["ctx"])
                    cand = {"rax": s["regs"]["rax"]}
                    for f in ("x0", "excReason"):
                        o = CTXOFF[f]
                        cand[f] = struct.unpack_from("<Q", ctx, o)[0]
                    s["decoded"] = {k: decode(v, (eid, k)) for k, v in cand.items()}
                    s["rax_sym"] = where(s["regs"]["rax"])
                if eid in c18_pre:
                    s["c18"] = c18_leave(eid, s)
                if sym in NC_ROWS and pre.get("c28") is not None:
                    s["c28"] = nc_view(s["regs"]["r15"], s["regs"]["r13"])
                    s["c28_rehash"] = nc_rehash(pre["c28"])
                    s["c28_gc"] = gc_hits.get(s["regs"]["r15"], 0)
                OUT.write(json.dumps({"id": eid, "callee": sym, "ra": self.addr, "site": where(self.addr), "pre": pre, "post": s}) + "\n")
                break
        return False

retbps = {}
spec_blocks, spec_reentries = {}, {}

# B1 (RT-BLOCKING-THUNK): every `recv_wait_impl` run per ctx, [timeout, ignore_msgs, result,
# the fetch_signals calls on its process inside it] (the last two set by its FinishBreakpoint; BLOCK is -2); the RecvWait event keeps the slice between its
# entry and its return (the switches are Process.context_switches, rtstate at both ends).
rw_polls = {}
RW_BLOCK = (1 << 64) - 2

class RwPollFin(gdb.FinishBreakpoint):
    def __init__(self, rec, pid):
        super().__init__(gdb.newest_frame(), internal=True)
        self.rec, self.pid, self.n0 = rec, pid, c12_fetches[pid]
    def stop(self):
        try:
            self.rec[2] = int(gdb.parse_and_eval("$rax")) & MASK
            if self.pid is not None:
                self.rec[3] = c12_fetches[self.pid] - self.n0
        except Exception:
            ERR.write("rw fin\n" + traceback.format_exc()); ERR.flush()
        return False
    def out_of_scope(self):
        pass

class RwPoll(gdb.Breakpoint):
    def stop(self):
        try:
            fr = gdb.selected_frame()
            ctx = int(fr.read_register("rdi")) & MASK
            rec = [int(fr.read_register("rsi")) & MASK, int(fr.read_register("rdx")) & MASK, None, None]
            rw_polls.setdefault(ctx, []).append(rec)
            RwPollFin(rec, rd64(ctx + LAYOUT["id"]) if C12_ON else None)
        except Exception:
            ERR.write("rw poll\n" + traceback.format_exc()); ERR.flush()
        return False

def rw_mark(ctx):
    return len(rw_polls.get(ctx, []))

class SpecBlock(gdb.Breakpoint):
    """C15 (ii): a Spec call in flight that suspends (`beamrt_t2_suspend` from the helper, or the
    legacy thunk's `beamrt_ctx_switch_out`) does so for a reduction trap only: the process's
    `yield_reason` is `Y_YIELD` (1), never a wait or hibernate (R-RT-SpecTrap)."""
    def stop(self):
        try:
            ctx = int(gdb.selected_frame().read_register("rdi")) & MASK
            if any(p[2] == ctx and p[1] in SPEC_ROWS for l in pending.values() for p in l):
                spec_blocks.setdefault(ctx, []).append(yield_reason(ctx))
        except Exception:
            ERR.write('specblock\n' + traceback.format_exc()); ERR.flush()
        return False

class Entry(gdb.Breakpoint):
    def __init__(self, name):
        # The Spec rows' helpers are `os_thunk!`s, which start with `push rbp; mov rbp, rsp`: a
        # breakpoint by name lands after that prologue (gdb's prologue skip on a symbol without
        # debug info), where [rsp] is not the return address. `*name` is the first instruction.
        # rt.ApplyMfa is entered by a tail jump too (ApplyMfaPacked, an export ApplyFun): at its first
        # instruction [rsp] is the compiled call site's return address either way.
        super().__init__(("*" + name) if SYMS[name] in SPEC_ROWS or SYMS[name] in NC_STAR or SYMS[name] in ("rt.ApplyMfa", "rt.Send") or SYMS[name] in RECV_ROWS - {"rt.RecvWait"} else name, internal=True)
        self.callee = SYMS[name]
    def stop(self):
        try:
            return self._stop()
        except Exception:
            ERR.write('entry %s\n' % self.callee + traceback.format_exc()); ERR.flush()
            return False
    def _stop(self):
        if counter[0] >= LIMIT:
            return False
        fr = None
        if self.callee not in SPEC_ROWS:
            fr = gdb.selected_frame()
            rsp = int(fr.read_register("rsp")) & MASK
            raw = rd(rsp, 8)
            if raw is None:
                return False
            ra = struct.unpack("<Q", raw)[0]
            r15 = int(fr.read_register("r15")) & MASK
            if any(p[2] == r15 and p[3] == rsp + 8 for p in pending.get(ra, [])):
                purge_restores(rsp, r15)
                return False
        s = snap(fr)
        rsp = s["regs"]["rsp"]
        raw = rd(rsp, 8) if self.callee in SPEC_ROWS else None
        if self.callee in SPEC_ROWS:
            if raw is None:
                return False
            ra = struct.unpack("<Q", raw)[0]
        if self.callee in SPEC_ROWS and s["ctx"] and where(ra).split(" ")[0].endswith("_thunk"):
            # Called from its native thunk (`beamrt_bif_*_thunk`, `compiled_thunks!` @os_body): the
            # thunk popped the compiled call site's return address into `ctx.saved_pc` and comes back
            # there through `return_to_compiled`; after a trap the helper tail-jumps to
            # `beamrt_t2_suspend` and the resumed call returns there too, never to the thunk.
            s["thunk_ra"] = ra
            ra = struct.unpack_from("<Q", bytes.fromhex(s["ctx"]), CTXOFF["savedPc"])[0]
        counter[0] += 1
        eid = counter[0]
        if ra not in retbps:
            retbps[ra] = Ret(ra)
        fp_word = term_reader()
        fp_cache = {}
        s["sym"] = self.location.lstrip("*")
        if self.callee in SPEC_ROWS:
            r15 = s["regs"]["r15"]
            if any(p[2] == r15 and p[1] in SPEC_ROWS for l in pending.values() for p in l):
                # a re-entry of a call in flight (the resume continuation re-enters the helper at
                # its start after a trap): the answer pairs with the FIRST entry's operands (P1
                # 12-16 03:50; the retry's raw words may be stale after a collection), not these
                counter[0] -= 1
                spec_reentries[r15] = spec_reentries.get(r15, 0) + 1
                if spec_reentries[r15] <= 20:
                    OUT.write(json.dumps({"c15dbg": "reentry", "sym": self.location, "ra": ra, "site": where(ra),
                                          "rsp": rsp, "pending": [[p[0], p[1], a] for a, l in pending.items() for p in l if p[2] == r15]}) + "\n")
                return False
            # beamrt_bif_*(ctx, a, b): the operands are C arguments 1, 2
            s["spec_args"] = [value(s["regs"]["rsi"]), value(s["regs"]["rdx"])]
        if self.callee == "rt.Send":
            # beamrt_send_thunk(ctx, dest, msg)
            s["args"] = [decode(s["regs"][r], (eid, "arg%d" % i)) for i, r in enumerate(("rsi", "rdx"))]
        if self.callee in RECV_ROWS:
            s["mq"] = mq_state(s["regs"]["r15"], fp_word, fp_cache)
        if self.callee == "rt.RecvWait":
            s["rw0"] = rw_mark(s["regs"]["r15"])
            s["rt"] = rtstate(s["regs"]["r15"])
        if self.callee in RESULT_ROWS:
            s["rt"] = rtstate(s["regs"]["r15"])
            if self.callee == "thunk.bifDirect":
                # beamrt_call_bif_direct(ctx, key, arg0, arg1, arg2): the BIF's arguments are C
                # arguments 2..4, not the x registers (those hold whatever the caller left there).
                # All three are recorded; a BIF of arity n has only the first n, and readers take
                # [:n] with n from the BIF id (check.py rt_note; undecided when the id is unknown).
                s["args"] = [decode(s["regs"][r], (eid, "arg%d" % i)) for i, r in enumerate(("rdx", "rcx", "r8"))]
            elif s["ctx"]:
                # applyMfaPacked: the packed arity (rsi bits 32..47) names the arguments
                s["args"] = args_of(s["ctx"], (s["regs"]["rsi"] >> 32) & 0xFFFF, s["regs"]["r15"], eid)
            # argument rows (`ARG_ADMITTED`, check.py `arg_rows`): the first ARG_PATS (2) argument
            # words, each with the first element of a 2-tuple (`ArgPat::Pair`), read at the call
            if self.callee == "thunk.bifDirect":
                s["argw"] = [arg_shallow(s["regs"][r]) for r in ("rdx", "rcx")]
            elif s["ctx"]:
                s["argw"] = [arg_shallow(struct.unpack_from("<Q", bytes.fromhex(s["ctx"]), CTXOFF["x%d" % i])[0]) for i in range(2)]
            if self.callee == "thunk.applyMfaPacked" and s["ctx"]:
                ar = (s["regs"]["rsi"] >> 32) & 0xFFFF
                if ar > 16:
                    s["xx"] = xx_state(s["regs"]["r15"], ar, s["ctx"], fp_word, fp_cache)
        if self.callee in FUN_ROWS and s["ctx"]:
            a1, a2, a3 = s["regs"]["rsi"], s["regs"]["rdx"], s["regs"]["rcx"]
            # MakeFun(ctx, xentry, arity, nfree): nfree captures; ApplyFun(ctx, Fun, Arity);
            # ApplyMfa(ctx, M, F, Arity): x0..x(Arity-1)
            n = a3 if self.callee in ("rt.MakeFun", "rt.ApplyMfa") else a2
            s["fun_in"] = {"a1": a1, "a2": a2, "a3": a3, "x": x_values(s["ctx"], min(n, CTX_X_MAX_ARGS), s["regs"]["r15"]),
                           # the heap top is the heap register (r13, `arch.heapReg`) at the call and at
                           # the return, as the row reads it: ctx.heapTop is only what the last runtime
                           # call stored back, so compiled-code allocations since then would read as the
                           # row's own
                           "n": n, "heap_top": s["regs"]["r13"],
                           "gc": gc_hits.get(s["regs"]["r15"], 0), "a1_sym": where(a1) if self.callee == "rt.MakeFun" else None}
            if self.callee == "rt.ApplyFun":
                s["fun_in"]["fun"] = fun_cell(a1)
                s["fun_in"]["args_dec"] = args_of(s["ctx"], a2, s["regs"]["r15"])
                s["fun_in"]["fun_value"] = value(a1)
            if self.callee == "rt.ApplyMfa":
                s["fun_in"]["m_value"], s["fun_in"]["f_value"] = value(a1), value(a2)
        if self.callee == "rt.BifCmp":
            # C29 (U-RT-BIFCMP): beamrt_bif_cmp_thunk(ctx, a, b, exact): the operands as values
            # (cmpval.py, compared with compareTerm / exactEq at the return) and as node kinds
            # (FullRepr, as C9), read at the call
            s["bifcmp"] = {"exact": s["regs"]["rcx"],
                           "a": cmpval.tree(s["regs"]["rsi"], fp_word, rd, DEC_LIMIT),
                           "b": cmpval.tree(s["regs"]["rdx"], fp_word, rd, DEC_LIMIT),
                           "da": decode(s["regs"]["rsi"], (eid, "a")), "db": decode(s["regs"]["rdx"], (eid, "b"))}
        if self.callee == "rt.Raise":
            # beamrt_raise_thunk(ctx, class, reason): the reason, for C32
            s["reason"] = decode(s["regs"]["rdx"], (eid, "reason"))
        purge_restores(rsp, s["regs"]["r15"])
        s["xextra"] = xextra_state(s["regs"]["r15"])
        walk = None
        if self.callee in COLLECTING:
            # C5 relocated: the ctx exception fields a collection may move, compared as terms
            if s["ctx"]:
                ctx = bytes.fromhex(s["ctx"])
                c5 = {}
                for f in ("excReason", "excTrace"):
                    w = struct.unpack_from("<Q", ctx, CTXOFF[f])[0]
                    c5[f] = {"word": w, "fp": fingerprint(w, fp_word, fp_cache)}
                s["c5"] = c5
                s["c5_heap"] = heap_bounds(s["regs"]["r15"])
                s["c5_gc"] = gc_hits.get(s["regs"]["r15"], 0)
            sp0 = rsp
            walk = walk_frame_chain(ra, lambda o: fp_word(sp0 + o), 8, max(FRAME_CAP + 1, C18_DEPTH))
            frames = walk["frames"]
            c21_specs = []
            c21_other = 0
            c21_truncated = walk["c21_truncated"]
            regs_kr = []
            roots = []
            if frames is not None:
                c21_frames = frames[:FRAME_CAP]
                for d, (r, sp_f, _mask) in enumerate(c21_frames):
                    for (lk, rk, sl) in r[2]:
                        if lk == 1:
                            if rk == 0:
                                c21_specs.append((d, sp_f + sl))
                            elif rk > 0:
                                c21_other += 1
                regs_kr = _csr_reg_roots_from_frames(c21_frames)
                roots = _csr_caller_roots_from_frames(frames[:64])
            slot_addrs = [sp0 + off for (_d, off) in c21_specs] + [sp0 + off for (_k, off, _j, _ro) in roots]
            slot_word = bulk_word_reader(slot_addrs, fp_word) if slot_addrs else fp_word
            if c21_specs or c21_other or c21_truncated:
                # tagged-term slots are compared as terms; raw heap pointers and match bases counted
                s["c21_heap"] = heap_bounds(s["regs"]["r15"])
                s["c21_gc"] = gc_hits.get(s["regs"]["r15"], 0)
                c21_out = []
                for (d, off) in c21_specs:
                    w = slot_word(sp0 + off)
                    c21_out.append({"depth": d, "off": off, "word": w, "fp": fingerprint(w, fp_word, fp_cache)})
                s["c21"] = c21_out
                s["c21_other"] = c21_other
                s["c21_truncated"] = c21_truncated
            regs_k = [k for (k, rk) in regs_kr if rk == 0]
            if any(rk != 0 for (_, rk) in regs_kr):
                s["c21_other"] = s.get("c21_other", 0) + sum(1 for (_, rk) in regs_kr if rk != 0)
            if regs_k:
                s.setdefault("c21_heap", heap_bounds(s["regs"]["r15"]))
                s.setdefault("c21_gc", gc_hits.get(s["regs"]["r15"], 0))
                s["c21r"] = [{"csr": k, "word": s["regs"][CSR_REGS[k]], "fp": fingerprint(s["regs"][CSR_REGS[k]], fp_word, fp_cache)} for k in regs_k]
            if roots:
                s["c10_heap"] = heap_bounds(s["regs"]["r15"])
                s["c10_gc"] = gc_hits.get(s["regs"]["r15"], 0)
                c10_out = []
                for (k, off, j, ra_off) in roots:
                    w = slot_word(sp0 + off)
                    c10_out.append({"csr": k, "off": off, "depth": j, "word": w, "raoff": ra_off,
                                    "fp": fingerprint(w, fp_word, fp_cache)})
                s["c10"] = c10_out
        if any(p[2] == s["regs"]["r15"] and p[3] == rsp + 8 for p in pending.get(ra, [])):
            counter[0] -= 1
            return False  # same call reached a second entry symbol (thunk -> helper tail jump)
        if self.callee in COLLECTING and self.callee not in SPEC_ROWS:
            s["c18"] = c18_enter(eid, s, ra, walk=walk)
        if self.callee in NC_ROWS:
            s["c28"] = nc_view(s["regs"]["r15"], s["regs"]["r13"]) if C28_ON else None
            s["c28_gc"] = gc_hits.get(s["regs"]["r15"], 0)
        pending.setdefault(ra, []).append((eid, self.callee, s["regs"]["r15"], rsp + 8, s))
        return False

# C12 (exit signals as the environment's end, lead 12-15 12:01): every pending exit is set inside
# `beamrt::scheduler::fetch_signals` (the machine takes the exit signal there), and a killed
# compiled process's last runtime entry is one of the rows that suspend. The probe records, per
# process (`Process.id`): each fetch_signals call that sets pending_exit (with its caller), any
# change of pending_exit between two fetches, every consumption of a pending exit
# (mark_exit / exit_helper / die_now) and the last runtime entry its compiled code called.
C12_ON = LAYOUT is not None and "pending_exit" in LAYOUT and "id" in LAYOUT
c12_last_pe, c12_set_in_fetch, c12_last_entry = {}, {}, {}
c12_last_arg = {}
c12_fetches = collections.Counter()
C12_NONE = []

def c12_pid(p):
    return rd64(p + LAYOUT["id"])

def c12_pe(p):
    b = rd(p + LAYOUT["pending_exit"], LAYOUT["pending_exit_bytes"])
    return b.hex() if b else None

def c12_caller():
    try:
        f = gdb.newest_frame().older()
        return f.name() if f is not None and f.name() else "?"
    except Exception:
        return "?"

def c12_bt():
    try:
        return gdb.execute("bt 20", to_string=True)
    except Exception as e:
        return "bt failed: %s" % e

class C12Fin(gdb.FinishBreakpoint):
    def __init__(self, p, pre, caller):
        super().__init__(gdb.newest_frame(), internal=True)
        self.p, self.pre, self.caller = p, pre, caller
    def stop(self):
        try:
            pid, now = c12_pid(self.p), c12_pe(self.p)
            c12_last_pe[pid] = now
            if now != self.pre:
                c12_set_in_fetch[pid] = now
                OUT.write(json.dumps({"c12": {"pid": pid, "caller": self.caller,
                                              "last_entry": c12_last_entry.get(pid),
                                              "last_arg": c12_last_arg.get(pid)}}) + "\n")
        except Exception:
            ERR.write("c12 fin\n" + traceback.format_exc()); ERR.flush()
        return False
    def out_of_scope(self):
        pass

class C12Fetch(gdb.Breakpoint):
    def stop(self):
        try:
            p = int(gdb.parse_and_eval("$rdi")); pid, pre = c12_pid(p), c12_pe(p)
            c12_fetches[pid] += 1
            if not C12_NONE:
                C12_NONE.append(pre)  # the first fetch of the first process: nothing pending
            if pid in c12_last_pe and pre != c12_last_pe[pid] and pre != C12_NONE[0]:
                OUT.write(json.dumps({"c12between": {"pid": pid, "pe": pre, "bt": c12_bt()}}) + "\n")
            C12Fin(p, pre, c12_caller())
        except Exception:
            ERR.write("c12 fetch\n" + traceback.format_exc()); ERR.flush()
        return False

class C12Consume(gdb.Breakpoint):
    def stop(self):
        try:
            p = int(gdb.parse_and_eval("$rdi")); pid, v = c12_pid(p), c12_pe(p)
            if C12_NONE and v != C12_NONE[0] and c12_set_in_fetch.get(pid) != v:
                OUT.write(json.dumps({"c12between": {"pid": pid, "pe": v, "consumed_at": self.location, "bt": c12_bt()}}) + "\n")
        except Exception:
            ERR.write("c12 consume\n" + traceback.format_exc()); ERR.flush()
        return False

class C12Entry(gdb.Breakpoint):
    def __init__(self, sym, key):
        super().__init__("'%s'" % sym, internal=True)
        self.key = key
    def stop(self):
        try:
            pid = c12_pid(int(gdb.parse_and_eval("$r15")))
            c12_last_entry[pid] = self.key
            # the builtin behind a dispatch thunk (CallBifDirect: the BIF key, ApplyMfaPacked: the
            # packed m/f/a), for check.py's combined suspends (thunk row or builtin row)
            c12_last_arg[pid] = int(gdb.parse_and_eval("(unsigned long)$rsi")) if self.key in ("CallBifDirect", "ApplyMfaPacked") else None
        except Exception:
            pass
        return False

def c12_entry_keys():
    """Runtime entry symbol -> NativeThunk key, from `native_thunks!` (abi_names/native_thunk.rs):
    the thunk and its exported helper."""
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/abi_names/native_thunk.rs")
    out = {}
    for m in re.finditer(r"^\s*(\w+) => (beamrt_\w+)(?:, \w+::(\w+))?;", open(src).read(), re.M):
        out[m.group(2)] = m.group(1)
        if m.group(3) and m.group(3).startswith("beamrt_"):
            out[m.group(3)] = m.group(1)
    return out

gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("set breakpoint pending on")
gdb.execute("set print thread-events off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti")
inf = gdb.selected_inferior()
code_start = int(gdb.parse_and_eval("(unsigned long)&beamc_code_start"))
CODE_START = code_start
try:
    EXE_MAP = exe_mapping()
except Exception as e:
    ERR.write("C31: no executable mapping (%s)\n" % e); ERR.flush()
OUT.write(json.dumps({"meta_c31": {"exe_map": EXE_MAP}}) + "\n")
OUT.write(json.dumps({"meta": {"code_start": code_start}}) + "\n")
# PROBE_CERT_IMAGE (twin.sh, C30 on a certified image): the link drops every runtime entry the
# program never calls, so an entry symbol that does not resolve is left out (listed in
# `meta_cert_absent`), not an error; elsewhere a missing entry stays a probe error
CERT_IMAGE = bool(os.environ.get("PROBE_CERT_IMAGE"))
def _entry(name):
    try:
        return Entry(name)
    except gdb.error:
        if not CERT_IMAGE:
            raise
        return None
_entries = [_e for _e in (_entry(n) for n in SYMS) if _e is not None]
if CERT_IMAGE:
    _absent = sorted(n for n in SYMS if not any(b.location.lstrip("*") == n and not b.pending and b.locations for b in _entries))
    OUT.write(json.dumps({"meta_cert_absent": _absent}) + "\n")
    _entries = [b for b in _entries if not b.pending and b.locations]
if LITAREAS is not None:
    XEntry("*beamrt_call_xentry", internal=True)  # first instruction: rdi is still ctx
# every row's entry symbol must resolve (after `starti` the static executable's symbols are loaded:
# a pending breakpoint means the symbol is gone; a row silently unprobed would read as clean)
_missing = [b.location for b in _entries if b.pending or not b.locations]
if _missing:
    ERR.write("probe: entry symbols not found: %s\n" % ", ".join(_missing)); ERR.flush()
# `beamrt::gc::collect_inner` must be found: without it no collection is ever seen and C10's
# stale-root rule never fires (a probe error, run.sh exits 2)
try:
    _bp = GcCount("beamrt::gc::collect_inner", internal=True)
    if _bp.pending or not _bp.locations:
        ERR.write("C10: beamrt::gc::collect_inner not found (breakpoint pending)\n"); ERR.flush()
except Exception as e:
    ERR.write("C10: no breakpoint on beamrt::gc::collect_inner (%s)\n" % e); ERR.flush()
SIGNAL_FUNS = []
try:
    # by linkage name from the symbol table (the probed program has no debug info)
    import subprocess
    _nm = subprocess.run(["nm", gdb.current_progspace().filename], capture_output=True, text=True).stdout
    SIGNAL_FUNS = sorted({p[2] for p in (l.split() for l in _nm.splitlines())
                          if len(p) == 3 and p[1] in "tT" and
                          re.search(r"6beamrt9scheduler\d+send|11SignalQueue4push", p[2])})
except Exception as e:
    ERR.write("C11: listing the send functions failed (%s)\n" % e); ERR.flush()
for _f in SIGNAL_FUNS:
    try:
        _sb = SigCount("'%s'" % _f, internal=True)
        if not _sb.pending and _sb.locations:
            SIGNALS_ON[0] = True
    except Exception:
        pass
OUT.write(json.dumps({"meta_signals": SIGNAL_FUNS}) + "\n")
if C12_ON:
    try:
        import subprocess
        _nm = [l.split() for l in subprocess.run(["nm", gdb.current_progspace().filename], capture_output=True, text=True).stdout.splitlines()]
        _names = {p[2] for p in _nm if len(p) == 3 and p[1] in "tT"}
        _fetch = sorted(n for n in _names if re.search(r"6beamrt9scheduler13fetch_signals$", n))
        if not _fetch:
            ERR.write("C12: fetch_signals has no symbol of its own\n"); ERR.flush()
        OUT.write(json.dumps({"meta_c12": {"fetch": len(_fetch)}}) + "\n")
        for _n in _fetch:
            C12Fetch("'%s'" % _n, internal=True)
        for _n in sorted(n for n in _names if re.search(r"6beamrt9scheduler(9mark_exit|11exit_helper|7die_now)$", n)):
            C12Consume("'%s'" % _n, internal=True)
        for _sym, _key in sorted(c12_entry_keys().items()):
            if _sym in _names:
                C12Entry(_sym, _key)
    except Exception as e:
        ERR.write("C12: setup failed (%s)\n" % e); ERR.flush()
try:
    import subprocess
    _rw = sorted(l.split()[2] for l in subprocess.run(["nm", gdb.current_progspace().filename], capture_output=True, text=True).stdout.splitlines()
                 if len(l.split()) == 3 and l.split()[1] in "tT" and re.search(r"7exports14recv_wait_impl", l.split()[2]))
    for _n in _rw:
        RwPoll("'%s'" % _n, internal=True)
    OUT.write(json.dumps({"meta_b1": {"recv_wait_impl": len(_rw)}}) + "\n")
except Exception as e:
    ERR.write("B1: setup failed (%s)\n" % e); ERR.flush()
for _sb in ("beamrt_t2_suspend", "beamrt_ctx_switch_out"):
    try:
        SpecBlock(_sb, internal=True)
    except Exception as e:
        ERR.write("C15: no breakpoint on %s (%s)\n" % (_sb, e)); ERR.flush()
while True:
    try:
        gdb.execute("continue")
    except gdb.error as e:
        ERR.write('continue: %s\n' % e); break
    if not inf.is_valid() or inf.pid == 0 or not inf.threads():
        break
# return breakpoints hit with nothing to pair (the prologue continuation of a grow call)
OUT.write(json.dumps({"meta_ret_misses": {where(a): n for a, n in ret_misses.most_common(8)}}) + "\n")
# unmatched entries (no return seen: exit, restart, or process never resumed)
OUT.write(json.dumps({"c10abandoned": abandoned[0] + len(restores)}) + "\n")
for ra, lst in pending.items():
    for (eid, sym, r15, rsp, pre) in lst:
        OUT.write(json.dumps({"id": eid, "callee": sym, "ra": ra, "site": where(ra), "pre": pre, "post": None}) + "\n")
OUT.close()
