"""gdb -q -batch -x probe.py --args <exe built with --keep-symbols>   (env PROBE_OUT, PROBE_ERR)
External probe: breakpoints at the entries of the five MachEv rows and at each return address;
one JSON line per call with the registers, ProcessCtx words and stack top before and after."""
import collections, gdb, hashlib, json, os, re, struct, traceback, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import keycanon  # noqa: E402  (map keys as values, `ks.Nodup`; no gdb, unit-tested)
from scopes import pterm_store  # noqa: E402  (what a process's scope holds)
import cmpval  # noqa: E402  (C29: BifCmp operands as values, compareTerm / exactEq; no gdb, unit-tested)
import mqstate  # noqa: E402  (C34: the message queue; no gdb)
import procroots  # noqa: E402  (C36: the roots outside the stack and ctx; no gdb)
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
    # an export fun jump into its twin `apply_mfa_or_arg_row`, which is not probed, so an rt.ApplyMfa
    # event is a compiled call of the thunk.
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
    # C37 (U-RT-EXC-PRIMS): the calls of a handler's GetException and ReRaise only (excprim.py); the descriptor tells
    "beamrt_prim_thunk": "rt.Prim",
    # C38 (R-RT-ROW-DATA, bs_match): differential probe for the two bs_match thunks (bsmatch.py)
    "beamrt_bs_start_match_thunk": "rt.BsStartMatch",
    "beamrt_bs_match_thunk": "rt.BsMatch",
}
RECV_ROWS = {"rt.RecvPeek", "rt.RecvNext", "rt.RecvRemove", "rt.RecvWait"}
# C28 (R-RT-NC-VIEW): the checker's non-collecting barriers (`B_BIFCMP`, `B_ADD`, `B_SUB`, certcheck_mach.rs), rows
# rows.json does not carry: C28 / C20 / C22 / C24 only (nc_rows.py, one list with check.py)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nc_rows import NC_BARRIERS as _NCB  # noqa: E402
import frames as FRAMES  # noqa: E402
SYMS.update({sym: callee for callee, sym in _NCB.values()})
NC_STAR = {callee for callee, _ in _NCB.values()}
REGS_BY_NO = {0: "rax", 1: "rcx", 2: "rdx", 3: "rbx", 4: "rsp", 5: "rbp", 6: "rsi", 7: "rdi", 8: "r8", 9: "r9", 10: "r10", 11: "r11", 12: "r12", 13: "r13", 14: "r14", 15: "r15"}
REGS = ["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15","rip"]
import bsmatch  # noqa: E402  (C38: bs_match thunks and OP_BS_* prims; no gdb)
import bscreate  # noqa: E402  (C40: BsCreateBin; no gdb)
import excprim  # noqa: E402  (C37: GetException / ReRaise; no gdb)
import mapprim  # noqa: E402  (C39: HasMapFields / MapGetElements / MapPutAssoc / MapPutExact; no gdb)
import funcells  # noqa: E402  (C16 / C17 / C25 / C26: what the calls on funs read; no gdb)
# C22 (XEXTRA-PIN-PROBE): ProcessCtx.x_extra and its buffer (funcells.py)
from funcells import CTX_BYTES, CTX_OFF_X_EXTRA, CTX_X_MAX_ARGS, FUN_ROWS, HDR, X_EXTRA_COUNT, fun_regions, value, xx_state  # noqa: E402

def xextra_state(ctx):
    """The x_extra pin and a digest of its 240-word buffer, with the Process's stack_lo (layout.py)."""
    import hashlib
    xe = rd64(ctx + CTX_OFF_X_EXTRA)
    lo = rd64(ctx + LAYOUT["stack_lo"]) if LAYOUT is not None and "stack_lo" in LAYOUT else None
    buf = rd(xe, 8 * X_EXTRA_COUNT) if xe else None
    return {"x_extra": xe, "stack_lo": lo, "buf": hashlib.sha1(buf).hexdigest() if buf is not None else None}
_ROWS = json.load(open(os.environ.get("PROBE_ROWS", os.path.join(os.path.dirname(os.path.abspath(__file__)), "rows.json"))))
CTXOFF = _ROWS["abi"]["ctxOff"]
STACK_BYTES = int(os.environ.get("PROBE_STACK", "512"))
MASK = (1 << 64) - 1
inf = None
pending = {}
counter = [0]
symcache = {}
LIMIT = int(os.environ.get("PROBE_LIMIT", "200000"))

_U64_LIMIT = 1 << 64
_OOB_SEEN = set()
_OOB_CTX = [None]
_DIRECT_BIFS = None

def _load_direct_bifs():
    global _DIRECT_BIFS
    if _DIRECT_BIFS is None:
        p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/abi_names/direct_bif.rs")
        try:
            src = open(p).read()
        except OSError:
            _DIRECT_BIFS = {}
        else:
            _DIRECT_BIFS = {int(m.group(1)): ("%s:%s" % (m.group(2), m.group(3)), int(m.group(4)))
                            for m in re.finditer(r'(\d+) => "([^"]+)", "([^"]+)", (\d+);', src)}
    return _DIRECT_BIFS

def _bif_diag(callee, key, slot):
    if callee == "thunk.bifDirect" and key is not None:
        bif_id = key >> 20
        info = _load_direct_bifs().get(bif_id)
        bif_desc = ("key=%#x bif_id=%d bif=%s/%d" % (key, bif_id, info[0], info[1])
                    if info is not None else "key=%#x bif_id=%d bif=?" % (key, bif_id))
    elif key is not None:
        bif_desc = "key=%#x" % key
    else:
        bif_desc = "bif=-"
    return (callee, bif_desc, slot)

def _report_oob(addr, n):
    ctx = _OOB_CTX[0]
    if ctx is None:
        return
    callee, bif_desc, slot, w, nested = ctx
    dedup = (callee, bif_desc, slot, nested, w, addr, n)
    if dedup in _OOB_SEEN:
        return
    _OOB_SEEN.add(dedup)
    sys.stderr.write(
        "probe: oob64 callee=%s %s slot=%s nested=%s w=%#x addr=%#x n=%d\n"
        % (callee, bif_desc, slot, nested, w, addr, n)
    )
    sys.stderr.flush()

def rd(addr, n):
    if addr < 0 or n < 0 or addr + n > _U64_LIMIT:
        _report_oob(addr, n)
        return None
    try:
        return bytes(inf.read_memory(addr, n))
    except OverflowError:
        _report_oob(addr, n)
        return None
    except gdb.MemoryError:
        return None

def snap(fr, marks):
    if fr is None:
        fr = gdb.selected_frame()
    r = {k: int(fr.read_register(k)) & MASK for k in REGS}
    ctx = rd(r["r15"], CTX_BYTES)
    marks.update(FRAMES.return_marks(r["r15"]))
    stk = FRAMES.logical_stack(rd(r["rsp"], STACK_BYTES), r["rsp"], marks)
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

def decode(w, label=None, diag=None):
    """Kinds of the nodes of the term `w` stands for: {"kinds": [[kind, nested], ...] (deduplicated),
    "truncated": more than DEC_LIMIT nodes or an unreadable word}."""
    raw_word = term_reader()
    def plain_word(a, raw=raw_word):
        if a < 0 or a + 8 > _U64_LIMIT:
            _report_oob(a, 8)
            return None
        return raw(a)
    word, rdk = plain_word, rd
    callee, bif_desc, slot = diag if diag is not None else (None, "bif=-", label[1] if label is not None else None)
    kinds, work, n, trunc, exports = set(), [(w, False)], 0, False, set()
    maps, words, blobs = [], set(), []
    if MAPS_OUT is not None and label is not None:
        # every word and byte range the decoder reads
        def word(a, plain=plain_word):
            words.add(a)
            return plain(a)
        def rdk(a, k):
            blobs.append((a, k))
            return rd(a, k)
    try:
        return _decode_walk(w, label, callee, bif_desc, slot, plain_word, word, rdk,
                            kinds, work, n, trunc, exports, maps, words, blobs)
    finally:
        _OOB_CTX[0] = None

def _decode_walk(w, label, callee, bif_desc, slot, plain_word, word, rdk,
                 kinds, work, n, trunc, exports, maps, words, blobs):
    while work:
        w, nested = work.pop()
        _OOB_CTX[0] = (callee, bif_desc, slot, w, nested)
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

def yield_reason(ctx):
    """`Process::yield_reason` of the process whose ctx is `ctx` (`from_ctx`: same address)."""
    if LAYOUT is None or "yield_reason" not in LAYOUT:
        return None
    return rd64(ctx + LAYOUT["yield_reason"])
COLLECTING = {k for k, v in _ROWS["rows"].items() if v["collects"]} | {k for k, v in _ROWS["others"].items() if v["collects"]}

import termfp  # noqa: E402
from termfp import fingerprint, term_reader  # noqa: E402
termfp.rd, termfp.rd64, termfp.DEC_LIMIT = rd, rd64, DEC_LIMIT

# The StackMap (sm.json from sm-dump, PROBE_SM) and the frames read by it: frames.py, set up once the program is loaded
FRAMES.SM = {r[0]: r for r in json.load(open(os.environ["PROBE_SM"]))["rows"]} if os.environ.get("PROBE_SM") else None
FRAMES.rd, FRAMES.rd64, FRAMES.PUSH, FRAMES.HEAP_TOP = rd, rd64, _ROWS["arch"]["raPush"], CTXOFF["heapTop"]
CODE_START = None

# C10, the restore: frames.py says what is armed; one-shot breakpoints at the frames' return addresses
CSR_REGS = [REGS_BY_NO[r] for r in _ROWS["arch"]["csrs"]]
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
            for r in FRAMES.restored(self.addr, rsp, ctx, lambda k: int(fr.read_register(CSR_REGS[k])) & MASK, fingerprint):
                OUT.write(json.dumps({"c10restore": r}) + "\n")
        except Exception:
            ERR.write('restore %x\n' % self.addr + traceback.format_exc()); ERR.flush()
        return False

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
FRAMES.LAYOUT = funcells.LAYOUT = LAYOUT
funcells.rd, funcells.rd64, funcells.where, funcells.decode, funcells.CTXOFF, funcells.DEC_LIMIT = rd, rd64, where, decode, CTXOFF, DEC_LIMIT

heap_bounds = FRAMES.heap_bounds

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

def pterm_slots(snap, current):
    """A draining snapshot has only its undrained prefix, with its original len."""
    n, entries = rd64(snap + LAYOUT["pterm_slots_len"]), rd64(snap + LAYOUT["pterm_len"])
    sz = LAYOUT["pterm_slot_bytes"]
    if n is None or n > C28_MAX:
        return None
    t = rd(rd64(snap + LAYOUT["pterm_slots_ptr"]), n * sz) if n else b""
    if t is None:
        return None
    tags = t[LAYOUT["pterm_slot_tag"]::sz]
    arcs = [("pterm", struct.unpack_from("<Q", t, i * sz + LAYOUT["pterm_slot_slab"])[0]) for i, tag in enumerate(tags) if tag < 2]
    if entries is None or len(arcs) > entries or (current and len(arcs) != entries) or any(tag > 2 for tag in tags):
        return None
    return arcs

def pterm_tails(ctx):
    """[kind, address of the storage's `tail` word] of every persistent_term slab the process may hold
    a borrowed term of (`pterm.rs` `borrowable`): none before it has borrowed one; then the slabs of
    the current snapshot or awaiting retirement whose key or value lies in the slab itself ("pterm"),
    and those retired since
    the generation it recorded ("pterm-retired"). None when a part is unreadable, or a thread is
    changing the store or the retired slabs at this stop (what it took out may be in neither)."""
    b = rd(ctx + LAYOUT["literal_borrower"], 1)
    if b is None or b[0] > 1:
        return None
    if not b[0]:
        return []
    scope = rd64(ctx + LAYOUT["scope"])
    sto = pterm_store(LAYOUT, rd64, scope) if scope else None
    if not sto or rd(sto + LAYOUT["pterm_writer"], 4) != bytes(4) or rd(scope + LAYOUT["pterm_retired_lock"], 4) != bytes(4):
        return None
    seen, snap = rd64(ctx + LAYOUT["literal_generation"]), rd64(sto + LAYOUT["pterm_ptr"])
    if seen is None or not snap:
        return None
    arcs = pterm_slots(snap, True)
    tag = rd64(sto + LAYOUT["pterm_cleanup_tag"])
    if arcs is None or tag not in (0, 1, 2):
        return None
    if tag != 2:
        clear = rd(sto + LAYOUT["pterm_clear"], 1)
        removed = rd64(sto + LAYOUT["pterm_removed"])
        if clear not in (b"\x00", b"\x01") or removed is None:
            return None
        if clear[0]:
            old = rd64(sto + LAYOUT["pterm_old"])
            pending = pterm_slots(old, False) if old else None
            if pending is None:
                return None
            arcs.extend(pending)
        elif removed:
            arcs.append(("pterm", removed))
    m, sz = rd64(scope + LAYOUT["pterm_retired_len"]), LAYOUT["pterm_retired_bytes"]
    if m is None or m > C28_MAX:
        return None
    t = rd(rd64(scope + LAYOUT["pterm_retired_ptr"]), m * sz) if m else b""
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
    return mqstate.mq_state(ctx, LAYOUT, rd, rd64, THE_NON_VALUE, C28_MAX, lambda w: fingerprint(w, word, fp_cache))

def lists_of(ctx, word, fp_cache):
    return None if LAYOUT is None else procroots.read(ctx, LAYOUT, rd, rd64, THE_NON_VALUE, lambda w: fingerprint(w, word, fp_cache))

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
funcells.APPLY = funcells.apply_atoms(os.environ.get("PROBE_GLOBALS"))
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

def pending_exit_hex(ctx):
    """Hex bytes of Process.pending_exit when LAYOUT names it, else None."""
    if LAYOUT is None or "pending_exit" not in LAYOUT:
        return None
    pb = rd(ctx + LAYOUT["pending_exit"], LAYOUT["pending_exit_bytes"])
    return pb.hex() if pb is not None else None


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
        st["pterm_retired_gen"] = rd64(rd64(ctx + LAYOUT["scope"]) + LAYOUT["pterm_retired_gen"])
    bias = CODE_START - GLOBALS["beamc_code_start"] if "beamc_code_start" in GLOBALS else None
    if bias is not None:
        if "ets_next_tid" in GLOBALS:
            st["ets_next_tid"] = rd64(GLOBALS["ets_next_tid"] + bias)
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
        marks = {}
        s = snap(fr, marks)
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
                sp_pre = s["regs"]["rsp"] - 8  # SP is 8 higher after the return
                s.update(FRAMES.roots_leave(pre, sp_pre, lambda k: s["regs"][CSR_REGS[k]], fp_word, lambda w: fingerprint(w, fp_word, fp_cache)))
                if "c36" in pre:
                    s["c36"] = procroots.stale(pre["c36"], lists_of(s["regs"]["r15"], fp_word, fp_cache))
                for c21 in [k for k in ("c21", "c10", "c36") if k in s]:
                    s[c21 + "_collected"] = gc_hits.get(s["regs"]["r15"], 0) > pre.get(c21 + "_gc", 0)
                    s[c21 + "_heap"] = heap_bounds(s["regs"]["r15"])
                for c, cq in zip(pre.get("c10") or [], s.get("c10") or []):
                    ra = FRAMES.arm_restore(eid, sp_pre, c, s["regs"]["r15"], cq["word"], marks)
                    if ra is not None and ra not in restore_bps:
                        restore_bps[ra] = Restore(ra)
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
                    s["fun_out"] = funcells.fun_out(sym, pre.get("fun_in", {}), s["regs"]["rax"], s["regs"]["r15"], s["ctx"],
                                                    s["regs"]["r13"], gc_hits.get(s["regs"]["r15"], 0), LIT[0])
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
                if sym == "rt.Prim" and s["ctx"]:
                    if "bs_prim" in pre:
                        _gc = gc_hits.get(s["regs"]["r15"], 0)
                        _mc = pre["bs_prim"].get("x0") if _gc == pre["bs_prim"]["gc"] else None
                        s["bs_prim"] = bsmatch.prim_side(s["ctx"], CTXOFF, rd, _gc, pending_exit_hex(s["regs"]["r15"]), mc_word=_mc)
                    elif "map_prim" in pre:
                        s["map_prim"] = mapprim.side(s["ctx"], CTXOFF, rd, gc_hits.get(s["regs"]["r15"], 0))
                    elif "bs_create" in pre:
                        s["bs_create"] = bscreate.side(s["ctx"], CTXOFF, rd, gc_hits.get(s["regs"]["r15"], 0), pending_exit_hex(s["regs"]["r15"]))
                    else:
                        s["prim"] = excprim.side(s["ctx"], CTXOFF, rd, lambda w: fingerprint(w, fp_word, fp_cache), decode)
                        s["prim"]["gc"] = gc_hits.get(s["regs"]["r15"], 0)
                if sym in ("rt.BsStartMatch", "rt.BsMatch") and s["ctx"]:
                    s["bs"] = bsmatch.thunk_side(s["ctx"], CTXOFF, pre["regs"]["rsi"], rd, gc_hits.get(s["regs"]["r15"], 0), pending_exit_hex(s["regs"]["r15"]))
                if eid in FRAMES.c18_pre:
                    if marks:
                        FRAMES.marked_walk(self.addr, sp_pre, fp_word, marks)
                    s["c18"] = FRAMES.c18_leave(eid, s["regs"]["rsp"], marks)
                if sym in NC_ROWS and pre.get("c28") is not None:
                    s["c28"] = nc_view(s["regs"]["r15"], s["regs"]["r13"])
                    s["c28_rehash"] = nc_rehash(pre["c28"])
                    s["c28_gc"] = gc_hits.get(s["regs"]["r15"], 0)
                OUT.write(json.dumps({"id": eid, "callee": sym, "ra": self.addr, "site": where(self.addr), "pre": pre, "post": s}) + "\n")
                break
        return False

retbps = {}
spec_blocks, spec_reentries = {}, {}

# B1 (RT-BLOCKING-THUNK): every `recv_wait_impl` run per ctx, [timeout, result,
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
            self.rec[1] = int(gdb.parse_and_eval("$rax")) & MASK
            if self.pid is not None:
                self.rec[2] = c12_fetches[self.pid] - self.n0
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
            rec = [int(fr.read_register("rsi")) & MASK, None, None]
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

PRIM_OPS = [None]
def prim_op(desc):
    """The opcode of descriptor `desc` in the image's primitive table (read from the image, not through the runtime)."""
    if PRIM_OPS[0] is None:
        PRIM_OPS[0] = excprim.prim_ops(rd, int(gdb.parse_and_eval("(unsigned long)&beamc_prim_table")))
        if PRIM_OPS[0] is None:
            raise RuntimeError("beamc_prim_table was not read")
    return PRIM_OPS[0][desc]


class Entry(gdb.Breakpoint):
    def __init__(self, name):
        # The Spec rows' helpers are `os_thunk!`s, which start with `push rbp; mov rbp, rsp`: a
        # breakpoint by name lands after that prologue (gdb's prologue skip on a symbol without
        # debug info), where [rsp] is not the return address. `*name` is the first instruction.
        # rt.ApplyMfa is entered by a tail jump too (ApplyMfaPacked, an export ApplyFun): at its first
        # instruction [rsp] is the compiled call site's return address either way.
        super().__init__(("*" + name) if SYMS[name] in SPEC_ROWS or SYMS[name] in NC_STAR or SYMS[name] in ("rt.ApplyMfa", "rt.Send", "rt.Prim", "rt.BsStartMatch", "rt.BsMatch") or SYMS[name] in RECV_ROWS - {"rt.RecvWait"} else name, internal=True)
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
        if self.callee == "rt.Prim":
            _op = prim_op(int(gdb.selected_frame().read_register("rsi")) & MASK)
            if _op not in (excprim.GET_EXCEPTION, excprim.RE_RAISE) and _op not in bsmatch.BS_OPS and _op not in mapprim.MAP_OPS and _op != bscreate.BS_CREATE_BIN:
                return False
        if self.callee not in SPEC_ROWS:
            fr = gdb.selected_frame()
            rsp = int(fr.read_register("rsp")) & MASK
            raw = rd(rsp, 8)
            if raw is None:
                return False
            ra = struct.unpack("<Q", raw)[0]
            r15 = int(fr.read_register("r15")) & MASK
            if any(p[2] == r15 and p[3] == rsp + 8 for p in pending.get(ra, [])):
                FRAMES.purge_restores(rsp, r15)
                return False
        marks = {}
        s = snap(fr, marks)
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
            s["args"] = [decode(s["regs"][r], (eid, "arg%d" % i), diag=_bif_diag(self.callee, None, "arg%d" % i))
                         for i, r in enumerate(("rsi", "rdx"))]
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
                s["args"] = [decode(s["regs"][r], (eid, "arg%d" % i), diag=_bif_diag(self.callee, s["regs"]["rsi"], "arg%d" % i))
                             for i, r in enumerate(("rdx", "rcx", "r8"))]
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
            s["fun_in"] = funcells.fun_in(self.callee, [s["regs"][r] for r in ("rsi", "rdx", "rcx")], s["regs"]["r15"], s["ctx"],
                                          s["regs"]["r13"], gc_hits.get(s["regs"]["r15"], 0))
            if self.callee == "rt.ApplyFun":
                s["fun_in"]["args_dec"] = args_of(s["ctx"], s["regs"]["rdx"], s["regs"]["r15"])
        if self.callee == "rt.BifCmp":
            # C29 (U-RT-BIFCMP): beamrt_bif_cmp_thunk(ctx, a, b, exact): the operands as values
            # (cmpval.py, compared with compareTerm / exactEq at the return) and as node kinds
            # (FullRepr, as C9), read at the call
            s["bifcmp"] = {"exact": s["regs"]["rcx"],
                           "a": cmpval.tree(s["regs"]["rsi"], fp_word, rd, DEC_LIMIT),
                           "b": cmpval.tree(s["regs"]["rdx"], fp_word, rd, DEC_LIMIT),
                           "da": decode(s["regs"]["rsi"], (eid, "a"), diag=_bif_diag(self.callee, None, "a")),
                           "db": decode(s["regs"]["rdx"], (eid, "b"), diag=_bif_diag(self.callee, None, "b"))}
        if self.callee == "rt.Prim" and s["ctx"]:
            _op = prim_op(s["regs"]["rsi"])
            if _op in bsmatch.BS_OPS:
                s["bs_prim"] = dict(bsmatch.prim_side(s["ctx"], CTXOFF, rd, gc_hits.get(s["regs"]["r15"], 0), pending_exit_hex(s["regs"]["r15"])),
                                    op=_op, nargs=s["regs"]["rdx"])
            elif _op in mapprim.MAP_OPS:
                s["map_prim"] = dict(mapprim.side(s["ctx"], CTXOFF, rd, gc_hits.get(s["regs"]["r15"], 0)),
                                     op=_op, nargs=s["regs"]["rdx"])
            elif _op == bscreate.BS_CREATE_BIN:
                s["bs_create"] = dict(bscreate.side(s["ctx"], CTXOFF, rd, gc_hits.get(s["regs"]["r15"], 0), pending_exit_hex(s["regs"]["r15"])),
                                      op=_op, nargs=s["regs"]["rdx"])
            else:
                s["prim"] = {"op": _op, "nargs": s["regs"]["rdx"], "gc": gc_hits.get(s["regs"]["r15"], 0),
                             "at": excprim.side(s["ctx"], CTXOFF, rd, lambda w: fingerprint(w, fp_word, fp_cache), decode)}
        if self.callee in ("rt.BsStartMatch", "rt.BsMatch") and s["ctx"]:
            s["bs"] = bsmatch.thunk_side(s["ctx"], CTXOFF, s["regs"]["rsi"], rd, gc_hits.get(s["regs"]["r15"], 0), pending_exit_hex(s["regs"]["r15"]))
        if self.callee == "rt.Raise":
            # beamrt_raise_thunk(ctx, class, reason): the reason, for C32
            s["reason"] = decode(s["regs"]["rdx"], (eid, "reason"), diag=_bif_diag(self.callee, None, "reason"))
        FRAMES.purge_restores(rsp, s["regs"]["r15"])
        s["xextra"] = xextra_state(s["regs"]["r15"])
        walk = None
        if self.callee in COLLECTING:
            # C5 relocated: the ctx fields a collection may move (the exception's, the live x registers), compared as terms
            if s["ctx"]:
                ctx = bytes.fromhex(s["ctx"])
                c5 = {}
                r = s["regs"]
                live = {"rt.ApplyFun": r["rdx"], "rt.ApplyMfa": r["rcx"], "thunk.applyMfaPacked": (r["rsi"] >> 32) & 0xFFFF}.get(self.callee, 0)
                for f in ("excReason", "excTrace", *("x%d" % i for i in range(min(live, 16)))):
                    w = struct.unpack_from("<Q", ctx, CTXOFF[f])[0]
                    c5[f] = {"word": w, "fp": fingerprint(w, fp_word, fp_cache)}
                s["c5"] = c5
                s["c5_heap"] = heap_bounds(s["regs"]["r15"])
                s["c5_gc"] = gc_hits.get(s["regs"]["r15"], 0)
            sp0 = rsp
            walk = FRAMES.marked_walk(ra, sp0, fp_word, marks)
            s.update(FRAMES.roots_enter(walk, sp0, lambda k: s["regs"][CSR_REGS[k]], fp_word, lambda w: fingerprint(w, fp_word, fp_cache)))
            s["c36"] = lists_of(s["regs"]["r15"], fp_word, fp_cache)
            for c21 in [k for k, has in (("c21", "c21" in s or "c21r" in s), ("c10", "c10" in s), ("c36", True)) if has]:
                # tagged-term slots are compared as terms; raw heap pointers and match bases counted
                s[c21 + "_heap"] = heap_bounds(s["regs"]["r15"])
                s[c21 + "_gc"] = gc_hits.get(s["regs"]["r15"], 0)
        if any(p[2] == s["regs"]["r15"] and p[3] == rsp + 8 for p in pending.get(ra, [])):
            counter[0] -= 1
            return False  # same call reached a second entry symbol (thunk -> helper tail jump)
        if self.callee in COLLECTING and self.callee not in SPEC_ROWS:
            s["c18"] = FRAMES.c18_enter(eid, rsp, s["regs"]["r15"], walk, marks)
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
CODE_START = FRAMES.CODE_START = code_start
FRAMES.mark_symbols(gdb)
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
OUT.write(json.dumps({"c10abandoned": FRAMES.abandoned[0] + len(FRAMES.restores)}) + "\n")
for ra, lst in pending.items():
    for (eid, sym, r15, rsp, pre) in lst:
        OUT.write(json.dumps({"id": eid, "callee": sym, "ra": ra, "site": where(ra), "pre": pre, "post": None}) + "\n")
OUT.close()
