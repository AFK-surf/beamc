"""gdb -q -batch -x xprobe.py --args <exe built with --keep-symbols>   (env XPROBE_OUT)
Every x-entry the runtime enters through beamrt_call_xentry: the machine state at the entry's
first instruction, checked against the mechanically decidable clauses of BootEnteredCore /
ExportBoot.entered_* (proofs/BeamcProofs/Sim/MachToIsa/BootEntered.lean, Top/Boot.lean)."""
import gdb, json, os, struct, re, collections
OUT = open(os.environ.get("XPROBE_OUT", "xentry.jsonl"), "w")
MASK = (1 << 64) - 1
# ProcessCtx offsets and the stack guard as Lean has them (rows.json, RowExport.lean: abiReal).
ROWS = json.load(open(os.environ.get("XPROBE_ROWS", os.path.join(os.path.dirname(os.path.abspath(__file__)), "rows.json"))))
CTX = {f: ROWS["abi"]["ctxOff"][f] for f in ("heapTop", "heapLimit", "stackLimit")}
CTX["xRegs"] = ROWS["abi"]["ctxOff"]["x0"]
CTX_SIZE = max(ROWS["abi"]["ctxOff"].values()) + 8
STACK_GUARD_MODEL = ROWS["abi"]["stackGuard"]
X_REGS = ROWS["abi"]["xRegs"]
# Process fields (layout.py on the same runtime built with debug info, XPROBE_LAYOUT; Process and its
# ProcessCtx share an address, `from_ctx`): pending_exit for noExit, stack_lo / stack_hi for the exact
# stackLo / stackTop of G1 (stackLo = stack_lo + CTX_X_EXTRA_COUNT * 8, BootEntered.lean). Without a
# layout the region clauses below fall back to the /proc mapping that holds SP, as before.
LAYOUT = json.load(open(os.environ["XPROBE_LAYOUT"])) if os.environ.get("XPROBE_LAYOUT") else None
def _ctx_x_extra_count():
    # abi.rs defines CTX_X_EXTRA_COUNT as CTX_X_MAX_ARGS - CTX_X_REG_COUNT; read both numbers and
    # that definition line, so a change of how abi.rs defines it stops the probe (KeyError / assert)
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/abi.rs")).read()
    v = {k: int(n) for k, n in re.findall(r"pub const (CTX_X_(?:MAX_ARGS|REG_COUNT)): usize = (\d+);", src)}
    assert "pub const CTX_X_EXTRA_COUNT: usize = CTX_X_MAX_ARGS - CTX_X_REG_COUNT;" in src, "abi.rs CTX_X_EXTRA_COUNT changed"
    return v["CTX_X_MAX_ARGS"] - v["CTX_X_REG_COUNT"]
CTX_X_EXTRA_COUNT = _ctx_x_extra_count()
# ExportBoot.entered_args: args.length <= maxEntryArgs (Top/Boot.lean `maxEntryArgs := 255`,
# CTX_X_MAX_ARGS - 1); rows.json does not carry it.
MAX_ENTRY_ARGS = 255
inf = None
pending = {}  # entry addr -> list of call records
entry_bps = {}
symcache = {}
IMAGE = [None]
CODE_START = [None]
LINK_CODE_START = [None]

def rd64(a):
    return struct.unpack("<Q", bytes(inf.read_memory(a, 8)))[0]

# Where each target has what the clauses read (MachEv.lean `Arch.x86`, `Arch.a64`: ctxReg, heapReg, spReg,
# raPush, raReg): the return address is the word a call pushes, or x30. `args`: beamrt_call_xentry's ctx, entry.
ARCHS = {"x86_64": {"pc": "rip", "sp": "rsp", "ctx": "r15", "heap": "r13", "ra": None, "ra_push": 8, "args": ("rdi", "rsi")},
         "aarch64": {"pc": "pc", "sp": "sp", "ctx": "x28", "heap": "x26", "ra": "x30", "ra_push": 0, "args": ("x0", "x1")}}
ARCH = ARCHS.get(os.uname().machine)  # the program runs here (test_xcheck.py: anywhere)

def regs():
    fr = gdb.selected_frame()
    names = [ARCH[k] for k in ("pc", "sp", "ctx", "heap", "ra") if ARCH[k]] + list(ARCH["args"])
    return {k: int(fr.read_register(k)) & MASK for k in names}

def sym(pc):
    if pc not in symcache:
        try:
            symcache[pc] = gdb.execute("info symbol %d" % pc, to_string=True).split(" in section")[0].strip()
        except gdb.error:
            symcache[pc] = "?"
    return symcache[pc]

def maps():
    out = []
    for l in open("/proc/%d/maps" % inf.pid):
        a, b = l.split()[0].split("-")
        out.append((int(a, 16), int(b, 16), l.split()[-1] if len(l.split()) > 5 else ""))
    return out

ARITIES = {}  # "beam.<mod>.<fun>" -> arities of its body symbols, from the executable's symbol table

RAW = {}  # link-time address -> raw symbol name (`beamx__<mod>__<fun>__<N>`: the arity gdb's name drops)

def load_arities(exe):
    import subprocess
    for l in subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if len(p) == 3 and p[2] == "beamc_code_start":
            LINK_CODE_START[0] = int(p[0], 16)
        if len(p) == 3 and p[2].startswith("beamx__"):
            RAW[int(p[0], 16)] = p[2]
        if len(p) == 3:
            m = re.match(r"^(beam\.[^.]+\.[^.]+)\.(\d+)\.f\d+$", p[2]) or re.match(r"^(beam\.[^.]+\.[^.]+)\.(\d+)$", p[2])
            if m:
                ARITIES.setdefault(m.group(1), set()).add(int(m.group(2)))

def arity_of(name):
    m = re.search(r"__(\d+)(?:__f\d+)?$", name) or re.search(r"\.(\d+)\.f\d+$", name)
    if m:
        return int(m.group(1))
    # A named x-entry `beamx.<mod>.<fun>`: the arity of its body symbol `beam.<mod>.<fun>.<N>...`
    # when that name has one arity (an x-entry of a name with several arities is ambiguous here).
    # Several arities under one name: unresolved (None), so args are neither bounded nor read.
    ns = ARITIES.get(name.replace("beamx.", "beam.", 1), set())
    if len(ns) == 1:
        return next(iter(ns))
    return None

def arity_by_raw(addr):
    """The arity in the x-entry's raw symbol `beamx__<mod>__<fun>__<N>` (nm), at its link-time
    address (the image is position-dependent here when the run-time and link-time `beamc_code_start`
    agree; otherwise shifted by their difference)."""
    bias = (CODE_START[0] - LINK_CODE_START[0]) if CODE_START[0] is not None and LINK_CODE_START[0] is not None else 0
    n = RAW.get(addr - bias)
    m = re.search(r"__(\d+)$", n) if n else None
    return int(m.group(1)) if m else None

# U-LOAD-HEAP-DECODE / U-LOAD-WORLD-MAILBOX: the heap clauses of G1 on the arguments' term graph.
# Each boxed object is `[header][arity words]` (heap.rs `scan_range_with`), its term children the
# payload words `boxed_child_words` names (heap.rs:2458-2470); a cons is two term words. The ghost
# heap the clauses quantify over is instantiated by what memory holds: an object at or above the
# young block's start and below heap_limit is young (it must end at or below heap_top), every other
# object is `proc.off` or the constant area (the image's rodata: a file-backed mapping of the
# executable), read from memory (offMem / literalsMem by construction) and checked apart from the
# young words, the stack and the ProcessCtx (offSep / fresh); a refc binary's RcBinary (40 bytes
# through `data` at rc + 32) and its payload are checked readable and apart (binsMem / binsSep).
HDR_SUB = {0x00: "tuple", 0x04: "resourcebin", 0x08: "bignum", 0x0C: "bignum", 0x10: "ref", 0x14: "fun",
           0x18: "float", 0x1C: "export", 0x20: "refcbin", 0x24: "heapbin", 0x28: "subbin", 0x2C: "map",
           0x30: "nativerecord", 0x34: "extpid", 0x38: "extport", 0x3C: "extref"}  # abi.rs HDR_*
def _children(sub, ar):
    if sub in (0x00, 0x30, 0x1C, 0x34, 0x38, 0x3C):
        return range(0, ar)
    if sub in (0x2C, 0x14):
        return range(1, ar)
    if sub == 0x28:
        return range(2, 3)
    return range(0)
WALK_LIMIT = int(os.environ.get("XPROBE_WALK_LIMIT", "200000"))

def rd64s(a):
    try:
        return rd64(a)
    except gdb.MemoryError:
        return None

def heap_walk(roots, young_lo, htop, hlimit, slo, shi, ctx, image, xlo):
    """The G1 heap clauses over the term graph of `roots`: {clause: True / False}, the failures
    (first five), the counts of objects by place, `truncated` (WALK_LIMIT nodes) and the closures'
    descriptors. `[xlo, slo)` is the x_extra buffer: `xsep` holds when every object outside the young
    words, and every binary's RcBinary and payload, is apart from it (XExtraSep's last two clauses)."""
    fails, n, seen, places, closures = [], 0, set(), collections.Counter(), []
    def apart(a, b):
        # [a, b) apart from the young words, the stack and the ctx words, no wrap
        return (b <= 2 ** 64 and (b <= young_lo or hlimit <= a) and (b <= slo or shi <= a)
                and (b <= ctx or ctx + CTX_SIZE <= a))
    def in_buf(a, b):
        return a < slo and xlo < b
    work = list(roots)
    trunc = False
    while work:
        w = work.pop()
        t = w & 3
        if t == 3:
            continue
        if t == 0:
            fails.append(("args", "header word %#x as a term" % w)); continue
        p = w - t
        if p in seen:
            continue
        seen.add(p)
        n += 1
        if n > WALK_LIMIT:
            trunc = True; break
        if t == 1:
            nw, kids, kind = 2, [p, p + 8], "cons"
        else:
            hw = rd64s(p)
            if hw is None:
                fails.append(("offMem", "boxed %#x unreadable" % p)); continue
            if hw & 3 != 0:
                fails.append(("args", "boxed %#x: word %#x is not a header" % (p, hw))); continue
            sub, ar = hw & 0x3C, hw >> 6
            kind = HDR_SUB.get(sub)
            nw = 1 + ar
            kids = [p + 8 * (1 + i) for i in _children(sub, ar)]
            if kind == "subbin":
                offw = rd64s(p + 16)
                if offw is not None and offw >> 62 & 1:
                    fails.append(("entered_valid", "a match context %#x as an argument" % p))
            if kind == "fun":
                fe = rd64s(p + 8)
                try:
                    code_, module_, name_, arity_, nfree_, index_, _uniq = struct.unpack("<QQQIIII", bytes(inf.read_memory(fe, 40)))
                    closures.append({"code": code_, "module": module_, "name": name_, "arity": arity_, "num_free": nfree_, "index": index_})
                except (gdb.MemoryError, TypeError):
                    pass
                code = rd64s(fe) if fe is not None else None
                mod = rd64s(fe + 8) if fe is not None else None
                aw = rd64s(fe + 24) if fe is not None else None
                if code is None or mod is None or aw is None or code == 0 or mod & 0x3F != 0x0B or aw >> 32 != max(ar - 1, 0):
                    fails.append(("entered_valid", "closure %#x: descriptor not a linked lambda of this capture count" % p))
            if kind == "refcbin":
                sz, rc = rd64s(p + 8), rd64s(p + 16)
                d = rd64s(rc + 32) if rc is not None else None
                if sz is None or rc is None or d is None:
                    fails.append(("binsMem", "refc binary %#x: RcBinary unreadable" % p))
                else:
                    try:
                        if sz:
                            inf.read_memory(d, 1); inf.read_memory(d + sz - 1, 1)
                    except gdb.MemoryError:
                        fails.append(("binsMem", "refc binary %#x: payload [%#x, +%d) unreadable" % (p, d, sz)))
                    if not apart(rc, rc + 40) or (sz and not apart(d, d + sz)):
                        fails.append(("binsSep", "refc binary %#x: RcBinary %#x or payload %#x overlaps young / stack / ctx" % (p, rc, d)))
                    if in_buf(rc, rc + 40) or (sz and in_buf(d, d + sz)):
                        fails.append(("xsep", "refc binary %#x: RcBinary %#x or payload %#x in the x_extra buffer" % (p, rc, d)))
                    places["refc"] += 1
        end = p + 8 * nw
        if young_lo <= p < hlimit:
            places["young"] += 1
            if end > htop:
                fails.append(("fresh", "%s %#x ends at %#x above heap_top %#x" % (kind, p, end, htop)))
        else:
            places["image" if any(a <= p < b for a, b in image) else "off"] += 1
            if not apart(p, end):
                fails.append(("offSep", "%s [%#x, %#x) overlaps young / stack / ctx" % (kind, p, end)))
            if in_buf(p, end):
                fails.append(("xsep", "%s [%#x, %#x) in the x_extra buffer" % (kind, p, end)))
        for a in kids:
            c = rd64s(a)
            if c is None:
                fails.append(("offMem", "word %#x unreadable" % a)); continue
            work.append(c)
    clauses = {k: True for k in ("args", "entered_valid", "fresh", "offMem", "literalsMem", "offSep", "binsMem", "binsSep", "xsep")}
    for k, _ in fails:
        clauses[k] = False
    if trunc:
        clauses = {k: (None if v else v) for k, v in clauses.items()}
    return clauses, fails[:5], dict(places), trunc, closures

# MsgQueue (mailbox.rs): ScanNode {term u64 +0, next u32 +scan_node_next}, PRIO_HEAD = 0 and
# ORD_HEAD = 1 the lanes' head nodes, NIL = u32::MAX; THE_NON_VALUE (heads, markers) is skipped.
MBOX_NIL, MBOX_HEADS, NON_VALUE = 0xFFFFFFFF, (0, 1), 0x13  # abi.rs TERM_THE_NON_VALUE

def mbox_terms(ctx):
    """The message words of the process's MsgQueue in visit order, or None (no layout, unreadable,
    or a lane longer than the node vector: a broken chain)."""
    if LAYOUT is None or "mbox_nodes_ptr" not in LAYOUT:
        return None
    nodes, nn = rd64s(ctx + LAYOUT["mbox_nodes_ptr"]), rd64s(ctx + LAYOUT["mbox_nodes_len"])
    sz, nxo = LAYOUT.get("scan_node_bytes", 16), LAYOUT.get("scan_node_next", 8)
    if nodes is None or nn is None or nn < 2:
        return None
    out, lanes = [], []
    for head in MBOX_HEADS:
        try:
            nxt = struct.unpack("<I", bytes(inf.read_memory(nodes + head * sz + nxo, 4)))[0]
            steps = 0
            while nxt != MBOX_NIL:
                steps += 1
                if nxt >= nn or steps > nn:
                    return None
                t = rd64(nodes + nxt * sz)
                if t != NON_VALUE:
                    out.append(t)
                    lanes.append("prio" if head == 0 else "ord")
                nxt = struct.unpack("<I", bytes(inf.read_memory(nodes + nxt * sz + nxo, 4)))[0]
        except gdb.MemoryError:
            return None
    return out, lanes

def first_small(w, limit=256):
    """The first small integer of term `w` in a left-to-right walk (tuple elements, then list head
    before tail), or None: the tag xuser.erl's requests carry, so the probe's message order can be
    compared with the order the I/O server takes them (abi.rs TAG_SMALL: low 4 bits 0xF)."""
    work = [w]
    while work and limit > 0:
        limit -= 1
        w = work.pop()
        if w & 0xF == 0xF:
            return (w >> 4) - (1 << 60) if w >> 63 else w >> 4
        t = w & 3
        if t == 1:
            h, tl = rd64s(w - 1), rd64s(w + 7)
            if h is None or tl is None:
                return None
            work += [tl, h]
        elif t == 2:
            hw = rd64s(w - 2)
            if hw is None or hw & 0x3C != 0:  # tuples only
                continue
            el = [rd64s(w - 2 + 8 * (1 + i)) for i in range(min(hw >> 6, 16))]
            work += [e for e in reversed(el) if e is not None]
    return None

def image():
    """The executable's file-backed mappings (its rodata holds the constant area), read once."""
    if IMAGE[0] is None:
        exe = os.path.realpath(gdb.current_progspace().filename)
        IMAGE[0] = [(a, b) for a, b, nm in maps() if nm and os.path.realpath(nm) == exe]
    return IMAGE[0]

class Entry(gdb.Breakpoint):
    def __init__(self, addr):
        super().__init__("*%d" % addr, internal=True)
        self.addr = addr
    def stop(self):
        try:
            r = regs()
            lst = pending.get(self.addr, [])
            rec = None
            for i, c in enumerate(lst):
                if c["ctx"] == r[ARCH["ctx"]]:
                    rec = lst.pop(i); break
            if rec is None:
                return False  # an ordinary call into the function, not from call_xentry
            ctx, htop = r[ARCH["ctx"]], r[ARCH["heap"]]
            w = lambda f: rd64(ctx + CTX[f])
            sp = r[ARCH["sp"]]; ra = r[ARCH["ra"]] if ARCH["ra"] else rd64(sp)
            region = next(((a, b, n) for a, b, n in maps() if a <= sp < b), None)
            lo, hi = (region[0], region[1]) if region else (None, None)
            exact = {}
            if LAYOUT is not None:
                # the reservation itself: stackLo = stack_lo + CTX_X_EXTRA_COUNT * 8, stackTop = stack_hi
                slo, shi = rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])
                lo, hi = slo + 8 * CTX_X_EXTRA_COUNT, shi
                pe = bytes(inf.read_memory(ctx + LAYOUT["pending_exit"], 1))[0]
                # PendingExit is #[repr(u8)] with None = NO_PENDING_EXIT = 0 (process.rs)
                exact = {"noExit": pe == 0, "stack_exact": True}
            name = sym(self.addr); ar = arity_of(name)
            if ar is None:
                ar = arity_by_raw(self.addr)
            hl, sl = w("heapLimit"), w("stackLimit")
            xs = [rd64(ctx + CTX["xRegs"] + 8 * i) for i in range(min(ar or 0, X_REGS))]
            if (ar or 0) > X_REGS:  # MachEv `xWord`: from x16 on in the x_extra buffer
                xe = rd64(ctx + CTX_SIZE)
                xs += [rd64(xe + 8 * i) for i in range(ar - X_REGS)]
            chk = {
                "entered_pc": r[ARCH["pc"]] == self.addr,
                "entered_ret_in_call_xentry": sym(ra).startswith("beamrt_call_xentry"),
                "ctx": True,  # the ctx register = the ctx call_xentry was given (matched above)
                "heap_reg_is_ctx_heap_top": htop == w("heapTop"),
                "hpAlign": htop % 8 == 0,
                "align": (sp + ARCH["ra_push"]) % 16 == 0,
                "spLo_spHi_region": lo is not None and lo <= sp and sp + ARCH["ra_push"] <= hi,
                "lo": lo is not None and lo >= 2 ** 31 + 64,
                "limitHi": sl <= sp,
                "limitLo_region": lo is not None and lo + STACK_GUARD_MODEL + 16 <= sl,
                "noWrap": hl + 8 * 2 ** 24 < 2 ** 64,
                "sep_limit_room": hl + 2 ** 31 <= 2 ** 64,
                "sep_heap_vs_stack": lo is not None and (hl <= lo or htop >= hi),
                "sep_heap_vs_ctx": hl <= ctx or htop >= ctx + CTX_SIZE,
                "args_le_max": None if ar is None else ar <= MAX_ENTRY_ARGS,
                # a value word never has primary tag 00 (abi.rs TAG_PRIMARY_HEADER: a header
                # word, never a term; 0 included)
                "args_tagged": None if ar is None else all((x & 3) != 0 for x in xs),
                **exact,
            }
            heap = {}
            ylo = None
            if LAYOUT is not None and "young_ptr" in LAYOUT:
                ylo = rd64(ctx + LAYOUT["young_ptr"])
                chk["youngHp"] = ylo <= htop
                # G1's young words are [youngLo, heap_limit): apart from the stack and the ctx (sep)
                chk["sep_young_vs_stack"] = hl <= lo or ylo >= hi
                chk["sep_young_vs_ctx"] = hl <= ctx or ylo >= ctx + CTX_SIZE
                if ar is not None:
                    cl, hf, places, trunc, clos = heap_walk(xs, ylo, htop, hl, lo, hi, ctx, image(), slo)
                    # XExtraSep (BootEnteredCore's `xsep`): ctx.x_extra is the bottom of the reservation, and
                    # the buffer up to stackLo is apart from the young words, the ctx words and (heap_walk)
                    # the rest of the heap
                    xe = rd64(ctx + CTX_SIZE)  # abi.rs: the word after the x registers
                    placed = xe == slo and (hi <= ylo or hl <= slo) and (ctx + CTX_SIZE <= slo or lo <= ctx)
                    heap["x_extra"], cl["xsep"] = xe, cl["xsep"] if placed else False
                    chk.update(cl)
                    heap.update({"places": places, "truncated": trunc, "heap_fails": hf, "closures": clos, "code_start": CODE_START[0]})
                # world / mailbox: the process entered is the one call_xentry was given (its pid
                # unchanged) and its mailbox is empty, so ArgsRepr [] [] (a non-empty mailbox: not
                # decided here, reported)
                if "id" in LAYOUT and rec.get("pid") is not None:
                    chk["world"] = rd64(ctx + LAYOUT["id"]) == rec["pid"]
                # ExportBoot.entered_fresh: no message is peeked (MsgQueue.peeked, 0 = none)
                if "mbox_peeked" in LAYOUT:
                    chk["peekedNone"] = struct.unpack("<I", bytes(inf.read_memory(ctx + LAYOUT["mbox_peeked"], 4)))[0] == 0
                if "mbox_len" in LAYOUT:
                    ml = rd64(ctx + LAYOUT["mbox_len"])
                    heap["mbox_len"] = ml
                    if ml == 0:
                        chk["mailbox"] = True
                    else:
                        # U-LOAD-WORLD-MAILBOX: ArgsRepr of the queued messages, read from the
                        # MsgQueue as `visit_messages` walks it (the PRIO lane, then ORD; markers
                        # hold THE_NON_VALUE and are skipped): exactly mbox_len message words, and
                        # the heap clauses of their term graph (heap_walk, as the arguments')
                        got = mbox_terms(ctx)
                        terms = None if got is None else got[0]
                        heap["mbox_read"] = None if terms is None else len(terms)
                        if got is not None:
                            # the lane of each message and its tag (first_small), in walk order
                            heap["mbox_lanes"] = got[1]
                            heap["mbox_tags"] = [first_small(t) for t in terms]
                        if terms is None or len(terms) != ml or ylo is None:
                            chk["mailbox"] = None
                        else:
                            mcl, mhf, mplaces, mtrunc, _ = heap_walk(terms, ylo, htop, hl, lo, hi, ctx, image(), slo)
                            heap["mbox_places"], heap["mbox_fails"] = mplaces, mhf
                            chk["mailbox"] = None if mtrunc else all(mcl.values())
            if ar:
                heap["arg_tag"] = first_small(xs[0])
            OUT.write(json.dumps({"entry": name, "arity": ar, "caller": rec["caller"], "ra": sym(ra),
                                  "sp": sp, "region": [lo, hi], "stack_limit": sl, "heap": [htop, hl],
                                  "x": xs, "checks": chk, **heap}) + "\n")
        except Exception as e:
            OUT.write(json.dumps({"error": repr(e), "entry": self.addr}) + "\n")
        return False

TABLES = ("ets_by_tid", "ets_by_name", "ets_by_owner", "pterm")

STATICS = {}

def static_at(path, size):
    """The address of beamrt's static `path` (mangled, after the crate's name): one symbol, of the type's size."""
    if path not in STATICS:
        import subprocess
        exe = gdb.current_progspace().filename
        hits = [l.split() for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines()
                if l.endswith("6beamrt" + path)]
        if len(hits) != 1 or len(hits[0]) != 4 or int(hits[0][1], 16) != size:
            raise RuntimeError("static %s of %d bytes: the image has %s" % (path, size, hits))
        STATICS[path] = int(gdb.parse_and_eval("&'%s'" % hits[0][3]).cast(gdb.lookup_type("long")))
    return STATICS[path]

def tables():
    """The entries in each map of the ETS registry and in the persistent_term snapshot (layout.py)."""
    ets = static_at(LAYOUT["ets_sym"], LAYOUT["ets_bytes"])
    snap = rd64(static_at(LAYOUT["pterm_sym"], LAYOUT["pterm_bytes"]) + LAYOUT["pterm_ptr"])
    return [rd64(ets + LAYOUT[k]) for k in TABLES[:3]] + [rd64(snap + LAYOUT["pterm_len"]) if snap else 0]

class CallX(gdb.Breakpoint):
    def __init__(self):
        super().__init__("beamrt_call_xentry", internal=True)
    def stop(self):
        try:
            r = regs()
            f = gdb.newest_frame()
            callers = []
            o = f.older()
            while o is not None and len(callers) < 4:
                callers.append(sym(o.pc())); o = o.older()
            # beamrt_call_xentry <- call_xentry <- {apply_entry, boot_entry, user_entry}
            caller = next((c for c in callers if re.search(r"apply_entry|boot_entry|user_entry", c)), "|".join(callers[:3]))
            ctx, entry = (r[k] for k in ARCH["args"])
            if LAYOUT is not None:
                OUT.write(json.dumps({"tables": dict(zip(TABLES, tables())), "entry": sym(entry), "caller": caller}) + "\n")
            pid = rd64(ctx + LAYOUT["id"]) if LAYOUT is not None and "id" in LAYOUT else None
            pending.setdefault(entry, []).append({"ctx": ctx, "caller": caller, "pid": pid})
            if entry not in entry_bps:
                entry_bps[entry] = Entry(entry)
        except Exception as e:
            OUT.write(json.dumps({"error": repr(e), "at": "call_xentry"}) + "\n")
        return False

gdb.execute("set pagination off"); gdb.execute("set confirm off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti")
inf = gdb.selected_inferior()
load_arities(gdb.current_progspace().filename)
CallX()
try:
    CODE_START[0] = int(gdb.parse_and_eval("&beamc_code_start").cast(gdb.lookup_type("long")))
except gdb.error:
    pass
while True:
    try:
        gdb.execute("continue")
    except gdb.error:
        break
    if not inf.is_valid() or inf.pid == 0 or not inf.threads():
        break
OUT.close()
