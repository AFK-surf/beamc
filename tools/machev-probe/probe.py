"""gdb -q -batch -x probe.py --args <exe built with --keep-symbols>   (env PROBE_OUT, PROBE_ERR)
External probe: breakpoints at the entries of the five MachEv rows and at each return address;
one JSON line per call with the registers, ProcessCtx words and stack top before and after."""
import gdb, json, os, struct, traceback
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
}
REGS = ["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15","rip"]
CTX_BYTES = 0x68 + 8 * 16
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

def snap():
    fr = gdb.selected_frame()
    r = {k: int(fr.read_register(k)) & MASK for k in REGS}
    ctx = rd(r["r15"], CTX_BYTES)
    stk = rd(r["rsp"], STACK_BYTES)
    return {"regs": r, "ctx": ctx.hex() if ctx else None, "stack": stk.hex() if stk else None}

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

def decode(w):
    """Kinds of the nodes of the term `w` stands for: {"kinds": [[kind, nested], ...] (deduplicated),
    "truncated": more than DEC_LIMIT nodes or an unreadable word}."""
    kinds, work, n, trunc = set(), [(w, False)], 0, False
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
            hd, tl = rd64(p), rd64(p + 8)
            if hd is None or tl is None:
                trunc = True; continue
            kinds.add(("cons", nested)); work += [(hd, True), (tl, True)]; continue
        hw = rd64(p)
        if hw is None:
            trunc = True; continue
        k = HDR.get(hw & 0x3F, "header?%#x" % (hw & 0x3F))
        if k == "tuple":
            kinds.add(("tuple", nested))
            for i in range(hw >> 6):
                e = rd64(p + 8 + 8 * i)
                if e is None:
                    trunc = True; break
                work.append((e, True))
        elif k == "subbin":
            offw, orig = rd64(p + 16), rd64(p + 24)
            rh = rd64(orig - 2) if orig is not None and orig & 3 == 2 else None
            if offw is None or rh is None:
                trunc = True; continue
            root = HDR.get(rh & 0x3F)
            # a match context (MATCH_CTX_FLAG, bit 62 of the offset word) or a non-binary root is
            # not a sub-binary FullRepr's subBinary covers
            kinds.add(("subbin" if root in ("heapbin", "refcbin") and not offw >> 62 & 1 else "subbin?", nested))
        else:
            kinds.add((k, nested))
    return {"kinds": sorted([list(x) for x in kinds]), "truncated": trunc}

RESULT_ROWS = {"thunk.bifDirect", "thunk.applyMfaPacked"}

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
        s = snap()
        lst = pending.get(self.addr, [])
        for i, (eid, sym, r15, rsp, pre) in enumerate(lst):
            if r15 == s["regs"]["r15"] and rsp == s["regs"]["rsp"]:
                del lst[i]
                if sym in RESULT_ROWS and s["ctx"]:
                    # the words RowSem reads the result from (check.py picks which one applies)
                    ctx = bytes.fromhex(s["ctx"])
                    cand = {"rax": s["regs"]["rax"]}
                    for f in ("x0", "excReason"):
                        o = CTXOFF[f]
                        cand[f] = struct.unpack_from("<Q", ctx, o)[0]
                    s["decoded"] = {k: decode(v) for k, v in cand.items()}
                    s["rax_sym"] = where(s["regs"]["rax"])
                OUT.write(json.dumps({"id": eid, "callee": sym, "ra": self.addr, "site": where(self.addr), "pre": pre, "post": s}) + "\n")
                break
        return False

retbps = {}

class Entry(gdb.Breakpoint):
    def __init__(self, name):
        super().__init__(name, internal=True)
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
        s = snap()
        rsp = s["regs"]["rsp"]
        raw = rd(rsp, 8)
        if raw is None:
            return False
        ra = struct.unpack("<Q", raw)[0]
        counter[0] += 1
        eid = counter[0]
        if ra not in retbps:
            retbps[ra] = Ret(ra)
        s["sym"] = self.location
        if any(p[2] == s["regs"]["r15"] and p[3] == rsp + 8 for p in pending.get(ra, [])):
            counter[0] -= 1
            return False  # same call reached a second entry symbol (thunk -> helper tail jump)
        pending.setdefault(ra, []).append((eid, self.callee, s["regs"]["r15"], rsp + 8, s))
        return False

gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("set breakpoint pending on")
gdb.execute("set print thread-events off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti")
inf = gdb.selected_inferior()
code_start = int(gdb.parse_and_eval("(unsigned long)&beamc_code_start"))
OUT.write(json.dumps({"meta": {"code_start": code_start}}) + "\n")
for name in SYMS:
    Entry(name)
while True:
    try:
        gdb.execute("continue")
    except gdb.error as e:
        ERR.write('continue: %s\n' % e); break
    if not inf.is_valid() or inf.pid == 0 or not inf.threads():
        break
# unmatched entries (no return seen: exit, restart, or process never resumed)
for ra, lst in pending.items():
    for (eid, sym, r15, rsp, pre) in lst:
        OUT.write(json.dumps({"id": eid, "callee": sym, "ra": ra, "site": where(ra), "pre": pre, "post": None}) + "\n")
OUT.close()
