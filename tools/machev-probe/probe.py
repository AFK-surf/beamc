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
