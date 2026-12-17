"""gdb -q -batch -x xprobe.py --args <exe built with --keep-symbols>   (env XPROBE_OUT)
Every x-entry the runtime enters through beamrt_call_xentry: the machine state at the entry's
first instruction, checked against the mechanically decidable clauses of BootEnteredCore /
ExportBoot.entered_* (proofs/BeamcProofs/Sim/MachToIsa/BootEntered.lean, Top/Boot.lean)."""
import gdb, json, os, struct, re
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

def rd64(a):
    return struct.unpack("<Q", bytes(inf.read_memory(a, 8)))[0]

def regs():
    fr = gdb.selected_frame()
    return {k: int(fr.read_register(k)) & MASK for k in ["rax","rbx","rcx","rdx","rsi","rdi","rbp","rsp","r8","r9","r10","r11","r12","r13","r14","r15","rip"]}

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

def load_arities(exe):
    import subprocess
    for l in subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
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
    return next(iter(ns)) if len(ns) == 1 else None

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
                if c["ctx"] == r["r15"]:
                    rec = lst.pop(i); break
            if rec is None:
                return False  # an ordinary call into the function, not from call_xentry
            ctx = r["r15"]
            w = lambda f: rd64(ctx + CTX[f])
            sp = r["rsp"]; ra = rd64(sp)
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
            hl, sl = w("heapLimit"), w("stackLimit")
            xs = [rd64(ctx + CTX["xRegs"] + 8 * i) for i in range(min(ar or 0, X_REGS))]
            chk = {
                "entered_pc": r["rip"] == self.addr,
                "entered_ret_in_call_xentry": sym(ra).startswith("beamrt_call_xentry"),
                "ctx": True,  # r15 = the ctx call_xentry was given (matched above)
                "heap_reg_is_ctx_heap_top": r["r13"] == w("heapTop"),
                "hpAlign": r["r13"] % 8 == 0,
                "align": (sp + 8) % 16 == 0,
                "spLo_spHi_region": lo is not None and lo <= sp and sp + 8 <= hi,
                "lo": lo is not None and lo >= 2 ** 31 + 64,
                "limitHi": sl <= sp,
                "limitLo_region": lo is not None and lo + STACK_GUARD_MODEL + 16 <= sl,
                "noWrap": hl + 8 * 2 ** 24 < 2 ** 64,
                "sep_heap_vs_stack": lo is not None and (hl <= lo or r["r13"] >= hi),
                "sep_heap_vs_ctx": hl <= ctx or r["r13"] >= ctx + CTX_SIZE,
                "args_le_max": None if ar is None else ar <= MAX_ENTRY_ARGS,
                # a value word never has primary tag 00 (abi.rs TAG_PRIMARY_HEADER: a header
                # word, never a term; 0 included)
                "args_tagged": None if ar is None else all((x & 3) != 0 for x in xs),
                **exact,
            }
            OUT.write(json.dumps({"entry": name, "arity": ar, "caller": rec["caller"], "ra": sym(ra),
                                  "sp": sp, "region": [lo, hi], "stack_limit": sl, "heap": [r["r13"], hl],
                                  "x": xs, "checks": chk}) + "\n")
        except Exception as e:
            OUT.write(json.dumps({"error": repr(e), "entry": self.addr}) + "\n")
        return False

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
            entry = r["rsi"]
            pending.setdefault(entry, []).append({"ctx": r["rdi"], "caller": caller})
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
while True:
    try:
        gdb.execute("continue")
    except gdb.error:
        break
    if not inf.is_valid() or inf.pid == 0 or not inf.threads():
        break
OUT.close()
