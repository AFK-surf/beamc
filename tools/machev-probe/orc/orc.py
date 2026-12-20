"""gdb -q -batch -x orc.py --args hello88.exe   (env ORC_OUT)
SF 12-17: oracle-answer measurement for SAFEFROM-ORACLE-STUCK (F-A A1/R1/R2/R3) and export-fun
ApplyFun MFAs (P1). Records, one JSON line each:
  B  builtin call (direct slot D / apply builtin branch A): key, args, result (decoded trees)
  M  message returned by beamrt_recv_peek (decoded)
  W  beamrt_recv_wait: timeout word, return value (1 = timeout branch)
  F  beamrt_apply_fun_thunk: the Fun (decoded) and arity
  N  call_nif_xregs_ref (installed NIF, from apply): module / name / arity atoms of the NifExport,
     the arguments (x0..), and the returned term (rax; THE_NON_VALUE = raised, not recorded)"""
import gdb, json, os, struct
OUT = open(os.environ.get("ORC_OUT", "orc.jsonl"), "w")
MASK = (1 << 64) - 1
NONV = 0x13
HDR = {0x00: "tuple", 0x04: "resourcebin", 0x08: "bignum", 0x0C: "bignum", 0x10: "ref", 0x14: "fun",
       0x18: "float", 0x1C: "export", 0x20: "refcbin", 0x24: "heapbin", 0x28: "subbin", 0x2C: "map",
       0x30: "nativerecord", 0x34: "extpid", 0x38: "extport", 0x3C: "extref"}
LIMIT = 4000
inf = None
def rd(a, n):
    try:
        return bytes(inf.read_memory(a, n))
    except Exception:
        return None
def rd64(a):
    b = rd(a, 8)
    return None if b is None else struct.unpack("<Q", b)[0]
SYMC = {}
def symof(a):
    if a not in SYMC:
        try:
            t = gdb.execute("info symbol %d" % a, to_string=True).strip().split(" in section")[0]
        except gdb.error:
            t = "?"
        SYMC[a] = t.replace(" ", "") or "?"
    return SYMC[a]
def reg(n):
    return int(gdb.parse_and_eval("$" + n)) & MASK

def value(w0):
    """Decoded tree of term w0 (iterative, LIMIT nodes); unknown shapes are kept as markers."""
    root = [None]; work = [(w0, root, 0)]; n = 0
    while work:
        w, slot, i = work.pop(); n += 1
        if n > LIMIT:
            return {"trunc": True, "v": root[0]}
        if w is None:
            slot[i] = ["unreadable"]; continue
        t = w & 3
        if t == 3:
            if w & 0xF == 0xF:
                v = w if w < 1 << 63 else w - (1 << 64); slot[i] = ["int", v >> 4]
            elif w == 0x1B: slot[i] = ["nil"]
            elif w & 0x3F == 0x0B: slot[i] = ["atom", w >> 6]
            elif w & 0x3F == 0x03: slot[i] = ["pid"]
            elif w & 0x3F == 0x07: slot[i] = ["port"]
            else: slot[i] = ["imm", w]
            continue
        if t == 0:
            slot[i] = ["raw", w]; continue          # a header / non-term word in value position
        p = w - t
        if t == 1:
            hd, tl = rd64(p), rd64(p + 8)
            node = ["cons", None, None]; slot[i] = node
            work += [(tl, node, 2), (hd, node, 1)]; continue
        hw = rd64(p)
        if hw is None:
            slot[i] = ["unreadable"]; continue
        k = HDR.get(hw & 0x3F); ar = hw >> 6
        if k == "tuple":
            es = [None] * ar; slot[i] = ["tuple", es]
            for j in range(ar - 1, -1, -1):
                work.append((rd64(p + 8 + 8 * j), es, j))
        elif k == "bignum":
            limbs = [rd64(p + 8 + 8 * j) or 0 for j in range(min(ar, 64))]
            mag = sum(l << (64 * j) for j, l in enumerate(limbs))
            slot[i] = ["int", -mag if hw & 0x3F == 0x0C else mag]
        elif k == "float":
            slot[i] = ["float", rd64(p + 8)]
        elif k == "heapbin":
            bits = rd64(p + 8) or 0
            slot[i] = ["bin", bits, (rd(p + 16, min((bits + 7) // 8, 64)) or b"").hex()]
        elif k in ("refcbin", "subbin", "resourcebin"):
            slot[i] = ["bin?", k]
        elif k == "map":
            meta = rd64(p + 8) or 0
            kind = (meta >> 4) & 3 if meta & 0xF == 0xF else None
            x = (meta >> 4) >> 2 if meta & 0xF == 0xF else None
            if kind == 0:
                ks = [None] * x; vs = [None] * x; slot[i] = ["map", ks, vs]
                for j in range(x - 1, -1, -1):
                    work.append((rd64(p + 16 + 8 * (x + j)), vs, j)); work.append((rd64(p + 16 + 8 * j), ks, j))
            else:
                slot[i] = ["hamt"]
        elif k == "fun":
            e = rd64(p + 8); fe = rd(e, 40) if e else None
            if fe is None:
                slot[i] = ["fun", None]; continue
            code, module, name, arity, nfree, index = struct.unpack("<QQQIIQ", fe)
            caps = [None] * max(ar - 1, 0)
            slot[i] = ["fun", {"code": code, "code_sym": symof(code) if code else None, "module": module,
                                "arity": arity, "nfree": nfree, "index": index}, caps]
            for j in range(len(caps) - 1, -1, -1):
                work.append((rd64(p + 16 + 8 * j), caps, j))
        elif k == "export":
            slot[i] = ["export", rd64(p + 8), rd64(p + 16), rd64(p + 24)]
        elif k == "ref" or k == "extref":
            slot[i] = ["ref"]
        elif k in ("extpid",): slot[i] = ["pid"]
        elif k in ("extport",): slot[i] = ["port"]
        else:
            slot[i] = ["hdr", hw & 0x3F]             # a header the language has no value for
    return root[0]

XRET = []
def xret():
    if not XRET:
        XRET.append(int(gdb.parse_and_eval("(unsigned long)&beamc_xret")))
    return XRET[0]
inflight = {}   # ctx -> (kind, key, args, ra)
rets = {}
class Ret(gdb.Breakpoint):
    def __init__(self, ra):
        super().__init__("*%d" % ra, internal=True); self.ra = ra
    def stop(self):
        try:
            ctx = reg("r15"); f = inflight.get(ctx)
            if f is None or f[3] != self.ra:
                return False
            del inflight[ctx]
            kind, key, args, _ = f; rax = reg("rax")
            if kind in ("D", "A"):
                if kind == "D":
                    res = None if rax == NONV else value(rax)
                else:
                    res = value(rd64(ctx + 0x68)) if rax == xret() else None
                if res is not None:
                    OUT.write(json.dumps({"t": "B", "k": kind, "key": key, "args": args, "res": res}) + "\n")
            elif kind == "M":
                if rax != NONV:
                    OUT.write(json.dumps({"t": "M", "msg": value(rax)}) + "\n")
            elif kind == "W":
                OUT.write(json.dumps({"t": "W", "timeout": key, "ret": rax}) + "\n")
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e)}) + "\n")
        return False
def ra_now():
    return rd64(reg("rsp"))
def track(kind, key, args):
    ctx = reg("r15"); ra = ra_now()
    inflight[ctx] = (kind, key, args, ra)
    if ra not in rets:
        rets[ra] = Ret(ra)
nifpend = {}   # (ra, rsp) -> (m, f, a, args)
class NifRet(gdb.Breakpoint):
    def __init__(self, ra):
        super().__init__("*%d" % ra, internal=True); self.ra = ra
    def stop(self):
        try:
            sp = reg("rsp"); f = nifpend.pop((self.ra, sp - 8), None)
            if f is not None:
                rax = reg("rax")
                # finish_nif (nif_bridge.rs): Return -> x0 = term, returns beamc_xret; Error -> 0;
                # a parked call returns BLOCK and answers on re-entry
                if rax == MASK - 1:
                    if not f[5]:
                        parked[f[4]] = f
                    OUT.write(json.dumps({"t": "NB", "m": f[0], "f": f[1]}) + "\n")
                elif f[5]:
                    pass
                elif rax == xret():
                    OUT.write(json.dumps({"t": "N", "m": f[0], "f": f[1], "a": f[2], "args": f[3], "res": value(rd64(f[4] + 0x68))}) + "\n")
                else:
                    OUT.write(json.dumps({"t": "NE", "m": f[0], "f": f[1], "rax": rax}) + "\n")
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": "nifret"}) + "\n")
        return False
nifrets = {}
parked = {}     # Process -> the NIF call parked with BLOCK (dirty / yielding), answered through step_nif
steppend = {}
class StepRet(gdb.Breakpoint):
    def __init__(self, ra):
        super().__init__("*%d" % ra, internal=True); self.ra = ra
    def stop(self):
        try:
            sp = reg("rsp"); p = steppend.pop((self.ra, sp - 8), None)
            if p is None or p not in parked:
                return False
            rax = reg("rax")
            if rax == MASK - 1:
                return False                      # still parked
            f = parked.pop(p)
            if rax == xret():
                OUT.write(json.dumps({"t": "N", "via": "step_nif", "m": f[0], "f": f[1], "a": f[2], "args": f[3], "res": value(rd64(p + 0x68))}) + "\n")
            else:
                OUT.write(json.dumps({"t": "NE", "via": "step_nif", "m": f[0], "f": f[1], "rax": rax}) + "\n")
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": "stepret"}) + "\n")
        return False
steprets = {}
class StepEntry(gdb.Breakpoint):
    def __init__(self, name):
        super().__init__("*" + name, internal=True)
    def stop(self):
        try:
            sp = reg("rsp"); ra = rd64(sp); steppend[(ra, sp)] = reg("rdi")
            if ra not in steprets:
                steprets[ra] = StepRet(ra)
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": "step"}) + "\n")
        return False
class NifEntry(gdb.Breakpoint):
    def __init__(self, name):
        super().__init__("*" + name, internal=True)
    def stop(self):
        try:
            p, nif = reg("rdi"), reg("rsi")
            raw = rd(nif, 40)
            # NifExport { module, name, arity: u32 } after the two pointers (offset 16; SF 12-16)
            m, f, a = struct.unpack_from("<III", raw, 16) if raw else (0, 0, 0)
            args = [value(rd64(p + 0x68 + 8 * i)) for i in range(min(a, 16))]
            sp = reg("rsp"); ra = rd64(sp)
            nifpend[(ra, sp)] = (m, f, a, args, p, p in parked)   # re-entry of a parked call: step_nif reports it
            if ra not in nifrets:
                nifrets[ra] = NifRet(ra)
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": "nif"}) + "\n")
        return False
class Entry(gdb.Breakpoint):
    def __init__(self, name, kind):
        super().__init__("*" + name, internal=True); self.kind = kind
    def stop(self):
        try:
            k = self.kind; rsi = reg("rsi")
            if k == "D":
                track("D", (rsi & 0xFFFFFFFF) >> 20, [value(reg(r)) for r in ("rdx", "rcx", "r8")])
            elif k == "A":
                ar = (rsi >> 32) & 0xFFFF; ctx = reg("r15")
                track("A", rsi, [value(rd64(ctx + 0x68 + 8 * i)) for i in range(min(ar, 16))])
            elif k == "M":
                track("M", None, None)
            elif k == "W":
                track("W", rsi, None)
            elif k == "F":
                OUT.write(json.dumps({"t": "F", "fun": value(rsi), "arity": reg("rdx")}) + "\n")
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": self.kind}) + "\n")
        return False
gdb.execute("set pagination off"); gdb.execute("set confirm off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti > /dev/null")
inf = gdb.selected_inferior()
bad = 0
for n, k in (("beamrt_call_bif_direct", "D"), ("beamrt_apply_mfa_packed_thunk", "A"), ("beamrt_recv_peek_thunk", "M"),
             ("beamrt_recv_wait_thunk", "W"), ("beamrt_apply_fun_thunk", "F")):
    try:
        b = Entry(n, k)
        if not b.locations: bad += 1; print("NOLOC", n)
    except Exception as e:
        bad += 1; print("BPFAIL", n, e)
import subprocess as _sp
_nifs = [l.split()[2] for l in _sp.run(["nm", gdb.current_progspace().filename], capture_output=True, text=True).stdout.splitlines()
         if len(l.split()) == 3 and "call_nif_xregs_ref" in l.split()[2] and l.split()[1] in "tT"]
if len(_nifs) != 1:
    bad += 1; print("NIFSYM", _nifs)
else:
    NifEntry(_nifs[0])
_steps = [l.split()[2] for l in _sp.run(["nm", gdb.current_progspace().filename], capture_output=True, text=True).stdout.splitlines()
          if len(l.split()) == 3 and "nif_bridge8step_nif" in l.split()[2]]
if len(_steps) != 1:
    bad += 1; print("STEPSYM", _steps)
else:
    StepEntry(_steps[0])
while True:
    try: gdb.execute("continue")
    except gdb.error: break
    if not inf.is_valid() or inf.pid == 0 or not inf.threads(): break
OUT.close()
print("ORC EXIT %s BAD %d" % (gdb.convenience_variable("_exitcode"), bad))
