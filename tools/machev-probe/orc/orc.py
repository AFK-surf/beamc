"""gdb -q -batch -x orc.py --args hello88.exe   (env ORC_OUT; ORC_LIMIT / ORC_ARG_LIMIT node limits)
SF 12-17: oracle-answer measurement for SAFEFROM-ORACLE-STUCK (F-A A1/R1/R2/R3) and export-fun
ApplyFun MFAs (P1). Records, one JSON line each:
  B  builtin call that returned a value: key, args, result (decoded trees). k: D the direct slot
     (beamrt_call_bif_direct), A a packed MFA (beamrt_apply_mfa_packed_thunk), P a dynamic M:F
     (beamrt_apply_mfa_thunk; key [M, F, arity]) or an export fun (beamrt_apply_fun_thunk)
  R  the same call raised; X it resolved to a function of the image (`sym`: the entry it returned;
     no builtin result)
  L  a call whose return was not seen (key and kind): its process ended in the call, the program
     ended first, or the return was missed (ana.py allows only the calls named to it)
  M  message returned by beamrt_recv_peek (decoded)
  W  beamrt_recv_wait: timeout word, return value (1 = timeout branch)
  F  beamrt_apply_fun_thunk: the Fun (decoded) and arity
  N  call_nif_xregs_ref (installed NIF, from apply): module / name / arity atoms of the NifExport,
     the arguments (x0..), and the returned term (rax; THE_NON_VALUE = raised, not recorded)"""
import gdb, json, os, struct, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import keycanon  # noqa: E402  (a binary's bit size and bits, whatever its layout)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)   # sfrows' bignums reach the 65535-limb limit
OUT = open(os.environ.get("ORC_OUT", "orc.jsonl"), "w")
MASK = (1 << 64) - 1
NONV = 0x13
HDR = {0x00: "tuple", 0x04: "resourcebin", 0x08: "bignum", 0x0C: "bignum", 0x10: "ref", 0x14: "fun",
       0x18: "float", 0x1C: "export", 0x20: "refcbin", 0x24: "heapbin", 0x28: "subbin", 0x2C: "map",
       0x30: "nativerecord", 0x34: "extpid", 0x38: "extport", 0x3C: "extref"}
LIMIT = int(os.environ.get("ORC_LIMIT", "400000"))         # nodes of a result
ARG_LIMIT = int(os.environ.get("ORC_ARG_LIMIT", "20000"))  # nodes of an argument
inf = None
def rd(a, n):
    if a < 0 or n < 0 or a + n > (1 << 64):
        return None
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

def term_reader():
    """rd64 through a page cache, for one traversal while the inferior is stopped."""
    pages = {}
    def word(a):
        base = a & ~4095
        if base not in pages:
            pages[base] = rd(base, 4096)
        pg = pages[base]
        return rd64(a) if pg is None or a - base > 4088 else struct.unpack_from("<Q", pg, a - base)[0]
    return word

def map_pairs(p, meta, word):
    """[(key, value word)] of the map at `p` (`map.rs` layouts, as probe.py `decode`): flat, or the
    HAMT walked through its inner and collision nodes; None when unreadable or of another shape."""
    kind, x = meta >> 4 & 3, meta >> 6
    if kind == 0:
        return [(word(p + 16 + 8 * i), word(p + 16 + 8 * (x + i))) for i in range(x)]
    if kind != 2:
        return None
    size, out = word(p + 16), []
    work = [p + 24 + 8 * i for i in range(bin(x).count("1"))]
    while work:
        q = word(work.pop())
        if q is None or len(out) > LIMIT:
            return None
        if q & 3 == 1:
            out.append((word(q - 1), word(q + 7)))
        elif q & 3 == 2:
            m = word(q - 2 + 8)
            if m is None or m & 0xF != 0xF:
                return None
            k, y = m >> 4 & 3, m >> 6
            if k == 1:
                work += [q - 2 + 16 + 8 * i for i in range(bin(y).count("1"))]
            elif k == 3:
                out += [(word(q - 2 + 16 + 16 * i), word(q - 2 + 24 + 16 * i)) for i in range(y)]
            else:
                return None
        else:
            return None
    return out if size is not None and size & 0xF == 0xF and size >> 4 == len(out) else None

def value(w0, limit=None):
    """Decoded tree of term w0 (iterative); unknown shapes are kept as markers, and a term of more
    than `limit` nodes is ["big"] as a whole (never a partial tree)."""
    word, limit = term_reader(), limit or LIMIT
    root = [None]; work = [(w0, root, 0)]; n = 0
    while work:
        w, slot, i = work.pop(); n += 1
        if n > limit:
            return ["big"]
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
            node = ["cons", None, None]; slot[i] = node
            work += [(word(p + 8), node, 2), (word(p), node, 1)]; continue
        hw = word(p)
        if hw is None:
            slot[i] = ["unreadable"]; continue
        k = HDR.get(hw & 0x3F); ar = hw >> 6
        if k == "tuple":
            if n + len(work) + ar > limit:
                return ["big"]
            es = [None] * ar; slot[i] = ["tuple", es]
            for j in range(ar - 1, -1, -1):
                work.append((word(p + 8 + 8 * j), es, j))
        elif k == "bignum":
            limbs = [word(p + 8 + 8 * j) for j in range(ar)]
            if None in limbs:
                slot[i] = ["unreadable"]; continue
            mag = sum(l << (64 * j) for j, l in enumerate(limbs))
            slot[i] = ["int", -mag if hw & 0x3F == 0x0C else mag]
        elif k == "float":
            slot[i] = ["float", word(p + 8)]
        elif k in ("heapbin", "refcbin", "subbin"):
            c = keycanon.key_canon(w, word, rd, limit)   # "b<bit size>:<hex>;"
            if c is None:
                slot[i] = ["unreadable"]; continue
            bits, hx = c[1:-1].split(":")
            slot[i] = ["bin", int(bits), hx if int(bits) <= 512 else None]
        elif k == "map":
            meta = word(p + 8)
            ps = map_pairs(p, meta, word) if meta is not None and meta & 0xF == 0xF else None
            if ps is None:
                slot[i] = ["unreadable"]; continue
            ks = [None] * len(ps); vs = [None] * len(ps); slot[i] = ["map", ks, vs]
            for j, (kw, vw) in enumerate(ps):
                work += [(vw, vs, j), (kw, ks, j)]
        elif k == "fun":
            e = word(p + 8); fe = rd(e, 40) if e else None
            if fe is None:
                slot[i] = ["fun", None]; continue
            code, module, name, arity, nfree, index = struct.unpack("<QQQIIQ", fe)
            caps = [None] * max(ar - 1, 0)
            slot[i] = ["fun", {"code": code, "code_sym": symof(code) if code else None, "module": module,
                                "arity": arity, "nfree": nfree, "index": index}, caps]
            for j in range(len(caps) - 1, -1, -1):
                work.append((word(p + 16 + 8 * j), caps, j))
        elif k == "export":
            slot[i] = ["export", word(p + 8), word(p + 16), word(p + 24)]
        elif k in ("ref", "extref", "resourcebin"):
            slot[i] = ["ref"]                        # a NIF resource is a reference (EntityAt.resource)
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
inflight = {}   # ctx -> (kind, key, args, ra, rsp after the return)
def lost(f):
    if f[0] in ("D", "A", "P"):
        OUT.write(json.dumps({"t": "L", "k": f[0], "key": f[1]}) + "\n")
rets = {}
class Ret(gdb.Breakpoint):
    def __init__(self, ra):
        super().__init__("*%d" % ra, internal=True); self.ra = ra
    def stop(self):
        try:
            ctx = reg("r15"); f = inflight.get(ctx)
            if f is None or f[3] != self.ra or f[4] != reg("rsp"):
                return False
            del inflight[ctx]
            kind, key, args = f[:3]; rax = reg("rax")
            if kind in ("D", "A", "P"):
                if kind == "D":
                    res = None if rax == NONV else value(rax)
                else:
                    res = value(rd64(ctx + 0x68)) if rax == xret() else None
                if res is not None:
                    OUT.write(json.dumps({"t": "B", "k": kind, "key": key, "args": args, "res": res}) + "\n")
                else:
                    r = {"t": "R", "k": kind, "key": key} if kind == "D" or rax == 0 else {"t": "X", "k": kind, "key": key, "sym": symof(rax)}
                    OUT.write(json.dumps(r) + "\n")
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
    ctx = reg("r15"); ra = ra_now(); f = inflight.get(ctx)
    if f is not None:
        lost(f)
    inflight[ctx] = (kind, key, args, ra, reg("rsp") + 8)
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
            args = [value(rd64(p + 0x68 + 8 * i), ARG_LIMIT) for i in range(min(a, 16))]
            sp = reg("rsp"); ra = rd64(sp)
            nifpend[(ra, sp)] = (m, f, a, args, p, p in parked)   # re-entry of a parked call: step_nif reports it
            if ra not in nifrets:
                nifrets[ra] = NifRet(ra)
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": "nif"}) + "\n")
        return False
DARITY = {}     # direct BIF id -> arity (direct_bif.rs): only its own arguments are read
_db = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../crates/beamc-core/src/abi_names/direct_bif.rs")
import re  # noqa: E402
DARITY.update({int(m.group(1)): int(m.group(2)) for m in re.finditer(r'(\d+) => "[^"]+", "[^"]+", (\d+);', open(_db).read())})
def dynamic(m, f, ar):
    ctx = reg("r15")
    track("P", [m, f, ar], [value(rd64(ctx + 0x68 + 8 * i), ARG_LIMIT) for i in range(min(ar, 16))])
class Entry(gdb.Breakpoint):
    def __init__(self, name, kind):
        super().__init__("*" + name, internal=True); self.kind = kind
    def stop(self):
        try:
            k = self.kind; rsi = reg("rsi")
            if k == "D":
                key = (rsi & 0xFFFFFFFF) >> 20
                track("D", key, [value(reg(r), ARG_LIMIT) for r in ("rdx", "rcx", "r8")[:DARITY.get(key, 3)]])
            elif k == "A":
                ar = (rsi >> 32) & 0xFFFF; ctx = reg("r15")
                track("A", rsi, [value(rd64(ctx + 0x68 + 8 * i), ARG_LIMIT) for i in range(min(ar, 16))])
            elif k == "P":
                f = inflight.get(reg("r15"))
                if f is not None and f[3] == ra_now() and f[4] == reg("rsp") + 8:
                    return False              # the packed thunk or an ApplyFun tail-jumped here: the same call
                dynamic(rsi, reg("rdx"), reg("rcx"))
            elif k == "M":
                track("M", None, None)
            elif k == "W":
                track("W", rsi, None)
            elif k == "F":
                fv, ar = value(rsi, ARG_LIMIT), reg("rdx")
                OUT.write(json.dumps({"t": "F", "fun": fv, "arity": ar}) + "\n")
                if fv[0] == "export" and fv[3] is not None and fv[3] >> 4 == ar:
                    dynamic(fv[1], fv[2], ar)  # an export fun: a builtin answers as M:F/A does
        except Exception as e:
            OUT.write(json.dumps({"t": "err", "e": repr(e), "k": self.kind}) + "\n")
        return False
gdb.execute("set pagination off"); gdb.execute("set confirm off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti > /dev/null")
inf = gdb.selected_inferior()
bad = 0
for n, k in (("beamrt_call_bif_direct", "D"), ("beamrt_apply_mfa_packed_thunk", "A"), ("beamrt_apply_mfa_thunk", "P"), ("beamrt_recv_peek_thunk", "M"),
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
for f in inflight.values():
    lost(f)
OUT.write(json.dumps({"t": "end", "bad": bad}) + "\n")   # the run reached its end with every breakpoint set
OUT.close()
print("ORC EXIT %s BAD %d" % (gdb.convenience_variable("_exitcode"), bad))
