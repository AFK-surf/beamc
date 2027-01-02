"""gdb -q -batch -x aprobe.py --args <exe built with --keep-symbols>   (env APROBE_OUT, APROBE_LAYOUT, APROBE_SM)
The runtime thunks compiled code calls, on AArch64: one JSON line per call with what C1 to C5, C8, C10, C16 to C18,
C21, C22, C25, C26 and C33 to C36 read (acheck.py), at the thunk's first instruction and where the call returns. probe.py is x86-64's; the frames
of the stack (frames.py), the terms' values (termfp.py), a fun's cell and descriptor (funcells.py) and what the process
holds elsewhere (procroots.py) are read by one code on both.

At a thunk's first instruction nothing has moved yet: SP is the process's, x28 its ProcessCtx, x30 where the
call returns, x1 and on the arguments (`compiled_thunks!`, asm_ctx.rs). A return has the same SP (a call
pushes nothing) and its result in x0. A process has one call in flight, so a call is known by its ctx, and
ends where compiled code runs on at its x30 with its ctx or its SP: the other of the two is then C1's or C2's to
judge. Unreturned, it ends when its ctx makes another: an exit, a raise, a restart, or another process at the same
address (`Process.id` tells). ApplyMfaPacked and ApplyFun jump on to `apply_mfa_or_arg_row`, which is not probed."""
import collections, gdb, hashlib, json, os, re, struct, subprocess, sys, traceback
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cmpval, frames, funcells, mqstate, procroots, termfp  # noqa: E402  (no gdb)
from acheck import live_x, thunks  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = open(os.environ["APROBE_OUT"], "w")
LAYOUT = json.load(open(os.environ["APROBE_LAYOUT"]))
ROWS = json.load(open(os.path.join(HERE, "rows-a64.json")))
ROW = {**ROWS["rows"], **ROWS["others"]}
COLLECTING = {c for c, row in ROW.items() if row["collects"]}
CSRS, CTXOFF = ROWS["arch"]["csrs"], ROWS["abi"]["ctxOff"]
REGS = ["x%d" % i for i in range(31)]
X_EXTRA, X_EXTRA_BYTES = CTXOFF["x15"] + 8, 8 * 240  # abi.rs CTX_OFF_X_EXTRA, CTX_X_EXTRA_COUNT
NON_VALUE, MASK = int(ROWS["consts"]["theNonValue"], 0), (1 << 64) - 1
LIMIT = int(os.environ.get("APROBE_LIMIT", "200000"))
NODES, MESSAGES = 20000, 1 << 20
RECV = {"rt.RecvPeek", "rt.RecvNext", "rt.RecvRemove", "rt.RecvWait"}
ONLY = COLLECTING if os.environ.get("APROBE_COLLECTING") == "1" else None  # these thunks alone (a boot calls the others often)
inf = None
pending, waiting, returns, restores, symbols = {}, collections.Counter(), {}, {}, {}
n, ended, errors, collections_of = [0], collections.Counter(), [], collections.Counter()


def rd(a, k):
    if a < 0 or k < 0 or a + k > (1 << 64):
        return None
    try:
        return bytes(inf.read_memory(a, k))
    except (gdb.MemoryError, OverflowError):
        return None


def rd64(a):
    b = rd(a, 8)
    return None if b is None else struct.unpack("<Q", b)[0]


def fp(w):
    """The term as a hash of its value, None when it is not read; "~" ahead when a node of it (a
    closure, a record) is known by its kind only; a map by its bindings in storage order."""
    t = cmpval.tree(w, rd64, rd, NODES)
    if t is None:
        return None
    h, work, weak = hashlib.sha1(), [t], ""
    while work:
        x = work.pop()
        if isinstance(x, list):
            h.update(b"[%d" % len(x))
            weak = "~" if x[:1] == ["opaque"] else weak
            work += reversed(x)
        else:
            h.update(repr(x).encode() + b",")
    return weak + h.hexdigest()


def where(pc):
    if pc not in symbols:
        try:
            symbols[pc] = gdb.execute("info symbol %d" % pc, to_string=True).split(" in section")[0].strip()
        except gdb.error:
            symbols[pc] = "?"
    return symbols[pc]


def snap(callee, ctx, sp, names):
    """`ctx`: the call's own, which x28 is again at the return if C2 holds."""
    fr = gdb.selected_frame()
    pe = rd(ctx + LAYOUT["pending_exit"], LAYOUT["pending_exit_bytes"])
    s = {"sp": sp, "pc": int(fr.pc()) & MASK, "x": {k: int(fr.read_register(k)) & MASK for k in (REGS if callee in ROW else names)},
         "stk": [rd64(ctx + LAYOUT["stack_lo"]), rd64(ctx + LAYOUT["stack_hi"])],
         "pe": pe.hex() if pe else None, "switches": rd64(ctx + LAYOUT["context_switches"])}
    if callee in ROW:
        s["ctx"] = rd(ctx, max(CTXOFF.values()) + 8).hex()
        extra = rd64(ctx + X_EXTRA)
        buf = rd(extra, X_EXTRA_BYTES) if extra else None
        s["xextra"] = {"x_extra": extra, "stack_lo": s["stk"][0], "buf": buf and hashlib.sha1(buf).hexdigest()}
    if callee in RECV:
        s["mq"] = mqstate.mq_state(ctx, LAYOUT, rd, rd64, NON_VALUE, MESSAGES, fp)
    return s


def resolving(e, s, by):
    """C16, C17, C25 and C26: what a call that makes or resolves a fun is given (at the call) and gives (at its return)."""
    c, ctx, x, pre = e["callee"], e["ctx"], s["x"], e["pre"]
    top, gc = x["x%d" % ROWS["arch"]["heapReg"]], collections_of[ctx]
    if c in funcells.FUN_ROWS:
        if s is pre:
            s["fun_in"] = funcells.fun_in(c, [x["x1"], x["x2"], x["x3"]], ctx, s["ctx"], top, gc)
        else:
            s["fun_out"] = funcells.fun_out(c, pre["fun_in"], x["x0"], ctx, s["ctx"], top, gc)
    arity = pre["x"]["x1"] >> 32 & 0xFFFF
    if c == "thunk.applyMfaPacked" and arity > ROWS["abi"]["xRegs"]:
        s["xx"] = funcells.xx_state(ctx, arity, s["ctx"], by[1])


def ctx_terms(e, s, word):
    """C5: the fields of ctx that a collection may move, as terms: the exception's and the live x registers."""
    live = ["x%d" % i for i in range(min(live_x(e, ROW[e["callee"]]), ROWS["abi"]["xRegs"]))]
    ctx = bytes.fromhex(s["ctx"])
    words = {f: struct.unpack_from("<Q", ctx, CTXOFF[f])[0] for f in ("excReason", "excTrace", *live)}
    return {f: {"word": w, "fp": termfp.fingerprint(w, word)} for f, w in words.items()}


def terms_of(s):
    """(a word of memory, what roots_enter and roots_leave read by) while the process is stopped here."""
    word, seen = termfp.term_reader(), {}
    return word, (lambda k: s["x"]["x%d" % CSRS[k]], word, lambda w: termfp.fingerprint(w, word, seen))


def lists_of(ctx, by):
    return procroots.read(ctx, LAYOUT, rd, rd64, NON_VALUE, by[2])


def before(e, s, sp):
    """What the clauses on a collection read before the call: C5's terms, C18's stack, C3's roots, C21's, C10's and C36's."""
    ctx, (word, by) = e["ctx"], terms_of(s)
    marks = frames.return_marks(ctx)
    walk = frames.marked_walk(e["ra"], sp, word, marks)
    s.update(c5=ctx_terms(e, s, word), c5_heap=frames.heap_bounds(ctx), c36=lists_of(ctx, by), c18=frames.c18_enter(e["id"], sp, ctx, walk, marks))
    s.update(frames.roots_enter(walk, sp, *by))
    resolving(e, s, by)
    if walk["frames"] is not None:
        model = {k for r, _, _ in walk["frames"] for (kind, _, k) in r[2] if kind == 0}
        e["roots"] = {"model": sorted(model), "real": sorted({k for k, _ in frames._csr_reg_roots_from_frames(walk["frames"])}),
                      "complete": walk["c18_complete"]}
    e["collections"] = collections_of[ctx]


def after(e, s, sp):
    marks = frames.return_marks(e["ctx"])
    pre, (word, by) = e["pre"], terms_of(s)
    if marks and sp == pre["sp"]:
        frames.marked_walk(e["ra"], sp, word, marks)
    s.update(c5=ctx_terms(e, s, word), c5_heap=frames.heap_bounds(e["ctx"]), c18=frames.c18_leave(e["id"], sp, marks),
             c36=procroots.stale(pre["c36"], lists_of(e["ctx"], by)), c5_collected=collections_of[e["ctx"]] > e["collections"])
    resolving(e, s, by)
    if sp != pre["sp"]:
        return  # C1's to judge: the roots are not at these places from here
    s.update(frames.roots_leave(pre, sp, *by))
    for c, now in zip(pre.get("c10") or [], s.get("c10") or []):
        ra = frames.arm_restore(e["id"], sp, c, e["ctx"], now["word"], marks)
        if ra is not None:
            if ra not in restores:
                restores[ra] = Restore("*%d" % ra, internal=True)
                restores[ra].pc = ra
            restores[ra].enabled = True


def close(ctx, post, why):
    e = pending.pop(ctx)
    frames.c18_pre.pop(e["id"], None)
    waiting[e["ra"]] -= 1
    if not waiting[e["ra"]]:
        returns[e["ra"]].enabled = False  # a grow returns into a prologue, which every later call passes
    ended[why] += 1
    e.update(post=post, why=why)
    OUT.write(json.dumps(e) + "\n")


class Stop(gdb.Breakpoint):
    def stop(self):
        try:
            fr = gdb.selected_frame()
            self.at(*(int(fr.read_register(r)) & MASK for r in ("x28", "sp", "x30")))
        except Exception:
            errors.append(traceback.format_exc())
        return False


class Return(Stop):
    def at(self, ctx, sp, _):
        e = pending.get(ctx)
        if e is None or e["ra"] != self.pc:
            # not this process's call; but one on its stack here is, and came back with another ctx (C2)
            e = next((p for p in pending.values() if (p["ra"], p["pre"]["sp"]) == (self.pc, sp)), None)
        if e is None:
            return
        if e["id_word"] != rd64(e["ctx"] + LAYOUT["id"]):
            return close(e["ctx"], None, "another process")
        s = snap(e["callee"], e["ctx"], sp, ("x0", "x28"))
        s["entered"] = where(s["x"]["x0"]) if e["callee"] in ("thunk.applyMfaPacked", "rt.ApplyMfa") else None
        if "collections" in e:
            after(e, s, sp)
        close(e["ctx"], s, "returned")


class Restore(Stop):
    """Where a younger frame that saved a caller's root returns to: its FrameExit has reloaded the register."""
    def at(self, ctx, sp, _):
        fr = gdb.selected_frame()
        for r in frames.restored(self.pc, sp, ctx, lambda k: int(fr.read_register("x%d" % CSRS[k])) & MASK, termfp.fingerprint):
            OUT.write(json.dumps({"c10restore": r}) + "\n")
        self.enabled = any(k[0] == self.pc for k in frames.restores)


class Collection(gdb.Breakpoint):
    """`beamrt::gc::collect_inner`, which every collection runs, on its Process: the ctx's address (`from_ctx`)."""
    def stop(self):
        try:
            collections_of[int(gdb.selected_frame().read_register("x0")) & MASK] += 1
        except Exception:
            errors.append(traceback.format_exc())
        return False


class Entry(Stop):
    def at(self, ctx, sp, ra):
        e = pending.get(ctx)
        if e is not None:
            close(ctx, None, "another call" if e["id_word"] == rd64(ctx + LAYOUT["id"]) else "another process")
        if n[0] >= LIMIT:
            raise RuntimeError("more than %d calls" % LIMIT)
        n[0] += 1
        frames.purge_restores(sp, ctx)
        s = snap(self.callee, ctx, sp, ("x1", "x2", "x28"))
        e = pending[ctx] = {"id": n[0], "callee": self.callee, "ra": ra, "site": where(ra), "ctx": ctx,
                            "id_word": rd64(ctx + LAYOUT["id"]), "pre": s}
        if self.callee in COLLECTING:
            before(e, s, sp)
        if ra not in returns:
            returns[ra] = Return("*%d" % ra, internal=True)
            returns[ra].pc = ra
        waiting[ra] += 1
        returns[ra].enabled = True


for c in ("pagination off", "confirm off", "print thread-events off"):
    gdb.execute("set " + c)
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti")
inf = gdb.selected_inferior()
frames.rd, frames.rd64, frames.LAYOUT, frames.PUSH, frames.HEAP_TOP = rd, rd64, LAYOUT, ROWS["arch"]["raPush"], CTXOFF["heapTop"]
frames.SM = {r[0]: r for r in json.load(open(os.environ["APROBE_SM"]))["rows"]}
termfp.rd, termfp.rd64, termfp.DEC_LIMIT = rd, rd64, int(os.environ.get("APROBE_DECODE_LIMIT", "20000"))
frames.mark_symbols(gdb)
frames.CODE_START = int(gdb.parse_and_eval("(unsigned long)&beamc_code_start")) & MASK
funcells.rd, funcells.rd64, funcells.where, funcells.LAYOUT, funcells.CTXOFF, funcells.DEC_LIMIT = rd, rd64, where, LAYOUT, CTXOFF, termfp.DEC_LIMIT
funcells.APPLY = funcells.apply_atoms(os.environ.get("APROBE_GLOBALS"))
OUT.write(json.dumps({"code_start": frames.CODE_START}) + "\n")
symbol = {p[2]: int(p[0], 16) for p in (l.split() for l in subprocess.run(
    ["nm", gdb.current_progspace().filename], capture_output=True, text=True, check=True).stdout.splitlines()) if len(p) == 3}
collectors = [a for name, a in symbol.items() if re.search(r"6beamrt2gc13collect_inner", name)]
if not collectors:
    raise SystemExit("aprobe: no beamrt::gc::collect_inner")  # no collection would be seen
for a in collectors:
    Collection("*%d" % (a - symbol["beamc_code_start"] + frames.CODE_START), internal=True)
for symbol, callee in thunks().items():
    # the first instruction: a breakpoint by name may land after it. A symbol that is not there ends the script
    if ONLY is None or callee in ONLY:
        Entry("*" + symbol, internal=True).callee = callee
while inf.is_valid() and inf.pid and inf.threads():
    try:
        gdb.execute("continue")
    except gdb.error as e:
        errors.append("continue: %s" % e)
        break
for ctx in list(pending):
    e = pending.pop(ctx)
    e.update(post=None, why="the end")
    OUT.write(json.dumps(e) + "\n")
    ended["the end"] += 1
try:
    code = int(gdb.parse_and_eval("$_exitcode"))
except (gdb.error, ValueError):
    code = None
OUT.write(json.dumps({"c10abandoned": frames.abandoned[0] + len(frames.restores)}) + "\n")
OUT.write(json.dumps({"end": n[0], "ended": ended, "collections": sum(collections_of.values()), "exit": code, "errors": len(errors), "first": errors[:3]}) + "\n")
OUT.close()
