#!/usr/bin/env python3
"""Reading (b3): where hello88's run halts at the certified image's runtime gate, measured on
the commit under test (not a constant).

usage: b3.py [--gate log] <beamc> <libbeamrt.a> <otp-root> <out-dir> <beamc sha> <hello88 .beam>...

`--gate log` (lead 12-15): instead of halting at the first, run the production build through with
the gate off and list every call the gate would refuse, with counts (<out-dir>/b3-gate-log.json
and .tsv): calls through a compiled code's direct BIF slot (`beamrt_call_bif_direct`, the BIF
from `abi_names/direct_bif.rs`) and the builtin branch of `apply_mfa_packed` (dynamic M:F(A);
a return through `beamc_xret` or a raise), each MFA outside this tree's `ADMITTED`
(`mach_verify/linear/table.rs`). Not covered (the file says so): calls the runtime makes through
the BIF index on its own (export funs, spawned MFAs, apply inside a BIF) and NIF functions.

The production build of hello88 (entry init:boot/1, OTP's start.boot, `-s hello main -s init
stop`) runs under gdb with the runtime's own certified gate switched on before any code runs
(`beamrt::certified::ENABLED`, the flag `program::link_bif_families` sets in a certified image):
the instance ends (`fatal::gated`, exit 78) at the first builtin, direct slot, NIF or on-load
control call the runtime's admitted list (`F0_BUILTINS`, this tree's) does not hold, and the
gate's message names it. Every compiled function's first entry is recorded in order (one-shot
breakpoints), so `functions_before` is the number of distinct functions entered before the halt. The
code is the production build's (the certified build cannot build this program yet); the gate and
its list are this commit's. Writes <out-dir>/b3.json only when measured: the gate's message with exit 78, or exit 0 (ran
through); a breakpoint that could not be set, a signal or any other exit is not a reading (non-zero).
"""
import json, os, re, subprocess, sys, tempfile, time

GATE_LOG = sys.argv[1:3] == ["--gate", "log"]
argv = sys.argv[3:] if GATE_LOG else sys.argv[1:]
beamc, rt, otp, out, sha = argv[0:5]
beams = argv[5:]
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.makedirs(out, exist_ok=True)
exe = os.path.join(out, "hello88-b3.exe")
cmd = [beamc, "--target", "x86_64-linux", "--emit", "exe", "--keep-symbols", "--entry", "init:boot/1",
       "--runtime", rt, "-o", exe, "--keep-boot", os.path.join(otp, "bin", "start.boot"), "--keep-module", "hello",
       "--boot-arg", "-noshell", "--boot-arg", "-s", "--boot-arg", "hello", "--boot-arg", "main",
       "--boot-arg", "-s", "--boot-arg", "init", "--boot-arg", "stop"] + beams

def admitted_mfas():
    src = open(os.path.join(ROOT, "crates/beamc-core/src/mach_verify/linear/table.rs")).read()
    rows = ["%s:%s/%s" % m.groups() for m in
            re.finditer(r'(?<![A-Za-z])Admitted \{\s*module:\s*"([^"]+)",\s*function:\s*"([^"]+)",\s*arity:\s*(\d+)[^}]*\}', src)]
    n = re.search(r"pub const ADMITTED_COUNT: usize = (\d+);", src)
    if not rows or not n or len(rows) != int(n.group(1)):
        sys.exit("b3: read %d rows of ADMITTED, ADMITTED_COUNT says %s" % (len(rows), n.group(1) if n else "nothing"))
    return set(rows)

def direct_bifs():
    src = open(os.path.join(ROOT, "crates/beamc-core/src/abi_names/direct_bif.rs")).read()
    rows = {int(m.group(1)): "%s:%s/%s" % (m.group(2), m.group(3), m.group(4))
            for m in re.finditer(r'(\d+) => "([^"]+)", "([^"]+)", (\d+);', src)}
    # fail closed as admitted_mfas: every `N =>` row line parsed, ids dense 0..n-1
    lines = len(re.findall(r'^\s*\d+ => "', src, re.M))
    if not rows or lines != len(rows) or sorted(rows) != list(range(len(rows))):
        sys.exit("b3: read %d direct BIF rows of %d row lines" % (len(rows), lines))
    return rows

def atom_names(exe):
    """`beamc_atom_table` of the image, in the three layouts `beamrt::program::read_atoms` reads."""
    import struct, zlib
    tab = None
    for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if len(p) == 4 and p[3] == "beamc_atom_table":
            tab = (int(p[0], 16), int(p[1], 16))
    if tab is None:
        sys.exit("b3: no beamc_atom_table in the image")
    t = None
    for l in subprocess.run(["readelf", "-lW", exe], capture_output=True, text=True).stdout.splitlines():
        p = l.split()
        if p[:1] == ["LOAD"]:
            o, va, fs = int(p[1], 16), int(p[2], 16), int(p[4], 16)
            if va <= tab[0] < va + fs:
                with open(exe, "rb") as f:
                    f.seek(o + tab[0] - va); t = f.read(tab[1])
    n, extra = struct.unpack_from("<II", t, 0)
    if extra == 0:
        blob = 8 + 8 * n
        return [t[blob + o:blob + o + ln].decode(errors="replace")
                for o, ln in (struct.unpack_from("<II", t, 8 + 8 * i) for i in range(n))]
    dlen, nb = struct.unpack_from("<II", t, 8)
    if extra == 2:
        d = zlib.decompress(t[20:20 + dlen]); pool = t[20 + dlen:20 + dlen + nb]
    else:
        d = t[16:16 + dlen]; pool = t[16 + dlen:16 + dlen + nb]
    names, i, nxt = [], [0], 0
    def uleb():
        v = s = 0
        while True:
            b = d[i[0]]; i[0] += 1; v |= (b & 127) << s; s += 7
            if b < 128:
                return v
    for _ in range(n):
        c = uleb(); ln = c >> 1
        if c & 1:
            st = uleb()
        else:
            st = nxt; nxt += ln
        names.append(pool[st:st + ln].decode(errors="replace"))
    return names

def gate_log(exe, out, sha):
    admitted, dbif, atoms = admitted_mfas(), direct_bifs(), atom_names(exe)
    work = tempfile.mkdtemp(dir=out)
    log = os.path.join(work, "calls.txt")
    script = os.path.join(work, "gatelog_gdb.py")
    open(script, "w").write(r"""
import gdb, struct
out = open(%(log)r, "w")
pending = {}
XRET = []   # read after starti: the image is position independent
DEBUG = %(debug)r
def xret():
    if not XRET:
        XRET.append(int(gdb.parse_and_eval("(unsigned long)&beamc_xret")))
    return XRET[0]
inf = None
class Ret(gdb.Breakpoint):
    def __init__(self, ra):
        super().__init__("*%%d" %% ra, internal=True); self.ra = ra
    def stop(self):
        sp = int(gdb.parse_and_eval("$rsp")); rax = int(gdb.parse_and_eval("$rax"))
        lst = pending.get(self.ra, [])
        for i, (rsp, packed) in enumerate(lst):
            if rsp + 8 == sp:
                del lst[i]
                if rax == xret() or rax == 0:
                    out.write("A %%d\n" %% packed)
                elif DEBUG:
                    out.write("R %%x %%s\n" %% (rax, gdb.execute("info symbol %%d" %% rax, to_string=True).strip().replace(" ", "_")))
                break
        return False
rets = {}
class Entry(gdb.Breakpoint):
    def __init__(self, name, kind):
        super().__init__(name, internal=True); self.kind = kind
    def stop(self):
        rsi = int(gdb.parse_and_eval("$rsi")) & 0xFFFFFFFFFFFFFFFF
        if self.kind == "D":
            out.write("D %%d\n" %% ((rsi & 0xFFFFFFFF) >> 20))
        else:
            rsp = int(gdb.parse_and_eval("$rsp"))
            ra = struct.unpack("<Q", bytes(gdb.selected_inferior().read_memory(rsp, 8)))[0]
            if ra not in rets:
                rets[ra] = Ret(ra)
            pending.setdefault(ra, []).append((rsp, rsi))
        return False
gdb.execute("set pagination off"); gdb.execute("set confirm off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti > /dev/null")
bad = 0
for n, k in (("beamrt_call_bif_direct", "D"), ("beamrt_apply_mfa_packed_thunk", "A")):
    b = Entry(n, k)
    if b.pending or not b.locations:
        bad += 1
while True:
    try: gdb.execute("continue")
    except gdb.error: break
    i = gdb.selected_inferior()
    if not i.is_valid() or i.pid == 0 or not i.threads(): break
out.close()
print("GATELOG EXIT %%s FAILED_BPS %%d" %% (gdb.convenience_variable("_exitcode"), bad))
""" % {"log": log, "debug": bool(os.environ.get("B3_GATE_DEBUG"))})
    t0 = time.time()
    g = subprocess.run(["gdb", "-q", "-batch", "-x", script, "--args", exe], capture_output=True, text=True,
                       cwd=work, timeout=int(os.environ.get("B3_TIMEOUT", "1800")))
    m = re.search(r"GATELOG EXIT (\S+) FAILED_BPS (\d+)", g.stdout)
    if not m or int(m.group(2)) > 0:
        sys.exit("b3 --gate log: gdb did not finish or an entry breakpoint failed: " + (g.stdout + g.stderr)[-300:])
    exit_code = None if m.group(1) == "None" else int(m.group(1))
    if exit_code != 0:
        sys.exit("b3 --gate log: the production run ended with exit %s" % exit_code)
    calls = {}
    for l in open(log):
        if l[:1] in "XR":
            continue
        kind, v = l.split()
        v = int(v)
        if kind == "D":
            mfa = dbif.get(v, "bif#%d" % v)
        else:
            mo, fu, ar = v & 0xFFFF, (v >> 16) & 0xFFFF, (v >> 32) & 0xFFFF
            mfa = "%s:%s/%d" % (atoms[mo], atoms[fu], ar) if mo < len(atoms) and fu < len(atoms) else "atom#%d:atom#%d/%d" % (mo, fu, ar)
        calls.setdefault(mfa, [0, 0])[0 if kind == "D" else 1] += 1
    refused = {k: v for k, v in calls.items() if k not in admitted}
    res = {
        "beamc_sha": sha, "exit": exit_code, "seconds": round(time.time() - t0, 1),
        "admitted": sorted(admitted),
        "refused_mfas": len(refused), "refused_calls": sum(sum(v) for v in refused.values()),
        "admitted_calls": sum(sum(v) for k, v in calls.items() if k in admitted),
        "refused": {k: {"direct": v[0], "apply": v[1]} for k, v in sorted(refused.items(), key=lambda kv: -sum(kv[1]))},
        "covered": ["direct BIF slots (beamrt_call_bif_direct)", "apply_mfa_packed builtin branch (dynamic M:F(A))"],
        "not_covered": ["calls the runtime makes through the BIF index on its own (export funs, spawned MFAs, apply inside a BIF)", "NIF functions"],
    }
    json.dump(res, open(os.path.join(out, "b3-gate-log.json"), "w"), indent=1)
    with open(os.path.join(out, "b3-gate-log.tsv"), "w") as f:
        f.write("mfa\tcalls\tdirect\tapply\n")
        for k, v in res["refused"].items():
            f.write("%s\t%d\t%d\t%d\n" % (k, v["direct"] + v["apply"], v["direct"], v["apply"]))
    print("b3 --gate log: %d refused MFAs, %d calls (admitted %d calls; %.0f s)" %
          (res["refused_mfas"], res["refused_calls"], res["admitted_calls"], res["seconds"]))

b = subprocess.run(cmd, capture_output=True, text=True)
if b.returncode != 0:
    sys.exit("b3: build failed: " + (b.stderr.strip().splitlines() or ["?"])[-1])
syms = subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines()
if GATE_LOG:
    gate_log(exe, out, sha)
    sys.exit(0)
enabled = [l.split()[2] for l in syms if len(l.split()) == 3 and "9certified7ENABLED" in l.split()[2]]
if len(enabled) != 1:
    sys.exit("b3: beamrt::certified::ENABLED not found exactly once in the image (%d)" % len(enabled))
funcs = [l.split()[2] for l in syms if len(l.split()) == 3 and l.split()[1] in "tT" and re.match(r"beamx?[._]", l.split()[2])]
work = tempfile.mkdtemp(dir=out)
fl = os.path.join(work, "funcs.txt"); open(fl, "w").write("\n".join(funcs) + "\n")
trace, err = os.path.join(work, "entries.txt"), os.path.join(work, "stderr.txt")
script = os.path.join(work, "b3_gdb.py")
open(script, "w").write(r'''
import gdb
names = [l.strip() for l in open(%(fl)r) if l.strip()]
out = open(%(trace)r, "w")
class Once(gdb.Breakpoint):
    def __init__(self, name):
        super().__init__("*(void(*)())&'%%s'" %% name, internal=True); self.n = name
    def stop(self):
        out.write(self.n + "\n"); self.enabled = False; return False
gdb.execute("set pagination off"); gdb.execute("set confirm off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti 2> %(err)s")
gdb.execute("set var *(unsigned char *)&'%(enabled)s' = 1")
bad = 0
for n in names:
    try: Once(n)
    except gdb.error: bad += 1
while True:
    try: gdb.execute("continue")
    except gdb.error: break
    i = gdb.selected_inferior()
    if not i.is_valid() or i.pid == 0 or not i.threads(): break
out.close()
code = gdb.convenience_variable("_exitcode")
print("B3 EXIT %%s FAILED_BPS %%d" %% (code, bad))
''' % {"fl": fl, "trace": trace, "err": err, "enabled": enabled[0]})
t0 = time.time()
g = subprocess.run(["gdb", "-q", "-batch", "-x", script, "--args", exe], capture_output=True, text=True,
                   cwd=work, timeout=int(os.environ.get("B3_TIMEOUT", "1800")))
m = re.search(r"B3 EXIT (\S+) FAILED_BPS (\d+)", g.stdout)
if not m:
    sys.exit("b3: gdb did not finish: " + (g.stdout + g.stderr)[-300:])
exit_code = None if m.group(1) == "None" else int(m.group(1))
def unesc(s): return re.sub(r"_([0-9a-f]{2})", lambda x: chr(int(x.group(1), 16)), s)
def fname(sym):
    """mod:fun/arity of a compiled function's symbol (`beam__m__f__a`, `beamx__...` its export
    entry, `__fN` a lifted body); the symbol itself when it has another shape."""
    mm = re.match(r"beamx?__(.+?)__(.+)__(\d+)(?:__f\d+)?$", sym)
    return "%s:%s/%s" % (unesc(mm.group(1)), unesc(mm.group(2)), mm.group(3)) if mm else unesc(sym)
entered = []
for l in open(trace):
    f = fname(l.strip()) if l.strip() else None
    if f and f not in entered:
        entered.append(f)
stderr = open(err, errors="replace").read()
gm = re.search(r"beamrt: fail-stop: certified image: (.+?) is not admitted", stderr)
res = {
    "halted_at": gm.group(1) if gm else None,
    "exit": exit_code,
    "functions_before": len(entered) if gm else None,
    "functions_entered": len(entered),
    "functions": entered[:20],
    "caller": entered[-1] if entered else None,
    "beamc_sha": sha,
    "program": "hello88 (hello88.txt), entry init:boot/1, production build",
    "method": "the production build of hello88 under gdb with the runtime's certified gate switched on "
              "before any code runs (beamrt::certified::ENABLED): the first call outside this commit's "
              "F0_BUILTINS ends the instance (exit 78) and the gate names it; functions_before counts "
              "the distinct compiled functions entered before that (one-shot breakpoints)",
    "seconds": round(time.time() - t0, 1),
    "failed_breakpoints": int(m.group(2)),
}
if int(m.group(2)) > 0:
    sys.exit("b3: %s breakpoints could not be set: the count would be short" % m.group(2))
# measured: the gate's message with exit 78, or a run through to exit 0; anything else (a signal,
# another exit code, exit 78 without the message) is not a reading
if not ((gm is not None and exit_code == 78) or (gm is None and exit_code == 0)):
    sys.exit("b3: run ended with exit %s without the gate's message: %s" % (exit_code, stderr[-300:]))
json.dump(res, open(os.path.join(out, "b3.json"), "w"), indent=1)
print("b3: %s after %s functions (%.0f s)" % (res["halted_at"] or "ran through, exit %s" % exit_code,
      res["functions_before"] if gm else len(entered), res["seconds"]))
