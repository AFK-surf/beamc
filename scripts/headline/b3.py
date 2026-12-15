#!/usr/bin/env python3
"""Reading (b3): where hello88's run halts at the certified image's runtime gate, measured on
the commit under test (not a constant).

usage: b3.py <beamc> <libbeamrt.a> <otp-root> <out-dir> <beamc sha> <hello88 .beam>...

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

beamc, rt, otp, out, sha = sys.argv[1:6]
beams = sys.argv[6:]
os.makedirs(out, exist_ok=True)
exe = os.path.join(out, "hello88-b3.exe")
cmd = [beamc, "--target", "x86_64-linux", "--emit", "exe", "--keep-symbols", "--entry", "init:boot/1",
       "--runtime", rt, "-o", exe, "--keep-boot", os.path.join(otp, "bin", "start.boot"), "--keep-module", "hello",
       "--boot-arg", "-noshell", "--boot-arg", "-s", "--boot-arg", "hello", "--boot-arg", "main",
       "--boot-arg", "-s", "--boot-arg", "init", "--boot-arg", "stop"] + beams
b = subprocess.run(cmd, capture_output=True, text=True)
if b.returncode != 0:
    sys.exit("b3: build failed: " + (b.stderr.strip().splitlines() or ["?"])[-1])
syms = subprocess.run(["nm", exe], capture_output=True, text=True).stdout.splitlines()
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
