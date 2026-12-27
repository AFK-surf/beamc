#!/usr/bin/env python3
"""Reading (b1): hello88 is a certified binary that runs as erl does with the runtime gate never firing
(lead 12-15: b1 = binary ∧ exit 0 ∧ stdout == erl ∧ gate 0).

usage: b1.py [--cut-switch] <beamc> <libbeamrt.a> <otp-root> <out-dir> <beamc sha> <hello88 .beam>...

With --cut-switch the build is `beamc --certified --cut-switch` (cut.sh); nothing else differs.

The four conditions, checked in this order; the reading names the first that fails:
  binary  `beamc --certified` builds hello88 (hello88.txt, entry init:boot/1, OTP's start.boot,
          `-s hello main -s init stop`, the arguments b3.py builds it with) into an executable;
  exit    the certified executable exits 0 (timeout 20 s);
  stdout  its output (stdout then stderr) is byte for byte what `erl -noshell -s hello main -s init
          stop` prints, after two things are removed from erl's side only (`erl_clean`, lead 12-16
          11:36): carriage returns, and the warning OTP's prim_socket prints at on_load when the
          machine has no libsctp (`=ESOCK WARNING MSG==== <timestamp> ===` followed by
          `[UNIX-ESSIO] Failed open sctp dynamic library: libsctp.so.1`): it carries a timestamp and
          depends on the machine, and the compiled image does not print it. Nothing else is dropped;
  gate    the runtime's certified gate never fired: no `beamrt: fail-stop: certified image: ...`
          line and no exit 78 (`fatal::gated`, EX_CONFIG). The gate ends the instance, so a gated
          run also fails `exit`; it is reported as `gate@<what>` (the gate's message names what
          it refused), the more specific of the two.
Writes <out-dir>/b1.json: {"yes": bool, "failed": null|"binary"|"exit"|"stdout"|"gate",
"gate_at": <what the gate refused>|null, the build's message, the run's exit code and output, erl's}.
Exit 0 when measured (whatever the verdict); non-zero when the measurement itself could not run
(erlc / erl / the beams missing).
"""
import json, os, re, subprocess, sys, tempfile

build = ["--certified"]
if sys.argv[1:2] == ["--cut-switch"]:
    build.append(sys.argv.pop(1))
beamc, rt, otp, out, sha = sys.argv[1:6]
beams = sys.argv[6:]
TIMEOUT = 20
os.makedirs(out, exist_ok=True)
erl = os.path.join(otp, "bin", "erl")
for p in [beamc, rt, erl] + beams:
    if not os.path.exists(p):
        sys.exit("b1: %s missing" % p)


def sh(cmd, **kw):
    t = kw.pop("timeout", 600)
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=t, **kw)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return None, "", "timeout after %d s" % t


def erl_clean(s):
    return "\n".join(l for l in s.replace("\r", "").split("\n")
                     if not (l.startswith("=ESOCK WARNING") or l.startswith("[UNIX-ESSIO]"))).strip("\n")


def tail(s, n=3):
    return "\n".join(s.strip().splitlines()[-n:])


boot_args = ["-noshell", "-s", "hello", "main", "-s", "init", "stop"]
res = {"beamc_sha": sha, "program": "hello88 (hello88.txt), entry init:boot/1, certified build (beamc %s)" % " ".join(build),
       "definition": "b1 = binary ∧ exit 0 ∧ stdout == erl ∧ gate 0, checked in that order; `failed` names the first "
                     "condition that does not hold (a gated run is `gate`, not `exit`)",
       "yes": False, "failed": None, "gate_at": None}
with tempfile.TemporaryDirectory(dir=out) as d:
    exe = os.path.join(d, "hello88-b1.exe")
    cmd = [beamc] + build + ["--target", "x86_64-linux", "--emit", "exe", "--entry", "init:boot/1",
           "--runtime", rt, "-o", exe, "--keep-boot", os.path.join(otp, "bin", "start.boot"), "--keep-module", "hello"] \
        + [x for a in boot_args for x in ("--boot-arg", a)] + beams
    rc, so, se = sh(cmd)
    res["build"] = {"exit": rc, "stderr": tail(se)}
    # erl on the same program: the hello88 modules come from the OTP install, hello.beam from its dir
    hello_dir = os.path.dirname([b for b in beams if os.path.basename(b) == "hello.beam"][0])
    erc, eso, ese = sh([erl, "-pa", hello_dir] + boot_args, timeout=TIMEOUT, cwd=d)
    if erc != 0:
        sys.exit("b1: erl exits %s on hello88: %s" % (erc, tail(ese)))
    res["erl"] = {"exit": erc, "out": erl_clean(eso + ese)}
    if rc != 0 or not os.path.exists(exe):
        res["failed"] = "binary"
    else:
        xrc, xso, xse = sh([exe], timeout=TIMEOUT, cwd=d)
        out_s = (xso + xse).replace("\r", "").strip("\n")
        res["run"] = {"exit": xrc, "out": out_s[-4000:]}
        gm = re.search(r"beamrt: fail-stop: certified image: (.+?) is not admitted", xse)
        if gm or xrc == 78:
            res["failed"], res["gate_at"] = "gate", (gm.group(1) if gm else None)
        elif xrc != 0:
            res["failed"] = "exit"
        elif out_s != res["erl"]["out"]:
            res["failed"] = "stdout"
        else:
            res["yes"] = True
json.dump(res, open(os.path.join(out, "b1.json"), "w"), indent=1)
print("b1: %s" % ("yes" if res["yes"] else "no(%s%s)" % (res["failed"], "@" + res["gate_at"] if res["gate_at"] else "")))
