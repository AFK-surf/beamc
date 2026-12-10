#!/usr/bin/env python3
"""Proof-mode measurement (never commit). Run from repo root after `cargo build --release`."""
import hashlib, importlib.util, json, os, statistics, subprocess, sys, time
from pathlib import Path

ROOT = Path.cwd()
spec = importlib.util.spec_from_file_location("cib", ROOT / "scripts/ci-bench.py")
cib = importlib.util.module_from_spec(spec); sys.modules["cib"] = cib; spec.loader.exec_module(cib)
BEAMC = ROOT / "target/release/beamc"
BEAMRT = ROOT / "target/release/libbeamrt.a"
OUT = ROOT / "pm_out"; OUT.mkdir(exist_ok=True)
PAIRS = int(os.environ.get("PM_PAIRS", "7"))
MODES = ("normal", "proof")
res = {"pairs": PAIRS}
cib.CLBG_TASKS = [t for t in cib.CLBG_TASKS if t[3] is None]

def env(mode):
    e = dict(os.environ); e.pop("BEAMC_PROOF_MODE", None)
    if mode == "proof": e["BEAMC_PROOF_MODE"] = "1"
    return e

def run(cmd, mode=None, stdin=None, capture=True):
    """(wall_s, cpu_s, stdout) with exact child CPU via wait4."""
    fin = open(stdin, "rb") if stdin else subprocess.DEVNULL
    t0 = time.perf_counter()
    p = subprocess.Popen([str(c) for c in cmd], stdin=fin, stdout=subprocess.PIPE if capture else subprocess.DEVNULL,
                         stderr=subprocess.PIPE, env=env(mode) if mode else None)
    out = p.stdout.read() if capture else b""
    err = p.stderr.read()
    _, status, ru = os.wait4(p.pid, 0)
    wall = time.perf_counter() - t0
    if stdin: fin.close()
    if os.waitstatus_to_exitcode(status) != 0:
        raise RuntimeError(f"{cmd} failed: {err[-2000:]!r}")
    return wall, ru.ru_utime + ru.ru_stime, out

def secs(path):
    s = cib.read_elf64_sections(Path(path).read_bytes())
    return {"file": Path(path).stat().st_size, "text": s.get(".text", 0)}

def order(n):  # ABBA
    o = []
    for i in range(n):
        o += list(MODES) if i % 2 == 0 else list(reversed(MODES))
    return o

def med(xs): return statistics.median(xs)

def save():
    (OUT / "results_rt.json").write_text(json.dumps(res, indent=1))

ARGS = {"binarytrees": "19", "fannkuchredux": "11", "fasta": "5000000", "mandelbrot": "8000",
        "nbody": "5000000", "pidigits": "7500", "spectralnorm": "3000"}
res["clbg"] = {}
exes = {m: {} for m in MODES}
for task, _, _, _ in cib.CLBG_TASKS:
    beams = cib.clbg_world(task)
    for m in MODES:
        exe = OUT / f"{task}_{m}"
        run([BEAMC, "--emit", "exe", "--entry", f"{task}:main/1", "--runtime", BEAMRT, "-o", exe, *beams], m)
        exes[m][task] = exe
for task, _, _, _ in cib.CLBG_TASKS:
    arg = ARGS[task]
    r = res["clbg"][task] = {"bench_arg": arg}
    outs = {m: run([exes[m][task], arg])[2] for m in MODES}
    r["out_bytes"] = len(outs["normal"])
    r["bench_outputs_identical"] = outs["normal"] == outs["proof"]
    del outs
    wall = {m: [] for m in MODES}; cpu = {m: [] for m in MODES}
    for m in order(PAIRS):
        w, c, _ = run([exes[m][task], arg], capture=False)
        wall[m].append(w); cpu[m].append(c)
    r["wall"] = wall; r["cpu"] = cpu
    r["wall_median"] = {m: med(wall[m]) for m in MODES}
    r["cpu_median"] = {m: med(cpu[m]) for m in MODES}
    r["wall_ratio"] = r["wall_median"]["proof"] / r["wall_median"]["normal"]
    print(task, arg, "wall med", {m: round(r["wall_median"][m], 3) for m in MODES},
          "min/max", {m: (round(min(wall[m]), 3), round(max(wall[m]), 3)) for m in MODES},
          "ratio %.3f" % r["wall_ratio"], "identical", r["bench_outputs_identical"], "out_bytes", r["out_bytes"], flush=True)
    os.system("uptime")
    save()
print("DONE")
