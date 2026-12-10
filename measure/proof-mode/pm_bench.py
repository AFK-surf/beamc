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
    (OUT / "results.json").write_text(json.dumps(res, indent=1))

# ---- CLBG: build exe + obj per mode, check correctness at test size
clbg_dir = ROOT / "crates/beamc-driver/tests/clbg_fixtures"
exes = {m: {} for m in MODES}
res["clbg"] = {}
for task, check_arg, bench_arg, fasta_n in cib.CLBG_TASKS:
    r = res["clbg"][task] = {"bench_arg": bench_arg if fasta_n is None else f"fasta({fasta_n}) on stdin"}
    beams = cib.clbg_world(task)
    for m in MODES:
        exe = OUT / f"{task}_{m}"
        w, c, _ = run([BEAMC, "--emit", "exe", "--entry", f"{task}:main/1", "--runtime", BEAMRT, "-o", exe, *beams], m)
        obj = OUT / f"{task}_{m}.o"
        run([BEAMC, "--emit", "obj", "--entry", f"{task}:main/1", "-o", obj, *beams], m)
        expected = (clbg_dir / "expected" / f"{task}.out").read_bytes()
        stdin = (clbg_dir / f"{task}-input.txt") if check_arg == "0" else None
        _, _, got = run([exe, check_arg], stdin=stdin)
        r[m] = {"compile_wall": w, "compile_cpu": c, "exe": secs(exe), "obj": secs(obj),
                "test_size_matches_expected": got == expected}
        exes[m][task] = exe
    print(task, json.dumps(r), flush=True)
save()

# ---- W1 / W2 compile
w1 = [ROOT / l.split()[2] for l in (ROOT / "pm_mods2.txt").read_text().splitlines() if l.strip()]
w2 = [ROOT / "crates/beamc-driver/tests/e2e_fixtures/l4h/unicode_util.beam"]
def wcomp(name, files, n):
    r = res.setdefault(name, {"n_files": len(files), "wall": {m: [] for m in MODES}, "cpu": {m: [] for m in MODES}})
    wall = r["wall"]; cpu = r["cpu"]
    for m in order(n):
        obj = OUT / f"{name}_{m}.o"
        w, c, _ = run([BEAMC, "-o", obj, *files], m)
        wall[m].append(w); cpu[m].append(c)
        r[m] = secs(obj)
        r[m]["sha256"] = hashlib.sha256(obj.read_bytes()).hexdigest()[:16]
    r["wall_median"] = {m: med(wall[m]) for m in MODES}
    r["cpu_median"] = {m: med(cpu[m]) for m in MODES}
    print(name, json.dumps(r), flush=True)
    save()
for name, files in (("W1", w1), ("W2", w2)):
    wcomp(name, files, 1)
# ---- runtime, interleaved
fasta_inputs = {}
for _, _, _, fn in cib.CLBG_TASKS:
    if fn and fn not in fasta_inputs:
        p = OUT / f"fasta_{fn}.txt"
        p.write_bytes(run([exes["normal"]["fasta"], fn])[2]); fasta_inputs[fn] = p
for task, _, bench_arg, fasta_n in cib.CLBG_TASKS:
    r = res["clbg"][task]
    stdin = fasta_inputs.get(fasta_n)
    hashes = {m: hashlib.sha256(run([exes[m][task], bench_arg], stdin=stdin)[2]).hexdigest() for m in MODES}
    r["bench_outputs_identical"] = hashes["normal"] == hashes["proof"]
    r["sha256"] = {m: hashes[m][:16] for m in MODES}
    wall = {m: [] for m in MODES}; cpu = {m: [] for m in MODES}
    for m in order(PAIRS):
        w, c, _ = run([exes[m][task], bench_arg], stdin=stdin, capture=False)
        wall[m].append(w); cpu[m].append(c)
    r["wall"] = wall; r["cpu"] = cpu
    r["wall_median"] = {m: med(wall[m]) for m in MODES}
    r["cpu_median"] = {m: med(cpu[m]) for m in MODES}
    r["wall_ratio"] = r["wall_median"]["proof"] / r["wall_median"]["normal"]
    print(task, "wall", r["wall_median"], "ratio %.3f" % r["wall_ratio"], "identical", r["bench_outputs_identical"], flush=True)
    save()

for name, files in (("W1", w1), ("W2", w2)):
    wcomp(name, files, 2)
print("DONE")
