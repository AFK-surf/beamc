#!/usr/bin/env python3
"""Perf Gate v2.2 paired design for a sub-second netbench cell (single run < 1 s), one locked
session on one core set (run under tools/perf-gate/bench-run-locked.sh PIN_CPUS=auto:8).

Design (fixed before any run; nothing here depends on the data):
  * N_QUADS = 500 quads of 4 beamc runs = N = 1,000 A/B pairs. Quads alternate A B B A / B A A B; a
    pair is the A and the B adjacent in a quad (AB, BA / BA, AB). One Go run follows every 5th quad
    (odd, so the run after a Go alternates between A and B). The SUT is copied before every beamc
    run.
    One uncounted warm-up run each of A, B, Go first. No early stop, no extra runs.
  * A quad (with its Go run) in which any run's outside-core CPU peak exceeds MAX_OUT (20%) is
    discarded whole and run again; at most MAX_REDOS (50) quads may be run again in a session,
    beyond that the session has no verdict. No outlier trimming.
  * Every run: its SUT sha256 must be the binary it stands for (A != B), the harness must not change,
    errors must be 0. A run with no result or with errors is kept (stdout, stderr) and retried in
    place once; every failure is counted per binary (rescued ones too) and stays in the record. A
    second failure of the same run, or more than MAX_FAILURES (5) failures of any one binary in the
    session, ends the session with no verdict.
  * Every run is appended to OUT_DIR/runs.jsonl as it ends; a session that does not finish has no
    verdict (the lead decides whether it is run again).

Writes OUT_DIR/status_paired.json (every run kept); judge it with netbench-paired-judge.py.

usage: netbench-paired-drive.py NETBENCH_DIR BINS_DIR OUT_DIR
  BINS_DIR holds bin_A/ and bin_B/ (beamc-AOT SUTs); Go comes from NETBENCH_DIR/impl/go/bin.
  env: CELL_SC (default gateway_mesh_hol), CELL_REG (default normal)
"""
import hashlib, json, os, shutil, socket, subprocess, sys, threading, time

N_QUADS = 500
GO_EVERY = 5
MAX_OUT = 20.0
MAX_REDOS = 50
MAX_FAILURES = 5

NB, BINS, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
SC = os.environ.get("CELL_SC", "gateway_mesh_hol")
REG = os.environ.get("CELL_REG", "normal")
IMPL = "gateway_mesh" if SC == "gateway_mesh_hol" else SC
os.makedirs(OUT, exist_ok=True)

cores = sorted(os.sched_getaffinity(0))


def siblings(c):
    try:
        txt = open(f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list").read().strip()
    except OSError:
        return (c,)
    ids = []
    for part in txt.split(","):
        if "-" in part:
            a, b = part.split("-")
            ids += range(int(a), int(b) + 1)
        else:
            ids.append(int(part))
    return tuple(sorted(ids))


phys = len({siblings(c) for c in cores})
allc = sorted(int(l.split()[0][3:]) for l in open("/proc/stat") if l.startswith("cpu") and l.split()[0][3:].isdigit())
outside = [c for c in allc if c not in cores]


def stat():
    r = {}
    for l in open("/proc/stat"):
        p = l.split()
        if p[0].startswith("cpu") and p[0][3:].isdigit():
            v = [int(x) for x in p[1:9]]
            r[int(p[0][3:])] = (sum(v), v[3] + v[4])
    return r


def busy(a, b):
    if not outside:
        return 0.0
    out = []
    for c in outside:
        dt = b[c][0] - a[c][0]
        di = b[c][1] - a[c][1]
        out.append(0.0 if dt <= 0 else 100.0 * (dt - di) / dt)
    return sum(out) / len(out)


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


BIN = {"A": os.path.join(BINS, "bin_A", IMPL), "B": os.path.join(BINS, "bin_B", IMPL),
       "G": os.path.join(NB, "impl/go/bin", IMPL)}
EXPECT = {v: sha(p) for v, p in BIN.items()}
if EXPECT["A"] == EXPECT["B"]:
    sys.exit("A and B are the same binary")
HARNESS = set()
def use(x):
    # Copied before every beamc run, so every run starts from the same state.
    d = os.path.join(NB, "impl/elixir/bin_aot")
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(os.path.join(BINS, "bin_" + x), d)


def attempt(variant):
    rt = "go" if variant == "G" else "beamc"
    if rt == "beamc":
        use(variant)
    peak = [0.0]
    stop = threading.Event()

    def sampler():
        prev = stat()
        while not stop.wait(0.5):
            cur = stat()
            peak[0] = max(peak[0], busy(prev, cur))
            prev = cur

    first = stat()
    t = threading.Thread(target=sampler)
    t.start()
    out = subprocess.run([sys.executable, "scripts/run_one.py", SC, rt, "4", "--regime", REG],
                         cwd=NB, capture_output=True, text=True)
    stop.set()
    t.join()
    peak[0] = max(peak[0], busy(first, stat()))
    lines = out.stdout.strip().splitlines()
    try:
        j = json.loads(lines[-1])
    except (IndexError, ValueError):
        return None, out
    if j.get("errors", 0):
        return None, out
    j["outside_cpu_peak_pct"] = round(peak[0], 2)
    return j, out


failures = []
fail_count = {"A": 0, "B": 0, "G": 0}
LOG = open(os.path.join(OUT, "runs.jsonl"), "a")


def one(variant, kind="run"):
    for tries in (1, 2):
        j, out = attempt(variant)
        if j is not None:
            break
        base = os.path.join(OUT, f"failed_run_{len(failures)}")
        open(base + ".stdout", "w").write(out.stdout)
        open(base + ".stderr", "w").write(out.stderr)
        fail_count[variant] += 1
        failures.append({"variant": variant, "try": tries, "returncode": out.returncode, "files": base + ".*"})
        LOG.write(json.dumps({"failed": variant, "try": tries, "files": base + ".*"}) + "\n")
        LOG.flush()
        print(f"run of {variant} failed (try {tries}), output in {base}.*", flush=True)
        if fail_count[variant] > MAX_FAILURES:
            dump(status=f"aborted: more than {MAX_FAILURES} failed runs of {variant}")
            sys.exit(f"more than {MAX_FAILURES} failed runs of {variant}: session ended, no verdict")
    else:
        dump(status="aborted: a run failed twice")
        sys.exit(f"run of {variant} failed twice: session ended, no verdict")
    if j.get("sut_binary_sha256") != EXPECT[variant]:
        sys.exit(f"run of {variant}: SUT sha256 {j.get('sut_binary_sha256')} is not {EXPECT[variant]}")
    HARNESS.add(j.get("harness_binary_sha256"))
    keep = ("qps", "ops_per_s", "deliveries_per_s", "fast_p99_us", "p99_us", "heavy_p99_us", "total_rss_kb",
            "outside_cpu_peak_pct", "errors", "sut_binary_sha256", "elapsed_s")
    r = {k: j.get(k) for k in keep}
    r["variant"] = variant
    r["t"] = round(time.time(), 3)
    LOG.write(json.dumps({"kind": kind, **r}) + "\n")
    LOG.flush()
    return r


quads, discarded, warmups = [], [], []


def dump(status):
    json.dump({"design": "paired", "cell": f"{REG}/{SC}", "host": socket.gethostname(), "cores": cores,
               "phys_cores_distinct": phys, "n_quads_planned": N_QUADS, "max_out": MAX_OUT,
               "max_redos": MAX_REDOS, "max_failures": MAX_FAILURES, "a_sha256": EXPECT["A"],
               "b_sha256": EXPECT["B"], "go_sha256": EXPECT["G"], "harness_sha256": sorted(h for h in HARNESS if h),
               "status": status, "warmups": warmups, "failures": failures, "failure_counts": fail_count,
               "quads": quads, "discarded_quads": discarded},
              open(os.path.join(OUT, "status_paired.json"), "w"), indent=1)


print(f"cores {cores} phys {phys} outside {outside}", flush=True)
for v in ("A", "B", "G"):
    warmups.append(one(v, kind="warmup"))  # not counted
while len(quads) < N_QUADS:
    order = "ABBA" if len(quads) % 2 == 0 else "BAAB"
    runs = [one(v) for v in order]
    go = one("G") if len(quads) % GO_EVERY == GO_EVERY - 1 else None
    quad = {"i": len(quads), "order": order, "runs": runs, "go": go}
    if max(r["outside_cpu_peak_pct"] for r in runs + ([go] if go else [])) > MAX_OUT:
        discarded.append(quad)
        print(f"quad {len(quads)} ({order}) discarded for outside-core CPU; redo {len(discarded)}/{MAX_REDOS}", flush=True)
        if len(discarded) > MAX_REDOS:
            dump(status=f"aborted: more than {MAX_REDOS} quads discarded")
            sys.exit("host not clean enough: session ended, no verdict")
        continue
    quads.append(quad)
    if len(quads) % 10 == 0:
        print(f"{len(quads)} quads ({2 * len(quads)} pairs) done", flush=True)
        dump(status="running")
if len(HARNESS) != 1:
    dump(status="aborted: harness changed")
    sys.exit(f"harness binary changed during the session: {HARNESS}")
dump(status="complete")
print(f"complete: {len(quads)} quads, {len(discarded)} redone, failures {fail_count}", flush=True)
