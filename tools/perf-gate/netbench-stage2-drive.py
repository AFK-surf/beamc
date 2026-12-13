#!/usr/bin/env python3
"""Perf Gate v2.2 Stage 2 driver for one netbench cell: A / B / Go rows in ABBA blocks -> status.json
for tools/perf-gate/netbench-ab-judge.py (thresholds unchanged).

v2.2 changes the sampling only (not the thresholds, not the fixture); see docs/PERF_GATE.md:
  * a row is the aggregate (AGG=mean, as v2.1 averages runs; or median) of K consecutive runs of one
    binary: rate and every p99 aggregated, RSS and outside-core CPU peak as maxima;
  * one locked session on one core set: first the calibration segment (A rows only) for each K of the
    ladder KS until A-A throughput jitter <= AA_CAP and A-A p99 jitter <= P99_CAP; the driver stops
    without running B when the ladder ends without a pass; then the judge segment with that K;
  * each block starts with one uncounted warm-up run of every binary it uses (A, B, Go);
  * a block counts only if every run's outside-core CPU peak <= MAX_OUT and the rows' spread
    <= MAX_SPREAD; discarded blocks are kept in the status files.
Every run's SUT sha256 must be the one its row stands for, A and B must differ, and any run with
errors ends the session.

usage: netbench-stage2-drive.py NETBENCH_DIR BINS_DIR OUT_DIR
  BINS_DIR holds bin_A/ and bin_B/ (beamc-AOT SUTs); Go comes from NETBENCH_DIR/impl/go/bin.
  env: CELL_SC, CELL_REG, KS (ladder, default "8 16 32 64 128"), AGG, BLOCKS, TRIES, AA_CAP, P99_CAP,
       MAX_OUT, MAX_SPREAD
  writes status_calibrate_k<K>.json per ladder step and status.json for the judge segment.
"""
import hashlib, json, os, shutil, socket, statistics, subprocess, sys, threading

NB, BINS, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
SC = os.environ.get("CELL_SC", "gateway_mesh_hol")
REG = os.environ.get("CELL_REG", "normal")
KS = [int(x) for x in os.environ.get("KS", "8 16 32 64 128").split()]
AGG = os.environ.get("AGG", "mean")
AA_CAP = float(os.environ.get("AA_CAP", "6.0"))
P99_CAP = float(os.environ.get("P99_CAP", "6.0"))
BLOCKS = int(os.environ.get("BLOCKS", "3"))
TRIES = int(os.environ.get("TRIES", "12"))
MAX_OUT = float(os.environ.get("MAX_OUT", "20"))
MAX_SPREAD = float(os.environ.get("MAX_SPREAD", "10"))
IMPL = "gateway_mesh" if SC == "gateway_mesh_hol" else SC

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


def sha(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def use(x):
    d = os.path.join(NB, "impl/elixir/bin_aot")
    shutil.rmtree(d, ignore_errors=True)
    shutil.copytree(os.path.join(BINS, "bin_" + x), d)


def one(variant):
    rt = "go" if variant == "G" else "beamc"
    if rt == "beamc":
        use(variant)
    peak = [0.0]
    stop = threading.Event()

    def sampler():
        prev = stat()
        while not stop.wait(0.5):
            cur = stat()
            if outside:
                busy = []
                for c in outside:
                    dt = cur[c][0] - prev[c][0]
                    di = cur[c][1] - prev[c][1]
                    busy.append(0.0 if dt <= 0 else 100.0 * (dt - di) / dt)
                peak[0] = max(peak[0], sum(busy) / len(busy))
            prev = cur

    first = stat()
    t = threading.Thread(target=sampler)
    t.start()
    out = subprocess.run([sys.executable, "scripts/run_one.py", SC, rt, "4", "--regime", REG],
                         cwd=NB, capture_output=True, text=True)
    stop.set()
    t.join()
    last = stat()  # the whole run, so a run shorter than one sampling period is covered too
    if outside:
        busy = []
        for c in outside:
            dt = last[c][0] - first[c][0]
            di = last[c][1] - first[c][1]
            busy.append(0.0 if dt <= 0 else 100.0 * (dt - di) / dt)
        peak[0] = max(peak[0], sum(busy) / len(busy))
    j = json.loads(out.stdout.strip().splitlines()[-1])
    j["outside_cpu_peak_pct"] = round(peak[0], 2)
    want = EXPECT[variant]
    if j.get("sut_binary_sha256") != want:
        sys.exit(f"run of {variant}: SUT sha256 {j.get('sut_binary_sha256')} is not {want}")
    if j.get("errors", 0):
        sys.exit(f"run of {variant}: errors={j.get('errors')}: session ended")
    HARNESS.add(j.get("harness_binary_sha256"))
    return j


IMPL_BIN = {"A": os.path.join(BINS, "bin_A", IMPL), "B": os.path.join(BINS, "bin_B", IMPL),
            "G": os.path.join(NB, "impl/go/bin", IMPL)}
EXPECT = {v: sha(p) for v, p in IMPL_BIN.items()}
if EXPECT["A"] == EXPECT["B"]:
    sys.exit("A and B are the same binary")
HARNESS = set()

RATE_KEYS = ("deliveries_per_s", "commits_per_s", "ops_per_s", "req_per_s", "throughput", "qps")


def row(variant, K):
    runs = [one(variant) for _ in range(K)]
    agg = statistics.fmean if AGG == "mean" else statistics.median
    r = dict(runs[0])
    for k in list(r):
        if k in RATE_KEYS or (k.endswith("_us") and isinstance(r[k], (int, float))):
            r[k] = agg(x[k] for x in runs)
    if "qps" in r:
        r["req_per_s"] = r["qps"]
    if "fast_p99_us" in r:
        r["p99_us"] = r["fast_p99_us"]
    r["total_rss_kb"] = max(x.get("total_rss_kb", 0) for x in runs)
    r["outside_cpu_peak_pct"] = max(x["outside_cpu_peak_pct"] for x in runs)
    r["variant"], r["window"], r["k"], r["agg"] = variant, 1, K, AGG
    r["runs"] = [{key: x.get(key) for key in ("qps", "ops_per_s", "deliveries_per_s", "p99_us", "fast_p99_us",
                                              "heavy_p99_us", "outside_cpu_peak_pct", "errors",
                                              "sut_binary_sha256")} for x in runs]
    rate = next((r[k] for k in RATE_KEYS if r.get(k)), 0)
    print(f"{variant} k={K} rate={rate} p99={r.get('p99_us')} heavy_p99={r.get('heavy_p99_us')} "
          f"out_pk={r['outside_cpu_peak_pct']}", flush=True)
    return r


def segment(mode, K, name):
    blocks, discarded = [], []
    attempt = 0
    while len(blocks) < BLOCKS and attempt < TRIES:
        if mode == "calibrate":
            order = ["A"] * 5
        else:
            order = ["A", "B", "G", "B", "A"] if len(blocks) % 2 == 0 else ["B", "A", "G", "A", "B"]
        attempt += 1
        for v in sorted(set(order)):
            one(v)  # warm-up, not counted
        rows = [row(v, K) for v in order]
        pk = [r["outside_cpu_peak_pct"] for r in rows]
        clean = max(pk) <= MAX_OUT and max(pk) - min(pk) <= MAX_SPREAD
        print(f"[{mode} K={K}] block attempt {attempt}: outside peaks {pk} -> {'CLEAN, kept' if clean else 'noisy host, discarded'}", flush=True)
        (blocks if clean else discarded).append({"cores": cores, "phys_cores_distinct": phys, "rows": rows})
    print(f"[{mode} K={K}] clean blocks {len(blocks)} of {attempt} attempts (cores={cores})", flush=True)
    if len(HARNESS) != 1:
        sys.exit(f"harness binary changed during the session: {HARNESS}")
    st = {"cell": f"{REG}/{SC}", "host": socket.gethostname(), "windows": 1, "k": K, "agg": AGG, "mode": mode,
          "cores": cores, "a_sha256": EXPECT["A"], "b_sha256": EXPECT["B"] if mode == "judge" else None,
          "go_sha256": EXPECT["G"], "harness_sha256": next(iter(HARNESS)), "attempts": attempt,
          "blocks": blocks, "discarded_blocks": discarded}
    json.dump(st, open(os.path.join(OUT, name), "w"), indent=1)
    return st


def jitter(xs):
    return (max(xs) - min(xs)) * 100.0 / min(xs) if len(xs) >= 2 and min(xs) > 0 else 0.0


K = None
for k in KS:
    st = segment("calibrate", k, f"status_calibrate_k{k}.json")
    rows = [r for b in st["blocks"] for r in b["rows"]]
    rates = [next(r[x] for x in RATE_KEYS if r.get(x)) for r in rows]
    p99s = [r["p99_us"] for r in rows]
    aa, aa99 = jitter(rates), jitter(p99s)
    ok = len(st["blocks"]) >= 2 and aa <= AA_CAP and aa99 <= P99_CAP
    print(f"CALIBRATE K={k}: blocks={len(st['blocks'])} A-A jitter {aa:.2f}% (cap {AA_CAP}) "
          f"A-A p99 jitter {aa99:.2f}% (cap {P99_CAP}) -> {'PASS' if ok else 'FAIL'}", flush=True)
    if ok:
        K = k
        break
if K is None:
    print("CALIBRATION FAILED on the whole ladder: this cell cannot be judged on this host; no B run", flush=True)
    sys.exit(2)
print(f"K fixed at {K}; judge segment", flush=True)
segment("judge", K, "status.json")
print("cores", cores, "phys", phys, "outside", outside)
