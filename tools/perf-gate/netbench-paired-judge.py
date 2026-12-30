#!/usr/bin/env python3
"""Judge a Perf Gate v2.2 paired session (status_paired.json from netbench-paired-drive.py).
For netbench cells whose single run is shorter than 1 s; every other cell is judged as in v2.1.

Statistics (the v2.1 quantities: the mean over runs of each run's fast P99 / rate):
  B/A - 1 = mean of all B runs / mean of all A runs - 1 (fast P99 and rate); B/Go for rate.
  A/A reference: the first A of each quad against the second A of each quad (A B B A: runs 1 and 4;
  B A A B: runs 2 and 3), the same statistic.
  95% intervals: two-sided percentile bootstrap, resampling whole quads (A and B together),
  B_RESAMPLES resamples, SEED fixed here so a verdict reproduces bit for bit.

Order of the verdict (printed in this order):
  1. Session validity: complete, 8 distinct physical cores, failures and redos within the driver's
     limits (else NO VERDICT, exit 2).
  2. A/A reference: if its 95% interval for fast P99 excludes 0, the measurement is invalid
     (NO VERDICT, exit 2), computed and printed before anything about B.
  3. Fast P99, non-inferiority: the tier is chosen on point estimates as in v2.1 (far tier when B's
     mean P99 <= 0.5 x Go's); the interval's upper bound must be within it: far tier B/A - 1 <= +5%
     and B - A <= +1.0 ms, near tier B/A - 1 <= +3%. An interval crossing the line is a FAIL.
     (v2.1 judged the point estimate against the line; this is a tightening.)
  4. Throughput guardrail and RSS on point estimates, as v2.1: B/A >= 0.98, B/Go >= 1.00,
     B's peak RSS < 100.0 decimal MB.

usage: netbench-paired-judge.py status_paired.json
"""
import json, random, statistics, sys

B_RESAMPLES = 10000
SEED = 20261213
# The design, owned here and checked against the status file.
N_QUADS, MAX_REDOS, MAX_FAILURES, MAX_OUT = 500, 50, 5, 20.0
# More failed (then retried) runs of B than of A by this many: no verdict (a retried run replaces
# the failed one in the mean, so B's worst runs could be the ones replaced).
MAX_FAILURE_GAP = 3
RATE_KEYS = ("deliveries_per_s", "commits_per_s", "ops_per_s", "req_per_s", "throughput", "qps")

st = json.load(open(sys.argv[1]))
print(f"=== netbench-paired-judge: {st['cell']} | host {st['host']} | cores {st['cores']} "
      f"(phys {st['phys_cores_distinct']}) | status {st['status']} ===")
print(f"quads {len(st['quads'])}/{st['n_quads_planned']}, redone {len(st['discarded_quads'])} (cap {st['max_redos']}), "
      f"failures {st['failure_counts']} (cap {st['max_failures']} per binary)")
for f in st["failures"]:
    print(f"  failure: {f}")
design = (st["n_quads_planned"], st["max_redos"], st["max_failures"], st["max_out"])
if design != (N_QUADS, MAX_REDOS, MAX_FAILURES, MAX_OUT):
    print(f"NO VERDICT: the session's design {design} is not this judge's {(N_QUADS, MAX_REDOS, MAX_FAILURES, MAX_OUT)}")
    sys.exit(2)
if st["status"] != "complete" or len(st["quads"]) != N_QUADS:
    print("NO VERDICT: the session is not complete")
    sys.exit(2)
if st["phys_cores_distinct"] < 8 or len(st["cores"]) != st["phys_cores_distinct"]:
    print(f"NO VERDICT: cores {st['cores']} are not 8 distinct physical cores")
    sys.exit(2)
if any(n > MAX_FAILURES for n in st["failure_counts"].values()) or len(st["discarded_quads"]) > MAX_REDOS:
    print("NO VERDICT: failure or redo limit exceeded")
    sys.exit(2)
fa, fb = st["failure_counts"]["A"], st["failure_counts"]["B"]
print(f"failed runs: A {fa}, B {fb} (B - A must be < {MAX_FAILURE_GAP})")
if fb - fa >= MAX_FAILURE_GAP:
    print("NO VERDICT: B failed more often than A (retries could hide B's worst runs); to the lead")
    sys.exit(2)


def p99(r):
    return r["fast_p99_us"] if r.get("fast_p99_us") is not None else r["p99_us"]


def rate(r):
    return next(r[k] for k in RATE_KEYS if r.get(k))


quads = st["quads"]
m = statistics.fmean


def split(qs):
    a, b, a1, a2, g = [], [], [], [], []
    for q in qs:
        rs = q["runs"]
        aa = [r for r in rs if r["variant"] == "A"]
        a += aa
        b += [r for r in rs if r["variant"] == "B"]
        a1.append(aa[0])
        a2.append(aa[1])
        if q.get("go"):
            g.append(q["go"])
    return a, b, a1, a2, g


def stats(qs):
    a, b, a1, a2, _ = split(qs)
    return {
        "aa_p99": m(map(p99, a1)) / m(map(p99, a2)) - 1,
        "p99": m(map(p99, b)) / m(map(p99, a)) - 1,
        "p99_ms": (m(map(p99, b)) - m(map(p99, a))) / 1000.0,
        "rate": m(map(rate, b)) / m(map(rate, a)) - 1,
    }


point = stats(quads)
rng = random.Random(SEED)
n = len(quads)
boot = {k: [] for k in point}
for _ in range(B_RESAMPLES):
    s_ = stats([quads[rng.randrange(n)] for _ in range(n)])
    for k in boot:
        boot[k].append(s_[k])
for k in boot:
    boot[k].sort()


def ci(k):
    v = boot[k]
    return v[int(0.025 * len(v))], v[int(0.975 * len(v)) - 1]


lo, hi = ci("aa_p99")
print(f"A/A    : fast P99 first A / second A {100 * point['aa_p99']:+.2f}% (95% {100 * lo:+.2f}% .. {100 * hi:+.2f}%)")
if lo > 0 or hi < 0:
    print("NO VERDICT: the A/A interval excludes 0 (measurement invalid)")
    sys.exit(2)

a, b, _, _, g = split(quads)
mA, mB, mG = m(map(p99, a)) / 1000, m(map(p99, b)) / 1000, m(map(p99, g)) / 1000
rA, rB, rG = m(map(rate, a)), m(map(rate, b)), m(map(rate, g))
rss = max(r.get("total_rss_kb") or 0 for r in b) * 1024 / 1e6
lo, hi = ci("p99")
dlo, dhi = ci("p99_ms")
rlo, rhi = ci("rate")
print(f"P99    : A {mA:.3f} ms | B {mB:.3f} ms | Go {mG:.3f} ms | B/A {100 * point['p99']:+.2f}% "
      f"(95% {100 * lo:+.2f}% .. {100 * hi:+.2f}%) | B-A {point['p99_ms']:+.3f} ms (95% {dlo:+.3f} .. {dhi:+.3f})")
print(f"RATE   : A {rA:.1f} | B {rB:.1f} | Go {rG:.1f} | B/A {100 * point['rate']:+.2f}% "
      f"(95% {100 * rlo:+.2f}% .. {100 * rhi:+.2f}%) | B/Go {rB / rG:.3f}")
print(f"RSS    : B max {rss:.2f} MB (decimal)")

violations = []
if mB <= 0.5 * mG:
    if hi > 0.05 or dhi > 1.0:
        violations.append(f"P99_FAR_TIER upper {100 * hi:+.2f}% / {dhi:+.3f} ms (cap <= +5% and <= +1.0 ms)")
else:
    if hi > 0.03:
        violations.append(f"P99_NEAR_TIER upper {100 * hi:+.2f}% (cap <= +3%)")
if rB / rA < 0.98:
    violations.append(f"GUARDRAIL_A B/A {rB / rA:.4f} < 0.98")
if rB / rG < 1.00:
    violations.append(f"GUARDRAIL_GO B/Go {rB / rG:.4f} < 1.00")
if rss >= 100.0:
    violations.append(f"RSS {rss:.2f} MB >= 100.0 MB")
if violations:
    print("VERDICT: FAIL -> " + "; ".join(violations))
    sys.exit(1)
print("VERDICT: PASS")
