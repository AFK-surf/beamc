# Symmetric Perf Gate

How a runtime change is judged against `netbench` (the fixture, `AFK-surf/netbench`, is never
changed by a gate run). Tools: `tools/perf-gate/`.

- `netbench-ab-judge.py`: the Stage 2 judge (thresholds below).
- `bench-run-locked.sh`: exclusive lock + quiet-CPU wait, pins the command to 8 physical cores
  (`PIN_CPUS=auto:8`).
- `netbench-stage2-drive.py`: runs one cell's A (base) / B (change) / Go rows in ABBA blocks and
  writes the judge's `status.json` (v2.2 calibrated sampling, superseded for sub-second cells below).
- `netbench-paired-drive.py` / `netbench-paired-judge.py`: the v2.2 paired design for cells whose
  single run is shorter than 1 s.

## v2.1 (2026-12-09)

- **Stage 0 (upfront budget)**: show a `>= 3%` (`>= 4%` composite for multi-layer runtime work)
  end-to-end target-cell CPU / alloc / syscall budget before writing production code; zero
  lock-hold expansion.
- **Stage 1 (busy local host)**: judge only deterministic counters (allocated words, GC
  reclaimed / copied words, `major_gc` delta `<= +5%`, syscalls, per-symbol CPU, disassembly) plus
  4-pair `gateway_mesh_hol` heavy P99 non-regression.
- **Stage 2 (judged by `netbench-ab-judge.py`)**: 8 distinct physical cores; outside-core CPU peak
  `<= 20%` and intra-block spread `<= 10 pp`; A-A jitter `<= 10.0%` (`normal` regime `<= 6.0%`);
  `>= 2` clean ABBA blocks (append-only `--merge-blocks` across quiet windows on identical
  SHA256 / host / cell, no cherry-picking); decimal RSS `< 100.0 MB`; dual-tier P99
  (`B_p99 <= 0.5 x Go_p99` -> `<= +5%` and `<= +1.0 ms`, else `<= +3%`); guardrail cells
  `B >= 1.00 x Go` and `B >= 0.98 x A`.

## v2.2 (2026-12-13): cells whose single run is shorter than 1 s

Only these cells change; every other cell is judged as in v2.1. The fixture is unchanged. **The P99
rule is tightened**: v2.1 judged the point estimate against the line; v2.2 requires the upper bound
of a two-sided 95% percentile bootstrap interval to be within it (non-inferiority: the change has to
show it is not slower).

1. **Design**, one locked session on one core set (`bench-run-locked.sh PIN_CPUS=auto:8`):
   **N = 1,000 A/B pairs = 500 quads fixed in advance**, quads alternating A B B A / B A A B (a pair
   is the adjacent A and B), one Go run after every 5th quad (odd, so the run after a Go alternates
   between A and B), the SUT copied before every beamc run, one uncounted warm-up run each of A, B
   and Go first. No early stop, no extra runs.
2. **Statistic**: B/A − 1 = mean of all B runs / mean of all A runs − 1, for fast P99 and rate (the
   v2.1 quantities). Intervals: **two-sided 95% percentile bootstrap resampling whole quads** (A and B
   together), 10,000 resamples, seed fixed in `netbench-paired-judge.py` (bit-for-bit reproducible).
3. **A/A reference, judged first**: the first A of each quad against the second A, same statistic
   and resampling; if its 95% interval excludes 0 the measurement is invalid: no verdict, to the lead.
   The judge computes and prints it before anything about B.
4. **Fast P99 (non-inferiority)**: the tier is chosen on point estimates as in v2.1 (far tier when
   B's mean P99 ≤ 0.5 × Go's); far tier: upper bound of B/A − 1 ≤ +5% and of B − A ≤ +1.0 ms; near
   tier: upper bound ≤ +3%. An interval crossing the line is a FAIL, not "cannot judge".
5. **Throughput guardrail and RSS on point estimates**, as v2.1: B/A ≥ 0.98, B/Go ≥ 1.00, B's peak
   RSS < 100.0 decimal MB.
6. **Hygiene**: 8 distinct physical cores; every run's SUT sha256 is the binary it stands for, A ≠ B,
   the harness does not change, errors are 0. A quad (with its Go run) with any run over 20%
   outside-core CPU is discarded whole and run again, at most 50 per session (more: no verdict); no
   outlier trimming. A run with no result or errors keeps its stdout / stderr and is retried in place
   once; failures are counted per binary, rescued ones included, and listed in the result; a second
   failure of one run, or more than 5 failures of any binary, ends the session with no verdict; B
   failing 3 or more times more often than A gives no verdict (a retried run replaces the failed
   one in the mean), to the lead. The judge holds the design constants and refuses a status file
   whose design differs.
7. Every run is appended to `runs.jsonl` as it ends. **A session that does not finish has no
   verdict**; its logs go to the lead, who decides whether it is run again.
8. **The first complete session after the method is final (the head the reviewer approved) is the
   result**; a missed line is a fail.

### Superseded: calibrated K-run rows (head 14fc0d80)

The first v2.2 method (`netbench-stage2-drive.py` as of 14fc0d80: a row = mean of K runs, K
calibrated on A alone until A-A throughput and fast-P99 jitter were both ≤ 6%) was approved and run
once as the formal session for #1399. Its content, by sha256:

| file at 14fc0d80 | sha256 |
|---|---|
| `tools/perf-gate/netbench-stage2-drive.py` | `1a5f3276630ba0d0d3738cf5d9be9fc4c3e95770d9532994b627e5f0816dc656` |
| `tools/perf-gate/netbench-ab-judge.py` | `d44cbea98572f308da76fcce95f27dc374c24fdf0aec52ff034de1d50367dd50` |
| `tools/perf-gate/bench-run-locked.sh` | `f40c124c1a361dc96fba93e076cdb2f3c553d547324522da108b2f5862dad92a` |

That session (exclusive Colab G4, cores 0–7) **failed calibration and ran no B**: A-A throughput /
fast-P99 jitter K = 8: 3.82% / 22.66%, K = 16: 2.02% / 12.97%, K = 32: 1.01% / 17.49%; during K = 64
one fixture run returned no result and the driver stopped (exit 1). Throughput converged with K,
fast P99 did not: the K = 32 row means range 4,653–5,467 µs with no single run dominating (row
standard deviation ≈ 3.8% against ≈ 2.5% expected from sampling alone), i.e. slow drift between
rows, and a 15-row range under 6% asks for a row standard deviation ≤ 1.7%, stricter than the
judged quantity needs. The lead ruled the range of A rows a wrong proxy for these cells and replaced
it with the paired design above, which bounds the decision quantity itself.

### Earlier results kept

### Why

`normal/gateway_mesh_hol` runs for about 0.17 s, so its fast P99 rests on the slowest ~57 of 5,683
requests. On 2026-12-13 (beamc #1399) the v2.1 procedure could not judge it: A against itself
failed the 6% cap in all four runs that had clean blocks, on shared and exclusive hosts alike.

| run | host | clean blocks | A-A jitter | verdict |
|---|---|---|---|---|
| 1 | pvg-office-2 (shared) | 0 of 3 (outside-core peaks 26–55%) | — | FAIL (hygiene) |
| 2 | pvg-office-2 (shared) | 3 of 31 | 16.93% | FAIL (hygiene) |
| 3 | Colab G4, exclusive | 3 of 3 | 9.80% | FAIL (hygiene) |
| 4 | Colab G4, exclusive (gt1) | 3 of 3 | 7.93% | FAIL (hygiene; guardrail −2.85%) |
| 5 | Colab G4, exclusive, one warm-up per block | 3 of 3 | 6.19% | FAIL (hygiene; P99 far tier +17.0%) |

A diagnosis on an exclusive Colab G4 (alternating A / B, one warm-up each, judge and fixture
unchanged) shows the run-to-run spread directly:

| batch | n (A/B) | fast P99 median A -> B | B/A | permutation p |
|---|---|---|---|---|
| 1 | 24/24 | 4,646 -> 5,325 us | +14.6% | 0.024 |
| 2 | 10/10 | 4,656 -> 4,784 us | +2.7% | — |
| 3 | 30/30 | 4,923 -> 5,022 us | +2.0% | 0.60 |
| 4 | 30/30 | 4,678 -> 4,660 us | −0.4% | 0.98 |
| all | 94/94 | 4,695 -> 4,984 us | +6.2% | — |

(Batches 1–3 pooled, 64/64: +6.3%, permutation p = 0.064, bootstrap 95% CI −0.5% … +17.4%.) The
pooled estimates put the change right at the +5% line, which is why the resolution of a single
judged session matters: with K = 8 the judged B-vs-A fast-P99 difference itself has a standard
deviation of about 3.3%; K = 64–128 brings it to about 1% (reviewer's simulation on these runs).

Preview runs made while this revision was being written (kept, not results):
- v2.2 draft with in-row medians, K = 8: A-only calibration A-A jitter 3.46% (PASS on throughput,
  fast-P99 jitter 25.5%); judge segment on a re-chosen core set (A throughput ~7% lower than in
  calibration): A 33,636 / B 33,698 (+0.18%) / Go 29,724, fast P99 A 5.681 / B 5.808 ms (+2.24%),
  A-A jitter 6.20% -> FAIL. This run is why rules 1 (mean), 2 (P99 calibrated) and 5 (one core
  set) were added.

Splitting A's runs in halves gives a 3–4% median difference with no change at all, and whole
batches of the same two binaries range from −0.4% to +14.6%: a single run is below what the gate's
6% cap can resolve. A mean of K runs per row narrows that spread without touching a threshold;
calibrating K on A alone first, and fixing it before B is run, keeps the choice of K independent
of B.

Whether the warm-up becomes the default for all cells is a separate change to the netbench
procedure, not part of this revision.
