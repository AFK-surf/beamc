# Symmetric Perf Gate

How a runtime change is judged against `netbench` (the fixture, `AFK-surf/netbench`, is never
changed by a gate run). Tools: `tools/perf-gate/`.

- `netbench-ab-judge.py`: the Stage 2 judge (thresholds below).
- `bench-run-locked.sh`: exclusive lock + quiet-CPU wait, pins the command to 8 physical cores
  (`PIN_CPUS=auto:8`).
- `netbench-stage2-drive.py`: runs one cell's A (base) / B (change) / Go rows in ABBA blocks and
  writes the judge's `status.json` (v2.2 sampling).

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

## v2.2 (2026-12-13): sampling for sub-second cells

Thresholds unchanged; the fixture unchanged. What changes is how a judged row is sampled:

1. For a cell whose single run is shorter than 1 s, a row is the **mean of K consecutive runs** of
   one binary (rate and every P99 averaged, as v2.1's judge averages runs; RSS and outside-core CPU
   peak as maxima). The individual runs are kept in the status files (`rows[].runs`).
2. **K is calibrated on A against A alone first**, in the same session: blocks of A rows only, for
   K = 8, 16, 32, 64, 128 in turn; the first K for which the A-A throughput jitter **and** the A-A
   fast-P99 jitter are both within the current cap (6% in the `normal` regime) with at least 2 clean
   blocks is fixed. A K that fails is not run again; the next K is tried. If 128 fails, the driver
   stops without running B: the cell cannot be judged on that host, and the lead decides.
3. Each block starts with **one uncounted warm-up run of every binary it uses** (A, B, Go,
   symmetric), then rows in ABBA order (A B G B A / B A G A B, alternating by kept blocks).
4. A block counts only if the hygiene limits hold for every run in it; discarded blocks are kept in
   the status files, not counted.
5. **Calibration and judging run back to back in one locked session on one core set**: the cores
   are chosen once when the session starts and recorded in every status file.
6. Every run's SUT sha256 must be the binary its row stands for, A and B must differ, the harness
   must not change within the session, and any run with errors ends the session.
7. **The first complete session after the method is final (the head the reviewer approved) is the
   result.** A threshold missed is a fail: no rerun, no choosing among sessions. A session may be
   rerun only if it ends with fewer than 2 clean blocks.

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
