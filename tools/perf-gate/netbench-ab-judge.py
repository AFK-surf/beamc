#!/usr/bin/env python3
"""Mechanically audit netbench Stage 2 status.json under Symmetric Perf Gate v2.1.

Checks:
  1. 8 distinct physical cores (prefers status.json phys_cores_distinct; falls back to stride=8).
  2. outside_cpu_peak <= 20% AND intra-block A/B/Go outside_cpu_peak spread <= 10pp.
  3. Full A / B / Go throughput table, B/A %, B/Go ratio, and baseline A-A self-jitter gate
     (default <= 10.0% oversub4c, pass --max-aa-jitter 6.0 for normal).
  4. Dual-tier P99 gate:
       - If B_p99 <= 0.5 * Go_p99: require B_p99 <= 1.05 * A_p99 and (B_p99 - A_p99) <= 1.0 ms
       - Else: require B_p99 <= 1.03 * A_p99
  5. Peak RSS < 100.0 decimal MB (total_rss_kb * 1024 / 1e6, NOT MiB!) across all B (or A in --baseline) runs.
  6. Modes:
       - default: target-cell A/B/Go (B > A, >= 2 blocks)
       - --guardrail: non-target A/B/Go (B >= 1.00x Go and B >= 0.98x A, >= 2 blocks)
       - --baseline: pure A vs Go clean baseline (>= 2 blocks, reports A/Go ratio & hygiene)
       - --merge-blocks s1.json s2.json ...: append-only merge of closed blocks across quiet windows
         (strictly requires identical cell, host, and A/B/Go/harness SHA256; forbids cherry-picking).
"""
import argparse, json, sys

def rate_of(r):
    for k in ("deliveries_per_s", "commits_per_s", "ops_per_s", "req_per_s", "throughput"):
        if k in r and r[k]:
            return float(r[k])
    return 0.0

def rss_decimal_mb(r):
    if "total_rss_kb" in r and r["total_rss_kb"] is not None:
        return float(r["total_rss_kb"]) * 1024.0 / 1_000_000.0
    if "total_rss_mb" in r and r["total_rss_mb"] is not None:
        # status.json historically stored MiB in total_rss_mb (kb / 1024.0)
        return float(r["total_rss_mb"]) * 1.048576
    return 0.0

def load_and_merge(paths):
    base = None
    merged_blocks = []
    total_windows = 0
    identity_keys = ("cell", "host", "a_sha256", "b_sha256", "go_sha256", "harness_sha256")
    for p in paths:
        st = json.load(open(p))
        if base is None:
            base = dict(st)
        else:
            for k in identity_keys:
                if base.get(k) != st.get(k):
                    print(f"VERDICT: FAIL -> MERGE_MISMATCH key={k} ({base.get(k)} != {st.get(k)} in {p})")
                    sys.exit(1)
        merged_blocks.extend(st.get("blocks", []))
        total_windows += int(st.get("windows", 0) or 0)
    base["blocks"] = merged_blocks
    base["windows"] = total_windows
    return base

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("status_jsons", nargs="+", help="One status.json, or multiple with --merge-blocks")
    ap.add_argument("--merge-blocks", action="store_true",
                    help="Append-only merge of closed blocks across identical-SHA status.json files")
    ap.add_argument("--phys-stride", type=int, default=8, help="Fallback SMT sibling stride (8 on 16-CPU hosts)")
    ap.add_argument("--max-outside", type=float, default=20.0)
    ap.add_argument("--max-spread", type=float, default=10.0)
    ap.add_argument("--max-aa-jitter", type=float, default=10.0,
                    help="Max A-A self-jitter %% (default 10.0%%; use 6.0 for normal)")
    ap.add_argument("--guardrail", action="store_true",
                    help="Non-target guardrail mode: require B>=1.00x Go and B>=0.98x A (instead of B>A)")
    ap.add_argument("--baseline", action="store_true",
                    help="Pure A vs Go baseline mode (validates hygiene, cores, blocks>=2, RSS<100MB)")
    ap.add_argument("--min-guardrail-go", type=float, default=1.00)
    ap.add_argument("--max-guardrail-drop-pct", type=float, default=2.0)
    args = ap.parse_args()

    if len(args.status_jsons) > 1 and not args.merge_blocks:
        print("VERDICT: FAIL -> multiple status.json files require --merge-blocks")
        sys.exit(1)
    st = load_and_merge(args.status_jsons) if args.merge_blocks else json.load(open(args.status_jsons[0]))

    blocks = st.get("blocks", [])
    mode = "baseline" if args.baseline else ("guardrail" if args.guardrail else "target")
    print(f"=== netbench-ab-judge v2.2 ({mode}): {st.get('cell')} | blocks={len(blocks)} | windows={st.get('windows')} ===")
    if not blocks:
        print("VERDICT: FAIL (0 qualified blocks)")
        sys.exit(1)

    all_a, all_b, all_g = [], [], []
    violations = []
    for bi, b in enumerate(blocks):
        cores = b.get("cores", [])
        phys_distinct = b.get("phys_cores_distinct")
        if phys_distinct is None:
            phys_distinct = len({c % args.phys_stride for c in cores}) if args.phys_stride > 0 else len(set(cores))
        if phys_distinct < len(cores) or (len(cores) > 0 and phys_distinct < 8):
            violations.append(f"block{bi}: SMT_OR_CORES cores={cores} distinct_phys={phys_distinct}")
        rows = b.get("rows", [])
        out_pks = [r.get("outside_cpu_peak_pct", 0.0) for r in rows]
        if out_pks:
            mx, mn = max(out_pks), min(out_pks)
            if mx > args.max_outside:
                violations.append(f"block{bi}: OUTSIDE_PEAK {mx:.2f}% > {args.max_outside}%")
            if mx - mn > args.max_spread:
                violations.append(f"block{bi}: OUTSIDE_SPREAD {mx - mn:.2f}pp > {args.max_spread}pp")
        for r in rows:
            v = r.get("variant")
            if v == "A": all_a.append(r)
            elif v == "B": all_b.append(r)
            elif v == "G": all_g.append(r)
            print(f"  b{bi} win={r.get('window')} {v} ({r.get('runtime')}): rate={rate_of(r):.1f} "
                  f"p99={r.get('p99_us',0)/1000:.3f}ms rss={rss_decimal_mb(r):.2f}MB(dec) "
                  f"out_pk={r.get('outside_cpu_peak_pct',0):.2f}%")

    def mean(xs): return sum(xs) / len(xs) if xs else 0.0
    a_r, b_r, g_r = mean([rate_of(r) for r in all_a]), mean([rate_of(r) for r in all_b]), mean([rate_of(r) for r in all_g])
    a_p99, b_p99, g_p99 = mean([r.get("p99_us",0)/1000 for r in all_a]), mean([r.get("p99_us",0)/1000 for r in all_b]), mean([r.get("p99_us",0)/1000 for r in all_g])
    rss_rows = all_a if args.baseline else all_b
    rss_max_mb = max((rss_decimal_mb(r) for r in rss_rows), default=0.0)
    a_rates = [rate_of(r) for r in all_a]
    a_jitter = ((max(a_rates) - min(a_rates)) * 100.0 / min(a_rates)) if len(a_rates) >= 2 and min(a_rates) > 0 else 0.0
    a_p99s = [r.get("p99_us", 0) / 1000.0 for r in all_a if r.get("p99_us", 0) > 0]
    a_p99_jitter = ((max(a_p99s) - min(a_p99s)) * 100.0 / min(a_p99s)) if len(a_p99s) >= 2 and min(a_p99s) > 0 else 0.0
    p99_jitter_note = f" [BIMODAL_WARN>25%]" if a_p99_jitter > 25.0 else ""

    tp_pct = ((b_r - a_r) * 100.0 / a_r) if a_r > 0 and not args.baseline else 0.0
    p99_pct = ((b_p99 - a_p99) * 100.0 / a_p99) if a_p99 > 0 and not args.baseline else 0.0
    p99_ms = (b_p99 - a_p99) if not args.baseline else 0.0
    a_go = (a_r / g_r) if g_r > 0 else 0.0
    b_go = (b_r / g_r) if g_r > 0 else 0.0

    if args.baseline:
        print(f"\nSUMMARY: A={a_r:.1f} ({a_go:.3f}x Go) | Go={g_r:.1f}")
        print(f"P99    : A={a_p99:.3f}ms | Go={g_p99:.3f}ms")
        print(f"HYGIENE: A-A_jitter={a_jitter:.2f}% (cap<={args.max_aa_jitter:.1f}%) | A-A_p99_jitter={a_p99_jitter:.2f}%{p99_jitter_note} | A_max_RSS={rss_max_mb:.2f}MB(dec)")
    else:
        print(f"\nSUMMARY: A={a_r:.1f} ({a_go:.3f}x Go) | B={b_r:.1f} ({b_go:.3f}x Go, {tp_pct:+.2f}% vs A) | Go={g_r:.1f}")
        print(f"P99    : A={a_p99:.3f}ms | B={b_p99:.3f}ms ({p99_pct:+.2f}%, {p99_ms:+.3f}ms) | Go={g_p99:.3f}ms")
        print(f"HYGIENE: A-A_jitter={a_jitter:.2f}% (cap<={args.max_aa_jitter:.1f}%) | A-A_p99_jitter={a_p99_jitter:.2f}%{p99_jitter_note} | B_max_RSS={rss_max_mb:.2f}MB(dec)")

    if len(blocks) < 2:
        violations.append(f"BLOCKS {len(blocks)} < 2")
    if a_jitter > args.max_aa_jitter:
        violations.append(f"AA_JITTER {a_jitter:.2f}% > {args.max_aa_jitter:.1f}%")
    if rss_max_mb >= 100.0:
        violations.append(f"RSS {rss_max_mb:.2f}MB(dec) >= 100.0MB")
    if not args.baseline:
        if args.guardrail:
            if g_r > 0 and b_go < args.min_guardrail_go:
                violations.append(f"GUARDRAIL_GO {b_go:.3f}x < {args.min_guardrail_go:.2f}x")
            if tp_pct < -args.max_guardrail_drop_pct:
                violations.append(f"GUARDRAIL_DROP {tp_pct:+.2f}% < -{args.max_guardrail_drop_pct:.1f}%")
        else:
            if tp_pct <= 0:
                violations.append(f"THROUGHPUT {tp_pct:+.2f}% <= 0%")
        if g_p99 > 0 and b_p99 <= 0.5 * g_p99:
            if p99_pct > 5.0 or p99_ms > 1.0:
                violations.append(f"P99_FAR_TIER {p99_pct:+.2f}% / {p99_ms:+.3f}ms (cap <=+5% and <=+1.0ms)")
        else:
            if p99_pct > 3.0:
                violations.append(f"P99_NEAR_TIER {p99_pct:+.2f}% (cap <=+3%)")

    if violations:
        print("VERDICT: FAIL -> " + "; ".join(violations))
        sys.exit(1)
    print("VERDICT: PASS")

if __name__ == "__main__":
    main()
