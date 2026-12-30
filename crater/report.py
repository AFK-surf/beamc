#!/usr/bin/env python3
"""Aggregate crater shard JSON into crater-report.{md,json}.

Checks every planned package appears exactly once across all shards; any missing or
duplicated package (or a shard that never started) makes the report INCOMPLETE and the
exit code non-zero, so a lost shard can never read as green.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from collections import Counter, defaultdict
from pathlib import Path

ECOSYSTEMS = ("erlang", "elixir", "gleam")
NOT_COMPARABLE = ("adapter_fail", "upstream_fail")


def load_shards(paths: list[Path]) -> tuple[list[dict], list[str]]:
    results, problems = [], []
    for p in paths:
        try:
            doc = json.loads(p.read_text())
        except (OSError, json.JSONDecodeError) as e:
            problems.append(f"unreadable shard {p.name}: {e}")
            continue
        if "finished" not in doc:
            problems.append(f"shard {doc.get('shard', p.name)} did not finish")
        results.extend(doc.get("results", []))
    return results, problems


def check_complete(plan: dict, results: list[dict]) -> dict:
    planned = set(plan["packages"])
    counts = Counter(r["id"] for r in results)
    return {
        "missing": sorted(planned - set(counts)),
        "duplicate": sorted(k for k, n in counts.items() if n > 1),
        "unexpected": sorted(set(counts) - planned),
    }


def pct(n: int, d: int) -> str:
    return f"{100.0 * n / d:.1f}%" if d else "n/a"


def ok(rec: dict | None) -> bool:
    return bool(rec) and rec.get("status") == "pass"


def ledger(results: list[dict], planned: list[str], missing: list[str],
           ecosystems: dict | None = None) -> dict:
    by_id = {r["id"]: r for r in results}
    eco_of = dict(ecosystems or {})
    for i in planned:
        eco_of.setdefault(i, by_id.get(i, {}).get("ecosystem"))
    rows = {}
    for eco in ("all", *ECOSYSTEMS):
        ids = [i for i in planned if eco == "all" or eco_of.get(i) == eco]
        recs = [by_id[i] for i in ids if i in by_id]
        comparable = [r for r in recs
                      if r.get("status") not in NOT_COMPARABLE and not budget_exhausted(r)]
        rows[eco] = {
            "selected": len(ids),
            "comparable": len(comparable),
            "pass": sum(1 for r in comparable if r["status"] == "pass"),
            "fail": sum(1 for r in comparable if r["status"] != "pass"),
            "adapter_fail": sum(1 for r in recs if r.get("status") == "adapter_fail"),
            "upstream_fail": sum(1 for r in recs if r.get("status") == "upstream_fail"),
            "missing": sum(1 for i in ids if i in missing),
            # Never started because the shard ran out of wall budget: not a beamc timeout.
            "budget_exhausted": sum(1 for r in recs if budget_exhausted(r)),
        }
    return rows


def budget_exhausted(rec: dict) -> bool:
    return rec.get("status") == "timeout" and rec.get("detail") == "shard_budget_exhausted"


def clusters(results: list[dict], top: int = 10) -> list[dict]:
    groups = defaultdict(list)
    for r in results:
        if r.get("status") in (None, "pass") or budget_exhausted(r):
            continue
        if r["status"] in NOT_COMPARABLE:
            # adapter_fail packages may still carry a beamc run; their cause is OTP's.
            sig = r.get("signature") or r["status"]
        else:
            sig = (r.get("target") or {}).get("signature") or r.get("signature") or r["status"]
        groups[(r["status"], sig)].append(r["id"])
    out = [{"status": s, "signature": sig, "packages": sorted(ids)}
           for (s, sig), ids in groups.items()]
    out.sort(key=lambda c: (-len(c["packages"]), c["status"], c["signature"]))
    return out[:top]


def stage(rec: dict | None) -> str:
    if not rec:
        return "n/a"
    return rec.get("status", "n/a")


def ab_matrix(results: list[dict]) -> dict:
    """Crater-style diff: baseline -> target per comparable package."""
    m = {"regressed": [], "fixed": [], "stage-changed": [], "still-passing": [], "still-failing": []}
    for r in results:
        if r.get("status") in NOT_COMPARABLE or "baseline" not in r or "target" not in r:
            continue
        b, t = r["baseline"], r["target"]
        if ok(b) and not ok(t):
            m["regressed"].append(r["id"])
        elif not ok(b) and ok(t):
            m["fixed"].append(r["id"])
        elif ok(b) and ok(t):
            m["still-passing"].append(r["id"])
        elif stage(b) != stage(t):
            m["stage-changed"].append(r["id"])
        else:
            m["still-failing"].append(r["id"])
    return {k: sorted(v) for k, v in m.items()}


def kib(n) -> str:
    return "—" if n is None else f"{n / 1024:.1f} KB"


def mib(n) -> str:
    return "—" if n is None else f"{n / (1024 * 1024):.2f} MB"


def delta(a, b, fmt) -> str:
    if a is None or b is None:
        return "—"
    d = a - b
    rel = f" ({100.0 * d / b:+.1f}%)" if b else ""
    return f"{'+' if d >= 0 else '-'}{fmt(abs(d))}{rel}"


def render(plan: dict, results: list[dict], comp: dict, problems: list[str],
           revs: dict | None = None) -> tuple[str, dict]:
    skipped = sorted(r["id"] for r in results if budget_exhausted(r))
    if skipped:
        problems = problems + [f"not run (shard budget exhausted): {', '.join(skipped)}"]
    incomplete = bool(comp["missing"] or comp["duplicate"] or comp["unexpected"] or problems)
    led = ledger(results, plan["packages"], comp["missing"], plan.get("pkg_ecosystems"))
    report = {"status": "INCOMPLETE" if incomplete else "COMPLETE", "plan": plan,
              "completeness": comp, "problems": problems, "ledger": led,
              "clusters": clusters(results), "results": results}
    lines = [f"# beamc crater — {plan.get('mode')} · tier `{plan.get('tier')}` · "
             f"ecosystem `{plan.get('ecosystem')}`", ""]
    revs = {k: v for k, v in (revs or {}).items() if v}
    report["revs"] = revs
    if revs:
        lines += [" · ".join(f"{k} `{v}`" for k, v in sorted(revs.items())), ""]
    if incomplete:
        lines += ["> **INCOMPLETE** — " + "; ".join(
            [f"missing: {', '.join(comp['missing'])}" if comp["missing"] else "",
             f"duplicate: {', '.join(comp['duplicate'])}" if comp["duplicate"] else "",
             f"unexpected: {', '.join(comp['unexpected'])}" if comp["unexpected"] else "",
             *problems]).strip("; "), ""]
    lines += ["| scope | selected | comparable (OTP valid) | pass | fail | adapter_fail | upstream_fail "
              "| missing | budget_exhausted |",
              "|---|---|---|---|---|---|---|---|---|"]
    for eco, row in led.items():
        s, c = row["selected"], row["comparable"]
        lines.append(f"| {eco} | {s} | {c} ({pct(c, s)}) | {row['pass']} ({pct(row['pass'], c)}) | "
                     f"{row['fail']} ({pct(row['fail'], c)}) | {row['adapter_fail']} | "
                     f"{row['upstream_fail']} | {row['missing']} | {row['budget_exhausted']} |")
    if plan.get("mode") == "ab-compare":
        m = ab_matrix(results)
        report["ab"] = m
        lines += ["", "## A/B (baseline → target)", "", "| class | count | packages |", "|---|---|---|"]
        for k in ("regressed", "fixed", "stage-changed", "still-passing", "still-failing"):
            lines.append(f"| {k} | {len(m[k])} | {', '.join(m[k]) or '—'} |")
        lines += ["", "| package | baseline | target | compile Δ | stripped ELF Δ |", "|---|---|---|---|---|"]
        for r in sorted(results, key=lambda r: r["id"]):
            b, t = r.get("baseline"), r.get("target")
            if not b or not t:
                continue
            lines.append(f"| {r['id']} | {stage(b)} | {stage(t)} | "
                         f"{delta(t.get('compile_ms'), b.get('compile_ms'), lambda x: f'{x} ms')} | "
                         f"{delta(t.get('stripped_elf_bytes'), b.get('stripped_elf_bytes'), kib)} |")
    cl = report["clusters"]
    if cl:
        lines += ["", "## Failure clusters", "", "| # | status | signature | packages |", "|---|---|---|---|"]
        for i, c in enumerate(cl, 1):
            sig = c["signature"].replace("|", "\\|")
            lines.append(f"| {i} | {c['status']} | `{sig}` | {', '.join(c['packages'])} |")
    causes = [(r["id"], side, g) for r in sorted(results, key=lambda r: r["id"])
              for side in ("target", "otp")
              for g in ((r.get(side) or {}).get("failure_clusters") or [])[:5]
              if (r.get(side) or {}).get("tests_failed")]
    if causes:
        lines += ["", "## Failed tests by cause (top 5 per package and engine)", "",
                  "| package | engine | tests | cause | e.g. |", "|---|---|---|---|---|"]
        for pid, side, g in causes:
            sig = g["signature"][:160].replace("|", "\\|").replace("`", "'")
            ex = g["example"][:100].replace("|", "\\|").replace("`", "'")
            lines.append(f"| {pid} | {'beamc' if side == 'target' else 'OTP'} | {g['count']} | `{sig}` | {ex} |")
    lines += ["", "## Packages", "",
              "| package | eco | status | OTP tests | beamc tests passed/total | compile | stripped ELF | run | peak RSS | caveats |",
              "|---|---|---|---|---|---|---|---|---|---|"]
    for r in sorted(results, key=lambda r: (r.get("ecosystem", ""), r["id"])):
        o = r.get("otp") or {}
        t = r.get("target") or {}
        otp_tests = f"{o.get('tests_passed', '—')}/{o.get('tests_total', '—')}" if o else "—"
        bt = f"{t.get('tests_passed', '—')}/{t.get('tests_total', '—')}" if "tests_total" in t else "—"
        rss = t.get("peak_rss_kb")
        lines.append(
            f"| {r['id']} | {r.get('ecosystem', '?')} | {r.get('status')} | {otp_tests} | {bt} | "
            f"{str(t.get('compile_ms')) + ' ms' if t.get('compile_ms') is not None else '—'} | "
            f"{mib(t.get('stripped_elf_bytes'))} | "
            f"{str(t.get('run_ms')) + ' ms' if t.get('run_ms') is not None else '—'} | "
            f"{'—' if rss is None else f'{rss / 1024:.1f} MB'} | "
            f"{', '.join(r.get('caveats') or []) or '—'} |")
    for mid in comp["missing"]:
        lines.append(f"| {mid} | ? | **missing** | — | — | — | — | — | — | — |")
    flagged = [r for r in results if r.get("caveats")]
    if flagged:
        lines += ["", "Caveats: `otp_retried` = OTP passed only on its retry (beamc is not "
                  "retried, so a timing-sensitive failure there may not be a regression); "
                  "`test_helper_not_replayed` = test_helper.exs side effects could not be "
                  "compiled and ran on neither engine; `test_helper_failed:<engine>` = they "
                  "raised on that engine; `ct_cleanup_failed:<engine>` = a Common Test "
                  "end_per_* callback failed on that engine."]
    return "\n".join(lines) + "\n", report


def read_rev(v: str | None) -> str | None:
    if not v:
        return None
    p = Path(v)
    if p.is_file():
        return p.read_text().strip() or None
    return v.strip() or None


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--plan", required=True)
    ap.add_argument("--shards", nargs="*", default=[])
    ap.add_argument("--shard-dir", default=None)
    ap.add_argument("--markdown", default="crater-report.md")
    ap.add_argument("--json", default="crater-report.json")
    ap.add_argument("--fail-on-regression", action="store_true",
                    help="exit 4 when ab-compare finds a regression (off by default)")
    ap.add_argument("--target-rev", default=None, help="commit SHA, or a file holding it")
    ap.add_argument("--baseline-rev", default=None, help="commit SHA, or a file holding it")
    args = ap.parse_args(argv)
    plan = json.loads(Path(args.plan).read_text())
    paths = [Path(p) for p in args.shards]
    if args.shard_dir:
        paths += sorted(Path(args.shard_dir).rglob("shard-*.json"))
    results, problems = load_shards(paths)
    expected_shards = len(plan.get("shards", []))
    if len(paths) < expected_shards:
        problems.append(f"{len(paths)} of {expected_shards} shard files present")
    comp = check_complete(plan, results)
    revs = {"target_rev": read_rev(args.target_rev), "baseline_rev": read_rev(args.baseline_rev)}
    md, report = render(plan, results, comp, problems, revs)
    Path(args.markdown).write_text(md)
    Path(args.json).write_text(json.dumps(report, indent=2, sort_keys=True))
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as f:
            f.write(md)
    print(md)
    if report["status"] == "INCOMPLETE":
        return 3
    if args.fail_on_regression and report.get("ab", {}).get("regressed"):
        return 4
    return 0


if __name__ == "__main__":
    sys.exit(main())
