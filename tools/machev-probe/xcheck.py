#!/usr/bin/env python3
"""Summarise xprobe.py's records: every entry the runtime made through beamrt_call_xentry, per
caller, and every decidable clause of BootEnteredCore / ExportBoot.entered_* that failed.
usage: xcheck.py xentry.jsonl [--expect caller,...]    exit 3 when a clause failed (report mode turns 3 into a warning)."""
import collections, json, sys

rows = [json.loads(l) for l in open(sys.argv[1])]
EXPECT = sys.argv[sys.argv.index("--expect") + 1].split(",") if "--expect" in sys.argv else []
errors = [r for r in rows if "error" in r]
ok = [r for r in rows if "checks" in r]
callers = collections.Counter(r["caller"].split(" + ")[0] for r in ok)
fails = collections.defaultdict(list)
for r in ok:
    for clause, held in r["checks"].items():
        if held is False:
            fails[clause].append(r)
print("# call_xentry entries: %d (probe errors %d)" % (len(ok), len(errors)))
exact = sum(1 for r in ok if r["checks"].get("stack_exact"))
print("- Process fields read (noExit, stackLo / stackTop from stack_lo / stack_hi): %d of %d entries%s" % (
    exact, len(ok), "" if exact == len(ok) else " (the rest: region clauses against the /proc mapping)"))
for c, n in callers.most_common():
    print("- caller %-40s %d" % (c, n))
unknown = sorted({r["entry"] for r in ok if r.get("arity") is None})
if unknown:
    print("- arity unresolved for %d entries (args_le_max not decided): %s" % (len(unknown), ", ".join(unknown[:8])))
for clause, rs in sorted(fails.items()):
    print("\n## %s: %d" % (clause, len(rs)))
    for r in rs[:5]:
        print("  %s via %s: sp %#x region %s stack_limit %#x heap %s" % (
            r["entry"], r["caller"], r["sp"], r["region"], r["stack_limit"], r["heap"]))
for e in errors[:5]:
    print("probe error:", e)
# Probe errors, no entry at all, or an expected caller with no entry: the probe failed (1), not a
# clause (3), so report mode does not turn it into a warning.
missing = [c for c in EXPECT if not any(c in k for k in callers)]
if not ok:
    print("no entry recorded: the probe did not run")
if missing:
    print("expected callers with no entry: %s" % ", ".join(missing))
if "--expect-layout" in sys.argv and exact != len(ok):
    print("Process fields not read at %d entries: no layout" % (len(ok) - exact))
    sys.exit(1)
sys.exit(1 if errors or not ok or missing else (3 if fails else 0))
