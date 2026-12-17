#!/usr/bin/env python3
"""Summarise xprobe.py's records: every entry the runtime made through beamrt_call_xentry, per
caller, and every decidable clause of BootEnteredCore / ExportBoot.entered_* that failed.
usage: xcheck.py xentry.jsonl [--expect caller,...] [--expect-layout] [--expect-heap] [--funtab funtab.json]    exit 3 when a clause failed (report mode turns 3 into a warning)."""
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
# the heap clauses (heap_walk): decided per entry, undecided (None) counted per clause
HEAP = ("youngHp", "args", "entered_valid", "fresh", "offMem", "literalsMem", "offSep", "binsMem", "binsSep", "world", "mailbox")
for c in HEAP:
    vals = [r["checks"].get(c, "absent") for r in ok]
    print("- %-14s held %d, failed %d, undecided %d, not read %d" % (c, vals.count(True), vals.count(False), vals.count(None), vals.count("absent")))
places = collections.Counter()
for r in ok:
    places.update(r.get("places") or {})
if places:
    print("- argument objects by place: %s" % ", ".join("%s %d" % kv for kv in sorted(places.items())))
nonempty = sum(1 for r in ok if (r.get("mbox_len") or 0) > 0)
if nonempty:
    print("- entries with a non-empty mailbox (mailbox undecided): %d" % nonempty)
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
# entered_valid's local-fun case (ValidEntryValue.localFun: the image has the lambda): each closure
# among the arguments carries the image's local fun row for its (x-entry, num_free), read from the
# executable by funtab-extract.py (C16's index clause on the argument closures)
if "--funtab" in sys.argv:
    ft = json.load(open(sys.argv[sys.argv.index("--funtab") + 1]))
    clos = [(r, c) for r in ok for c in (r.get("closures") or [])]
    if ft["rows"] is None:
        # Lean's localFunRows reads no table from this image (packed / compact export table,
        # funtab-extract.py says why): the argument closures' image rows are not decided here
        print("- argument closures: %d, image row not decided (no local fun table Lean reads: %s)" % (len(clos), ft.get("why", "")))
    else:
        rows = {(x[0], x[1]): (x[2], x[3], x[4]) for x in ft["rows"]}
        bad = []
        for r, c in clos:
            row = rows.get((c["code"] - r["code_start"], c["num_free"])) if r.get("code_start") else None
            if row is None or c["index"] != row[2] or c["module"] != (row[0] << 6) | 0x0B or c["name"] != (row[1] << 6) | 0x0B:
                bad.append((r["entry"], c, row))
        print("- argument closures checked against the image's local fun table: %d (no matching row %d)" % (len(clos), len(bad)))
        for b in bad[:5]:
            print("  %s: closure %r, image row %r" % b)
        if bad:
            print("\n## entered_valid (image fun row): %d" % len(bad))
            fails["entered_valid (image fun row)"].extend(b[0] for b in bad)
if "--expect-heap" in sys.argv:
    # every entry with a resolved arity had its arguments walked (a truncated walk is undecided,
    # not unread); world and youngHp read at every entry
    unread = [r for r in ok if r.get("arity") is not None and "args" not in r["checks"]]
    unread += [r for r in ok if "youngHp" not in r["checks"] or "world" not in r["checks"]]
    if unread:
        print("heap clauses not read at %d entries: no layout" % len(unread))
        sys.exit(1)
sys.exit(1 if errors or not ok or missing else (3 if fails else 0))
