#!/usr/bin/env python3
"""Summarise xprobe.py's records: every entry the runtime made through beamrt_call_xentry, per
caller, and every decidable clause of BootEnteredCore / ExportBoot.entered_* that failed.
usage: xcheck.py xentry.jsonl [--expect caller,...] [--expect-layout] [--expect-heap] [--funtab funtab.json]
                 [--expect-mbox] [--expect-mbox-order caller] [--expect-tables] [--expect-tables-used] [--expect-starts]
                 [--expect-calls module]
    With --expect-heap an entry whose heap clauses were not read, or read and not decided, is exit 1.
    exit 3 when a clause failed (report mode turns 3 into a warning); exit 1 when the probe failed,
    and, with --expect-mbox, when no non-empty mailbox was decided or one was failed, undecided or
    unread (U-LOAD-WORLD-MAILBOX must not go green on an empty run).
    With --expect-tables exit 4 (a gate, not a report) when an ETS table or a persistent term exists at
    the first entry, exit 1 when the first entry's counts were not read; --expect-tables-used: exit 1
    too when no later entry has an ETS table and a persistent term (counts read at a wrong place).
    With --expect-starts exit 4 when an entry was made by another caller than the three META-LOAD lists,
    exit 1 when an entry's arity is not in the symbols or a closure's image row could not be decided.
    With --expect-calls m (ExportBoot.nonempty, xspawn.py) exit 4 unless each of m:a0/0 .. m:a255/255 was
    entered once, by a spawn, with an empty mailbox and every clause held."""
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
HEAP = ("youngHp", "args", "entered_valid", "fresh", "offMem", "literalsMem", "offSep", "binsMem", "binsSep", "xsep", "world", "peekedNone", "mailbox")
for c in HEAP:
    vals = [r["checks"].get(c, "absent") for r in ok]
    print("- %-14s held %d, failed %d, undecided %d, not read %d" % (c, vals.count(True), vals.count(False), vals.count(None), vals.count("absent")))
places = collections.Counter()
for r in ok:
    places.update(r.get("places") or {})
if places:
    print("- argument objects by place: %s" % ", ".join("%s %d" % kv for kv in sorted(places.items())))
# U-LOAD-WORLD-MAILBOX: a non-empty mailbox is decided by the MsgQueue walk (mbox_terms): every
# queued message read (mbox_read = mbox_len) and its term graph under the heap clauses
ne = [r for r in ok if (r.get("mbox_len") or 0) > 0]
if ne:
    dec = [r for r in ne if r["checks"].get("mailbox") is not None]
    mp = collections.Counter()
    for r in ne:
        mp.update(r.get("mbox_places") or {})
    print("- entries with a non-empty mailbox: %d (decided %d: held %d, failed %d; undecided %d), messages %d, read %d; message objects by place: %s" % (
        len(ne), len(dec), sum(1 for r in dec if r["checks"]["mailbox"]), sum(1 for r in dec if r["checks"]["mailbox"] is False),
        len(ne) - len(dec), sum(r["mbox_len"] for r in ne), sum(r.get("mbox_read") or 0 for r in ne),
        ", ".join("%s %d" % kv for kv in sorted(mp.items())) or "none"))
mbox_bad = []
if "--expect-mbox" in sys.argv:
    # the gate (Fable on #2031): at least one non-empty mailbox decided, and none failed,
    # undecided or unread (a layout change or an all-empty boot would otherwise pass silently)
    dec = [r for r in ne if r["checks"].get("mailbox") is not None]
    if not dec:
        mbox_bad.append("no non-empty mailbox decided")
    for r in ne:
        v = r["checks"].get("mailbox", "absent")
        if v is not True:
            mbox_bad.append("%s via %s: mailbox %s, %s of %s messages read" % (
                r["entry"], r["caller"], {False: "failed", None: "undecided"}.get(v, "not read"), r.get("mbox_read"), r["mbox_len"]))
if "--expect-mbox-order" in sys.argv:
    # walk order = dequeue order: at each entry of the caller, the tags of the queued messages in
    # the MsgQueue walk's order are the tags of the entries that follow, in the order the process
    # takes them (xuser.erl: the I/O server enters xuser:chars/1 once per request, in its receive
    # order), at least one entry has two or more queued, and one walk holds both lanes (PRIO then
    # ORD: xuser.erl's priority-alias request is taken before the ORD requests queued ahead of it)
    oc = sys.argv[sys.argv.index("--expect-mbox-order") + 1]
    seq = [r for r in ok if oc in r["caller"]]
    ks = [r.get("arg_tag") for r in seq]
    deep = 0
    for i, r in enumerate(seq):
        t = r.get("mbox_tags") or []
        if len(t) >= 2:
            deep += 1
        if None in t or t != ks[i + 1:i + 1 + len(t)]:
            mbox_bad.append("%s entry %d (tag %s): queued tags %s, next entries' tags %s" % (oc, i, ks[i], t, ks[i + 1:i + 1 + len(t)]))
    lanes = collections.Counter(l for r in seq for l in (r.get("mbox_lanes") or []))
    print("- mailbox order at %s: entries %d, tags in entry order %s, queued per entry %s, lanes %s" % (
        oc, len(seq), ks, [len(r.get("mbox_tags") or []) for r in seq], dict(lanes) or "none"))
    if not deep:
        mbox_bad.append("%s: no entry with two or more queued messages" % oc)
    if not any("prio" in (r.get("mbox_lanes") or []) and "ord" in (r.get("mbox_lanes") or []) for r in seq):
        mbox_bad.append("%s: no entry with both a PRIO and an ORD message queued" % oc)
for b in mbox_bad:
    print("mailbox gate: %s" % b)
# what the runtime holds in its global stores before any compiled code has run: nothing
tabs = [r for r in rows if "tables" in r]
if tabs:
    print("- entries whose ETS and persistent_term counts were read: %d; at the first (%s via %s) %s; the most at one %s" % (
        len(tabs), tabs[0]["entry"], tabs[0]["caller"], tabs[0]["tables"], {k: max(r["tables"][k] for r in tabs) for k in tabs[0]["tables"]}))
if "--expect-tables" in sys.argv or "--expect-tables-used" in sys.argv:
    # the first record of the run: an error there, or an entry before it whose counts were not read, is no pass
    if not tabs or rows[0] is not tabs[0]:
        print("tables: the first entry's counts were not read")
        sys.exit(1)
    if any(tabs[0]["tables"].values()):
        print("## tables: not empty at the first entry: %s" % tabs[0]["tables"])
        sys.exit(4)
    if "--expect-tables-used" in sys.argv and not all(max(r["tables"][k] for r in tabs) for k in tabs[0]["tables"]):
        print("tables: no entry with a table, a named table, an owner and a persistent term: not observed")
        sys.exit(1)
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
# META-LOAD's three paths into compiled code: a spawn (apply_entry ends in a tail call, so the
# trampoline that enters it is what the stack shows), the program's entry, a request to beamrt's I/O server
STARTS = ("beamrt_process_trampoline", "apply_entry", "boot_entry", "user_entry")
if "--expect-starts" in sys.argv:
    other = sorted({r["caller"] for r in ok if not any(r["caller"].split(" + ")[0].endswith(s) for s in STARTS)})
    if other:
        print("## starts: an entry from another path: %s" % ", ".join(other[:5]))
        sys.exit(4)
    if unknown:
        print("starts: the arguments of %d entries were not read" % len(unknown))
        sys.exit(1)
if "--expect-calls" in sys.argv:
    # ExportBoot.nonempty: a start for every arity up to maxEntryArgs, and the state is one of `entered`. That the
    # arguments are the ones given is not seen here: the program compares them, and the scripts read its answer
    mod = sys.argv[sys.argv.index("--expect-calls") + 1]
    wrong = []
    for n in range(256):
        name = "beamx.%s.a%d" % (mod, n)
        rs = [r for r in ok if r["entry"].split(" + ")[0] == name]
        if len(rs) != 1 or rs[0]["arity"] != n or len(rs[0]["x"]) != n or "beamrt_process_trampoline" not in rs[0]["caller"]:
            wrong.append("a%d entered %d times%s" % (n, len(rs), "".join(", with %s arguments via %s" % (r["arity"], r["caller"]) for r in rs)))
        elif rs[0].get("mbox_len") != 0 or not all(v is True for v in rs[0]["checks"].values()):
            wrong.append("a%d: mailbox %s, not held: %s" % (n, rs[0].get("mbox_len"), ", ".join(c for c, v in rs[0]["checks"].items() if v is not True)))
    print("- calls of the boot promise (%s:a0/0 .. a255/255): entered as promised %d of 256 (the values are the program's to compare)" % (mod, 256 - len(wrong)))
    if wrong:
        print("## calls: %s" % "; ".join(wrong[:5]))
        sys.exit(4)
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
# executable by funtab-extract.py (C16's index clause on the argument closures), and the arity its
# x-entry symbol gives; a row whose arity no symbol gives (null) matches no closure
if "--funtab" in sys.argv:
    ft = json.load(open(sys.argv[sys.argv.index("--funtab") + 1]))
    clos = [(r, c) for r in ok for c in (r.get("closures") or [])]
    if ft["rows"] is None:
        # Lean's localFunRows reads no table from this image (packed / compact export table,
        # funtab-extract.py says why): the argument closures' image rows are not decided here
        print("- argument closures: %d, image row not decided (no local fun table Lean reads: %s)" % (len(clos), ft.get("why", "")))
        if clos and "--expect-starts" in sys.argv:
            sys.exit(1)
    else:
        rows = {(x[0], x[1]): tuple(x[2:6]) for x in ft["rows"]}
        bad = []
        for r, c in clos:
            row = rows.get((c["code"] - r["code_start"], c["num_free"])) if r.get("code_start") else None
            if row is None or c["index"] != row[2] or c["module"] != (row[0] << 6) | 0x0B or c["name"] != (row[1] << 6) | 0x0B or c["arity"] != row[3]:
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
    unread += [r for r in ok if any(c not in r["checks"] for c in ("youngHp", "world", "peekedNone"))]
    if unread:
        print("heap clauses not read at %d entries: no layout" % len(unread))
        sys.exit(1)
    # a clause that was read and not decided (a walk cut short) is no pass
    undecided = [(r["entry"], c) for r in ok for c in HEAP if r["checks"].get(c, True) is None]
    if undecided:
        print("heap clauses undecided: %d (%s)" % (len(undecided), ", ".join("%s at %s" % (c, e) for e, c in undecided[:5])))
        sys.exit(1)
sys.exit(1 if errors or not ok or missing or mbox_bad else (3 if fails else 0))
