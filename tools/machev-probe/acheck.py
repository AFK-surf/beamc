"""C1 to C5, C8, C10, C16 to C18, C21, C22, C25, C26 and C33 to C36 on AArch64, on aprobe.py's record: check.py's own functions, the ones the x86-64
runs are judged by, given the registers they read under the names they read them by, and the rows of `abiTable
Arch.a64` (rows-a64.json, exported from Lean as rows.json is).
usage: acheck.py EVENTS.jsonl --atoms ATOMS.bin [--globals G.json --funtab F.json] [--rows] [--recv-rows] [--boot]
  --globals, --funtab  the image's exports (globals.py) and local funs (funtab-extract.py), which C16, C17 and C26 read
  --rows       (sfrows) every thunk of `native_thunks!` is entered and returns, but those in NOT_HERE; a stack
               growth and a call the process was switched out in return; both builtin thunks are decided; every
               thunk that may collect has its stack compared, and a collection moved a root in a stack slot, a
               root in a callee-saved register, a caller's root in the slot a younger frame saved it in, which that
               frame then restored, a term in an exception field, and one in a live x register of each row that has them; C16,
               C17 and C26 compared each case of theirs (check.py OBSERVED)
  --recv-rows  (sfrecv) every case of check.py's C34_NEED is reached, a finished wait among them
  --boot       (sfxx in OTP's boot) C25 compared calls of 17 and of 20 arguments, and a collection moved a term in ctx.x_extra
exit: 0 all hold; 3 a clause does not; 2 not measured (a record cut short, an undecided call, a case not reached, a
call that was open when its process ran on: what the clauses would have judged at its return was not seen)."""
import collections, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

# x86-64's names in check.py for the same places: SP, the result, the first two arguments after ctx
NAMES = {"x0": "rax", "x1": "rsi", "x2": "rdx"}
ROWS = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rows-a64.json")))
ROW = {**ROWS["rows"], **ROWS["others"]}
REGNO = {**{i: "x%d" % i for i in range(31)}, ROWS["arch"]["spReg"]: "rsp"}
CTX = REGNO[ROWS["arch"]["ctxReg"]]
EXC_ERROR = int(ROWS["consts"]["excError"], 0)
NOT_HERE = {"rt.RecvNext",  # sfrows leaves no message in its queue, sfrecv does
            # no program calls these: div and rem are builtin calls from the lifter on, and nothing else makes
            # the `IntDiv` / `IntRem` the selector would call them for
            "rt.BifDiv", "rt.BifRem"}
SPECIAL = {"GrowStack": "grow", "CallBifDirect": "thunk.bifDirect", "ApplyMfaPacked": "thunk.applyMfaPacked"}


def thunks():
    """symbol -> row, from `native_thunks!`: every thunk the selector can call."""
    src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/abi_names/native_thunk.rs")).read()
    body = re.search(r"\$define! \{(.*?)\n        \}", src, re.S).group(1)
    rows = re.findall(r"^\s*(\w+) => (beamrt_\w+)(?:, [\w:]+)?;$", body, re.M)
    if len(rows) != body.count("=>"):
        raise SystemExit("acheck: read %d of the %d rows of native_thunks!" % (len(rows), body.count("=>")))
    return {sym: SPECIAL.get(key, "rt." + key) for key, sym in rows}


def side(s):
    out = {"regs": {"rsp": s["sp"], "rip": s["pc"], **s["x"], **{NAMES[k]: v for k, v in s["x"].items() if k in NAMES}},
           "stk": s["stk"] + [0], "pe": s["pe"], "rt": {"context_switches": s["switches"]}}
    if "c5_heap" in s:
        # one reading of the heap's bounds, and of whether a collection ran, for the three clauses
        out.update({c + k[2:]: s[k] for c in ("c10", "c21", "c36") for k in ("c5_heap", "c5_collected") if k in s})
    return {**out, **{k: v for k, v in s.items() if k in ("mq", "ctx", "xextra", "fun_in", "fun_out", "xx") or k[:3] in ("c5", "c5_", "c10", "c18", "c21", "c36")}}


def translate(e):
    """The event as check.py reads one. SP is the process's at both ends whatever the return address: a
    thunk is entered before it leaves the process's stack, so no `site` says otherwise."""
    pre, post = side(e["pre"]), side(e["post"])
    if e["callee"] == "rt.RecvWait" and post["rt"]["context_switches"] > pre["rt"]["context_switches"]:
        post["rw"] = {"polls": [[0, check.RW_BLOCK, None]]}  # it was switched out, so it blocked
    if e["callee"] == "grow":
        # the prologue calls it by `mov x10, x30; bl`: the x30 the row keeps is the one it finds in x10
        pre["regs"]["x30"] = pre["regs"]["x10"]
    post["rax_sym"] = e["post"].get("entered") or ""
    return {"id": e["id"], "callee": e["callee"], "ra": e["ra"], "site": "from " + e["site"], "pre": pre, "post": post}


def live_x(e, row):
    return check.live_x(e["callee"], [e["pre"]["x"].get("x%d" % i, 0) for i in ROWS["arch"]["cArgs"][1:4]], row)


def row_check(e, t, stats, fail, atoms, dbif, image):
    """RowSat's clauses that every row has (C1 to C5, C22), and the stack (C18) and the roots (C8, C10, C21) under a
    collection."""
    if e["callee"] not in ROW:
        # rows.json exports no row of these; that a call comes back where it was made, every one says
        a, b = t["pre"]["regs"], t["post"]["regs"]
        for clause, was, now in (("C1 resume", t["ra"], b["rip"]), ("C1 resume", a["rsp"], b["rsp"]), ("C2 ctxReg", a[CTX], b[CTX])):
            if was != now:
                fail(clause, "%#x -> %#x" % (was, now))
        stats[(e["callee"], "back")] += 1
        return
    row = ROW[e["callee"]]
    a = e["pre"]["x"]
    named_by = [w >> 6 if w & 0x3F == 0x0B else -1 for w in (a["x1"], a["x2"])] if e["callee"] == "rt.ApplyMfa" else []
    mfa = None
    if row["sem"] == "applyMfa":
        # ApplyMfaPacked has the three packed in one argument, ApplyMfa two atoms and the arity
        packed = a["x1"] if not named_by else max(0, named_by[0]) | max(0, named_by[1]) << 16 | (a["x3"] & 0xFFFF) << 32
        mfa = check.packed_mfa(packed, atoms)
    outside = check.outside_row(mfa[0], e["post"].get("entered")) if mfa else None
    row = check.row_at(e["callee"], row, outside)
    live = live_x(e, row)
    check.frame_check(t, row, ROWS, REGNO, stats, check.x_moved(e["callee"], live, stats, fail))
    named = lambda some: {REGNO[ROWS["arch"]["csrs"][k]] for k in some}
    roots = (lambda: (named(e["roots"]["model"]), named(e["roots"]["real"]), e["roots"]["complete"])) if "roots" in e else None
    check.csr_check(t, row, ROWS["arch"], REGNO, roots, stats, fail)
    check.c18_check(t, stats, fail)
    past = max(0, mfa[1] - ROWS["abi"]["xRegs"]) if mfa else 0
    check.xextra_check(t, stats, fail, buf_roots=past, apply_unwrap=outside == "apply-unwrap")
    if "fun_in" in e["pre"]:
        check.fun_check(t, stats, fail, atoms, image["ids"], EXC_ERROR, image["funtab"], image["exports"])
    if e["callee"] == "thunk.applyMfaPacked":
        check.xx_check(t, stats, fail, mfa[0])
        exc = lambda f: check.words(e["post"]["ctx"])[ROWS["abi"]["ctxOff"][f] // 8]
        check.c26_packed_check(t, a["x1"], e["post"]["x"]["x0"], exc("excClass"), exc("excReason"), stats, fail, atoms, EXC_ERROR, image["exports"])
    if not row["collects"]:
        return
    check.c10_check(t, stats, fail)
    check.c36_check(t, dbif.get((a["x1"] & 0xFFFFFFFF) >> 20) if row["sem"] == "bifDirect" else mfa and mfa[0], stats, fail)
    check.ctx_roots_check(t, row, ROWS, live, outside, stats, fail)


def judge(events, atoms, dbif, admitted, exports=None, funtab=None):
    """(counts, failures): the calls that returned, every call of a builtin thunk by C35, and the registers restored
    after a collection (C10). `exports`, `funtab`: the image's export rows (globals.py) and its table of local funs
    (funtab-extract.py), for C16, C17 and C26."""
    stats, fails, image = collections.Counter(), [], {"ids": {}, "exports": None, "funtab": None}
    infinity = (atoms.index("infinity") << 6) | 0x0B if atoms and "infinity" in atoms else None
    for e in events:
        if "code_start" in e:
            image["exports"] = check.export_map(exports, e["code_start"])
            if funtab is not None:
                image["funtab"] = {"code_start": e["code_start"], "rows": {tuple(r[:2]): tuple(r[2:7]) for r in funtab}}
        if "c10restore" in e:
            r = e["c10restore"]
            check.restore_check(r, stats, lambda clause, msg: fails.append((clause, "a frame's return", r["event"], "the call", msg)))
        if "callee" not in e:
            continue
        fail = lambda clause, msg: fails.append((clause, e["callee"], e["id"], e["site"], msg))
        if e["callee"] in ("thunk.bifDirect", "thunk.applyMfaPacked"):
            check.entry_check(e, "bifDirect" if e["callee"] == "thunk.bifDirect" else "applyMfa", e["pre"]["x"]["x1"],
                              stats, fail, dbif, admitted, atoms, False)
        if e["post"] is None:
            continue
        t = translate(e)
        row_check(e, t, stats, fail, atoms, dbif, image)
        check.stack_check(t, stats, fail)
        if "mq" in t["pre"]:
            check.recv_check(t, stats, fail, infinity)
    return stats, fails


def unmeasured(stats, record, options):
    """Why the run is no measurement: [] when it is one."""
    total = lambda k: sum(v for (_, c), v in stats.items() if c == k)
    why = check.root_stack_held(stats)
    end = record[-1] if record and "end" in record[-1] else None
    if end is None:
        return ["the record has no end"]
    if end["errors"] or end["exit"] != 0:
        why.append("%d errors in the probe, exit status %s: %s" % (end["errors"], end["exit"], end["first"]))
    why += ["%d calls undecided by %s (%s)" % (total(k), k[:3].upper(), k[4:]) for k in ("c18-undecided", "c18-truncated", "c18-chain-incomplete", "c21-truncated", "c10-undecided", "c21-undecided", "c22-undecided", "c33-undecided", "c34-undecided", "c35-undecided", "c36-undecided") if total(k)]
    why += ["%d funs undecided by C16, C17 against the image's row" % total("funidx-undecided")] if total("funidx-undecided") else []
    why += ["%d restored registers undecided by C10" % stats[("c10-restore", "undecided")]] if stats[("c10-restore", "undecided")] else []
    if not total("c33"):
        why.append("no call returned")
    for e in record:
        if e.get("why") == "another call":
            why.append("call %d of %s from %s was open when its process ran on" % (e["id"], e["callee"], e["site"]))
        row = ROW.get(e.get("callee"))
        if row and e["why"] != "returned" and not row["mayExit"] and not row["mayExhaust"]:
            why.append("call %d of %s from %s did not return, and its row has it always do" % (e["id"], e["callee"], e["site"]))
    fields = [k[len("c5-undecided:"):] for (_, k), v in stats.items() if k.startswith("c5-undecided:") and v]
    fields += [k[len("c5-unread:"):] for (_, k), v in stats.items() if k.startswith("c5-unread:") and v]
    why += ["C5 undecided on %s" % f for f in sorted(set(fields))]
    if "--rows" in options:
        seen = {c for (c, k), v in stats.items() if k == "c33" and v}
        why += ["%s did not return" % c for c in sorted(set(thunks().values()) - NOT_HERE - seen)]
        why += [] if total("c33-switched") else ["no call the process was switched out in"]
        compared = {c for (c, k), v in stats.items() if k == "c18-calls" and v}
        why += ["no stack compared across %s" % c for c in sorted({c for c in seen if ROW.get(c, {}).get("collects")} - compared)]
        why += ["no collection moved a root in a %s" % what for what, k in (
            ("stack slot", "c18-root-writes"), ("callee-saved register", "csr-moved-root"),
            ("stack slot C21 reads", "c21-moved"), ("younger frame's save slot", "c10-moved"),
            *(("slot of the process's %s" % k, "c36-moved:" + k) for k in check.procroots.LISTS)) if not total(k)]
        why += [] if any(k.startswith("c5-relocated:") and v for (_, k), v in stats.items()) else ["no collection moved an exception field's term"]
        why += [] if stats[("c10-restore", "n")] else ["no frame restored a caller's root after a collection"]
        why += ["no live x register of %s compared" % c for c in check.X_LIVE if not stats[(c, "x-live")]]
        why += ["no collection moved a term in a live x register of %s" % c for c in check.X_LIVE if not check.x_live_moved(stats, c)]
        why += [] if total("c8") else ["no immediate root of ctx compared"]
        why += ["no call of %s decided" % c for c in ("thunk.bifDirect", "thunk.applyMfaPacked") if not stats[(c, "c35")]]
        held = check.moved_kinds(stats)
        why += ["no collection moved a root that holds: %s" % name for k, name in check.KINDS.items() if not held[k]]
    if "--boot" in options:
        why += ["no call of %d arguments decided by C25" % n for n in (17, 20) if not total("c25-arity-%d" % n)]
        why += ["%s: %d" % (k, total(k)) for k in ("c25-undecided", "c25-x-undecided", "c25-root-undecided") if total(k)]
        why += [] if total("c25-root-moved") else ["no collection moved a term in ctx.x_extra"]
    else:  # OTP makes funs of functions with a name of their own, whose module C16 cannot tell
        why += check.not_observed(stats, "--rows" in options, ("C16", "C17", "C26"), ("c16-lit-apart", "c17-lit-apart"))
    if "--recv-rows" in options:
        why += ["not reached: %s %s" % (c or "any call", k) for c, k in check.C34_NEED if not (stats[(c, k)] if c else total(k))]
    return why


def main():
    args = sys.argv[1:]
    no_exit = lambda c: ", its row: only when memory is exhausted" if c in ROW and ROW[c]["mayExhaust"] and not ROW[c]["mayExit"] else ""
    record = []

    def lines():
        """The record, one event in memory at a time: a deep stack's roots are many. What is printed of it is kept."""
        for line in open(args[0]):
            e = json.loads(line)
            record.append({k: v for k, v in e.items() if k in ("id", "callee", "site", "why") or "callee" not in e and k != "c10restore"})
            yield e

    atoms = check.atom_names(args[args.index("--atoms") + 1])
    read = lambda option, key: json.load(open(args[args.index(option) + 1]))[key] if option in args else None
    stats, fails = judge(lines(), atoms, check.direct_bifs(), check.admitted_builtins(), read("--globals", "exports"), read("--funtab", "rows"))
    events = [e for e in record if "callee" in e]
    calls = collections.Counter(e["callee"] for e in events)
    back = collections.Counter(e["callee"] for e in events if e["why"] == "returned")
    total = lambda k: sum(v for (_, c), v in stats.items() if c == k)
    print("calls (returned): " + ", ".join("%s %d (%d)" % (c, k, back[c]) for c, k in sorted(calls.items())))
    print("not returned: " + (", ".join("%s from %s (%s%s)" % (e["callee"], e["site"], e["why"], no_exit(e["callee"])) for e in events if e["why"] != "returned") or "none"))
    counted = lambda k: ", ".join("%s %d" % (c, v) for (c, kind), v in sorted(stats.items()) if kind == k and v) or "none"
    print("C1, C2, C4, C5 back at the return address with SP, ctx and what the row keeps: " + counted("frame"))
    print("C1, C2 alone, a thunk rows-a64.json has no row of: " + counted("back"))
    print("C3 callee-saved registers a collection moved, each a root: " + counted("csr-moved-root"))
    print("C5 exception fields, and live x registers, as terms: " + (", ".join("%s %s %d" % (c, k[3:], v) for (c, k), v in sorted(stats.items()) if k.startswith("c5-") and v) or "none"))
    print("C5 x registers that differ after a call that may collect: live, so roots: %s; not live, which RowSat allows and RtWritable does not: %s"
          % (counted("x-moved-live"), counted("x-moved-not-live")))
    print("C5, C8, C21 live x registers compared: " + counted("x-live"))
    print("C8 immediate roots in ctx, unchanged: " + counted("c8"))
    print("C18 the stack above the call kept but at roots: %d calls, %d words compared, %d roots rewritten in %d calls; by thunk: %s"
          % (total("c18-calls"), total("c18-words"), total("c18-root-writes"), total("c18-root-write-calls"), counted("c18-calls")))
    print("C21 the same terms at the roots: %d in stack slots, %d in registers; %d moved, %d outside what was evacuated, %d not decided; %d of another kind; %d calls whose walk was cut short; %d words by one function"
          % (total("c21-slots"), total("c21-regs"), total("c21-moved"), total("c21-kept"), total("c21-undecided"), total("c21-other"), total("c21-truncated"), total("c21-relocfn-words")))
    held, seen, missed = (check.moved_kinds(stats, "c21-" + k) for k in ("moved-kind", "altered-seen", "altered-missed"))
    names = lambda kinds: ", ".join(name for k, name in check.KINDS.items() if k in kinds) or "none"
    print("C21 moved roots by what they hold, compared by content: %s; by kind and size only: %d"
          % (", ".join("%s %d" % (name, held[k]) for k, name in check.KINDS.items()), held["~"]))
    if seen or missed:
        print("C21 the control read another content of: %s; not red: %s" % (names({**seen, **missed}), names(check.KINDS.keys() - seen.keys())))
    print("C10 a caller's roots in a younger frame's save slot: %d (%d moved, %d not decided), by thunk: %s; restored %d (%d not decided), left another way %d"
          % (total("c10-roots"), total("c10-moved"), total("c10-undecided"), counted("c10-roots"), stats[("c10-restore", "n")], stats[("c10-restore", "undecided")], sum(e.get("c10abandoned", 0) for e in record)))
    print("C8, C21 x registers left out: " + (", ".join("%s %s %d" % (c, k, v) for (c, k), v in sorted(stats.items(), key=str) if "xregs" in str(k) and v) or "none"))
    print("C22 ctx.x_extra where the stack begins, its buffer kept but where the row writes it: %d calls, %d not decided" % (total("c22"), total("c22-undecided")))
    print("C33 stack bounds kept, SP between them: %d returns, %d of them stack growths, %d calls the process was switched out in"
          % (total("c33"), stats[("grow", "c33")], total("c33-switched")))
    print("C34 receive rows: " + (", ".join("%s %s %d" % (c[3:], k[4:], v) for (c, k), v in sorted(stats.items()) if k.startswith("c34-") and v) or "none"))
    print(check.c36_line(stats))
    print("C16, C17, C26 what makes or resolves a fun: " + (", ".join("%s %s %d" % (c, k, v) for (c, k), v in sorted(stats.items(), key=str)
          if k.startswith(("c16-", "c17-", "c26-", "fun-", "funidx-")) and v) or "none"))
    print("C25 packed calls past x15: " + (", ".join("%s %d" % (k, v) for (_, k), v in sorted(stats.items(), key=str) if k.startswith("c25") and v) or "none"))
    print("C35 builtin entries: direct %d, packed %d; %d not as a certified image would have them (x86-64 only: counted)"
          % (stats[("thunk.bifDirect", "c35")], stats[("thunk.applyMfaPacked", "c35")], total("c35-outside")))
    for (clause, callee), some in sorted(collections.Counter(f[:2] for f in fails).items()):
        first = next(f for f in fails if f[:2] == (clause, callee))
        print("FAIL %s: %s: %d, the first: call %d, back to %s: %s" % (clause, callee, some, *first[2:]))
    why = unmeasured(stats, record, args)
    for w in why:
        print("not measured: " + w)
    sys.exit(3 if fails else 2 if why else 0)


if __name__ == "__main__":
    main()
