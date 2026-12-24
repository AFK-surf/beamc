"""C33, C34 and C35 on AArch64, on aprobe.py's record: check.py's own three functions, the ones the x86-64
runs are judged by, given the registers they read under the names they read them by.
usage: acheck.py EVENTS.jsonl --atoms ATOMS.bin [--rows] [--recv-rows]
  --rows       (sfrows) every thunk of `native_thunks!` is entered and returns, but those in NOT_HERE; a stack
               growth and a call the process was switched out in return; both builtin thunks are decided
  --recv-rows  (sfrecv) every case of check.py's C34_NEED is reached, a finished wait among them
exit: 0 all hold; 3 a clause does not; 2 not measured (a record cut short, an undecided call, a case not reached, a
call that was open when its process ran on: what C33 would have judged at its return was not seen)."""
import collections, json, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

# x86-64's names in check.py for the same places: SP, the result, the first two arguments after ctx
NAMES = {"x0": "rax", "x1": "rsi", "x2": "rdx"}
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
    out = {"regs": {"rsp": s["sp"], **{NAMES[k]: v for k, v in s["x"].items()}}, "stk": s["stk"] + [0], "pe": s["pe"],
           "rt": {"context_switches": s["switches"]}}
    return {**out, "mq": s["mq"]} if "mq" in s else out


def translate(e):
    """The event as check.py reads one. SP is the process's at both ends whatever the return address: a
    thunk is entered before it leaves the process's stack, so no `site` says otherwise."""
    pre, post = side(e["pre"]), side(e["post"])
    if e["callee"] == "rt.RecvWait" and post["rt"]["context_switches"] > pre["rt"]["context_switches"]:
        post["rw"] = {"polls": [[0, 0, check.RW_BLOCK]]}  # it was switched out, so it blocked
    return {"id": e["id"], "callee": e["callee"], "site": "from " + e["site"], "pre": pre, "post": post}


def judge(events, atoms, dbif, admitted):
    """(counts, failures): the calls that returned by C33 and C34, every call of a builtin thunk by C35."""
    stats, fails = collections.Counter(), []
    infinity = (atoms.index("infinity") << 6) | 0x0B if atoms and "infinity" in atoms else None
    for e in events:
        fail = lambda clause, msg: fails.append((clause, e["callee"], e["id"], e["site"], msg))
        if e["callee"] in ("thunk.bifDirect", "thunk.applyMfaPacked"):
            check.entry_check(e, "bifDirect" if e["callee"] == "thunk.bifDirect" else "applyMfa", e["pre"]["x"]["x1"],
                              stats, fail, dbif, admitted, atoms, False)
        if e["post"] is None:
            continue
        t = translate(e)
        check.stack_check(t, stats, fail)
        if "mq" in t["pre"]:
            check.recv_check(t, stats, fail, infinity)
    return stats, fails


def unmeasured(stats, record, options):
    """Why the run is no measurement: [] when it is one."""
    total = lambda k: sum(v for (_, c), v in stats.items() if c == k)
    why = []
    end = record[-1] if record and "end" in record[-1] else None
    if end is None:
        return ["the record has no end"]
    if end["errors"] or end["exit"] != 0:
        why.append("%d errors in the probe, exit status %s: %s" % (end["errors"], end["exit"], end["first"]))
    why += ["%d calls undecided by %s" % (total(k), k[:3].upper()) for k in ("c33-undecided", "c34-undecided", "c35-undecided") if total(k)]
    if not total("c33"):
        why.append("no call returned")
    for e in record:
        if e.get("why") == "another call" or "sp_there" in e:
            why.append("call %d of %s from %s was open when its process ran on%s" % (
                e["id"], e["callee"], e["site"], ", back there with SP %#x, not %#x" % (e["sp_there"], e["pre"]["sp"]) if "sp_there" in e else ""))
    if "--rows" in options:
        seen = {c for (c, k), v in stats.items() if k == "c33" and v}
        why += ["%s did not return" % c for c in sorted(set(thunks().values()) - NOT_HERE - seen)]
        why += [] if total("c33-switched") else ["no call the process was switched out in"]
        why += ["no call of %s decided" % c for c in ("thunk.bifDirect", "thunk.applyMfaPacked") if not stats[(c, "c35")]]
    if "--recv-rows" in options:
        why += ["not reached: %s %s" % (c or "any call", k) for c, k in check.C34_NEED if not (stats[(c, k)] if c else total(k))]
    return why


def main():
    args = sys.argv[1:]
    record = [json.loads(line) for line in open(args[0])]
    atoms = check.atom_names(args[args.index("--atoms") + 1])
    events = [e for e in record if "callee" in e]
    stats, fails = judge(events, atoms, check.direct_bifs(), check.admitted_builtins())
    calls = collections.Counter(e["callee"] for e in events)
    back = collections.Counter(e["callee"] for e in events if e["post"] is not None)
    total = lambda k: sum(v for (_, c), v in stats.items() if c == k)
    print("calls (returned): " + ", ".join("%s %d (%d)" % (c, k, back[c]) for c, k in sorted(calls.items())))
    print("not returned: " + (", ".join("%s from %s (%s)" % (e["callee"], e["site"], e["why"]) for e in events if e["post"] is None) or "none"))
    print("C33 stack bounds kept, SP between them: %d returns, %d of them stack growths, %d calls the process was switched out in"
          % (total("c33"), stats[("grow", "c33")], total("c33-switched")))
    print("C34 receive rows: " + (", ".join("%s %s %d" % (c[3:], k[4:], v) for (c, k), v in sorted(stats.items()) if k.startswith("c34-") and v) or "none"))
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
