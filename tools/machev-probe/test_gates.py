"""The clauses that turn a run red (check.py `is_gate`) hold every clause a `probe:` verdict cites, no gdb.
`python3 tools/machev-probe/test_gates.py` (run.sh runs it first)."""
import collections, contextlib, io, os, re, sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import check, hv_probe  # noqa: E402,E401

CASES = [("C2 ctxReg", True), ("C5 ctxFrame", True), ("C5 ctxFrame-relocatable (stale)", True),
         ("C5 ctxFrame-relocatable (collects; Relocated is v2)", False), ("C3 csrs", False),
         ("C31 GATE overlap", True), ("C3 csr-moved (collects; needs --stackmap)", False), ("B1 result", True)]


def refused():
    """The assertions `hv_probe.py --check` has no valid verdict for."""
    out, argv = io.StringIO(), sys.argv
    sys.argv = ["hv_probe.py", "--check"]
    try:
        with contextlib.redirect_stdout(out):
            hv_probe.main()
    except SystemExit:
        pass
    finally:
        sys.argv = argv
    lines = [l for l in out.getvalue().splitlines() if l.startswith("no valid verdict: ")]
    return lines[0].split(": ")[1].split(", ") if lines else []


def main():
    bad = ["%s: gate %s" % (c, check.is_gate(c)) for c, want in CASES if check.is_gate(c) != want]
    cited = {c for v in hv_probe.VERDICTS.values() if v[1].startswith("probe:") for c in v[1][6:].split(",") if re.fullmatch(r"[A-Z]\d+", c)}
    bad += ["%s is cited and no gate" % c for c in sorted(cited - check.GATED)]
    src = "".join(open(os.path.join(here, f)).read() for f in ("check.py", "excprim.py"))
    # every gated clause fails under its own name somewhere in check.py or excprim.py
    bad += ["%s: check.py has no such clause" % c for c in sorted(cited) if not re.search(r'"%s [^"]' % c, src)]
    bad += ["%s is cited, and nothing notices a run that never compares it" % c for c in sorted(cited - check.OBSERVED.keys() - check.SELF)]
    # a clause that compared nothing, or left a call undecided, is named
    full = {("t", k): 1 for ks, _ in check.OBSERVED.values() for k in ks}
    bad += ["a full run: %s" % x for x in check.not_observed(full)]
    for c, (ks, us) in check.OBSERVED.items():
        for k in ks:
            got = check.not_observed({x: v for x, v in full.items() if x[1] != k})
            if len(got) != 1 or not got[0].startswith(c + " "):
                bad.append("%s without %s: %s" % (c, k, got))
        for u in us:
            for counted in (True, False):
                got = check.not_observed({**full, ("t", u): 1}, counted)
                if len(got) != 1 or not got[0].startswith(c + " "):
                    bad.append("%s with one %s: %s" % (c, u, got))
    # the process the call returns to: C27
    for pre, post, red, key in ((5, 5, [], "c27"), (5, 6, ["C27 RowSat pid"], "c27"), (None, 5, [], "c27-undecided"), (5, None, [], "c27-undecided")):
        stats, fails = collections.Counter(), []
        check.pid_check({"callee": "t", "pre": {"pid": pre}, "post": {"pid": post}}, stats, lambda cl, msg: fails.append(cl))
        if fails != red or dict(stats) != {("t", key): 1} or not all(map(check.is_gate, fails)):
            bad.append("C27 %s %s: %s %s" % (pre, post, fails, dict(stats)))
    # the exit clause: A1
    no, yes = "00ff", "03ff"
    for row, pre, post, key, red in (("rt.Send", no, no, "checked", []), ("rt.Send", no, yes, "failed", ["A1 exit pending at the return"]),
                                     ("rt.Yield", no, "", "ended-in-call", []), ("rt.Send", yes, yes, "entered-pending", []),
                                     ("rt.Send", None, no, "unread", []), ("rt.Send", no, None, "unread", []),
                                     ("rt.RecvPeek", no, yes, "returned-pending", [])):
        xc, fails = collections.Counter(), []
        check.exit_check({"callee": row, "pre": {"pe": pre}, "post": None if post == "" else {"pe": post}}, xc, lambda cl, msg: fails.append(cl))
        if fails != red or dict(xc) != {(row, key): 1} or not all(map(check.is_gate, fails)):
            bad.append("A1 %s %s %s: %s %s" % (row, pre, post, fails, dict(xc)))
        if bool(check.exit_blind(xc, {row} - {"rt.RecvPeek"})) != (key in ("ended-in-call", "entered-pending", "unread")):
            bad.append("A1 %s %s: observed %s" % (row, key, check.exit_blind(xc, {row})))
    # a direct call's arguments: C9
    small, fun = {"kinds": [["small", False]]}, {"kinds": [["fun", False]]}
    for mfa, args, red, undecided in (("erlang:put/2", [small, small, None], [], 0), ("erlang:put/2", [small, fun, small], ["C9 args FullRepr"], 0),
                                      ("erlang:hd/1", [small, fun, fun], [], 0), ("m:f/4", [small] * 3, [], 1), ("m:f/5", [small] * 3, ["C9 direct arity"], 1),
                                      ("erlang:hd/1", [dict(small, truncated=True)], [], 1), ("erlang:hd/1", [None], [], 1), ("bif#999", [small] * 3, [], 1)):
        for admitted in (True, False):
            stats, fails = collections.Counter(), []
            check.bif_args_check({"callee": "t", "pre": {"args": args}}, mfa, admitted, 6, lambda k, n, ks: k != "fun", stats, lambda cl, msg: fails.append(cl))
            key = ("c9-args-undecided" if undecided else "c9-args") if admitted or "/" not in mfa else "c9-args-unread-not-admitted" if undecided else "c9-args-not-admitted"
            if fails != red or dict(stats) != {("t", key): 1}:
                bad.append("%s %s: %s %s" % (mfa, args, fails, dict(stats)))
    # the two of a send: C9
    for args, red, key in (([small, small], [], "c9-send"), ([small, fun], ["C9 args FullRepr"], "c9-send"), ([fun, small], ["C9 args FullRepr"], "c9-send"),
                           ([small], [], "c9-send-undecided"), ([small, None], [], "c9-send-undecided"), ([dict(small, truncated=True), small], [], "c9-send-undecided"),
                           (None, [], "c9-send-undecided")):
        stats, fails = collections.Counter(), []
        check.send_args_check({"callee": "rt.Send", "pre": {"args": args}}, lambda k, n, ks: k != "fun", stats, lambda cl, msg: fails.append(cl))
        if fails != red or dict(stats) != {("rt.Send", key): 1}:
            bad.append("send %s: %s %s" % (args, fails, dict(stats)))
    # hv_probe.py --check refuses a citation with one clause that turns nothing red
    rid, was = next((k, v) for k, v in hv_probe.VERDICTS.items() if v[1] == "probe:C5")
    for ref, ok in (("probe:C5,C2", True), ("probe:C5,C3", False), ("probe:C3", False), ("probe:xprobe", False), ("probe:linkdata", True), ("probe:linkdata,C5", True), ("probe:not-there", False)):
        hv_probe.VERDICTS[rid] = (was[0], ref) + was[2:]
        if (rid in refused()) == ok:
            bad.append("%s: %s" % (ref, "refused" if ok else "accepted"))
    hv_probe.VERDICTS[rid] = was
    if bad or not cited:
        print("\n".join(bad) or "no clause cited"); sys.exit(1)
    print("test_gates: %d cited clauses, each a gate" % len(cited))


if __name__ == "__main__":
    main()
