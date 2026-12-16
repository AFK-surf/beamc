"""C18 / C19, the binary-match rows (`RowSem.bsStartMatch` / `.bsMatch`, #1846, U-RT-BS-ROWS).

  python3 c19.py cases events.jsonl OUT          # OUT-cases.txt (BsStep.lean input), OUT-runtime.jsonl
  (cd proofs && lake env lean --run ../tools/machev-probe/BsStep.lean OUT-cases.txt > OUT-spec.txt)
  python3 c19.py check OUT-runtime.jsonl OUT-spec.txt [RT2 SPEC2 ...]
      # exit 4 on a red call, 5 when a modeled op lacks a sample over all the runs given

C18 (`bsStartMatch`, structural, no specification value): the argument is a bitstring
(heap / refc / sub binary) => the return is the atom `true`, the match state's `bin` is a root
binary (heap or refc, never a sub-binary) and its unread bits `[offset, end)` read from `base` are
the argument's bits; any other term => the return is `false` and the 32 bytes are unchanged.

C19 (`bsMatch`): `bsmStep op size flags rest` (BsStep.lean, the row's own definition, no Python
copy) on the unread bits at the entry. `N` (no behaviour: an op the row does not model) is red;
`F` (no match) => the return is THE_NON_VALUE and the 32 bytes are unchanged; `V v r` => the
return represents `v` (an integer, the float's bits, a bitstring's bits, the atom `true`) and the
state's unread bits after the call are the last `r` bits of those at the entry. A state longer
than PROBE_BS_BITS bits is undecided, not passed.
"""
import json, struct, sys

NON_VALUE = 0x13
# the op codes `bsmStep` models (MachEv.lean): each must have a matched sample agreeing with
# `bsmStep`, and the ops whose no-match the thunk can reach (FLOAT: NaN / Inf / width; UTF8: a bad
# sequence) also an unmatched one, for C19 to pass (Fable P1-2 on #1846); a modeled op with a
# missing sample is printed with its zero and is not a pass. INTEGER / BINARY fail at the thunk only
# on a size the inline code checks first (`mach.rs` BsEnsure* lowering, `verify_stack_match_bits`,
# `bs_var_bits`), GET_TAIL never fails (it takes what is left): their no-match is not required.
MODELED_OPS = {0: "GET_INTEGER", 1: "GET_FLOAT", 2: "GET_BINARY", 3: "GET_UTF8", 8: "GET_TAIL"}
NOMATCH_REQUIRED = {1, 3}
ATOM_TRUE, ATOM_FALSE = 1, 0  # abi well-known atoms (`false`, `true`)

def events(path):
    for l in open(path):
        try:
            e = json.loads(l)
        except Exception:
            continue
        if e.get("callee") in ("rt.BsStartMatch", "rt.BsMatch"):
            yield e

def cases(evpath, out):
    n = 0
    with open(out + "-cases.txt", "w") as fc, open(out + "-runtime.jsonl", "w") as fr:
        for e in events(evpath):
            fr.write(json.dumps(e) + "\n")
            if e["callee"] != "rt.BsMatch":
                continue
            bi = e["pre"].get("bs_in", {})
            st = bi.get("ms_state") or {}
            if st.get("bits") is None or st.get("truncated"):
                continue
            fc.write("%d %d %d %d %d %s\n" % (e["id"], bi["op"], bi["size"], bi["flags"], st["nbits"], st["bits"] or "-"))
            n += 1
    print("c19: %d BsMatch cases" % n)

def check(pairs):
    """`pairs`: (runtime.jsonl, spec.txt) of one or more probed programs (sfrows, hello88): the
    per-op sample requirement is over all of them together (GET_TAIL reaches the thunk only in
    hello88's `inet_gethost_native`; sfrows' own tail matches are inline)."""
    stats, red = {}, []
    for k, (rtpath, specpath) in enumerate(pairs):
        check_one(rtpath, specpath, stats, red, k)
    return report(stats, red)

def check_one(rtpath, specpath, stats, red, run):
    spec = {}
    for l in open(specpath):
        p = l.split()
        if p:
            spec[p[0]] = p[1:]
    def bump(k):
        stats[k] = stats.get(k, 0) + 1
    def fail(e, what, detail):
        red.append("%s run %d id %s site %s: %s" % (what, run, e["id"], e.get("site"), detail))
    for l in open(rtpath):
        e = json.loads(l)
        bi, bo = e["pre"].get("bs_in", {}), e["post"].get("bs_out", {})
        st0, st1 = bi.get("ms_state") or {}, bo.get("ms_state") or {}
        rax = bo.get("rax")
        if e["callee"] == "rt.BsStartMatch":
            bb = bi.get("bin_bits")
            if bb is None:
                bump("c18-not-bitstring")
                if bo.get("value") != ["atom", ATOM_FALSE]:
                    fail(e, "C18 bsStartMatch false", "return %r on %r" % (bo.get("value"), bi.get("bin_value")))
                elif st0.get("raw") != st1.get("raw"):
                    fail(e, "C18 bsStartMatch slot", "the 32 bytes changed on a non-bitstring")
                continue
            if bb[1] is None:
                bump("c18-undecided"); continue
            bump("c18-bitstring")
            if bo.get("value") != ["atom", ATOM_TRUE]:
                fail(e, "C18 bsStartMatch true", "return %r on a bitstring" % (bo.get("value"),))
                continue
            if st1.get("bin_kind") not in ("heapbin", "refcbin"):
                fail(e, "C18 bsStartMatch root", "bin is a %s, not a root binary" % st1.get("bin_kind"))
            if st1.get("bits") != bb[1] or st1.get("nbits") != bb[0]:
                fail(e, "C18 bsStartMatch bits", "state %r/%s, argument %r/%s" % (st1.get("nbits"), (st1.get("bits") or "")[:64], bb[0], (bb[1] or "")[:64]))
            continue
        # the row's `collects = false` (lead 12-17 04:11): no collection inside any call
        if bo.get("gc", 0) != bi.get("gc", 0):
            fail(e, "C19 bsMatch collected", "GC count %s -> %s across the call" % (bi.get("gc"), bo.get("gc")))
        if st0.get("bits") is None or st0.get("truncated"):
            bump("c19-undecided"); continue
        sp = spec.get(str(e["id"]))
        if sp is None:
            fail(e, "C19 bsMatch", "no specification line"); continue
        if sp[0] == "N":
            fail(e, "C19 bsMatch no behaviour", "op %d size %d flags %#x: the row has no behaviour" % (bi["op"], bi["size"], bi["flags"])); continue
        if sp[0] == "E":
            fail(e, "C19 bsMatch", "specification parse error"); continue
        if sp[0] == "F":
            bump("c19-nomatch-op%d" % bi["op"])
            if rax != NON_VALUE:
                fail(e, "C19 bsMatch no match", "op %d: return %#x, specification: no match" % (bi["op"], rax))
            elif st0.get("raw") != st1.get("raw"):
                fail(e, "C19 bsMatch no match state", "the 32 bytes changed on a failed match")
            continue
        bump("c19-match-op%d" % bi["op"])

        kind, rest = sp[1], int(sp[-1])
        v = bo.get("value")
        if rax == NON_VALUE:
            fail(e, "C19 bsMatch match", "op %d: THE_NON_VALUE, specification: %s" % (bi["op"], " ".join(sp))); continue
        if kind == "I":
            ok = v == ["int", int(sp[2])]
        elif kind == "F":
            ok = v == ["float", int(sp[2], 16)]
        elif kind == "A":
            ok = v == ["atom", int(sp[2])]
        elif kind == "B":
            want = "" if sp[2] == "-" else sp[2]
            tb = bo.get("bits")
            ok = tb is not None and tb[1] is not None and tb[1] == want
        else:
            ok = False
        if not ok:
            fail(e, "C19 bsMatch value", "op %d: runtime %r, specification %s" % (bi["op"], v if kind != "B" else bo.get("bits"), " ".join(sp)))
        b0, b1 = st0.get("bits") or "", st1.get("bits")
        if st1.get("nbits") != rest or (rest and b1 != b0[len(b0) - rest:]) or (not rest and b1 not in ("", None)):
            fail(e, "C19 bsMatch state", "unread bits after %r, specification leaves the last %d" % (st1.get("nbits"), rest))

def report(stats, red):
    for k in sorted(stats):
        print("%s\t%d" % (k, stats[k]))
    unsampled = []
    for op, name in sorted(MODELED_OPS.items()):
        m, f = stats.get("c19-match-op%d" % op, 0), stats.get("c19-nomatch-op%d" % op, 0)
        print("op\t%d\t%s\tmatch %d\tnomatch %d" % (op, name, m, f))
        if m == 0 or (op in NOMATCH_REQUIRED and f == 0):
            unsampled.append("%s (match %d, nomatch %d)" % (name, m, f))
    for r in red:
        print("RED\t" + r)
    if unsampled:
        print("UNSAMPLED\t" + "; ".join(unsampled))
    # red: exit 4; modeled ops lacking a matched or an unmatched sample: exit 5 (not a pass)
    return 4 if red else (5 if unsampled else 0)

if __name__ == "__main__":
    if sys.argv[1] == "cases":
        cases(sys.argv[2], sys.argv[3])
    else:
        a = sys.argv[2:]
        if len(a) < 2 or len(a) % 2:
            sys.exit("usage: c19.py check RT SPEC [RT SPEC ...]")
        sys.exit(check(list(zip(a[0::2], a[1::2]))))
