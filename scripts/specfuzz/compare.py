#!/usr/bin/env python3
"""Compare OTP results with `Prim.eval` results (and, when given, beamc results).

Outputs a TSV of all disagreements and a per-prim summary. Spec outcomes are projected
to what the OTP source form observes (see `project`):
  * guard prims (`cmp *`, `exact`): values [] -> true; failed badarg -> false
    (the primitive's failure exit is the branch OTP takes);
  * `isFloat` returns a raw CoreSSA bool -> atom true/false;
  * `floatFromTerm` returns a raw f64 -> the float term `A * 1.0` OTP produces.
A spec result `S` (stuck, `PrimOutcome.malformed`) is reported separately: either the
input is one beam_validator rules out (UB, not compared) or the spec has no rule for a
defined OTP operation (a gap).
"""

import argparse
import collections
import sys

import sfterm


def load(path):
    out = {}
    for line in open(path):
        line = line.rstrip("\n")
        if line:
            cid, res = line.split("\t", 1)
            out[cid] = res
    return out


def parse(res):
    """Decode a result line; a malformed term (e.g. a map with duplicate keys) is an error."""
    try:
        return _parse(res)
    except (ValueError, AssertionError, IndexError) as e:
        return ("E", f"undecodable result {res[:80]}: {e}")


def _parse(res):
    if res == "S":
        return ("S",)
    kind, _, rest = res.partition(" ")
    if kind == "V":
        return ("V", tuple(sfterm.decode_many(rest)))
    if kind == "X":
        cls, _, reason = rest.partition(" ")
        return ("X", cls, sfterm.decode(reason))
    return ("E", res)


TRUE, FALSE = sfterm.Atom("true"), sfterm.Atom("false")
BADARG = sfterm.Atom("badarg")
BADMAP = sfterm.Atom("badmap")
BADKEY = sfterm.Atom("badkey")
NOMATCH = sfterm.Atom("nomatch")


def _is_map_fail(r):
    """True for `error badarg`, `error {badmap, _}`, or `error {badkey, _}`."""
    if r[0] != "X" or r[1] != "error":
        return False
    reason = r[2]
    return reason == BADARG or (
        isinstance(reason, sfterm.Tup) and len(reason) == 2 and reason[0] in (BADMAP, BADKEY)
    )


def project(prim, r):
    """The spec outcome as the OTP source form observes it.

    Guard-context prims (`cmp *`, `exact`, `hasMapFields`, `getMapElements`) are lowered
    with a failure label (`DecodeInstructions.lean`: `lowerComparison`, `lowerStructured`
    pass `ctx.failTarget fail`), and `FullBeamSpec` takes that label on any `.failed`. The
    failure they return (`badarg`, or `{badmap, _}` / `{badkey, _}` from `mapGetMany`) is
    therefore never raised: it is the branch to the clause the generated Erlang answers with
    `false` / `nomatch`. Any other failure stays an exception.
    """
    head = prim.split(" ")[0]
    failed = r[0] == "X" and r[1] == "error" and r[2] == BADARG
    if r[0] == "V" and head.startswith("cmpI64") and r[1] and isinstance(r[1][0], sfterm.Atom):
        return r  # the *Term variants already return atoms
    if head in ("cmp", "exact", "typeTest"):
        if r == ("V", ()):
            return ("V", (TRUE,))
        if failed:
            return ("V", (FALSE,))
    if head == "hasMapFields":
        if r == ("V", ()):
            return ("V", (TRUE,))
        if _is_map_fail(r):
            return ("V", (FALSE,))
    if head == "getMapElements" and _is_map_fail(r):
        return ("V", (NOMATCH,))
    if r[0] == "V":
        vals = []
        for v in r[1]:
            if isinstance(v, sfterm.Raw) and v.kind == "b":
                v = TRUE if v.v else FALSE
            elif isinstance(v, sfterm.Raw) and v.kind == "f":
                v = sfterm.Float(v.v)
            elif isinstance(v, sfterm.Raw) and v.kind == "i":
                v = v.v
            vals.append(v)
        return ("V", tuple(vals))
    return r


# Prim keys for BIFs the spec leaves to `Runtime.invokeBif`: OTP vs beamc only.
ORACLE = ("bif", "guard")


I64 = (-2**63, 2**63 - 1)
FIX = (-2**59, 2**59 - 1)


def deopt(prim, s, o):
    """Checked raw-register prims fail (to their deoptimisation exit) exactly when the
    exact result does not fit the raw domain."""
    head = prim.split(" ")[0]
    if s[0] != "X" or o[0] != "V" or not o[1] or not isinstance(o[1][0], int):
        return False
    lo, hi = FIX if head == "unboxI64" else I64
    return head in ("checkedI64", "intDivRaw", "unboxI64") and not lo <= o[1][0] <= hi


def classify(prim, args, otp_res):
    """Label of the tracked discrepancy a disagreement belongs to (for known.tsv)."""
    head = prim.split(" ")[0]
    if head in ("add", "sub", "mul"):
        return "#2 float operands of erlang:+/-/* raise badarith in the spec"
    if head == "floatFromTerm":
        return "#1 bignum-to-float double rounding"
    if head == "bsMatch":
        return "N2' runtime atom all accepted as a match size"
    if head == "bsCreateBin":
        if otp_res == "X error " + sfterm.encode(sfterm.Atom("system_limit")):
            return "N1 oversized segment size: OTP system_limit, spec badarg"
        if otp_res.startswith("X") and " " + sfterm.encode(sfterm.Atom("all")) in " " + args:
            return "N2 runtime atom all accepted as a segment size"
        return "#4-#7 float segment encoding"
    return "unclassified"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases")
    ap.add_argument("otp")
    ap.add_argument("spec")
    ap.add_argument("--beamc")
    ap.add_argument("-o", "--out", required=True, help="TSV of disagreements")
    ap.add_argument("--known", help="known.tsv: exit 1 unless the spec disagreements are exactly "
                    "the listed (id, OTP result, spec result) triples")
    ap.add_argument("--write-known", help="write the current disagreements as a known.tsv")
    a = ap.parse_args()
    otp, spec = load(a.otp), load(a.spec)
    beamc = load(a.beamc) if a.beamc else None
    stats = collections.defaultdict(collections.Counter)
    rows = []

    def braw(cid):
        return beamc.get(cid, "E missing") if beamc is not None else "-"

    for line in open(a.cases):
        cid, prim, args = line.rstrip("\n").split("\t")
        o = parse(otp[cid])
        s_raw = spec.get(cid, "E missing")
        s = project(prim, parse(s_raw))
        st = stats[prim]
        st["cases"] += 1
        if prim.split(" ")[0] in ORACLE:
            st["oracle"] += 1
        elif s[0] == "E":
            st["spec-error"] += 1
            rows.append((cid, prim, args, otp[cid], s_raw, "runner-error", braw(cid)))
        elif s[0] == "S":
            st["spec-stuck"] += 1
            rows.append((cid, prim, args, otp[cid], s_raw, "spec-stuck", braw(cid)))
        elif s == o:
            st["agree"] += 1
        elif deopt(prim, s, o):
            st["deopt"] += 1
        else:
            st["disagree"] += 1
            rows.append((cid, prim, args, otp[cid], s_raw, "disagree", braw(cid)))
        if beamc is not None:
            b = parse(beamc.get(cid, "E missing"))
            st["beamc-agree" if b == o else "beamc-disagree"] += 1
    with open(a.out, "w") as fh:
        fh.write("id\tprim\targs\totp\tspec\tkind\tbeamc\n")
        for r in rows:
            fh.write("\t".join(r) + "\n")
    status = 0
    if a.write_known:
        with open(a.write_known, "w") as fh:
            fh.write("# Open spec discrepancies with OTP 29.1.2, accepted by compare.py --known only while\n"
                     "# the OTP and spec results stay exactly as recorded (beamc is informational).\n"
                     "# id\tprim\totp\tspec\tbeamc\tdiscrepancy\n")
            for cid, prim, args, o, s_raw, kind, b in rows:
                fh.write(f"{cid}\t{prim}\t{o}\t{s_raw}\t{b}\t{classify(prim, args, o)}\n")
    if a.known:
        known = {}
        for l in open(a.known):
            if l.strip() and not l.startswith("#"):
                cid, prim, o, s_raw, _b, _note = l.rstrip("\n").split("\t")
                known[cid] = (o, s_raw)
        new = [r for r in rows if known.get(r[0]) != (r[3], r[4])]
        found = {r[0] for r in rows}
        fixed = sorted(set(known) - found, key=int)
        for r in new:
            print("NEW\t" + "\t".join(r), file=sys.stderr)
        if fixed:
            # A spec fix that makes cases agree with OTP shrinks the known list in the same
            # PR (the list only shrinks). Print the exact command that does it.
            pattern = "|".join(fixed)
            print(f"FIXED (now agree with OTP; drop from the known list): {' '.join(fixed)}\n"
                  f"  remove them in this PR:  grep -vP '^({pattern})\\t' {a.known} > {a.known}.new "
                  f"&& mv {a.known}.new {a.known}", file=sys.stderr)
        print(f"specfuzz: {len(rows)} spec disagreements, {len(new)} new or changed, "
              f"{len(fixed)} fixed", file=sys.stderr)
        status = 1 if new or fixed else 0
    cols = ["cases", "agree", "deopt", "disagree", "spec-stuck", "spec-error", "oracle"] + (
        ["beamc-agree", "beamc-disagree"] if beamc else [])
    if beamc:
        print("# beamc-* columns compare beamc with OTP; they are informational and not gated.")
    print("prim\t" + "\t".join(cols))
    for prim in sorted(stats):
        print(prim + "\t" + "\t".join(str(stats[prim][c]) for c in cols))
    return status


if __name__ == "__main__":
    sys.exit(main())
