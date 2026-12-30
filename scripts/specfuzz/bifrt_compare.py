#!/usr/bin/env python3
"""Compare beamrt's outcomes (bifrt.py) with the expected ones (bifrt_reqs.py).
usage: bifrt_compare.py REQS EXPECT RESULTS [--max-print N]

Every request must have an outcome in every column (`<build>/<form>`) that appears in RESULTS,
equal to the expected one: the same text, or the same terms (`V t` / `X class r` read as
sfterm terms, so a map's key order does not matter). A missing outcome, a crash (`E`) or a
changed process dictionary or mailbox (`W`) is a MISMATCH. The one exception is the iteration
order of a map, which OTP leaves unspecified (the module-level differential sorts it too,
tools/diff-fuzz/diff_beam.py): a `maps:keys/1` or `maps:to_list/1` list with the expected elements
in another order is ORDER, counted apart and not a MISMATCH. Prints a tally per MFA and column
(agreeing / all, ORDER as `+N order`) and the mismatches.
Exit status: 0 all AGREE; 1 a MISMATCH; 2 malformed input or no column."""
import collections
import sys

import sfterm


def fail(msg):
    print(msg, file=sys.stderr)
    sys.exit(2)


def same(a, b):
    if a == b:
        return True
    try:
        ka, _, ra = a.partition(" ")
        kb, _, rb = b.partition(" ")
        if ka != kb or ka not in ("V", "X"):
            return False
        if ka == "X":
            ca, _, ra = ra.partition(" ")
            cb, _, rb = rb.partition(" ")
            if ca != cb:
                return False
        return sfterm.decode(ra) == sfterm.decode(rb)
    except (ValueError, AssertionError, IndexError, KeyError):
        return False


# MFAs whose result lists a map's keys or pairs in its unspecified iteration order
ORDER_FREE = {("maps", "keys", 1), ("maps", "to_list", 1)}


def elements(t):
    out = []
    while isinstance(t, sfterm.Cons):
        out.append(t[0])
        t = t[1]
    return out if t == sfterm.Nil() else None


def reordered(a, b):
    """Both `V <list>` with the same elements in another order."""
    try:
        if not (a.startswith("V ") and b.startswith("V ")):
            return False
        ea, eb = elements(sfterm.decode(a[2:])), elements(sfterm.decode(b[2:]))
        return ea is not None and eb is not None and sorted(map(repr, ea)) == sorted(map(repr, eb))
    except (ValueError, AssertionError, IndexError, KeyError):
        return False


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--max-print")]
    maxp = next((int(a.split("=", 1)[1]) for a in sys.argv[1:] if a.startswith("--max-print=")), 200)
    if len(args) != 3:
        fail(__doc__)
    reqs, expect, got = {}, {}, collections.defaultdict(dict)
    for l in open(args[0]):
        k, m, f, a = l.rstrip("\n").split("\t")
        reqs[k] = (bytes.fromhex(m).decode(), bytes.fromhex(f).decode(), len(a.split()))
    for l in open(args[1]):
        k, _, v = l.rstrip("\n").partition("\t")
        expect[k] = v
    if reqs.keys() != expect.keys():
        fail("requests and expectations name different keys")
    for n, l in enumerate(open(args[2]), 1):
        f = l.rstrip("\n").split("\t")
        if len(f) != 3 or f[0] not in reqs or f[1] in got[f[0]]:
            fail(f"{args[2]}:{n}: malformed line")
        got[f[0]][f[1]] = f[2]
    cols = sorted({c for d in got.values() for c in d})
    if not cols:
        fail("no results")
    tally, bad = collections.Counter(), []
    for k, mfa in reqs.items():
        for c in cols:
            g = got[k].get(c, "MISSING")
            ok = same(expect[k], g)
            if not ok and mfa in ORDER_FREE and reordered(expect[k], g):
                ok = "order"
            tally[(mfa, c, ok)] += 1
            if not ok:
                bad.append(f"{k} {mfa[0]}:{mfa[1]}/{mfa[2]} {c} expected={expect[k][:120]} beamrt={g[:120]}")
    for mfa in sorted({m for m, _, _ in tally}):
        row = " ".join(f"{c}={tally[(mfa, c, True)]}/{tally[(mfa, c, True)] + tally[(mfa, c, False)] + tally[(mfa, c, 'order')]}"
                       + (f"+{tally[(mfa, c, 'order')]} order" if tally[(mfa, c, 'order')] else "") for c in cols)
        print(f"{mfa[0]}:{mfa[1]}/{mfa[2]}\t{row}")
    total = len(reqs) * len(cols)
    order = sum(n for (_, _, v), n in tally.items() if v == "order")
    print(f"#BIFRT requests={len(reqs)} mfas={len({*reqs.values()})} columns={','.join(cols)} "
          f"outcomes={total} agree={total - len(bad) - order} order={order} mismatch={len(bad)}")
    for b in bad[:maxp]:
        print(b)
    if len(bad) > maxp:
        print(f"... {len(bad) - maxp} more")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
