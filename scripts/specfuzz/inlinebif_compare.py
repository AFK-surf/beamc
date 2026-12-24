"""Compare spec_fuzz `inlineBif` results with OTP's (scripts/specfuzz/inlinebif.sh).
usage: inlinebif_compare.py cases.tsv expect.tsv spec.tsv
Prints a tally per (BIF, success or error, verdict) and every MISMATCH. A case whose spec_fuzz
result is missing or not a `V` / `X` line is a MISMATCH.
Exit status: 0 all AGREE; 1 a MISMATCH; 2 malformed input, or one of the 16 inline BIFs, + - * or
map_size, is_map_key, round, ceil, floor without both an agreeing success case and an agreeing error case."""
import sys, collections

BIFS = ['element', 'tuple_size', 'hd', 'tl', 'byte_size', 'bit_size', 'sqrt', 'trunc',
        'rem', 'div', 'band', 'bor', 'bxor', 'bsl', 'bsr', 'bnot', '+', '-', '*',
        'map_size', 'is_map_key', 'round', 'ceil', 'floor']


def fail(msg):
    print(msg, file=sys.stderr)
    sys.exit(2)


def rows(path, cols):
    out = {}
    for n, l in enumerate(open(path), 1):
        f = l.rstrip('\n').split('\t')
        if len(f) != cols or f[0] in out:
            fail(f"{path}:{n}: malformed line")
        out[f[0]] = f[1:]
    return out


cases, exp, got = rows(sys.argv[1], 3), rows(sys.argv[2], 2), rows(sys.argv[3], 2)
if cases.keys() != exp.keys():
    fail("cases and expectations name different cases")
tally, bad = collections.Counter(), []
for k, (prim, args) in cases.items():
    op, e = prim.split()[1], exp[k][0]
    g = got.get(k, ['MISSING'])[0]
    verdict = 'AGREE' if e == g and g[:2] in ('V ', 'X ') else 'MISMATCH'
    tally[(op, 'value' if e.startswith('V') else 'error', verdict)] += 1
    if verdict != 'AGREE':
        bad.append(f"{k} {op} {args[:100]} otp={e[:100]} spec={g[:100]}")
for (op, kind, v), n in sorted(tally.items()):
    print(f"{n}\t{v}\t{op}\t{kind}")
agree = sum(n for (_, _, v), n in tally.items() if v == 'AGREE')
print(f"#IB total={len(cases)} agree={agree} mismatch={len(bad)}")
for b in bad:
    print(b)
if bad:
    sys.exit(1)
thin = [f"{op} {kind}" for op in BIFS for kind in ('value', 'error') if tally[(op, kind, 'AGREE')] == 0]
if thin:
    fail("no agreeing case for: " + ", ".join(thin))
