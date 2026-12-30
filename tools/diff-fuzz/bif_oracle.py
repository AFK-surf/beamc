#!/usr/bin/env python3
"""OTP as the BIF oracle of the module-level differential.

`BeamRunner` answers a module's pure BIF calls from `SF_BIF_ANSWERS` (OTP's outcomes, in
call order) and, past the recorded ones, speculatively with its own `evalBif`, printing a
`REQ id k mod fun n args… | outcome` line for each such call. This script asks OTP 29.1.2
the reported requests and extends the answers file: for each module the answers up to and
including the first request where OTP disagrees with the speculation (later requests may
not happen once that answer is used). Repeat runner and script until no `PEND` remains:
the module results are then computed with OTP's BIF answers only. Each answer line carries
its request (`id k mod fun n args… | outcome`); the runner reports `ORACLE_DESYNC` when an
answer was given for another request, so an answers file never outlives its corpus, spec or
runner unnoticed.

  python3 tools/diff-fuzz/bif_oracle.py --lean-out lean.txt --answers answers.txt --otp-bin …
"""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SFDRV = ROOT / "scripts/specfuzz/sfdrv.erl"
sys.path.insert(0, str(ROOT / "scripts/specfuzz"))
import sfterm  # noqa: E402


def same(a, b):
    """Outcome texts `V t` / `X cls r` compared as terms (map order does not matter)."""
    try:
        ka, _, ra = a.partition(" ")
        kb, _, rb = b.partition(" ")
        if ka != kb:
            return False
        if ka == "X":
            ca, _, ta = ra.partition(" ")
            cb, _, tb = rb.partition(" ")
            return ca == cb and sfterm.decode(ta) == sfterm.decode(tb)
        return sfterm.decode(ra) == sfterm.decode(rb)
    except (ValueError, AssertionError, IndexError):
        return a == b

ORACLE_ERL = r'''
-module(sfbif).
-export([main/1]).
main([In, Out]) ->
    {ok, Bin} = file:read_file(In),
    Res = [line(L) || L <- binary:split(Bin, <<"\n">>, [global]), L =/= <<>>],
    ok = file:write_file(Out, Res).
line(L) ->
    [Key, M, F | Args] = binary:split(L, <<" ">>, [global]),
    Mod = binary_to_atom(binary:decode_hex(M), utf8),
    Fun = binary_to_atom(binary:decode_hex(F), utf8),
    As = [sfdrv:dec(A) || A <- Args],
    R = try erlang:apply(Mod, Fun, As) of
            V -> [<<"V ">>, sfdrv:enc(V)]
        catch C:E -> [<<"X ">>, atom_to_list(C), $\s, sfdrv:enc(E)]
        end,
    [Key, $\t, R, $\n].
'''


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean-out", type=Path, required=True)
    ap.add_argument("--answers", type=Path, required=True, help="answers file, extended in place")
    ap.add_argument("--otp-bin", type=Path, required=True)
    a = ap.parse_args()
    reqs = {}
    pend = 0
    for line in a.lean_out.read_text().splitlines():
        if line.startswith("PEND "):
            pend += 1
        if not line.startswith("REQ "):
            continue
        head, _, spec = line.partition(" | ")
        _, mid, k, mod, fun, n, *args = head.split(" ")
        assert len(args) == int(n), line
        reqs.setdefault(mid, []).append((int(k), mod, fun, args, spec))
    if not reqs:
        print(f"bif_oracle: {pend} pending modules, no requests")
        return
    with tempfile.TemporaryDirectory(prefix="bif_oracle_") as tmp:
        tmp = Path(tmp)
        (tmp / "sfbif.erl").write_text(ORACLE_ERL)
        for src in (SFDRV, tmp / "sfbif.erl"):
            subprocess.run([str(a.otp_bin / "erlc"), "-o", str(tmp), str(src)], check=True,
                           stderr=subprocess.DEVNULL)
        # Operands without term syntax (pids, funs, refs) cannot be sent to OTP; such a
        # request keeps the runner's answer and is counted as unverified.
        lines = [f"{mid}:{k} {mod} {fun} {' '.join(args)}".rstrip()
                 for mid, rs in reqs.items() for k, mod, fun, args, _ in rs if "?" not in args]
        (tmp / "in.txt").write_text("\n".join(lines) + "\n")
        subprocess.run([str(a.otp_bin / "erl"), "-noshell", "-pa", str(tmp), "-eval",
                        f'sfbif:main(["{tmp}/in.txt", "{tmp}/out.txt"]), halt().'],
                       check=True, stderr=subprocess.DEVNULL)
        otp = dict(l.split("\t", 1) for l in (tmp / "out.txt").read_text().splitlines())
    added = diverged = unverified = 0
    with open(a.answers, "a") as fh:
        for mid, rs in reqs.items():
            for k, mod, fun, args, spec in sorted(rs):
                ans = otp.get(f"{mid}:{k}")
                if ans is None:
                    ans = spec
                    unverified += 1
                # The request travels with its answer: the runner uses it only for the very
                # same request (another corpus, spec or runner gets ORACLE_DESYNC).
                fh.write(f"{mid} {k} {' '.join([mod, fun, str(len(args)), *args])} | {ans}\n")
                added += 1
                if not same(ans, spec):
                    diverged += 1
                    break
    print(f"bif_oracle: {pend} pending modules, {added} answers added, "
          f"{diverged} speculations corrected, {unverified} unverified (operands without term syntax)")


if __name__ == "__main__":
    main()
