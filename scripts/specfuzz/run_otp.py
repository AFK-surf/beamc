#!/usr/bin/env python3
"""Evaluate a case corpus on real OTP 29: emit sfcases.erl, check that each prim key
compiled to its intended instruction, run sfdrv and write `Id\tResult` lines."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

import erlgen

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--otp", default=os.environ.get("BEAMC_OTP29", ""))
    a = ap.parse_args()
    bindir = Path(a.otp) / "bin" if a.otp else None
    erlc = str(bindir / "erlc") if bindir else "erlc"
    erl = str(bindir / "erl") if bindir else "erl"

    keys, rows = [], []
    index = {}
    for line in Path(a.cases).read_text().splitlines():
        cid, prim, args = line.split("\t")
        if prim not in index:
            index[prim] = len(keys)
            keys.append(prim)
        rows.append(f"{cid}\t{index[prim]}\t{args}")
    src, expects = erlgen.module(keys)
    with tempfile.TemporaryDirectory(prefix="specfuzz-otp-") as tmp:
        tmp = Path(tmp)
        (tmp / "sfcases.erl").write_text(src)
        (tmp / "in.txt").write_text("\n".join(rows) + "\n")
        for m in ["sfcases.erl", str(HERE / "sfdrv.erl"), str(HERE / "sfrec.erl")]:
            subprocess.run([erlc, "-o", str(tmp), m], cwd=tmp, check=True)
        subprocess.run([erlc, "-S", "-o", str(tmp), "sfcases.erl"], cwd=tmp, check=True)
        asm = (tmp / "sfcases.S").read_text()
        funcs = dict(re.findall(r"\{function, (p\d+), \d+, \d+\}\.(.*?)(?=\{function,|\Z)", asm, re.S))
        for i, expect in expects.items():
            body = funcs[f"p{i}"]
            if isinstance(expect, list):
                ok = all(e in body for e in expect)
            else:
                ok = any(e in body for e in ((expect,) if isinstance(expect, str) else expect))
            if not ok:
                raise SystemExit(f"prim {keys[i]!r}: compiled code lacks {expect!r}:\n{funcs[f'p{i}']}")
        subprocess.run([erl, "-noshell", "-pa", str(tmp), "-eval",
                        f'sfdrv:main(["{tmp}/in.txt", "{tmp}/out.txt"]), halt().'],
                       check=True, stderr=subprocess.DEVNULL)
        Path(a.out).write_text((tmp / "out.txt").read_text())


if __name__ == "__main__":
    main()
