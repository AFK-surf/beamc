#!/usr/bin/env python3
"""Evaluate a case corpus with a beamc-compiled program: the same sfcases.erl and sfdrv.erl
as run_otp.py, compiled by OTP's erlc to .beam, linked by beamc with OTP's stdlib into a
native executable whose main/0 runs the embedded cases and prints the results."""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

import erlgen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def otp_ebin(erl, app):
    out = subprocess.run([erl, "-noshell", "-eval", f'io:format("~s~n", [code:lib_dir({app})]), halt().'],
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True, text=True).stdout
    return Path(out.strip().splitlines()[-1]) / "ebin"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--otp", default=os.environ.get("BEAMC_OTP29", ""))
    ap.add_argument("--build", default=str(ROOT / "target/release"), help="dir with beamc")
    ap.add_argument("--runtime", default=str(ROOT / "target/runtime/libbeamrt.a"),
                    help="libbeamrt.a (cargo build --profile runtime -p beamrt-static)")
    ap.add_argument("--target", default=None, help="beamc --target (default: host)")
    ap.add_argument("--chunk", type=int, default=0, help="cases per executable run (0: all)")
    ap.add_argument("--keep", help="keep the work directory here")
    a = ap.parse_args()
    bindir = Path(a.otp) / "bin" if a.otp else None
    erlc = str(bindir / "erlc") if bindir else "erlc"
    erl = str(bindir / "erl") if bindir else "erl"
    build = Path(a.build)

    keys, rows, index = [], [], {}
    for line in Path(a.cases).read_text().splitlines():
        cid, prim, args = line.split("\t")
        if prim not in index:
            index[prim] = len(keys)
            keys.append(prim)
        rows.append(f"{cid}\t{index[prim]}\t{args}")
    src, _ = erlgen.module(keys)
    stdlib = sorted(otp_ebin(erl, "stdlib").glob("*.beam"))
    tmpctx = tempfile.TemporaryDirectory(prefix="specfuzz-beamc-")
    tmp = (Path(a.keep) if a.keep else Path(tmpctx.name)).resolve()
    tmp.mkdir(parents=True, exist_ok=True)
    (tmp / "sfcases.erl").write_text(src)
    for m in ["sfcases.erl", str(HERE / "sfdrv.erl"), str(HERE / "sfrec.erl")]:
        subprocess.run([erlc, "-o", str(tmp), m], cwd=tmp, check=True, stderr=subprocess.DEVNULL)
    chunks = [rows] if a.chunk <= 0 else [rows[i:i + a.chunk] for i in range(0, len(rows), a.chunk)]
    results = []
    for n, chunk in enumerate(chunks):
        body = "\n".join(chunk) + "\n"
        lit = "".join(f"\\x{{{b:x}}}" if b < 32 or b in (34, 92) or b > 126 else chr(b) for b in body.encode())
        (tmp / "sfmain.erl").write_text(
            "-module(sfmain).\n-export([main/0]).\n"
            f'main() -> io:put_chars(sfdrv:run_lines(<<"{lit}">>)).\n')
        subprocess.run([erlc, "-o", str(tmp), "sfmain.erl"], cwd=tmp, check=True, stderr=subprocess.DEVNULL)
        exe = tmp / f"sf{n}"
        flags = ["--target", a.target] if a.target else []
        subprocess.run([build / "beamc", *flags, "--emit", "exe", "--tree-shake", "--entry", "sfmain:main/0",
                        "--runtime", a.runtime, "--cache-dir", tmp / "cas", "-o", exe,
                        tmp / "sfmain.beam", tmp / "sfcases.beam", tmp / "sfdrv.beam", tmp / "sfrec.beam", *stdlib],
                       check=True, stdout=subprocess.DEVNULL)
        run = subprocess.run([exe], capture_output=True, timeout=600, env={**os.environ, "BEAMRT_SCHEDULERS": "1"})
        out = run.stdout.decode()
        got = {l.split("\t", 1)[0] for l in out.splitlines() if "\t" in l}
        results.append(out)
        if run.returncode != 0:
            # The whole program died: record the cases it did not answer.
            err = run.stderr.decode(errors="replace").strip().splitlines()
            reason = (err[-1] if err else f"exit {run.returncode}")[:200].replace("\t", " ")
            for r in chunk:
                cid = r.split("\t", 1)[0]
                if cid not in got:
                    results.append(f"{cid}\tE crash {reason}\n")
    Path(a.out).write_text("".join(results))


if __name__ == "__main__":
    main()
