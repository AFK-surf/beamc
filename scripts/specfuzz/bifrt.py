#!/usr/bin/env python3
"""Evaluate BIF requests on beamrt: every request `M:F(Args)` of a requests file in a
beamc-compiled program (bifrt.erl) as a non-tail call (form S), a tail call (T) and through
`erlang:apply/3` with M and F known only at run time (A). The program is compiled twice, with
the optimizer (`opt`: the 16 inline BIFs become `PrimOp::Bif`, an inline fast path with a cold
call) and with `--no-opt`, so each request is answered up to six times.

Requests file: `Key<TAB>Mod<TAB>Fun<TAB>Args`, Mod and Fun as hex atom text, Args sfterm terms
separated by spaces.
Output: `Key<TAB><build>/<form><TAB><outcome>` lines (bifrt.erl), every request and form; a
program that dies answers its missing requests `E crash <last stderr line>`.

usage: bifrt.py REQS -o OUT [--otp ROOT] [--build DIR] [--runtime LIB] [--builds opt,noopt]
"""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def otp_ebin(erl, app):
    out = subprocess.run([erl, "-noshell", "-eval", f'io:format("~s~n", [code:lib_dir({app})]), halt().'],
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True, text=True).stdout
    return Path(out.strip().splitlines()[-1]) / "ebin"


def atom(hexname):
    return "'" + "".join(f"\\x{{{b:x}}}" for b in bytes.fromhex(hexname)) + "'"


def cases_module(mfas):
    """bifrt_cases: call/2 (the result is used: `{r, Result}`) and tail/2 (a tail call), one clause per MFA."""
    call, tail = [], []
    for i, (m, f, n) in enumerate(mfas):
        vs = [f"A{j}" for j in range(1, n + 1)]
        site = f"{atom(m)}:{atom(f)}({', '.join(vs)})"
        call.append(f"call({i}, [{', '.join(vs)}]) -> R = {site}, {{r, R}}")
        tail.append(f"tail({i}, [{', '.join(vs)}]) -> {site}")
    return ("-module(bifrt_cases).\n-export([call/2, tail/2]).\n"
            + ";\n".join(call) + ".\n" + ";\n".join(tail) + ".\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reqs")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--otp", default=os.environ.get("BEAMC_OTP29", ""), help="OTP root (bin/erl)")
    ap.add_argument("--build", default=str(ROOT / "target/release"), help="dir with beamc")
    ap.add_argument("--runtime", default=str(ROOT / "target/runtime/libbeamrt.a"))
    ap.add_argument("--builds", default="opt,noopt")
    ap.add_argument("--keep", help="keep the work directory here")
    a = ap.parse_args()
    bindir = Path(a.otp) / "bin" if a.otp else None
    erlc = str(bindir / "erlc") if bindir else "erlc"
    erl = str(bindir / "erl") if bindir else "erl"

    mfas, index, rows, keys = [], {}, [], []
    for line in Path(a.reqs).read_text().splitlines():
        key, m, f, args = line.split("\t")
        mfa = (m, f, len(args.split()))
        if mfa not in index:
            index[mfa] = len(mfas)
            mfas.append(mfa)
        rows.append(f"{key}\t{index[mfa]}\t{m}\t{f}\t{args}")
        keys.append(key)
    tmpctx = tempfile.TemporaryDirectory(prefix="bifrt-")
    tmp = (Path(a.keep) if a.keep else Path(tmpctx.name)).resolve()
    tmp.mkdir(parents=True, exist_ok=True)
    (tmp / "bifrt_cases.erl").write_text(cases_module(mfas))
    body = "\n".join(rows) + "\n"
    lit = "".join(f"\\x{{{b:x}}}" if b < 32 or b in (34, 92) or b > 126 else chr(b) for b in body.encode())
    (tmp / "bifrt_main.erl").write_text(
        "-module(bifrt_main).\n-export([main/0]).\n"
        f'main() -> io:put_chars(bifrt:run_lines(<<"{lit}">>)).\n')
    for src in ["bifrt_cases.erl", "bifrt_main.erl", str(HERE / "bifrt.erl"), str(HERE / "sfdrv.erl")]:
        subprocess.run([erlc, "-o", str(tmp), src], cwd=tmp, check=True)
    stdlib = sorted(otp_ebin(erl, "stdlib").glob("*.beam"))
    beams = [tmp / f"{m}.beam" for m in ("bifrt_main", "bifrt", "bifrt_cases", "sfdrv")]
    out = []
    for build in a.builds.split(","):
        exe = tmp / f"bifrt-{build}"
        flags = {"opt": [], "noopt": ["--no-opt"]}[build]
        subprocess.run([Path(a.build) / "beamc", *flags, "--emit", "exe", "--tree-shake",
                        "--entry", "bifrt_main:main/0", "--runtime", a.runtime,
                        "--cache-dir", tmp / f"cas-{build}", "-o", exe, *beams, *stdlib],
                       check=True, stdout=subprocess.DEVNULL)
        run = subprocess.run([exe], capture_output=True, timeout=1800, env={**os.environ, "BEAMRT_SCHEDULERS": "1"})
        got = set()
        for l in run.stdout.decode(errors="replace").splitlines():
            f = l.split("\t", 2)
            if len(f) == 3:
                got.add((f[0], f[1]))
                out.append(f"{f[0]}\t{build}/{f[1]}\t{f[2]}")
        if run.returncode != 0:
            err = run.stderr.decode(errors="replace").strip().splitlines()
            reason = (err[-1] if err else f"exit {run.returncode}")[:200].replace("\t", " ")
            out += [f"{k}\t{build}/{form}\tE crash {reason}" for k in keys for form in "STA" if (k, form) not in got]
    Path(a.out).write_text("".join(l + "\n" for l in out))


if __name__ == "__main__":
    main()
