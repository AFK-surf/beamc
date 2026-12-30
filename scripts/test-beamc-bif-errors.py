#!/usr/bin/env python3
"""Compare how failing BIF calls look with OTP 29.1.2's, byte for byte.

`crates/beamrt/tests/otp_diff/bif_errors.erl` calls BIFs, and functions OTP 29 defines in
Erlang that beamrt runs as builtins, through `apply/3`, with good and bad arguments. It
prints each result, or each exception's class, reason and top stack frame (with its
`error_info`), and `erlang:is_builtin/3` / `erlang:function_exported/3` for each name.
The program runs on OTP 29.1.2 (`erl -run bif_errors main`) and as a beamc executable
booted the same way (`init:boot/1`, `start_clean.boot`); the two outputs must be equal.
Requires OTP 29.1.2 (`erl`, `erlc`; `BEAMC_OTP29` names its root).
"""

import argparse
import difflib
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "crates/beamrt/tests/otp_diff/bif_errors.erl"
OTP_VERSION = "29.1.2"
# The program's own lines; the emulator may print warnings of its own (`=ESOCK WARNING`).
LINE = re.compile(r"^(\w+:\w+/\d+ #\d+ -> |  \d+ is_builtin=|catch -> |reraise -> )")


def own_lines(text):
    return "".join(line for line in text.splitlines(True) if LINE.match(line))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("wasm_corpus", ROOT / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    if not args.no_build:
        corpus.build("release")
    otp = os.environ.get("BEAMC_OTP29")
    erlc = str(Path(otp) / "bin/erlc") if otp else "erlc"
    erl = str(Path(otp) / "bin/erl") if otp else "erl"

    def erl_eval(expr):
        out = subprocess.run([erl, "-noshell", "-eval", f'io:format("~n~s~n", [{expr}]), halt().'],
                             check=True, capture_output=True, text=True).stdout
        return out.strip().splitlines()[-1]

    root = Path(erl_eval("code:root_dir()"))
    release = erl_eval("erlang:system_info(otp_release)")
    version_file = root / "releases" / release / "OTP_VERSION"
    version = version_file.read_text().strip() if version_file.exists() else "unknown"
    if version != OTP_VERSION:
        sys.exit(f"needs OTP {OTP_VERSION} (the expected output is its), found {version} at {root}")
    beams = [p for app in ("erts", "kernel", "stdlib") for p in sorted((root / "lib").glob(f"{app}-*/ebin/*.beam"))
             if p.name != "zstd.beam"]  # zstd's on-load function needs its NIF library
    with TemporaryDirectory(prefix="beamc-bif-errors-") as temp:
        scratch = Path(temp)
        subprocess.run([erlc, "-o", scratch, FIXTURE], check=True)
        want = subprocess.run([erl, "-noshell", "-pa", scratch, "-run", "bif_errors", "main"],
                              check=True, capture_output=True, text=True, timeout=120).stdout
        want = own_lines(want)
        exe = scratch / "bif_errors"
        subprocess.run(
            [target_dir / "release/beamc", "--emit", "exe", "--entry", "init:boot/1",
             "--keep-boot", root / "bin/start_clean.boot", "--keep-module", "bif_errors",
             "--boot-arg", "-noshell", "--boot-arg", "-run", "--boot-arg", "bif_errors", "--boot-arg", "main",
             "--runtime", corpus.runtime_archive(target_dir, "host", "release"),
             "--cache-dir", corpus.cache_dir(scratch), "-o", exe, scratch / "bif_errors.beam", *beams],
            cwd=ROOT, check=True, timeout=900, stdout=subprocess.DEVNULL)
        run = subprocess.run([exe], capture_output=True, text=True, timeout=120, stdin=subprocess.DEVNULL)
        if run.returncode != 0 or run.stdout != want or run.stderr or not want:
            diff = "".join(difflib.unified_diff(want.splitlines(True), run.stdout.splitlines(True),
                                                "OTP 29.1.2", "beamc"))
            sys.exit(f"exit {run.returncode}\n{diff}--- stderr\n{run.stderr[-3000:]}")
        print(f"ok: {len(want.splitlines())} lines equal to OTP {OTP_VERSION}")


if __name__ == "__main__":
    main()
