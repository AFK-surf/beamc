#!/usr/bin/env python3
"""Calls into a module while its on-load function runs, under the runtime archive.

`e2e_onl_nif` has a NIF stub `f/0` and an on-load function that loads the stub's NIF library
(a shared object built here, `erlang:load_nif/2`) while other processes call the module. The
lines are what OTP 29.1.2 prints for the same modules: another process's external call
(direct, `apply`, a plain export) waits until the on-load function returns; the loading
process reaches the stub body (`not_loaded`) before `erlang:load_nif/2` and the NIF after it;
a fun of the module running in another process calls the stub locally and gets the NIF as soon
as it is loaded. The modules run under OTP too when it is 29.1.2, and the run is skipped (and
says so) otherwise. Requires OTP 29 (`erlc`, `erl`) on PATH or `BEAMC_OTP29`, and `cc`.
"""

import argparse
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "crates/beamc-driver/tests/e2e_fixtures"
EXPECTED = [
    "loader before_load_nif: not_loaded",
    "loader after_load_nif: nif",
    "local fun before_load_nif: not_loaded",
    "local fun after_load_nif: nif",
    "external before_load_nif direct: nif, after on_load returns true",
    "external before_load_nif apply: nif, after on_load returns true",
    "external before_load_nif plain: plain, after on_load returns true",
    "external after_load_nif direct: nif, after on_load returns true",
    "external after_load_nif apply: nif, after on_load returns true",
    "external after_load_nif plain: plain, after on_load returns true",
    "ensure_loaded {module,e2e_onl_nif}",
]
TIMEOUT = 120
OTP_VERSION = "29.1.2"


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
    beamc = target_dir / "release/beamc"
    runtime = corpus.runtime_archive(target_dir, "native", "release")
    otp = os.environ.get("BEAMC_OTP29")
    erlc = str(Path(otp) / "bin/erlc") if otp else "erlc"
    erl = str(Path(otp) / "bin/erl") if otp else "erl"
    root = Path(subprocess.run(
        [erl, "-noshell", "-eval", 'io:format("~n~s~n", [code:root_dir()]), halt().'],
        check=True, capture_output=True, text=True).stdout.strip().splitlines()[-1])
    lib = root / "lib"
    beams = [p for app in ("erts", "kernel", "stdlib") for p in sorted(lib.glob(f"{app}-*/ebin/*.beam"))
             if p.name != "zstd.beam"]  # zstd's on_load needs its NIF library
    boot = root / "bin/start_clean.boot"
    with TemporaryDirectory(prefix="beamc-onl-") as temp:
        scratch = Path(temp)
        subprocess.run(["cc", "-shared", "-fPIC", "-I", root / "usr/include", "-o",
                        scratch / "e2e_onl_nif.so", FIXTURES / "e2e_onl_nif.c"], check=True)
        subprocess.run([erlc, "-o", scratch, FIXTURES / "e2e_onl_nif.erl",
                        FIXTURES / "e2e_onl_main.erl"], check=True)
        exe = scratch / "e2e_onl"
        subprocess.run([beamc, "--emit", "exe", "--entry", "init:boot/1", "--keep-boot", boot,
                        "--keep-module", "e2e_onl_main", "--keep-module", "e2e_onl_nif",
                        "--boot-arg", "-noshell", "--runtime", runtime,
                        "--cache-dir", corpus.cache_dir(scratch), "-o", exe,
                        scratch / "e2e_onl_main.beam", scratch / "e2e_onl_nif.beam", *beams],
                       check=True)
        release = subprocess.run([erl, "-noshell", "-eval", 'io:format("~n~s~n", [erlang:system_info(otp_release)]), halt().'],
                                 check=True, capture_output=True, text=True).stdout.strip().splitlines()[-1]
        version_file = root / "releases" / release / "OTP_VERSION"
        version = version_file.read_text().strip() if version_file.exists() else "unknown"
        args = ["-run", "e2e_onl_main", "main"]
        runs = [("beamc", [exe, *args])]
        if version == OTP_VERSION:
            runs.append(("otp", [erl, "-noshell", "-pa", scratch, *args]))
        else:
            print(f"SKIPPED the OTP run: it needs OTP {OTP_VERSION}, found {version} at {root}")
        env = {**os.environ, "E2E_ONL_NIF": str(scratch / "e2e_onl_nif")}
        failed = False
        for kind, command in runs:
            # The code server finds `e2e_onl_nif`'s object file on the code path (`.` for the
            # executable, `-pa` for OTP) and the runtime accepts it by the digest the compiler
            # recorded (`on_load::prepare`).
            run = subprocess.run(command, env=env, cwd=scratch, capture_output=True, text=True,
                                 timeout=TIMEOUT)
            lines = run.stdout.splitlines()
            if run.returncode != 0 or lines != EXPECTED:
                failed = True
                print(f"FAIL {kind}: exit {run.returncode}\nstdout:\n{run.stdout}\nstderr:\n{run.stderr}")
            else:
                print(f"ok {kind}: {' / '.join(lines)}")
        if failed:
            sys.exit(1)


if __name__ == "__main__":
    t = time.monotonic()
    main()
    print(f"on-load NIF window e2e passed in {time.monotonic() - t:.1f}s")
