#!/usr/bin/env python3
"""Check gen_tcp and gen_udp on the reactor's socket imports.

Links crates/beamrt/tests/wasm/sockets.erl with OTP's kernel and stdlib for
wasm32-unknown-unknown and runs it under Node on the simulated network of sim_net.mjs: one node
must print what `erl` prints for the same program, and a server with its clients must repeat
its run for every seed (sockets.mjs).
Requires OTP 29 (`erl`, `erlc`; `BEAMC_OTP29` names its root) and Node 22 or later.
"""

import argparse
import importlib.util
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "crates/beamrt/tests/wasm"
TARGET = "wasm32-unknown-unknown"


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
    root = Path(subprocess.run(
        [erl, "-noshell", "-eval", 'io:format("~n~s~n", [code:root_dir()]), halt().'],
        check=True, capture_output=True, text=True).stdout.strip().splitlines()[-1])
    release = [p for app in ("erts", "kernel", "stdlib")
               for p in sorted((root / "lib").glob(f"{app}-*/ebin/*.beam")) if p.name != "zstd.beam"]
    with TemporaryDirectory(prefix="beamc-wasm-sockets-") as temp:
        scratch = Path(temp)
        subprocess.run([erlc, "-o", scratch, FIXTURES / "sockets.erl"], check=True)
        expected = scratch / "expected"
        with expected.open("wb") as out:
            subprocess.run([erl, "-noshell", "-pa", scratch, "-run", "sockets", "main"],
                           check=True, stdout=out, stdin=subprocess.DEVNULL, timeout=120)
        wasm = scratch / "sockets.wasm"
        subprocess.run(
            [target_dir / "release/beamc", "--target", TARGET, "--emit", "exe",
             "--runtime", corpus.runtime_archive(target_dir, TARGET, "release"),
             "--entry", "init:boot/1", "--keep-boot", root / "bin/start_clean.boot",
             "--keep-module", "sockets", "--boot-arg", "-noshell", "--boot-arg", "-run",
             "--boot-arg", "sockets", "--boot-arg", "main", "--cache-dir", corpus.cache_dir(scratch),
             "-o", wasm, scratch / "sockets.beam", *release],
            cwd=ROOT, check=True, timeout=900, stdout=subprocess.DEVNULL)
        subprocess.run(["node", FIXTURES / "sockets.mjs", wasm, expected], check=True, timeout=600)


if __name__ == "__main__":
    main()
