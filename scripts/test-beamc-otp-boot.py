#!/usr/bin/env python3
"""Boot a program with OTP's standard boot and check that it runs.

The program's entry is `init:boot/1` with OTP 29's `start_clean.boot`, interactive mode,
`-noshell -run otp_boot_hello main`, over OTP's erts, kernel and stdlib (zstd left out: its
on-load function needs its NIF library). Its modules come in two layouts: as OTP installs
them (`lib/<app>-<vsn>/ebin`, with each `.app` file) and copied into one directory with no
`.app` file, where the executable's release tree comes from the boot script alone. On
every target and in both layouts the program prints the same lines, exits 0 and writes
nothing to stderr. The Wasm targets run under Node (`scripts/run-wasm-corpus.mjs`).
Requires OTP 29 (`erl`, `erlc`; `BEAMC_OTP29` names its root) and Node 22 or later.

With `--packaged BEAMC`, the compiler of a release package is checked with the runtimes
it carries (`../lib/beamc/<target>`); the Wasm host's ABI header is still built from this
checkout (`cargo build --release -p beamc-core -p beamc-wasm-abi`).
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "crates/beamrt/tests/wasm/otp_boot/otp_boot_hello.erl"
EXPECTED = "hello\nhandlers [erl_signal_handler,prim_tty_sighandler]\nuser_drv true\n"
TARGETS = ("host", "wasm32-wasip1", "wasm32-unknown-unknown")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    parser.add_argument("--target", action="append", choices=TARGETS,
                        help="a target to check (default: all)")
    parser.add_argument("--packaged", type=Path, metavar="BEAMC",
                        help="the beamc of a release package, with its own runtimes")
    parser.add_argument("--jobs", type=int, default=1,
                        help="number of simultaneous target/layout builds and runs")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("wasm_corpus", ROOT / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    host = target_dir / "release"
    if not args.no_build and not args.packaged:
        corpus.build("release")
    beamc = args.packaged.resolve() if args.packaged else host / "beamc"
    otp = os.environ.get("BEAMC_OTP29")
    erlc = str(Path(otp) / "bin/erlc") if otp else "erlc"
    erl = str(Path(otp) / "bin/erl") if otp else "erl"
    root = Path(subprocess.run(
        [erl, "-noshell", "-eval", 'io:format("~n~s~n", [code:root_dir()]), halt().'],
        check=True, capture_output=True, text=True).stdout.strip().splitlines()[-1])
    release = [p for app in ("erts", "kernel", "stdlib")
               for p in sorted((root / "lib").glob(f"{app}-*/ebin/*.beam")) if p.name != "zstd.beam"]
    boot = root / "bin/start_clean.boot"
    failed = []
    with TemporaryDirectory(prefix="beamc-otp-boot-") as temp:
        scratch = Path(temp)
        cas = corpus.cache_dir(scratch)
        subprocess.run([erlc, "-o", scratch, FIXTURE], check=True)
        flat_dir = scratch / "flat"
        flat_dir.mkdir()
        flat = [Path(shutil.copy(p, flat_dir)) for p in release]
        targets = tuple(args.target or TARGETS)
        abi = corpus.generate_abi(scratch, host) if any(t != "host" for t in targets) else None
        work = [(target, layout, beams) for target in targets
                for layout, beams in (("release", release), ("flat", flat))]

        def run_one(item):
            target, layout, beams = item
            name = f"{target}-{layout}"
            out = scratch / (name if target == "host" else f"{name}.wasm")
            flags = [] if target == "host" else ["--target", target]
            if not args.packaged:
                flags += ["--runtime", corpus.runtime_archive(target_dir, target, "release")]
            subprocess.run(
                [beamc, *flags, "--emit", "exe", "--entry", "init:boot/1",
                 "--keep-boot", boot, "--keep-module", "otp_boot_hello",
                 "--boot-arg", "-noshell", "--boot-arg", "-run", "--boot-arg", "otp_boot_hello",
                 "--boot-arg", "main", "--cache-dir", cas,
                 "-o", out, scratch / "otp_boot_hello.beam", *beams],
                cwd=ROOT, check=True, timeout=900, stdout=subprocess.DEVNULL,
            )
            if target == "host":
                command = [out]
            else:
                command = ["node", "--no-warnings", ROOT / "scripts/run-wasm-corpus.mjs",
                           abi, target, "normal", out]
            try:
                run = subprocess.run(command, capture_output=True, timeout=120,
                                     stdin=subprocess.DEVNULL)
                got = (run.returncode, run.stdout.decode(errors="replace"),
                       run.stderr.decode(errors="replace"))
            except subprocess.TimeoutExpired as e:
                # A failed boot can leave init waiting for good (OTP's code_server:start_link/1).
                got = ("timeout", (e.stdout or b"").decode(errors="replace"),
                       (e.stderr or b"").decode(errors="replace"))
            if got == (0, EXPECTED, ""):
                return name, True, f"ok {name}"
            return name, False, (f"FAILED {name}: exit {got[0]}\n"
                                 f"--- stdout\n{got[1]}--- stderr\n{got[2][-4000:]}")

        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            for name, ok, line in pool.map(run_one, work):
                print(line, flush=True)
                if not ok:
                    failed.append(name)
    if failed:
        raise SystemExit(f"OTP standard boot failed on: {', '.join(failed)}")


if __name__ == "__main__":
    main()
