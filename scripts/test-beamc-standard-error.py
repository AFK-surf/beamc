#!/usr/bin/env python3
"""Check the runtime's `standard_error` I/O server on the host target, the Wasm reactor and
WASI.

Links crates/beamrt/tests/wasm/stderr_io.erl with OTP's stdlib (main/0, no kernel), with
stdlib plus kernel's logger modules (logger/0) and with stdlib plus kernel's standard_error
module (linked/0: the runtime starts no server), runs each program and compares stdout and
stderr. Requires Node 24, OTP 29 (erl, erlc) and both Rust Wasm targets.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "crates/beamrt/tests/wasm/stderr_io.erl"
# Kernel modules that logger needs without a booted kernel application.
LOGGER_SET = [
    "logger", "logger_backend", "logger_config", "logger_disk_log_h", "logger_filters",
    "logger_formatter", "logger_h_common", "logger_handler", "logger_handler_watcher",
    "logger_olp", "logger_proxy", "logger_server", "logger_simple_h", "logger_std_h",
    "logger_sup", "error_logger", "application", "application_controller",
]
MAIN_STDERR = "format 1\nput_chars\nunicode \u00fc\n\u2713\nraw request\n"


def lines_of(writers, count):
    """Exactly the lines `w<Writer>:<N>` of every writer, in any order."""
    want = sorted(f"w{w}:{n}" for w in range(1, writers + 1) for n in range(1, count + 1))
    return lambda got: sorted(got.splitlines()) == want


def otp_ebin(otp, app):
    erl = Path(otp) / "bin/erl" if otp else "erl"
    out = subprocess.run(
        [erl, "-noshell", "-eval", f'io:format("~s~n", [code:lib_dir({app})]), halt().'],
        stdout=subprocess.PIPE, check=True, text=True,
    ).stdout
    # erl may print ESOCK warnings first: the path is the last line.
    return Path(out.strip().splitlines()[-1]) / "ebin"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    parser.add_argument("--jobs", type=int, default=1,
                        help="number of simultaneous case/target builds and runs")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("wasm_corpus", ROOT / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (ROOT / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    host = target_dir / "release"
    if not args.no_build:
        corpus.build("release")
    otp = os.environ.get("BEAMC_OTP29")
    erlc = Path(otp) / "bin/erlc" if otp else "erlc"
    stdlib = sorted(otp_ebin(otp, "stdlib").glob("*.beam"))
    kernel = otp_ebin(otp, "kernel")
    logger = [kernel / f"{name}.beam" for name in LOGGER_SET]
    with TemporaryDirectory(prefix="beamc-standard-error-") as temp:
        scratch = Path(temp)
        cas = corpus.cache_dir(scratch)
        abi = corpus.generate_abi(scratch, host)
        subprocess.run([erlc, "-o", scratch, FIXTURE], check=True)
        beam = scratch / "stderr_io.beam"
        # (function, extra inputs, expected stderr: text or a pattern, host schedulers)
        cases = [
            ("main", [], MAIN_STDERR, "1"),
            ("logger", logger, "logged 42\n", "1"),
            ("first_writes", [], lines_of(16, 20), "4"),
            ("linked", [kernel / "standard_error.beam"], "", "1"),
        ]
        work = [(function, extra, stderr, schedulers, target)
                for function, extra, stderr, schedulers in cases
                for target in ("host", "wasm32-unknown-unknown", "wasm32-wasip1")]

        def run_one(item):
            function, extra, stderr, schedulers, target = item
            out = scratch / f"{function}-{target}{'' if target == 'host' else '.wasm'}"
            flags = [] if target == "host" else ["--target", target]
            runtime = corpus.runtime_archive(target_dir, target, "release")
            subprocess.run(
                [host / "beamc", *flags, "--emit", "exe", "--tree-shake",
                 "--entry", f"stderr_io:{function}/0", "--runtime", runtime,
                 "--cache-dir", cas, "-o", out, beam, *stdlib, *extra],
                cwd=ROOT, check=True, timeout=600, stdout=subprocess.DEVNULL,
            )
            command = [out] if target == "host" else [
                "node", "--no-warnings", ROOT / "scripts/run-wasm-corpus.mjs", abi, target, "normal", out]
            run = subprocess.run(command, capture_output=True, timeout=120,
                                 env={**os.environ, "BEAMRT_SCHEDULERS": schedulers})
            got = (run.returncode, run.stdout.decode(), run.stderr.decode())
            want = (0, "stdout\n", stderr)
            matches = got[:2] == want[:2] and (
                stderr(got[2]) if callable(stderr) else got[2] == stderr)
            if not matches:
                raise SystemExit(f"stderr_io:{function}/0 on {target}: got {got!r}, want {want!r}")
            return f"ok stderr_io:{function}/0 on {target}"

        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
            for line in pool.map(run_one, work):
                print(line, flush=True)


if __name__ == "__main__":
    main()
