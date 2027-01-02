#!/usr/bin/env python3
"""Check one-quantum Wasm latency (bulk byte BIFs over up to 64 MiB included), priority
fairness and frozen time against native results, that steps (Wasm) and calls (native) do not
slow down as receive ... after waits accumulate or with 10^5 timers pending, and that outputs
and heaps the reactor cannot hold fail one process instead of the instance."""

import argparse
import importlib.util
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    spec = importlib.util.spec_from_file_location("wasm_corpus", root / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (root / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    host = target_dir / "release"
    if not args.no_build:
        corpus.build("release")
    otp = os.environ.get("BEAMC_OTP29")
    erlc = Path(otp) / "bin/erlc" if otp else "erlc"
    with TemporaryDirectory(prefix="beamc-wasm-latency-") as temp:
        scratch = Path(temp)
        abi = corpus.generate_abi(scratch, host)
        source = root / "crates/beamrt/tests/wasm/soft_rt.erl"
        subprocess.run([erlc, "-o", scratch, source], check=True)
        reactor = ["--target", "wasm32-unknown-unknown"]
        reactor_runtime = corpus.runtime_archive(target_dir, "wasm32-unknown-unknown", "release")
        # The out-of-memory groups run on a 96 MiB reactor, as on Cloudflare Workers.
        targets = {
            "native": ([], corpus.runtime_archive(target_dir, "native", "release"), {}),
            "reactor.wasm": (reactor, reactor_runtime, {}),
            "reactor96.wasm": (reactor, reactor_runtime, {"BEAMC_WASM_MAX_MEMORY": str(96 << 20)}),
        }
        for name, (flags, runtime, link_env) in targets.items():
            subprocess.run(
                [host / "beamc", *flags, "--emit", "exe", "--entry", "soft_rt:main/1",
                 "--runtime", runtime, "--cache-dir", corpus.cache_dir(scratch), "-o", scratch / name,
                 scratch / "soft_rt.beam"],
                cwd=root, check=True, timeout=120, env={**os.environ, **link_env},
            )
        env = {**os.environ, "BEAMRT_SCHEDULERS": "1"}
        groups = subprocess.run([scratch / "native", "bulk_groups"], stdout=subprocess.PIPE, check=True,
                                env=env, timeout=120).stdout.decode().split()
        assert len(groups) >= 20, groups
        oom = subprocess.run([scratch / "native", "oom_groups"], stdout=subprocess.PIPE, check=True,
                             env=env, timeout=120).stdout.decode().split()
        assert len(oom) >= 1, oom
        # Native on several schedulers: receive timeouts leave the wheel whichever scheduler
        # ends the wait.
        out = subprocess.run([scratch / "native", "recv_timers_schedulers"], stdout=subprocess.PIPE, check=True,
                             env={**os.environ, "BEAMRT_SCHEDULERS": "8"}, timeout=120).stdout.decode()
        assert "{schedulers_timer_wheel_len,0}" in out, out
        runs = [("meter", case) for case in ("shared", "miss", "signals", "gc")]
        runs += [("measure",), ("frozen",), ("recv_timers",), ("live_timers",)]
        runs += [("bulk", group) for group in groups]
        runs += [("oom", group) for group in oom]
        for mode, *only in runs:
            baseline = scratch / f"{'_'.join([mode, *only])}.out"
            with baseline.open("wb") as output:
                subprocess.run([scratch / "native", mode, *only], stdout=output, check=True, env=env,
                               timeout=120)
            wasm = scratch / ("reactor96.wasm" if mode == "oom" else "reactor.wasm")
            subprocess.run(
                ["node", root / "scripts/run-wasm-soft-rt.mjs", abi, wasm, mode, baseline, *only],
                check=True, timeout=120,
            )


if __name__ == "__main__":
    main()
