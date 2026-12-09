#!/usr/bin/env python3
"""Check one-quantum Wasm latency (bulk byte BIFs over up to 64 MiB included), priority
fairness and frozen time against native results."""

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
        targets = {
            "native": ([], host / "libbeamrt.a"),
            "reactor.wasm": (
                ["--target", "wasm32-unknown-unknown"],
                target_dir / "wasm32-unknown-unknown/release/libbeamrt.a",
            ),
        }
        for name, (flags, runtime) in targets.items():
            subprocess.run(
                [host / "beamc", *flags, "--emit", "exe", "--entry", "soft_rt:main/1",
                 "--runtime", runtime, "--cache-dir", scratch / "cas", "-o", scratch / name,
                 scratch / "soft_rt.beam"],
                cwd=root, check=True, timeout=120,
            )
        env = {**os.environ, "BEAMRT_SCHEDULERS": "1"}
        groups = subprocess.run([scratch / "native", "bulk_groups"], stdout=subprocess.PIPE, check=True,
                                env=env, timeout=120).stdout.decode().split()
        assert len(groups) >= 20, groups
        runs = [("measure",), ("frozen",)] + [("bulk", group) for group in groups]
        for mode, *only in runs:
            baseline = scratch / f"{'_'.join([mode, *only])}.out"
            with baseline.open("wb") as output:
                subprocess.run([scratch / "native", mode, *only], stdout=output, check=True, env=env,
                               timeout=120)
            subprocess.run(
                ["node", root / "scripts/run-wasm-soft-rt.mjs", abi, scratch / "reactor.wasm", mode, baseline,
                 *only],
                check=True, timeout=120,
            )


if __name__ == "__main__":
    main()
