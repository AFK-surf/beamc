#!/usr/bin/env python3
"""Run the program of crates/beamc-driver/tests/scope_tests.rs, execution scopes and Islands, on both
Wasm targets. Requires Node 24, OTP 29 (erlc) and both Rust Wasm targets."""

import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
    parser.add_argument("--profile", choices=("release", "debug"), default="release")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    spec = importlib.util.spec_from_file_location("wasm_corpus", root / "scripts/test-beamc-wasm.py")
    corpus = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(corpus)
    target_dir = (root / os.environ.get("CARGO_TARGET_DIR", "target")).resolve()
    host = target_dir / args.profile
    if not args.no_build:
        corpus.build(args.profile)
    otp = os.environ.get("BEAMC_OTP29")
    erlc = Path(otp) / "bin/erlc" if otp else Path(shutil.which("erlc")).resolve()
    lib = Path(otp) / "lib" if otp else erlc.parent.parent / "lib"
    with TemporaryDirectory(prefix="beamc-wasm-scopes-") as temp:
        scratch = Path(temp)
        abi = corpus.generate_abi(scratch, host)
        sources = [*(root / "crates/beamc-driver/tests/scope_fixtures").glob("*.erl"),
                   *(root / "lib/beamc_scope/src").glob("*.erl")]
        subprocess.run([erlc, "-o", scratch, *sources], check=True)
        beams = [*scratch.glob("*.beam")]
        for app in ("erts", "kernel", "stdlib"):
            beams += next(lib.glob(f"{app}-*")).glob("ebin/*.beam")
        for target in corpus.WASM_TARGETS:
            program = scratch / f"{target}.wasm"
            built = subprocess.run(
                [host / "beamc", "--target", target, "--emit", "exe", "--entry", "scope_main:main",
                 "--island", "plugins=plugin,plugin_*", "--island", "others=other",
                 "--runtime", corpus.runtime_archive(target_dir, target, args.profile),
                 "--cache-dir", corpus.cache_dir(scratch), "-o", program,
                 *(beam for beam in beams if beam.name != "zstd.beam")],
                cwd=root, timeout=300, stderr=subprocess.PIPE, text=True,
            )
            assert built.returncode == 0, "\n".join(built.stderr.splitlines()[-20:])
            out = subprocess.run(["node", "--no-warnings", corpus.HOST, abi, target, "normal", program],
                                 cwd=root, stdout=subprocess.PIPE, timeout=300)
            assert out.returncode == 0 and out.stdout == b"done\n", (target, out)
            print(f"{target}: ok")


if __name__ == "__main__":
    main()
