#!/usr/bin/env python3
"""Check the reactor host ABI, seeded schedules and the driver's adaptive Wasm initial memory.

Runs crates/beamrt/tests/wasm/host_abi.erl on the reactor (host_abi.mjs) and on WASI,
and schedule_seed.erl on the reactor under many seeds (schedule_seed.mjs),
then links a program with more than 8 MiB of static data without and with
BEAMC_WASM_INITIAL_MEMORY. Requires Node 24, OTP 29 erlc and both Rust Wasm targets.
"""

import argparse
import importlib.util
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import zlib

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "crates/beamrt/tests/wasm"
TARGETS = ("wasm32-unknown-unknown", "wasm32-wasip1")


def big_literal(path, size):
    rng = random.Random(1)
    chunk = "".join(rng.choice("abcdefghijklmnopqrstuvwxyz0123456789") for _ in range(1 << 16))
    data = (chunk * (size // len(chunk) + 1))[:size]
    path.write_text(
        "-module(big_literal).\n-export([main/0]).\n"
        f'main() ->\n    Bin = <<"{data}">>,\n'
        f"    {size} = byte_size(Bin),\n"
        "    erlang:display(erlang:crc32(Bin)).\n"
    )
    return zlib.crc32(data.encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--no-build", action="store_true")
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
    env = {k: v for k, v in os.environ.items() if not k.startswith("BEAMC_WASM_")}

    with TemporaryDirectory(prefix="beamc-wasm-host-abi-") as temp:
        scratch = Path(temp)
        abi = corpus.generate_abi(scratch, host)

        def link(beam, entry, target, output, extra_env=None):
            return subprocess.run(
                [host / "beamc", "--target", target, "--emit", "exe", "--entry", entry,
                 "--runtime", corpus.runtime_archive(target_dir, target, "release"),
                 "--cache-dir", corpus.cache_dir(scratch), "-o", output, beam],
                cwd=ROOT, env={**env, **(extra_env or {})}, timeout=300,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
            )

        def linked(*args, **kwargs):
            out = link(*args, **kwargs)
            if out.returncode != 0:
                raise SystemExit(f"link failed:\n{out.stderr}")

        subprocess.run([erlc, "-o", scratch, FIXTURES / "host_abi.erl"], check=True)
        beam = scratch / "host_abi.beam"
        linked(beam, "host_abi:main/0", TARGETS[0], scratch / "host_abi.wasm")
        linked(beam, "host_abi:wasi/0", TARGETS[1], scratch / "host_abi_wasi.wasm")
        mjs = FIXTURES / "host_abi.mjs"
        subprocess.run(["node", mjs, abi, "reactor", scratch / "host_abi.wasm"], check=True, timeout=120)
        subprocess.run(["node", mjs, abi, "wasi", scratch / "host_abi_wasi.wasm"], check=True, timeout=120)

        subprocess.run([erlc, "-o", scratch, FIXTURES / "schedule_seed.erl"], check=True)
        linked(scratch / "schedule_seed.beam", "schedule_seed:main/0", TARGETS[0],
               scratch / "schedule_seed.wasm")
        subprocess.run(["node", FIXTURES / "schedule_seed.mjs", abi, scratch / "schedule_seed.wasm"],
                       check=True, timeout=120)

        # Static data alone exceeds the former 8 MiB default initial memory.
        size = 9 << 20
        crc = big_literal(scratch / "big_literal.erl", size)
        subprocess.run([erlc, "-o", scratch, scratch / "big_literal.erl"], check=True, timeout=300)
        big = scratch / "big_literal.beam"
        for target in TARGETS:
            output = scratch / f"big_literal.{target}.wasm"
            linked(big, "big_literal:main/0", target, output)
            run = subprocess.run(
                ["node", ROOT / "scripts/run-wasm-corpus.mjs", abi, target, "normal", output],
                check=True, timeout=120, stdout=subprocess.PIPE, text=True,
            )
            assert run.stdout == f"{crc}\n", run.stdout
            print(f"ok {target} links and runs {size} bytes of static data "
                  f"({output.stat().st_size} byte module) without BEAMC_WASM_INITIAL_MEMORY")

        small = link(big, "big_literal:main/0", TARGETS[0], scratch / "small.wasm",
                     {"BEAMC_WASM_INITIAL_MEMORY": str(8 << 20)})
        assert small.returncode != 0
        message = small.stderr.splitlines()[0]
        assert "BEAMC_WASM_INITIAL_MEMORY to at least" in message, small.stderr
        needed = int(message.split("needs ")[1].split(" bytes")[0])
        assert needed > size, message
        print(f"ok an explicit 8 MiB initial memory fails with: {message}")
        misaligned = link(big, "big_literal:main/0", TARGETS[0], scratch / "small.wasm",
                          {"BEAMC_WASM_INITIAL_MEMORY": str((16 << 20) + 1)})
        assert misaligned.returncode != 0
        assert "BEAMC_WASM_INITIAL_MEMORY must be a byte count aligned" in misaligned.stderr
        print("ok a misaligned initial memory is rejected")


if __name__ == "__main__":
    main()
