#!/usr/bin/env python3
"""Check that memory that is not there ends the whole instance, as OTP ends the node.

Runs crates/beamrt/tests/wasm/out_of_memory.erl, which holds 1 MiB binaries until an
allocation fails, then would base64-decode 5.3 MiB of text, both under `catch`. Neither
`catch` may see anything, and no line after the failed allocation may print:
on the reactor and on WASI with a 32 MiB linear memory, the instance traps and the host reads
the reason from `beamrt_wasm_fatal` (kind 1, the bytes requested, the memory size). A native
program cannot be made to see a failed allocation here (Linux overcommits; an address-space
limit already fails the process stack reservation at startup): `fatal.rs`'s unit tests check its
exit status and stderr line. Requires Node 24, OTP 29 (erl, erlc) and both Rust Wasm targets.
"""

import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
FIXTURE = ROOT / "crates/beamrt/tests/wasm/out_of_memory.erl"
CORPUS_HOST = ROOT / "scripts/run-wasm-corpus.mjs"
WASM_MEMORY = 32 << 20
FATAL_OUT_OF_MEMORY = 1
LINE = re.compile(rb"^beamrt: fatal: out of memory: cannot allocate (\d+) bytes$", re.M)


def check_output(what, stdout):
    if b"fill stopped" in stdout or b"decode" in stdout or b"alive" in stdout or b"held" in stdout:
        raise SystemExit(f"{what}: the program went on after the failed allocation:\n{stdout.decode()}")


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
    erl, erlc = (Path(otp) / "bin/erl", Path(otp) / "bin/erlc") if otp else ("erl", "erlc")
    # erl may print warnings (a missing libsctp, say) on stdout before the answer.
    out = subprocess.run([erl, "-noshell", "-eval", 'io:format("stdlib=~s~n", [code:lib_dir(stdlib)]), halt().'],
                         check=True, stdout=subprocess.PIPE).stdout
    stdlib = Path(re.search(rb"(?m)^stdlib=(.*)$", out)[1].decode()) / "ebin"
    beams = [path for path in sorted(stdlib.glob("*.beam")) if path.name != "zstd.beam"]
    with TemporaryDirectory(prefix="beamc-out-of-memory-") as temp:
        scratch = Path(temp)
        abi = corpus.generate_abi(scratch, host)
        subprocess.run([erlc, "-o", scratch, FIXTURE], check=True)
        program = [scratch / "out_of_memory.beam", *beams]

        def link(flags, runtime, output, env=None):
            subprocess.run([host / "beamc", *flags, "--emit", "exe", "--tree-shake",
                            "--entry", "out_of_memory:main/0", "--runtime", runtime,
                            "--cache-dir", corpus.cache_dir(scratch), "-o", output, *program],
                           cwd=ROOT, check=True, timeout=300, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, env={**os.environ, **(env or {})})

        for target in ("wasm32-unknown-unknown", "wasm32-wasip1"):
            wasm = scratch / f"{target}.wasm"
            link(["--target", target], corpus.runtime_archive(target_dir, target, "release"), wasm,
                 {"BEAMC_WASM_MAX_MEMORY": str(WASM_MEMORY)})
            out = subprocess.run(["node", "--no-warnings", CORPUS_HOST, abi, target, "normal", wasm],
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300)
            check_output(target, out.stdout)
            fatal = re.search(rb"(?m)^beamc_wasm_fatal=(\d+),(\d+),(\d+)$", out.stderr)
            if out.returncode != 3 or fatal is None:
                raise SystemExit(f"{target}: exited {out.returncode} without a fatal reason\n"
                                 f"stdout: {out.stdout[:1000].decode(errors='replace')}\n"
                                 f"stderr: {out.stderr[:1000].decode(errors='replace')}\n"
                                 f"...{out.stderr[-1000:].decode(errors='replace')}")
            kind, requested, memory = map(int, fatal.groups())
            if kind != FATAL_OUT_OF_MEMORY or requested == 0 or not WASM_MEMORY // 2 < memory <= WASM_MEMORY:
                raise SystemExit(f"{target}: unexpected fatal reason {fatal.group(0).decode()}")
            if target == "wasm32-wasip1" and not LINE.search(out.stderr):
                raise SystemExit(f"{target}: no fatal line on stderr\n{out.stderr.decode(errors='replace')}")
            print(f"ok {target}: out of memory requesting {requested} bytes at {memory} bytes of "
                  f"linear memory; no catch saw it")

if __name__ == "__main__":
    main()
