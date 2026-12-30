#!/usr/bin/env python3
"""Replay extract.sh's Charon calls in parallel, retaining its digest and manifest check."""
import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
CHECKER = PROOFS / "scripts/extract-inputs.py"
MANIFEST = PROOFS / "BeamcCore/extract-inputs.json"
LOG = PROOFS / ".lake/extract/inputs.log"
BIN = PROOFS / ".deps/bin"

# extract.sh exports a python3 function to skip projection scripts. Its digest
# and check use 'command python3', bypassing functions, so intercept those on PATH.
SHIM = r"""
import os, sys
args = sys.argv[1:]
if args[0] == "--record-charon":
    kind, args = "charon", args[1:]
    dest = args[args.index("--dest-file") + 1]
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    open(dest, "ab").close()
elif args[0] == os.environ["EXTRACT_INPUTS_PY"] and args[1] in ("digest", "check"):
    kind, args = args[1], args[2:]
else:
    os.execv(sys.executable, [sys.executable, *args])
import json
with open(os.environ["PLAN"], "a") as out:
    print(json.dumps([kind, os.getenv("EXTRACT_SLICE"), os.getcwd(),
                      os.environ["RUSTUP_TOOLCHAIN"], args]), file=out)
if kind == "digest":
    print("0 dummy dummy")
"""


@dataclass
class Run:
    key: str
    cwd: str
    channel: str
    argv: list
    digest: list


def capture(tmp):
    # Refuse to enter extract.sh's automatic installer on an incomplete cache.
    tag = (BIN / "TAG").read_text().split()[0]
    setup = (PROOFS / "scripts/setup-aeneas.sh").read_text().splitlines()
    if (f'AENEAS_TAG="{tag}"' not in setup or
            not all(os.access(BIN / name, os.X_OK) for name in ("charon", "aeneas"))):
        raise ValueError("missing or mismatched extraction tools")
    shim = tmp / "python3"
    shim.write_text(f"#!{sys.executable} -S\n" + SHIM)
    shim.chmod(0o700)
    plan = tmp / "plan.jsonl"
    env = dict(os.environ, PLAN=str(plan), SHIM=str(shim),
               PATH=f"{BIN}:{Path.home()}/.cargo/bin:{tmp}:{os.environ['PATH']}")
    subprocess.run(["bash", "-ec", '''
        [[ "$(command -v python3)" == "$SHIM" ]] || { echo "python3 shim shadowed" >&2; exit 1; }
        charon() { "$SHIM" --record-charon "$@"; }
        export -f charon
        exec bash proofs/scripts/extract.sh --check-inputs
    '''], cwd=ROOT, env=env, check=True)
    events = [json.loads(line) for line in plan.read_text().splitlines()]
    kind, _, _, _, check = events.pop()
    if kind != "check" or check[:2] != [str(MANIFEST), str(LOG)] or len(events) % 2:
        raise ValueError("incomplete extraction plan")
    slices = check[2:]
    runs = []
    for i in range(0, len(events), 2):
        kind, name, cwd, channel, argv = events[i]
        action, owner, _, _, digest = events[i + 1]
        llbc = Path(argv[argv.index("--dest-file") + 1])
        if (kind != "charon" or action != "digest" or name != owner or
                digest[0] != str(llbc) or digest[2] != "--" or not channel):
            raise ValueError(f"unmatched Charon/digest pair for {name}")
        if llbc.exists() and not llbc.stat().st_size:
            llbc.unlink()
        runs.append(Run(f"{name}/{llbc.stem}", cwd, channel, argv, digest))
    checker = runpy.run_path(str(CHECKER))
    keys = {run.key for run in runs}
    expected = set(json.loads(MANIFEST.read_text()))
    expanded = checker["expand"](slices)
    short = checker["short_runs"](keys, expanded)
    if (not keys or short or len(keys) != len(runs) or keys != expected or
            {key.split("/")[0] for key in keys} != expanded):
        raise ValueError(f"incomplete or duplicate runs: {short}, manifest differences: {keys ^ expected}")
    return runs, slices


def execute(index, run, target, tmp):
    llbc = tmp / f"{index}.llbc"
    argv = run.argv.copy()
    argv[argv.index("--dest-file") + 1] = str(llbc)
    # CI otherwise disables incremental builds. We need MIR, not optimized
    # machine code: override beamc-core's package-specific dev opt-level.
    env = dict(os.environ, RUSTUP_TOOLCHAIN=run.channel, CARGO_TARGET_DIR=str(target),
               CARGO_INCREMENTAL="1", CARGO_PROFILE_DEV_DEBUG="0", RUSTFLAGS="-Copt-level=0",
               EXTRACT_SLICE=run.key.split("/")[0],
               PATH=f"{BIN}:{Path.home()}/.cargo/bin:{os.environ['PATH']}")
    start = time.monotonic()
    try:
        subprocess.run([BIN / "charon", *argv], cwd=run.cwd, env=env, check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        # Only replace the file read. The original .llbc basename in Aeneas's
        # argument vector is part of the portable digest.
        result = subprocess.check_output(
            [sys.executable, CHECKER, "digest", llbc, *run.digest[1:]], env=env, text=True)
        _, _, portable = result.split()
    except subprocess.CalledProcessError as exc:
        print(f"{run.key} failed", file=sys.stderr)
        if exc.output:
            sys.stderr.buffer.write(exc.output)
        raise
    finally:
        llbc.unlink(missing_ok=True)
    print(f"{run.key} {time.monotonic() - start:.2f}s", flush=True)
    return f"{run.key} {portable}\n"


def replay(runs, jobs, tmp):
    target = ROOT / "target"
    rows = [None] * len(runs)
    rows[0] = execute(0, runs[0], target, tmp)
    # Relocating a target can invalidate rustc codegen even with identical
    # mtimes. Finish all copies before letting one worker reuse the original.
    if len(runs) == 1:
        return rows[0]
    count = min(jobs, len(runs) - 1)
    targets = [target] + [shutil.copytree(target, tmp / f"target-{i}", symlinks=True)
                          for i in range(1, count)]
    # Prefer the largest digest on the already warm worker. This hint
    # affects only scheduling: all keys still come from the captured plan.
    first = next((i for i in range(1, len(runs)) if runs[i].key == "opt/opt"), 1)
    pending = deque(i for i in range(1, len(runs)) if i != first)
    stop = threading.Event()

    def worker(directory):
        try:
            if directory == target:
                rows[first] = execute(first, runs[first], directory, tmp)
            while not stop.is_set():
                try:
                    i = pending.popleft()
                except IndexError:
                    return
                rows[i] = execute(i, runs[i], directory, tmp)
        except Exception:
            stop.set()
            raise

    with ThreadPoolExecutor(max_workers=count) as pool:
        futures = [pool.submit(worker, directory) for directory in targets]
        for future in as_completed(futures):
            future.result()
    return "".join(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        start = time.monotonic()
        runs, slices = capture(tmp)
        print(f"Captured {len(runs)} runs in {time.monotonic() - start:.2f}s", flush=True)
        LOG.write_text(replay(runs, args.jobs, tmp))
        subprocess.run([sys.executable, CHECKER, "check", MANIFEST, LOG, *slices], check=True)


if __name__ == "__main__":
    main()
