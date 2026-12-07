#!/usr/bin/env bash
# Build and audit an explicit list of Lean modules using the existing Lake cache.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1

if [ "$#" -eq 0 ]; then
  echo "usage: GATE_ENFORCE_LIMITS=1 gate-targeted.sh Module [Module...]" >&2
  exit 2
fi
for module in "$@"; do
  if [[ ! "$module" =~ ^(BeamcProofs|BeamcCore)(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] ||
    [ ! -f "${module//./\/}.lean" ]; then
    echo "gate: unknown proof module $module" >&2
    exit 2
  fi
done

python3 - "$@" <<'PY'
import os
import pathlib
import subprocess
import sys
import time

root = pathlib.Path.cwd()


def descendants(pid):
    pending = [pid]
    seen = set()
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        process = pathlib.Path("/proc") / str(current)
        yield process
        try:
            for task in (process / "task").iterdir():
                pending.extend((task / "children").read_text().split())
        except OSError:
            pass  # The process may have exited between samples.


def sample(process):
    try:
        argv = (process / "cmdline").read_bytes().split(b"\0")
        if pathlib.Path(os.fsdecode(argv[0])).name != "lean":
            return
        for argument in argv[1:]:
            source = pathlib.Path(os.fsdecode(argument))
            if source.suffix != ".lean":
                continue
            if source.is_absolute():
                source = source.relative_to(root)
            if source.parts[0] not in {"BeamcCore", "BeamcProofs", "BeamcProofs.lean"}:
                continue
            status = (process / "status").read_text().splitlines()
            rss = next(int(line.split()[1]) for line in status if line.startswith("VmHWM:"))
            return ".".join(source.with_suffix("").parts), rss
    except (OSError, ValueError, StopIteration):
        return


def report(module, elapsed, rss):
    message = f"{module}: {elapsed:.1f}s, sampled peak RSS {rss / 1024**2:.2f} GiB"
    exceeded = elapsed > 120 or rss > 3 * 1024**2
    if exceeded:
        if os.environ.get("GITHUB_ACTIONS") == "true":
            print(f"::warning title=Lean module exceeded resource target::{message}")
        print(f"\033[31mOVER LIMIT {message}\033[0m")
    else:
        print(message)
    return exceeded


limit_exceeded = False
for target in sys.argv[1:]:
    print(f"gate: building {target}", flush=True)
    start = time.monotonic()
    job = subprocess.Popen(["lake", "--fail-fast", "build", target])
    measurements = {}
    while job.poll() is None:
        now = time.monotonic()
        for process in descendants(job.pid):
            reading = sample(process)
            if reading:
                module, rss = reading
                first, _, peak = measurements.get(module, (now, now, 0))
                measurements[module] = (first, now, max(peak, rss))
        time.sleep(0.15)
    for module, (first, last, peak) in sorted(measurements.items()):
        limit_exceeded |= report(module, last - first, peak)
    print(f"gate: {target} Lake wall time {time.monotonic() - start:.1f}s", flush=True)
    if job.returncode:
        sys.exit(job.returncode if job.returncode > 0 else 128 - job.returncode)
if limit_exceeded and os.environ.get("GATE_ENFORCE_LIMITS") == "1":
    sys.exit(1)
PY

bash scripts/audit.sh --built "$@"
