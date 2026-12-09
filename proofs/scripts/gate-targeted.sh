#!/usr/bin/env bash
# Cold-build the requested Lean modules on Linux while reusing their dependencies.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
export LAKE_ARTIFACT_CACHE=false

usage() {
  echo "usage: gate-targeted.sh [--base REV] Module [Module...]" >&2
  exit 2
}

base=""
if [ "${1:-}" = --base ]; then
  [ -n "${2:-}" ] || usage
  base=$2
  shift 2
fi
[ "$#" -gt 0 ] || usage
for module in "$@"; do
  if [[ ! "$module" =~ ^(BeamcProofs|BeamcCore)(\.[A-Za-z_][A-Za-z_0-9]*)*$ ]] ||
    [ ! -f "${module//./\/}.lean" ]; then
    echo "gate: unknown proof module $module" >&2
    exit 2
  fi
done
if [ "$(uname -s)" != Linux ] || [ ! -r /proc/self/status ]; then
  echo "gate: Linux /proc is required for RssAnon and VmHWM measurements" >&2
  exit 2
fi

if [ -z "$base" ] && [ "$(git rev-parse --show-toplevel 2>/dev/null)" = "$(cd .. && pwd -P)" ]; then
  if git show-ref --verify --quiet refs/remotes/origin/main; then
    base=$(git merge-base HEAD refs/remotes/origin/main) || {
      echo "gate: cannot find a merge base with origin/main. Pass --base REV." >&2
      exit 2
    }
  else
    base=HEAD
  fi
fi
if [ -n "$base" ]; then
  echo "gate: checking import impact against $base"
  python3 scripts/lean-import-impact.py -- "$base"
else
  echo "gate: import impact requires Git history; continuing with the static audit" >&2
fi

bash scripts/audit.sh --static "$@"

python3 - "$@" <<'PY'
import os
import pathlib
import subprocess
import sys
import time

root = pathlib.Path.cwd()
targets = dict.fromkeys(sys.argv[1:])
anon_limit = 512 * 1024
rss_limit = 13 * 1024**2 // 4
interval = 0.02


def descendants(pid):
    pending = [str(pid)]
    seen = set()
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        process = pathlib.Path("/proc") / current
        yield process
        try:
            for task in (process / "task").iterdir():
                pending.extend((task / "children").read_text().split())
        except OSError:
            pass  # The process or thread may have exited between samples.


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
            module = ".".join(source.with_suffix("").parts)
            if module not in targets:
                return
            fields = {}
            for line in (process / "status").read_text().splitlines():
                key, _, value = line.partition(":")
                if key in ("RssAnon", "VmHWM"):
                    fields[key] = int(value.split()[0])
            if len(fields) == 2:
                return module, fields["RssAnon"], fields["VmHWM"]
            return
    except (OSError, ValueError):
        return


# Invalidating only these traces forces fresh elaboration without deleting
# dependency artifacts. Lake handles ordering and schedules independent targets.
for module in targets:
    trace = pathlib.Path(".lake/build/lib/lean", *module.split(".")).with_suffix(".trace")
    trace.unlink(missing_ok=True)

print("gate: cold-building " + ", ".join(targets), flush=True)
start = time.monotonic()
measurements = {}
with subprocess.Popen([
    "lake", "--no-cache", "--fail-fast", "build",
    *[f"+{module}:elabArts" for module in targets],
]) as job:
    while job.poll() is None:
        now = time.monotonic()
        for process in descendants(job.pid):
            if reading := sample(process):
                module, anon, rss = reading
                first, _, peak_anon, peak_rss = measurements.get(module, (now, now, 0, 0))
                measurements[module] = (first, now, max(peak_anon, anon), max(peak_rss, rss))
        time.sleep(interval)

failed = job.returncode != 0
for module in targets:
    if module not in measurements:
        print(f"gate: no Lean process measurements for {module}", file=sys.stderr)
        failed = True
        continue
    first, last, anon, rss = measurements[module]
    elapsed = last - first + interval
    exceeded = anon > anon_limit or rss > rss_limit or elapsed > 120.0
    prefix = "OVER LIMIT " if exceeded else ""
    print(f"{prefix}{module}: {elapsed:.2f}s, "
          f"sampled peak RssAnon {anon / 1024:.1f} MiB, VmHWM {rss / 1024**2:.3f} GiB")
    failed |= exceeded
print(f"gate: Lake wall time {time.monotonic() - start:.2f}s", flush=True)
sys.exit(1 if failed else 0)
PY

bash scripts/audit.sh --built "$@"
