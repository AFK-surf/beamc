#!/usr/bin/env bash
set -euo pipefail
# Guard a benchmark command with an exclusive lock + /proc/stat low-CPU check.
# Env: MAX_BUSY (default 30), STABLE_CHECKS (default 2), POLL_SECS (default 5),
#      PIN_CPUS (optional: "0,1,2,3" or "auto:N" to pick N quietest cores and check ONLY their busy%),
#      WARMUP_FILES (optional: space-separated binary/data paths to pre-read into page cache before quiet-CPU check),
#      NOTIFY_ON_DONE (default 0; 1 => call stillfail-job notify on completion/abort).
# Usage: tools/bench-run-locked.sh <TAG> <MAX_WAIT_SECS> -- <CMD...>
TAG="${1:?usage: bench-run-locked.sh <TAG> <MAX_WAIT_SECS> -- <CMD...>}"
MAX_WAIT="${2:?usage: bench-run-locked.sh <TAG> <MAX_WAIT_SECS> -- <CMD...>}"
shift 2
[ "${1:-}" = "--" ] && shift
MAX_BUSY="${MAX_BUSY:-30}"
STABLE_CHECKS="${STABLE_CHECKS:-2}"
POLL_SECS="${POLL_SECS:-5}"
FAIL_FAST_STRIKES="${FAIL_FAST_STRIKES:-3}"
PIN_CPUS="${PIN_CPUS:-}"
WARMUP_FILES="${WARMUP_FILES:-}"
NOTIFY_ON_DONE="${NOTIFY_ON_DONE:-0}"
LOCK="/tmp/beamc-bench.lock"
SELECTED_CPUS=""

if [ -n "$WARMUP_FILES" ]; then
  for _wf in $WARMUP_FILES; do
    [ -f "$_wf" ] && cat "$_wf" >/dev/null 2>&1 || true
  done
fi

notify() {
  if [ "$NOTIFY_ON_DONE" = "1" ] && command -v stillfail-job >/dev/null 2>&1; then
    stillfail-job notify "$1" || true
  fi
}

measure_busy_and_pick() {
  python3 - "$PIN_CPUS" "${OUTSIDE_MAX_BUSY:-100}" <<'PY'
import glob, os, sys, time
spec = sys.argv[1].strip()
outside_cap = int(sys.argv[2])
def read_stat():
    res = {}
    with open("/proc/stat") as f:
        for line in f:
            if line.startswith("cpu"):
                p = line.split()
                vals = [int(x) for x in p[1:9]]
                idle = vals[3] + vals[4]
                tot = sum(vals)
                res[p[0]] = (tot, idle)
    return res
def parse_cpulist(txt):
    ids = []
    for part in txt.strip().split(","):
        if "-" in part:
            a, b = part.split("-", 1)
            ids.extend(range(int(a), int(b) + 1))
        elif part:
            ids.append(int(part))
    return ids
def sibling_groups(all_cpus):
    groups = {}
    for c in all_cpus:
        p = f"/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list"
        if os.path.exists(p):
            sibs = tuple(sorted(parse_cpulist(open(p).read())))
        else:
            sibs = (c,)
        groups.setdefault(sibs, sibs)
    return list(groups.values())
s1 = read_stat()
time.sleep(2.0)
s2 = read_stat()
def busy_pct(k):
    t1, i1 = s1[k]; t2, i2 = s2[k]
    dt = t2 - t1; di = i2 - i1
    return 100 if dt <= 0 else int((dt - di) * 100 / dt)
all_cpus = sorted(int(k[3:]) for k in s1 if k != "cpu" and k[3:].isdigit())
if not spec:
    print(f"{busy_pct('cpu')} ")
elif spec.startswith("auto:"):
    n = int(spec.split(":", 1)[1])
    # Enforce 1 logical CPU per distinct physical core (no SMT sibling collisions!).
    phys = []
    for sibs in sibling_groups(all_cpus):
        present = [c for c in sibs if f"cpu{c}" in s1]
        if not present:
            continue
        sib_max = max(busy_pct(f"cpu{c}") for c in present)
        best_c = min(present, key=lambda c: (busy_pct(f"cpu{c}"), c))
        phys.append((sib_max, busy_pct(f"cpu{best_c}"), best_c))
    phys.sort()
    if len(phys) < n:
        print("100 ")
        sys.exit(0)
    chosen = phys[:n]
    chosen_set = {c for _, _, c in chosen}
    if n < len(phys):
        max_b = max(sb for sb, _, _ in chosen)
    else:
        # Full-host physical-core pinning (e.g. auto:8 on 8-core/16-SMT hosts):
        # a single station daemon thread on one SMT sibling must not false-abort
        # a 6%-busy host; gate on both aggregate host CPU and selected-core mean.
        sel_agg = int(sum(busy_pct(f"cpu{c}") for c in chosen_set) / len(chosen_set))
        max_b = max(busy_pct("cpu"), sel_agg)
    outside = [c for c in all_cpus if c not in chosen_set]
    if outside and outside_cap < 100:
        out_agg = int(sum(busy_pct(f"cpu{c}") for c in outside) / len(outside))
        if out_agg > outside_cap:
            max_b = max(max_b, out_agg)
    cpus = ",".join(str(c) for _, _, c in sorted(chosen, key=lambda x: x[2]))
    print(f"{max_b} {cpus}")
else:
    ids = parse_cpulist(spec)
    max_b = max(busy_pct(f"cpu{c}") for c in ids if f"cpu{c}" in s1) if ids else 100
    print(f"{max_b} {spec}")
PY
}

cpu_busy_pct() {
  read -r BUSY_OUT SELECTED_CPUS < <(measure_busy_and_pick)
  echo "$BUSY_OUT"
}

START=$(date +%s)
while true; do
  # Wait for quiet CPU *outside* the exclusive lock so sleeping jobs never starve other benchmarkers.
  CLEAN=0
  BUSY_STRIKES=0
  while true; do
    read -r BUSY SELECTED_CPUS < <(measure_busy_and_pick)
    LOAD1=$(awk '{print $1}' /proc/loadavg)
    if [ "$BUSY" -le "$MAX_BUSY" ]; then
      CLEAN=$((CLEAN + 1))
      BUSY_STRIKES=0
      [ "$CLEAN" -ge "$STABLE_CHECKS" ] && break
    else
      CLEAN=0
      BUSY_STRIKES=$((BUSY_STRIKES + 1))
      if [ "$FAIL_FAST_STRIKES" -gt 0 ] && [ "$BUSY_STRIKES" -ge "$FAIL_FAST_STRIKES" ]; then
        MSG="NOISY_HOST_FAST_ABORT: $TAG cpu_busy=${BUSY}% (cap<=${MAX_BUSY}%) strikes=${BUSY_STRIKES} pin_cpus=${SELECTED_CPUS:-all} load1=${LOAD1}"
        echo "$MSG"
        notify "$MSG"
        exit 3
      fi
    fi
    NOW=$(date +%s)
    if [ $((NOW - START)) -ge "$MAX_WAIT" ]; then
      MSG="NOISY_HOST: $TAG cpu_busy=${BUSY}% (cap<=${MAX_BUSY}%) pin_cpus=${SELECTED_CPUS:-all} load1=${LOAD1} after ${MAX_WAIT}s"
      echo "$MSG"
      notify "$MSG"
      exit 3
    fi
    sleep "$POLL_SECS"
  done

  REMAIN=$((MAX_WAIT - ($(date +%s) - START)))
  [ "$REMAIN" -lt 1 ] && REMAIN=1
  exec 9>"$LOCK"
  if ! flock -w "$REMAIN" 9; then
    MSG="BUSY: $TAG could not acquire $LOCK within ${MAX_WAIT}s"
    echo "$MSG"
    notify "$MSG"
    exit 2
  fi
  # Re-verify CPU is still quiet immediately after acquiring lock; if not, release lock and retry.
  read -r BUSY SELECTED_CPUS < <(measure_busy_and_pick)
  LOAD1=$(awk '{print $1}' /proc/loadavg)
  if [ "$BUSY" -le "$MAX_BUSY" ]; then
    truncate -s 0 "$LOCK" 2>/dev/null || true
    printf '%s pid=%d utc=%s\n' "$TAG" "$$" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" >&9
    break
  fi
  exec 9>&-
  if [ $(( $(date +%s) - START )) -ge "$MAX_WAIT" ]; then
    MSG="NOISY_HOST: $TAG cpu_busy=${BUSY}% (cap<=${MAX_BUSY}%) pin_cpus=${SELECTED_CPUS:-all} load1=${LOAD1} after lock"
    echo "$MSG"
    notify "$MSG"
    exit 3
  fi
  sleep "$POLL_SECS"
done

echo "QUIET_HOST_OK tag=$TAG cpu_busy=${BUSY}% cap<=${MAX_BUSY}% pin_cpus=${SELECTED_CPUS:-all} stable=${STABLE_CHECKS} load1=${LOAD1} utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
# Warn on orphaned bench/burner processes (ppid==1) so leaked burners never silently poison results.
ORPHANS=$(ps -eo pid,ppid,comm,args --no-headers | awk '$2==1 && $0 ~ /(burn_cpu|bench_pubsub|bench_kv|bench_raft|bench_gateway)/ {print $1 ":" $3}' | tr '\n' ' ')
if [ -n "$ORPHANS" ]; then
  echo "WARN_ORPHAN_BENCH tag=$TAG orphans=[${ORPHANS% }]" >&2
fi
RUN_CMD=("$@")
if [ -n "$SELECTED_CPUS" ] && command -v taskset >/dev/null 2>&1; then
  RUN_CMD=(taskset -c "$SELECTED_CPUS" "$@")
fi
CHILD_PID=""
cleanup_pgroup() {
  if [ -n "$CHILD_PID" ]; then
    kill -TERM -- "-$CHILD_PID" 2>/dev/null || kill -TERM "$CHILD_PID" 2>/dev/null || true
    sleep 0.2
    kill -KILL -- "-$CHILD_PID" 2>/dev/null || kill -KILL "$CHILD_PID" 2>/dev/null || true
  fi
}
trap cleanup_pgroup EXIT INT TERM
set +e
if command -v setsid >/dev/null 2>&1; then
  setsid "${RUN_CMD[@]}" &
else
  "${RUN_CMD[@]}" &
fi
CHILD_PID=$!
wait "$CHILD_PID"
RC=$?
CHILD_PID=""
set -e
if [ "$NOTIFY_ON_DONE" = "1" ]; then
  notify "BENCH_DONE tag=$TAG rc=$RC cpu_busy_start=${BUSY}% pin_cpus=${SELECTED_CPUS:-all} utc=$(date -u +%Y-%m-%dT%H:%M:%SZ)"
fi
exit "$RC"
