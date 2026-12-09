#!/usr/bin/env python3
"""Compare CLBG compute time of a beamc Wasm reactor in workerd with native beamc.

Both sides measure the same input. The native side times the whole process
with one scheduler. The workerd side times an HTTP request that instantiates
the module, initializes the VM and runs it, minus the median round trip of
an empty request. Large inputs make the fixed costs of both sides (process
start and exit, about 5 ms; instantiation, about 1-2 ms) at most 2% of the
time. Inputs are capped by the 128 MiB default Wasm memory limit.

The cross-check subtracts the time of a minimal input from the time of the
standard input on each side. It removes both fixed costs without changing
the workload size.

Usage:
  WORKERD=/path/to/workerd python3 scripts/bench-wasm-symmetric.py \\
      [--beamc target/release/beamc] [--rounds 8] [--json-out result.json]

Build the compiler and both runtimes first:
  cargo build --release -p beamc-driver -p beamrt
  cargo build --release -p beamrt --target wasm32-unknown-unknown
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLBG = ROOT / "crates/beamc-driver/tests/clbg_fixtures"

# Task, minimal input, standard input (PR reports), large input.
TASKS = [
    ("binarytrees", "1", "15", "18"),
    ("fannkuchredux", "3", "9", "10"),
    ("fasta", "1", "500000", "3500000"),
    ("mandelbrot", "8", "1000", "3000"),
    ("nbody", "0", "150000", "5000000"),
    ("pidigits", "1", "2500", "5500"),
    ("spectralnorm", "2", "600", "2000"),
]

WORKER = """
const MODULES = {%(table)s};
const enc = new TextEncoder();
function run(name, arg, capture) {
  let wasm; const chunks = []; let bytes = 0; const start = Date.now();
  ({ exports: wasm } = new WebAssembly.Instance(MODULES[name], { beamrt_host: {
    monotonic_ms: () => BigInt(Math.max(0, Date.now() - start)),
    system_time_ms: () => BigInt(Date.now()),
    write(fd, ptr, len) {
      if (fd === 1) {
        bytes += len >>> 0;
        if (capture) chunks.push(new Uint8Array(wasm.memory.buffer, ptr >>> 0, len >>> 0).slice());
      }
      return len;
    },
    port_open() { return 4; }, port_command() { return 1; }, port_closed() {},
    random_bytes(ptr, len) {
      crypto.getRandomValues(new Uint8Array(wasm.memory.buffer, ptr >>> 0, len >>> 0));
      return 0;
    },
  } }));
  const argv = [name, arg].map(s => enc.encode(s + "\\0"));
  const vec = (argv.length + 1) * 4;
  const total = argv.reduce((a, b) => a + b.length, vec);
  const ptr = wasm.beamrt_wasm_alloc(total);
  const mem = new Uint8Array(wasm.memory.buffer);
  const view = new DataView(mem.buffer);
  let at = ptr + vec;
  for (let i = 0; i < argv.length; i++) {
    view.setUint32(ptr + i * 4, at, true);
    mem.set(argv[i], at);
    at += argv[i].length;
  }
  view.setUint32(ptr + argv.length * 4, 0, true);
  if (wasm.beamrt_wasm_init_argv(wasm.beamc_program_desc.value, argv.length, ptr) !== 0) {
    throw new Error("init failed");
  }
  wasm.beamrt_wasm_free(ptr, total);
  let status;
  for (;;) {
    status = wasm.beamrt_wasm_step(BigInt(Date.now() - start), 4000n);
    if (status === -1n) throw new Error("step failed");
    if (Number(status & 255n) !== 0) break;
  }
  const code = Number(status & 255n) === 3 ? wasm.beamrt_wasm_exit_code() : -1;
  if (!capture) return Response.json({ bytes, code });
  const out = new Uint8Array(bytes);
  let offset = 0;
  for (const chunk of chunks) { out.set(chunk, offset); offset += chunk.length; }
  return new Response(out, { headers: { "x-exit-code": String(code) } });
}
export default {
  async fetch(request) {
    const url = new URL(request.url);
    if (url.pathname === "/noop") return new Response("ok");
    const p = url.searchParams;
    return run(p.get("t"), p.get("a"), p.get("c") === "1");
  },
};
"""


def beams(task):
    otp = ["lists", "io_lib", "io_lib_format", "io_real"]
    if task == "fannkuchredux":
        otp += ["io_lib_pretty", "epp"]
    paths = [CLBG / f"{task}.beam", *(CLBG / f"otp29/{m}.beam" for m in otp)]
    if task == "binarytrees":
        paths.append(CLBG / "shim/rpc.beam")
    return paths


def compile_tasks(beamc, out, tasks):
    target = ROOT / "target"
    for task, *_ in tasks:
        for name, extra in ((task, []),
                            (f"{task}.wasm", ["--target", "wasm32-unknown-unknown"])):
            runtime = target / ("wasm32-unknown-unknown/release" if extra else "release")
            subprocess.run([beamc, *extra, "--emit", "exe", "--entry", f"{task}:main/1",
                            "--runtime", runtime / "libbeamrt.a", "-o", out / name,
                            *beams(task)], check=True, stdout=subprocess.DEVNULL)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--beamc", type=Path, default=ROOT / "target/release/beamc")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--task", action="append", help="limit to these tasks")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    workerd = os.environ.get("WORKERD") or shutil.which("workerd")
    if not workerd:
        parser.error("set WORKERD to a workerd binary")
    tasks = [t for t in TASKS if not args.task or t[0] in args.task]

    with tempfile.TemporaryDirectory(prefix="beamc-symmetric-") as temp:
        out = Path(temp)
        compile_tasks(args.beamc, out, tasks)
        table = ", ".join(f'"{t}": m{i}' for i, (t, *_) in enumerate(tasks))
        imports = "".join(f'import m{i} from "./{t}.wasm";\n' for i, (t, *_) in enumerate(tasks))
        (out / "worker.mjs").write_text(imports + WORKER % {"table": table})
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        modules = ",\n".join(f'    (name = "{t}.wasm", wasm = embed "{t}.wasm")' for t, *_ in tasks)
        (out / "config.capnp").write_text(f"""using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [ (name = "main", worker = .bench) ],
  sockets = [ (name = "http", address = "127.0.0.1:{port}", http = (), service = "main") ]
);
const bench :Workerd.Worker = (
  modules = [
    (name = "worker.mjs", esModule = embed "worker.mjs"),
{modules}
  ],
  compatibilityDate = "2026-06-01",
);
""")
        proc = subprocess.Popen([workerd, "serve", out / "config.capnp"], cwd=out,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            report = measure(f"http://127.0.0.1:{port}", out, tasks, args.rounds)
        finally:
            # workerd drains on SIGTERM and can keep running.
            proc.kill()
            proc.wait()
    print_report(report)
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=1))


def measure(base, out, tasks, rounds):
    def http(path):
        start = time.perf_counter()
        with urllib.request.urlopen(base + path, timeout=600) as response:
            body = response.read()
        return body, (time.perf_counter() - start) * 1000

    env = {**os.environ, "BEAMRT_SCHEDULERS": "1"}

    def native(task, arg, capture=False):
        start = time.perf_counter()
        child = subprocess.run([out / task, arg], stdin=subprocess.DEVNULL, env=env, check=True,
                               stdout=subprocess.PIPE if capture else subprocess.DEVNULL)
        return child.stdout, (time.perf_counter() - start) * 1000

    deadline = time.monotonic() + 60
    while True:
        try:
            if http("/noop")[0] == b"ok":
                break
        except OSError:
            if time.monotonic() > deadline:
                raise
            time.sleep(0.05)
    noop = statistics.median(http("/noop")[1] for _ in range(30))

    # The first requests also tier the module up. Check the output while warming.
    checks = {}
    for task, _, standard, large in tasks:
        for arg in (standard, large):
            expected, _ = native(task, arg, capture=True)
            actual, _ = http(f"/run?t={task}&a={arg}&c=1")
            if actual != expected:
                sys.exit(f"{task}({arg}): Wasm stdout {len(actual)} B != native {len(expected)} B")
            checks[f"{task}({arg})"] = hashlib.sha256(expected).hexdigest()

    samples = {}
    loads = []
    for round_ in range(rounds):
        for task, minimal, standard, large in tasks:
            for size, arg in (("large", large), ("standard", standard), ("minimal", minimal)):
                sides = [("native", lambda: native(task, arg)[1]),
                         ("wasm", lambda: http(f"/run?t={task}&a={arg}")[1] - noop)]
                for side, run in sides[::-1] if round_ % 2 else sides:
                    samples.setdefault(f"{task}/{size}/{side}", []).append(run())
            loads.append(os.getloadavg()[0])

    rows = []
    for task, minimal, standard, large in tasks:
        m = {key.split("/", 1)[1]: statistics.median(values)
             for key, values in samples.items() if key.startswith(task + "/")}
        rows.append({
            "task": task, "large": large, "standard": standard, "minimal": minimal,
            "native_ms": m["large/native"], "wasm_ms": m["large/wasm"],
            "ratio": m["large/wasm"] / m["large/native"],
            "cross_check": (m["standard/wasm"] - m["minimal/wasm"])
            / (m["standard/native"] - m["minimal/native"]),
            "unadjusted_standard": m["standard/wasm"] / m["standard/native"],
            "native_minimal_ms": m["minimal/native"], "wasm_minimal_ms": m["minimal/wasm"],
        })
    return {"noop_ms": noop, "load": [min(loads), max(loads)], "rows": rows,
            "stdout_sha256": checks, "samples": samples}


def print_report(report):
    load = report["load"]
    print(f"empty request {report['noop_ms']:.2f} ms, load average {load[0]:.1f}-{load[1]:.1f}")
    print("| task | input | native ms | workerd ms | ratio | cross-check | standard input, "
          "unadjusted |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for row in report["rows"]:
        print(f"| {row['task']} | {row['large']} | {row['native_ms']:.1f} | "
              f"{row['wasm_ms']:.1f} | {row['ratio']:.3f}x | {row['cross_check']:.3f}x | "
              f"{row['unadjusted_standard']:.3f}x |")
    for key in ("ratio", "cross_check", "unadjusted_standard"):
        mean = statistics.geometric_mean(row[key] for row in report["rows"])
        print(f"geometric mean {key}: {mean:.3f}x")


if __name__ == "__main__":
    main()
