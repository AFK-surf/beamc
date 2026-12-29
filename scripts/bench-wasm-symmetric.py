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

Every run must exit with status 0 on both sides, and the Wasm output must
equal the native output. Any failed step stops the script with a non-zero
status and prints workerd's log. Before measuring, the script checks that it
notices a guest that exits with an error. The report records where the
numbers come from: the commit, the compiler, runtime and input hashes, the
reactor and executable hashes, the machine and the load. The script refuses
to run when a compiler or runtime archive is older than the sources it is
built from.

Usage:
  WORKERD=/path/to/workerd python3 scripts/bench-wasm-symmetric.py \\
      [--beamc target/release/beamc] [--rounds 8] [--json-out result.json]

Build the compiler and both runtimes first:
  cargo build --release -p beamc-driver
  cargo build --profile runtime -p beamrt-static
  cargo build --profile runtime -p beamrt-static --target wasm32-unknown-unknown
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import socket
import statistics
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The native side runs one scheduler, like the single-threaded Wasm reactor.
SCHEDULERS = "1"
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
    // No network: every socket import answers EPROTONOSUPPORT.
    ...Object.fromEntries(WebAssembly.Module.imports(MODULES[name])
      .filter(({ name }) => name.startsWith("socket_")).map(({ name }) => [name, () => -66])),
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


def runtimes():
    target = ROOT / "target"
    return {"native": target / "runtime/libbeamrt.a",
            "wasm": target / "wasm32-unknown-unknown/runtime/libbeamrt.a"}


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# Workspace files that change every build: the Cargo profiles, the locked
# dependencies and the compiler flags. The toolchain is not a file here (no
# rust-toolchain file); `rustc --version` goes into the report instead, as the
# toolchain on PATH when the benchmark runs, which need not be the one that built
# the compiler. The only environment variable a build script reads, BEAMC_VERSION,
# changes the version string; the report records `beamc --version`.
WORKSPACE_INPUTS = ("Cargo.toml", "Cargo.lock", ".cargo/config.toml", ".cargo/config",
                    "rust-toolchain", "rust-toolchain.toml")


def crate_closure(crate):
    """The crate and the workspace crates it is built with: `path` dependencies outside
    `[dev-dependencies]`."""
    seen, todo = set(), [crate]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        section = ""
        manifest = ROOT / "crates" / name / "Cargo.toml"
        for line in manifest.read_text().splitlines():
            if line.startswith("["):
                section = line.strip()
            elif "dev-dependencies" not in section:
                # A dependency inherited from the workspace names its path in the
                # workspace manifest, which this scan does not follow.
                if "dependencies" in section and re.search(r"workspace\s*=\s*true", line):
                    sys.exit(f"{manifest}: workspace-inherited dependency `{line.strip()}`: "
                             "teach crate_closure to resolve [workspace.dependencies]")
                todo += re.findall(r'path\s*=\s*"\.\./([^"/]+)"', line)
    return sorted(seen)


def newest_source(crates):
    """The latest modification time of the crates' sources and manifests and of the
    workspace's build inputs."""
    paths = [ROOT / name for name in WORKSPACE_INPUTS]
    for crate in crates:
        root = ROOT / "crates" / crate
        paths += [root / "Cargo.toml", root / "build.rs", *(root / "src").rglob("*")]
    return max(path.stat().st_mtime for path in paths if path.is_file())


def check_build(beamc):
    """Refuse a compiler or runtime archive older than what it is built from."""
    builds = [(beamc, crate_closure("beamc-driver"))]
    builds += [(archive, crate_closure("beamrt-static")) for archive in runtimes().values()]
    for path, crates in builds:
        if not Path(path).is_file():
            sys.exit(f"missing {path}: build it first")
        if Path(path).stat().st_mtime < newest_source(crates):
            sys.exit(f"{path} is older than the sources of {', '.join(crates)} or the "
                     f"workspace's build files: rebuild it")


def provenance(beamc, tasks, rounds):
    commit = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], check=True,
                            capture_output=True, text=True).stdout.strip()
    # Untracked files do not mark the commit dirty: a new source file is not built
    # until a tracked file (`mod`, a manifest) names it.
    dirty = subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--untracked-files=no"],
                           check=True, capture_output=True, text=True).stdout.strip()
    rustc = subprocess.run(["rustc", "--version"], check=True, capture_output=True,
                           text=True).stdout.strip()
    inputs = sorted({path for task, *_ in tasks for path in beams(task)})
    return {
        "commit": commit + ("-dirty" if dirty else ""),
        "beamc": {"path": str(beamc), "sha256": sha256(beamc)},
        "runtimes": {name: sha256(path) for name, path in runtimes().items()},
        "inputs": {str(path.relative_to(ROOT)): sha256(path) for path in inputs},
        "rustc": rustc,
        "beamc_version": subprocess.run([beamc, "--version"], check=True, capture_output=True,
                                        text=True).stdout.strip(),
        "BEAMRT_SCHEDULERS": SCHEDULERS,
        "rounds": rounds,
        "machine": {"platform": platform.platform(), "processor": cpu_name(),
                    "cpus": os.cpu_count()},
    }


def cpu_name():
    try:
        if sys.platform == "darwin":
            return subprocess.run(["sysctl", "-n", "machdep.cpu.brand_string"], check=True,
                                  capture_output=True, text=True).stdout.strip()
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                return line.split(":", 1)[1].strip()
    except (OSError, subprocess.CalledProcessError):
        pass
    return platform.processor()


def compile_tasks(beamc, out, tasks):
    artifacts = {}
    for task, *_ in tasks:
        for name, extra in ((task, []),
                            (f"{task}.wasm", ["--target", "wasm32-unknown-unknown"])):
            runtime = runtimes()["wasm" if extra else "native"]
            subprocess.run([beamc, *extra, "--emit", "exe", "--entry", f"{task}:main/1",
                            "--runtime", runtime, "-o", out / name,
                            *beams(task)], check=True, stdout=subprocess.DEVNULL)
            artifacts[name] = sha256(out / name)
    return artifacts


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--beamc", default=ROOT / "target/release/beamc",
                        help="compiler: a path, or a name looked up in PATH")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--task", action="append", choices=[t[0] for t in TASKS],
                        help="limit to these tasks")
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    workerd = os.environ.get("WORKERD") or shutil.which("workerd")
    if not workerd:
        parser.error("set WORKERD to a workerd binary")
    beamc = shutil.which(args.beamc) or args.beamc
    if not Path(beamc).resolve().is_relative_to((ROOT / "target").resolve()):
        print(f"warning: {beamc} is not built from this tree: the staleness check and the "
              "recorded commit describe this tree, not that compiler", file=sys.stderr)
    tasks = [t for t in TASKS if not args.task or t[0] in args.task]
    check_build(beamc)
    origin = provenance(beamc, tasks, args.rounds)
    origin["workerd"] = subprocess.run([workerd, "--version"], check=True, capture_output=True,
                                       text=True).stdout.strip()

    with tempfile.TemporaryDirectory(prefix="beamc-symmetric-") as temp:
        out = Path(temp)
        origin["artifacts"] = compile_tasks(beamc, out, tasks)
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
        log = out / "workerd.log"
        with open(log, "wb") as sink:
            proc = subprocess.Popen([workerd, "serve", out / "config.capnp"], cwd=out,
                                    stdout=sink, stderr=subprocess.STDOUT)
        try:
            report = measure(f"http://127.0.0.1:{port}", out, tasks, args.rounds)
        except BaseException:
            sys.stderr.write(f"workerd log:\n{log.read_text(errors='replace')}")
            raise
        finally:
            # workerd drains on SIGTERM and can keep running.
            proc.kill()
            proc.wait()
    report["provenance"] = origin
    print_report(report)
    if args.json_out:
        args.json_out.write_text(json.dumps(report, indent=1))


class RunFailed(SystemExit):
    """A guest that did not exit with status 0."""

    def __init__(self, message, status):
        super().__init__(message)
        self.status = status


def measure(base, out, tasks, rounds):
    def http(path):
        start = time.perf_counter()
        try:
            with urllib.request.urlopen(base + path, timeout=600) as response:
                body = response.read()
                headers = response.headers
        except urllib.error.HTTPError as error:
            raise SystemExit(f"{path}: HTTP {error.code}: {error.read().decode(errors='replace')}")
        return body, headers, (time.perf_counter() - start) * 1000

    def wasm(task, arg, capture=False):
        """Runs the reactor; fails unless the guest exits with status 0."""
        body, headers, elapsed = http(f"/run?t={task}&a={arg}" + ("&c=1" if capture else ""))
        code = int(headers["x-exit-code"]) if capture else json.loads(body)["code"]
        if code != 0:
            raise RunFailed(f"{task}({arg}): Wasm exit status {code}", code)
        return body, elapsed

    env = {**os.environ, "BEAMRT_SCHEDULERS": SCHEDULERS}

    def native(task, arg, capture=False, quiet=False):
        start = time.perf_counter()
        child = subprocess.run([out / task, arg], stdin=subprocess.DEVNULL, env=env,
                               stdout=subprocess.PIPE if capture else subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL if quiet else None)
        elapsed = (time.perf_counter() - start) * 1000
        if child.returncode != 0:
            raise RunFailed(f"{task}({arg}): native exit status {child.returncode}",
                            child.returncode)
        return child.stdout, elapsed

    deadline = time.monotonic() + 60
    while True:
        try:
            if http("/noop")[0] == b"ok":
                break
        except OSError:
            if time.monotonic() > deadline:
                raise
            time.sleep(0.05)
    noop = statistics.median(http("/noop")[2] for _ in range(30))

    # A guest that fails must stop the script by its exit status, on each path that
    # reads one. list_to_integer/1 of "x" raises.
    task = tasks[0][0]
    checks = (("native", lambda: native(task, "x", capture=True, quiet=True)),
              ("Wasm, checked run", lambda: wasm(task, "x", capture=True)),
              ("Wasm, timed run", lambda: wasm(task, "x")))
    for side, run in checks:
        try:
            run()
        except RunFailed as failure:
            if failure.status != 0:
                continue
        raise SystemExit(f"self-check: the exit status of a failing {side} was not detected")

    # The first requests also tier the module up. Check the output while warming.
    checks = {}
    for task, _, standard, large in tasks:
        for arg in (standard, large):
            expected, _ = native(task, arg, capture=True)
            actual, _ = wasm(task, arg, capture=True)
            if actual != expected:
                sys.exit(f"{task}({arg}): Wasm stdout {len(actual)} B != native {len(expected)} B")
            checks[f"{task}({arg})"] = hashlib.sha256(expected).hexdigest()

    samples = {}
    loads = []
    for round_ in range(rounds):
        for task, minimal, standard, large in tasks:
            for size, arg in (("large", large), ("standard", standard), ("minimal", minimal)):
                sides = [("native", lambda: native(task, arg)[1]),
                         ("wasm", lambda: wasm(task, arg)[1] - noop)]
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
    origin = report["provenance"]
    print(f"commit {origin['commit']}, beamc {origin['beamc']['sha256'][:16]}, {origin['rustc']}, "
          f"{origin['workerd']}, {origin['machine']['processor']} ({origin['machine']['cpus']} CPUs), "
          f"{origin['rounds']} rounds")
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
