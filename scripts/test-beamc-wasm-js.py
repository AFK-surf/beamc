#!/usr/bin/env python3
"""Check the @beamc/wasm JavaScript host package (js/beamc-wasm) on every runtime it supports.

1. Builds the package with tsc and checks its import hygiene: the core, protocol, rpc and web
   entries import no platform module and bundle with esbuild for the browser; node:* appears
   only in the node and bun entries and cloudflare:* only in the workers entry.
2. Checks the golden frame vectors (js/beamc-wasm/test/vectors.json) in native Erlang.
3. Links the conformance guest (js/beamc-wasm/test/erlang/js_host_suite.erl) with
   beamc_wasm_frame and beamc_wasm_rpc for wasm32-unknown-unknown and runs
   js/beamc-wasm/test/suite.mjs on each runtime given: Node (--node, repeatable), Bun (--bun),
   workerd as a stateless Worker and a Durable Object (--workerd), and browsers through
   Playwright (--browser NAME=PLAYWRIGHT_CORE_DIR, on the main thread and in a Worker).
   With --jobs N, up to N of these runtimes run at once (a batched browser container counts as
   one slot, and runs its browsers side by side with --parallel during non-timing phases); each
   one's output is printed, in the order above, when all are done. The suite's timing case
   (LATENCY_CASE, a p90 bound) never shares the machine: it is skipped in that round and then
   run alone on each runtime in turn (with browsers run one after another).
4. Runs the ingress app over real HTTP (test/run-e2e.mjs) on Node, Bun and workerd, sampling
   the server's RSS (and on Node and Bun its live memory) during 700 MB of uploads and of
   downloads. One server at a time, with nothing else running.
5. Runs examples/wasm-workers on Node and, with workerd, as a Durable Object (overlapped with
   the shared runtime suites when --jobs > 1).

A runtime that is not available is skipped with a message, unless --require names it
(node22, node24, bun, workerd, chromium, webkit, firefox). This script never installs
browsers. The ws and tcp cases talk to peers the harnesses start (test/servers.mjs, with a
test CA made by openssl). Requires OTP 29 erlc, openssl, both Rust Wasm targets, clang with
the wasm32 target ($WASM_CLANG), npm and npx (esbuild).
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "js/beamc-wasm"
EXAMPLE = ROOT / "examples/wasm-workers"
ESBUILD = ["npx", "--yes", "esbuild@0.28.2"]
# Above the guest's peak with room for the memory.grow case; below the Workers 128 MB isolate.
MAX_MEMORY = 96 << 20
PLATFORM_FILES = {
    # Each entry may import only the platform modules named here.
    "platform/node.ts": ("node",),
    "platform/bun.ts": ("node",),
    "platform/workers.ts": ("cloudflare",),
    "platform/node-tcp.ts": ("node",),
}
# Platform modules shared by entries, and the entries that may import them.
PLATFORM_SHARED = {"platform/node-tcp": ("platform/node", "platform/bun")}
BROWSER_ENTRIES = ["index", "protocol", "rpc", "net/index", "platform/web", "platform/workers"]
# The suite case with a wall-clock bound (p90 round trip under CPU load): never run beside
# another runtime.
LATENCY_CASE = "soft real-time latency under CPU load"


def run(command, timeout=600, stream=False, check=True, **kwargs):
    """Runs a command. With stream, its stderr (the suite's progress) goes straight to ours.
    Without check, a failure is the caller's to report."""
    kwargs.setdefault("cwd", ROOT)
    out = subprocess.run([str(c) for c in command], timeout=timeout, stdin=subprocess.DEVNULL,
                         stdout=subprocess.PIPE, stderr=None if stream else subprocess.PIPE, **kwargs)
    if check and out.returncode != 0:
        raise SystemExit(f"{' '.join(map(str, command))[:400]} exited {out.returncode}\n"
                         f"{out.stdout.decode(errors='replace')[-3000:]}\n"
                         f"{(out.stderr or b'').decode(errors='replace')[-6000:]}")
    return out


def import_hygiene(scratch, esbuild=ESBUILD):
    """No cross-platform import in the package source or its build output."""
    pattern = re.compile(r"""(?:from\s+|import\s*\(\s*|import\s+|require\s*\(\s*)['"]([a-z]+):""")
    checked = 0
    for root, suffix in ((PACKAGE / "src", ".ts"), (PACKAGE / "dist", ".js")):
        for path in sorted(root.rglob(f"*{suffix}")):
            relative = path.relative_to(root).as_posix()
            key = relative[: -len(suffix)] + ".ts"
            allowed = PLATFORM_FILES.get(key, ())
            schemes = set(pattern.findall(path.read_text()))
            if not schemes <= set(allowed):
                raise SystemExit(f"{path.relative_to(ROOT)} imports {sorted(schemes - set(allowed))}: modules")
            # The core never reaches into a platform entry, and entries stay independent.
            for target in re.findall(r"""from\s+['"](\.[^'"]+)['"]""", path.read_text()):
                resolved = (path.parent / target).resolve().relative_to(root.resolve()).as_posix()
                importer = relative[: -len(suffix)]
                if importer in PLATFORM_SHARED.get(resolved[:-3], ()):
                    continue
                if resolved.startswith("platform/") and resolved[:-3] != importer:
                    raise SystemExit(f"{path.relative_to(ROOT)} imports the platform entry {target}")
            checked += 1

    def bundle_entry(entry):
        # cloudflare:workers is the Workers runtime's own module: external, never bundled.
        run([*esbuild, PACKAGE / f"dist/{entry}.js", "--bundle", "--format=esm", "--platform=browser",
             "--external:cloudflare:*", "--log-level=warning", f"--outfile={scratch / 'bundle' / (entry + '.js')}"])

    with ThreadPoolExecutor(max_workers=len(BROWSER_ENTRIES)) as pool:
        for future in [pool.submit(bundle_entry, entry) for entry in BROWSER_ENTRIES]:
            future.result()
    print(f"ok import hygiene: {checked} source and build files; {', '.join(BROWSER_ENTRIES)} "
          "bundle for the browser without platform modules")


def prepare_package(scratch, esbuild):
    run(["npm", "ci", "--no-audit", "--no-fund"], cwd=PACKAGE)
    run(["npm", "run", "build"], cwd=PACKAGE)
    import_hygiene(scratch, esbuild)


def build_guest(scratch, host, target_dir, erlc, env, cas_dir):
    guest = scratch / "guest"
    guest.mkdir()
    run(["node", PACKAGE / "test/gen-vectors-erl.mjs", guest])
    sources = sorted((PACKAGE / "erlang/src").glob("*.erl")) + sorted((PACKAGE / "test/erlang").glob("*.erl"))
    run([erlc, "+deterministic", "-Wall", "-o", guest, *sources, guest / "beamc_wasm_vectors_data.erl"])
    erl = Path(erlc).with_name("erl") if os.path.sep in str(erlc) else "erl"
    # The last line: some installations print runtime warnings on stdout first.
    stdlib = Path(run([erl, "-noshell", "-eval", 'io:format("~n~s~n", [code:lib_dir(stdlib)]), halt().'])
                  .stdout.decode().strip().splitlines()[-1]) / "ebin"
    out = run([erl, "-noshell", "-pa", guest, "-s", "beamc_wasm_vectors", "main", PACKAGE / "test/vectors.json"])
    print(out.stdout.decode().strip())
    # The trap scenario's static NIF (no libc: keep Clang's own target headers).
    trap_nif = guest / "js_host_trap.o"
    run([os.environ.get("WASM_CLANG", "clang"), "--target=wasm32-unknown-unknown", "-nostdlibinc", "-O2",
         "-Wall", "-Wextra", "-Werror", "-DSTATIC_ERLANG_NIF", "-I", ROOT / "crates/beamrt/include", "-c",
         PACKAGE / "test/erlang/js_host_trap.c", "-o", trap_nif])
    wasm = scratch / "suite.wasm"
    run([host / "beamc", "--target", "wasm32-unknown-unknown", "--link-extra", trap_nif, "--emit", "exe",
         "--entry", "js_host_suite:main/0",
         "--runtime", target_dir / "wasm32-unknown-unknown/runtime/libbeamrt.a", "--cache-dir", cas_dir,
         "-o", wasm, *sorted(guest.glob("*.beam")), stdlib / "lists.beam", stdlib / "maps.beam"],
        env={**env, "BEAMC_WASM_MAX_MEMORY": str(MAX_MEMORY)})
    return wasm


class Suite:
    """One runtime's suite: its commands' progress (stderr) and result lines, kept to print
    in a fixed order when the runtimes run at once."""

    def __init__(self, name):
        self.name = name
        self.log = []

    def run(self, command, **kwargs):
        out = run(command, check=False, **kwargs)
        self.log.append((out.stderr or b"").decode(errors="replace"))
        if out.returncode != 0:
            raise SystemExit(f"{' '.join(map(str, command))[:400]} exited {out.returncode}\n"
                             f"{out.stdout.decode(errors='replace')[-3000:]}")
        return out

    def say(self, line):
        self.log.append(line + "\n")


def run_suites(suites, jobs, selection):
    """Runs each (name, function) with up to `jobs` at once, each given `selection` (the
    suite's --only/--skip arguments). Prints every suite's log in the given order and returns
    the names of those that passed and of those that failed."""
    passed, failed = [], []
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        running = [(Suite(name), function) for name, function in suites]
        futures = [pool.submit(function, suite, selection) for suite, function in running]
        for (suite, _), future in zip(running, futures):
            try:
                future.result()
                ok = True
            except BaseException as error:  # SystemExit from Suite.run, a timeout, ...
                suite.say(f"not ok {suite.name}: {error}")
                ok = False
            sys.stdout.write("".join(suite.log))
            sys.stdout.flush()
            (passed if ok else failed).append(suite.name)
    return passed, failed


def node_major(node):
    return int(run([node, "--version"]).stdout.decode().strip().lstrip("v").split(".")[0])


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


def example_on_workerd(scratch, workerd, esbuild=ESBUILD, suite=None):
    """The Durable Object example, bundled as Wrangler would, answers a POST."""
    exec_run = suite.run if suite is not None else run
    say = suite.say if suite is not None else print
    work = scratch / "example-workerd"
    work.mkdir()
    exec_run([*esbuild, EXAMPLE / "worker.mjs", "--bundle", "--format=esm", "--platform=browser",
              "--conditions=workerd,worker", "--external:./guest.wasm", "--external:cloudflare:*", "--log-level=warning",
              f"--outfile={work / 'worker.js'}"])
    shutil.copy(EXAMPLE / "guest.wasm", work / "guest.wasm")
    port = free_port()
    (work / "config.capnp").write_text(f"""using Workerd = import "/workerd/workerd.capnp";
const config :Workerd.Config = (
  services = [ (name = "main", worker = .example) ],
  sockets = [ (name = "http", address = "127.0.0.1:{port}", http = (), service = "main") ],
);
const example :Workerd.Worker = (
  modules = [
    (name = "worker.js", esModule = embed "worker.js"),
    (name = "guest.wasm", wasm = embed "guest.wasm"),
  ],
  compatibilityDate = "2026-11-29",
  durableObjectNamespaces = [ (className = "BeamObject", uniqueKey = "beamc-example") ],
  durableObjectStorage = (inMemory = void),
  bindings = [ (name = "BEAM", durableObjectNamespace = "BeamObject") ],
);
""")
    log = open(work / "workerd.log", "wb")
    child = subprocess.Popen([workerd, "serve", work / "config.capnp", "--verbose"], stdout=log, stderr=log)
    try:
        statuses = []
        for attempt in range(100):
            try:
                for body in (b"Hi", b"again"):
                    request = urllib.request.Request(f"http://127.0.0.1:{port}/one", data=body, method="POST")
                    with urllib.request.urlopen(request, timeout=30) as response:
                        statuses.append(response.status)
                break
            except OSError:
                if child.poll() is not None or attempt == 99:
                    raise
                time.sleep(0.2)
        time.sleep(0.2)
    finally:
        child.terminate()
        child.wait(timeout=30)
        log.close()
    text = (work / "workerd.log").read_text(errors="replace")
    accepted = re.findall(r"guest accepted (\w+)", text)
    if statuses != [202, 202] or accepted != ["Hi", "again"]:
        raise SystemExit(f"example on workerd: statuses {statuses}, accepted {accepted}\n{text[-3000:]}")
    say("ok examples/wasm-workers as a Durable Object on workerd: two POSTs accepted by one reactor")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-build", action="store_true", help="use the existing release build")
    parser.add_argument("--node", action="append", default=[], help="a Node binary (default: node)")
    parser.add_argument("--bun", help="the Bun binary (default: bun or ~/.bun/bin/bun if present)")
    parser.add_argument("--workerd", help="the workerd binary (default: $WORKERD or workerd)")
    parser.add_argument("--browser", action="append", default=[], metavar="NAME=DIR",
                        help="chromium, webkit or firefox and a playwright-core directory")
    parser.add_argument("--browser-runner", default="",
                        help="a command prefix for the browser runs, such as a docker run of the "
                             "Playwright image that has the browsers' system packages")
    parser.add_argument("--require", default="", help="comma-separated runtimes that must pass")
    parser.add_argument("--only", action="append", default=[], help="run suite cases matching NAME")
    parser.add_argument("--jobs", type=int, default=1,
                        help="run up to this many runtimes' suites at once (not the end-to-end runs)")
    parser.add_argument("--esbuild", default=os.environ.get("ESBUILD", ""),
                        help="path to a preinstalled esbuild binary (default: $ESBUILD or npx)")
    parser.add_argument("--phase", choices=("all", "shared", "timing"), default="all",
                        help="run all checks, only non-timing checks (shared), or only timing-sensitive checks (timing)")
    parser.add_argument("--guest-wasm", type=Path,
                        help="write compiled suite.wasm here (shared/all) or reuse it from here (timing)")
    args = parser.parse_args()

    esbuild = [args.esbuild] if args.esbuild else ESBUILD
    if args.esbuild:
        os.environ["ESBUILD"] = str(Path(args.esbuild).resolve())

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
    required = {name for name in args.require.split(",") if name}
    passed = set()
    only = [arg for name in args.only for arg in ("--only", name)]

    reuse_built = args.phase == "timing" and args.guest_wasm is not None
    if reuse_built:
        if not args.guest_wasm.is_file():
            raise SystemExit(f"--guest-wasm not found: {args.guest_wasm}")
        if not (PACKAGE / "dist/index.js").is_file():
            raise SystemExit(f"built package missing: {PACKAGE / 'dist/index.js'}")

    with TemporaryDirectory(prefix="beamc-wasm-js-") as temp:
        scratch = Path(temp)
        if reuse_built:
            wasm = args.guest_wasm.resolve()
        else:
            with ThreadPoolExecutor(max_workers=2) as pool:
                package_future = pool.submit(prepare_package, scratch, esbuild)
                guest_future = pool.submit(build_guest, scratch, host, target_dir, erlc, env,
                                           corpus.cache_dir(scratch))
                package_future.result()
                wasm = guest_future.result()
            if args.guest_wasm is not None:
                args.guest_wasm.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(wasm, args.guest_wasm)
                wasm = args.guest_wasm.resolve()

        # Side by side, the timing case is skipped and then run alone on each runtime. With
        # --only, a selection that takes the timing case runs every runtime alone.
        jobs = args.jobs
        if only and any(part in LATENCY_CASE for part in args.only):
            jobs = 1
        alone = ["--only", LATENCY_CASE]
        if (jobs > 1 or args.phase == "shared") and not only:
            shared = ["--skip", LATENCY_CASE]
        else:
            shared = only

        def what(selection):
            if selection is alone:
                return "the timing case alone"
            return "suite" if selection is only else "suite without the timing case"

        nodes = args.node or ["node"]
        suites = []
        non_browser_suites = []
        for node in nodes:
            major = node_major(node)

            def node_suite(suite, selection, node=node, major=major):
                if selection is not alone:
                    for check in ("request-url", "net-validate"):
                        suite.say(suite.run([node, PACKAGE / f"test/{check}.mjs"]).stdout.decode().strip()
                                  + f" (Node {major})")
                suite.run([node, PACKAGE / "test/run-node.mjs", wasm, *selection])
                suite.say(f"ok Node {major}: {what(selection)} passed")

            suites.append((f"node{major}", node_suite))
            non_browser_suites.append((f"node{major}", node_suite))

        bun = args.bun or shutil.which("bun") or (str(Path.home() / ".bun/bin/bun")
                                                   if (Path.home() / ".bun/bin/bun").exists() else None)
        if bun:
            def bun_suite(suite, selection):
                version = suite.run([bun, "--version"]).stdout.decode().strip()
                suite.run([bun, PACKAGE / "test/run-node.mjs", wasm, *selection])
                suite.say(f"ok Bun {version}: {what(selection)} passed")

            suites.append(("bun", bun_suite))
            non_browser_suites.append(("bun", bun_suite))
        else:
            print("skip Bun: not installed")

        workerd = args.workerd or os.environ.get("WORKERD") or shutil.which("workerd")
        if workerd:
            def workerd_suite(suite, selection):
                out = suite.run(["node", PACKAGE / "test/run-workerd.mjs", wasm, "--workerd", workerd, *selection])
                suite.say(f"ok {json.loads(out.stdout)['workerd']}: {what(selection)} passed in a Worker and a Durable Object")

            suites.append(("workerd", workerd_suite))
            non_browser_suites.append(("workerd", workerd_suite))
        else:
            print("skip workerd: not installed")

        browser_specs = []
        for spec_text in args.browser:
            name, _, directory = spec_text.partition("=")
            browser_specs.append((name, directory))

            def browser_suite(suite, selection, name=name, directory=directory):
                out = suite.run([*shlex.split(args.browser_runner), "node", PACKAGE / "test/run-browser.mjs", wasm,
                                 "--browser", name, "--playwright", directory, *selection])
                suite.say(f"ok {name} {json.loads(out.stdout)['version']}: {what(selection)} passed "
                          "on the main thread and in a Worker")

            suites.append((name, browser_suite))

        batched_browsers = (
            len(browser_specs) > 1
            and bool(args.browser_runner)
            and len({directory for _, directory in browser_specs}) == 1
        )

        def run_example(suite=None):
            exec_run = suite.run if suite is not None else run
            say = suite.say if suite is not None else print
            exec_run(["npm", "install", "--no-package-lock", "--no-audit", "--no-fund"], cwd=EXAMPLE)
            exec_run([erlc, "+deterministic", "-o", EXAMPLE, EXAMPLE / "guest.erl"])
            exec_run([host / "beamc", "--target", "wasm32-unknown-unknown", "--emit", "exe", "--entry", "guest:main/0",
                      "--runtime", target_dir / "wasm32-unknown-unknown/runtime/libbeamrt.a",
                      "--cache-dir", corpus.cache_dir(scratch, "example-cas"),
                      "-o", EXAMPLE / "guest.wasm", EXAMPLE / "guest.beam"],
                     env={**env, "BEAMC_WASM_MAX_MEMORY": str(MAX_MEMORY)})
            say("ok " + exec_run(["node", EXAMPLE / "test.mjs"]).stdout.decode().strip())
            if workerd:
                example_on_workerd(scratch, workerd, esbuild, suite=suite)

        def run_browser_batch(selection):
            # When multiple browsers share a Playwright directory and container runner, run
            # them inside one container invocation to avoid redundant startup. Only pass
            # --parallel during non-timing phases with --jobs > 1.
            directory = browser_specs[0][1]
            browser_flags = [arg for name, _ in browser_specs for arg in ("--browser", name)]
            parallel_flags = (
                ["--parallel"]
                if (selection is not alone and jobs > 1 and args.phase != "timing")
                else []
            )
            out = run([*shlex.split(args.browser_runner), "node", PACKAGE / "test/run-browser.mjs", wasm,
                       *browser_flags, "--playwright", directory, *parallel_flags, *selection], check=False)
            logs = [(out.stderr or b"").decode(errors="replace")]
            by_name = {}
            for line in out.stdout.decode(errors="replace").splitlines():
                line = line.strip()
                if not line:
                    continue
                try:
                    row = json.loads(line)
                except ValueError:
                    continue
                if isinstance(row, dict) and "browser" in row:
                    by_name[row["browser"]] = row
            batch_passed, batch_failed = [], []
            for name, _ in browser_specs:
                row = by_name.get(name)
                if row and row.get("ok"):
                    logs.append(f"ok {name} {row['version']}: {what(selection)} passed "
                                "on the main thread and in a Worker\n")
                    batch_passed.append(name)
                else:
                    logs.append(f"not ok {name}: {what(selection)} failed (exit {out.returncode})\n")
                    batch_failed.append(name)
            if out.returncode != 0 and not batch_failed:
                batch_failed.extend(name for name, _ in browser_specs)
            return batch_passed, batch_failed, "".join(logs)

        example_ran = False
        # Longest first (by CI 51318409588 wall times) so shorter suites fill freed worker slots;
        # output is still printed in the original suites order.
        shared_order = {"chromium": -1, "webkit": -1, "firefox": -1,
                        "node22": 0, "workerd": 1, "bun": 2, "node24": 3}

        def run_shared_all():
            nonlocal example_ran
            run_example_in_pool = jobs > 1 and args.phase in ("all", "shared")
            if not batched_browsers and not run_example_in_pool:
                return run_suites(suites, jobs, shared)
            display_suites = non_browser_suites if batched_browsers else suites
            suite_passed, suite_failed = [], []
            with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
                browser_future = pool.submit(run_browser_batch, shared) if batched_browsers else None
                running = [(Suite(name), function) for name, function in display_suites]
                submit_indices = sorted(
                    range(len(running)),
                    key=lambda idx: (shared_order.get(running[idx][0].name, 99), idx),
                )
                futures = [None] * len(running)
                for idx in submit_indices:
                    suite, function = running[idx]
                    futures[idx] = pool.submit(function, suite, shared)
                example_suite = Suite("example") if run_example_in_pool else None
                example_future = pool.submit(run_example, example_suite) if run_example_in_pool else None
                if run_example_in_pool:
                    example_ran = True
                for (suite, _), future in zip(running, futures):
                    try:
                        future.result()
                        ok = True
                    except BaseException as error:  # SystemExit from Suite.run, a timeout, ...
                        suite.say(f"not ok {suite.name}: {error}")
                        ok = False
                    sys.stdout.write("".join(suite.log))
                    sys.stdout.flush()
                    (suite_passed if ok else suite_failed).append(suite.name)
                if browser_future is not None:
                    batch_passed, batch_failed, batch_log = browser_future.result()
                    sys.stdout.write(batch_log)
                    sys.stdout.flush()
                    suite_passed.extend(batch_passed)
                    suite_failed.extend(batch_failed)
                if example_future is not None:
                    try:
                        example_future.result()
                        example_ok = True
                    except (Exception, SystemExit) as error:
                        example_suite.say(f"not ok example: {error}")
                        example_ok = False
                    sys.stdout.write("".join(example_suite.log))
                    sys.stdout.flush()
                    if not example_ok:
                        suite_failed.append("example")
            return suite_passed, suite_failed

        def run_alone_all():
            # The timing case, one runtime at a time with nothing else running.
            if batched_browsers:
                alone_passed, alone_failed = run_suites(non_browser_suites, 1, alone)
                batch_passed, batch_failed, batch_log = run_browser_batch(alone)
                sys.stdout.write(batch_log)
                sys.stdout.flush()
                alone_passed.extend(batch_passed)
                alone_failed.extend(batch_failed)
                return alone_passed, alone_failed
            return run_suites(suites, 1, alone)

        if args.phase in ("all", "shared"):
            suite_passed, suite_failed = run_shared_all()
            if args.phase == "all" and shared is not only and not suite_failed:
                alone_passed, suite_failed = run_alone_all()
                suite_passed = [name for name in suite_passed if name in alone_passed]
            passed.update(suite_passed)
            if suite_failed:
                raise SystemExit(f"suite failed on {', '.join(suite_failed)}")

        if args.phase == "timing":
            alone_passed, alone_failed = run_alone_all()
            passed.update(alone_passed)
            if alone_failed:
                raise SystemExit(f"suite failed on {', '.join(alone_failed)}")

        if args.phase in ("all", "timing"):
            # Real HTTP: 100 concurrent requests, 700 MB of uploads and of downloads with the
            # server's RSS (and live memory) sampled, Range, SSE disconnect, set-cookie (and
            # handleRequest on workerd).
            servers = [("node", nodes[0])] + ([("bun", bun)] if bun else []) + ([("workerd", workerd)] if workerd else [])
            e2e_failures = []
            for server, binary in servers:
                out = run(["node", PACKAGE / "test/run-e2e.mjs", wasm, "--server", server, "--runtime", binary],
                          timeout=900, stream=True, check=False)
                lines = out.stdout.decode(errors="replace").strip().splitlines()
                try:
                    report = json.loads(lines[-1])
                except (IndexError, ValueError):
                    report = {"ok": False, "line": f"not ok {server} end to end: exited {out.returncode} without a report"}
                if out.returncode != 0 or not report.get("ok"):
                    # run-e2e.mjs has printed its not ok line (the step and the error's cause) on
                    # the stderr passed through; only without a report is there none. Then the
                    # other servers go on.
                    if "server" not in report:
                        print(report["line"])
                    e2e_failures.append(server)
                    continue
                results = report["results"]
                upload, download = results["upload"], results["download"]
                live = "".join(f", {name} live {r['live_baseline_mib']} -> {r['live_peak_mib']}"
                               for name, r in (("upload", upload), ("download", download)) if "live_peak_mib" in r)
                control = (f"; the live measure saw {results['live_control_64mib_seen_mib']} MiB of a 64 MiB buffer"
                           if "live_control_64mib_seen_mib" in results else "")
                print(f"ok {server} end to end: 100 concurrent requests on distinct processes; memory peaks "
                      f"(MiB) at 100/400/700 MB: upload RSS {upload['rss_baseline_mib']} -> {upload['rss_peak_mib']}/"
                      f"{upload['rss_peak_after_400mb_mib']}/{upload['rss_peak_after_700mb_mib']}, download RSS "
                      f"{download['rss_baseline_mib']} -> {download['rss_peak_mib']}/"
                      f"{download['rss_peak_after_400mb_mib']}/{download['rss_peak_after_700mb_mib']}{live}{control}; "
                      f"413 before the body; Range 206, "
                      f"SSE handler ended with econnreset within {results['sse_handler_exit']['observed_within_ms']} ms "
                      f"(an event every 20 ms) and {results['sse_handler_exit']['every_2s_observed_within_ms']} ms "
                      f"(every 2 s)"
                      + (", handleRequest" if server == "workerd" else ""))
                passed.add(f"e2e-{server}")
            if e2e_failures:
                raise SystemExit(f"end to end failed on {', '.join(e2e_failures)}")

        if args.phase in ("all", "shared") and not example_ran:
            run_example()

    missing = sorted(required - passed)
    if missing:
        raise SystemExit(f"required runtimes did not run: {', '.join(missing)}")
    print(f"ok @beamc/wasm on {', '.join(sorted(passed))}")


if __name__ == "__main__":
    main()
