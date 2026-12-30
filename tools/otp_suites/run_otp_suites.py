#!/usr/bin/env python3
"""Run unmodified OTP 29.1.2 test suites with the same CT runner on OTP and beamc."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import contextlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import tempfile
import time


TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parents[1]
OTP_TAG = "OTP-29.1.2"
OTP_REV = "d199a49a01a2079afb6f2c5c9ae047cd4555e68d"
OTP_URL = "https://github.com/erlang/otp.git"
CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
DEFAULT_SOURCE = CACHE / "beamc-otp-tests" / OTP_TAG
CLOSED_WORLD = json.loads((TOOLS / "closed_world.json").read_text())
MANIFEST = json.loads((TOOLS / "suites.json").read_text())
SUITES = {
    name + "_SUITE": (layer, Path(directory) / (name + "_SUITE.erl"))
    for layer, directories in MANIFEST.items()
    for directory, names in directories.items()
    for name in names
}
STOCK_EVAL = (
    "Args = init:get_plain_arguments(), "
    "{module,_} = code:ensure_loaded(list_to_atom(lists:nth(2, Args))), "
    "beamc_ct_runner:main(Args), halt()."
)
# The native executable boots stock OTP (entry init:boot/1, OTP's own boot script carried in
# it) and then evaluates STOCK_EVAL as erl does. It is given every module of these
# applications and of erts; zstd is left out: its -on_load loads a static ERTS NIF beamrt
# does not ship.
NATIVE_APPS = ("kernel", "stdlib", "compiler", "eunit", "crypto", "sasl", "os_mon")
# Applications suites start (file_SUITE starts sasl and os_mon): their modules are entered
# through the application master, so they are kept whole.
KEEP_APPS = ("sasl", "os_mon")
NATIVE_OMIT = {"zstd.beam"}
BOOT_SCRIPT = "no_dot_erlang.boot"
# Entered only through proc_lib/apply (gen:start spawning gen_server:init_it/6, ...): kept
# whole by the tree shaker, as crater does.
BEHAVIOUR_KEEP = ("gen", "gen_server", "gen_statem", "gen_event", "supervisor",
                  "supervisor_bridge", "proc_lib", "file_server", "inet_db",
                  "erl_signal_handler")
RUNNER_MODULES = ("beamc_ct_runner", "ct", "test_server")
LINK_TIMEOUT = 900
CASE_ID = re.compile(r'^\{beamc_ct,\{case_id,"([a-zA-Z0-9_@/-]+)"\}\}$')
CASE_START = re.compile(r'^\{beamc_ct,\{start,"([a-zA-Z0-9_@/-]+)"\}\}$')
CASE_RESULT = re.compile(
    r'^\{beamc_ct,\{result,"([a-zA-Z0-9_@/-]+)",(pass|fail|skip|skip_closed_world|timeout),(.*)\}\}$'
)
DONE = "{beamc_ct,done}"


def git(*args, cwd):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def check_source(source):
    if git("rev-parse", "HEAD", cwd=source) != OTP_REV:
        raise ValueError(f"{source} must be checked out at {OTP_REV}")
    if git("status", "--porcelain", "--untracked-files=no", cwd=source):
        raise ValueError(f"{source} has modified tracked OTP source files")


def otp_source(source, download):
    if download and not source.exists():
        source.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".otp-", dir=source.parent) as stage:
            checkout = Path(stage) / "src"
            subprocess.run(["git", "init", "-q", checkout], check=True)
            git("remote", "add", "origin", OTP_URL, cwd=checkout)
            git("fetch", "--depth=1", "--filter=blob:none", "origin",
                f"refs/tags/{OTP_TAG}", cwd=checkout)
            if git("rev-parse", "FETCH_HEAD^{commit}", cwd=checkout) != OTP_REV:
                raise ValueError(f"unexpected revision for {OTP_TAG}")
            dirs = sorted({str(path.parent) for _, path in SUITES.values()})
            git("sparse-checkout", "set", *dirs, cwd=checkout)
            git("checkout", "--quiet", "--detach", "FETCH_HEAD", cwd=checkout)
            try:
                checkout.rename(source)
            except OSError:
                if not source.is_dir():
                    raise
    if not source.is_dir():
        raise ValueError(f"OTP sources missing at {source}. Use --download or --otp-source.")
    check_source(source)
    return source


def stock_tools(otp_bin):
    shelf = CACHE / "shelf" / "otp-29.1.2" / "bin"
    if otp_bin is None and (shelf / "erl").is_file():
        otp_bin = shelf
    erl = str(otp_bin / "erl") if otp_bin else shutil.which("erl")
    erlc = str(otp_bin / "erlc") if otp_bin else shutil.which("erlc")
    if not erl or not erlc:
        raise ValueError("OTP 29.1.2 erl and erlc are required (use --otp-bin)")
    flags = ["+S", "2:2", "+SDcpu", "1", "+SDio", "1"]
    erl_cmd = [erl, *flags, "-noshell"]
    env = os.environ.copy()
    for key in ("ERL_AFLAGS", "ERL_FLAGS", "ERL_ZFLAGS", "ERL_COMPILER_OPTIONS", "ERL_LIBS"):
        env.pop(key, None)
    env["ERL_FLAGS"] = " ".join(flags)
    env["ERL_CRASH_DUMP_SECONDS"] = "0"
    code = (
        '{ok, <<"29.1.2\\n">>} = file:read_file('
        'filename:join([code:root_dir(),"releases","29","OTP_VERSION"])), '
        '"17.1.1" = erlang:system_info(version), '
        'io:format("~s~n",[code:root_dir()]), halt().'
    )
    probe = subprocess.run([*erl_cmd, "-eval", code], env=env, capture_output=True, check=True)
    return erl_cmd, erlc, env, probe.stdout.decode().splitlines()[-1]


def kill_group(proc):
    with contextlib.suppress(ProcessLookupError):
        os.killpg(proc.pid, signal.SIGKILL)


def run(command, path, cwd, env, timeout, separate_output=False, stall_timeout=None):
    """Run command, recording raw output and enforcing wall and optional stall limits."""
    path.with_suffix(".command").write_text(shlex.join(map(str, command)) + "\n")
    with path.open("wb") as log, contextlib.ExitStack() as stack:
        stdout = stack.enter_context(path.with_suffix(".stdout").open("wb")) if separate_output else log
        proc = subprocess.Popen(
            command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
            stdout=stdout, stderr=log if separate_output else subprocess.STDOUT,
            start_new_session=True,
        )
        start = time.monotonic()
        last_growth = start
        last_size = 0
        try:
            if stall_timeout is None:
                rc = proc.wait(timeout=timeout)
            else:
                while True:
                    now = time.monotonic()
                    remaining = timeout - (now - start)
                    if remaining <= 0:
                        kill_group(proc)
                        proc.wait()
                        return "wall timeout"
                    size = path.stat().st_size
                    if size != last_size:
                        last_size = size
                        last_growth = now
                    elif now - last_growth >= stall_timeout:
                        kill_group(proc)
                        proc.wait()
                        return f"stall timeout ({int(stall_timeout)}s without progress)"
                    try:
                        rc = proc.wait(timeout=min(0.5, remaining))
                        break
                    except subprocess.TimeoutExpired:
                        continue
        except subprocess.TimeoutExpired:
            kill_group(proc)
            proc.wait()
            return "wall timeout"
        finally:
            kill_group(proc)
    return None if rc == 0 else f"exit status {rc}"


def tail_text(log):
    with log.open("rb") as stream:
        stream.seek(max(log.stat().st_size - 2400, 0))
        return stream.read().decode(errors="replace").strip()


def read_lines(log):
    with log.open(encoding="utf-8", errors="replace") as stream:
        for line in stream:
            yield line.rstrip("\r\n")


def plan_from(log):
    ids = [m[1] for line in read_lines(log) if (m := CASE_ID.fullmatch(line))]
    if len(ids) != len(set(ids)):
        raise ValueError(f"duplicate case IDs in {log}")
    return ids


def outcomes(log, cases, call_error):
    records = {}
    current = None
    complete = False
    notes = []
    for line in read_lines(log):
        if line == DONE:
            complete = True
        elif match := CASE_START.fullmatch(line):
            current = match[1]
        elif match := CASE_RESULT.fullmatch(line):
            key, status, detail = match.groups()
            if key not in cases or key in records:
                notes.append(f"unexpected or duplicate case result: {key}")
                continue
            if key == current:
                current = None
            status = status.upper()
            if status == "FAIL" and (
                "{unsupported_ct," in detail
                or re.search(r",undef,\[\{(?:ct|test_server),", detail)
            ):
                status = "HARNESS_LIMITATION"
            records[key] = {"status": status, "reason": detail}
        elif line.startswith(("{beamc_ct,{cleanup_fail,", "{beamc_ct,{suite_skip,")):
            notes.append(line)
    if call_error or not complete:
        notes.append(call_error or "runner exited before done")
    is_timeout = bool(call_error and ("timeout" in call_error))
    for case in cases:
        if case not in records:
            status = "NOT_RUN"
            if case == current:
                status = "TIMEOUT" if is_timeout else "CRASH"
            records[case] = {"status": status, "reason": "; ".join(notes) or "missing result"}
    return records, notes


def make_dirs(source_file, run_dir):
    priv = run_dir / "priv"
    data = run_dir / "data"
    priv.mkdir(parents=True)
    assets = source_file.with_name(source_file.stem + "_data")
    if assets.is_dir():
        shutil.copytree(assets, data, symlinks=True)
    else:
        data.mkdir()
    return str(data) + "/", str(priv) + "/"


def compile_helpers(erl, erlc, runner, source, source_file, beams, root, env, timeout):
    directories = [
        source_file.parent,
        source / "erts/emulator/test",
        source / "lib/stdlib/test",
        source / "lib/compiler/test",
    ]
    eval_code = "beamc_ct_inventory:list_imports(init:get_plain_arguments()), halt()."
    pending = [beams / (source_file.stem + ".beam")]
    seen = {source_file.stem, "ct", "test_server"}
    original_imports = []
    round_number = 0
    while pending:
        log = root / f"imports-{round_number}.log"
        failure = run([*erl, "-pa", runner, "-eval", eval_code, "-extra", *pending],
                      log, root, env, timeout)
        if failure:
            return failure, tail_text(log), original_imports
        imports = sorted({line.split("\t", 1)[1] for line in read_lines(log)
                          if line.startswith("beamc-import\t")})
        if round_number == 0:
            original_imports = imports
        helpers = []
        for module in sorted({item.split("\t", 1)[0] for item in imports} - seen):
            seen.add(module)
            if not re.fullmatch(r"[a-zA-Z0-9_@]+", module):
                continue
            for directory in directories:
                helper = directory / (module + ".erl")
                if helper.is_file():
                    helpers.append(helper)
                    break
        if not helpers:
            break
        log = root / f"helpers-{round_number}.log"
        failure = run([erlc, "-I", source_file.parent, "-o", beams, *helpers],
                      log, root, env, timeout)
        if failure:
            return failure, tail_text(log), original_imports
        pending = [beams / (helper.stem + ".beam") for helper in helpers]
        round_number += 1
    return None, None, original_imports


def native_cases(native_cmd, name, source_file, root, cases, selected, env, args):
    unsupported = CLOSED_WORLD.get(name, {})
    results = {
        case: {"status": "SKIP_CLOSED_WORLD", "reason": unsupported[case]}
        for case in cases if case in unsupported
    }
    pending = [case for case in cases if case not in results]
    notes = []
    deadline = time.monotonic() + args.suite_timeout
    stall_limit = max(args.case_timeout_ms / 1000.0 + 15.0, 35.0)
    attempt = 0
    while pending and (remaining := deadline - time.monotonic()) > 0:
        label = "native" if attempt == 0 else f"native-resume-{attempt}"
        run_dir = root / label
        data, priv = make_dirs(source_file, run_dir)
        log = root / f"{label}.log"
        selection = pending if selected or len(pending) != len(cases) else []
        failure = run(
            [*native_cmd, "run", name, data, priv, str(args.case_timeout_ms), *selection],
            log, run_dir, env, remaining, separate_output=True, stall_timeout=stall_limit,
        )
        outcomes_by_case, run_notes = outcomes(log, pending, failure)
        notes.extend(f"{label}: {note}" for note in run_notes)
        results.update(outcomes_by_case)
        next_pending = [c for c in pending if outcomes_by_case[c]["status"] == "NOT_RUN"]
        # Resume after a fatal crash or unpreempted per-case stall so remaining cases run.
        if not next_pending or len(next_pending) == len(pending):
            break
        pending = next_pending
        attempt += 1
    return results, notes


def otp_beams(otp_root, apps):
    """Every module of `apps` and of erts in the OTP installation at `otp_root`."""
    lib = Path(otp_root) / "lib"
    beams = []
    for app in (*apps, "erts"):
        ebin = sorted(lib.glob(f"{app}-*/ebin"))
        if not ebin:
            raise ValueError(f"no {app} application under {lib}")
        beams += [b for b in sorted(ebin[-1].glob("*.beam")) if b.name not in NATIVE_OMIT]
    return beams


def native_build(args, beams, runner, shims, otp_root, exe):
    """The beamc command of a suite's executable: the suite and its helpers, the runner,
    the opt-in shims, then OTP (the first module of a name wins)."""
    seen, inputs = set(), []
    runner_beams = [runner / f"{m}.beam" for m in RUNNER_MODULES]
    shim_beams = [b for d in shims for b in sorted(d.glob("*.beam"))]
    for beam in [*sorted(beams.glob("*.beam")), *runner_beams, *args.extra_beam, *shim_beams,
                 *otp_beams(otp_root, NATIVE_APPS)]:
        if beam.name not in seen:
            seen.add(beam.name)
            inputs.append(beam)
    keep = sorted({b.stem for b in beams.glob("*.beam")} | set(RUNNER_MODULES)
                  | {b.stem for b in args.extra_beam} | set(BEHAVIOUR_KEEP))
    app_dirs = [d for app in NATIVE_APPS for d in sorted((Path(otp_root) / "lib").glob(f"{app}-*/ebin"))[-1:]]
    cmd = [args.beamc, "--emit", "exe", "--entry", "init:boot/1", "--runtime", args.runtime,
           "-o", exe, "--tree-shake", "--keep-module", ",".join(keep),
           "--keep-boot", Path(otp_root) / "bin" / BOOT_SCRIPT, "--keep-app", ",".join(KEEP_APPS)]
    for d in app_dirs:
        cmd += ["--app-dir", d]
    return cmd + inputs


def measure_suite(name, args, source, erl, erlc, env, runner, shims, otp_root):
    layer, path = SUITES[name]
    suite = {"name": name, "layer": int(layer), "source": str(path), "cases": {}}
    source_file = source / path
    if not source_file.is_file():
        return suite | {"stage": "MISSING_UPSTREAM_SOURCE"}
    root = args.output / name
    root.mkdir()
    beams = root / "ebin"
    beams.mkdir()
    stock_dir = root / "stock"
    data, priv = make_dirs(source_file, stock_dir)
    erlc_log = root / "erlc.log"
    failure = run([erlc, "-I", source_file.parent, "-o", beams, source_file],
                  erlc_log, stock_dir, env, args.build_timeout)
    if failure:
        return suite | {"stage": "ERLC_FAIL", "reason": failure, "detail": tail_text(erlc_log)}

    failure, detail, imports = compile_helpers(
        erl, erlc, runner, source, source_file, beams, root, env, args.build_timeout)
    suite["imports"] = imports
    if failure:
        return suite | {"stage": "HELPER_FAIL", "reason": failure, "detail": detail}

    def stock(mode, selected, log_name, timeout_sec):
        return run([*erl, "-pa", runner, beams, "-eval", STOCK_EVAL, "-extra",
                    mode, name, data, priv, str(args.case_timeout_ms), *selected],
                   root / log_name, stock_dir, env, timeout_sec, separate_output=True)

    inventory_log = root / "inventory.log"
    failure = stock("list", [], "inventory.log", args.build_timeout)
    cases = plan_from(inventory_log)
    if failure or DONE not in set(read_lines(inventory_log)):
        return suite | {"stage": "INVENTORY_FAIL", "reason": failure,
                        "detail": tail_text(inventory_log)}
    if args.case:
        wanted = set(args.case)
        cases = [case for case in cases if case in wanted]
        if wanted != set(cases):
            raise ValueError(f"{name} has no cases {sorted(wanted - set(cases))}")
    failure = stock("run", args.case, "stock.log", args.suite_timeout)
    stock_results, notes = outcomes(root / "stock.log", cases, failure)
    suite["notes"] = {"stock": notes}
    suite["cases"] = {key: {"stock": rec} for key, rec in stock_results.items()}
    if args.stock_only:
        return suite | {"stage": "STOCK_ONLY"}

    exe = root / "run_suite"
    build_log = root / "beamc.log"
    failure = run(native_build(args, beams, runner, shims, otp_root, exe),
                  build_log, root, env, max(args.build_timeout, LINK_TIMEOUT))
    if failure:
        stage = "LINK_FAIL" if exe.with_suffix(".beamc.o").is_file() else "COMPILE_FAIL"
        for rec in suite["cases"].values():
            rec["native"] = {"status": stage, "reason": failure + " (see beamc.log)"}
        return suite | {"stage": stage, "reason": failure, "detail": tail_text(build_log)}

    # Match stock's -pa directories for metadata lookup and BEAM inspection.
    native_env = env | {"BEAMRT_CODE_PATH": os.pathsep.join(map(str, (beams, runner)))}
    native_cmd = [exe, "-boot", "/__beamrt__/bin/start", "-noshell", "-pa", runner, beams,
                  "-eval", STOCK_EVAL, "-extra"]
    native_results, notes = native_cases(native_cmd, name, source_file, root, cases, args.case,
                                         native_env, args)
    suite["notes"]["native"] = notes
    for key, rec in native_results.items():
        suite["cases"][key]["native"] = rec
    return suite | {"stage": "LINKED"}


def report(suite):
    cases = suite["cases"].values()
    stock = Counter(rec["stock"]["status"] for rec in cases)
    native = Counter(rec["native"]["status"] for rec in cases if "native" in rec)
    print(f'{suite["name"]:24} {len(cases):4}  OTP {dict(sorted(stock.items()))}'
          f'  {suite["stage"]} {dict(sorted(native.items()))}', flush=True)


def parse_suite_selection(args, parser):
    chosen = list(args.suite or [])
    if args.suites:
        for raw in args.suites.split(","):
            item = raw.strip()
            if not item:
                continue
            name = item if item.endswith("_SUITE") else item + "_SUITE"
            if name not in SUITES:
                parser.error(f"unknown suite {item!r} (valid: {', '.join(sorted(SUITES))})")
            chosen.append(name)
    if chosen:
        return list(dict.fromkeys(chosen))
    if args.layer == "all":
        return list(SUITES.keys())
    return [name for name, (layer, _) in SUITES.items() if layer == args.layer]


def compile_dir(erlc, src_dir, out_dir, log_path, cwd, env, timeout):
    out_dir.mkdir(parents=True, exist_ok=True)
    sources = sorted(src_dir.glob("*.erl"))
    if not sources:
        return out_dir
    if run([erlc, "-o", out_dir, *sources], log_path, cwd, env, timeout):
        raise ValueError(f"erlc failed for {src_dir}\n{tail_text(log_path)}")
    return out_dir


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--otp-source", type=Path, default=DEFAULT_SOURCE)
    parser.add_argument("--otp-bin", type=Path, help="directory containing OTP 29.1.2 erl and erlc")
    parser.add_argument("--download", action="store_true", help="fetch pinned sources if missing")
    parser.add_argument("--output", type=Path, required=True, help="new directory for logs and results")
    parser.add_argument("--layer", choices=["1", "2", "all"], default="1")
    parser.add_argument("--suite", action="append", choices=SUITES, help="repeat to select suites")
    parser.add_argument("--suites", help="comma-separated suite names (with or without _SUITE)")
    parser.add_argument("--case", action="append", default=[], help="exact case or group/case")
    parser.add_argument("--stock-only", action="store_true")
    parser.add_argument("--erts-debug-init-shim", action="store_true",
                        help="opt-in probe: stub only erts_debug:set_internal_state init hooks for beamc")
    parser.add_argument("--beamc", type=Path, default=REPO / "target/debug/beamc")
    parser.add_argument("--runtime", type=Path, default=REPO / "target/debug/libbeamrt.a")
    parser.add_argument("--extra-beam", type=Path, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--case-timeout-ms", type=int, default=20000)
    parser.add_argument("--suite-timeout", type=int, default=240, metavar="SECONDS")
    parser.add_argument("--build-timeout", type=int, default=120, metavar="SECONDS")
    parser.add_argument("--require-pass", action="store_true",
                        help="return nonzero unless every case passes both runs")
    args = parser.parse_args()
    names = parse_suite_selection(args, parser)
    if args.case and len(names) != 1:
        parser.error("--case requires selecting exactly one suite")
    if args.stock_only and args.require_pass:
        parser.error("--require-pass requires both engines")
    if min(args.jobs, args.case_timeout_ms, args.suite_timeout, args.build_timeout) < 1:
        parser.error("jobs and timeouts must be positive")
    for field in ("otp_bin", "otp_source", "output", "beamc", "runtime"):
        if value := getattr(args, field):
            setattr(args, field, value.expanduser().resolve())
    args.extra_beam = [p.expanduser().resolve() for p in args.extra_beam]
    if not args.stock_only and not all(p.is_file() for p in [args.beamc, args.runtime, *args.extra_beam]):
        parser.error("beamc, libbeamrt.a or an extra BEAM is missing")
    try:
        source = otp_source(args.otp_source, args.download)
        erl, erlc, env, otp_root = stock_tools(args.otp_bin)
        args.output.mkdir(parents=True)
        runner = compile_dir(erlc, TOOLS, args.output / "runner",
                             args.output / "runner.log", args.output, env, args.build_timeout)
        shims = []
        if args.erts_debug_init_shim:
            shims.append(
                compile_dir(erlc, TOOLS / "erts_debug_shim", args.output / "erts_debug_shim",
                            args.output / "erts_debug_shim.log", args.output, env, args.build_timeout)
            )
        env.setdefault("BEAMC_THREADS", "2")
        env.setdefault("BEAMRT_SCHEDULERS", "2")
        env.setdefault("BEAMRT_RELEASE_ROOT", otp_root)
        by_name = {}
        results = []
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks = [
                pool.submit(measure_suite, name, args, source, erl, erlc, env,
                            runner, shims, otp_root)
                for name in names
            ]
            for future in as_completed(tasks):
                result = future.result()
                report(result)
                by_name[result["name"]] = result
                results = [by_name[name] for name in names if name in by_name]
                partial = args.output / "results.json.tmp"
                partial.write_text(json.dumps({
                    "otp_revision": OTP_REV,
                    "otp_root": otp_root,
                    "case_timeout_ms": args.case_timeout_ms,
                    "suite_timeout": args.suite_timeout,
                    "erts_debug_init_shim": args.erts_debug_init_shim,
                    "complete": len(results) == len(names),
                    "suites": results,
                }, indent=2) + "\n")
                partial.replace(args.output / "results.json")
        if args.require_pass:
            return int(not all(
                suite["stage"] == "LINKED" and suite["cases"]
                and all(case["stock"]["status"] == case["native"]["status"] == "PASS"
                        for case in suite["cases"].values())
                and not any(suite["notes"].values())
                for suite in results
            ))
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        parser.exit(2, f"{err}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
