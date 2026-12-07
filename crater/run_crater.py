#!/usr/bin/env python3
"""beamc crater: run real Erlang / Elixir / Gleam ecosystem test suites through beamc.

Every package is fetched at a pinned commit and pre-compiled once on the host OTP. The
same .beam inputs and the same generated closed-world entry (`beamc_crater_entry`) are
then run twice:

1. on stock OTP 29 (the truth baseline: the adapter must report >= expected_min_tests
   passing tests and zero failures, otherwise the package is `adapter_fail` or
   `upstream_fail` and not comparable), and
2. as a beamc `--emit exe --tree-shake` executable (and for `ab-compare` also with the
   baseline beamc), classified as pass / beamc_compile_error / link_error / undef /
   nif_error / runtime_crash / test_fail / zero_tests / missing_marker / timeout.

Subcommands:
  validate  check crater/manifest.json
  plan      select packages and write an LPT-balanced plan.json
  run       run one shard of a plan, writing shard JSON atomically after each package
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SUPPORT = HERE / "support"
MANIFEST = HERE / "manifest.json"

ECOSYSTEMS = ("erlang", "elixir", "gleam")
TIERS = ("smoke", "full")
RUNNERS = {"erlang": "eunit", "elixir": "exunit", "gleam": "gleeunit"}
# Runners an ecosystem may use besides its default: Erlang packages tested with Common
# Test run their suites through tools/otp_suites/beamc_ct_runner.erl (see ct_run_all).
EXTRA_RUNNERS = {"erlang": ("ct",)}
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
ID_RE = re.compile(r"^[a-z][a-z0-9_]{0,63}$")
REF_RE = re.compile(r"^(?!.*\.\.)(?!-)[A-Za-z0-9._/-]{1,128}$")
REQUIRED = ("id", "ecosystem", "tier", "repo", "rev", "runner", "weight", "expected_min_tests",
            "has_nif")
OPTIONAL = ("subdir", "keep_apps", "keep_modules", "extra_env", "skip_tests", "notes")
CATEGORIES = ("pass", "beamc_compile_error", "link_error", "undef", "nif_error",
              "runtime_crash", "test_fail", "zero_tests", "missing_marker", "timeout",
              "count_mismatch", "adapter_fail", "upstream_fail")

# OTP applications offered to beamc as closed-world inputs; --tree-shake prunes them.
# crypto's -on_load loads its NIF from code:priv_dir(crypto); beamrt resolves that through
# BEAMRT_RELEASE_ROOT, which the executable gets set to the host OTP root (as
# tools/otp_suites does), so crypto and public_key are offered by default.
OTP_APPS = ("kernel", "stdlib", "eunit", "compiler", "crypto", "public_key", "ssl", "asn1",
            "inets", "syntax_tools", "xmerl", "runtime_tools", "sasl", "tools", "os_mon")
# OTP behaviour plumbing entered only through proc_lib/apply (e.g. gen_server:init_it/6
# spawned by gen:start); kept whole so supervisors and gen_* processes can start.
OTP_BEHAVIOUR_KEEP = {"gen", "gen_server", "gen_statem", "gen_event", "supervisor",
                      "supervisor_bridge", "proc_lib", "file_server", "inet_db",
                      "erl_signal_handler"}
ELIXIR_APPS = ("elixir", "logger", "ex_unit", "eex")
ERTS_PRELOADED = ("prim_file", "prim_buffer", "zlib", "prim_net", "prim_socket", "prim_inet",
                  "socket_registry", "prim_zip")
ELIXIR_PROTOCOLS = ("Enumerable", "Collectable", "Inspect", "String.Chars", "List.Chars",
                    "JSON.Encoder")
# OTP modules never offered to beamc: zstd's -on_load loads a static ERTS NIF beamrt does not
# ship (same omission as tools/otp_suites/beamc_ct_inventory.erl).
OTP_OMIT = {"zstd.beam"}
# How the beamc executable gets its kernel (`run --kernel`):
#
# * "otp" (default): the executable boots as stock OTP does. Its entry is `init:boot/1`,
#   OTP's own boot script is carried in it (`--keep-boot`), and the real `init`, code
#   server, application controller, kernel supervisor and logger start before the test
#   entry runs, from the same `-eval` the OTP truth run is given.
# * "adapters": the mode before beamc executables could boot OTP. The entry is the test
#   entry itself, and OTP's `application`, `logger` and `error_logger` are replaced by the
#   stand-ins of tools/otp_suites/native_adapters (which that harness still uses); the
#   boot-only modules are not offered. Kept to compare the two.
KERNELS = ("otp", "adapters")
NATIVE_ADAPTERS = HERE.parent / "tools" / "otp_suites" / "native_adapters"
# The Common Test subset shared with tools/otp_suites: the serial runner and its `ct` and
# `test_server` stand-ins, given to both engines as package inputs.
CT_SUPPORT = [HERE.parent / "tools" / "otp_suites" / f for f in
              ("beamc_ct_runner.erl", "ct.erl", "test_server.erl")]
CT_MODULES = ("beamc_ct_runner", "ct", "test_server")
# Per-case cap (ms) the runner applies when a suite sets no timetrap of its own.
CT_CASE_CAP_MS = 60_000
# The suite is loaded first: the runner asks function_exported/3 for groups/0 and the
# optional callbacks, which is false for a module that is not loaded yet (as
# tools/otp_suites/run_otp_suites.py does).
def ct_eval(hooks=()) -> str:
    """What both engines evaluate for one suite. The package's CT hooks (`-ct_hooks` in
    its CT options) are initialised first: their init/2 is where these packages start
    their applications and helpers. Their pre/post callbacks are not run."""
    init = "".join(
        f"{{module, _}} = code:ensure_loaded({erl_atom(h)}), "
        f"case {erl_atom(h)}:init({erl_atom(h)}, []) of {{ok, _}} -> ok; {{ok, _, _}} -> ok end, "
        for h in hooks)
    return ("Args = init:get_plain_arguments(), "
            "{module, _} = code:ensure_loaded(list_to_atom(lists:nth(2, Args))), "
            + init + "beamc_ct_runner:main(Args), halt(3).")

CT_RESULT = re.compile(
    r'^\{beamc_ct,\{result,"([^"]+)",(pass|fail|skip|skip_closed_world|timeout),(.*)\}\}\s*$', re.M)
CT_DONE = "{beamc_ct,done}"
CT_START = re.compile(r'^\{beamc_ct,\{start,"([^"]+)"\}\}\s*$', re.M)
CT_CLEANUP = re.compile(r'^\{beamc_ct,\{cleanup_fail,(.*)\}\}\s*$', re.M)
ADAPTERS_OMIT = {f"{m}.beam" for m in (
    "application", "application_controller", "application_master", "code", "error_logger",
    "kernel", "logger", "peer", "user", "user_drv", "zstd")}
# The boot script the "otp" kernel boots: kernel and stdlib, without reading ~/.erlang.
BOOT_SCRIPT = "no_dot_erlang.boot"
# What both engines evaluate once the kernel is up.
ENTRY_EVAL = "beamc_crater_entry:main([]), halt(3)."

# Variables that must never reach third-party build hooks or generated executables.
SCRUB_ENV_PREFIXES = ("ACTIONS_", "GITHUB_", "RUNNER_TOKEN", "INPUT_")
SCRUB_ENV = {"GH_TOKEN", "GITHUB_TOKEN", "NPM_TOKEN", "HEX_API_KEY", "CARGO_REGISTRY_TOKEN"}

# Stage deadlines in seconds.
DEADLINES = {"fetch": 180, "host_build": 600, "otp_run": 300, "native_run": 600,
             "beamc_compile": 900, "beamc_run": 300}


# --------------------------------------------------------------------------- manifest

class ManifestError(ValueError):
    pass


def load_manifest(path: Path = MANIFEST) -> list[dict]:
    data = json.loads(path.read_text())
    pkgs = data["packages"] if isinstance(data, dict) else data
    validate_manifest(pkgs)
    return pkgs


def validate_manifest(pkgs: list[dict]) -> None:
    seen = set()
    errors = []
    for i, p in enumerate(pkgs):
        where = f"package #{i} ({p.get('id', '?')})"
        for k in REQUIRED:
            if k not in p:
                errors.append(f"{where}: missing {k}")
        for k in p:
            if k not in REQUIRED and k not in OPTIONAL:
                errors.append(f"{where}: unknown field {k}")
        pid = p.get("id", "")
        if not ID_RE.match(str(pid)):
            errors.append(f"{where}: bad id")
        if pid in seen:
            errors.append(f"{where}: duplicate id")
        seen.add(pid)
        if p.get("ecosystem") not in ECOSYSTEMS:
            errors.append(f"{where}: bad ecosystem")
        if p.get("tier") not in TIERS:
            errors.append(f"{where}: bad tier")
        if p.get("ecosystem") in RUNNERS and p.get("runner") not in (
                RUNNERS[p["ecosystem"]], *EXTRA_RUNNERS.get(p["ecosystem"], ())):
            errors.append(f"{where}: runner must be one of "
                          f"{(RUNNERS[p['ecosystem']], *EXTRA_RUNNERS.get(p['ecosystem'], ()))}")
        if not SHA_RE.match(str(p.get("rev", ""))):
            errors.append(f"{where}: rev must be a 40-hex commit SHA")
        if not str(p.get("repo", "")).startswith("https://"):
            errors.append(f"{where}: repo must be an https URL")
        emt = p.get("expected_min_tests")
        if not isinstance(emt, int) or isinstance(emt, bool) or emt < 1:
            errors.append(f"{where}: expected_min_tests must be an integer >= 1")
        w = p.get("weight")
        if not isinstance(w, (int, float)) or isinstance(w, bool) or w <= 0:
            errors.append(f"{where}: weight must be > 0")
        if not isinstance(p.get("has_nif"), bool):
            errors.append(f"{where}: has_nif must be a bool")
        sub = p.get("subdir")
        if sub is not None and (not isinstance(sub, str) or sub.startswith("/") or ".." in sub):
            errors.append(f"{where}: bad subdir")
        for k in ("keep_apps", "keep_modules"):
            v = p.get(k, [])
            if not isinstance(v, list) or not all(isinstance(x, str) and ID_RE.match(x) or
                                                  (isinstance(x, str) and re.match(r"^[A-Za-z0-9_.@]+$", x))
                                                  for x in v):
                errors.append(f"{where}: bad {k}")
        env = p.get("extra_env", {})
        if not isinstance(env, dict) or not all(re.match(r"^[A-Z][A-Z0-9_]*$", k) and isinstance(v, str)
                                                for k, v in env.items()):
            errors.append(f"{where}: bad extra_env")
        skips = p.get("skip_tests", [])
        if not isinstance(skips, list) or not all(isinstance(s, dict) and s.get("test") and s.get("reason")
                                                  for s in skips):
            errors.append(f"{where}: skip_tests entries need test and reason")
        elif p.get("ecosystem") != "elixir" and p.get("runner") != "ct" and \
                any(":" in str(s["test"]) for s in skips):
            errors.append(f"{where}: skip_tests supports whole modules only (no mod:fun entries)")
    if errors:
        raise ManifestError("\n".join(errors))


# --------------------------------------------------------------------------- inputs

def parse_packages_arg(raw: str | None, known: set[str]) -> list[str] | None:
    """Comma-separated package allowlist; rejects anything not in the manifest."""
    if raw is None or raw.strip() == "":
        return None
    ids = [x.strip() for x in raw.split(",") if x.strip()]
    for x in ids:
        if not ID_RE.match(x):
            raise ValueError(f"invalid package id: {x!r}")
        if x not in known:
            raise ValueError(f"unknown package id: {x!r}")
    return ids


def validate_ref(ref: str, allow_empty: bool = False) -> str:
    if ref == "" and allow_empty:
        return ref
    if not REF_RE.match(ref) or ref.endswith(".lock") or "@{" in ref or "//" in ref:
        raise ValueError(f"invalid git ref: {ref!r}")
    return ref


# --------------------------------------------------------------------------- plan

def select(pkgs: list[dict], ecosystem: str, tier: str, only: list[str] | None) -> list[dict]:
    out = []
    for p in pkgs:
        if ecosystem != "all" and p["ecosystem"] != ecosystem:
            continue
        if tier == "smoke" and p["tier"] != "smoke":
            continue
        if only is not None and p["id"] not in only:
            continue
        out.append(p)
    return out


def lpt_shards(pkgs: list[dict], n: int) -> list[list[str]]:
    """Longest-processing-time-first: heaviest package into the currently lightest shard."""
    if n < 1:
        raise ValueError("shards must be >= 1")
    shards: list[list[str]] = [[] for _ in range(n)]
    loads = [0.0] * n
    for p in sorted(pkgs, key=lambda p: (-float(p["weight"]), p["id"])):
        i = min(range(n), key=lambda k: (loads[k], k))
        shards[i].append(p["id"])
        loads[i] += float(p["weight"])
    return shards


def make_plan(pkgs, ecosystem, tier, only, shards, mode) -> dict:
    chosen = select(pkgs, ecosystem, tier, only)
    if not chosen:
        raise ValueError("no packages selected")
    n = max(1, min(shards, len(chosen)))
    parts = lpt_shards(chosen, n)
    return {
        "version": 1,
        "mode": mode,
        "ecosystem": ecosystem,
        "tier": tier,
        "packages": sorted(p["id"] for p in chosen),
        "pkg_ecosystems": {p["id"]: p["ecosystem"] for p in chosen},
        "shards": [{"index": i, "packages": s,
                    "weight": sum(float(p["weight"]) for p in chosen if p["id"] in s)}
                   for i, s in enumerate(parts)],
    }


# --------------------------------------------------------------------------- processes

def scrubbed_env(extra: dict | None = None) -> dict:
    env = {k: v for k, v in os.environ.items()
           if k not in SCRUB_ENV and not k.startswith(SCRUB_ENV_PREFIXES)}
    env.update(extra or {})
    return env


def run(cmd, cwd, log: Path, deadline: int, env=None, err: Path | None = None) -> dict:
    """Run cmd in its own process group; kill the whole group on timeout. With `err`,
    stderr goes there instead of into `log`."""
    t0 = time.monotonic()
    with open(log, "ab") as out, open(err if err else os.devnull, "ab") as errf:
        out.write(f"$ {' '.join(map(str, cmd))}\n".encode())
        out.flush()
        proc = subprocess.Popen([str(c) for c in cmd], cwd=cwd, stdout=out,
                                stderr=errf if err else subprocess.STDOUT,
                                stdin=subprocess.DEVNULL, env=env if env is not None else scrubbed_env(),
                                start_new_session=True)
        timed_out = False
        rusage = None
        status = None
        end = t0 + deadline
        while True:
            pid, st, ru = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                status, rusage = st, ru
                break
            if time.monotonic() > end:
                timed_out = True
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                _, status, rusage = os.wait4(proc.pid, 0)
                break
            time.sleep(0.05)
        # Reap anything the command left behind in its group.
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        proc.returncode = os.waitstatus_to_exitcode(status)
    return {"rc": proc.returncode, "timeout": timed_out,
            "ms": int((time.monotonic() - t0) * 1000),
            "peak_rss_kb": int(rusage.ru_maxrss) if rusage else None}


def tail(path: Path, n: int = 4000) -> str:
    try:
        data = path.read_bytes()
    except FileNotFoundError:
        return ""
    return data[-n:].decode("utf-8", "replace")


# Enough of a run log to hold a CRATER_RESULT line with every failure recorded: the
# listeners keep up to 5000 failures of at most 1000 characters each, and JSON escaping
# (`\uXXXX` for control characters) can make a character 6 bytes: 5000 * 1000 * 6 bytes
# is under 32 MiB.
RESULT_TAIL = 64 << 20
RESULT_RE = re.compile(r"^CRATER_RESULT (\{.*\})\s*$", re.M)


def parse_result(text: str) -> dict | None:
    if "CRATER_DONE" not in text:
        return None
    m = RESULT_RE.findall(text)
    if not m:
        return None
    try:
        return json.loads(m[-1])
    except json.JSONDecodeError:
        return None


def counts(res: dict) -> dict:
    """Normalise an adapter result into passed/failed/skipped (+ total)."""
    if res.get("kind") == "exunit":
        passed = int(res.get("passed", 0))
        failed = int(res.get("failed", 0)) + int(res.get("invalid", 0))
        skipped = int(res.get("skipped", 0))
        excluded = int(res.get("excluded", 0))
    else:
        passed = int(res.get("passed", 0))
        failed = int(res.get("failed", 0)) + int(res.get("cancelled", 0))
        skipped = int(res.get("skipped", 0))
        excluded = 0
    if "crash" in res:
        failed = max(failed, 1)
    return {"tests_passed": passed, "tests_failed": failed, "tests_skipped": skipped,
            "tests_excluded": excluded, "tests_total": passed + failed + skipped + excluded}


def classify_run(out: dict, text: str, expected_min: int) -> tuple[str, dict]:
    """Classify one execution of the generated entry (OTP or beamc)."""
    if out["timeout"]:
        return "timeout", {}
    res = parse_result(text)
    if res is None:
        if re.search(r"\bundef\b", text):
            return "undef", {}
        if re.search(r"nif|load_nif|on_load", text, re.I):
            return "nif_error", {}
        if out["rc"] is not None and out["rc"] < 0:
            return "runtime_crash", {}
        if out["rc"] not in (0, None):
            return "runtime_crash", {}
        return "missing_marker", {}
    c = counts(res)
    c["failures"] = res.get("failures", [])
    for k in ("test_helper", "cleanup_failures"):
        if k in res:
            c[k] = res[k]
    if c["failures"]:
        c["failure_clusters"] = failure_clusters(c["failures"])
    if "crash" in res:
        c["crash"] = res["crash"]
        crash = str(res["crash"])
        if "undef" in crash:
            return "undef", c
        if "nif" in crash.lower():
            return "nif_error", c
        return "runtime_crash", c
    if c["tests_failed"] > 0:
        fl = " ".join(c["failures"])
        if "undef" in fl:
            return "undef" if c["tests_passed"] == 0 else "test_fail", c
        return "test_fail", c
    if c["tests_passed"] == 0 or c["tests_passed"] < expected_min:
        return "zero_tests", c
    return "pass", c


def failure_clusters(failures: list[str], top: int = 20) -> list[dict]:
    """Group every recorded failure by its reason (the text after `<test>: `) with
    numbers, pids, refs and line numbers normalised, so a large suite can be attributed
    case by case: [{"signature", "count", "example"}], most frequent first."""
    groups: dict[str, list[str]] = {}
    for f in failures:
        _, _, reason = f.partition(": ")
        key = reason or f
        for rx, rep in NORMALISE:
            key = rx.sub(rep, key)
        groups.setdefault(key[:200], []).append(f.partition(": ")[0])
    out = [{"signature": k, "count": len(v), "example": v[0]} for k, v in groups.items()]
    out.sort(key=lambda g: (-g["count"], g["signature"]))
    return out[:top]


def main_cause(cnt: dict) -> str | None:
    """The most frequent failure reason (without the test name), so packages failing for
    the same root cause land in the same report cluster."""
    cl = cnt.get("failure_clusters")
    return cl[0]["signature"] if cl else None


def align_with_otp(cat: str, cnt: dict, otp: dict) -> str:
    """A beamc `pass` must reproduce the OTP truth run exactly: same passed and total
    counts and no extra skips (EUnit reports a missing generator/module as skipped)."""
    if cat != "pass":
        return cat
    if (cnt.get("tests_passed") != otp.get("tests_passed")
            or cnt.get("tests_total") != otp.get("tests_total")
            or cnt.get("tests_skipped", 0) > otp.get("tests_skipped", 0)):
        return "count_mismatch"
    return cat


def classify_compile(out: dict, text: str) -> str:
    if out["timeout"]:
        return "timeout"
    if re.search(r"\blink(er|ing)?\b|undefined reference|ld(\.lld)?:", text, re.I):
        return "link_error"
    return "beamc_compile_error"


NORMALISE = [(re.compile(r"0x[0-9a-f]+"), "0x_"), (re.compile(r"<\d+\.\d+\.\d+>"), "<pid>"),
             (re.compile(r"#Ref<[\d.]+>"), "#Ref"), (re.compile(r"\d+"), "N"),
             (re.compile(r"/[^\s:'\"]+"), "/PATH")]


def signature(category: str, text: str) -> str:
    """Normalised one-line failure signature used to cluster root causes."""
    line = text.strip() if "\n" not in text.strip() else ""
    for pat in () if line else (r"beamc: .*", r"\{undef,\s*\[\{[^,]+,[^,]+,", r"error.*", r"panicked.*", r".*crash.*"):
        m = re.search(pat, text)
        if m:
            line = m.group(0)
            break
    if not line:
        lines = [x for x in text.strip().splitlines() if x.strip()]
        line = lines[-1] if lines else ""
    for rx, rep in NORMALISE:
        line = rx.sub(rep, line)
    return f"{category}: {line[:160]}"


# --------------------------------------------------------------------------- package prep

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def input_digest(beams: list[Path], entry: Path) -> str:
    h = hashlib.sha256()
    for p in sorted(beams, key=lambda p: (p.name, str(p))):
        h.update(p.name.encode() + b"\0" + sha256_file(p).encode() + b"\n")
    h.update(entry.read_bytes())
    return h.hexdigest()


def erl_value(erl: str, expr: str, check: bool = True) -> str | None:
    """The string `expr` evaluates to on the host OTP. The value is printed between
    markers: the runtime may print its own lines on stdout before it (for example an
    ESOCK warning when libsctp is missing), which must not end up in the value."""
    p = subprocess.run(
        [erl, "-noshell", "-eval",
         f"io:format(\"~nCRATER_VALUE<~s>CRATER_VALUE~n\", [{expr}]), halt()."],
        capture_output=True, text=True, check=check)
    m = re.findall(r"CRATER_VALUE<(.*?)>CRATER_VALUE", p.stdout, re.S)
    if not m:
        if check:
            raise RuntimeError(f"erl printed no value for {expr}: {p.stdout[-500:]!r}")
        return None
    return m[-1]


class Tools:
    def __init__(self, args):
        self.erl = shutil.which("erl")
        self.erlc = shutil.which("erlc")
        self.rebar3 = shutil.which("rebar3")
        self.mix = shutil.which("mix")
        self.elixir = shutil.which("elixir")
        self.gleam = shutil.which("gleam")
        self.strip = shutil.which("strip")
        self.make = shutil.which("make")
        self.otp_root = erl_value(self.erl, "code:root_dir()") if self.erl else None

    def need(self, name: str) -> str:
        """The tool's path, or an error that names the missing tool (instead of the
        TypeError a `None` in a command line would raise deep in subprocess)."""
        path = getattr(self, name)
        if not path:
            raise RuntimeError(f"`{name}` is not on PATH; this package cannot be built or run "
                               "natively without it")
        return path

    def lib_ebins(self, apps) -> list[Path]:
        out = []
        roots = [Path(self.otp_root) / "lib"] if self.otp_root else []
        if self.elixir:
            roots.append(Path(os.path.realpath(self.elixir)).parent.parent / "lib")
        for app in apps:
            found = None
            for r in roots:
                cands = sorted(r.glob(f"{app}-*/ebin")) + sorted(r.glob(f"{app}/ebin"))
                if cands:
                    found = cands[-1]
                    break
            if found:
                out.append(found)
        return out


def module_of(beam: Path) -> str:
    return beam.name[:-5]


def write_entry(work: Path, kind: str, cfg_term: str) -> Path:
    src = work / "beamc_crater_entry.erl"
    src.write_text(
        "%% Generated by crater/run_crater.py: deterministic closed-world test entry.\n"
        "-module(beamc_crater_entry).\n-export([main/1]).\n"
        f"main(_Argv) ->\n    beamc_crater_rt:run({cfg_term}).\n")
    return src


def erl_binary(text: str) -> str:
    return '<<"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"/utf8>>'


def erl_atom(a: str) -> str:
    return "'" + a.replace("\\", "\\\\").replace("'", "\\'") + "'"


def eunit_test_modules(index_lines: list[str], allowed: set[str] | None) -> list[str]:
    """Modules with EUnit tests; drop `X_tests` when `X` is listed (EUnit runs it via X)."""
    mods = set()
    for line in index_lines:
        if "\t" in line:
            m = line.split("\t", 1)[0]
            if allowed is None or m in allowed:
                mods.add(m)
    return sorted(m for m in mods if not (m.endswith("_tests") and m[:-6] in mods))


def gleam_module_names(test_dir: Path) -> set[str]:
    names = set()
    for p in test_dir.rglob("*.gleam"):
        rel = p.relative_to(test_dir).with_suffix("")
        names.add("@".join(rel.parts))
    for p in test_dir.rglob("*.erl"):
        names.add(p.stem)
    return names


def force_rmtree(path: Path) -> None:
    """rmtree that also removes read-only directories (erlang.mk's `.erlang.mk/` and
    fetched deps contain some), so a reused work dir starts clean."""
    def onexc(func, p, _exc):
        os.chmod(os.path.dirname(p), 0o755)
        if os.path.isdir(p) and not os.path.islink(p):
            os.chmod(p, 0o755)
        func(p)
    if path.is_symlink() or path.is_file():
        path.unlink()
    elif path.exists():
        if sys.version_info >= (3, 12):
            shutil.rmtree(path, onexc=onexc)
        else:
            shutil.rmtree(path, onerror=onexc)


def prepare(pkg: dict, work: Path, tools: Tools, log: Path, local_src: Path | None = None) -> dict:
    """Fetch + host-compile once; returns the shared input description.

    `local_src` (tests only) copies a local fixture instead of fetching `repo@rev`."""
    src = work / "src"
    helper_error = None
    if src.exists():
        force_rmtree(src)
    if local_src is not None:
        shutil.copytree(local_src, src)
    else:
        src.mkdir(parents=True)
        env = scrubbed_env({"GIT_TERMINAL_PROMPT": "0"})
        for cmd in (["git", "init", "-q"],
                    ["git", "fetch", "-q", "--depth", "1", pkg["repo"], pkg["rev"]],
                    ["git", "checkout", "-q", "--detach", "FETCH_HEAD"]):
            r = run(cmd, src, log, DEADLINES["fetch"], env)
            if r["rc"] != 0:
                return {"error": "fetch", "timeout": r["timeout"]}
    pdir = src / pkg["subdir"] if pkg.get("subdir") else src
    benv = scrubbed_env(dict(pkg.get("extra_env", {})))
    eco = pkg["ecosystem"]
    t0 = time.monotonic()
    beams: list[Path] = []
    app_dirs: list[Path] = []
    if eco == "erlang":
        emk = is_erlang_mk(pdir)
        # erlang.mk projects (cowboy, gun, ranch) build their deps and test deps
        # (ct_helper, ...) with `make test-build`; rebar3 projects with `as test compile`.
        build = [tools.need("make"), "test-build"] if emk else \
            [tools.need("rebar3"), "as", "test", "compile"]
        r = run(build, pdir, log, DEADLINES["host_build"], benv)
        if r["rc"] != 0:
            return {"error": "host_build", "timeout": r["timeout"]}
        # rebar3's eunit provider adds {d,'TEST'} and compiles test/: do the same explicitly.
        app = app_name_erlang(pdir)
        lib = pdir / "deps" if emk else pdir / "_build" / "test" / "lib"
        app_ebin = pdir / "ebin" if emk else lib / app / "ebin"
        app_dirs = sorted(d / "ebin" for d in lib.iterdir() if (d / "ebin").is_dir()) \
            if lib.is_dir() else []
        test_out = work / "test_ebin"
        test_out.mkdir(exist_ok=True)
        own_src = list((pdir / "src").rglob("*.erl"))
        tests = sorted((pdir / "test").rglob("*.erl")) if (pdir / "test").is_dir() else []
        incs = ["-I", pdir / "include", "-I", pdir / "src", "-I", pdir / "test", "-I", lib,
                "-pa", app_ebin]
        # Recompile the package's own src with TEST so inline -ifdef(TEST) tests exist.
        own_out = work / "own_ebin"
        own_out.mkdir(exist_ok=True)
        if own_src or tests:
            pa = [x for d in app_dirs for x in ("-pa", d)]
            r = run([tools.erlc, "+debug_info", "-DTEST", "-DEUNIT", *incs, *pa, "-o", own_out, *own_src],
                    pdir, log, DEADLINES["host_build"], benv) if own_src else {"rc": 0}
            if r["rc"] != 0:
                return {"error": "adapter_prep"}
            if tests:
                ct = pkg["runner"] == "ct"
                r = run([tools.erlc, "+debug_info", "-DTEST", "-DEUNIT", *incs, *pa, "-pa", own_out, "-o", test_out,
                         *[t for t in tests if ct or not t.name.endswith("_SUITE.erl")]],
                        pdir, log, DEADLINES["host_build"], benv)
                if r["rc"] != 0:
                    return {"error": "adapter_prep"}
        own = {module_of(b): b for b in own_out.glob("*.beam")}
        own.update({module_of(b): b for b in test_out.glob("*.beam")})
        deps = [b for d in app_dirs if d.parent.name != app for b in d.glob("*.beam")]
        beams = deps + sorted(own.values())
        # Ship the app resource file next to the TEST build so --keep-app resolves.
        for f in app_ebin.glob("*.app"):
            shutil.copy(f, own_out / f.name)
        # An OTP-style lib directory for the package (`<lib>/<app>/ebin` -> the TEST build,
        # plus its src/priv/include/test), so code:lib_dir(App) and priv_dir resolve on
        # both engines as under rebar3/erlang.mk (cowboy's tests read files through it).
        app_lib = work / "lib" / app
        shutil.rmtree(app_lib.parent, ignore_errors=True)
        app_lib.mkdir(parents=True)
        (app_lib / "ebin").symlink_to(own_out.resolve(), target_is_directory=True)
        for sub in ("src", "priv", "include", "test"):
            if (pdir / sub).is_dir():
                (app_lib / sub).symlink_to((pdir / sub).resolve(), target_is_directory=True)
        app_dirs = [d for d in app_dirs if d.parent.name != app] + [app_lib / "ebin", test_out]
        candidates = set(own)
        apps = [app]
        runner_kind = "ct" if pkg["runner"] == "ct" else "eunit"
    elif eco == "elixir":
        menv = dict(benv, MIX_ENV="test")
        for cmd in ([tools.need("mix"), "deps.get"], [tools.mix, "compile"]):
            r = run(cmd, pdir, log, DEADLINES["host_build"], menv)
            if r["rc"] != 0:
                return {"error": "host_build", "timeout": r["timeout"]}
        test_out = work / "test_ebin"
        term_file = work / "prep.term"
        r = run([tools.mix, "run", "--no-start", SUPPORT / "prep_exunit.exs", test_out, term_file],
                pdir, log, DEADLINES["host_build"], menv)
        if r["rc"] != 0 or not term_file.is_file():
            return {"error": "adapter_prep", "timeout": r["timeout"]}
        lib = pdir / "_build" / "test" / "lib"
        app_dirs = sorted(d / "ebin" for d in lib.iterdir() if (d / "ebin").is_dir()) + [test_out]
        beams = [b for d in app_dirs for b in d.glob("*.beam")]
        prep_term = term_file.read_text().strip().rstrip(".")
        app = re.search(r"app\s*=>\s*'?([a-z0-9_]+)", prep_term).group(1)
        helper_error = helper_not_replayed(prep_term)
        apps = [app]
        runner_kind = "exunit"
        candidates = None
    else:  # gleam
        r = run([tools.need("gleam"), "build", "--target", "erlang"], pdir, log, DEADLINES["host_build"], benv)
        if r["rc"] != 0:
            return {"error": "host_build", "timeout": r["timeout"]}
        bdir = pdir / "build" / "dev" / "erlang"
        app_dirs = sorted(d / "ebin" for d in bdir.iterdir() if (d / "ebin").is_dir())
        beams = [b for d in app_dirs for b in d.glob("*.beam")]
        candidates = gleam_module_names(pdir / "test") if (pdir / "test").is_dir() else set()
        apps = []
        runner_kind = "eunit"
        app = pdir.name
    host_ms = int((time.monotonic() - t0) * 1000)

    # Copy crater support modules into the shared input set.
    sup_out = work / "support_ebin"
    sup_out.mkdir(exist_ok=True)
    sup_src = [SUPPORT / "beamc_crater_rt.erl", SUPPORT / "beamc_crater_eunit_listener.erl"]
    if runner_kind == "exunit":
        sup_src.append(SUPPORT / "Elixir.BeamcCraterExUnitFormatter.erl")
    if runner_kind == "ct":
        sup_src += CT_SUPPORT
    r = run([tools.erlc, "-o", sup_out, *sup_src], work, log, 120)
    if r["rc"] != 0:
        return {"error": "adapter_prep"}

    if runner_kind == "ct":
        skip_mods = {s["test"] for s in pkg.get("skip_tests", []) if ":" not in s["test"]}
        modules = sorted(m for m in candidates if m.endswith("_SUITE") and m not in skip_mods)
        # The entry is not what runs (each suite is its own run of beamc_ct_runner), but it
        # is built the same way so both engines get identical inputs.
        cfg = "#{kind => ct, apps => [" + ",".join(
            erl_atom(a) for a in apps + pkg.get("keep_apps", [])) + "]}"
    elif runner_kind == "eunit":
        idx_log = work / "index.txt"
        if idx_log.exists():
            idx_log.unlink()
        r = run([tools.erl, "-noshell", "-pa", sup_out, "-eval",
                 "beamc_crater_rt:index(init:get_plain_arguments()), halt().",
                 "-extra", *[str(b) for b in beams]], work, idx_log, 120)
        lines = idx_log.read_text().splitlines()
        if "CRATER_INDEX_DONE" not in lines:
            return {"error": "adapter_prep"}
        modules = eunit_test_modules(lines, candidates)
        skip_mods = {s["test"] for s in pkg.get("skip_tests", []) if ":" not in s["test"]}
        modules = [m for m in modules if m not in skip_mods]
        # Gleeunit runs EUnit with {scale_timeouts, 10}; keep its semantics for Gleam.
        eopts = "[{scale_timeouts, 10}]" if pkg["ecosystem"] == "gleam" else "[]"
        cfg = ("#{kind => eunit, eunit_opts => " + eopts + ", apps => [" + ",".join(erl_atom(a) for a in apps + pkg.get("keep_apps", []))
               + "], modules => [" + ",".join(erl_atom(m) for m in modules) + "]}")
    else:
        prep_term = (work / "prep.term").read_text().strip()
        assert prep_term.endswith(".")
        modules = re.findall(r"'(Elixir\.[^']+)'|\b(Elixir\.[A-Za-z0-9_.]+)\b",
                             prep_term.split("modules =>", 1)[1].split("]", 1)[0])
        modules = sorted({a or b for a, b in modules})
        skip_names = ",".join(erl_binary(s["test"]) for s in pkg.get("skip_tests", []))
        cfg = ("maps:merge(" + prep_term[:-1] + ", #{kind => exunit, skip_tests => [" + skip_names
               + "], apps => [" +
               ",".join(erl_atom(a) for a in apps + pkg.get("keep_apps", [])) + "]})")
    cfg = "maps:put(app_specs, [" + ",\n".join(app_spec_terms(
        list(app_dirs) + (tools.lib_ebins(ELIXIR_APPS) if runner_kind == "exunit" else [])
        + tools.lib_ebins(OTP_APPS))) + "], " + cfg + ")"
    entry_src = write_entry(work, runner_kind, cfg)
    r = run([tools.erlc, "-o", sup_out, entry_src], work, log, 120)
    if r["rc"] != 0:
        return {"error": "adapter_prep"}
    support_beams = sorted(sup_out.glob("*.beam"))
    beams = beams + support_beams
    return {
        "pdir": pdir, "beams": beams, "app_dirs": app_dirs + [sup_out], "apps": apps,
        "modules": modules, "kind": runner_kind, "host_build_ms": host_ms,
        "input_sha256": input_digest(beams, entry_src),
        "test_helper_error": helper_error,
        "ct_hooks": ct_hooks_of(pdir) if runner_kind == "ct" else [],
        # `Suite:group/case` entries: reported as skipped by both engines.
        "ct_skip": {s["test"] for s in pkg.get("skip_tests", []) if ":" in s["test"]}
        if runner_kind == "ct" else set(),
    }


def app_spec_terms(dirs: list[Path]) -> list[str]:
    """`.app` resource terms (verbatim Erlang source, first definition wins) embedded in
    the entry so the closed-world `application` adapter can start apps like OTP does.
    kernel/stdlib specs only feed get_key/loaded_applications: the adapter always treats
    them as running."""
    seen, terms = set(), []
    for d in dirs:
        for f in sorted(Path(d).glob("*.app")):
            app = f.stem
            if app in seen:
                continue
            text = f.read_text(errors="replace").strip()
            if not text.endswith("."):
                continue
            seen.add(app)
            terms.append(text[:-1] + "\n")
    return terms


def is_erlang_mk(pdir: Path) -> bool:
    """An erlang.mk project, built with make. Such projects may also ship a rebar.config
    for their users (cowboy, gun), but their test deps (ct_helper) and CT options are
    only in the Makefile."""
    mk = pdir / "Makefile"
    return (pdir / "erlang.mk").is_file() and mk.is_file() and \
        re.search(r"^include\s+erlang\.mk", mk.read_text(errors="replace"), re.M) is not None


def ct_hooks_of(pdir: Path) -> list[str]:
    """CT hooks an erlang.mk project's CT_OPTS install (`-ct_hooks Mod [...]`)."""
    mk = pdir / "Makefile"
    if not mk.is_file():
        return []
    hooks = []
    for line in mk.read_text(errors="replace").splitlines():
        line = line.split("#", 1)[0]
        if re.match(r"\s*CT_OPTS\s*\+?=", line):
            hooks += re.findall(r"-ct_hooks\s+([a-z][a-zA-Z0-9_]*)", line)
    return list(dict.fromkeys(hooks))


def app_name_erlang(pdir: Path) -> str:
    srcs = list((pdir / "src").glob("*.app.src"))
    if srcs:
        return srcs[0].name[: -len(".app.src")]
    # erlang.mk projects: `PROJECT = name` in the Makefile, or a committed ebin/*.app.
    mk = pdir / "Makefile"
    if mk.is_file():
        m = re.search(r"^PROJECT\s*[:?]?=\s*([a-z][a-z0-9_]*)", mk.read_text(errors="replace"), re.M)
        if m:
            return m.group(1)
    apps = sorted((pdir / "ebin").glob("*.app"))
    if apps:
        return apps[0].stem
    return pdir.name


def native_ct_suites(pkg, pdir: Path) -> list[str] | None:
    """erlang.mk `CT_SUITES` names (suite modules without `_SUITE`) for the native run of
    a package whose manifest skips whole suites, so the native verdict is about the same
    suites the generated entry ran. None when nothing is skipped: erlang.mk's own default
    (every `test/*_SUITE.erl`) then applies."""
    skip = {s["test"] for s in pkg.get("skip_tests", []) if ":" not in s["test"]}
    if not skip:
        return None
    return sorted(f.name[: -len("_SUITE.erl")] for f in (pdir / "test").glob("*_SUITE.erl")
                  if f.name[:-4] not in skip)


def native_cmd(pkg, pdir: Path, tools) -> list:
    eco = pkg["ecosystem"]
    if eco == "erlang":
        kind = "ct" if pkg["runner"] == "ct" else "eunit"
        if not is_erlang_mk(pdir):
            return [tools.need("rebar3"), kind]
        cmd = [tools.need("make"), kind]
        suites = native_ct_suites(pkg, pdir) if kind == "ct" else None
        if suites is not None:
            cmd.append("CT_SUITES=" + " ".join(suites))
        return cmd
    if eco == "elixir":
        return [tools.need("mix"), "test", "--seed", "0"]
    return [tools.need("gleam"), "test", "--target", "erlang"]


def native_run(pkg, pdir, tools, log) -> dict:
    env = scrubbed_env(dict(pkg.get("extra_env", {})))
    if pkg["ecosystem"] == "elixir":
        env["MIX_ENV"] = "test"
    return run(native_cmd(pkg, pdir, tools), pdir, log, DEADLINES["native_run"], env)


def otp_run(prep, tools, log) -> tuple[dict, str]:
    pa = [x for d in prep["app_dirs"] for x in ("-pa", d)]
    if prep["kind"] == "ct":
        return ct_run_all(prep, log, lambda: [tools.erl, "-noshell", *pa, "-eval",
                                              ct_eval(prep.get("ct_hooks", ()))],
                          None, "otp")
    if prep["kind"] == "exunit":
        pa += [x for d in tools.lib_ebins(ELIXIR_APPS) for x in ("-pa", d)]
    if log.exists():
        log.unlink()
    out = run([tools.erl, "-noshell", *pa, "-eval", ENTRY_EVAL],
              prep["pdir"], log, DEADLINES["otp_run"])
    return out, tail(log, RESULT_TAIL)


def ct_suite_data(pdir: Path, suite: str) -> Path | None:
    """`<Suite>_data/` next to the suite's source (suites may live in test/ subdirs)."""
    test = pdir / "test"
    for src in sorted(test.rglob(f"{suite}.erl")) if test.is_dir() else []:
        d = src.with_name(f"{suite}_data")
        if d.is_dir():
            return d
    return None


def ct_run_all(prep, log: Path, base_cmd, env, label: str,
               deadline: int = DEADLINES["otp_run"]) -> tuple[dict, str]:
    """Run every Common Test suite of the package as its own run of beamc_ct_runner (it
    halts when its suite is done) and fold the per-case results into one CRATER_RESULT,
    so CT packages are classified like the other runners. `base_cmd()` is the command
    before the runner's arguments: erl/the OTP-kernel executable take them after
    `-extra`, an executable whose entry is the runner takes them directly.

    The runner reports on stderr, which is read on its own so a test's unterminated
    stdout cannot swallow an event line; every case it started must report a result.
    Each run gets its own copy of the suite's data dir (as run_otp_suites.py does), so
    one engine's writes cannot leak into the other's run."""
    if log.exists():
        log.unlink()
    root = log.parent / f"ct-{label}"
    shutil.rmtree(root, ignore_errors=True)
    passed = failed = skipped = 0
    failures: list[str] = []
    cleanup: list[str] = []
    ms, rss, timed_out_all = 0, 0, True
    for suite in prep["modules"]:
        data, priv = root / suite / "data", root / suite / "priv"
        priv.mkdir(parents=True)
        assets = ct_suite_data(prep["pdir"], suite)
        if assets:
            shutil.copytree(assets, data, symlinks=True)
        else:
            data.mkdir()
        base = base_cmd()
        args = ["run", suite, f"{data}/", f"{priv}/", str(CT_CASE_CAP_MS)]
        cmd = base + (["-extra", *args] if "-eval" in map(str, base) else args)
        slog, elog = root / suite / "run.log", root / suite / "events.log"
        out = run(cmd, prep["pdir"], slog, deadline, env, err=elog)
        ms += out["ms"]
        rss = max(rss, out["peak_rss_kb"] or 0)
        timed_out_all = timed_out_all and out["timeout"]
        events = elog.read_text(errors="replace")
        with open(log, "a") as f:
            f.write(slog.read_text(errors="replace"))
            f.write(events)
        reported = set()
        for key, status, detail in CT_RESULT.findall(events):
            reported.add(key)
            if f"{suite}:{key}" in prep.get("ct_skip", ()):
                skipped += 1
            elif status == "pass":
                passed += 1
            elif status in ("skip", "skip_closed_world"):
                skipped += 1
            else:
                failed += 1
                if len(failures) < 5000:
                    failures.append(f"{suite}:{key}: {status} {detail}"[:1000])
        for key in dict.fromkeys(CT_START.findall(events)):
            if key in reported:
                continue
            if f"{suite}:{key}" in prep.get("ct_skip", ()):
                # A manifest-skipped case is a skip however it ended, as above.
                skipped += 1
            else:
                failed += 1
                failures.append(f"{suite}:{key}: started without a result")
        for detail in CT_CLEANUP.findall(events):
            cleanup.append(f"{suite}: {detail}"[:1000])
        why = None
        if CT_DONE not in events:
            why = "timeout" if out["timeout"] else f"exit {out['rc']}"
        elif out["rc"] not in (0, None):
            why = f"exit {out['rc']} after the suite was done"
        if why:
            failed += 1
            tail_text = (events + slog.read_text(errors="replace"))[-300:]
            failures.append(f"{suite}: suite did not finish cleanly ({why}): {tail_text}"[:1000])
    res = {"kind": "ct", "passed": passed, "failed": failed, "skipped": skipped,
           "failures": failures}
    if cleanup:
        res["cleanup_failures"] = cleanup
    summary = f"CRATER_RESULT {json.dumps(res)}\nCRATER_DONE\n"
    with open(log, "a") as f:
        f.write(summary)
    return ({"rc": 0, "timeout": bool(prep["modules"]) and timed_out_all, "ms": ms,
             "peak_rss_kb": rss}, summary)


def boot_script(tools) -> Path:
    """OTP's own boot script of the host installation."""
    boot = Path(tools.otp_root) / "bin" / BOOT_SCRIPT
    if not boot.is_file():
        raise RuntimeError(f"OTP boot script {boot} not found")
    return boot


def kernel_entry(kernel: str, kind: str = "eunit") -> str:
    """The `--entry` of the beamc executable."""
    if kernel == "otp":
        return "init:boot/1"
    return "beamc_ct_runner:main/1" if kind == "ct" else "beamc_crater_entry:main/1"


def run_argv(exe, kernel: str) -> list:
    """The executable's command line. The "otp" kernel boots the script the executable
    carries (the release root on disk is only where OTP's priv directories are), then
    evaluates what the OTP truth run does."""
    if kernel == "otp":
        return [exe, "-boot", "/__beamrt__/bin/start", "-noshell", "-eval", ENTRY_EVAL]
    return [exe]


def beamc_build_and_run(pkg, prep, tools, beamc: Path, runtime: Path, work: Path, label: str,
                        tree_shake: bool = True, otp: dict | None = None,
                        kernel: str = "otp") -> dict:
    bdir = work / (f"beamc-{label}" + ("" if tree_shake else "-noshake"))
    if bdir.exists():
        shutil.rmtree(bdir)
    bdir.mkdir(parents=True)
    exe = bdir / "crater_exe"
    clog = bdir / "compile.log"
    otp_apps = OTP_APPS
    if kernel == "otp":
        # Every module of the OTP applications, and all of erts (init, erl_prim_loader and
        # the other preloaded modules the boot needs): the kernel is the real one.
        otp_beams = [b for d in tools.lib_ebins(otp_apps) for b in sorted(d.glob("*.beam"))
                     if b.name not in OTP_OMIT]
        otp_beams += [b for d in tools.lib_ebins(("erts",)) for b in sorted(d.glob("*.beam"))
                      if b.name not in OTP_OMIT]
    else:
        adapters = native_adapters(tools, work.parent)
        otp_beams = adapters + [b for d in tools.lib_ebins(otp_apps)
                                for b in sorted(d.glob("*.beam")) if b.name not in ADAPTERS_OMIT]
        # Preloaded erts modules backed by beamrt NIFs/entries (prim_file behind
        # file_server/file:read_file, os:cmd's shell init, ...), as beamc_ct_inventory does.
        otp_beams += [d / f"{m}.beam" for d in tools.lib_ebins(("erts",))
                      for m in ERTS_PRELOADED if (d / f"{m}.beam").is_file()]
    extra_dirs = []
    if prep["kind"] == "exunit":
        ex = tools.lib_ebins(ELIXIR_APPS)
        extra_dirs = ex
        otp_beams += [b for d in ex for b in sorted(d.glob("*.beam"))]
    # Package inputs shadow OTP modules of the same name (first occurrence wins).
    seen, inputs = set(), []
    for b in prep["beams"] + otp_beams:
        if b.name not in seen:
            seen.add(b.name)
            inputs.append(b)
    # The package (and its deps) is the API under test: keep every package-side module
    # whole, so behaviour callbacks reached only through supervisors/gen_* survive.
    package_mods = {module_of(b) for b in prep["beams"]} | OTP_BEHAVIOUR_KEEP
    if prep["kind"] == "exunit":
        # Protocol dispatch (`impl_for!`) reaches implementation modules by computed name,
        # e.g. 'Elixir.Enumerable.Stream': keep every implementation of the core protocols.
        package_mods |= {f"Elixir.{p}.*" for p in ELIXIR_PROTOCOLS}
    keep_mods = sorted(set(prep["modules"]) | package_mods | set(pkg.get("keep_modules", [])) |
                       {"beamc_crater_entry", "beamc_crater_rt", "beamc_crater_eunit_listener"} |
                       ({"Elixir.BeamcCraterExUnitFormatter"} if prep["kind"] == "exunit" else set()))
    if prep["kind"] == "ct":
        keep_mods = sorted(set(keep_mods) | set(CT_MODULES) | set(prep.get("ct_hooks", ())))
    cmd = [beamc, "--emit", "exe", "--entry", kernel_entry(kernel, prep["kind"]), "--runtime", runtime,
           "--cache-dir", bdir / "cas", "-o", exe,
           "--tree-shake" if tree_shake else "--no-tree-shake",
           "--keep-module", ",".join(keep_mods)]
    if kernel == "otp":
        cmd += ["--keep-boot", boot_script(tools)]
    keep_apps = list(prep["apps"]) + list(pkg.get("keep_apps", []))
    if keep_apps:
        cmd += ["--keep-app", ",".join(keep_apps)]
    for d in list(prep["app_dirs"]) + list(tools.lib_ebins(otp_apps)) + extra_dirs:
        cmd += ["--app-dir", d]
    cmd += inputs
    c = run(cmd, work, clog, DEADLINES["beamc_compile"])
    rec = {"kernel": kernel, "compile_ok": c["rc"] == 0 and exe.is_file(), "compile_ms": c["ms"],
           "compile_peak_rss_kb": c["peak_rss_kb"], "inputs": len(inputs)}
    if not rec["compile_ok"]:
        text = tail(clog)
        cat = classify_compile(c, text)
        rec.update({"status": cat, "signature": signature(cat, text), "log_tail": text[-1500:]})
        return rec
    size_path = exe
    if tools.strip:
        stripped = bdir / "crater_exe.stripped"
        if subprocess.run([tools.strip, "-o", stripped, exe], capture_output=True).returncode == 0:
            size_path = stripped
    rec["stripped_elf_bytes"] = size_path.stat().st_size
    rlog = bdir / "run.log"
    # code:priv_dir/lib_dir in the executable: OTP apps via the release root, package
    # apps (priv/ NIFs, fixtures) via ERL_LIBS over the build's lib directories.
    # A manifest `extra_env` wins over the defaults; ERL_LIBS is appended to, not replaced.
    run_env = dict(pkg.get("extra_env", {}))
    if tools.otp_root:
        run_env.setdefault("BEAMRT_RELEASE_ROOT", tools.otp_root)
    libs = erl_libs(prep["app_dirs"])
    if run_env.get("ERL_LIBS"):
        libs = [run_env["ERL_LIBS"], *libs]
    if libs:
        run_env["ERL_LIBS"] = os.pathsep.join(libs)
    if prep["kind"] == "ct":
        # Suites start their applications themselves (init_per_suite): the package's
        # ebin directories go on the code path, as for the OTP truth run, so `.app`
        # resource files are found the same way.
        pa = [x for d in prep["app_dirs"] for x in ("-pa", d)]
        argv = (lambda: [exe, "-boot", "/__beamrt__/bin/start", "-noshell", *pa,
                         "-eval", ct_eval(prep.get("ct_hooks", ()))]) \
            if kernel == "otp" else (lambda: [exe])
        r, text = ct_run_all(prep, rlog, argv, scrubbed_env(run_env), label,
                             DEADLINES["beamc_run"])
    else:
        r = run(run_argv(exe, kernel), prep["pdir"], rlog, DEADLINES["beamc_run"],
                scrubbed_env(run_env))
        text = tail(rlog, RESULT_TAIL)
    cat, cnt = classify_run(r, text, pkg["expected_min_tests"])
    if otp is not None:
        cat = align_with_otp(cat, cnt, otp)
    rec.update({"run_ok": cat == "pass", "run_ms": r["ms"], "peak_rss_kb": r["peak_rss_kb"],
                "exit": r["rc"], "status": cat, **cnt})
    if cat != "pass":
        detail = cnt.get("crash") or main_cause(cnt) or text
        rec["signature"] = signature(cat, str(detail))
        rec["log_tail"] = text[-1500:]
    return rec


def erl_libs(app_dirs) -> list[str]:
    """Lib roots for ERL_LIBS: only real `<lib>/<app>/ebin` dirs (crater's own staging dirs
    such as `own_ebin`/`support_ebin` are not apps)."""
    libs = set()
    for d in map(Path, app_dirs):
        if d.name == "ebin" and any(d.glob("*.app")):
            libs.add(str(d.parent.parent))
    return sorted(libs)


def native_adapters(tools, root: Path) -> list[Path]:
    out = root / "native_adapters_ebin"
    if not out.is_dir() or not any(out.glob("*.beam")):
        out.mkdir(parents=True, exist_ok=True)
        srcs = sorted(NATIVE_ADAPTERS.glob("*.erl"))
        r = run([tools.erlc, "-o", out, *srcs], root, root / "native_adapters.log", 300)
        if r["rc"] != 0:
            raise RuntimeError("native adapters failed to compile")
    return sorted(out.glob("*.beam"))


def helper_not_replayed(prep_term: str) -> str | None:
    """Why test_helper.exs side effects were not replayed (None when they were, or when
    there is no helper). The flag is an atom; the message is only a note, since `~p` may
    print it as a list of byte values."""
    if not re.search(r"test_helper_replayed\s*=>\s*false\b", prep_term):
        return None
    m = re.search(r'test_helper_error\s*=>\s*<<"((?:[^"\\]|\\.)*)"', prep_term, re.S)
    return (m.group(1)[:500] if m else None) or "not replayed"


def caveats(rec: dict) -> list[str]:
    """Why a comparable result may not be the engines' fault alone (shown in the report):
    - `otp_retried`: OTP passed only on its retry; beamc has no retry, so a timing-
      sensitive test can fail there for the same reason;
    - `test_helper_not_replayed`: test_helper.exs side effects could not be compiled into
      BeamcCraterTestHelper.run/0, neither engine ran them;
    - `test_helper_failed:<engine>`: the replayed side effects raised on that engine (for
      example code generated at run time, which the closed world cannot load);
    - `ct_cleanup_failed:<engine>`: a Common Test end_per_* callback failed there (the
      cases still count; the cleanup failures are in `<engine>.cleanup_failures`)."""
    out = []
    otp = rec.get("otp") or {}
    if otp.get("first_attempt") and otp.get("status") == "pass":
        out.append("otp_retried")
    if rec.get("test_helper_not_replayed"):
        out.append("test_helper_not_replayed")
    for label in ("otp", "target", "baseline"):
        th = (rec.get(label) or {}).get("test_helper")
        if th not in (None, "ok"):
            out.append(f"test_helper_failed:{label}")
    for label in ("otp", "target", "baseline"):
        if (rec.get(label) or {}).get("cleanup_failures"):
            out.append(f"ct_cleanup_failed:{label}")
    return out


def with_caveats(rec: dict) -> dict:
    flags = caveats(rec)
    if flags:
        rec["caveats"] = flags
    return rec


def run_package(pkg, args, tools, out_dir: Path) -> dict:
    work = Path(args.work) / pkg["id"]
    work.mkdir(parents=True, exist_ok=True)
    log = work / "prep.log"
    if log.exists():
        log.unlink()
    rec = {"id": pkg["id"], "ecosystem": pkg["ecosystem"], "tier": pkg["tier"], "rev": pkg["rev"],
           "repo": pkg["repo"], "expected_min_tests": pkg["expected_min_tests"],
           "has_nif": pkg["has_nif"]}
    t0 = time.monotonic()
    prep = prepare(pkg, work, tools, log)
    if "error" in prep:
        stage = prep["error"]
        text = tail(log)
        rec.update({"status": "upstream_fail" if stage in ("fetch", "host_build") else "adapter_fail",
                    "stage": stage, "signature": signature(stage, text), "log_tail": text[-1500:]})
        return rec
    rec.update({"input_sha256": prep["input_sha256"], "host_build_ms": prep["host_build_ms"],
                "test_modules": len(prep["modules"])})
    if prep.get("test_helper_error"):
        rec["test_helper_not_replayed"] = prep["test_helper_error"]
    olog = work / "otp.log"
    out, text = otp_run(prep, tools, olog)
    ocat, ocnt = classify_run(out, text, pkg["expected_min_tests"])
    flaky = None
    if ocat == "test_fail":
        # Suites with tight timing (bandit's 100 ms read_timeout, wisp's 10 ms receives)
        # fail intermittently on a loaded runner. One retry of the truth run; the first
        # result is kept as evidence, the package is comparable only if the retry passes.
        flaky = {"tests_failed": ocnt.get("tests_failed"),
                 "failure_clusters": ocnt.get("failure_clusters", []),
                 "log": "otp.first.log"}
        olog.replace(work / "otp.first.log")
        out, text = otp_run(prep, tools, olog)
        ocat, ocnt = classify_run(out, text, pkg["expected_min_tests"])
    rec["otp"] = {"status": ocat, "run_ms": out["ms"], "peak_rss_kb": out["peak_rss_kb"], **ocnt}
    if flaky is not None:
        rec["otp"]["first_attempt"] = flaky
    if ocat != "pass":
        rec["otp"]["signature"] = signature(
            ocat, str(ocnt.get("crash") or main_cause(ocnt) or text))
        rec["otp"]["log_tail"] = text[-1500:]
        n = native_run(pkg, prep["pdir"], tools, work / "native.log")
        rec["native"] = {"rc": n["rc"], "timeout": n["timeout"], "run_ms": n["ms"]}
        rec["status"] = "adapter_fail" if n["rc"] == 0 else "upstream_fail"
        rec["signature"] = rec["otp"]["signature"].replace(ocat, rec["status"], 1)
        if not (rec["status"] == "adapter_fail" and ocat == "test_fail"):
            return with_caveats(rec)
        # The generated entry ran on OTP but some tests fail only there: the package stays
        # adapter_fail (not comparable), yet beamc still runs so its per-test failures can
        # be read against OTP's instead of leaving the package unmeasured.
        res = beamc_build_and_run(pkg, prep, tools, Path(args.beamc), Path(args.runtime),
                                  work, "target", otp=None, kernel=args.kernel)
        rec["target"] = res
        rec["wall_ms"] = int((time.monotonic() - t0) * 1000)
        return with_caveats(rec)
    rec["comparable"] = True
    builds = [("target", Path(args.beamc), Path(args.runtime))]
    if args.baseline_beamc:
        builds.append(("baseline", Path(args.baseline_beamc), Path(args.baseline_runtime)))
    for label, beamc, runtime in builds:
        res = beamc_build_and_run(pkg, prep, tools, beamc, runtime, work, label, otp=rec["otp"],
                                  kernel=args.kernel)
        if res["status"] in ("undef", "beamc_compile_error") and args.treeshake_diagnose:
            diag = beamc_build_and_run(pkg, prep, tools, beamc, runtime, work, label,
                                       tree_shake=False, otp=rec["otp"], kernel=args.kernel)
            res["treeshake_suspect"] = diag["status"] == "pass"
        res.pop("log_tail", None) if res["status"] == "pass" else None
        rec[label] = res
    rec["status"] = rec["target"]["status"]
    rec["wall_ms"] = int((time.monotonic() - t0) * 1000)
    with_caveats(rec)
    if not args.keep_work:
        for sub in ("src",):
            force_rmtree(work / sub)
    return rec


def atomic_write(path: Path, data) -> None:
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True))
    os.replace(tmp, path)


# --------------------------------------------------------------------------- CLI

def cmd_validate(args) -> int:
    pkgs = load_manifest(Path(args.manifest))
    by = {}
    for p in pkgs:
        by.setdefault((p["ecosystem"], p["tier"]), 0)
        by[(p["ecosystem"], p["tier"])] += 1
    print(json.dumps({f"{e}/{t}": n for (e, t), n in sorted(by.items())}, indent=1))
    return 0


def cmd_plan(args) -> int:
    pkgs = load_manifest(Path(args.manifest))
    only = parse_packages_arg(args.packages, {p["id"] for p in pkgs})
    if args.mode not in ("check-only", "ab-compare"):
        raise ValueError("mode must be check-only or ab-compare")
    for r, empty in ((args.target_ref, False), (args.baseline_ref, True)):
        if r is not None:
            validate_ref(r, allow_empty=empty)
    if args.mode == "ab-compare" and not args.baseline_ref:
        raise ValueError("ab-compare requires baseline_ref")
    plan = make_plan(pkgs, args.ecosystem, args.tier, only, args.shards, args.mode)
    plan["target_ref"] = args.target_ref
    plan["baseline_ref"] = args.baseline_ref or None
    atomic_write(Path(args.output), plan)
    if args.matrix_output:
        Path(args.matrix_output).write_text(json.dumps([s["index"] for s in plan["shards"]]))
    print(json.dumps({"packages": len(plan["packages"]), "shards": len(plan["shards"])}))
    return 0


def resolve_run_paths(args) -> None:
    """Child processes run with cwd set to per-package work dirs: make every path absolute."""
    for k in ("beamc", "runtime", "baseline_beamc", "baseline_runtime", "work", "output", "plan"):
        v = getattr(args, k, None)
        if v:
            setattr(args, k, str(Path(v).resolve()))


def cmd_run(args) -> int:
    resolve_run_paths(args)
    t_start = time.monotonic()
    pkgs = {p["id"]: p for p in load_manifest(Path(args.manifest))}
    plan = json.loads(Path(args.plan).read_text())
    shard = next(s for s in plan["shards"] if s["index"] == args.shard)
    tools = Tools(args)
    out = Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    doc = {"shard": args.shard, "mode": plan["mode"], "results": [], "otp_release": None,
           "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    doc["otp_release"] = erl_value(tools.erl, "erlang:system_info(otp_release)", check=False)
    atomic_write(out, doc)
    for pid in shard["packages"]:
        print(f"[crater] {pid} ...", flush=True)
        left = None if not args.shard_budget_sec else args.shard_budget_sec - (time.monotonic() - t_start)
        if left is not None and left < args.min_package_sec:
            rec = {"id": pid, "ecosystem": pkgs[pid]["ecosystem"], "status": "timeout",
                   "detail": "shard_budget_exhausted",
                   "signature": "timeout: shard_budget_exhausted"}
            doc["results"].append(rec)
            atomic_write(out, doc)
            print(f"[crater] {pid}: timeout (shard budget exhausted)", flush=True)
            continue
        try:
            rec = run_package(pkgs[pid], args, tools, out.parent)
        except Exception as e:  # never lose the rest of the shard
            rec = {"id": pid, "ecosystem": pkgs[pid]["ecosystem"], "status": "adapter_fail",
                   "signature": f"adapter_fail: runner exception {type(e).__name__}: {e}"[:200]}
        doc["results"].append(rec)
        atomic_write(out, doc)
        print(f"[crater] {pid}: {rec['status']}", flush=True)
    doc["finished"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    atomic_write(out, doc)
    return 0


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--manifest", default=str(MANIFEST))
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("validate")
    p = sub.add_parser("plan")
    p.add_argument("--mode", default="check-only")
    p.add_argument("--ecosystem", default="all", choices=("all", *ECOSYSTEMS))
    p.add_argument("--tier", default="smoke", choices=TIERS)
    p.add_argument("--shards", type=int, default=1)
    p.add_argument("--packages", default=None)
    p.add_argument("--target-ref", default=None)
    p.add_argument("--baseline-ref", default=None)
    p.add_argument("--output", required=True)
    p.add_argument("--matrix-output", default=None)
    r = sub.add_parser("run")
    r.add_argument("--plan", required=True)
    r.add_argument("--shard", type=int, default=0)
    r.add_argument("--beamc", required=True)
    r.add_argument("--runtime", required=True)
    r.add_argument("--baseline-beamc", default=None)
    r.add_argument("--baseline-runtime", default=None)
    r.add_argument("--work", required=True)
    r.add_argument("--output", required=True)
    r.add_argument("--kernel", default="otp", choices=KERNELS,
                   help="how the beamc executable gets its kernel: 'otp' boots stock OTP "
                        "from the executable (default), 'adapters' uses the stand-ins of "
                        "tools/otp_suites/native_adapters")
    r.add_argument("--treeshake-diagnose", action="store_true")
    r.add_argument("--keep-work", action="store_true")
    r.add_argument("--shard-budget-sec", type=int, default=0,
                   help="total wall budget for the shard; packages that cannot start with at "
                        "least --min-package-sec left are recorded as timeout")
    r.add_argument("--min-package-sec", type=int, default=600)
    args = ap.parse_args(argv)
    try:
        return {"validate": cmd_validate, "plan": cmd_plan, "run": cmd_run}[args.cmd](args)
    except (ManifestError, ValueError) as e:
        print(f"crater: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
