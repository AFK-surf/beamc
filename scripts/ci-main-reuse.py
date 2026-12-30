#!/usr/bin/env python3
"""Fail-open planner for reusing green same-tree pull_request runs on push: main.

Determines, per job, whether a push to `main` can safely skip re-running jobs
whose exact `HEAD^{tree}` already passed in a completed, same-repository
`pull_request` workflow run where:
  1. `head_commit.tree_id == git rev-parse HEAD^{tree}` (exact match),
  2. the PR job actually checked out that exact tree on `base=main`
     (verified by the `"Exact PR head tree on main"` step completing with
     `conclusion == "success"`), and
  3. every required test/gate step genuinely executed with
     `conclusion == "success"` (never `skipped` or `continue-on-error` failure).

The Wasm path filter is also reusable when every gate was skipped and a
complete comparison excludes Wasm changes since the previous main commit.
That commit must have saved the cache or passed all Wasm gates on its
exact tree. The Cargo freshness gate still applies.

For `ci.yml` jobs that populate main Cargo caches keyed by commit (`check`,
`check-aarch64`, `wasm`), skipping additionally requires that the newest
`refs/heads/main` cache `{prefix}{RUST_CACHEKEY}-{CARGO_LOCK_HASH}-<sha>` is
still warm for this push: `<sha>` is the pushed commit itself, or an ancestor
from which the compare API lists no change to that job's Rust build inputs.
A skipped job saves no cache. When a same-repo PR run passed every required
step on the exact tree and the only reason not to skip is a proven-stale main
cache (complete `ahead` compare listing a Rust build input change), the
planner emits `warm_check` / `warm_check_aarch64` / `warm_wasm` so `push: main`
compiles and saves the warm cache without re-running tests or gates. Missing
caches, path-filter-only Wasm skips, incomplete compares, unmatched trees, and
API errors all fail open to a full run (`skip=false`, `warm=false`).

Any API error, timeout, exhausted wall-clock budget, missing input, git error,
or unexpected payload fails open (outputs `false` for all affected jobs) and
exits 0.
"""

from __future__ import annotations

import argparse
from datetime import datetime
import json
import os
import re
import subprocess
import sys
import time
from typing import Any, Callable
import urllib.error
import urllib.parse
import urllib.request


CI_WORKFLOW = "ci.yml"
BENCH_WORKFLOW = "bench.yml"
MACHEV_WORKFLOW = "machev-probe.yml"
LINKREST_WORKFLOW = "linkrest-a64.yml"

EXACT_TREE_STEP = "Exact PR head tree on main"
CHECK_VERIFY_ENCODED_STEP = (
    "verify_encoded mutation check (fixtures, x86-64 / AArch64 / macOS AArch64; any escape fails)"
)

CI_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip_check": {
        "job_name": "check",
        "required_steps": (
            EXACT_TREE_STEP,
            "Aeneas subset gate (beamc-core)",
            "Boxed-layout SSOT gate (beamrt)",
            "CUT-SWITCH is set only by --certified --cut-switch",
            "Test CI main reuse planner",
            "Test and clippy",
            "F0 trace (the non-extracted inputs of proofs/BeamcProofs/Top/F0/RunData.lean) matches a fresh run",
            CHECK_VERIFY_ENCODED_STEP,
        ),
        "cache_prefix": "ci-check-v8-Linux-nodebug-",
        "inputs": "check",
    },
    "skip_check_aarch64": {
        "job_name": "check-aarch64",
        "required_steps": (
            EXACT_TREE_STEP,
            "Install x86-64 binutils, and clippy",
            "Test",
            "Network, TLS and release tests against OTP 29",
        ),
        "cache_prefix": "ci-check-aarch64-v7-Linux-nodebug-",
        "inputs": "check",
    },
    "skip_wasm": {
        "job_name": "wasm",
        "required_steps": (
            EXACT_TREE_STEP,
            "Build compiler and runtimes",
            "Wasm gates without a timing bound (runtime fixtures, on-load, dist kill, OTP boot, BIF errors, on-load NIF window, standard_error, corpus, host ABI, out of memory)",
            "JS host package on Node 22 and 24, Bun, workerd, Chromium, WebKit and Firefox, and over HTTP",
            "Wasm crypto subset gate",
            "Single-scheduler latency and frozen-clock gate",
        ),
        "cache_prefix": "ci-wasm-v5-Linux-",
        "inputs": "wasm",
    },
}

BENCH_EXACT_TREE_STEPS = (
    EXACT_TREE_STEP,
    "Build head beamc (release) and libbeamrt.a (runtime)",
    "Run benchmark suite (size, compile speed, runtime speed)",
)

BENCH_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip_bench_x86_64": {
        "job_name": "Bench (linux-x86_64)",
        "required_steps": BENCH_EXACT_TREE_STEPS,
    },
    "skip_bench_aarch64": {
        "job_name": "Bench (linux-aarch64)",
        "required_steps": BENCH_EXACT_TREE_STEPS,
    },
}

MACHEV_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip": {
        "job_name": "machev-probe",
        "required_steps": (
            EXACT_TREE_STEP,
            "Probe and check",
            "x-entry probe and check",
            "applyMfaPacked past x15 probe and check (C25, sfxx)",
            "Crossings between compiled code and the runtime (U-RT-EVENTS)",
            "Nested-binary collection check",
        ),
    },
}

LINKREST_RUN_STEP = "The link of libbeamrt.a, done again"

LINKREST_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip": {
        "job_name": "linkrest-aarch64",
        "required_steps": (
            EXACT_TREE_STEP,
            LINKREST_RUN_STEP,
            "Crossings between compiled code and the runtime",
        ),
    },
}

MODE_SPECS: dict[str, tuple[str, dict[str, dict[str, Any]]]] = {
    "ci": (CI_WORKFLOW, CI_JOB_SPECS),
    "bench": (BENCH_WORKFLOW, BENCH_JOB_SPECS),
    "machev": (MACHEV_WORKFLOW, MACHEV_JOB_SPECS),
    "linkrest": (LINKREST_WORKFLOW, LINKREST_JOB_SPECS),
}

def job_test_steps(mode: str, output_key: str) -> tuple[str, ...]:
    """The full job's success steps, without the exact-tree reuse prerequisite."""
    _, specs = MODE_SPECS[mode]
    return tuple(step for step in specs[output_key]["required_steps"] if step != EXACT_TREE_STEP)


# What a change must touch to make a job's Cargo cache stale: the workspace sources and
# manifests, the toolchain, the Cargo configuration, and (check jobs) the files outside
# crates/ that crate sources `include_bytes!`/`include_str!` (by a literal path or by
# `concat!(env!("CARGO_MANIFEST_DIR"), "...")`) or tests read via a manifest-relative path:
# test-ci-main-reuse.py checks this list against the sources. The wasm job builds one
# test target, WASM_TEST_FILE: the other paths its `wasm-paths` step ignores are not its inputs.
RUST_INPUT_PREFIXES: tuple[str, ...] = ("crates/", ".cargo/")
RUST_INPUT_FILES: tuple[str, ...] = (
    "Cargo.toml",
    "Cargo.lock",
    "rust-toolchain",
    "rust-toolchain.toml",
    "scripts/ci-prune-cargo-target.sh",
    "scripts/ci-rustc-unit-incremental.sh",
)
CHECK_EXTRA_INPUT_FILES: tuple[str, ...] = (
    "js/beamc-wasm/src/abi.ts",
    "proofs/BeamcProofs/Sim/MachEv.lean",
    "proofs/BeamcProofs/Sim/MachToIsa/A64GrowMachEv.lean",
    "proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.lean",
    "proofs/BeamcProofs/Sim/MachToIsa/X86GrowSite.lean",
    "proofs/BeamcProofs/Spec/F0Builtins.lean",
    "proofs/BeamcProofs/Top/F0/CompiledData.lean",
    "proofs/BeamcProofs/Top/F0/CompiledDataLit.lean",
    "proofs/BeamcProofs/Top/MakeFunData.lean",
    "proofs/BeamcProofs/Top/R10/CompiledData.lean",
    "proofs/BeamcProofs/Top/R10/OrderData.lean",
    "proofs/BeamcProofs/Top/R10/SaveSlotData.lean",
    "tests/fixtures/arith.beam",
    "tests/fixtures/certified_shadowed/code.beam",
    "tests/fixtures/data_ops.beam",
    "tests/fixtures/f0/f0.beam",
    "tests/fixtures/proc_ring.beam",
    "tests/fixtures/stage/cv_cut_send.beam",
    "tests/fixtures/stage/cv_swap.beam",
    "tests/fixtures/stage/cv_yreg.beam",
)
WASM_TEST_FILE = "crates/beamc-oracle/tests/overflow_checks.rs"
WASM_IGNORED_PREFIXES: tuple[str, ...] = (
    "crates/beamc-bench/",
    "crates/beamc-core/tests/",
    "crates/beamc-oracle/tests/",
    "crates/beamc-wasm-abi/tests/",
)

# GitHub's compare API lists at most 300 files: a list that long may be cut short.
COMPARE_FILES_LIMIT = 300

_SHA1_RE = re.compile(r"^[0-9a-f]{40}$")


class BudgetExceededError(TimeoutError):
    """Raised when the global wall-clock budget is exhausted."""


def log(msg: str) -> None:
    print(f"[ci-main-reuse] {msg}", file=sys.stderr)


def git_head_tree(cwd: str | None = None) -> str | None:
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "HEAD^{tree}"],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
            timeout=15,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        log(f"git rev-parse HEAD^{{tree}} failed: {exc}")
        return None
    if proc.returncode != 0:
        log(f"git rev-parse HEAD^{{tree}} exited {proc.returncode}: {proc.stderr.strip()}")
        return None
    tree = proc.stdout.strip()
    if not _SHA1_RE.match(tree):
        log(f"invalid HEAD^{{tree}} value: {tree!r}")
        return None
    return tree


def make_github_get_json(
    api_base: str,
    token: str,
    timeout: float,
    *,
    budget: float = 45.0,
    clock: Callable[[], float] = time.monotonic,
    opener: Callable[..., Any] = urllib.request.urlopen,
) -> Callable[[str], Any]:
    base = api_base.rstrip("/")
    deadline = clock() + max(0.0, budget)

    def get_json(path: str) -> Any:
        remaining = deadline - clock()
        if remaining <= 0:
            raise BudgetExceededError("global wall-clock budget exhausted")
        req_timeout = min(timeout, remaining)
        url = f"{base}{path}"
        req = urllib.request.Request(
            url,
            headers={
                "Accept": "application/vnd.github+json",
                "Authorization": f"Bearer {token}",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": "beamc-ci-main-reuse",
            },
            method="GET",
        )
        with opener(req, timeout=req_timeout) as resp:
            body = resp.read().decode("utf-8")
            return json.loads(body)

    return get_json


def is_matching_pr_run(run: Any, repo: str, head_tree: str) -> bool:
    if not isinstance(run, dict):
        return False
    if run.get("event") != "pull_request":
        return False
    if run.get("status") != "completed":
        return False
    if run.get("conclusion") != "success":
        return False
    head_repo = run.get("head_repository")
    if not isinstance(head_repo, dict) or head_repo.get("full_name") != repo:
        return False
    head_commit = run.get("head_commit")
    if not isinstance(head_commit, dict) or head_commit.get("tree_id") != head_tree:
        return False
    run_id = run.get("id")
    if not isinstance(run_id, int) or isinstance(run_id, bool):
        return False
    return True


def job_verified(jobs: Any, job_name: str, required_steps: tuple[str, ...],
                 *, skipped: tuple[str, ...] = ()) -> bool:
    if not isinstance(jobs, list):
        return False
    for job in jobs:
        if not isinstance(job, dict) or job.get("name") != job_name:
            continue
        if job.get("status") != "completed" or job.get("conclusion") != "success":
            continue
        steps = job.get("steps")
        if not isinstance(steps, list):
            continue
        step_results: dict[str, list[tuple[Any, Any]]] = {}
        for step in steps:
            if isinstance(step, dict) and isinstance(step.get("name"), str):
                step_results.setdefault(step["name"], []).append(
                    (step.get("status"), step.get("conclusion"))
                )
        if all(
            req in step_results
            and all(st == "completed" and conc == ("skipped" if req in skipped else "success")
                    for st, conc in step_results[req])
            for req in (*required_steps, *skipped)
        ):
            return True
    return False


WASM_PATH_STEP = "Check whether the PR needs Wasm tests"


def is_unit_test_rs(path: str) -> bool:
    """Strictly #[cfg(test)] unit-test modules (`crates/**/tests.rs`)."""
    return path.startswith("crates/") and path.endswith("/tests.rs")


def outside_wasm(path: str) -> bool:
    """Conservative subset of wasm-paths. Unknown files (including new scripts) run."""
    if path == WASM_TEST_FILE:
        return False
    if is_unit_test_rs(path):
        return True
    return path.startswith((*WASM_IGNORED_PREFIXES, "tools/machev-probe/", "docs/", "proofs/",
                            "tests/fixtures/f0/", "scripts/stage-")) or path in {
        ".github/workflows/machev-probe.yml", ".github/workflows/linkrest-a64.yml",
        ".github/workflows/bench.yml", ".github/workflows/release.yml",
        ".github/workflows/crater.yml", ".github/workflows/f0-trace.yml",
        "scripts/ci-main-reuse.py", "scripts/test-ci-main-reuse.py", "scripts/ci-bench.py",
        "scripts/test-ci-cargo-mtime.py", "scripts/check-aeneas-subset.sh",
        "scripts/check-beamrt-ssot.sh", "scripts/orch-check.sh",
        "scripts/pr-conflict-dispatch.py",
    }


def is_rust_input(path: str, inputs: str) -> bool:
    """Whether a change to `path` makes the `inputs` ("check" or "wasm") Cargo cache stale."""
    if inputs == "wasm" and path != WASM_TEST_FILE and (path.startswith(WASM_IGNORED_PREFIXES) or is_unit_test_rs(path)):
        return False
    if path.startswith(RUST_INPUT_PREFIXES) or path in RUST_INPUT_FILES:
        return True
    return inputs == "check" and path in CHECK_EXTRA_INPUT_FILES


def latest_main_cache_sha(
    caches_payload: Any,
    prefix: str,
    rust_cachekey: str,
    cargo_lock_hash: str,
) -> str | None:
    """The commit of the newest `refs/heads/main` cache `{prefix}{rust}-{lock}-<sha>`."""
    if not rust_cachekey or not cargo_lock_hash:
        return None
    if not isinstance(caches_payload, dict):
        return None
    caches = caches_payload.get("actions_caches")
    if not isinstance(caches, list):
        return None
    key_re = re.compile(re.escape(f"{prefix}{rust_cachekey}-{cargo_lock_hash}-") + r"([0-9a-f]{40})")
    newest: tuple[datetime, str] | None = None
    for entry in caches:
        if not isinstance(entry, dict) or entry.get("ref") != "refs/heads/main":
            continue
        key = entry.get("key")
        created = entry.get("created_at")
        if not isinstance(key, str) or not isinstance(created, str):
            continue
        match = key_re.fullmatch(key)
        if not match:
            continue
        try:
            when = datetime.fromisoformat(created.replace("Z", "+00:00"))
        except ValueError:
            continue
        if when.tzinfo is None:
            continue
        if newest is None or when > newest[0]:
            newest = (when, match[1])
    return newest[1] if newest else None


def compare_changed_paths(compare_payload: Any) -> list[str] | None:
    """Every path (both sides of renames) changed from base to head, or None when the
    payload does not show head strictly ahead of base with a complete file list."""
    if not isinstance(compare_payload, dict) or compare_payload.get("status") != "ahead":
        return None
    files = compare_payload.get("files")
    if not isinstance(files, list) or len(files) >= COMPARE_FILES_LIMIT:
        return None
    paths: list[str] = []
    for entry in files:
        if not isinstance(entry, dict) or not isinstance(entry.get("filename"), str):
            return None
        if entry.get("status") not in ("added", "modified", "removed", "renamed", "changed", "copied"):
            return None
        if not entry["filename"]:
            return None
        paths.append(entry["filename"])
        previous = entry.get("previous_filename")
        if entry["status"] == "renamed" or "previous_filename" in entry:
            if not isinstance(previous, str) or not previous:
                return None
            paths.append(previous)
    return paths


def cache_is_fresh(
    cached_sha: str | None,
    head_sha: str,
    changed_paths: Callable[[str], list[str] | None],
    inputs: str,
) -> bool:
    """Whether the main cache of `cached_sha` holds this push's build of the `inputs` job.
    `changed_paths(cached_sha)` gives the paths changed up to `head_sha` (None: unknown)."""
    if not cached_sha or not _SHA1_RE.match(cached_sha) or not _SHA1_RE.match(head_sha):
        return False
    if cached_sha == head_sha:
        return True
    paths = changed_paths(cached_sha)
    if paths is None:
        return False
    return not any(is_rust_input(p, inputs) for p in paths)


def fetch_run_jobs(
    get_json: Callable[[str], Any],
    repo: str,
    run_id: int,
    max_pages: int = 5,
) -> list[dict[str, Any]]:
    all_jobs: list[dict[str, Any]] = []
    for page in range(1, max_pages + 1):
        path = f"/repos/{repo}/actions/runs/{run_id}/jobs?filter=latest&per_page=100&page={page}"
        payload = get_json(path)
        if not isinstance(payload, dict):
            raise ValueError(f"unexpected jobs payload type for run {run_id}")
        jobs = payload.get("jobs")
        if not isinstance(jobs, list):
            raise ValueError(f"missing jobs list for run {run_id}")
        all_jobs.extend(j for j in jobs if isinstance(j, dict))
        total = payload.get("total_count")
        if len(jobs) < 100 or (isinstance(total, int) and len(all_jobs) >= total):
            break
    return all_jobs


def outside_linkrest(path: str) -> bool:
    """Conservative: only known non-input paths skip linkrest-aarch64 on push: main."""
    if not path:
        return False
    if is_unit_test_rs(path) or path.startswith(("crates/beamc-bench/", "crates/beamrt/tests/", "proofs/", "docs/", "scripts/stage-")):
        return True
    if path in ("scripts/image-diff.py", "scripts/rust_debug.py", "scripts/orch-check.sh"):
        return True
    if path.startswith("scripts/orch-") and path.endswith(".py"):
        return True
    if path.startswith(("crates/", "tools/machev-probe/", "scripts/", "Cargo.")):
        return False
    if path == ".github/workflows/linkrest-a64.yml":
        return False
    if path.startswith(".github/workflows/") and path.endswith((".yml", ".yaml")):
        return True
    return path.endswith(".md")


def plan_linkrest_push_paths(
    repo: str,
    head_sha: str,
    get_json: Callable[[str], Any],
    *,
    max_push_runs: int = 20,
    max_anchor_runs: int = 10,
) -> bool:
    """Skip linkrest-aarch64 on push: main only when every path changed since the
    newest completed push: main run that passed the full linkrest job is
    strictly outside its inputs (so concurrency-cancelled pushes are never skipped)."""
    if not _SHA1_RE.match(head_sha):
        log("linkrest push paths: missing or invalid head_sha; fail-open")
        return False
    runs_path = (
        f"/repos/{repo}/actions/workflows/{urllib.parse.quote(LINKREST_WORKFLOW, safe='')}/runs"
        f"?branch=main&event=push&status=success&per_page={max_push_runs}"
    )
    try:
        runs_payload = get_json(runs_path)
    except Exception as exc:
        log(f"linkrest push paths: failed to list push runs: {exc}; fail-open")
        return False
    if not isinstance(runs_payload, dict) or not isinstance(runs_payload.get("workflow_runs"), list):
        log("linkrest push paths: unexpected workflow_runs payload; fail-open")
        return False
    anchor_sha: str | None = None
    required_steps = job_test_steps("linkrest", "skip")
    checked = 0
    for run in runs_payload["workflow_runs"]:
        if checked >= max_anchor_runs:
            break
        if not isinstance(run, dict):
            continue
        if (
            run.get("event") != "push"
            or run.get("head_branch") != "main"
            or run.get("status") != "completed"
            or run.get("conclusion") != "success"
        ):
            continue
        run_id = run.get("id")
        cand_sha = run.get("head_sha")
        if (
            not isinstance(run_id, int)
            or isinstance(run_id, bool)
            or not isinstance(cand_sha, str)
            or not _SHA1_RE.match(cand_sha)
            or cand_sha == head_sha
        ):
            continue
        checked += 1
        try:
            jobs = fetch_run_jobs(get_json, repo, run_id)
        except BudgetExceededError as exc:
            log(f"linkrest push paths: budget exhausted fetching jobs for run {run_id}: {exc}; fail-open")
            return False
        except Exception as exc:
            log(f"linkrest push paths: failed to fetch jobs for run {run_id}: {exc}; trying older run")
            continue
        if job_verified(jobs, "linkrest-aarch64", required_steps):
            anchor_sha = cand_sha
            break
    if anchor_sha is None:
        log("linkrest push paths: no completed main push run verified linkrest-aarch64; fail-open")
        return False
    compare_path = f"/repos/{repo}/compare/{anchor_sha}...{head_sha}"
    try:
        paths = compare_changed_paths(get_json(compare_path))
    except Exception as exc:
        log(f"linkrest push paths: failed to compare {anchor_sha}...{head_sha}: {exc}; fail-open")
        return False
    if not paths:
        log(f"linkrest push paths: no complete file list for {anchor_sha}...{head_sha}; fail-open")
        return False
    if all(outside_linkrest(p) for p in paths):
        log(f"skip=true (no linkrest inputs changed between anchor {anchor_sha} and {head_sha})")
        return True
    log(f"skip=false (linkrest input changed between anchor {anchor_sha} and {head_sha})")
    return False


def warm_output_key(skip_key: str) -> str:
    if not skip_key.startswith("skip_"):
        raise ValueError(f"expected skip_* output key, got {skip_key!r}")
    return "warm_" + skip_key[len("skip_"):]


def default_outputs(mode: str) -> dict[str, bool]:
    _, job_specs = MODE_SPECS[mode]
    outputs: dict[str, bool] = {key: False for key in job_specs}
    if mode == "ci":
        for key in job_specs:
            outputs[warm_output_key(key)] = False
    return outputs


def plan_reuse(
    mode: str,
    repo: str,
    head_tree: str | None,
    get_json: Callable[[str], Any],
    *,
    rust_cachekey: str = "",
    cargo_lock_hash: str = "",
    head_sha: str = "",
    before_sha: str = "",
    allow_linkrest_push_paths: bool = False,
    max_runs: int = 50,
    max_matched_runs: int = 10,
) -> dict[str, bool]:
    if mode not in MODE_SPECS:
        raise ValueError(f"unknown mode: {mode}")
    workflow_file, job_specs = MODE_SPECS[mode]
    outputs = default_outputs(mode)

    if not repo or "/" not in repo:
        log("missing or invalid repo; fail-open")
        return outputs
    if not head_tree or not _SHA1_RE.match(head_tree):
        log("missing or invalid head_tree; fail-open")
        return outputs

    runs_path = (
        f"/repos/{repo}/actions/workflows/{urllib.parse.quote(workflow_file, safe='')}/runs"
        f"?event=pull_request&status=success&per_page={max_runs}"
    )
    try:
        runs_payload = get_json(runs_path)
    except Exception as exc:
        log(f"failed to list workflow runs for {workflow_file}: {exc}; fail-open")
        return outputs

    if not isinstance(runs_payload, dict) or not isinstance(runs_payload.get("workflow_runs"), list):
        log(f"unexpected workflow_runs payload for {workflow_file}; fail-open")
        return outputs

    matched_runs = [
        run for run in runs_payload["workflow_runs"]
        if is_matching_pr_run(run, repo, head_tree)
    ][:max_matched_runs]

    if not matched_runs:
        log(f"no green same-repo PR run matched tree {head_tree} for {workflow_file}; running full")
        if mode == "linkrest" and allow_linkrest_push_paths:
            outputs["skip"] = plan_linkrest_push_paths(repo, head_sha, get_json)
        return outputs

    log(
        f"found {len(matched_runs)} matching green PR run(s) for {workflow_file} tree {head_tree}: "
        + ", ".join(str(r["id"]) for r in matched_runs)
    )

    full_verified_jobs: dict[str, int] = {}
    wasm_paths_run: int | None = None
    for run in matched_runs:
        if len(full_verified_jobs) == len(job_specs):
            break
        run_id = run["id"]
        try:
            jobs = fetch_run_jobs(get_json, repo, run_id)
        except BudgetExceededError as exc:
            log(f"budget exhausted while fetching jobs for run {run_id}: {exc}; fail-open")
            return default_outputs(mode)
        except Exception as exc:
            log(f"failed to fetch jobs for run {run_id}: {exc}; trying next matched run")
            continue
        for out_key, spec in job_specs.items():
            if out_key in full_verified_jobs:
                continue
            if job_verified(jobs, spec["job_name"], spec["required_steps"]):
                full_verified_jobs[out_key] = run_id
            elif out_key == "skip_wasm" and job_verified(
                jobs, "wasm", (EXACT_TREE_STEP, WASM_PATH_STEP),
                skipped=tuple(step for step in spec["required_steps"] if step != EXACT_TREE_STEP),
            ):
                wasm_paths_run = run_id

    verified_jobs: dict[str, int] = dict(full_verified_jobs)
    if mode != "ci":
        for out_key in job_specs:
            if out_key in verified_jobs:
                outputs[out_key] = True
                log(f"{out_key}=true (verified by PR run {verified_jobs[out_key]})")
            elif mode == "linkrest" and allow_linkrest_push_paths and plan_linkrest_push_paths(repo, head_sha, get_json):
                outputs[out_key] = True
            else:
                log(f"{out_key}=false (no matched run verified all required steps)")
        return outputs

    # Prefer a full verification if any matched run supplied one.
    paths_only = wasm_paths_run is not None and "skip_wasm" not in full_verified_jobs
    if wasm_paths_run is not None:
        verified_jobs.setdefault("skip_wasm", wasm_paths_run)

    # CI mode: the newest main Cargo cache of each cache-bearing job must already hold
    # this push's build (see cache_is_fresh); otherwise the job runs and saves one.
    compared: dict[str, list[str] | None] = {}

    def changed_paths(base_sha: str) -> list[str] | None:
        # One compare per cached commit, shared by the jobs whose caches hold the same one.
        if base_sha not in compared:
            path = f"/repos/{repo}/compare/{base_sha}...{head_sha}"
            try:
                compared[base_sha] = compare_changed_paths(get_json(path))
            except Exception as exc:
                log(f"failed to compare {base_sha}...{head_sha}: {exc}; fail-open")
                compared[base_sha] = None
            if compared[base_sha] is None:
                log(f"no complete file list for {base_sha}...{head_sha}; fail-open")
        return compared[base_sha]

    def previous_main_verified(cached_sha: str) -> bool:
        # A fully tested PR may have advanced main without writing a new Cargo cache.
        # Require its exact tree and real gates. Never chain two path-only skips.
        if not _SHA1_RE.fullmatch(before_sha):
            return False
        # Only a main job that reached the save step can supply this cache.
        if before_sha == cached_sha:
            paths = changed_paths(before_sha)
            return paths is not None and bool(paths) and all(outside_wasm(p) for p in paths)
        try:
            diff = get_json(f"/repos/{repo}/compare/{before_sha}...{head_sha}")
            paths = compare_changed_paths(diff)
            if not paths or not all(outside_wasm(p) for p in paths):
                return False
            base = diff["base_commit"]
            tree = base["commit"]["tree"]["sha"]
            if base["sha"] != before_sha or not isinstance(tree, str) or not _SHA1_RE.fullmatch(tree):
                return False
            for run in runs_payload["workflow_runs"]:
                if is_matching_pr_run(run, repo, tree):
                    jobs = fetch_run_jobs(get_json, repo, run["id"])
                    if job_verified(jobs, "wasm", CI_JOB_SPECS["skip_wasm"]["required_steps"]):
                        log(f"previous main {before_sha} passed Wasm in PR run {run['id']}")
                        return True
                    return False
        except Exception as exc:
            log(f"cannot verify previous main Wasm gates: {exc}; fail-open")
        return False

    for out_key, spec in job_specs.items():
        if out_key not in verified_jobs:
            log(f"{out_key}=false (no matched run verified job {spec['job_name']!r})")
            continue

        prefix = spec.get("cache_prefix")
        if prefix is None:
            outputs[out_key] = True
            log(f"{out_key}=true (verified by PR run {verified_jobs[out_key]}; no cache gate)")
            continue

        if not rust_cachekey or not cargo_lock_hash or not _SHA1_RE.match(head_sha):
            log(f"{out_key}=false (missing rust_cachekey/cargo_lock_hash or invalid head_sha; fail-open)")
            continue

        key_prefix = f"{prefix}{rust_cachekey}-{cargo_lock_hash}-"
        cache_path = (
            f"/repos/{repo}/actions/caches"
            f"?ref={urllib.parse.quote('refs/heads/main', safe='')}"
            f"&key={urllib.parse.quote(key_prefix, safe='')}"
            f"&sort=created_at&direction=desc&per_page=20"
        )
        try:
            caches_payload = get_json(cache_path)
        except BudgetExceededError as exc:
            log(f"{out_key}=false (budget exhausted querying caches for {key_prefix!r}: {exc}; fail-open)")
            return default_outputs(mode)
        except Exception as exc:
            log(f"{out_key}=false (failed to query caches for {key_prefix!r}: {exc}; fail-open)")
            continue

        cached_sha = latest_main_cache_sha(caches_payload, prefix, rust_cachekey, cargo_lock_hash)
        if cached_sha is None:
            log(f"{out_key}=false (PR run {verified_jobs[out_key]} passed, but no main cache {key_prefix}<sha>)")
            continue
        fresh = cache_is_fresh(cached_sha, head_sha, changed_paths, spec["inputs"])
        if fresh and out_key == "skip_wasm" and paths_only and not previous_main_verified(cached_sha):
            log("skip_wasm=false (cannot prove unchanged inputs since a verified main tree)")
            continue
        if fresh:
            outputs[out_key] = True
            log(
                f"{out_key}=true (verified by PR run {verified_jobs[out_key]}; main cache "
                f"{key_prefix}{cached_sha} holds the {spec['inputs']} inputs of {head_sha})"
            )
        elif (
            out_key in full_verified_jobs
            and _SHA1_RE.match(cached_sha)
            and _SHA1_RE.match(head_sha)
            and cached_sha != head_sha
            and changed_paths(cached_sha) is not None
        ):
            warm_key = warm_output_key(out_key)
            outputs[warm_key] = True
            log(
                f"{out_key}=false, {warm_key}=true (PR run {full_verified_jobs[out_key]} passed all "
                f"required steps; main cache {key_prefix}{cached_sha} is stale for {head_sha})"
            )
        else:
            log(
                f"{out_key}=false (PR run {verified_jobs[out_key]} passed, but main cache "
                f"{key_prefix}{cached_sha} may be stale for {head_sha})"
            )

    return outputs


def write_outputs(outputs: dict[str, bool], github_output_path: str) -> None:
    lines = [f"{k}={'true' if v else 'false'}" for k, v in outputs.items()]
    if github_output_path:
        with open(github_output_path, "a", encoding="utf-8") as fh:
            for line in lines:
                fh.write(line + "\n")
    for line in lines:
        print(line)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fail-open planner for reusing green same-tree PR CI runs on push: main."
    )
    parser.add_argument("mode", choices=sorted(MODE_SPECS.keys()))
    parser.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", ""))
    parser.add_argument("--token", default=os.environ.get("GITHUB_TOKEN", ""))
    parser.add_argument("--head-tree", default="")
    parser.add_argument("--rust-cachekey", default=os.environ.get("RUST_CACHEKEY", ""))
    parser.add_argument("--cargo-lock-hash", default=os.environ.get("CARGO_LOCK_HASH", ""))
    parser.add_argument(
        "--head-sha",
        default=os.environ.get("HEAD_SHA") or os.environ.get("GITHUB_SHA", ""),
    )
    parser.add_argument(
        "--api-base",
        default=os.environ.get("GITHUB_API_URL", "https://api.github.com"),
    )
    parser.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))
    parser.add_argument("--timeout", type=float, default=15.0)
    parser.add_argument("--budget", type=float, default=45.0)
    args = parser.parse_args(argv)

    outputs = default_outputs(args.mode)

    try:
        if not args.token:
            log("missing GITHUB_TOKEN; fail-open")
        else:
            head_tree = args.head_tree.strip() or git_head_tree()
            get_json = make_github_get_json(
                args.api_base,
                args.token,
                args.timeout,
                budget=args.budget,
            )
            outputs = plan_reuse(
                args.mode,
                args.repo,
                head_tree,
                get_json,
                rust_cachekey=args.rust_cachekey.strip(),
                cargo_lock_hash=args.cargo_lock_hash.strip(),
                head_sha=args.head_sha.strip(),
                before_sha=os.environ.get("BEFORE_SHA", ""),
                allow_linkrest_push_paths=(
                    args.mode == "linkrest" and os.environ.get("GITHUB_EVENT_NAME") == "push"
                ),
            )
    except Exception as exc:
        log(f"unexpected error: {exc}; fail-open")
        outputs = default_outputs(args.mode)

    try:
        write_outputs(outputs, args.github_output)
    except OSError as exc:
        log(f"failed to write outputs: {exc}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
