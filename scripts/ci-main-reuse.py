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

For `ci.yml` jobs that populate daily main Cargo caches (`check`,
`check-aarch64`, `wasm`), skipping additionally requires verifying via the
GitHub Actions Caches API that a `refs/heads/main` cache with the exact key
`{prefix}{RUST_CACHEKEY}-{CARGO_LOCK_HASH}-{TODAY_UTC}` already exists.

Any API error, timeout, exhausted wall-clock budget, missing input, git error,
or unexpected payload fails open (outputs `false` for all affected jobs) and
exits 0.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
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

EXACT_TREE_STEP = "Exact PR head tree on main"

CI_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip_check": {
        "job_name": "check",
        "required_steps": (
            EXACT_TREE_STEP,
            "Aeneas subset gate (beamc-core)",
            "Boxed-layout SSOT gate (beamrt)",
            "Test CI main reuse planner",
            "Test and clippy",
            "F0 trace (the non-extracted inputs of proofs/BeamcProofs/Top/F0/RunData.lean) matches a fresh run",
        ),
        "cache_prefix": "ci-check-v4-Linux-nodebug-",
    },
    "skip_verify_check": {
        "job_name": "verify-check",
        "required_steps": (
            EXACT_TREE_STEP,
            "verify_encoded mutation check (fixtures, x86-64 / AArch64 / macOS AArch64; any escape fails)",
        ),
        "cache_prefix": None,
    },
    "skip_check_aarch64": {
        "job_name": "check-aarch64",
        "required_steps": (
            EXACT_TREE_STEP,
            "Install x86-64 binutils, and clippy",
            "Test",
        ),
        "cache_prefix": "ci-check-aarch64-v3-Linux-nodebug-",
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
        "cache_prefix": "ci-wasm-v2-Linux-",
    },
}

BENCH_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip_bench_x86_64": {
        "job_name": "Bench (linux-x86_64)",
        "required_steps": (
            EXACT_TREE_STEP,
            "Build head beamc (release) and libbeamrt.a (runtime)",
            "Run benchmark suite (size, compile speed, runtime speed)",
        ),
    },
    "skip_bench_aarch64": {
        "job_name": "Bench (linux-aarch64)",
        "required_steps": (
            EXACT_TREE_STEP,
            "Build head beamc (release) and libbeamrt.a (runtime)",
            "Run benchmark suite (size, compile speed, runtime speed)",
        ),
    },
}

MACHEV_JOB_SPECS: dict[str, dict[str, Any]] = {
    "skip": {
        "job_name": "machev-probe",
        "required_steps": (
            EXACT_TREE_STEP,
            "Probe and check",
            "x-entry probe and check",
            "Nested-binary collection check",
        ),
    },
}

MODE_SPECS: dict[str, tuple[str, dict[str, dict[str, Any]]]] = {
    "ci": (CI_WORKFLOW, CI_JOB_SPECS),
    "bench": (BENCH_WORKFLOW, BENCH_JOB_SPECS),
    "machev": (MACHEV_WORKFLOW, MACHEV_JOB_SPECS),
}

_SHA1_RE = re.compile(r"^[0-9a-f]{40}$")
_DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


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


def job_verified(jobs: Any, job_name: str, required_steps: tuple[str, ...]) -> bool:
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
            and all(st == "completed" and conc == "success" for st, conc in step_results[req])
            for req in required_steps
        ):
            return True
    return False


def cache_is_fresh(
    caches_payload: Any,
    prefix: str,
    rust_cachekey: str,
    cargo_lock_hash: str,
    today_utc: str,
) -> bool:
    if not rust_cachekey or not cargo_lock_hash or not _DATE_RE.match(today_utc):
        return False
    if not isinstance(caches_payload, dict):
        return False
    caches = caches_payload.get("actions_caches")
    if not isinstance(caches, list):
        return False
    expected_key = f"{prefix}{rust_cachekey}-{cargo_lock_hash}-{today_utc}"
    for entry in caches:
        if not isinstance(entry, dict):
            continue
        if entry.get("ref") != "refs/heads/main":
            continue
        if entry.get("key") == expected_key:
            return True
    return False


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


def plan_reuse(
    mode: str,
    repo: str,
    head_tree: str | None,
    get_json: Callable[[str], Any],
    *,
    rust_cachekey: str = "",
    cargo_lock_hash: str = "",
    today_utc: str = "",
    max_runs: int = 50,
    max_matched_runs: int = 10,
) -> dict[str, bool]:
    if mode not in MODE_SPECS:
        raise ValueError(f"unknown mode: {mode}")
    workflow_file, job_specs = MODE_SPECS[mode]
    outputs: dict[str, bool] = {key: False for key in job_specs}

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
        return outputs

    log(
        f"found {len(matched_runs)} matching green PR run(s) for {workflow_file} tree {head_tree}: "
        + ", ".join(str(r["id"]) for r in matched_runs)
    )

    verified_jobs: dict[str, int] = {}
    for run in matched_runs:
        if len(verified_jobs) == len(job_specs):
            break
        run_id = run["id"]
        try:
            jobs = fetch_run_jobs(get_json, repo, run_id)
        except BudgetExceededError as exc:
            log(f"budget exhausted while fetching jobs for run {run_id}: {exc}; fail-open")
            return {key: False for key in job_specs}
        except Exception as exc:
            log(f"failed to fetch jobs for run {run_id}: {exc}; trying next matched run")
            continue
        for out_key, spec in job_specs.items():
            if out_key in verified_jobs:
                continue
            if job_verified(jobs, spec["job_name"], spec["required_steps"]):
                verified_jobs[out_key] = run_id

    if mode != "ci":
        for out_key in job_specs:
            if out_key in verified_jobs:
                outputs[out_key] = True
                log(f"{out_key}=true (verified by PR run {verified_jobs[out_key]})")
            else:
                log(f"{out_key}=false (no matched run verified all required steps)")
        return outputs

    # CI mode: enforce exact main daily Cargo cache key presence for cache-bearing jobs.
    for out_key, spec in job_specs.items():
        if out_key not in verified_jobs:
            log(f"{out_key}=false (no matched run verified job {spec['job_name']!r})")
            continue

        prefix = spec.get("cache_prefix")
        if prefix is None:
            outputs[out_key] = True
            log(f"{out_key}=true (verified by PR run {verified_jobs[out_key]}; no cache gate)")
            continue

        if not rust_cachekey or not cargo_lock_hash or not _DATE_RE.match(today_utc):
            log(f"{out_key}=false (missing rust_cachekey/cargo_lock_hash or invalid today_utc; fail-open)")
            continue

        expected_key = f"{prefix}{rust_cachekey}-{cargo_lock_hash}-{today_utc}"
        cache_path = (
            f"/repos/{repo}/actions/caches"
            f"?ref={urllib.parse.quote('refs/heads/main', safe='')}"
            f"&key={urllib.parse.quote(expected_key, safe='')}"
            f"&per_page=100"
        )
        try:
            caches_payload = get_json(cache_path)
        except BudgetExceededError as exc:
            log(f"{out_key}=false (budget exhausted querying caches for {expected_key!r}: {exc}; fail-open)")
            return {key: False for key in job_specs}
        except Exception as exc:
            log(f"{out_key}=false (failed to query caches for {expected_key!r}: {exc}; fail-open)")
            continue

        if cache_is_fresh(caches_payload, prefix, rust_cachekey, cargo_lock_hash, today_utc):
            outputs[out_key] = True
            log(f"{out_key}=true (verified by PR run {verified_jobs[out_key]} and exact main cache {expected_key})")
        else:
            log(f"{out_key}=false (PR run {verified_jobs[out_key]} passed, but missing exact main cache {expected_key})")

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
        "--today-utc",
        default=datetime.now(timezone.utc).strftime("%Y-%m-%d"),
    )
    parser.add_argument(
        "--api-base",
        default=os.environ.get("GITHUB_API_URL", "https://api.github.com"),
    )
    parser.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))
    parser.add_argument("--timeout", type=float, default=15.0)
    parser.add_argument("--budget", type=float, default=45.0)
    args = parser.parse_args(argv)

    _, job_specs = MODE_SPECS[args.mode]
    outputs: dict[str, bool] = {key: False for key in job_specs}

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
                today_utc=args.today_utc.strip(),
            )
    except Exception as exc:
        log(f"unexpected error: {exc}; fail-open")
        outputs = {key: False for key in job_specs}

    try:
        write_outputs(outputs, args.github_output)
    except OSError as exc:
        log(f"failed to write outputs: {exc}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
