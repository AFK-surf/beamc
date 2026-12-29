#!/usr/bin/env python3
"""Fail-open planner for reusing green same-PR jobs with identical input digests.

Computes conservative, fail-closed 24-hex SHA-256 input tree digests per CI job
using `git ls-tree -r -z` (compatible with `fetch-depth: 1`, `filter: blob:none`,
and sparse checkouts) so unrelated edits (such as non-input Lean proofs) on a
pull request do not re-run unchanged Rust jobs, and waits on earlier in-flight
same-PR runs carrying the exact same digest instead of cancelling them.

Subcommands:
  digest   <job_key>  Compute one job's digest and write `digest=<key>=<24hex>`.
  plan-tag <mode>     Compute all digests for a workflow mode and write `tag=...`.
  plan     <mode>     Decide `skip_*` outputs from completed green runs and
                      earlier active same-PR runs with matching digests.

Any error, missing token/ref, API failure, malformed payload, or exhausted wait
budget fails open (empty digest/tag or `false` skip outputs) and exits 0.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Callable
import urllib.parse


_SCRIPTS_DIR = Path(__file__).resolve().parent


def _load_module(name: str, filename: str) -> Any:
    path = _SCRIPTS_DIR / filename
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


ci_main_reuse = _load_module("ci_main_reuse", "ci-main-reuse.py")

_DIGEST_RE = re.compile(r"^[0-9a-f]{24}$")
_SHA1_RE = re.compile(r"^[0-9a-f]{40}$")
_PLAN_STEP_RE = re.compile(r"^PR reuse plan \(([^)]+)\)$")
_TAG_PAIR_RE = re.compile(r"^([a-z0-9_]+)=([0-9a-f]{24})$")
_REUSED_STEP_RE = re.compile(r"^PR reuse verified \(([^)]+)\)$")
_REUSED_PAIR_RE = re.compile(r"^([a-z0-9_]+)=([0-9a-f]{24})@([1-9][0-9]*)$")
_YAML_LIST_ITEM_RE = re.compile(r"""^\s*-\s+(?:"([^"]+)"|'([^']+)'|([^\s#]+))\s*(?:#.*)?$""")

# Files read by `ci.yml`'s `check` / `check-aarch64` jobs under `proofs/`.
# Keep in sync with `ci_main_reuse.CHECK_EXTRA_INPUT_FILES`, `ci.yml`,
# `proofs/scripts/f0-rundata-text.py`, and `scripts/test-ci-extract-inputs.py`.
CHECK_PROOFS_REQUIRED_FILES: frozenset[str] = frozenset(
    {p for p in ci_main_reuse.CHECK_EXTRA_INPUT_FILES if p.startswith("proofs/")}
    | {
        "proofs/scripts/f0-rundata-text.py",
        "proofs/scripts/f0-rundata.sh",
        "proofs/BeamcProofs/Top/F0/RunData.lean",
        "proofs/BeamcProofs/Top/F0/RunDataA64.lean",
        "proofs/scripts/extract-inputs.py",
    }
)
CHECK_PROOFS_DIVGUARD_PREFIX = "proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun."

# Scripts whose edits must always invalidate every job's PR reuse digest.
REUSE_SCRIPT_FILES: frozenset[str] = frozenset(
    {
        "scripts/ci-pr-reuse.py",
        "scripts/test-ci-pr-reuse.py",
    }
)

CHECK_DRAFT_REQUIRED_STEPS: tuple[str, ...] = (
    "Aeneas subset gate (beamc-core)",
    "Boxed-layout SSOT gate (beamrt)",
    "CUT-SWITCH is set only by --certified --cut-switch",
    "Test CI main reuse planner",
    "Test and clippy",
    "F0 trace (the non-extracted inputs of proofs/BeamcProofs/Top/F0/RunData.lean) matches a fresh run",
)
CHECK_VERIFY_ENCODED_STEP = (
    "verify_encoded mutation check (fixtures, x86-64 / AArch64 / macOS AArch64; any escape fails)"
)
CHECK_READY_REQUIRED_STEPS: tuple[str, ...] = (
    *CHECK_DRAFT_REQUIRED_STEPS,
    CHECK_VERIFY_ENCODED_STEP,
)

CHECK_AARCH64_REQUIRED_STEPS: tuple[str, ...] = tuple(
    s
    for s in ci_main_reuse.CI_JOB_SPECS["skip_check_aarch64"]["required_steps"]
    if s != ci_main_reuse.EXACT_TREE_STEP
)

WASM_REQUIRED_STEPS: tuple[str, ...] = tuple(
    s
    for s in ci_main_reuse.CI_JOB_SPECS["skip_wasm"]["required_steps"]
    if s != ci_main_reuse.EXACT_TREE_STEP
)

MACHEV_REQUIRED_STEPS: tuple[str, ...] = (
    "Probe and check",
    "x-entry probe and check",
    "applyMfaPacked past x15 probe and check (C25, sfxx)",
    "Crossings between compiled code and the runtime (U-RT-EVENTS)",
    "Nested-binary collection check",
)

LINKREST_REQUIRED_STEPS: tuple[str, ...] = (
    ci_main_reuse.LINKREST_RUN_STEP,
    "Crossings between compiled code and the runtime",
)

BENCH_REQUIRED_STEPS: tuple[str, ...] = tuple(
    s
    for s in ci_main_reuse.BENCH_JOB_SPECS["skip_bench_x86_64"]["required_steps"]
    if s != ci_main_reuse.EXACT_TREE_STEP
)

VALID_JOB_KEYS: tuple[str, ...] = (
    "check",
    "check_aarch64",
    "wasm",
    "machev",
    "linkrest",
    "bench",
)


@dataclass(frozen=True)
class TargetSpec:
    output_key: str
    job_key: str
    job_name: str
    required_steps: tuple[str, ...]
    draft_required_steps: tuple[str, ...] | None = None
    allow_draft_in_draft: bool = False


MODE_TARGETS: dict[str, tuple[str, tuple[TargetSpec, ...]]] = {
    "ci": (
        ci_main_reuse.CI_WORKFLOW,
        (
            TargetSpec(
                output_key="skip_check",
                job_key="check",
                job_name="check",
                required_steps=CHECK_READY_REQUIRED_STEPS,
                draft_required_steps=CHECK_DRAFT_REQUIRED_STEPS,
                allow_draft_in_draft=True,
            ),
            TargetSpec(
                output_key="skip_check_aarch64",
                job_key="check_aarch64",
                job_name="check-aarch64",
                required_steps=CHECK_AARCH64_REQUIRED_STEPS,
            ),
            TargetSpec(
                output_key="skip_wasm",
                job_key="wasm",
                job_name="wasm",
                required_steps=WASM_REQUIRED_STEPS,
            ),
        ),
    ),
    "machev": (
        ci_main_reuse.MACHEV_WORKFLOW,
        (
            TargetSpec(
                output_key="skip",
                job_key="machev",
                job_name="machev-probe",
                required_steps=MACHEV_REQUIRED_STEPS,
            ),
        ),
    ),
    "linkrest": (
        ci_main_reuse.LINKREST_WORKFLOW,
        (
            TargetSpec(
                output_key="skip",
                job_key="linkrest",
                job_name="linkrest-aarch64",
                required_steps=LINKREST_REQUIRED_STEPS,
            ),
        ),
    ),
    "bench": (
        ci_main_reuse.BENCH_WORKFLOW,
        (
            TargetSpec(
                output_key="skip_bench_x86_64",
                job_key="bench",
                job_name="Bench (linux-x86_64)",
                required_steps=BENCH_REQUIRED_STEPS,
            ),
            TargetSpec(
                output_key="skip_bench_aarch64",
                job_key="bench",
                job_name="Bench (linux-aarch64)",
                required_steps=BENCH_REQUIRED_STEPS,
            ),
        ),
    ),
}

MODE_OUTPUT_KEYS: dict[str, tuple[str, ...]] = {
    "ci": ("skip_check", "skip_check_aarch64", "skip_wasm"),
    "machev": ("skip",),
    "linkrest": ("skip",),
    "bench": ("skip_bench_x86_64", "skip_bench_aarch64", "skip_bench_all"),
}


def log(msg: str) -> None:
    print(f"[ci-pr-reuse] {msg}", file=sys.stderr)


def parse_bool_str(raw: str | bool) -> bool:
    if isinstance(raw, bool):
        return raw
    return str(raw).strip().lower() == "true"


def outside_check(path: str) -> bool:
    """Fail-closed exclusion set for `check` and `check-aarch64`."""
    if not path:
        return False
    if path in REUSE_SCRIPT_FILES:
        return False
    if path.startswith("proofs/"):
        if path in CHECK_PROOFS_REQUIRED_FILES:
            return False
        if path.startswith(CHECK_PROOFS_DIVGUARD_PREFIX):
            return False
        return True
    if path.startswith(("docs/", "examples/", "crater/", "tools/machev-probe/")):
        return True
    if "/" not in path and path.endswith(".md"):
        return True
    return False


def outside_wasm(path: str) -> bool:
    """Delegate to `ci_main_reuse.outside_wasm`, keeping reuse scripts in scope."""
    if not path or path in REUSE_SCRIPT_FILES:
        return False
    return ci_main_reuse.outside_wasm(path)


def outside_machev(path: str) -> bool:
    """Fail-closed exclusion set aligned with `machev-probe.yml` path filter."""
    if not path or path in REUSE_SCRIPT_FILES:
        return False
    if (
        path.startswith(("crates/beamrt/tests/", "scripts/stage-"))
        or ci_main_reuse.is_unit_test_rs(path)
        or path in ("scripts/orch-check.sh", "scripts/image-diff.py")
    ):
        return True
    if (
        path.startswith(("crates/", "tools/machev-probe/", "scripts/", "Cargo."))
        or path == ".github/workflows/machev-probe.yml"
    ):
        return False
    if path.startswith(("proofs/", "docs/", "examples/", "crater/", "js/")):
        return True
    if path.startswith(".github/workflows/") and path.endswith((".yml", ".yaml")):
        return True
    if path.endswith(".md"):
        return True
    return False


def outside_linkrest(path: str) -> bool:
    """Delegate to `ci_main_reuse.outside_linkrest`, keeping reuse scripts in scope."""
    if not path or path in REUSE_SCRIPT_FILES:
        return False
    return ci_main_reuse.outside_linkrest(path)


def _glob_re(pattern: str) -> re.Pattern[str]:
    """Compile a GitHub Actions `paths` glob pattern (matching check-workflow-paths.py)."""
    out = ""
    i = 0
    while i < len(pattern):
        if pattern.startswith("**", i):
            out += ".*"
            i += 2
        elif pattern[i] == "*":
            out += "[^/]*"
            i += 1
        elif pattern[i] == "?":
            out += "[^/]"
            i += 1
        else:
            out += re.escape(pattern[i])
            i += 1
    return re.compile(out + "$")


def _parse_workflow_pr_paths(workflow_text: str) -> list[str]:
    """Extract `on.pull_request.paths` from a workflow YAML file using stdlib only.

    Raises ValueError on unexpected formatting so callers fail open cleanly.
    """
    raw_lines: list[tuple[int, str]] = []
    for line in workflow_text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        if "\t" in line[: len(line) - len(line.lstrip(" "))]:
            raise ValueError("tab indentation in workflow YAML is unsupported")
        indent = len(line) - len(line.lstrip(" "))
        raw_lines.append((indent, stripped))

    def find_section(start: int, parent_indent: int, key: str) -> tuple[int, int] | None:
        child_indent: int | None = None
        for idx in range(start, len(raw_lines)):
            indent, text = raw_lines[idx]
            if indent <= parent_indent:
                return None
            if child_indent is None:
                child_indent = indent
            if indent == child_indent and re.match(rf"^{re.escape(key)}\s*:\s*(?:#.*)?$", text):
                return idx, indent
        return None

    on_sec = find_section(0, -1, "on")
    if on_sec is None:
        raise ValueError("missing top-level `on:` section")
    pr_sec = find_section(on_sec[0] + 1, on_sec[1], "pull_request")
    if pr_sec is None:
        raise ValueError("missing `on.pull_request:` section")
    paths_sec = find_section(pr_sec[0] + 1, pr_sec[1], "paths")
    if paths_sec is None:
        raise ValueError("missing `on.pull_request.paths:` section")

    patterns: list[str] = []
    list_indent: int | None = None
    for idx in range(paths_sec[0] + 1, len(raw_lines)):
        indent, text = raw_lines[idx]
        if indent <= paths_sec[1]:
            break
        if list_indent is None:
            list_indent = indent
        if indent != list_indent:
            raise ValueError(f"unexpected indentation in paths list: {text!r}")
        match = _YAML_LIST_ITEM_RE.fullmatch(text)
        if not match:
            raise ValueError(f"unsupported path entry syntax: {text!r}")
        value = match.group(1) or match.group(2) or match.group(3)
        if not value:
            raise ValueError(f"empty path entry: {text!r}")
        patterns.append(value)

    if not patterns:
        raise ValueError("bench.yml pull_request paths missing or empty")
    return patterns


def _make_bench_includer() -> Callable[[str], bool]:
    wf_path = _SCRIPTS_DIR.parent / ".github" / "workflows" / ci_main_reuse.BENCH_WORKFLOW
    patterns = _parse_workflow_pr_paths(wf_path.read_text(encoding="utf-8"))
    compiled = [
        (pat.startswith("!"), _glob_re(pat[1:] if pat.startswith("!") else pat))
        for pat in patterns
    ]

    def include(path: str) -> bool:
        if path == "scripts/ci-pr-reuse.py":
            return True
        hit = False
        for is_neg, regex in compiled:
            if regex.match(path):
                hit = not is_neg
        return hit

    return include


def _git_rev_parse(expr: str, cwd: str | None = None) -> str | None:
    if not expr or expr.startswith("-"):
        return None
    try:
        proc = subprocess.run(
            ["git", "rev-parse", "--verify", "-q", expr],
            cwd=cwd,
            capture_output=True,
            text=True,
            check=False,
            timeout=15,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        log(f"git rev-parse failed for {expr!r}: {exc}")
        return None
    if proc.returncode != 0:
        return None
    return proc.stdout.strip() or None


def _verify_bench_merge_base(ref: str, expected_base: str, cwd: str | None = None) -> bool:
    """Require `ref` to be a merge commit whose first parent equals `expected_base`."""
    if not _SHA1_RE.fullmatch(expected_base):
        log(f"invalid expected_base for bench: {expected_base!r}")
        return False
    if _git_rev_parse(f"{ref}^2", cwd=cwd) is None:
        log(f"bench ref {ref!r} has no second parent (not a merge commit); fail-open")
        return False
    first_parent = _git_rev_parse(f"{ref}^1", cwd=cwd)
    if first_parent != expected_base:
        log(
            f"bench ref {ref!r} first parent {first_parent!r} != expected_base "
            f"{expected_base!r}; fail-open"
        )
        return False
    return True


def _git_ls_tree(ref: str, cwd: str | None = None) -> list[tuple[bytes, bytes, bytes]] | None:
    if not ref or ref.startswith("-"):
        log(f"invalid git ref: {ref!r}")
        return None
    try:
        proc = subprocess.run(
            ["git", "ls-tree", "-r", "-z", ref, "--"],
            cwd=cwd,
            capture_output=True,
            check=False,
            timeout=30,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        log(f"git ls-tree failed for {ref!r}: {exc}")
        return None
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        log(f"git ls-tree exited {proc.returncode} for {ref!r}: {err}")
        return None
    entries: list[tuple[bytes, bytes, bytes]] = []
    for raw in proc.stdout.split(b"\0"):
        if not raw:
            continue
        meta, sep, path = raw.partition(b"\t")
        if not sep:
            log(f"malformed git ls-tree line for {ref!r}")
            return None
        parts = meta.split(b" ")
        if len(parts) != 3:
            log(f"malformed git ls-tree metadata for {ref!r}")
            return None
        mode, _obj_type, oid = parts
        entries.append((mode, oid, path))
    return entries


def _hash_entries(
    hasher: "hashlib._Hash",
    entries: list[tuple[bytes, bytes, bytes]],
    include_path: Callable[[str], bool],
) -> None:
    for mode, oid, path_bytes in entries:
        try:
            path_str = path_bytes.decode("utf-8")
        except UnicodeDecodeError:
            # Non-UTF-8 path: fail closed by always hashing it.
            hasher.update(mode + b" " + oid + b"\t" + path_bytes + b"\0")
            continue
        if include_path(path_str):
            hasher.update(mode + b" " + oid + b"\t" + path_bytes + b"\0")


def compute_digest(
    job_key: str,
    *,
    ref: str = "HEAD",
    base_ref: str = "HEAD^1",
    expected_base: str = "",
    allow_regression: str = "0",
    cwd: str | None = None,
) -> str | None:
    """Return a 24-hex SHA-256 input digest for `job_key`, or None on any failure."""
    if job_key not in VALID_JOB_KEYS:
        log(f"unknown job_key: {job_key!r}")
        return None

    try:
        if job_key == "bench":
            if allow_regression not in ("0", "1"):
                log(f"invalid allow_regression: {allow_regression!r}")
                return None
            if not base_ref or base_ref.startswith("-"):
                log(f"missing or invalid base_ref for bench: {base_ref!r}")
                return None
            if expected_base and not _verify_bench_merge_base(ref, expected_base, cwd=cwd):
                return None
            include = _make_bench_includer()
            head_entries = _git_ls_tree(ref, cwd=cwd)
            if head_entries is None:
                return None
            base_entries = _git_ls_tree(base_ref, cwd=cwd)
            if base_entries is None:
                return None
            hasher = hashlib.sha256()
            hasher.update(f"job=bench\0allow_regression={allow_regression}\0".encode("ascii"))
            hasher.update(b"head\0")
            _hash_entries(hasher, head_entries, include)
            hasher.update(b"base\0")
            _hash_entries(hasher, base_entries, include)
            return hasher.hexdigest()[:24]

        excluders: dict[str, Callable[[str], bool]] = {
            "check": outside_check,
            "check_aarch64": outside_check,
            "wasm": outside_wasm,
            "machev": outside_machev,
            "linkrest": outside_linkrest,
        }
        outside = excluders[job_key]
        entries = _git_ls_tree(ref, cwd=cwd)
        if entries is None:
            return None
        hasher = hashlib.sha256()
        hasher.update(f"job={job_key}\0".encode("ascii"))
        _hash_entries(hasher, entries, lambda p: not outside(p))
        return hasher.hexdigest()[:24]
    except Exception as exc:
        log(f"failed to compute digest for {job_key}: {exc}")
        return None


def compute_mode_digests(
    mode: str,
    *,
    draft: bool = False,
    ref: str = "HEAD",
    base_ref: str = "HEAD^1",
    expected_base: str = "",
    allow_regression: str = "0",
    cwd: str | None = None,
) -> dict[str, str]:
    """Compute unique job digests needed for `mode` (omitting failures)."""
    _, specs = MODE_TARGETS[mode]
    seen_keys: list[str] = []
    for spec in specs:
        if mode == "ci" and draft and spec.job_key != "check":
            continue
        if spec.job_key not in seen_keys:
            seen_keys.append(spec.job_key)
    digests: dict[str, str] = {}
    for key in seen_keys:
        value = compute_digest(
            key,
            ref=ref,
            base_ref=base_ref,
            expected_base=expected_base,
            allow_regression=allow_regression,
            cwd=cwd,
        )
        if value and _DIGEST_RE.fullmatch(value):
            digests[key] = value
    return digests


def format_reused_tag(
    mode: str,
    digests: dict[str, str],
    origins: dict[str, int],
) -> str:
    """Format deduplicated `<job_key>=<24hex>@<origin_run_id>` pointers."""
    _, specs = MODE_TARGETS[mode]
    entries: list[str] = []
    seen: set[str] = set()
    for spec in specs:
        origin_id = origins.get(spec.output_key)
        digest = digests.get(spec.job_key)
        if (
            not isinstance(origin_id, int)
            or isinstance(origin_id, bool)
            or origin_id <= 0
            or not digest
            or not _DIGEST_RE.fullmatch(digest)
        ):
            continue
        token = f"{spec.job_key}={digest}@{origin_id}"
        if token not in seen:
            seen.add(token)
            entries.append(token)
    return " ".join(entries)


def format_plan_tag(mode: str, digests: dict[str, str], *, draft: bool = False) -> str:
    """Format `ready|draft <job_key>=<24hex> ...`, or empty when no valid digest exists."""
    _, specs = MODE_TARGETS[mode]
    parts: list[str] = []
    seen: set[str] = set()
    for spec in specs:
        if mode == "ci" and draft and spec.job_key != "check":
            continue
        if spec.job_key in seen:
            continue
        seen.add(spec.job_key)
        val = digests.get(spec.job_key)
        if val and _DIGEST_RE.fullmatch(val):
            parts.append(f"{spec.job_key}={val}")
    if not parts:
        return ""
    kind = "draft" if draft else "ready"
    return " ".join([kind, *parts])


def verified_digest_step(job_key: str, digest: str) -> str:
    return f"Verified inputs digest {job_key}={digest}"


def parse_plan_tag(jobs: Any) -> tuple[str, dict[str, str]] | None:
    """Extract `(ready|draft, {job_key: digest})` from a completed green `plan` job."""
    if not isinstance(jobs, list):
        return None
    for job in jobs:
        if not isinstance(job, dict) or job.get("name") != "plan":
            continue
        if job.get("status") != "completed" or job.get("conclusion") != "success":
            continue
        steps = job.get("steps")
        if not isinstance(steps, list):
            continue
        for step in steps:
            if not isinstance(step, dict):
                continue
            if step.get("status") != "completed" or step.get("conclusion") != "success":
                continue
            name = step.get("name")
            if not isinstance(name, str):
                continue
            match = _PLAN_STEP_RE.fullmatch(name)
            if not match:
                continue
            tokens = match.group(1).split()
            if len(tokens) < 2 or tokens[0] not in ("ready", "draft"):
                continue
            digests: dict[str, str] = {}
            valid = True
            for tok in tokens[1:]:
                pair = _TAG_PAIR_RE.fullmatch(tok)
                if not pair:
                    valid = False
                    break
                digests[pair.group(1)] = pair.group(2)
            if valid and digests:
                return tokens[0], digests
    return None


def parse_reused_tag(jobs: Any) -> dict[tuple[str, str], list[int]]:
    """Extract `{(job_key, digest): [origin_run_id, ...]}` from a completed green `plan` job.

    These pointers are strictly advisory hints: callers must always verify the
    referenced origin run and its own heavy job steps directly.
    """
    if not isinstance(jobs, list):
        return {}
    pointers: dict[tuple[str, str], list[int]] = {}
    for job in jobs:
        if not isinstance(job, dict) or job.get("name") != "plan":
            continue
        if job.get("status") != "completed" or job.get("conclusion") != "success":
            continue
        steps = job.get("steps")
        if not isinstance(steps, list):
            continue
        for step in steps:
            if not isinstance(step, dict):
                continue
            if step.get("status") != "completed" or step.get("conclusion") != "success":
                continue
            name = step.get("name")
            if not isinstance(name, str):
                continue
            match = _REUSED_STEP_RE.fullmatch(name)
            if not match:
                continue
            tokens = match.group(1).split()
            if not tokens:
                continue
            parsed_step: list[tuple[str, str, int]] = []
            valid = True
            for tok in tokens:
                pair = _REUSED_PAIR_RE.fullmatch(tok)
                if not pair:
                    valid = False
                    break
                parsed_step.append((pair.group(1), pair.group(2), int(pair.group(3))))
            if not valid:
                continue
            for job_key, digest, origin_id in parsed_step:
                bucket = pointers.setdefault((job_key, digest), [])
                if origin_id not in bucket:
                    bucket.append(origin_id)
            if pointers:
                return pointers
    return pointers


def _is_eligible_pr_run(run: Any, repo: str, current_run_id: int) -> bool:
    if not isinstance(run, dict):
        return False
    if run.get("event") != "pull_request":
        return False
    head_repo = run.get("head_repository")
    if not isinstance(head_repo, dict) or head_repo.get("full_name") != repo:
        return False
    run_id = run.get("id")
    if not isinstance(run_id, int) or isinstance(run_id, bool):
        return False
    if run_id >= current_run_id:
        return False
    return True


def _matching_jobs_completed_without_pass(jobs: list[dict[str, Any]], job_name: str) -> bool:
    matched = [j for j in jobs if isinstance(j, dict) and j.get("name") == job_name]
    return bool(matched) and all(j.get("status") == "completed" for j in matched)


def _has_matching_job(jobs: list[dict[str, Any]], job_name: str) -> bool:
    return any(isinstance(j, dict) and j.get("name") == job_name for j in jobs)


def _tag_matches_target(
    parsed_tag: tuple[str, dict[str, str]] | None,
    spec: TargetSpec,
    expected_digest: str,
    *,
    draft: bool,
) -> bool:
    if parsed_tag is None:
        return False
    kind, tag_digests = parsed_tag
    require_ready = not (draft and spec.allow_draft_in_draft)
    if require_ready and kind != "ready":
        return False
    return tag_digests.get(spec.job_key) == expected_digest


def plan_pr_reuse_with_origins(
    mode: str,
    repo: str,
    branch: str,
    current_run_id: int,
    get_json: Callable[[str], Any],
    digests: dict[str, str],
    *,
    draft: bool = False,
    head_repo: str = "",
    poll_interval: float = 20.0,
    wait_budget: float = 420.0,
    sleep: Callable[[float], None] = time.sleep,
    clock: Callable[[], float] = time.monotonic,
    max_runs: int = 25,
    max_completed_runs: int = 10,
    max_active_runs: int = 10,
) -> tuple[dict[str, bool], dict[str, int]]:
    if mode not in MODE_TARGETS:
        raise ValueError(f"unknown mode: {mode}")
    workflow_file, specs = MODE_TARGETS[mode]
    outputs: dict[str, bool] = {key: False for key in MODE_OUTPUT_KEYS[mode]}
    origins: dict[str, int] = {}

    if not repo or "/" not in repo:
        log("missing or invalid repo; fail-open")
        return outputs, origins
    if head_repo and head_repo != repo:
        log(f"fork PR ({head_repo!r} != {repo!r}); fail-open")
        return outputs, origins
    if not branch:
        log("missing branch; fail-open")
        return outputs, origins
    if not isinstance(current_run_id, int) or isinstance(current_run_id, bool) or current_run_id <= 0:
        log(f"invalid current_run_id: {current_run_id!r}; fail-open")
        return outputs, origins

    active_specs: list[TargetSpec] = []
    expected_digests: dict[str, str] = {}
    required_by_out: dict[str, tuple[str, ...]] = {}
    for spec in specs:
        if mode == "ci" and draft and spec.job_key != "check":
            continue
        digest = digests.get(spec.job_key)
        if not digest or not _DIGEST_RE.fullmatch(digest):
            log(f"{spec.output_key}=false (missing valid digest for {spec.job_key}; fail-open)")
            continue
        steps = (
            spec.draft_required_steps
            if draft and spec.draft_required_steps is not None
            else spec.required_steps
        )
        active_specs.append(spec)
        expected_digests[spec.output_key] = digest
        required_by_out[spec.output_key] = (verified_digest_step(spec.job_key, digest), *steps)

    if not active_specs:
        return outputs, origins

    runs_path = (
        f"/repos/{repo}/actions/workflows/{urllib.parse.quote(workflow_file, safe='')}/runs"
        f"?event=pull_request&branch={urllib.parse.quote(branch, safe='')}&per_page={max_runs}"
    )
    try:
        runs_payload = get_json(runs_path)
    except Exception as exc:
        log(f"failed to list workflow runs for {workflow_file}: {exc}; fail-open")
        return outputs, origins

    if not isinstance(runs_payload, dict) or not isinstance(runs_payload.get("workflow_runs"), list):
        log(f"unexpected workflow_runs payload for {workflow_file}; fail-open")
        return outputs, origins

    eligible = [
        r for r in runs_payload["workflow_runs"]
        if _is_eligible_pr_run(r, repo, current_run_id)
    ]
    # Prefer fully green runs first, then inspect completed partially-failed/cancelled runs
    # (each job is still verified individually by its own status, digest, and required steps).
    completed_runs = sorted(
        (r for r in eligible if r.get("status") == "completed"),
        key=lambda r: (r.get("conclusion") == "success", r["id"]),
        reverse=True,
    )[:max_completed_runs]
    in_flight = sorted(
        (r for r in eligible if r.get("status") in ("queued", "in_progress", "waiting")),
        key=lambda r: r["id"],
        reverse=True,
    )[:max_active_runs]

    def finalize() -> tuple[dict[str, bool], dict[str, int]]:
        if mode == "bench":
            outputs["skip_bench_all"] = (
                outputs["skip_bench_x86_64"] and outputs["skip_bench_aarch64"]
            )
        return outputs, origins

    # Cache direct origin run verification results within this invocation (zero transitive trust).
    origin_jobs_cache: dict[int, list[dict[str, Any]] | None] = {}

    def fetch_verified_origin_jobs(origin_id: int) -> list[dict[str, Any]] | None:
        if origin_id in origin_jobs_cache:
            return origin_jobs_cache[origin_id]
        run_meta = get_json(f"/repos/{repo}/actions/runs/{origin_id}")
        head_repo_meta = run_meta.get("head_repository") if isinstance(run_meta, dict) else None
        if (
            not isinstance(run_meta, dict)
            or run_meta.get("event") != "pull_request"
            or not isinstance(head_repo_meta, dict)
            or head_repo_meta.get("full_name") != repo
            or run_meta.get("status") != "completed"
        ):
            log(f"origin PR run {origin_id} rejected by metadata check")
            origin_jobs_cache[origin_id] = None
            return None
        jobs = ci_main_reuse.fetch_run_jobs(get_json, repo, origin_id)
        origin_jobs_cache[origin_id] = jobs
        return jobs

    # Phase 1: check completed runs directly, and follow advisory `PR reuse verified`
    # origin pointers strictly one hop to directly verify the origin run's heavy job.
    for run in completed_runs:
        pending = [s for s in active_specs if not outputs[s.output_key]]
        if not pending:
            break
        run_id = run["id"]
        try:
            jobs = ci_main_reuse.fetch_run_jobs(get_json, repo, run_id)
        except ci_main_reuse.BudgetExceededError as exc:
            log(f"budget exhausted fetching jobs for completed run {run_id}: {exc}; stopping")
            return finalize()
        except Exception as exc:
            log(f"failed to fetch jobs for completed run {run_id}: {exc}; trying next run")
            continue

        still_pending: list[TargetSpec] = []
        for spec in pending:
            if ci_main_reuse.job_verified(jobs, spec.job_name, required_by_out[spec.output_key]):
                outputs[spec.output_key] = True
                origins[spec.output_key] = run_id
                log(
                    f"{spec.output_key}=true (verified by completed PR run {run_id}, "
                    f"{spec.job_key}={expected_digests[spec.output_key]})"
                )
            else:
                still_pending.append(spec)

        if not still_pending:
            continue
        reused_pointers = parse_reused_tag(jobs)
        if not reused_pointers:
            continue
        for spec in still_pending:
            digest = expected_digests[spec.output_key]
            for origin_id in reused_pointers.get((spec.job_key, digest), ()):
                if origin_id <= 0 or origin_id >= current_run_id or origin_id == run_id:
                    continue
                try:
                    origin_jobs = fetch_verified_origin_jobs(origin_id)
                except ci_main_reuse.BudgetExceededError as exc:
                    log(f"budget exhausted verifying origin run {origin_id}: {exc}; stopping")
                    return finalize()
                except Exception as exc:
                    log(f"failed verifying origin run {origin_id}: {exc}; ignoring pointer")
                    origin_jobs_cache[origin_id] = None
                    continue
                if origin_jobs and ci_main_reuse.job_verified(
                    origin_jobs, spec.job_name, required_by_out[spec.output_key]
                ):
                    outputs[spec.output_key] = True
                    origins[spec.output_key] = origin_id
                    log(
                        f"{spec.output_key}=true (via PR run {run_id} -> verified origin PR run "
                        f"{origin_id}, {spec.job_key}={digest})"
                    )
                    break

    pending = [s for s in active_specs if not outputs[s.output_key]]
    if not pending or not in_flight or wait_budget <= 0:
        return finalize()

    # Phase 2: discover earlier in-flight runs whose completed green `plan` step
    # declares an exact matching digest (and ready tag when required).
    deadline = clock() + max(0.0, wait_budget)
    candidates: dict[str, list[int]] = {s.output_key: [] for s in pending}

    for run in in_flight:
        still_pending = [s for s in active_specs if not outputs[s.output_key]]
        if not still_pending:
            break
        run_id = run["id"]
        try:
            jobs = ci_main_reuse.fetch_run_jobs(get_json, repo, run_id)
        except ci_main_reuse.BudgetExceededError as exc:
            log(f"budget exhausted inspecting active run {run_id}: {exc}; stopping wait")
            return finalize()
        except Exception as exc:
            log(f"failed to fetch jobs for active run {run_id}: {exc}; skipping")
            continue

        parsed_tag = parse_plan_tag(jobs)
        for spec in still_pending:
            digest = expected_digests[spec.output_key]
            if not _tag_matches_target(parsed_tag, spec, digest, draft=draft):
                continue
            if ci_main_reuse.job_verified(jobs, spec.job_name, required_by_out[spec.output_key]):
                outputs[spec.output_key] = True
                origins[spec.output_key] = run_id
                candidates.pop(spec.output_key, None)
                log(
                    f"{spec.output_key}=true (verified by PR run {run_id}, "
                    f"{spec.job_key}={digest})"
                )
            elif _matching_jobs_completed_without_pass(jobs, spec.job_name):
                log(f"active PR run {run_id} job {spec.job_name!r} already ended without passing")
            else:
                candidates[spec.output_key].append(run_id)
                log(
                    f"waiting on active PR run {run_id} for {spec.output_key} "
                    f"({spec.job_key}={digest})"
                )

    candidates = {k: v for k, v in candidates.items() if v and not outputs[k]}
    spec_by_out = {s.output_key: s for s in active_specs}

    while candidates:
        remaining = deadline - clock()
        if remaining <= 0:
            log("wait budget exhausted; fail-open for pending jobs: " + ", ".join(sorted(candidates)))
            break
        sleep(min(max(0.0, poll_interval), remaining))

        run_ids: list[int] = []
        for ids in candidates.values():
            for rid in ids:
                if rid not in run_ids:
                    run_ids.append(rid)

        for run_id in run_ids:
            affected = [k for k, ids in candidates.items() if run_id in ids]
            if not affected:
                continue
            try:
                jobs = ci_main_reuse.fetch_run_jobs(get_json, repo, run_id)
            except ci_main_reuse.BudgetExceededError as exc:
                log(f"budget exhausted polling PR run {run_id}: {exc}; fail-open")
                return finalize()
            except Exception as exc:
                log(f"failed polling PR run {run_id}: {exc}; dropping candidate")
                for out_key in affected:
                    candidates[out_key].remove(run_id)
                continue

            parsed_tag = parse_plan_tag(jobs)
            run_completed: bool | None = None
            for out_key in affected:
                spec = spec_by_out[out_key]
                digest = expected_digests[out_key]
                if ci_main_reuse.job_verified(jobs, spec.job_name, required_by_out[out_key]):
                    outputs[out_key] = True
                    origins[out_key] = run_id
                    candidates.pop(out_key, None)
                    log(
                        f"{out_key}=true (active PR run {run_id} passed, "
                        f"{spec.job_key}={digest})"
                    )
                    continue
                if not _tag_matches_target(parsed_tag, spec, digest, draft=draft):
                    log(f"PR run {run_id} plan tag no longer matches {out_key}; dropping")
                    candidates[out_key].remove(run_id)
                    continue
                if _matching_jobs_completed_without_pass(jobs, spec.job_name):
                    log(f"PR run {run_id} job {spec.job_name!r} ended without passing; dropping")
                    candidates[out_key].remove(run_id)
                    continue
                if not _has_matching_job(jobs, spec.job_name):
                    if run_completed is None:
                        try:
                            run_meta = get_json(f"/repos/{repo}/actions/runs/{run_id}")
                            run_completed = (
                                isinstance(run_meta, dict)
                                and run_meta.get("status") == "completed"
                            )
                        except ci_main_reuse.BudgetExceededError as exc:
                            log(f"budget exhausted checking run {run_id} status: {exc}; fail-open")
                            return finalize()
                        except Exception as exc:
                            log(f"failed checking run {run_id} status: {exc}; dropping candidate")
                            run_completed = True
                    if run_completed:
                        log(f"PR run {run_id} completed before scheduling {spec.job_name!r}; dropping")
                        candidates[out_key].remove(run_id)

        candidates = {k: v for k, v in candidates.items() if v and not outputs[k]}

    return finalize()


def plan_pr_reuse(
    mode: str,
    repo: str,
    branch: str,
    current_run_id: int,
    get_json: Callable[[str], Any],
    digests: dict[str, str],
    *,
    draft: bool = False,
    head_repo: str = "",
    poll_interval: float = 20.0,
    wait_budget: float = 420.0,
    sleep: Callable[[float], None] = time.sleep,
    clock: Callable[[], float] = time.monotonic,
    max_runs: int = 25,
    max_completed_runs: int = 10,
    max_active_runs: int = 10,
) -> dict[str, bool]:
    outputs, _origins = plan_pr_reuse_with_origins(
        mode,
        repo,
        branch,
        current_run_id,
        get_json,
        digests,
        draft=draft,
        head_repo=head_repo,
        poll_interval=poll_interval,
        wait_budget=wait_budget,
        sleep=sleep,
        clock=clock,
        max_runs=max_runs,
        max_completed_runs=max_completed_runs,
        max_active_runs=max_active_runs,
    )
    return outputs


def _write_kv_outputs(pairs: list[tuple[str, str]], github_output_path: str) -> None:
    lines = [f"{k}={v}" for k, v in pairs]
    if github_output_path:
        with open(github_output_path, "a", encoding="utf-8") as fh:
            for line in lines:
                fh.write(line + "\n")
    for line in lines:
        print(line)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Fail-open planner for reusing green same-PR jobs by input digest."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_digest = sub.add_parser("digest", help="Compute one job's input digest.")
    p_digest.add_argument("job_key", choices=VALID_JOB_KEYS)
    p_digest.add_argument("--ref", default="HEAD")
    p_digest.add_argument("--base-ref", default="HEAD^1")
    p_digest.add_argument("--expected-base", default="")
    p_digest.add_argument("--allow-regression", default="0")
    p_digest.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    p_tag = sub.add_parser("plan-tag", help="Compute the plan step tag for a mode.")
    p_tag.add_argument("mode", choices=sorted(MODE_TARGETS.keys()))
    p_tag.add_argument("--draft", default="false")
    p_tag.add_argument("--ref", default="HEAD")
    p_tag.add_argument("--base-ref", default="HEAD^1")
    p_tag.add_argument("--expected-base", default="")
    p_tag.add_argument("--allow-regression", default="0")
    p_tag.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    p_plan = sub.add_parser("plan", help="Plan same-PR job reuse outputs.")
    p_plan.add_argument("mode", choices=sorted(MODE_TARGETS.keys()))
    p_plan.add_argument("--draft", default="false")
    p_plan.add_argument("--ref", default="HEAD")
    p_plan.add_argument("--base-ref", default="HEAD^1")
    p_plan.add_argument("--expected-base", default="")
    p_plan.add_argument("--allow-regression", default="0")
    p_plan.add_argument("--branch", default=os.environ.get("GITHUB_HEAD_REF", ""))
    p_plan.add_argument("--run-id", default=os.environ.get("GITHUB_RUN_ID", ""))
    p_plan.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", ""))
    p_plan.add_argument("--head-repo", default=os.environ.get("GITHUB_HEAD_REPO", ""))
    p_plan.add_argument("--token", default=os.environ.get("GITHUB_TOKEN", ""))
    p_plan.add_argument(
        "--api-base",
        default=os.environ.get("GITHUB_API_URL", "https://api.github.com"),
    )
    p_plan.add_argument("--poll-interval", type=float, default=20.0)
    p_plan.add_argument("--wait-budget", type=float, default=420.0)
    p_plan.add_argument("--timeout", type=float, default=15.0)
    p_plan.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""))

    args = parser.parse_args(argv)

    if args.command == "digest":
        value = ""
        try:
            computed = compute_digest(
                args.job_key,
                ref=args.ref,
                base_ref=args.base_ref,
                expected_base=args.expected_base.strip(),
                allow_regression=args.allow_regression,
            )
            if computed:
                value = f"{args.job_key}={computed}"
        except Exception as exc:
            log(f"unexpected error in digest: {exc}; fail-open")
        try:
            _write_kv_outputs([("digest", value)], args.github_output)
        except OSError as exc:
            log(f"failed to write outputs: {exc}")
        return 0

    if args.command == "plan-tag":
        tag = ""
        try:
            draft = parse_bool_str(args.draft)
            digests = compute_mode_digests(
                args.mode,
                draft=draft,
                ref=args.ref,
                base_ref=args.base_ref,
                expected_base=args.expected_base.strip(),
                allow_regression=args.allow_regression,
            )
            tag = format_plan_tag(args.mode, digests, draft=draft)
        except Exception as exc:
            log(f"unexpected error in plan-tag: {exc}; fail-open")
        try:
            _write_kv_outputs([("tag", tag)], args.github_output)
        except OSError as exc:
            log(f"failed to write outputs: {exc}")
        return 0

    outputs: dict[str, bool] = {key: False for key in MODE_OUTPUT_KEYS[args.mode]}
    reused_tag = ""
    try:
        if not args.token:
            log("missing GITHUB_TOKEN; fail-open")
        else:
            try:
                current_run_id = int(str(args.run_id).strip())
            except ValueError:
                log(f"invalid --run-id {args.run_id!r}; fail-open")
                current_run_id = 0
            if current_run_id > 0:
                draft = parse_bool_str(args.draft)
                digests = compute_mode_digests(
                    args.mode,
                    draft=draft,
                    ref=args.ref,
                    base_ref=args.base_ref,
                    expected_base=args.expected_base.strip(),
                    allow_regression=args.allow_regression,
                )
                if digests:
                    api_budget = max(45.0, max(0.0, args.wait_budget) + 60.0)
                    get_json = ci_main_reuse.make_github_get_json(
                        args.api_base,
                        args.token,
                        args.timeout,
                        budget=api_budget,
                    )
                    outputs, origins = plan_pr_reuse_with_origins(
                        args.mode,
                        args.repo.strip(),
                        args.branch.strip(),
                        current_run_id,
                        get_json,
                        digests,
                        draft=draft,
                        head_repo=args.head_repo.strip(),
                        poll_interval=args.poll_interval,
                        wait_budget=args.wait_budget,
                    )
                    reused_tag = format_reused_tag(args.mode, digests, origins)
                else:
                    log(f"no valid digests computed for mode {args.mode}; fail-open")
    except Exception as exc:
        log(f"unexpected error in plan: {exc}; fail-open")
        outputs = {key: False for key in MODE_OUTPUT_KEYS[args.mode]}
        reused_tag = ""

    try:
        pairs = [(k, "true" if v else "false") for k, v in outputs.items()]
        pairs.append(("reused_tag", reused_tag))
        _write_kv_outputs(pairs, args.github_output)
    except OSError as exc:
        log(f"failed to write outputs: {exc}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
