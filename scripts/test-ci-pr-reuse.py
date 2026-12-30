#!/usr/bin/env python3
"""Unit tests for scripts/ci-pr-reuse.py and same-PR workflow reuse wiring."""

from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import unittest
import urllib.error


ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = ROOT / "scripts" / "ci-pr-reuse.py"
MAIN_SCRIPT_PATH = ROOT / "scripts" / "ci-main-reuse.py"


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


pr = _load("ci_pr_reuse_test_mod", SCRIPT_PATH)
main_mod = _load("ci_main_reuse_test_mod", MAIN_SCRIPT_PATH)

REPO = "AFK-surf/beamc"
BRANCH = "feat/sample"
D_CHECK = "1" * 24
D_A64 = "2" * 24
D_WASM = "3" * 24
D_MACHEV = "4" * 24
D_LINK = "5" * 24
D_BENCH = "6" * 24
D_OTHER = "f" * 24


def make_run(
    run_id: int,
    *,
    event: str = "pull_request",
    status: str = "completed",
    conclusion: str | None = "success",
    repo: str = REPO,
) -> dict:
    return {
        "id": run_id,
        "event": event,
        "status": status,
        "conclusion": conclusion,
        "head_repository": {"full_name": repo} if repo is not None else None,
    }


def make_job(
    name: str,
    step_conclusions: dict[str, str],
    *,
    status: str = "completed",
    conclusion: str | None = "success",
) -> dict:
    return {
        "name": name,
        "status": status,
        "conclusion": conclusion,
        "steps": [
            {"name": sname, "status": "completed", "conclusion": sconc}
            for sname, sconc in step_conclusions.items()
        ],
    }


def make_plan_job(
    tag: str,
    *,
    reused_tag: str = "",
    status: str = "completed",
    conclusion: str | None = "success",
    step_status: str = "completed",
    step_conclusion: str | None = "success",
) -> dict:
    steps = [
        {
            "name": f"PR reuse plan ({tag})",
            "status": step_status,
            "conclusion": step_conclusion,
        }
    ]
    if reused_tag:
        steps.append(
            {
                "name": f"PR reuse verified ({reused_tag})",
                "status": step_status,
                "conclusion": step_conclusion,
            }
        )
    return {
        "name": "plan",
        "status": status,
        "conclusion": conclusion,
        "steps": steps,
    }


def verified_job(
    spec: pr.TargetSpec,
    digest: str,
    *,
    steps: tuple[str, ...] | None = None,
    overrides: dict[str, str] | None = None,
    include_digest_step: bool = True,
) -> dict:
    req = steps if steps is not None else spec.required_steps
    step_map: dict[str, str] = {}
    if include_digest_step:
        step_map[pr.verified_digest_step(spec.job_key, digest)] = "success"
    for name in req:
        step_map[name] = "success"
    if overrides:
        step_map.update(overrides)
    return make_job(spec.job_name, step_map)


class TestRequiredStepParity(unittest.TestCase):
    def test_ready_pr_and_main_require_the_same_tests(self) -> None:
        for mode, (_, targets) in pr.MODE_TARGETS.items():
            _, main_specs = main_mod.MODE_SPECS[mode]
            self.assertEqual(set(main_specs), {target.output_key for target in targets})
            for target in targets:
                with self.subTest(job=target.job_name):
                    spec = main_specs[target.output_key]
                    self.assertEqual(spec["job_name"], target.job_name)
                    self.assertEqual(
                        spec["required_steps"],
                        (main_mod.EXACT_TREE_STEP, *target.required_steps),
                    )

    def test_both_reject_an_otherwise_successful_job_missing_a_test(self) -> None:
        cases = (
            ("ci", "skip_check", "CUT-SWITCH is set only by --certified --cut-switch"),
            ("machev", "skip", "applyMfaPacked past x15 probe and check (C25, sfxx)"),
            ("machev", "skip", "Crossings between compiled code and the runtime (U-RT-EVENTS)"),
            ("linkrest", "skip", "Crossings between compiled code and the runtime"),
        )
        for mode, key, missing in cases:
            with self.subTest(missing=missing):
                target = next(t for t in pr.MODE_TARGETS[mode][1] if t.output_key == key)
                main_steps = main_mod.MODE_SPECS[mode][1][key]["required_steps"]
                digest_step = pr.verified_digest_step(target.job_key, D_CHECK)
                pr_steps = (digest_step, *target.required_steps)
                steps = dict.fromkeys((*main_steps, *pr_steps, missing), "success")
                complete = [make_job(target.job_name, steps)]
                for required in (main_steps, pr_steps):
                    self.assertTrue(main_mod.job_verified(complete, target.job_name, required))
                del steps[missing]
                incomplete = [make_job(target.job_name, steps)]
                self.assertFalse(main_mod.job_verified(incomplete, target.job_name, pr_steps))
                self.assertFalse(main_mod.job_verified(incomplete, target.job_name, main_steps))


class FakeClock:
    def __init__(self, start: float = 0.0) -> None:
        self.now = start
        self.sleeps: list[float] = []

    def __call__(self) -> float:
        return self.now

    def sleep(self, seconds: float) -> None:
        self.sleeps.append(seconds)
        self.now += seconds


class ScriptedAPI:
    def __init__(self, handler) -> None:
        self.handler = handler
        self.calls: list[str] = []

    def __call__(self, path: str):
        self.calls.append(path)
        return self.handler(path, len(self.calls))


def _write_file(repo: Path, rel: str, content: str) -> None:
    path = repo / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")


def _git(repo: Path, *args: str) -> str:
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
    }
    return subprocess.check_output(
        ["git", *args],
        cwd=repo,
        text=True,
        env=env,
        stderr=subprocess.PIPE,
    ).strip()


class TestInputDigests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        _git(self.repo, "init", "-q", "-b", "main")
        # Copy the real workflow path checker and bench workflow so bench digest uses the real rules.
        _write_file(
            self.repo,
            "scripts/check-workflow-paths.py",
            (ROOT / "scripts/check-workflow-paths.py").read_text(encoding="utf-8"),
        )
        _write_file(
            self.repo,
            ".github/workflows/bench.yml",
            (ROOT / ".github/workflows/bench.yml").read_text(encoding="utf-8"),
        )
        _write_file(self.repo, ".github/workflows/ci.yml", "name: CI\n")
        _write_file(self.repo, ".github/workflows/machev-probe.yml", "name: MachEv\n")
        _write_file(self.repo, ".github/workflows/linkrest-a64.yml", "name: Linkrest\n")
        _write_file(self.repo, "Cargo.toml", "[workspace]\n")
        _write_file(self.repo, "crates/beamrt/src/gc.rs", "pub fn gc() {}\n")
        _write_file(self.repo, "crates/beamrt/src/gc/tests.rs", "#[test] fn t() {}\n")
        _write_file(self.repo, "crates/beamrt/tests/runtime_tests.rs", "#[test] fn rt() {}\n")
        _write_file(self.repo, "scripts/ci-bench.py", "# bench\n")
        _write_file(self.repo, "scripts/ci-pr-reuse.py", "# pr reuse\n")
        _write_file(self.repo, "scripts/test-ci-pr-reuse.py", "# pr reuse test\n")
        _write_file(self.repo, "scripts/stage-diff.py", "# stage\n")
        _write_file(self.repo, "scripts/orch-check.sh", "# orch\n")
        _write_file(self.repo, "scripts/image-diff.py", "# img\n")
        _write_file(self.repo, "proofs/Foo.lean", "theorem foo : True := by trivial\n")
        _write_file(self.repo, "proofs/scripts/f0-rundata-text.py", "# f0\n")
        _write_file(self.repo, "proofs/scripts/f0-rundata.sh", "# f0 sh\n")
        _write_file(self.repo, "proofs/scripts/extract-inputs.py", "# extract\n")
        _write_file(self.repo, "proofs/BeamcProofs/Top/F0/RunData.lean", "-- rundata\n")
        _write_file(self.repo, "proofs/BeamcProofs/Top/F0/RunDataA64.lean", "-- rundata a64\n")
        _write_file(self.repo, "proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.lean", "-- divguard\n")
        for extra in main_mod.CHECK_EXTRA_INPUT_FILES:
            if extra.startswith("proofs/"):
                _write_file(self.repo, extra, f"-- {extra}\n")
        _write_file(self.repo, "docs/guide.md", "# guide\n")
        _write_file(self.repo, "README.md", "# readme\n")
        _write_file(self.repo, "examples/hello.erl", "-module(hello).\n")
        _write_file(self.repo, "crater/run.py", "# crater\n")
        _write_file(self.repo, "js/beamc-wasm/src/abi.ts", "export const X = 1;\n")
        _write_file(self.repo, "tools/machev-probe/run.sh", "# probe\n")
        _git(self.repo, "add", "-A")
        _git(self.repo, "commit", "-qm", "base")
        self.base_sha = _git(self.repo, "rev-parse", "HEAD")

        # Second commit keeps HEAD^1 distinct for bench digest tests.
        _write_file(self.repo, "proofs/Foo.lean", "theorem foo : True := by trivial -- v2\n")
        _git(self.repo, "add", "proofs/Foo.lean")
        _git(self.repo, "commit", "-qm", "lean-only")
        self.head_sha = _git(self.repo, "rev-parse", "HEAD")

    def _digests(self, ref: str = "HEAD", base_ref: str = "HEAD^1", allow_regression: str = "0") -> dict[str, str]:
        out: dict[str, str] = {}
        for key in pr.VALID_JOB_KEYS:
            val = pr.compute_digest(
                key,
                ref=ref,
                base_ref=base_ref,
                allow_regression=allow_regression,
                cwd=str(self.repo),
            )
            self.assertIsNotNone(val, key)
            assert val is not None
            self.assertRegex(val, r"^[0-9a-f]{24}$", key)
            out[key] = val
        return out

    def _commit_change(self, rel: str, content: str) -> str:
        _write_file(self.repo, rel, content)
        _git(self.repo, "add", rel)
        _git(self.repo, "commit", "-qm", f"touch {rel}")
        return _git(self.repo, "rev-parse", "HEAD")

    def test_unrelated_lean_change_preserves_all_digests(self) -> None:
        before = self._digests(ref=self.base_sha, base_ref=self.base_sha)
        after = self._digests(ref=self.head_sha, base_ref=self.base_sha)
        self.assertEqual(before, after)

    def test_check_required_proofs_and_unknown_files_change_digest(self) -> None:
        baseline = self._digests()
        required = sorted(
            {
                *{p for p in main_mod.CHECK_EXTRA_INPUT_FILES if p.startswith("proofs/")},
                "proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.lean",
                "proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.txt",
                "proofs/scripts/f0-rundata-text.py",
                "proofs/scripts/f0-rundata.sh",
                "proofs/BeamcProofs/Top/F0/RunData.lean",
                "proofs/BeamcProofs/Top/F0/RunDataA64.lean",
                "proofs/scripts/extract-inputs.py",
                "crates/beamrt/src/gc.rs",
                "scripts/ci-pr-reuse.py",
                "scripts/test-ci-pr-reuse.py",
                ".github/workflows/ci.yml",
                "mystery/unknown.dat",
            }
        )
        for rel in required:
            with self.subTest(rel=rel):
                _git(self.repo, "reset", "--hard", self.head_sha)
                sha = self._commit_change(rel, f"changed {rel}\n")
                cur = self._digests(ref=sha, base_ref=self.base_sha)
                self.assertNotEqual(cur["check"], baseline["check"], rel)
                self.assertNotEqual(cur["check_aarch64"], baseline["check_aarch64"], rel)
                # Job-scoped digest prefixes keep check and check_aarch64 distinct.
                self.assertNotEqual(cur["check"], cur["check_aarch64"], rel)

    def test_reuse_scripts_are_never_excluded_from_any_digest(self) -> None:
        for script_path in (
            "scripts/ci-main-reuse.py",
            "scripts/ci-pr-reuse.py",
            "scripts/test-ci-pr-reuse.py",
        ):
            self.assertFalse(pr.outside_check(script_path), script_path)
            self.assertFalse(pr.outside_wasm(script_path), script_path)
            self.assertFalse(pr.outside_machev(script_path), script_path)
            self.assertFalse(pr.outside_linkrest(script_path), script_path)
            sha = self._commit_change(script_path, "# changed\n")
            before = self._digests(ref=f"{sha}^1", base_ref=self.base_sha)
            after = self._digests(ref=sha, base_ref=self.base_sha)
            for key in pr.VALID_JOB_KEYS:
                self.assertNotEqual(after[key], before[key], (script_path, key))

    def test_machev_exclusion_rules_match_workflow(self) -> None:
        for excluded in (
            "proofs/Foo.lean",
            "docs/a.md",
            "examples/a.erl",
            "crater/a.rs",
            "js/a.ts",
            "crates/beamrt/tests/runtime_tests.rs",
            "crates/beamrt/src/gc/tests.rs",
            "scripts/stage-diff.py",
            "scripts/orch-check.sh",
            "scripts/image-diff.py",
            ".github/workflows/ci.yml",
            ".github/workflows/other.yaml",
            "README.md",
        ):
            self.assertTrue(pr.outside_machev(excluded), excluded)
        for included in (
            "crates/beamrt/src/gc.rs",
            "crates/a.md",
            "tools/machev-probe/README.md",
            "scripts/a.md",
            "scripts/ci-pr-reuse.py",
            ".github/workflows/machev-probe.yml",
            "Cargo.lock",
            "unknown/file",
        ):
            self.assertFalse(pr.outside_machev(included), included)

    def test_bench_tracks_head_base_allow_regression_and_fails_open_without_base(self) -> None:
        d0 = pr.compute_digest("bench", ref=self.head_sha, base_ref=self.base_sha, allow_regression="0", cwd=str(self.repo))
        d1 = pr.compute_digest("bench", ref=self.head_sha, base_ref=self.base_sha, allow_regression="1", cwd=str(self.repo))
        self.assertIsNotNone(d0)
        self.assertIsNotNone(d1)
        self.assertNotEqual(d0, d1)

        # Invalid allow_regression fails open.
        self.assertIsNone(
            pr.compute_digest("bench", ref=self.head_sha, base_ref=self.base_sha, allow_regression="true", cwd=str(self.repo))
        )

        # Missing base ref (root commit's HEAD^1) fails open.
        self.assertIsNone(
            pr.compute_digest("bench", ref=self.base_sha, base_ref=f"{self.base_sha}^1", allow_regression="0", cwd=str(self.repo))
        )

        # Relevant change on HEAD changes digest.
        changed_head = self._commit_change("crates/beamrt/src/gc.rs", "pub fn gc() { /* v2 */ }\n")
        d_head = pr.compute_digest("bench", ref=changed_head, base_ref=self.base_sha, allow_regression="0", cwd=str(self.repo))
        self.assertNotEqual(d0, d_head)

        # Relevant change on base changes digest even when head tree is identical.
        _git(self.repo, "checkout", "-qb", "alt-base", self.base_sha)
        alt_base = self._commit_change("crates/beamrt/src/gc.rs", "pub fn gc() { /* base2 */ }\n")
        d_base = pr.compute_digest("bench", ref=self.head_sha, base_ref=alt_base, allow_regression="0", cwd=str(self.repo))
        self.assertNotEqual(d0, d_base)

        # Non-bench change on base (proofs/Foo.lean) keeps digest identical.
        _git(self.repo, "checkout", "-qb", "lean-base", self.base_sha)
        lean_base = self._commit_change("proofs/Foo.lean", "theorem foo : True := by trivial -- base\n")
        d_lean_base = pr.compute_digest("bench", ref=self.head_sha, base_ref=lean_base, allow_regression="0", cwd=str(self.repo))
        self.assertEqual(d0, d_lean_base)

    def test_cli_digest_and_plan_tag(self) -> None:
        gh_out = self.repo / "gh.out"
        rc = subprocess.run(
            ["python3", str(SCRIPT_PATH), "digest", "check", "--github-output", str(gh_out)],
            cwd=self.repo,
            check=True,
            capture_output=True,
            text=True,
        ).returncode
        self.assertEqual(rc, 0)
        lines = gh_out.read_text(encoding="utf-8").splitlines()
        self.assertEqual(len(lines), 1)
        self.assertRegex(lines[0], r"^digest=check=[0-9a-f]{24}$")

        # plan-tag ready vs draft for ci.
        tag_ready = pr.format_plan_tag("ci", {"check": D_CHECK, "check_aarch64": D_A64, "wasm": D_WASM}, draft=False)
        self.assertEqual(tag_ready, f"ready check={D_CHECK} check_aarch64={D_A64} wasm={D_WASM}")
        tag_draft = pr.format_plan_tag("ci", {"check": D_CHECK}, draft=True)
        self.assertEqual(tag_draft, f"draft check={D_CHECK}")

    def test_bench_expected_base_and_stdlib_parser_parity(self) -> None:
        # Non-merge commit rejected when expected_base is supplied.
        self.assertIsNone(
            pr.compute_digest(
                "bench",
                ref=self.head_sha,
                base_ref="HEAD^1",
                expected_base=self.base_sha,
                cwd=str(self.repo),
            )
        )
        # Create a real merge commit whose first parent is base_sha and second parent is head_sha.
        _git(self.repo, "checkout", "-qb", "merge-base", self.base_sha)
        _git(self.repo, "merge", "--no-ff", "-qm", "merge pr", self.head_sha)
        merge_sha = _git(self.repo, "rev-parse", "HEAD")

        d_ok = pr.compute_digest(
            "bench",
            ref=merge_sha,
            base_ref="HEAD^1",
            expected_base=self.base_sha,
            cwd=str(self.repo),
        )
        self.assertIsNotNone(d_ok)
        assert d_ok is not None
        self.assertRegex(d_ok, r"^[0-9a-f]{24}$")

        # Mismatched expected_base or invalid SHA fails open.
        self.assertIsNone(
            pr.compute_digest(
                "bench",
                ref=merge_sha,
                base_ref="HEAD^1",
                expected_base=self.head_sha,
                cwd=str(self.repo),
            )
        )
        self.assertIsNone(
            pr.compute_digest(
                "bench",
                ref=merge_sha,
                base_ref="HEAD^1",
                expected_base="not-a-sha",
                cwd=str(self.repo),
            )
        )

        # Shallow clone with --depth=2 still verifies HEAD^2 and HEAD^1 == expected_base.
        with tempfile.TemporaryDirectory() as clone_dir:
            _git(self.repo, "clone", "-q", "--depth=2", self.repo.as_uri(), clone_dir)
            d_shallow = pr.compute_digest(
                "bench",
                ref="HEAD",
                base_ref="HEAD^1",
                expected_base=self.base_sha,
                cwd=clone_dir,
            )
            self.assertEqual(d_shallow, d_ok)

        # Pure-stdlib parser matches check-workflow-paths.py (PyYAML) exactly.
        wfpaths = _load("wfpaths_parity", ROOT / "scripts/check-workflow-paths.py")
        bench_text = (ROOT / ".github/workflows/bench.yml").read_text(encoding="utf-8")
        self.assertEqual(
            pr._parse_workflow_pr_paths(bench_text),
            wfpaths.triggers("bench.yml")["pull_request"],
        )

        # Compute bench digest with PyYAML blocked to prove zero PyYAML runtime dependency.
        saved_yaml = sys.modules.get("yaml")
        sys.modules["yaml"] = None  # type: ignore[assignment]
        try:
            d_no_yaml = pr.compute_digest(
                "bench",
                ref=merge_sha,
                base_ref="HEAD^1",
                expected_base=self.base_sha,
                cwd=str(self.repo),
            )
            self.assertEqual(d_no_yaml, d_ok)
        finally:
            if saved_yaml is None:
                sys.modules.pop("yaml", None)
            else:
                sys.modules["yaml"] = saved_yaml

        # Malformed workflow texts fail closed (raise ValueError -> digest returns None).
        for bad_text in (
            "name: Empty\n",
            "on:\n  push:\n    paths:\n      - a\n",
            "on:\n  pull_request:\n    paths: [a, b]\n",
            "on:\n  pull_request:\n\tpaths:\n\t  - a\n",
            "on:\n  pull_request:\n    paths:\njobs: {}\n",
        ):
            with self.subTest(bad=bad_text), self.assertRaises(ValueError):
                pr._parse_workflow_pr_paths(bad_text)


class TestPRReusePlanner(unittest.TestCase):
    def _ci_digests(self) -> dict[str, str]:
        return {"check": D_CHECK, "check_aarch64": D_A64, "wasm": D_WASM}

    def test_draft_vs_ready_isolation(self) -> None:
        ci_specs = {s.output_key: s for s in pr.MODE_TARGETS["ci"][1]}
        draft_check = verified_job(ci_specs["skip_check"], D_CHECK, steps=pr.CHECK_DRAFT_REQUIRED_STEPS)
        ready_check = verified_job(ci_specs["skip_check"], D_CHECK, steps=pr.CHECK_READY_REQUIRED_STEPS)

        # Ready MUST NOT reuse a completed Draft run missing verify_encoded.
        api_draft_only = ScriptedAPI(
            lambda path, _: (
                {"workflow_runs": [make_run(100)]}
                if "/runs?" in path
                else {"total_count": 1, "jobs": [draft_check]}
            )
        )
        self.assertEqual(
            pr.plan_pr_reuse("ci", REPO, BRANCH, 200, api_draft_only, self._ci_digests(), draft=False),
            {"skip_check": False, "skip_check_aarch64": False, "skip_wasm": False},
        )

        # Ready MUST NOT wait on an in-flight Draft run.
        clock = FakeClock()
        api_active_draft = ScriptedAPI(
            lambda path, _: (
                {"workflow_runs": [make_run(100, status="in_progress", conclusion=None)]}
                if "/runs?" in path
                else {
                    "total_count": 1,
                    "jobs": [make_plan_job(f"draft check={D_CHECK}")],
                }
            )
        )
        out = pr.plan_pr_reuse(
            "ci", REPO, BRANCH, 200, api_active_draft, self._ci_digests(),
            draft=False, clock=clock, sleep=clock.sleep,
        )
        self.assertEqual(out, {"skip_check": False, "skip_check_aarch64": False, "skip_wasm": False})
        self.assertEqual(clock.sleeps, [])

        # Ready green run CAN be reused by Draft (and Draft leaves aarch64/wasm false).
        api_ready = ScriptedAPI(
            lambda path, _: (
                {"workflow_runs": [make_run(100)]}
                if "/runs?" in path
                else {"total_count": 1, "jobs": [ready_check]}
            )
        )
        self.assertEqual(
            pr.plan_pr_reuse("ci", REPO, BRANCH, 200, api_ready, self._ci_digests(), draft=True),
            {"skip_check": True, "skip_check_aarch64": False, "skip_wasm": False},
        )

        # Draft green run CAN be reused by Draft.
        self.assertEqual(
            pr.plan_pr_reuse("ci", REPO, BRANCH, 200, api_draft_only, self._ci_digests(), draft=True),
            {"skip_check": True, "skip_check_aarch64": False, "skip_wasm": False},
        )

    def test_strict_step_verification_for_all_modes(self) -> None:
        cases = [
            ("ci", self._ci_digests(), "skip_check", D_CHECK),
            ("ci", self._ci_digests(), "skip_check_aarch64", D_A64),
            ("ci", self._ci_digests(), "skip_wasm", D_WASM),
            ("machev", {"machev": D_MACHEV}, "skip", D_MACHEV),
            ("linkrest", {"linkrest": D_LINK}, "skip", D_LINK),
        ]
        for mode, digests, out_key, digest in cases:
            spec = next(s for s in pr.MODE_TARGETS[mode][1] if s.output_key == out_key)
            # All steps pass -> reuse.
            ok_job = verified_job(spec, digest)
            api_ok = ScriptedAPI(
                lambda path, _, j=ok_job: (
                    {"workflow_runs": [make_run(50)]}
                    if "/runs?" in path
                    else {"total_count": 1, "jobs": [j]}
                )
            )
            self.assertTrue(
                pr.plan_pr_reuse(mode, REPO, BRANCH, 100, api_ok, digests)[out_key],
                (mode, out_key),
            )
            # Missing or failing any single required step -> no reuse.
            for req in spec.required_steps:
                for bad in ("failure", "skipped"):
                    with self.subTest(mode=mode, out_key=out_key, step=req, bad=bad):
                        bad_job = verified_job(spec, digest, overrides={req: bad})
                        api_bad = ScriptedAPI(
                            lambda path, _, j=bad_job: (
                                {"workflow_runs": [make_run(50)]}
                                if "/runs?" in path
                                else {"total_count": 1, "jobs": [j]}
                            )
                        )
                        self.assertFalse(
                            pr.plan_pr_reuse(mode, REPO, BRANCH, 100, api_bad, digests)[out_key]
                        )

        # Bench single target vs skip_bench_all.
        bx, ba = pr.MODE_TARGETS["bench"][1]
        api_one = ScriptedAPI(
            lambda path, _: (
                {"workflow_runs": [make_run(60)]}
                if "/runs?" in path
                else {
                    "total_count": 2,
                    "jobs": [
                        verified_job(bx, D_BENCH),
                        verified_job(ba, D_BENCH, overrides={ba.required_steps[-1]: "failure"}),
                    ],
                }
            )
        )
        self.assertEqual(
            pr.plan_pr_reuse("bench", REPO, BRANCH, 100, api_one, {"bench": D_BENCH}),
            {"skip_bench_x86_64": True, "skip_bench_aarch64": False, "skip_bench_all": False},
        )
        api_both = ScriptedAPI(
            lambda path, _: (
                {"workflow_runs": [make_run(60)]}
                if "/runs?" in path
                else {"total_count": 2, "jobs": [verified_job(bx, D_BENCH), verified_job(ba, D_BENCH)]}
            )
        )
        self.assertEqual(
            pr.plan_pr_reuse("bench", REPO, BRANCH, 100, api_both, {"bench": D_BENCH}),
            {"skip_bench_x86_64": True, "skip_bench_aarch64": True, "skip_bench_all": True},
        )

    def test_security_boundaries_and_fail_open(self) -> None:
        spec = pr.MODE_TARGETS["machev"][1][0]
        good = verified_job(spec, D_MACHEV)

        # Fork runs, run_id >= current_run_id, and non-PR events are rejected.
        api_bad_runs = ScriptedAPI(
            lambda path, _: {
                "workflow_runs": [
                    make_run(10, repo="someone/beamc"),
                    make_run(100),  # equal to current_run_id
                    make_run(150),  # newer than current_run_id
                    make_run(20, event="push"),
                ]
            }
        )
        self.assertEqual(
            pr.plan_pr_reuse("machev", REPO, BRANCH, 100, api_bad_runs, {"machev": D_MACHEV}),
            {"skip": False},
        )
        self.assertEqual(len(api_bad_runs.calls), 1)

        # Fork current PR (--head-repo mismatch) fails open without calling the API.
        api_unused = ScriptedAPI(lambda path, _: (_ for _ in ()).throw(AssertionError(path)))
        self.assertEqual(
            pr.plan_pr_reuse(
                "machev", REPO, BRANCH, 100, api_unused, {"machev": D_MACHEV}, head_repo="fork/beamc"
            ),
            {"skip": False},
        )

        # Missing or mismatched Verified inputs digest step rejects reuse.
        for bad_job in (
            verified_job(spec, D_MACHEV, include_digest_step=False),
            verified_job(spec, D_OTHER),
            make_plan_job(f"ready machev={D_MACHEV}"),  # plan step alone is never proof
        ):
            api = ScriptedAPI(
                lambda path, _, j=bad_job: (
                    {"workflow_runs": [make_run(50)]}
                    if "/runs?" in path
                    else {"total_count": 1, "jobs": [j]}
                )
            )
            self.assertEqual(
                pr.plan_pr_reuse("machev", REPO, BRANCH, 100, api, {"machev": D_MACHEV}),
                {"skip": False},
            )

        # Duplicate step where one occurrence fails rejects reuse.
        dup_job = dict(good)
        dup_job["steps"] = [*good["steps"], {"name": "Probe and check", "status": "completed", "conclusion": "failure"}]
        api_dup = ScriptedAPI(
            lambda path, _: (
                {"workflow_runs": [make_run(50)]}
                if "/runs?" in path
                else {"total_count": 1, "jobs": [dup_job]}
            )
        )
        self.assertEqual(
            pr.plan_pr_reuse("machev", REPO, BRANCH, 100, api_dup, {"machev": D_MACHEV}),
            {"skip": False},
        )

        # API error fails open.
        api_err = ScriptedAPI(lambda path, _: (_ for _ in ()).throw(urllib.error.URLError("down")))
        self.assertEqual(
            pr.plan_pr_reuse("machev", REPO, BRANCH, 100, api_err, {"machev": D_MACHEV}),
            {"skip": False},
        )

        # CLI without token writes false outputs plus empty reused_tag and exits 0.
        with tempfile.TemporaryDirectory() as tmp:
            gh_out = Path(tmp) / "out"
            rc = pr.main(["plan", "bench", "--token", "", "--github-output", str(gh_out)])
            self.assertEqual(rc, 0)
            self.assertEqual(
                gh_out.read_text(encoding="utf-8").splitlines(),
                [
                    "skip_bench_x86_64=false",
                    "skip_bench_aarch64=false",
                    "skip_bench_all=false",
                    "reused_tag=",
                ],
            )

    def test_origin_pointer_survives_window_overflow_in_o1(self) -> None:
        s_check, s_a64, s_wasm = pr.MODE_TARGETS["ci"][1]
        origin_jobs = [
            make_plan_job(f"ready check={D_CHECK} check_aarch64={D_A64} wasm={D_WASM}"),
            verified_job(s_check, D_CHECK),
            verified_job(s_a64, D_A64),
            verified_job(s_wasm, D_WASM),
        ]
        reused_str = f"check={D_CHECK}@10 check_aarch64={D_A64}@10 wasm={D_WASM}@10"
        relay_jobs = [make_plan_job(f"ready check={D_CHECK} check_aarch64={D_A64} wasm={D_WASM}", reused_tag=reused_str)]
        # Origin run 10 followed by 15 relay runs (11..25): run 10 falls outside max_completed_runs=10.
        runs = [make_run(rid) for rid in range(25, 9, -1)]

        def handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": runs}
            if path == f"/repos/{REPO}/actions/runs/10":
                return make_run(10, status="completed", conclusion="success")
            if "/runs/10/jobs" in path:
                return {"total_count": 4, "jobs": origin_jobs}
            if "/runs/25/jobs" in path:
                return {"total_count": 1, "jobs": relay_jobs}
            raise AssertionError(f"unexpected extra API call: {path}")

        api = ScriptedAPI(handler)
        outputs, origins = pr.plan_pr_reuse_with_origins(
            "ci", REPO, BRANCH, 26, api, self._ci_digests(), max_completed_runs=10
        )
        self.assertEqual(outputs, {"skip_check": True, "skip_check_aarch64": True, "skip_wasm": True})
        self.assertEqual(origins, {"skip_check": 10, "skip_check_aarch64": 10, "skip_wasm": 10})
        self.assertEqual(pr.format_reused_tag("ci", self._ci_digests(), origins), reused_str)
        # O(1): list runs + run 25 jobs + origin run 10 metadata + origin run 10 jobs.
        self.assertEqual(len(api.calls), 4)

    def test_origin_pointer_rejects_invalid_targets_and_supports_split_bench(self) -> None:
        s_check = pr.MODE_TARGETS["ci"][1][0]
        bad_origin_cases = [
            ("future_id", 200, make_run(200), [verified_job(s_check, D_CHECK)], False),
            ("fork", 10, make_run(10, repo="fork/beamc"), [verified_job(s_check, D_CHECK)], False),
            ("non_pr", 10, make_run(10, event="push"), [verified_job(s_check, D_CHECK)], False),
            ("incomplete", 10, make_run(10, status="in_progress", conclusion=None), [verified_job(s_check, D_CHECK)], False),
            ("wrong_digest", 10, make_run(10), [verified_job(s_check, D_OTHER)], False),
            ("missing_step", 10, make_run(10), [verified_job(s_check, D_CHECK, overrides={pr.CHECK_VERIFY_ENCODED_STEP: "failure"})], False),
            ("transitive_only", 15, make_run(15), [make_plan_job(f"ready check={D_CHECK}", reused_tag=f"check={D_CHECK}@10")], False),
            ("ready_rejects_draft_origin", 10, make_run(10), [verified_job(s_check, D_CHECK, steps=pr.CHECK_DRAFT_REQUIRED_STEPS)], False),
        ]
        for label, origin_id, origin_meta, origin_jobs, draft in bad_origin_cases:
            with self.subTest(case=label):
                relay = [make_plan_job(f"ready check={D_CHECK}", reused_tag=f"check={D_CHECK}@{origin_id}")]

                def handler(path: str, _call: int, om=origin_meta, oj=origin_jobs, oid=origin_id):
                    if "/runs?" in path:
                        return {"workflow_runs": [make_run(50)]}
                    if "/runs/50/jobs" in path:
                        return {"total_count": 1, "jobs": relay}
                    if path == f"/repos/{REPO}/actions/runs/{oid}":
                        if oid >= 100:
                            raise AssertionError("must not fetch origin_id >= current_run_id")
                        return om
                    if f"/runs/{oid}/jobs" in path:
                        return {"total_count": len(oj), "jobs": oj}
                    raise AssertionError(path)

                out = pr.plan_pr_reuse(
                    "ci", REPO, BRANCH, 100, ScriptedAPI(handler), self._ci_digests(), draft=draft
                )
                self.assertEqual(out, {"skip_check": False, "skip_check_aarch64": False, "skip_wasm": False})

        # Split-origin bench: x86_64 from run 10, aarch64 from run 11, relayed via run 25.
        bx, ba = pr.MODE_TARGETS["bench"][1]
        relay_tag = f"bench={D_BENCH}@10 bench={D_BENCH}@11"
        self.assertEqual(
            pr.format_reused_tag("bench", {"bench": D_BENCH}, {"skip_bench_x86_64": 10, "skip_bench_aarch64": 10}),
            f"bench={D_BENCH}@10",
        )
        self.assertEqual(
            pr.format_reused_tag("bench", {"bench": D_BENCH}, {"skip_bench_x86_64": 10, "skip_bench_aarch64": 11}),
            relay_tag,
        )

        def bench_handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(25)]}
            if "/runs/25/jobs" in path:
                return {"total_count": 1, "jobs": [make_plan_job(f"ready bench={D_BENCH}", reused_tag=relay_tag)]}
            if path == f"/repos/{REPO}/actions/runs/10":
                return make_run(10, status="completed", conclusion="failure")
            if "/runs/10/jobs" in path:
                return {"total_count": 1, "jobs": [verified_job(bx, D_BENCH)]}
            if path == f"/repos/{REPO}/actions/runs/11":
                return make_run(11, status="completed", conclusion="cancelled")
            if "/runs/11/jobs" in path:
                return {"total_count": 1, "jobs": [verified_job(ba, D_BENCH)]}
            raise AssertionError(path)

        outputs, origins = pr.plan_pr_reuse_with_origins(
            "bench", REPO, BRANCH, 100, ScriptedAPI(bench_handler), {"bench": D_BENCH}
        )
        self.assertEqual(outputs, {"skip_bench_x86_64": True, "skip_bench_aarch64": True, "skip_bench_all": True})
        self.assertEqual(origins, {"skip_bench_x86_64": 10, "skip_bench_aarch64": 11})

    def test_completed_partial_failure_or_cancelled_run_reuses_only_green_jobs(self) -> None:
        s_check, s_a64, s_wasm = pr.MODE_TARGETS["ci"][1]
        # Full green older run (run 40) must be checked before partially failed newer run (run 50).
        order: list[str] = []

        def priority_handler(path: str, _call: int):
            order.append(path)
            if "/runs?" in path:
                return {
                    "workflow_runs": [
                        make_run(50, status="completed", conclusion="failure"),
                        make_run(40, status="completed", conclusion="success"),
                    ]
                }
            if "/runs/40/jobs" in path:
                return {"total_count": 3, "jobs": [verified_job(s_check, D_CHECK), verified_job(s_a64, D_A64), verified_job(s_wasm, D_WASM)]}
            raise AssertionError(f"should not inspect run 50 after run 40 resolved all: {path}")

        outputs, origins = pr.plan_pr_reuse_with_origins(
            "ci", REPO, BRANCH, 100, ScriptedAPI(priority_handler), self._ci_digests()
        )
        self.assertEqual(outputs, {"skip_check": True, "skip_check_aarch64": True, "skip_wasm": True})
        self.assertEqual(origins, {"skip_check": 40, "skip_check_aarch64": 40, "skip_wasm": 40})

        # Partial failure / cancelled completed run reuses only its individually verified green job.
        def partial_handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(60, status="completed", conclusion="failure")]}
            if "/runs/60/jobs" in path:
                return {
                    "total_count": 3,
                    "jobs": [
                        verified_job(s_check, D_CHECK),
                        verified_job(s_a64, D_A64, overrides={pr.CHECK_AARCH64_REQUIRED_STEPS[0]: "failure"}),
                        make_job("wasm", {pr.verified_digest_step("wasm", D_WASM): "success"}, conclusion="cancelled"),
                    ],
                }
            raise AssertionError(path)

        outputs, origins = pr.plan_pr_reuse_with_origins(
            "ci", REPO, BRANCH, 100, ScriptedAPI(partial_handler), self._ci_digests()
        )
        self.assertEqual(outputs, {"skip_check": True, "skip_check_aarch64": False, "skip_wasm": False})
        self.assertEqual(origins, {"skip_check": 60})

    def test_in_flight_wait_passes_after_poll(self) -> None:
        spec = pr.MODE_TARGETS["linkrest"][1][0]
        plan_job = make_plan_job(f"ready linkrest={D_LINK}")
        running_job = make_job(spec.job_name, {}, status="in_progress", conclusion=None)
        passed_job = verified_job(spec, D_LINK)
        poll_count = [0]

        def handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(90, status="in_progress", conclusion=None)]}
            if "/runs/90/jobs" in path:
                poll_count[0] += 1
                # Poll 1: initial discovery; Poll 2: still running; Poll 3: completed green with verified digest.
                if poll_count[0] < 3:
                    return {"total_count": 2, "jobs": [plan_job, running_job]}
                return {"total_count": 2, "jobs": [plan_job, passed_job]}
            raise AssertionError(f"unexpected path: {path}")

        clock = FakeClock()
        out = pr.plan_pr_reuse(
            "linkrest", REPO, BRANCH, 100, ScriptedAPI(handler), {"linkrest": D_LINK},
            poll_interval=20.0, wait_budget=100.0, clock=clock, sleep=clock.sleep,
        )
        self.assertEqual(out, {"skip": True})
        self.assertEqual(clock.sleeps, [20.0, 20.0])

    def test_in_flight_wait_stops_on_failure_drift_cancel_and_timeout(self) -> None:
        spec = pr.MODE_TARGETS["machev"][1][0]
        plan_ok = make_plan_job(f"ready machev={D_MACHEV}")
        plan_drift = make_plan_job(f"ready machev={D_OTHER}")
        running = make_job(spec.job_name, {}, status="in_progress", conclusion=None)
        failed = verified_job(spec, D_MACHEV, overrides={"Probe and check": "failure"})

        # Case 1: active job fails -> stop waiting immediately.
        polls = [0]

        def fail_handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(80, status="in_progress", conclusion=None)]}
            polls[0] += 1
            return {"total_count": 2, "jobs": [plan_ok, running if polls[0] == 1 else failed]}

        clock = FakeClock()
        self.assertEqual(
            pr.plan_pr_reuse(
                "machev", REPO, BRANCH, 100, ScriptedAPI(fail_handler), {"machev": D_MACHEV},
                poll_interval=20.0, wait_budget=100.0, clock=clock, sleep=clock.sleep,
            ),
            {"skip": False},
        )
        self.assertEqual(clock.sleeps, [20.0])

        # Case 2: active plan tag drifts -> drop candidate immediately.
        polls[0] = 0

        def drift_handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(81, status="in_progress", conclusion=None)]}
            polls[0] += 1
            return {"total_count": 2, "jobs": [plan_ok if polls[0] == 1 else plan_drift, running]}

        clock = FakeClock()
        self.assertEqual(
            pr.plan_pr_reuse(
                "machev", REPO, BRANCH, 100, ScriptedAPI(drift_handler), {"machev": D_MACHEV},
                poll_interval=20.0, wait_budget=100.0, clock=clock, sleep=clock.sleep,
            ),
            {"skip": False},
        )
        self.assertEqual(clock.sleeps, [20.0])

        # Case 3: active run completes before scheduling heavy job -> drop candidate.
        def cancelled_before_job(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(82, status="queued", conclusion=None)]}
            if "/runs/82/jobs" in path:
                return {"total_count": 1, "jobs": [plan_ok]}
            if path == f"/repos/{REPO}/actions/runs/82":
                return {"id": 82, "status": "completed", "conclusion": "cancelled"}
            raise AssertionError(path)

        clock = FakeClock()
        self.assertEqual(
            pr.plan_pr_reuse(
                "machev", REPO, BRANCH, 100, ScriptedAPI(cancelled_before_job), {"machev": D_MACHEV},
                poll_interval=20.0, wait_budget=100.0, clock=clock, sleep=clock.sleep,
            ),
            {"skip": False},
        )
        self.assertEqual(clock.sleeps, [20.0])

        # Case 4: plan job still in progress -> never waited on.
        def plan_running(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(83, status="in_progress", conclusion=None)]}
            return {"total_count": 1, "jobs": [make_plan_job(f"ready machev={D_MACHEV}", status="in_progress", conclusion=None)]}

        clock = FakeClock()
        self.assertEqual(
            pr.plan_pr_reuse(
                "machev", REPO, BRANCH, 100, ScriptedAPI(plan_running), {"machev": D_MACHEV},
                poll_interval=20.0, wait_budget=100.0, clock=clock, sleep=clock.sleep,
            ),
            {"skip": False},
        )
        self.assertEqual(clock.sleeps, [])

        # Case 5: wait budget exhausted while still running -> fail-open after budget.
        def forever_running(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(84, status="in_progress", conclusion=None)]}
            return {"total_count": 2, "jobs": [plan_ok, running]}

        clock = FakeClock()
        self.assertEqual(
            pr.plan_pr_reuse(
                "machev", REPO, BRANCH, 100, ScriptedAPI(forever_running), {"machev": D_MACHEV},
                poll_interval=20.0, wait_budget=45.0, clock=clock, sleep=clock.sleep,
            ),
            {"skip": False},
        )
        self.assertEqual(clock.sleeps, [20.0, 20.0, 5.0])

    def test_in_flight_ci_partial_resolution(self) -> None:
        s_check, s_a64, s_wasm = pr.MODE_TARGETS["ci"][1]
        plan_ok = make_plan_job(f"ready check={D_CHECK} check_aarch64={D_A64} wasm={D_WASM}")
        j_check_run = make_job("check", {}, status="in_progress", conclusion=None)
        j_wasm_run = make_job("wasm", {}, status="in_progress", conclusion=None)
        j_check_ok = verified_job(s_check, D_CHECK)
        j_a64_fail = verified_job(s_a64, D_A64, overrides={pr.CHECK_AARCH64_REQUIRED_STEPS[0]: "failure"})
        j_wasm_fail = verified_job(s_wasm, D_WASM, overrides={pr.WASM_REQUIRED_STEPS[0]: "cancelled"})
        polls = [0]

        def handler(path: str, _call: int):
            if "/runs?" in path:
                return {"workflow_runs": [make_run(70, status="in_progress", conclusion=None)]}
            polls[0] += 1
            if polls[0] == 1:
                return {"total_count": 4, "jobs": [plan_ok, j_check_run, j_a64_fail, j_wasm_run]}
            return {"total_count": 4, "jobs": [plan_ok, j_check_ok, j_a64_fail, j_wasm_fail]}

        clock = FakeClock()
        out = pr.plan_pr_reuse(
            "ci", REPO, BRANCH, 100, ScriptedAPI(handler), self._ci_digests(),
            poll_interval=20.0, wait_budget=100.0, clock=clock, sleep=clock.sleep,
        )
        self.assertEqual(out, {"skip_check": True, "skip_check_aarch64": False, "skip_wasm": False})
        self.assertEqual(clock.sleeps, [20.0])


class TestWorkflowContracts(unittest.TestCase):
    def test_four_workflows_wire_plan_digests_concurrency_and_safety(self) -> None:
        import yaml

        wf_dir = ROOT / ".github" / "workflows"
        expected_heavy = {
            "ci.yml": {"check", "check-aarch64", "wasm"},
            "machev-probe.yml": {"machev-probe"},
            "linkrest-a64.yml": {"linkrest-aarch64"},
            "bench.yml": {"Bench (linux-x86_64)", "Bench (linux-aarch64)"},
        }
        expected_digest_calls = {
            ("ci.yml", "check"): "digest check",
            ("ci.yml", "check-aarch64"): "digest check_aarch64",
            ("ci.yml", "wasm"): "digest wasm",
            ("machev-probe.yml", "machev-probe"): "digest machev",
            ("linkrest-a64.yml", "linkrest-aarch64"): "digest linkrest",
            ("bench.yml", "bench"): "digest bench",
        }

        for wf_name, (mode_wf, specs) in (
            ("ci.yml", pr.MODE_TARGETS["ci"]),
            ("machev-probe.yml", pr.MODE_TARGETS["machev"]),
            ("linkrest-a64.yml", pr.MODE_TARGETS["linkrest"]),
            ("bench.yml", pr.MODE_TARGETS["bench"]),
        ):
            self.assertEqual(wf_name, mode_wf)
            raw = (wf_dir / wf_name).read_text(encoding="utf-8")
            doc = yaml.safe_load(raw)
            self.assertEqual(
                doc["permissions"],
                {"contents": "read", "actions": "read", "pull-requests": "read"},
                wf_name,
            )
            self.assertNotIn("concurrency", doc, wf_name)
            jobs = doc["jobs"]
            self.assertIn("plan", jobs, wf_name)
            plan_job = jobs["plan"]
            self.assertEqual(plan_job["timeout-minutes"], 10, wf_name)
            self.assertIn(
                "PR reuse plan (${{ steps.pr-digests.outputs.tag }})",
                [s.get("name") for s in plan_job["steps"]],
                wf_name,
            )
            verified_marker = next(
                s for s in plan_job["steps"]
                if s.get("name") == "PR reuse verified (${{ steps.pr-reuse.outputs.reused_tag }})"
            )
            self.assertTrue(verified_marker.get("continue-on-error"), wf_name)
            self.assertIn("steps.pr-reuse.outputs.reused_tag != ''", verified_marker.get("if", ""), wf_name)
            groups = {jid: jdef["concurrency"]["group"] for jid, jdef in jobs.items()}
            self.assertEqual(len(set(groups.values())), len(groups), groups)
            for jid, jdef in jobs.items():
                self.assertEqual(
                    jdef["concurrency"]["cancel-in-progress"],
                    "${{ github.ref != 'refs/heads/main' }}",
                    f"{wf_name}:{jid}",
                )
                for step in jdef.get("steps", []):
                    uses = str(step.get("uses", ""))
                    if uses.startswith("actions/cache/save@"):
                        self.assertIn("refs/heads/main", step.get("if", ""), f"{wf_name}:{jid}")

            # Heavy job names and required step names stay exact.
            steps_by_display: dict[str, set[str]] = {}
            for jid, jdef in jobs.items():
                names = {s.get("name") for s in jdef.get("steps", []) if "name" in s}
                if "name" in jdef and "${{ matrix.target }}" in jdef["name"]:
                    for item in jdef["strategy"]["matrix"]["include"]:
                        resolved = jdef["name"].replace("${{ matrix.target }}", item["target"])
                        steps_by_display[resolved] = names
                else:
                    steps_by_display[jdef.get("name", jid)] = names
            for heavy_name in expected_heavy[wf_name]:
                self.assertIn(heavy_name, steps_by_display, wf_name)
            for spec in specs:
                self.assertIn(spec.job_name, steps_by_display, wf_name)
                for req_step in spec.required_steps:
                    self.assertIn(req_step, steps_by_display[spec.job_name], (wf_name, spec.job_name, req_step))

            # Heavy jobs wire pr-digest + Verified inputs digest step.
            for (c_wf, c_job), needle in expected_digest_calls.items():
                if c_wf != wf_name:
                    continue
                steps = jobs[c_job]["steps"]
                digest_step = next(s for s in steps if s.get("id") == "pr-digest")
                self.assertIn(needle, digest_step["run"])
                self.assertIn("github.event_name == 'pull_request'", digest_step["if"])
                verified_step = next(
                    s for s in steps if s.get("name") == "Verified inputs digest ${{ steps.pr-digest.outputs.digest }}"
                )
                self.assertIn("steps.pr-digest.outputs.digest != ''", verified_step["if"])

        ci_raw = (wf_dir / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("scripts/test-ci-pr-reuse.py", ci_raw)

        # Bench label matches the existing run_bench step consistently,
        # all 3 bench digest invocations pass --expected-base, and plan checkout omits check-workflow-paths.py.
        bench_doc = yaml.safe_load((wf_dir / "bench.yml").read_text(encoding="utf-8"))
        bench_plan_steps = bench_doc["jobs"]["plan"]["steps"]
        bench_plan_raw = str(bench_plan_steps)
        self.assertIn("perf-regression-ok", bench_plan_raw)
        self.assertNotIn("allow-regression')", bench_plan_raw)
        self.assertNotIn("check-workflow-paths.py", bench_plan_steps[0]["with"]["sparse-checkout"])
        for step in (
            next(s for s in bench_plan_steps if s.get("id") == "pr-digests"),
            next(s for s in bench_plan_steps if s.get("id") == "pr-reuse"),
            next(s for s in bench_doc["jobs"]["bench"]["steps"] if s.get("id") == "pr-digest"),
        ):
            self.assertIn('--expected-base "$BASE_SHA"', step["run"])
            self.assertEqual(step["env"]["BASE_SHA"], "${{ github.event.pull_request.base.sha }}")

        # Zero Lean/lake/elan/lean-action/setup-aeneas.sh invocations in any workflow job.
        lean_re = re.compile(r"(?m)^\s*(?:- )?(?:run:\s*)?(?:bash\s+)?(?:(?:lean|lake|elan)\b|\S*setup-aeneas\.sh\b|uses:\s*.*lean-action)")
        for path in sorted(wf_dir.glob("*.yml")):
            jobs_section = path.read_text(encoding="utf-8").split("\njobs:\n", 1)[1]
            self.assertNotRegex(jobs_section, lean_re, path.name)

    def test_precompiled_bench_includer_matches_check_workflow_paths(self) -> None:
        wfpaths = _load("wfpaths_check", ROOT / "scripts/check-workflow-paths.py")
        patterns = wfpaths.triggers("bench.yml")["pull_request"]
        include = pr._make_bench_includer()
        entries = pr._git_ls_tree("HEAD", cwd=str(ROOT))
        self.assertIsNotNone(entries)
        assert entries is not None
        for _, _, path_bytes in entries:
            path_str = path_bytes.decode("utf-8")
            expected = path_str in pr.REUSE_SCRIPT_FILES or wfpaths.matches(path_str, patterns)
            self.assertEqual(include(path_str), expected, path_str)


class TestRealRepoDigestTiming(unittest.TestCase):
    def test_real_tree_digest_speed_and_lean_only_invariance(self) -> None:
        has_base = (
            subprocess.run(
                ["git", "rev-parse", "--verify", "-q", "HEAD^1"],
                cwd=ROOT,
                capture_output=True,
                check=False,
            ).returncode
            == 0
        )
        timings: dict[str, float] = {}
        for key in pr.VALID_JOB_KEYS:
            if key == "bench" and not has_base:
                continue
            t0 = time.perf_counter()
            digest = pr.compute_digest(key, ref="HEAD", base_ref="HEAD^1", cwd=str(ROOT))
            dt_ms = (time.perf_counter() - t0) * 1000.0
            self.assertIsNotNone(digest, key)
            assert digest is not None
            self.assertRegex(digest, r"^[0-9a-f]{24}$", key)
            self.assertLess(dt_ms, 5000.0, f"{key} digest too slow: {dt_ms:.1f}ms")
            timings[key] = dt_ms
        # Pure unrelated Lean path is excluded from every job's input digest.
        self.assertTrue(pr.outside_check("proofs/BeamcProofs/UnrelatedSample.lean"))
        self.assertTrue(pr.outside_wasm("proofs/BeamcProofs/UnrelatedSample.lean"))
        self.assertTrue(pr.outside_machev("proofs/BeamcProofs/UnrelatedSample.lean"))
        self.assertTrue(pr.outside_linkrest("proofs/BeamcProofs/UnrelatedSample.lean"))


if __name__ == "__main__":
    unittest.main()
