#!/usr/bin/env python3
"""Unit tests for scripts/ci-main-reuse.py."""

from __future__ import annotations

import importlib.util
import io
from pathlib import Path
import subprocess
import tempfile
import unittest
import urllib.error


ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = ROOT / "scripts" / "ci-main-reuse.py"

_SPEC = importlib.util.spec_from_file_location("ci_main_reuse", SCRIPT_PATH)
assert _SPEC is not None and _SPEC.loader is not None
mod = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(mod)


REPO = "AFK-surf/beamc"
TREE_A = "a" * 40
TREE_B = "b" * 40
RUST_KEY = "2026112520dd"
LOCK_HASH = "825d45801fafec87bd5cd237506595ce46f8ccb4f2152c25f49d5c67af1a23cc"
TODAY = "2026-12-14"


def make_run(
    run_id: int,
    *,
    event: str = "pull_request",
    status: str = "completed",
    conclusion: str = "success",
    repo: str = REPO,
    tree_id: str = TREE_A,
) -> dict:
    return {
        "id": run_id,
        "event": event,
        "status": status,
        "conclusion": conclusion,
        "head_repository": {"full_name": repo} if repo is not None else None,
        "head_commit": {"tree_id": tree_id} if tree_id is not None else None,
    }


def make_job(
    name: str,
    step_conclusions: dict[str, str],
    *,
    status: str = "completed",
    conclusion: str = "success",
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


def full_ci_jobs() -> list[dict]:
    return [
        make_job(spec["job_name"], {s: "success" for s in spec["required_steps"]})
        for spec in mod.CI_JOB_SPECS.values()
    ]


def full_bench_jobs() -> list[dict]:
    return [
        make_job(spec["job_name"], {s: "success" for s in spec["required_steps"]})
        for spec in mod.BENCH_JOB_SPECS.values()
    ]


def full_machev_jobs() -> list[dict]:
    return [
        make_job(spec["job_name"], {s: "success" for s in spec["required_steps"]})
        for spec in mod.MACHEV_JOB_SPECS.values()
    ]


def make_cache_entry(
    prefix: str,
    *,
    rust_key: str = RUST_KEY,
    lock_hash: str = LOCK_HASH,
    day: str = TODAY,
    ref: str = "refs/heads/main",
) -> dict:
    return {
        "ref": ref,
        "key": f"{prefix}{rust_key}-{lock_hash}-{day}",
        "created_at": "2026-12-14T00:11:40.177277Z",
    }


class FakeGitHubAPI:
    def __init__(self, responses: dict[str, object]) -> None:
        self.responses = responses
        self.calls: list[str] = []

    def __call__(self, path: str) -> object:
        self.calls.append(path)
        for prefix, value in self.responses.items():
            if path.startswith(prefix):
                if isinstance(value, Exception):
                    raise value
                return value
        raise AssertionError(f"unexpected API call: {path}")


class FakeHTTPResponse:
    def __init__(self, body: str) -> None:
        self._buf = io.BytesIO(body.encode("utf-8"))

    def read(self) -> bytes:
        return self._buf.read()

    def __enter__(self) -> "FakeHTTPResponse":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        return None


class TestCiMainReuse(unittest.TestCase):
    def test_ci_all_jobs_skip_when_same_tree_green_and_exact_caches_present(self) -> None:
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs?event=pull_request&status=success": {
                    "workflow_runs": [make_run(101)]
                },
                "/repos/AFK-surf/beamc/actions/runs/101/jobs": {
                    "total_count": 4,
                    "jobs": full_ci_jobs(),
                },
                f"/repos/AFK-surf/beamc/actions/caches?ref=refs%2Fheads%2Fmain&key=ci-check-v4-Linux-nodebug-{RUST_KEY}-{LOCK_HASH}-{TODAY}": {
                    "actions_caches": [make_cache_entry("ci-check-v4-Linux-nodebug-")]
                },
                f"/repos/AFK-surf/beamc/actions/caches?ref=refs%2Fheads%2Fmain&key=ci-check-aarch64-v3-Linux-nodebug-{RUST_KEY}-{LOCK_HASH}-{TODAY}": {
                    "actions_caches": [make_cache_entry("ci-check-aarch64-v3-Linux-nodebug-")]
                },
                f"/repos/AFK-surf/beamc/actions/caches?ref=refs%2Fheads%2Fmain&key=ci-wasm-v2-Linux-{RUST_KEY}-{LOCK_HASH}-{TODAY}": {
                    "actions_caches": [make_cache_entry("ci-wasm-v2-Linux-")]
                },
            }
        )
        out = mod.plan_reuse(
            "ci",
            REPO,
            TREE_A,
            api,
            rust_cachekey=RUST_KEY,
            cargo_lock_hash=LOCK_HASH,
            today_utc=TODAY,
        )
        self.assertEqual(
            out,
            {
                "skip_check": True,
                "skip_verify_check": True,
                "skip_check_aarch64": True,
                "skip_wasm": True,
            },
        )

    def test_rejects_external_fork_and_wrong_tree_and_non_pr_and_failed(self) -> None:
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs": {
                    "workflow_runs": [
                        make_run(1, repo="external-user/beamc"),
                        make_run(2, tree_id=TREE_B),
                        make_run(3, event="push"),
                        make_run(4, conclusion="failure"),
                        make_run(5, status="in_progress"),
                    ]
                },
            }
        )
        out = mod.plan_reuse(
            "ci",
            REPO,
            TREE_A,
            api,
            rust_cachekey=RUST_KEY,
            cargo_lock_hash=LOCK_HASH,
            today_utc=TODAY,
        )
        self.assertEqual(
            out,
            {
                "skip_check": False,
                "skip_verify_check": False,
                "skip_check_aarch64": False,
                "skip_wasm": False,
            },
        )
        self.assertEqual(len(api.calls), 1)

    def test_skipped_exact_tree_or_test_step_does_not_allow_skip(self) -> None:
        jobs = full_ci_jobs()
        # check: Exact PR head tree on main skipped (e.g. stacked PR or behind main)
        jobs[0]["steps"][0]["conclusion"] = "skipped"
        # wasm: one gate skipped
        jobs[3]["steps"][3]["conclusion"] = "skipped"
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs": {
                    "workflow_runs": [make_run(202)]
                },
                "/repos/AFK-surf/beamc/actions/runs/202/jobs": {
                    "total_count": 4,
                    "jobs": jobs,
                },
                "/repos/AFK-surf/beamc/actions/caches?ref=refs%2Fheads%2Fmain&key=ci-check-aarch64-v3-Linux-nodebug-": {
                    "actions_caches": [make_cache_entry("ci-check-aarch64-v3-Linux-nodebug-")]
                },
            }
        )
        out = mod.plan_reuse(
            "ci",
            REPO,
            TREE_A,
            api,
            rust_cachekey=RUST_KEY,
            cargo_lock_hash=LOCK_HASH,
            today_utc=TODAY,
        )
        self.assertEqual(
            out,
            {
                "skip_check": False,
                "skip_verify_check": True,
                "skip_check_aarch64": True,
                "skip_wasm": False,
            },
        )

    def test_cache_is_fresh_exact_rust_cachekey_and_main_ref_only(self) -> None:
        prefix = "ci-check-v4-Linux-nodebug-"
        # Exact match on refs/heads/main -> True
        self.assertTrue(
            mod.cache_is_fresh(
                {"actions_caches": [make_cache_entry(prefix)]},
                prefix,
                RUST_KEY,
                LOCK_HASH,
                TODAY,
            )
        )
        # Wrong rust_cachekey (e.g. @stable upgraded) -> False
        self.assertFalse(
            mod.cache_is_fresh(
                {"actions_caches": [make_cache_entry(prefix, rust_key="2026123199ff")]},
                prefix,
                RUST_KEY,
                LOCK_HASH,
                TODAY,
            )
        )
        # Non-main ref -> False
        self.assertFalse(
            mod.cache_is_fresh(
                {"actions_caches": [make_cache_entry(prefix, ref="refs/pull/123/merge")]},
                prefix,
                RUST_KEY,
                LOCK_HASH,
                TODAY,
            )
        )
        # Wrong day -> False
        self.assertFalse(
            mod.cache_is_fresh(
                {"actions_caches": [make_cache_entry(prefix, day="2026-12-13")]},
                prefix,
                RUST_KEY,
                LOCK_HASH,
                TODAY,
            )
        )
        # Empty rust_cachekey -> False (fail-open)
        self.assertFalse(
            mod.cache_is_fresh(
                {"actions_caches": [make_cache_entry(prefix)]},
                prefix,
                "",
                LOCK_HASH,
                TODAY,
            )
        )

    def test_missing_rust_cachekey_fails_open_for_cached_jobs_only(self) -> None:
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs": {
                    "workflow_runs": [make_run(304)]
                },
                "/repos/AFK-surf/beamc/actions/runs/304/jobs": {
                    "total_count": 4,
                    "jobs": full_ci_jobs(),
                },
            }
        )
        out = mod.plan_reuse(
            "ci",
            REPO,
            TREE_A,
            api,
            rust_cachekey="",
            cargo_lock_hash=LOCK_HASH,
            today_utc=TODAY,
        )
        self.assertEqual(
            out,
            {
                "skip_check": False,
                "skip_verify_check": True,
                "skip_check_aarch64": False,
                "skip_wasm": False,
            },
        )

    def test_fetch_run_jobs_pagination(self) -> None:
        page1_jobs = [make_job(f"filler-{i}", {}) for i in range(100)]
        page2_jobs = full_bench_jobs()
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/runs/777/jobs?filter=latest&per_page=100&page=1": {
                    "total_count": 102,
                    "jobs": page1_jobs,
                },
                "/repos/AFK-surf/beamc/actions/runs/777/jobs?filter=latest&per_page=100&page=2": {
                    "total_count": 102,
                    "jobs": page2_jobs,
                },
            }
        )
        jobs = mod.fetch_run_jobs(api, REPO, 777)
        self.assertEqual(len(jobs), 102)
        self.assertEqual(len(api.calls), 2)
        self.assertTrue(
            mod.job_verified(
                jobs,
                mod.BENCH_JOB_SPECS["skip_bench_x86_64"]["job_name"],
                mod.BENCH_JOB_SPECS["skip_bench_x86_64"]["required_steps"],
            )
        )

    def test_fallback_to_second_matched_run_when_first_jobs_fetch_fails(self) -> None:
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/machev-probe.yml/runs": {
                    "workflow_runs": [make_run(601), make_run(602)]
                },
                "/repos/AFK-surf/beamc/actions/runs/601/jobs": urllib.error.URLError("transient 502"),
                "/repos/AFK-surf/beamc/actions/runs/602/jobs": {
                    "total_count": 1,
                    "jobs": full_machev_jobs(),
                },
            }
        )
        self.assertEqual(mod.plan_reuse("machev", REPO, TREE_A, api), {"skip": True})

    def test_duplicate_step_names_require_all_occurrences_success(self) -> None:
        dup_job = {
            "name": "machev-probe",
            "status": "completed",
            "conclusion": "success",
            "steps": [
                {"name": mod.EXACT_TREE_STEP, "status": "completed", "conclusion": "success"},
                {"name": "Probe and check", "status": "completed", "conclusion": "success"},
                {"name": "Probe and check", "status": "completed", "conclusion": "failure"},
                {"name": "x-entry probe and check", "status": "completed", "conclusion": "success"},
                {"name": "Nested-binary collection check", "status": "completed", "conclusion": "success"},
            ],
        }
        self.assertFalse(
            mod.job_verified(
                [dup_job],
                "machev-probe",
                mod.MACHEV_JOB_SPECS["skip"]["required_steps"],
            )
        )

    def test_global_budget_exhaustion_fails_open_immediately(self) -> None:
        now = [0.0]

        def fake_clock() -> float:
            return now[0]

        timeouts_seen: list[float] = []

        def fake_opener(req, timeout):
            timeouts_seen.append(timeout)
            # First call succeeds and advances clock past the 45s budget.
            now[0] += 46.0
            return FakeHTTPResponse(
                '{"workflow_runs": [{"id": 901, "event": "pull_request", "status": "completed", '
                '"conclusion": "success", "head_repository": {"full_name": "AFK-surf/beamc"}, '
                '"head_commit": {"tree_id": "' + TREE_A + '"}}]}'
            )

        get_json = mod.make_github_get_json(
            "https://api.github.com",
            "tok",
            15.0,
            budget=45.0,
            clock=fake_clock,
            opener=fake_opener,
        )
        out = mod.plan_reuse("bench", REPO, TREE_A, get_json)
        self.assertEqual(out, {"skip_bench_x86_64": False, "skip_bench_aarch64": False})
        self.assertEqual(timeouts_seen, [15.0])

    def test_bench_per_target_verification(self) -> None:
        jobs = full_bench_jobs()
        # aarch64 benchmark step failed -> only x86_64 may skip
        jobs[1]["steps"][-1]["conclusion"] = "failure"
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/bench.yml/runs": {
                    "workflow_runs": [make_run(401)]
                },
                "/repos/AFK-surf/beamc/actions/runs/401/jobs": {
                    "total_count": 2,
                    "jobs": jobs,
                },
            }
        )
        out = mod.plan_reuse("bench", REPO, TREE_A, api)
        self.assertEqual(
            out,
            {
                "skip_bench_x86_64": True,
                "skip_bench_aarch64": False,
            },
        )

    def test_machev_requires_all_steps_success_despite_continue_on_error(self) -> None:
        bad_job = make_job(
            "machev-probe",
            {
                mod.EXACT_TREE_STEP: "success",
                "Probe and check": "success",
                "x-entry probe and check": "failure",
                "Nested-binary collection check": "success",
            },
            conclusion="success",
        )
        api_bad = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/machev-probe.yml/runs": {
                    "workflow_runs": [make_run(501)]
                },
                "/repos/AFK-surf/beamc/actions/runs/501/jobs": {
                    "total_count": 1,
                    "jobs": [bad_job],
                },
            }
        )
        self.assertEqual(mod.plan_reuse("machev", REPO, TREE_A, api_bad), {"skip": False})

        api_good = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/machev-probe.yml/runs": {
                    "workflow_runs": [make_run(502)]
                },
                "/repos/AFK-surf/beamc/actions/runs/502/jobs": {
                    "total_count": 1,
                    "jobs": full_machev_jobs(),
                },
            }
        )
        self.assertEqual(mod.plan_reuse("machev", REPO, TREE_A, api_good), {"skip": True})

    def test_api_error_fails_open(self) -> None:
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/": urllib.error.URLError("timeout"),
            }
        )
        out = mod.plan_reuse(
            "ci",
            REPO,
            TREE_A,
            api,
            rust_cachekey=RUST_KEY,
            cargo_lock_hash=LOCK_HASH,
            today_utc=TODAY,
        )
        self.assertEqual(
            out,
            {
                "skip_check": False,
                "skip_verify_check": False,
                "skip_check_aarch64": False,
                "skip_wasm": False,
            },
        )

    def test_git_head_tree_real_temp_repo(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            env = {
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.com",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.com",
                "PATH": "/usr/bin:/bin:/usr/local/bin",
            }
            subprocess.run(["git", "init", "-q"], cwd=tmp, check=True, env=env)
            (Path(tmp) / "hello.txt").write_text("hi\n", encoding="utf-8")
            subprocess.run(["git", "add", "hello.txt"], cwd=tmp, check=True, env=env)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=tmp, check=True, env=env)
            expected = subprocess.check_output(
                ["git", "rev-parse", "HEAD^{tree}"], cwd=tmp, text=True, env=env
            ).strip()
            self.assertEqual(mod.git_head_tree(cwd=tmp), expected)

    def test_main_cli_without_token_fails_open_and_writes_github_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "gh_out.txt"
            rc = mod.main(
                [
                    "ci",
                    "--repo",
                    REPO,
                    "--token",
                    "",
                    "--head-tree",
                    TREE_A,
                    "--github-output",
                    str(out_file),
                ]
            )
            self.assertEqual(rc, 0)
            lines = out_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(
                lines,
                [
                    "skip_check=false",
                    "skip_verify_check=false",
                    "skip_check_aarch64=false",
                    "skip_wasm=false",
                ],
            )

    def test_workflow_step_names_and_exact_tree_step_match_actual_workflows(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")

        wf_dir = ROOT / ".github" / "workflows"
        for wf_file, specs in (
            (mod.CI_WORKFLOW, mod.CI_JOB_SPECS),
            (mod.BENCH_WORKFLOW, mod.BENCH_JOB_SPECS),
            (mod.MACHEV_WORKFLOW, mod.MACHEV_JOB_SPECS),
        ):
            doc = yaml.safe_load((wf_dir / wf_file).read_text(encoding="utf-8"))
            jobs = doc["jobs"]
            all_step_names_by_job: dict[str, set[str]] = {}
            for job_id, job_def in jobs.items():
                step_names = {
                    s["name"] for s in job_def.get("steps", []) if isinstance(s, dict) and "name" in s
                }
                if "name" in job_def and "${{ matrix.target }}" in job_def["name"]:
                    for item in job_def["strategy"]["matrix"]["include"]:
                        resolved = job_def["name"].replace("${{ matrix.target }}", item["target"])
                        all_step_names_by_job[resolved] = step_names
                else:
                    all_step_names_by_job[job_def.get("name", job_id)] = step_names
            for spec in specs.values():
                job_name = spec["job_name"]
                self.assertIn(mod.EXACT_TREE_STEP, spec["required_steps"])
                self.assertIn(job_name, all_step_names_by_job, f"{wf_file} missing job {job_name}")
                for req_step in spec["required_steps"]:
                    self.assertIn(
                        req_step,
                        all_step_names_by_job[job_name],
                        f"{wf_file} job {job_name} missing step {req_step!r}",
                    )


if __name__ == "__main__":
    unittest.main()
