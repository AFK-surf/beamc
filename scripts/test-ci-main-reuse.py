#!/usr/bin/env python3
"""Unit tests for scripts/ci-main-reuse.py."""

from __future__ import annotations

import ast
import fnmatch
import importlib.util
import inspect
import io
import os
import re
import shlex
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
HEAD_SHA = "c" * 40
CACHED_SHA = "d" * 40
OLDER_SHA = "e" * 40
CHECK_PREFIX = "ci-check-v8-Linux-nodebug-"
AARCH64_PREFIX = "ci-check-aarch64-v7-Linux-nodebug-"
WASM_PREFIX = "ci-wasm-v5-Linux-"
CACHES = "/repos/AFK-surf/beamc/actions/caches?ref=refs%2Fheads%2Fmain&key="
COMPARE = "/repos/AFK-surf/beamc/compare/"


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
    sha: str = CACHED_SHA,
    ref: str = "refs/heads/main",
    created_at: str = "2026-12-14T00:11:40.177277Z",
) -> dict:
    return {
        "ref": ref,
        "key": f"{prefix}{rust_key}-{lock_hash}-{sha}",
        "created_at": created_at,
    }


def caches_path(prefix: str) -> str:
    return f"{CACHES}{prefix}{RUST_KEY}-{LOCK_HASH}-"


def compare_payload(*paths: str, status: str = "ahead", renamed_from: dict | None = None) -> dict:
    files = []
    for path in paths:
        entry = {"filename": path, "status": "modified"}
        if renamed_from and path in renamed_from:
            entry["status"] = "renamed"
            entry["previous_filename"] = renamed_from[path]
        files.append(entry)
    return {"status": status, "files": files}


def green_ci_api(extra: dict[str, object]) -> "FakeGitHubAPI":
    responses: dict[str, object] = {
        "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs?event=pull_request&status=success": {
            "workflow_runs": [make_run(101)]
        },
        "/repos/AFK-surf/beamc/actions/runs/101/jobs": {"total_count": 3, "jobs": full_ci_jobs()},
    }
    responses.update(extra)
    return FakeGitHubAPI(responses)


def plan_ci(api, *, before_sha="") -> dict:
    return mod.plan_reuse(
        "ci",
        REPO,
        TREE_A,
        api,
        rust_cachekey=RUST_KEY,
        cargo_lock_hash=LOCK_HASH,
        head_sha=HEAD_SHA,
        before_sha=before_sha,
    )


def ci_out(
    *,
    skip_check: bool = False,
    skip_check_aarch64: bool = False,
    skip_wasm: bool = False,
    warm_check: bool = False,
    warm_check_aarch64: bool = False,
    warm_wasm: bool = False,
) -> dict[str, bool]:
    return {
        "skip_check": skip_check,
        "skip_check_aarch64": skip_check_aarch64,
        "skip_wasm": skip_wasm,
        "warm_check": warm_check,
        "warm_check_aarch64": warm_check_aarch64,
        "warm_wasm": warm_wasm,
    }



# Literal includes resolve from the source. Tests also read files at run time
# using concat! or Path::new/PathBuf::from followed by literal joins.
MANIFEST = r'env!\(\s*"CARGO_MANIFEST_DIR"\s*\)'
JOIN = r'\s*\.\s*join\(\s*"([^"]+)"\s*,?\s*\)'
INPUT_RE = re.compile(
    r'include_(?:str|bytes)!\(\s*"([^"]+)"'
    rf'|concat!\(\s*{MANIFEST}\s*,\s*"([^"]+)"\s*,?\s*\)'
    rf'|{MANIFEST}\s*\)((?:{JOIN})+)'
)


def input_paths(text: str, src_dir: Path, manifest_dir: Path) -> list[Path]:
    paths = []
    for literal, suffix, joins, _ in INPUT_RE.findall(text):
        if literal:
            path = src_dir / literal
        elif suffix:
            path = Path(f"{manifest_dir}{suffix}")
        else:
            path = manifest_dir.joinpath(*re.findall(JOIN, joins))
        paths.append(Path(os.path.normpath(path)))
    return paths


# Proofs files listed as check inputs before the test that reads them lands (the PR adding it).
PROOFS_INPUTS_OF_PENDING_TESTS: dict[str, str] = {}


def landed_pending_proofs_inputs(named: set[str], pending: dict[str, str]) -> list[str]:
    """The `pending` entries whose test has landed: `crates/` already names their file."""
    return sorted(f"{path} ({pending[path]})" for path in named & pending.keys())


def shell_commands(run: str):
    """Split literal workflow commands, keeping quoted messages and shell programs intact."""
    separators = ";&|()\n"
    lexer = shlex.shlex(run.replace("\\\n", " "), posix=True, punctuation_chars=separators)
    lexer.whitespace = " \t\r"
    lexer.whitespace_split = True
    words = []
    for word in lexer:
        if word and all(c in separators for c in word):
            if words:
                yield words
                words = []
        else:
            words.append(word)
    if words:
        yield words


def check_commands(run: str) -> None:
    for words in shell_commands(run):
        args = words.copy()
        while args and (args[0] in {"{", "if", "then", "else", "do", "!", "sudo", "env",
                                   "nohup", "setsid", "exec", "source", "."}
                        or re.match(r"^\w+=", args[0])):
            args.pop(0)
        if not args:
            continue
        executable = args.pop(0)
        cmd = Path(executable).name
        if cmd in {"sh", "bash"}:
            if args and re.fullmatch(r"-[a-z]*c", args[0]) and len(args) > 1:
                check_commands(args[1])
            elif any(Path(arg).name == "setup-aeneas.sh" for arg in args if not arg.startswith("-")):
                raise AssertionError(words)
        if cmd in {"lean", "lake", "elan", "setup-aeneas.sh"}:
            raise AssertionError(words)
        if cmd == "apt-get" and "install" in args:
            env = words[:words.index(executable)]
            if ("NEEDRESTART_MODE=l" not in env or "DEBIAN_FRONTEND=noninteractive" not in env
                    or "--no-install-recommends" not in args):
                raise AssertionError(words)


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


class TestLandedPR(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def outputs(self, script, **env):
        output = self.root / "output"
        output.write_text("")
        subprocess.run(["bash", "-eo", "pipefail", "-c", script], check=True,
                       cwd=self.root, capture_output=True, text=True,
                       env={**os.environ, **env, "GITHUB_OUTPUT": str(output)})
        return output.read_text().splitlines()

    def test_live_state_and_workflow_guards(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")

        response = self.root / "repos" / REPO / "pulls/42"
        response.parent.mkdir(parents=True)
        env = dict(GITHUB_API_URL=self.root.as_uri(), GITHUB_REPOSITORY=REPO,
                   PR_NUMBER="42", GH_TOKEN="test")
        main_pr = "github.event_name == 'pull_request' && github.event.pull_request.base.ref == 'main'"
        skip = "steps.pr-state.outputs.skip == 'true' || steps.same-tree-check.outputs.skip == 'true'"
        for workflow, names in [(mod.CI_WORKFLOW, ("check", "check-aarch64", "wasm")),
                                (mod.BENCH_WORKFLOW, ("bench",)),
                                (mod.MACHEV_WORKFLOW, ("machev-probe",)),
                                (mod.LINKREST_WORKFLOW, ("linkrest-aarch64",))]:
            doc = yaml.safe_load((ROOT / ".github/workflows" / workflow).read_text())
            self.assertEqual(doc["permissions"]["pull-requests"], "read")
            if workflow in (mod.MACHEV_WORKFLOW, mod.LINKREST_WORKFLOW):
                concs = [doc["concurrency"]] if "concurrency" in doc else [
                    job_def["concurrency"] for job_def in doc["jobs"].values()
                ]
                self.assertTrue(concs)
                for conc in concs:
                    self.assertIn("github.event_name == 'pull_request'", conc["group"])
                    self.assertIn("github.event.pull_request.number", conc["group"])
                    self.assertEqual(conc["cancel-in-progress"], "${{ github.ref != 'refs/heads/main' }}")
            for name in names:
                with self.subTest(job=name):
                    job = doc["jobs"][name]
                    state, checkout, tree, marker, *rest = job["steps"]
                    self.assertEqual(state["id"], "pr-state")
                    self.assertEqual(state["if"], main_pr)
                    self.assertEqual(checkout["if"], "steps.pr-state.outputs.skip != 'true'")
                    self.assertEqual(tree["if"], main_pr + " && " + checkout["if"])
                    self.assertEqual(tree["run"], "bash scripts/ci-pr-tree.sh")
                    self.assertEqual(marker["name"], mod.EXACT_TREE_STEP)
                    self.assertEqual(marker["if"], "steps.same-tree-check.outputs.matches == 'true'")
                    for body, expected in [(None, []), ("bad json", []), ('{"merged":"true"}', []),
                                           ('{"merged":true}', ["skip=true"]),
                                           ('{"state":"closed","merged":false}', ["skip=true"]),
                                           ('{"state":"open","merged":false}', ["open=true"])]:
                        response.unlink(missing_ok=True)
                        if body is not None:
                            response.write_text(body)
                        self.assertEqual(self.outputs(state["run"], **env), expected, body)
                    if name == "check":
                        self.assertEqual(job["outputs"]["skip"], "${{ steps.check-paths.outputs.skip }}")
                    if name == "bench":
                        guard = "steps.pr-state.outputs.skip != 'true' && steps.same-tree-check.outputs.skip != 'true'"
                    else:
                        if name == "machev-probe":
                            paths = rest.pop(0)
                            self.assertEqual(paths["id"], "paths")
                            for step in rest:
                                self.assertIn("steps.paths.outputs.hv_only != 'true'", step["if"])
                        elif name == "linkrest-aarch64":
                            paths = rest.pop(0)
                            self.assertEqual(paths["id"], "paths")
                            self.assertEqual(
                                paths["if"],
                                "github.event_name == 'pull_request' && steps.pr-state.outputs.skip != 'true' && steps.same-tree-check.outputs.skip != 'true'",
                            )
                            self.assertIn("github.event_name == 'push' && github.ref == 'refs/heads/main'", rest[0]["if"])
                            for step in rest[1:]:
                                self.assertIn("steps.paths.outputs.skip != 'true'", step["if"])
                        gate = rest.pop(0)
                        if name in ("machev-probe", "linkrest-aarch64"):
                            self.assertTrue(gate["if"].startswith(skip + " || "))
                        else:
                            self.assertEqual(gate["env"]["DUPLICATE"], "${{ " + skip + " }}")
                        self.assertEqual(self.outputs(gate["run"], DUPLICATE="true",
                                                      GITHUB_EVENT_NAME="pull_request"), ["skip=true"])
                        guard = f"steps.{gate['id']}.outputs.skip != 'true'"
                    for step in rest:
                        cond = step["if"]
                        if not cond.startswith(("github.ref == 'refs/heads/main'", "github.event_name == 'push'")):
                            self.assertIn(guard, cond, step.get("name"))
        proofs_split = (ROOT / ".github/workflows/proofs-split.yml").read_text()
        self.assertIn("python3 tools/machev-probe/hv_probe.py --check", proofs_split)
        self.assertIn("python3 scripts/orch-glue-check.py && python3 scripts/orch-diff.py --self-test", proofs_split)
        bench_doc = yaml.safe_load((ROOT / ".github/workflows" / mod.BENCH_WORKFLOW).read_text())
        self.assertIn("!crates/**/tests.rs", bench_doc[True]["push"]["paths"])
        self.assertIn("!crates/**/tests.rs", bench_doc[True]["pull_request"]["paths"])
        # Main bench job must still run on cache miss to populate bench-base-bin-v2 and bench-v4;
        # `skip_bench_all` only gates pull_request runs.
        bench_if = bench_doc["jobs"]["bench"]["if"]
        self.assertIn("github.event_name != 'pull_request'", bench_if)
        if "needs.plan.outputs" in bench_if:
            self.assertIn("needs.plan.outputs.skip_bench_all != 'true'", bench_if)
            self.assertNotIn("skip_key", bench_if)
            # Inside `github.event_name != 'pull_request' || (...)`, push: main never checks skip_bench_all.
            self.assertRegex(
                bench_if,
                r"github\.event_name\s*!=\s*'pull_request'\s*\|\|\s*\([^)]*needs\.plan\.outputs\.skip_bench_all",
            )

    def test_machev_paths(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")
        steps = yaml.safe_load((ROOT / ".github/workflows" / mod.MACHEV_WORKFLOW).read_text())["jobs"]["machev-probe"]["steps"]
        script = next(s["run"] for s in steps if s.get("id") == "paths")

        def git(*args):
            return subprocess.check_output(["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                                            *args], cwd=self.root, text=True).strip()

        def commit(path):
            f = self.root / path
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(path)
            git("add", path)
            git("commit", "-qm", "change")
            return git("rev-parse", "HEAD")

        git("init", "-q")
        base = commit("crates/old.rs")
        proof = commit("proofs/scoreboard/TCB.jsonl")
        for event in ("pull_request", "push"):
            def check(head, expected=False):
                self.assertEqual(self.outputs(script, BASE_SHA=base, HEAD_SHA=head, GITHUB_EVENT_NAME=event),
                                 ["hv_only=true"] if expected else [], (event, head))

            check(proof, True)
            check(base)
            check("missing")
            for path in ("docs/a", "README.md", ".github/workflows/other.yml", "crates/a.rs", "crates/a.md",
                         "crates/beamrt/tests/runtime_tests.rs", "crates/beamrt/src/rt_calls/tests.rs",
                         "crates/beamc-core/src/mach_verify/linear/tests.rs", "scripts/stage-diff.py",
                         "scripts/orch-check.sh", "scripts/headline/hello88.txt",
                         "tools/machev-probe/probe.py", "scripts/a.md", "Cargo.lock", "unknown",
                         ".github/workflows/machev-probe.yml"):
                git("reset", "--hard", proof)
                check(commit(path), path in (
                    "docs/a", "README.md", ".github/workflows/other.yml",
                    "crates/beamrt/tests/runtime_tests.rs", "crates/beamrt/src/rt_calls/tests.rs",
                    "crates/beamc-core/src/mach_verify/linear/tests.rs",
                    "scripts/stage-diff.py", "scripts/orch-check.sh",
                ))
            git("reset", "--hard", proof)
            git("mv", "crates/old.rs", "proofs/old.rs")
            git("commit", "-qm", "rename")
            check("HEAD")
        self.assertEqual(self.outputs(script, BASE_SHA=base, HEAD_SHA=proof, GITHUB_EVENT_NAME="workflow_dispatch"), [])

        # A PR forked more than a checkout depth ago. The merge's first parent
        # includes a runtime change that doesn't belong to the PR.
        git("checkout", "-qb", "trunk", base)
        commit("crates/new.rs")
        for _ in range(35):
            git("commit", "--allow-empty", "-qm", "advance")
        base = git("rev-parse", "HEAD")
        for path in (None, "crates/beamrt/x.rs", "tools/machev-probe/x"):
            git("checkout", "-q", "--detach", proof)
            head = commit(path) if path else proof
            git("checkout", "-q", "trunk")
            git("merge", "-q", "--no-ff", "--no-edit", head)
            with tempfile.TemporaryDirectory() as clone:
                git("clone", "-q", "--depth=32", self.root.as_uri(), clone)
                shallow = {"GIT_DIR": str(Path(clone) / ".git")}
                self.assertEqual(subprocess.run(["git", "merge-base", base, head], cwd=clone).returncode, 1)
                args = dict(shallow, BASE_SHA=base, HEAD_SHA=head, GITHUB_EVENT_NAME="pull_request")
                self.assertEqual(self.outputs(script, **args), [] if path else ["hv_only=true"])
                self.assertEqual(self.outputs(script, **dict(args, HEAD_SHA=base)), [])
                subprocess.run(["git", "checkout", "-q", "--detach", head], cwd=clone, check=True)
                self.assertEqual(self.outputs(script, **args), [])
            git("reset", "--hard", base)

    def test_machev_hv_only_cannot_supply_full_reuse(self) -> None:
        spec = mod.MACHEV_JOB_SPECS["skip"]
        steps = {name: "skipped" for name in spec["required_steps"]}
        steps[mod.EXACT_TREE_STEP] = "success"
        steps["Trusted-assertion verdicts (hv_probe --check)"] = "success"
        self.assertFalse(mod.job_verified([make_job(spec["job_name"], steps)], spec["job_name"], spec["required_steps"]))

    def test_linkrest_paths_and_reuse(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")
        steps = yaml.safe_load((ROOT / ".github/workflows" / mod.LINKREST_WORKFLOW).read_text())["jobs"]["linkrest-aarch64"]["steps"]
        script = next(s["run"] for s in steps if s.get("id") == "paths")

        for path, should_skip in (
            ("proofs/BeamcCore/extract-inputs.json", True),
            ("proofs/BeamcProofs/Sim/MachEv.lean", True),
            ("scripts/orch-diff.py", True),
            ("scripts/orch-check.sh", True),
            ("scripts/stage-diff.py", True),
            ("scripts/image-diff.py", True),
            ("scripts/rust_debug.py", True),
            ("scripts/headline/hello88.txt", False),
            ("crates/beamc-bench/src/bin/sm-dump.rs", True),
            ("crates/beamrt/tests/runtime_tests.rs", True),
            ("crates/beamrt/src/rt_calls/tests.rs", True),
            ("crates/beamc-core/src/mach_verify/linear/tests.rs", True),
            ("README.md", True),
            (".github/workflows/other.yml", True),
            (".github/workflows/machev-probe.yml", True),
            ("crates/beamrt/src/gc.rs", False),
            ("crates/beamc-core/src/abi.rs", False),
            ("crates/beamc-driver/src/link.rs", False),
            ("crates/a.md", False),
            ("tools/machev-probe/linkrest-a64.sh", False),
            (".github/workflows/linkrest-a64.yml", False),
            ("Cargo.lock", False),
            ("scripts/ci-main-reuse.py", False),
            ("unknown/file", False),
            ("", False),
        ):
            self.assertEqual(mod.outside_linkrest(path), should_skip, path)

        def git(*args):
            return subprocess.check_output(["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                                            *args], cwd=self.root, text=True).strip()

        def commit(path):
            f = self.root / path
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(path)
            git("add", path)
            git("commit", "-qm", "change")
            return git("rev-parse", "HEAD")

        git("init", "-q")
        base = commit("crates/old.rs")

        # Trigger path coverage: push.paths keeps machev-probe.yml's wide coverage on main while
        # pull_request.paths stays narrow (plus all of tools/machev-probe).
        wfpaths_spec = importlib.util.spec_from_file_location("wfpaths", ROOT / "scripts/check-workflow-paths.py")
        wfpaths = importlib.util.module_from_spec(wfpaths_spec)
        wfpaths_spec.loader.exec_module(wfpaths)
        lr_triggers = wfpaths.triggers(mod.LINKREST_WORKFLOW)
        for p in (
            "crates/beamrt/src/gc.rs",
            "crates/beamrt/src/rt_calls.rs",
            "crates/beamc-core/src/encode/mod.rs",
            "tools/machev-probe/check.py",
        ):
            self.assertTrue(wfpaths.matches(p, lr_triggers["push"]), p)
        for p in ("crates/beamrt/tests/runtime_tests.rs", "crates/beamrt/src/rt_calls/tests.rs"):
            self.assertFalse(wfpaths.matches(p, lr_triggers["push"]), p)
        for p in (
            "tools/machev-probe/check.py",
            "tools/machev-probe/linkrest-a64.sh",
            "crates/beamc-core/src/abi/foo.rs",
        ):
            self.assertTrue(wfpaths.matches(p, lr_triggers["pull_request"]), p)
        for p in (
            "crates/beamrt/src/gc.rs",
            "crates/beamrt/src/rt_calls.rs",
            "crates/beamc-core/src/encode/mod.rs",
            "crates/beamrt/src/scheduler/tests.rs",
        ):
            self.assertFalse(wfpaths.matches(p, lr_triggers["pull_request"]), p)

        # image-diff self-test runs in proofs-split.yml, not machev-probe.yml or linkrest-a64.yml.
        ps_text = (ROOT / ".github/workflows/proofs-split.yml").read_text(encoding="utf-8")
        self.assertIn("scripts/image-diff.py --self-test", ps_text)
        self.assertNotIn("image-diff.py --self-test", (ROOT / ".github/workflows/machev-probe.yml").read_text(encoding="utf-8"))
        self.assertNotIn("image-diff.py --self-test", (ROOT / ".github/workflows/linkrest-a64.yml").read_text(encoding="utf-8"))

        # PR path filter keeps existing skip/run semantics, and runs on check.py changes.
        git("checkout", "-qb", "pr-rt", base)
        rt_head = commit("crates/beamrt/src/gc.rs")
        git("checkout", "-qb", "lr-base", base)
        git("merge", "--no-ff", "-qm", "merge pr-rt", rt_head)
        self.assertEqual(self.outputs(script, BASE_SHA=base, HEAD_SHA=rt_head, GITHUB_EVENT_NAME="pull_request"), ["skip=true"])
        git("reset", "--hard", base)
        git("checkout", "-qb", "pr-lr", base)
        lr_head = commit("tools/machev-probe/linkrest-a64.sh")
        git("checkout", "-q", "lr-base")
        git("merge", "--no-ff", "-qm", "merge pr-lr", lr_head)
        self.assertEqual(self.outputs(script, BASE_SHA=base, HEAD_SHA=lr_head, GITHUB_EVENT_NAME="pull_request"), [])
        git("reset", "--hard", base)
        git("checkout", "-qb", "pr-chk", base)
        chk_head = commit("tools/machev-probe/check.py")
        git("checkout", "-q", "lr-base")
        git("merge", "--no-ff", "-qm", "merge pr-chk", chk_head)
        self.assertEqual(self.outputs(script, BASE_SHA=base, HEAD_SHA=chk_head, GITHUB_EVENT_NAME="pull_request"), [])

        # Reuse requires the full linkrest-aarch64 step, not a skipped PR run.
        spec = mod.LINKREST_JOB_SPECS["skip"]
        ok_job = make_job(spec["job_name"], {s: "success" for s in spec["required_steps"]})
        skipped_job = make_job(spec["job_name"], {mod.EXACT_TREE_STEP: "success", mod.LINKREST_RUN_STEP: "skipped"})
        api_ok = FakeGitHubAPI({
            "/repos/AFK-surf/beamc/actions/workflows/linkrest-a64.yml/runs": {"workflow_runs": [make_run(701)]},
            "/repos/AFK-surf/beamc/actions/runs/701/jobs": {"total_count": 1, "jobs": [ok_job]},
        })
        api_skip = FakeGitHubAPI({
            "/repos/AFK-surf/beamc/actions/workflows/linkrest-a64.yml/runs": {"workflow_runs": [make_run(702)]},
            "/repos/AFK-surf/beamc/actions/runs/702/jobs": {"total_count": 1, "jobs": [skipped_job]},
        })
        self.assertEqual(mod.plan_reuse("linkrest", REPO, TREE_A, api_ok), {"skip": True})
        self.assertEqual(mod.plan_reuse("linkrest", REPO, TREE_A, api_skip), {"skip": False})

        # Push path skip compares against the newest completed push: main run that
        # actually passed all required tests (not event.before), so concurrency-cancelled
        # intermediate pushes are never skipped.
        pr_list = "/repos/AFK-surf/beamc/actions/workflows/linkrest-a64.yml/runs?event=pull_request&status=success&per_page=50"
        push_list = "/repos/AFK-surf/beamc/actions/workflows/linkrest-a64.yml/runs?branch=main&event=push&status=success&per_page=20"
        c0 = "0" * 40
        c2 = "2" * 40
        c3 = "3" * 40

        def push_run(run_id: int, sha: str, *, event: str = "push", branch: str = "main") -> dict:
            return {"id": run_id, "event": event, "head_branch": branch, "status": "completed",
                    "conclusion": "success", "head_sha": sha}

        push_ok_job = make_job(
            spec["job_name"], dict.fromkeys(mod.job_test_steps("linkrest", "skip"), "success")
        )
        push_incomplete_job = make_job(spec["job_name"], {mod.LINKREST_RUN_STEP: "success"})
        push_skipped_job = make_job(spec["job_name"], {mod.LINKREST_RUN_STEP: "skipped"})

        def plan_push(runs, jobs_by_id, diff, *, head=c3):
            routes = {
                pr_list: {"workflow_runs": []},
                push_list: {"workflow_runs": runs},
                **{f"/repos/{REPO}/actions/runs/{rid}/jobs": {"total_count": 1, "jobs": [j]}
                   for rid, j in jobs_by_id.items()},
                f"{COMPARE}{c0}...{head}": diff,
            }
            return mod.plan_reuse("linkrest", REPO, TREE_A, FakeGitHubAPI(routes),
                                  head_sha=head, allow_linkrest_push_paths=True)

        # 3-push race: C0 passed; C1 running / C2 (crates/beamrt) cancelled; C3 only touches proofs/.
        # Anchor resolves to C0, compare(C0...C3) includes C2's runtime change -> must RUN.
        self.assertEqual(
            plan_push([push_run(800, c0)], {800: push_ok_job},
                      compare_payload("crates/beamrt/src/gc.rs", "proofs/BeamcCore/extract-inputs.json")),
            {"skip": False},
        )
        # Skip over a push run whose linkrest-aarch64 step was skipped; anchor on C0.
        self.assertEqual(
            plan_push([push_run(802, c2), push_run(800, c0)],
                      {802: push_skipped_job, 800: push_ok_job},
                      compare_payload("proofs/BeamcCore/extract-inputs.json")),
            {"skip": True},
        )
        # Passing the link alone cannot anchor a path skip.
        self.assertEqual(
            plan_push([push_run(800, c0)], {800: push_incomplete_job}, compare_payload("proofs/a.md")),
            {"skip": False},
        )
        # Fail-open on rename from crates/, truncated compare, diverged, missing anchor, invalid head, error.
        for bad_diff in (
            compare_payload("proofs/old.rs", renamed_from={"proofs/old.rs": "crates/old.rs"}),
            compare_payload(*["proofs/a.md"] * 300),
            compare_payload("proofs/a.md", status="diverged"),
            urllib.error.URLError("timeout"),
        ):
            self.assertEqual(plan_push([push_run(800, c0)], {800: push_ok_job}, bad_diff), {"skip": False})
        self.assertEqual(plan_push([], {}, compare_payload("proofs/a.md")), {"skip": False})
        self.assertEqual(plan_push([push_run(800, c0)], {800: push_ok_job},
                                   compare_payload("proofs/a.md"), head="bad"), {"skip": False})
        # When C2 actually ran and passed, C3 touching only proofs/ skips.
        self.assertEqual(
            mod.plan_reuse("linkrest", REPO, TREE_A, FakeGitHubAPI({
                pr_list: {"workflow_runs": []},
                push_list: {"workflow_runs": [push_run(802, c2)]},
                f"/repos/{REPO}/actions/runs/802/jobs": {"total_count": 1, "jobs": [push_ok_job]},
                f"{COMPARE}{c2}...{c3}": compare_payload("proofs/BeamcCore/extract-inputs.json"),
            }), head_sha=c3, allow_linkrest_push_paths=True),
            {"skip": True},
        )

    def test_checkout_race_and_git_failures(self) -> None:
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

        git("init", "-q", "-b", "main", "remote")
        git("-C", "remote", "config", "user.name", "test")
        git("-C", "remote", "config", "user.email", "test@example.com")
        git("-C", "remote", "commit", "-qm", "base", "--allow-empty")
        git("clone", "-q", "--depth=1", (self.root / "remote").as_uri(), "checkout")
        git("-C", "remote", "checkout", "-qb", "pr")
        (self.root / "remote/input").write_text("change")
        git("-C", "remote", "add", "input")
        git("-C", "remote", "commit", "-qm", "head")
        head = git("-C", "remote", "rev-parse", "HEAD")

        def check(sha=head, live="true", repo="checkout"):
            return self.outputs(f'cd {repo} && bash "{ROOT}/scripts/ci-pr-tree.sh"',
                                GITHUB_PR_HEAD_SHA=sha, PR_OPEN=live)

        self.assertEqual(check(), [])  # missing locally, fetched by SHA, still open
        git("-C", "checkout", "checkout", "-q", "--detach", head)
        self.assertEqual(check(), ["matches=true"])
        git("-C", "remote", "branch", "-f", "main", head)
        self.assertEqual(check(live=""), ["matches=true"])  # API unavailable
        self.assertEqual(check(), ["skip=true"])
        git("-C", "remote", "checkout", "-q", "main")
        git("-C", "remote", "commit", "-qm", "next", "--allow-empty")
        self.assertEqual(check(), ["skip=true"])  # main~1
        git("clone", "-q", (self.root / "remote").as_uri(), "full")
        self.assertEqual(check(repo="full"), ["skip=true"])
        git("-C", "checkout", "remote", "remove", "origin")
        self.assertEqual(check(), ["matches=true"])  # never trust stale FETCH_HEAD
        self.assertEqual(check(HEAD_SHA), [])

    def test_green_duplicate_never_reused_on_main(self) -> None:
        for mode, (workflow, specs) in mod.MODE_SPECS.items():
            for gate in ("Check live PR state", "Check whether PR head landed or matches the checkout tree"):
                jobs = [make_job(spec["job_name"], {gate: "success",
                                 **dict.fromkeys(spec["required_steps"], "skipped")})
                        for spec in specs.values()]
                api = FakeGitHubAPI({
                    f"/repos/{REPO}/actions/workflows/{workflow}/runs": {"workflow_runs": [make_run(1)]},
                    f"/repos/{REPO}/actions/runs/1/jobs": {"jobs": jobs},
                })
                out = mod.plan_reuse(mode, REPO, TREE_A, api, rust_cachekey=RUST_KEY,
                                     cargo_lock_hash=LOCK_HASH, head_sha=HEAD_SHA)
                self.assertEqual(out, mod.default_outputs(mode))
                self.assertEqual(len(api.calls), 2)  # rejected before even looking at caches


class TestBenchBuild(unittest.TestCase):
    def test_retry_only_after_miss(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")
        workflow = ROOT / ".github/workflows/bench.yml"
        steps = yaml.safe_load(workflow.read_text())["jobs"]["bench"]["steps"]
        first = next(s for s in steps if s.get("id") == "base-bin-cache")
        retry = next(s for s in steps if s.get("id") == "base-bin-retry")
        head = next(s for s in steps if s.get("name", "").startswith("Build head "))
        base = next(s for s in steps if s.get("name", "").startswith("Build base "))
        self.assertLess(steps.index(first), steps.index(head))
        self.assertLess(steps.index(head), steps.index(retry))
        self.assertLess(steps.index(retry), steps.index(base))
        self.assertEqual(retry["uses"], "actions/cache/restore@v4")
        self.assertEqual(retry["with"], first["with"])
        self.assertEqual(set(retry["with"]), {"path", "key"})
        self.assertTrue(retry["continue-on-error"])
        self.assertIn("github.event_name == 'pull_request'", first["if"])
        self.assertEqual(retry["if"], first["if"] + " && steps.base-bin-cache.outputs.cache-hit != 'true'")
        self.assertEqual(base["if"], retry["if"] + " && steps.base-bin-retry.outputs.cache-hit != 'true'")
        self.assertIn('bench-build.sh head "$other"', head["run"])
        self.assertIn('bench-build.sh" base "$GITHUB_SHA"', base["run"])

    def test_component_inputs_in_both_directions(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root, text=True).strip()

            git("init", "-q")
            git("config", "user.name", "test")
            git("config", "user.email", "test@example.com")
            (root / "Cargo.toml").write_text("[profile.runtime]\n")
            (root / "crates/beamrt-static").mkdir(parents=True)
            (root / "crates/beamrt-static/Cargo.toml").touch()
            git("add", ".")
            git("commit", "-qm", "initial")
            initial = git("rev-parse", "HEAD")
            cargo = root / "cargo"
            cargo.write_text("""#!/bin/bash
set -eu
case "${!#}" in
    beamc-driver) file=release/beamc ;;
    beamrt-static) file=runtime/libbeamrt.a ;;
    beamrt) file=release/libbeamrt.a ;;
    *) exit 2 ;;
esac
mkdir -p "$CARGO_TARGET_DIR/${file%/*}"
echo built > "$CARGO_TARGET_DIR/$file"
""")
            cargo.chmod(0o755)
            env = dict(os.environ, GITHUB_WORKSPACE=tmp, RUNNER_TEMP=tmp,
                       PATH=tmp + os.pathsep + os.environ["PATH"])

            def check(arm, ref, driver, runtime):
                bins = root / "bench-bins"
                source = bins / ("head" if arm == "base" else "base")
                out = bins / arm
                for directory in (source, out):
                    directory.mkdir(parents=True, exist_ok=True)
                    for name in ("beamc", "libbeamrt.a"):
                        (directory / name).write_text("cached" if directory == source else "stale")
                subprocess.run(["bash", ROOT / "scripts/bench-build.sh", arm, ref],
                               cwd=root, env=env, check=True, stdout=subprocess.PIPE)
                for name, reuse in (("beamc", driver), ("libbeamrt.a", runtime)):
                    self.assertEqual((out / name).read_text().strip(), "cached" if reuse else "built")

            for path, driver, runtime in [
                ("scripts/ci-bench.py", True, True),
                ("crates/beamc-core/src/lib.rs", False, False),
                ("crates/beamc-wasm-abi/src/lib.rs", False, False),
                ("crates/beamc-oracle/src/lib.rs", False, True),
                ("crates/beamc-wasm/src/lib.rs", False, True),
                ("crates/beamc-driver/build.rs", False, True),
                ("crates/beamrt/src/lib.rs", True, False),
                ("crates/beamrt-static/src/lib.rs", True, False),
                ("Cargo.toml", False, False),
                ("Cargo.lock", False, False),
                ("rust-toolchain.toml", False, False),
                (".cargo/config.toml", False, False),
            ]:
                with self.subTest(path=path):
                    file = root / path
                    file.parent.mkdir(parents=True, exist_ok=True)
                    with file.open("a") as f:
                        f.write("# changed\n")
                    git("add", path)
                    git("commit", "-qm", path)
                    check("head", "HEAD^", driver, runtime)
                    check("base", "HEAD^", driver, runtime)
            check("head", "", False, False)
            git("tag", "v1")
            check("base", "HEAD", False, True)
            (root / "Cargo.toml").write_text("")
            git("rm", "-q", "crates/beamrt-static/Cargo.toml", "crates/beamrt-static/src/lib.rs")
            git("commit", "-qam", "legacy base")
            check("base", initial, False, False)


class TestCiMainReuse(unittest.TestCase):
    def test_wasm_build_helpers_require_a_new_cache(self):
        for path in ("scripts/ci-prune-cargo-target.sh", "scripts/ci-rustc-unit-incremental.sh"):
            self.assertFalse(mod.outside_wasm(path))
            self.assertTrue(mod.is_rust_input(path, "wasm"))

    def test_outside_wasm_is_a_subset_of_wasm_paths_skips(self) -> None:
        ci = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        step = ci.split("id: wasm-paths\n", 1)[1].split("\n      - ", 1)[0]
        case = step.split('case "$path" in', 1)[1].split("esac", 1)[0]
        # Bash takes the first match. A broad run arm can shadow a later skip.
        arms = []
        for line in case.splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            patterns, action = line.split(") ", 1)
            self.assertIn(action, (";;", "exit 0 ;;"))
            arms.extend((pat, action == ";;") for pat in patterns.split("|"))
        self.assertEqual(arms[-1], ("*", False))
        for path in ("scripts/ci-prune-cargo-target.sh", "scripts/ci-rustc-unit-incremental.sh"):
            self.assertFalse(next(skip for pat, skip in arms if fnmatch.fnmatchcase(path, pat)), path)

        for sample in ("crates/beamrt/src/rt_calls/tests.rs", "crates/beamc-core/src/mach_verify/linear/tests.rs"):
            self.assertTrue(mod.outside_wasm(sample), sample)
            self.assertTrue(next(skip for pat, skip in arms if fnmatch.fnmatchcase(sample, pat)), sample)
        for sample in (mod.WASM_TEST_FILE, "crates/beamrt/tests/wasm/crypto_host.mjs", "crates/beamrt/tests/otp_diff/bif_errors.erl"):
            self.assertFalse(mod.outside_wasm(sample), sample)
            self.assertFalse(next(skip for pat, skip in arms if fnmatch.fnmatchcase(sample, pat)), sample)
            self.assertTrue(mod.is_rust_input(sample, "wasm"), sample)

        # Exercise the planner's own literals and shared prefixes, without
        # keeping a third allowlist. Include nested names for directory globs.
        body = ast.parse(inspect.getsource(mod.outside_wasm)).body[0].body[-1]
        self.assertIsInstance(body, ast.Return)
        paths = set(mod.WASM_IGNORED_PREFIXES)
        paths.update(n.value for n in ast.walk(body)
                     if isinstance(n, ast.Constant) and isinstance(n.value, str))
        for path in sorted(paths):
            for suffix in (("file", "sub/file.rs", "sub/file.md") if path.endswith("/") else ("",)):
                sample = path + suffix
                self.assertTrue(mod.outside_wasm(sample), sample)
                self.assertTrue(next(skip for pat, skip in arms if fnmatch.fnmatchcase(sample, pat)), sample)

    def test_wasm_paths_skip_needs_exact_green_job_and_unchanged_inputs(self) -> None:
        spec = mod.CI_JOB_SPECS["skip_wasm"]
        steps = dict.fromkeys(spec["required_steps"], "skipped")
        steps.update({mod.EXACT_TREE_STEP: "success", mod.WASM_PATH_STEP: "success"})
        safe = compare_payload("tools/machev-probe/run.sh", ".github/workflows/machev-probe.yml",
                               "scripts/test-ci-main-reuse.py")

        def plan(diff=safe, *, cache=True, run=make_run(101), results=steps, before=CACHED_SHA):
            api = FakeGitHubAPI({
                f"/repos/{REPO}/actions/workflows/ci.yml/runs": {"workflow_runs": [run]},
                f"/repos/{REPO}/actions/runs/101/jobs": {"jobs": [make_job("wasm", results)]},
                caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX)] if cache else []},
                f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": diff,
            })
            return plan_ci(api, before_sha=before)["skip_wasm"]

        self.assertTrue(plan())
        self.assertFalse(plan(cache=False))
        self.assertFalse(plan(before=""))
        self.assertFalse(plan(run=make_run(101, conclusion="failure")))
        self.assertFalse(plan(run=make_run(101, tree_id=TREE_B)))
        for step in steps:
            with self.subTest(step=step):
                self.assertFalse(plan(results={k: v for k, v in steps.items() if k != step}))
                self.assertFalse(plan(results={**steps, step: "failure"}))
        for path in ("crates/beamrt/src/lib.rs", "scripts/test-beamc-wasm.py", "js/beamc-wasm/src/abi.ts",
                     "Cargo.lock", ".github/workflows/ci.yml", "tests/fixtures/a.beam", "unknown"):
            with self.subTest(path=path):
                self.assertFalse(plan(compare_payload("docs/a", path)))
        for diff in (compare_payload("docs/a", renamed_from={"docs/a": "crates/a"}),
                     compare_payload(), compare_payload("docs/a", status="diverged"),
                     compare_payload(*["docs/a"] * 300), ValueError("bad json"),
                     {"status": "ahead", "files": [{"filename": "docs/a", "status": "renamed"}]},
                     {"status": "ahead", "files": [{"filename": "docs/a"}]}):
            with self.subTest(diff=str(diff)[:80]):
                self.assertFalse(plan(diff))

    def test_wasm_cache_can_predate_fully_verified_main(self) -> None:
        # The preceding PR changed ci.yml, passed every Wasm gate, and reused
        # the existing Rust cache. Only the MachEv probe changed on this push.
        steps = dict.fromkeys(mod.CI_JOB_SPECS["skip_wasm"]["required_steps"], "skipped")
        steps.update({mod.EXACT_TREE_STEP: "success", mod.WASM_PATH_STEP: "success"})
        skipped = make_job("wasm", steps)
        before = "f" * 40

        def plan(path="tools/machev-probe/run.sh", *, base_jobs=None, old=".github/workflows/ci.yml",
                 tree=TREE_B, base_sha=before):
            api = FakeGitHubAPI({
                f"/repos/{REPO}/actions/workflows/ci.yml/runs": {
                    "workflow_runs": [make_run(101), make_run(102, tree_id=TREE_B)]},
                f"/repos/{REPO}/actions/runs/101/jobs": {"jobs": [skipped]},
                f"/repos/{REPO}/actions/runs/102/jobs": {
                    "jobs": full_ci_jobs() if base_jobs is None else base_jobs},
                caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX)]},
                f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload(old, path),
                f"{COMPARE}{before}...{HEAD_SHA}": {
                    **compare_payload(path),
                    "base_commit": {"sha": base_sha, "commit": {"tree": {"sha": tree}}}},
            })
            return plan_ci(api, before_sha=before)["skip_wasm"]

        self.assertTrue(plan())
        self.assertFalse(plan(base_jobs=[skipped]))
        self.assertFalse(plan(base_jobs=[skipped], old="docs/a"))
        self.assertFalse(plan(base_jobs=[]))
        self.assertFalse(plan(tree=None))
        self.assertFalse(plan(base_sha=CACHED_SHA))
        self.assertFalse(plan(old="crates/beamrt/src/lib.rs"))
        self.assertFalse(plan("scripts/test-beamc-wasm.py"))
        self.assertFalse(plan(".github/workflows/ci.yml"))

    def test_ci_all_jobs_skip_when_main_caches_hold_the_pushed_commit(self) -> None:
        api = green_ci_api(
            {
                caches_path(CHECK_PREFIX): {"actions_caches": [make_cache_entry(CHECK_PREFIX, sha=HEAD_SHA)]},
                caches_path(AARCH64_PREFIX): {"actions_caches": [make_cache_entry(AARCH64_PREFIX, sha=HEAD_SHA)]},
                caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX, sha=HEAD_SHA)]},
            }
        )
        out = plan_ci(api)
        self.assertEqual(out, ci_out(skip_check=True, skip_check_aarch64=True, skip_wasm=True))
        self.assertFalse([c for c in api.calls if c.startswith(COMPARE)])

    def test_non_rust_changes_since_cache_skip_with_one_shared_compare(self) -> None:
        api = green_ci_api(
            {
                caches_path(CHECK_PREFIX): {"actions_caches": [make_cache_entry(CHECK_PREFIX)]},
                caches_path(AARCH64_PREFIX): {"actions_caches": [make_cache_entry(AARCH64_PREFIX)]},
                caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX)]},
                f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload(
                    "tests/fixtures/foo.erl", "scripts/test-beamc-wasm.py", "js/beamc-wasm/README.md",
                    "proofs/BeamcProofs/Top.lean", ".github/workflows/ci.yml", "docs/ci.md",
                    "scripts/stage-diff.py", "scripts/orch-check.sh",
                    ".github/workflows/f0-trace.yml", ".github/workflows/linkrest-a64.yml",
                ),
            }
        )
        out = plan_ci(api)
        self.assertEqual(out, ci_out(skip_check=True, skip_check_aarch64=True, skip_wasm=True))
        self.assertEqual(len([c for c in api.calls if c.startswith(COMPARE)]), 1)

    def test_cache_query_asks_for_the_newest_main_caches_of_the_key_prefix(self) -> None:
        api = green_ci_api({CACHES: {"actions_caches": []}})
        plan_ci(api)
        cache_calls = [c for c in api.calls if c.startswith(CACHES)]
        self.assertEqual(
            cache_calls,
            [f"{caches_path(p)}&sort=created_at&direction=desc&per_page=20"
             for p in (CHECK_PREFIX, AARCH64_PREFIX, WASM_PREFIX)],
        )

    def test_rust_changes_since_cache_run_the_jobs_to_save_a_warm_cache(self) -> None:
        for paths, renamed in (
            (("crates/beamc-core/src/lib.rs",), None),
            (("Cargo.toml",), None),
            (("Cargo.lock",), None),
            (("rust-toolchain.toml",), None),
            ((".cargo/config.toml",), None),
            (("tools/moved.rs",), {"tools/moved.rs": "crates/beamrt/src/old.rs"}),
        ):
            with self.subTest(paths=paths):
                api = green_ci_api(
                    {
                        caches_path(CHECK_PREFIX): {"actions_caches": [make_cache_entry(CHECK_PREFIX)]},
                        caches_path(AARCH64_PREFIX): {"actions_caches": [make_cache_entry(AARCH64_PREFIX)]},
                        caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX)]},
                        f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload(
                            "docs/x.md", *paths, renamed_from=renamed
                        ),
                    }
                )
                self.assertEqual(
                    plan_ci(api),
                    ci_out(warm_check=True, warm_check_aarch64=True, warm_wasm=True),
                )

    def test_wasm_ignores_paths_its_build_does_not_read(self) -> None:
        for path in (
            "crates/beamc-bench/src/main.rs",
            "crates/beamc-core/tests/backend_tests.rs",
            "crates/beamc-oracle/tests/oracle.rs",
            "crates/beamc-wasm-abi/tests/js_constants.rs",
            "crates/beamrt/src/rt_calls/tests.rs",
            "crates/beamc-core/src/mach_verify/linear/tests.rs",
            "js/beamc-wasm/src/abi.ts",
            "tests/fixtures/f0/f0.beam",
        ):
            with self.subTest(path=path):
                api = green_ci_api(
                    {
                        CACHES: {"actions_caches": [make_cache_entry(CHECK_PREFIX), make_cache_entry(AARCH64_PREFIX),
                                                    make_cache_entry(WASM_PREFIX)]},
                        f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload(path),
                    }
                )
                self.assertEqual(
                    plan_ci(api),
                    ci_out(skip_wasm=True, warm_check=True, warm_check_aarch64=True),
                )

    def test_missing_new_version_cache_does_not_skip(self) -> None:
        api = green_ci_api(
            {
                caches_path(CHECK_PREFIX): {"actions_caches": [
                    # The previous key version, a daily key, a PR cache, another lockfile.
                    {"ref": "refs/heads/main", "key": f"ci-check-v6-Linux-nodebug-{RUST_KEY}-{LOCK_HASH}-2026-12-17",
                     "created_at": "2026-12-17T00:00:00Z"},
                    make_cache_entry(CHECK_PREFIX, ref="refs/pull/123/merge"),
                    make_cache_entry(CHECK_PREFIX, lock_hash="f" * 64),
                    make_cache_entry(CHECK_PREFIX, rust_key="2026123199ff"),
                ]},
                caches_path(AARCH64_PREFIX): {"actions_caches": []},
                caches_path(WASM_PREFIX): urllib.error.URLError("transient 502"),
            }
        )
        self.assertEqual(plan_ci(api), ci_out())
        self.assertFalse([c for c in api.calls if c.startswith(COMPARE)])

    def test_compare_that_cannot_prove_freshness_fails_open(self) -> None:
        for payload in (
            compare_payload(*(f"docs/{i}.md" for i in range(300))),
            compare_payload("docs/x.md", status="diverged"),
            compare_payload("docs/x.md", status="behind"),
            compare_payload("docs/x.md", status="identical"),
            {"status": "ahead"},
            {"status": "ahead", "files": [{"sha": "x"}]},
            urllib.error.URLError("timeout"),
            ValueError("bad json"),
        ):
            with self.subTest(payload=str(payload)[:60]):
                api = green_ci_api(
                    {
                        CACHES: {"actions_caches": [make_cache_entry(CHECK_PREFIX), make_cache_entry(AARCH64_PREFIX),
                                                    make_cache_entry(WASM_PREFIX)]},
                        f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": payload,
                    }
                )
                self.assertEqual(plan_ci(api), ci_out())
                self.assertEqual(len([c for c in api.calls if c.startswith(COMPARE)]), 1)

    def test_compare_against_the_newest_main_cache(self) -> None:
        entries = [
            make_cache_entry(CHECK_PREFIX, sha=OLDER_SHA, created_at="2026-12-17T09:00:00Z"),
            make_cache_entry(CHECK_PREFIX, sha=CACHED_SHA, created_at="2026-12-17T11:14:00.5Z"),
            make_cache_entry(CHECK_PREFIX, sha="0" * 40, created_at="2026-12-17T10:00:00Z"),
        ]
        self.assertEqual(
            mod.latest_main_cache_sha({"actions_caches": entries}, CHECK_PREFIX, RUST_KEY, LOCK_HASH),
            CACHED_SHA,
        )
        # Different cached commits per job: one compare each.
        api = green_ci_api(
            {
                caches_path(CHECK_PREFIX): {"actions_caches": entries},
                caches_path(AARCH64_PREFIX): {"actions_caches": [make_cache_entry(AARCH64_PREFIX, sha=OLDER_SHA)]},
                caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX)]},
                f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload("docs/x.md"),
                f"{COMPARE}{OLDER_SHA}...{HEAD_SHA}": compare_payload("crates/beamrt/src/gc.rs"),
            }
        )
        self.assertEqual(
            plan_ci(api),
            ci_out(skip_check=True, skip_wasm=True, warm_check_aarch64=True),
        )
        self.assertEqual(len([c for c in api.calls if c.startswith(COMPARE)]), 2)

    def test_rust_inputs_cover_literal_and_manifest_relative_files(self) -> None:
        outside: set[str] = set()
        for src in (ROOT / "crates").rglob("*.rs"):
            manifest_dir = next(d for d in src.parents if (d / "Cargo.toml").is_file())
            text = src.read_text(encoding="utf-8", errors="replace")
            for included in input_paths(text, src.parent, manifest_dir):
                if included.is_dir():  # Workspace roots and fixture directories are not files.
                    continue
                path = included.relative_to(ROOT).as_posix()
                if not path.startswith("crates/"):
                    outside.add(path)
        self.assertIn("tests/fixtures/arith.beam", outside)
        self.assertIn("tests/fixtures/f0/f0.beam", outside)
        self.assertIn("proofs/BeamcProofs/Spec/F0Builtins.lean", outside)
        for path in sorted(outside):
            self.assertTrue(mod.is_rust_input(path, "check"), path)

    def test_check_runs_for_every_proofs_file_crate_sources_name(self) -> None:
        # Tests that read a proofs file (by `include_str!` or at run time) name it in a string.
        named = re.compile(r'"[^"\n]*?(proofs/[A-Za-z0-9_/.]+\.lean)"')
        proofs: set[str] = set()
        for src in (ROOT / "crates").rglob("*.rs"):
            proofs.update(named.findall(src.read_text(encoding="utf-8", errors="replace")))
        self.assertIn("proofs/BeamcProofs/Spec/F0Builtins.lean", proofs)
        ci = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        # The `case` patterns the check jobs' path filters run the checks for.
        run_patterns = [
            pattern
            for patterns in re.findall(r"^\s+(\S+)\) exit 0 ;;$", ci, re.M)
            for pattern in patterns.split("|")
        ]
        # A pending entry whose test has landed is stale.
        self.assertEqual(
            landed_pending_proofs_inputs(proofs, PROOFS_INPUTS_OF_PENDING_TESTS),
            [],
            "crates/ now names these: remove them from PROOFS_INPUTS_OF_PENDING_TESTS",
        )
        expected = proofs | PROOFS_INPUTS_OF_PENDING_TESTS.keys()
        for path in sorted(expected):
            self.assertTrue(mod.is_rust_input(path, "check"), path)
            # Triggers the workflow on push and pull_request ...
            self.assertEqual(ci.count(f"      - '{path}'\n"), 2, path)
            # ... and runs check and check-aarch64 (the wasm job does not read it).
            self.assertGreaterEqual(
                sum(fnmatch.fnmatchcase(path, p) for p in run_patterns if p.startswith("proofs/")),
                2,
                path,
            )
            self.assertFalse(mod.is_rust_input(path, "wasm"), path)
        listed = {p for p in mod.CHECK_EXTRA_INPUT_FILES if p.startswith("proofs/")}
        self.assertEqual(listed, expected)
        self.assertEqual(set(re.findall(r"^      - '(proofs/[^']+)'$", ci, re.M)), expected)

    def test_landed_pending_proofs_inputs_names_entries_crates_already_name(self) -> None:
        pending = {"proofs/A.lean": "#1", "proofs/B.lean": "#2"}
        self.assertEqual(landed_pending_proofs_inputs({"proofs/C.lean"}, pending), [])
        self.assertEqual(landed_pending_proofs_inputs(set(), pending), [])
        self.assertEqual(
            landed_pending_proofs_inputs({"proofs/B.lean", "proofs/C.lean"}, pending),
            ["proofs/B.lean (#2)"],
        )

    def test_input_paths_reads_literal_and_manifest_dir_paths(self) -> None:
        src_dir = Path("/r/crates/c/src/m")
        manifest_dir = Path("/r/crates/c")
        text = """
            const A: &[u8] = include_bytes!("../../../../tests/a.beam");
            const B: &str = include_str!( "b.txt" );
            const C: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/C.lean"));
            const D: &[u8] = include_bytes!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../js/d.ts",
            ));
        """
        self.assertEqual(
            input_paths(text, src_dir, manifest_dir),
            [
                Path("/r/tests/a.beam"),
                Path("/r/crates/c/src/m/b.txt"),
                Path("/r/proofs/C.lean"),
                Path("/r/js/d.ts"),
            ],
        )

    def test_input_paths_handles_runtime_reads_and_skips_generated_paths(self) -> None:
        src_dir = Path("/r/crates/c/src")
        manifest_dir = Path("/r/crates/c")
        text = """
            // Build-script output, not a file of the repository.
            const A: &str = include_str!(concat!(env!("OUT_DIR"), "/gen.rs"));
            const B: &str = include_str!(env!("GENERATED_FILE"));
            const C: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../proofs/C.lean");
            let d = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../tests/d.beam");
            let e = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join("js/e.ts");
        """
        self.assertEqual(input_paths(text, src_dir, manifest_dir), [
            Path("/r/proofs/C.lean"), Path("/r/tests/d.beam"), Path("/r/js/e.ts"),
        ])

    def test_workflow_install_and_proof_tool_policy(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")

        for workflow in (ROOT / ".github/workflows").glob("*.yml"):
            jobs = yaml.safe_load(workflow.read_text(encoding="utf-8"))["jobs"]
            for name, job in jobs.items():
                with self.subTest(workflow=workflow.name, job=name):
                    for step in [job, *job.get("steps", [])]:
                        self.assertNotIn("lean-action", step.get("uses", "").lower())
                        check_commands(step.get("run", ""))

    def test_shell_policy_distinguishes_messages_from_nested_commands(self) -> None:
        check_commands('echo "next && lake build"; printf "%s" "lean"')
        check_commands('grep -q TAG proofs/scripts/setup-aeneas.sh')
        for run in (
            "lean file.lean", "true && lake build", "bash proofs/scripts/setup-aeneas.sh",
            """nohup setsid bash -c 'true && sh -c "elan show"'""",
            "bash -c 'sudo apt-get update && sudo apt-get install gdb'",
        ):
            with self.subTest(run=run), self.assertRaises(AssertionError):
                check_commands(run)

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
            head_sha=HEAD_SHA,
        )
        self.assertEqual(out, ci_out())
        self.assertEqual(len(api.calls), 1)

    def test_skipped_exact_tree_or_test_step_does_not_allow_skip(self) -> None:
        jobs = full_ci_jobs()
        # check: Exact PR head tree on main skipped (e.g. stacked PR or behind main)
        jobs[0]["steps"][0]["conclusion"] = "skipped"
        # wasm: one gate skipped
        jobs[2]["steps"][3]["conclusion"] = "skipped"
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs": {
                    "workflow_runs": [make_run(202)]
                },
                "/repos/AFK-surf/beamc/actions/runs/202/jobs": {
                    "total_count": 3,
                    "jobs": jobs,
                },
                caches_path(AARCH64_PREFIX): {
                    "actions_caches": [make_cache_entry(AARCH64_PREFIX, sha=HEAD_SHA)]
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
            head_sha=HEAD_SHA,
        )
        self.assertEqual(out, ci_out(skip_check_aarch64=True))

    def test_cache_is_fresh_and_latest_main_cache_sha(self) -> None:
        prefix = CHECK_PREFIX

        def latest(entry: dict) -> str | None:
            return mod.latest_main_cache_sha({"actions_caches": [entry]}, prefix, RUST_KEY, LOCK_HASH)

        self.assertEqual(latest(make_cache_entry(prefix)), CACHED_SHA)
        # Wrong rust_cachekey (e.g. @stable upgraded), non-main ref, a daily key, a short sha.
        self.assertIsNone(latest(make_cache_entry(prefix, rust_key="2026123199ff")))
        self.assertIsNone(latest(make_cache_entry(prefix, ref="refs/pull/123/merge")))
        self.assertIsNone(latest(make_cache_entry(prefix, sha="2026-12-17")))
        self.assertIsNone(latest(make_cache_entry(prefix, sha="abc1234")))
        self.assertIsNone(latest(make_cache_entry(prefix, created_at="yesterday")))
        self.assertIsNone(
            mod.latest_main_cache_sha({"actions_caches": [make_cache_entry(prefix)]}, prefix, "", LOCK_HASH)
        )
        self.assertIsNone(mod.latest_main_cache_sha({"bogus": 1}, prefix, RUST_KEY, LOCK_HASH))

        def never(_: str) -> list[str] | None:
            raise AssertionError("no compare for the same commit")

        self.assertTrue(mod.cache_is_fresh(HEAD_SHA, HEAD_SHA, never, "check"))
        self.assertFalse(mod.cache_is_fresh(None, HEAD_SHA, never, "check"))
        self.assertFalse(mod.cache_is_fresh(CACHED_SHA, "", never, "check"))
        self.assertTrue(mod.cache_is_fresh(CACHED_SHA, HEAD_SHA, lambda _: ["scripts/x.py"], "check"))
        self.assertFalse(mod.cache_is_fresh(CACHED_SHA, HEAD_SHA, lambda _: None, "check"))
        self.assertFalse(
            mod.cache_is_fresh(CACHED_SHA, HEAD_SHA, lambda _: ["tests/fixtures/proc_ring.beam"], "check")
        )
        self.assertTrue(
            mod.cache_is_fresh(CACHED_SHA, HEAD_SHA, lambda _: ["tests/fixtures/proc_ring.beam"], "wasm")
        )

    def test_missing_rust_cachekey_fails_open_for_cached_jobs_only(self) -> None:
        api = FakeGitHubAPI(
            {
                "/repos/AFK-surf/beamc/actions/workflows/ci.yml/runs": {
                    "workflow_runs": [make_run(304)]
                },
                "/repos/AFK-surf/beamc/actions/runs/304/jobs": {
                    "total_count": 3,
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
            head_sha=HEAD_SHA,
        )
        self.assertEqual(out, ci_out())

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
            head_sha=HEAD_SHA,
        )
        self.assertEqual(out, ci_out())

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
                    "skip_check_aarch64=false",
                    "skip_wasm=false",
                    "warm_check=false",
                    "warm_check_aarch64=false",
                    "warm_wasm=false",
                ],
            )

    def test_warm_only_never_triggers_on_paths_only_wasm_or_missing_steps_or_push_run(self) -> None:
        # Path-filter-only Wasm PR run with stale cache must fail open (neither skip nor warm).
        spec = mod.CI_JOB_SPECS["skip_wasm"]
        skipped_steps = dict.fromkeys(spec["required_steps"], "skipped")
        skipped_steps.update({mod.EXACT_TREE_STEP: "success", mod.WASM_PATH_STEP: "success"})
        api = FakeGitHubAPI({
            f"/repos/{REPO}/actions/workflows/ci.yml/runs": {"workflow_runs": [make_run(910)]},
            f"/repos/{REPO}/actions/runs/910/jobs": {"jobs": [make_job("wasm", skipped_steps)]},
            caches_path(WASM_PREFIX): {"actions_caches": [make_cache_entry(WASM_PREFIX)]},
            f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload("crates/beamrt/src/lib.rs"),
        })
        self.assertEqual(plan_ci(api), ci_out())

        # Missing or skipped required step on check/check-aarch64/wasm with stale cache must fail open.
        for idx, req_idx in ((0, 4), (1, 2), (2, 2)):
            jobs = full_ci_jobs()
            jobs[idx]["steps"][req_idx]["conclusion"] = "skipped"
            api_bad = FakeGitHubAPI({
                f"/repos/{REPO}/actions/workflows/ci.yml/runs": {"workflow_runs": [make_run(911)]},
                f"/repos/{REPO}/actions/runs/911/jobs": {"jobs": jobs},
                CACHES: {"actions_caches": [
                    make_cache_entry(CHECK_PREFIX),
                    make_cache_entry(AARCH64_PREFIX),
                    make_cache_entry(WASM_PREFIX),
                ]},
                f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}": compare_payload("crates/beamrt/src/lib.rs"),
            })
            expected_warm = {
                "warm_check": idx != 0,
                "warm_check_aarch64": idx != 1,
                "warm_wasm": idx != 2,
            }
            self.assertEqual(plan_ci(api_bad), ci_out(**expected_warm))

        # A warm-only push: main run must never qualify as a PR verification source.
        self.assertFalse(mod.is_matching_pr_run(make_run(912, event="push"), REPO, TREE_A))

        # Budget exhaustion during cache query clears both skip_* and warm_*.
        calls = [0]

        def budget_api(path: str) -> object:
            calls[0] += 1
            if path.startswith(f"/repos/{REPO}/actions/workflows/ci.yml/runs"):
                return {"workflow_runs": [make_run(913)]}
            if path.startswith(f"/repos/{REPO}/actions/runs/913/jobs"):
                return {"total_count": 3, "jobs": full_ci_jobs()}
            if path.startswith(caches_path(CHECK_PREFIX)):
                return {"actions_caches": [make_cache_entry(CHECK_PREFIX)]}
            if path.startswith(f"{COMPARE}{CACHED_SHA}...{HEAD_SHA}"):
                return compare_payload("crates/beamrt/src/lib.rs")
            if path.startswith(caches_path(AARCH64_PREFIX)):
                raise mod.BudgetExceededError("budget exhausted")
            raise AssertionError(f"unexpected call: {path}")

        self.assertEqual(plan_ci(budget_api), ci_out())

    def test_ci_workflow_warm_only_contract(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")

        doc = yaml.safe_load((ROOT / ".github/workflows" / mod.CI_WORKFLOW).read_text(encoding="utf-8"))
        plan_outputs = doc["jobs"]["plan"]["outputs"]
        for key in ("warm_check", "warm_check_aarch64", "warm_wasm"):
            expr = plan_outputs[key]
            self.assertIn("github.event_name == 'push'", expr)
            self.assertIn("github.ref == 'refs/heads/main'", expr)
            self.assertIn(f"steps.reuse.outputs.{key}", expr)
            self.assertTrue(expr.endswith("|| 'false' }}"))

        opt_flags = "--config 'profile.dev.package.\"*\".opt-level=2' --config 'profile.dev.package.beamrt.opt-level=1' --config 'profile.dev.package.beamc-driver.opt-level=1'"
        check_steps = {s.get("name", s.get("uses", "")): s for s in doc["jobs"]["check"]["steps"]}
        warm_check_cond = "!(github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_check == 'true')"
        for sname in (
            "Start CI planner tests",
            "Aeneas subset gate (beamc-core)",
            "Boxed-layout SSOT gate (beamrt)",
            "CUT-SWITCH is set only by --certified --cut-switch",
            "Test CI main reuse planner",
            "Install cargo-nextest",
            "erlef/setup-beam@v1",
            "Point the OTP 29 differential tests at it",
            "Test and clippy",
            "F0 trace (the non-extracted inputs of proofs/BeamcProofs/Top/F0/RunData.lean) matches a fresh run",
            "verify_encoded mutation check (fixtures, x86-64 / AArch64 / macOS AArch64; any escape fails)",
        ):
            self.assertIn(warm_check_cond, check_steps[sname]["if"], sname)
        warm_check_step = check_steps["Warm Cargo cache (main)"]
        self.assertIn("github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_check == 'true'", warm_check_step["if"])
        self.assertIn(f"cargo test --workspace --no-run {opt_flags}", warm_check_step["run"])
        self.assertIn(f"cargo build -q --workspace --tests --bin beamc-verify-check {opt_flags}", warm_check_step["run"])
        self.assertIn(f"cargo clippy --workspace --all-targets {opt_flags} -- -D warnings", warm_check_step["run"])
        for cache_step in (
            "Restore Cargo registry and build artifacts",
            "Restore the mtimes of sources unchanged since the cache",
            "Mark the restored Cargo units (main)",
            "Drop Cargo units this build did not use (main)",
            "Save Cargo registry and build artifacts (main)",
        ):
            self.assertNotIn("needs.plan.outputs.warm_check", check_steps[cache_step]["if"], cache_step)
        self.assertIn("github.ref == 'refs/heads/main'", check_steps["Save Cargo registry and build artifacts (main)"]["if"])

        a64_steps = {s.get("name", s.get("uses", "")): s for s in doc["jobs"]["check-aarch64"]["steps"]}
        warm_a64_cond = "!(github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_check_aarch64 == 'true')"
        for sname in (
            "Start x86-64 binutils installation",
            "Install cargo-nextest",
            "erlef/setup-beam@v1",
            "Point the OTP 29 differential tests at it",
            "Install x86-64 binutils, and clippy",
            "Test",
            "Network, TLS and release tests against OTP 29",
        ):
            self.assertIn(warm_a64_cond, a64_steps[sname]["if"], sname)
        warm_a64_step = a64_steps["Warm Cargo cache (main)"]
        self.assertIn("github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_check_aarch64 == 'true'", warm_a64_step["if"])
        self.assertIn(f"cargo test --workspace --no-run {opt_flags}", warm_a64_step["run"])
        self.assertIn(f"cargo clippy --workspace --all-targets {opt_flags} -- -D warnings", warm_a64_step["run"])
        self.assertIn("github.ref == 'refs/heads/main'", a64_steps["Save Cargo registry and build artifacts (main)"]["if"])

        wasm_steps = {s.get("name", s.get("uses", "")): s for s in doc["jobs"]["wasm"]["steps"]}
        warm_wasm_cond = "!(github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_wasm == 'true')"
        for sname in (
            "Start Playwright image pull and Wasm prerequisites",
            "Keep Node 22 for the JS host package",
            "Start installing JS host tools",
            "oven-sh/setup-bun@v2",
            "erlef/setup-beam@v1",
            "Build compiler and runtimes",
            "Wasm gates without a timing bound (runtime fixtures, on-load, dist kill, OTP boot, BIF errors, on-load NIF window, standard_error, corpus, host ABI, out of memory)",
            "JS host package on Node 22 and 24, Bun, workerd, Chromium, WebKit and Firefox, and over HTTP",
            "Wasm crypto subset gate",
            "Single-scheduler latency and frozen-clock gate",
        ):
            self.assertIn(warm_wasm_cond, wasm_steps[sname]["if"], sname)
        start_wasm = wasm_steps["Start compiler and runtime builds"]
        self.assertNotIn("needs.plan.outputs.warm_wasm", start_wasm["if"])
        self.assertIn("github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_wasm == 'true'", start_wasm["env"]["WASM_WARM_ONLY"])
        self.assertIn('test_args+=(--no-run)', start_wasm["run"])
        self.assertIn('bash -eo pipefail "$RUNNER_TEMP/wasm-rust.sh"', start_wasm["run"])
        self.assertIn("github.ref == 'refs/heads/main'", wasm_steps["Save Cargo registry and build artifacts (main)"]["if"])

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
            (mod.LINKREST_WORKFLOW, mod.LINKREST_JOB_SPECS),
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

    def test_dual_trigger_workflows_isolate_pr_concurrency_from_main(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")

        wf_dir = ROOT / ".github" / "workflows"
        checked = []
        for path in sorted(p for p in wf_dir.iterdir() if p.suffix in (".yml", ".yaml")):
            doc = yaml.safe_load(path.read_text(encoding="utf-8"))
            on = doc.get(True) if True in doc else doc.get("on", {})
            if not isinstance(on, dict) or "push" not in on or "pull_request" not in on:
                continue
            push = on["push"]
            if isinstance(push, dict) and "branches" in push and "main" not in push["branches"]:
                continue
            checked.append(path.name)
            with self.subTest(workflow=path.name):
                if "concurrency" in doc:
                    concs = {"<workflow>": doc["concurrency"]}
                else:
                    jobs = doc["jobs"]
                    self.assertTrue(jobs, f"{path.name} has no jobs")
                    concs = {}
                    for job_id, job_def in jobs.items():
                        self.assertIn(
                            "concurrency",
                            job_def,
                            f"{path.name} job {job_id!r} missing concurrency",
                        )
                        concs[job_id] = job_def["concurrency"]
                for scope, conc in concs.items():
                    self.assertIn("github.event_name == 'pull_request'", conc["group"], f"{path.name}:{scope}")
                    self.assertIn("github.event.pull_request.number", conc["group"], f"{path.name}:{scope}")
                    self.assertEqual(
                        conc["cancel-in-progress"],
                        "${{ github.ref != 'refs/heads/main' }}",
                        f"{path.name}:{scope}",
                    )
                if path.name in (mod.CI_WORKFLOW, mod.MACHEV_WORKFLOW, mod.LINKREST_WORKFLOW, mod.BENCH_WORKFLOW):
                    self.assertNotIn("concurrency", doc, f"{path.name} must use job-level concurrency")
                    self.assertIn("plan", concs, f"{path.name} missing plan job concurrency")
                    groups = {job_id: conc["group"] for job_id, conc in concs.items()}
                    self.assertEqual(
                        len(set(groups.values())),
                        len(groups),
                        f"{path.name} has colliding job concurrency groups: {groups}",
                    )
        for req in (
            "bench.yml",
            "ci.yml",
            "extract-inputs.yml",
            "f0-trace.yml",
            "linkrest-a64.yml",
            "machev-probe.yml",
            "proofs-split.yml",
        ):
            self.assertIn(req, checked)


if __name__ == "__main__":
    unittest.main()
