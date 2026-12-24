#!/usr/bin/env python3
"""Unit tests for scripts/ci-bench.py skip logic and .github/workflows/bench.yml path rules."""

from __future__ import annotations

import errno
import fnmatch
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import yaml


ROOT = Path(__file__).resolve().parent.parent
CI_BENCH = ROOT / "scripts" / "ci-bench.py"
BENCH_YML = ROOT / ".github" / "workflows" / "bench.yml"


def load_ci_bench():
    spec = importlib.util.spec_from_file_location("ci_bench", CI_BENCH)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules["ci_bench"] = mod
    spec.loader.exec_module(mod)
    return mod


def gh_paths_match(patterns: list[str], rel_path: str) -> bool:
    """Match a repo-relative path against GitHub Actions `paths:` filter order."""
    def match_one(pat: str, path: str) -> bool:
        if pat.endswith("/**"):
            prefix = pat[:-3]
            return path == prefix or path.startswith(prefix + "/")
        # Single-segment `*` must not cross `/`.
        parts_p = pat.split("/")
        parts_s = path.split("/")
        if len(parts_p) != len(parts_s):
            return False
        return all(fnmatch.fnmatchcase(s, p) for p, s in zip(parts_p, parts_s))

    matched = False
    for raw in patterns:
        if raw.startswith("!"):
            if match_one(raw[1:], rel_path):
                matched = False
        else:
            if match_one(raw, rel_path):
                matched = True
    return matched


STUB_BEAMC_CODE = r"""#!/usr/bin/env python3
import hashlib, os, pathlib, struct, sys

args = sys.argv[1:]
log_path = os.environ.get("STUB_LOG")
if log_path:
    with open(log_path, "a", encoding="utf-8") as fh:
        fh.write(" ".join(args) + "\n")

if args == ["--version"]:
    print("beamc-stub " + os.environ.get("STUB_VER", "TAG"))
    sys.exit(0)

if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    is_exe = "--emit" in args and args[args.index("--emit") + 1] == "exe"
    if is_exe:
        entry = args[args.index("--entry") + 1] if "--entry" in args else ""
        task = entry.split(":", 1)[0]
        rt = args[args.index("--runtime") + 1] if "--runtime" in args else ""
        rt_tag = pathlib.Path(rt).read_text(encoding="utf-8").strip() if rt else ""
        # Emit a tiny runnable script that matches expected/<task>.out or smoke output.
        expected_dir = pathlib.Path(os.environ["STUB_EXPECTED_DIR"])
        script = f'''#!/usr/bin/env python3
import pathlib, sys
task = {task!r}
rt_tag = {rt_tag!r}
arg = sys.argv[1] if len(sys.argv) > 1 else ""
if task == "pa_ci":
    sys.stdout.write("ok " + rt_tag + "\\n")
else:
    exp = pathlib.Path({str(expected_dir)!r}) / f"{{task}}.out"
    sys.stdout.buffer.write(exp.read_bytes())
'''
        out.write_text(script, encoding="utf-8")
        out.chmod(0o755)
    else:
        # Minimal valid ELF64 header with no sections (inspect_binary_sections returns 0s).
        elf = bytearray(64)
        elf[0:4] = b"\x7fELF"
        elf[4] = 2
        elf[5] = 1
        out.write_bytes(bytes(elf))
    sys.exit(0)

sys.exit(2)
"""


class CiBenchSkipTest(unittest.TestCase):
    def setUp(self) -> None:
        self.mod = load_ci_bench()
        self.tmp = tempfile.TemporaryDirectory(prefix="test-ci-bench-")
        self.dir = Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def make_stub(self, name: str, tag: str) -> Path:
        p = self.dir / name
        p.write_text(STUB_BEAMC_CODE.replace("TAG", tag), encoding="utf-8")
        p.chmod(p.stat().st_mode | stat.S_IXUSR)
        return p

    def make_rt(self, name: str, content: str) -> Path:
        p = self.dir / name
        p.write_text(content + "\n", encoding="utf-8")
        return p

    def run_bench(self, extra_args: list[str], log_path: Path) -> tuple[subprocess.CompletedProcess[str], dict, str]:
        json_out = self.dir / "out.json"
        md_out = self.dir / "out.md"
        if log_path.exists():
            log_path.unlink()
        env = dict(
            os.environ,
            STUB_LOG=str(log_path),
            STUB_EXPECTED_DIR=str(ROOT / "crates/beamc-driver/tests/clbg_fixtures/expected"),
        )
        proc = subprocess.run(
            [
                sys.executable,
                str(CI_BENCH),
                "--pairs",
                "1",
                "--json-out",
                str(json_out),
                "--md-out",
                str(md_out),
                *extra_args,
            ],
            env=env,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
        return proc, json.loads(json_out.read_text()), md_out.read_text()

    def read_calls(self, log_path: Path) -> list[str]:
        return log_path.read_text().splitlines() if log_path.exists() else []

    def test_ab_both_identical_skips_everything(self) -> None:
        beamc_a = self.make_stub("beamc_a", "v1")
        beamc_b = self.make_stub("beamc_b", "v1")
        rt_a = self.make_rt("rt_a.a", "rt1")
        rt_b = self.make_rt("rt_b.a", "rt1")
        log = self.dir / "calls.log"
        proc, rep, md = self.run_bench(
            ["--base-beamc", str(beamc_a), "--base-beamrt", str(rt_a), "--beamc", str(beamc_b), "--beamrt", str(rt_b)],
            log,
        )
        self.assertEqual(self.read_calls(log), ["--version"])
        self.assertTrue(rep["gate"]["passed"])
        self.assertTrue(rep["host"]["same_beamc"])
        self.assertTrue(rep["host"]["same_beamrt"])
        self.assertEqual(rep["compile_speed"], {"skipped": "identical_beamc"})
        self.assertEqual(rep["runtime_speed"], {"skipped": "identical_binaries"})
        for arm in ("base", "head"):
            self.assertEqual(rep["binary_size"][arm]["popular_exe"], {"skipped": "identical_binaries"})
            self.assertEqual(rep["binary_size"][arm]["clbg_total"], {"skipped": "identical_binaries"})
            for tgt in self.mod.CROSS_TARGETS:
                self.assertEqual(rep["binary_size"][arm]["cross_obj"][tgt], {"skipped": "identical_beamc"})
        self.assertIn("SKIP (identical_binaries)", md)
        self.assertIn("SKIP (identical_beamc)", md)
        self.assertIn("Regression Gate: PASSED", md)
        self.assertIn("skipped=compile+cross_obj=identical_beamc,exe+runtime=identical_binaries", proc.stderr)

    def test_ab_same_beamc_diff_beamrt_skips_compile_and_cross_only(self) -> None:
        beamc_a = self.make_stub("beamc_a", "v1")
        beamc_b = self.make_stub("beamc_b", "v1")
        rt_a = self.make_rt("rt_a.a", "rt1")
        rt_b = self.make_rt("rt_b.a", "rt2")
        log = self.dir / "calls.log"
        proc, rep, md = self.run_bench(
            ["--allow-regression", "--base-beamc", str(beamc_a), "--base-beamrt", str(rt_a), "--beamc", str(beamc_b), "--beamrt", str(rt_b)],
            log,
        )
        calls = self.read_calls(log)
        self.assertEqual(calls.count("--version"), 1)
        self.assertFalse(any("--emit obj" in c for c in calls), calls)
        self.assertTrue(any("--emit exe" in c for c in calls), calls)
        self.assertTrue(rep["host"]["same_beamc"])
        self.assertFalse(rep["host"]["same_beamrt"])
        self.assertEqual(rep["compile_speed"], {"skipped": "identical_beamc"})
        self.assertNotIn("skipped", rep["runtime_speed"])
        self.assertIn("binarytrees", rep["runtime_speed"])
        for arm in ("base", "head"):
            self.assertNotIn("skipped", rep["binary_size"][arm]["popular_exe"])
            self.assertNotIn("skipped", rep["binary_size"][arm]["clbg_total"])
            for tgt in self.mod.CROSS_TARGETS:
                self.assertEqual(rep["binary_size"][arm]["cross_obj"][tgt], {"skipped": "identical_beamc"})
        self.assertIn("SKIP (identical_beamc)", md)
        self.assertNotIn("SKIP (identical_binaries)", md)
        self.assertIn("Geomean (10 CLBG)", md)
        self.assertIn("skipped=compile+cross_obj=identical_beamc", proc.stderr)
        self.assertNotIn("exe+runtime=", proc.stderr)

    def test_ab_diff_beamc_same_beamrt_runs_everything(self) -> None:
        beamc_a = self.make_stub("beamc_a", "v1")
        beamc_b = self.make_stub("beamc_b", "v2")
        rt_a = self.make_rt("rt_a.a", "rt1")
        rt_b = self.make_rt("rt_b.a", "rt1")
        log = self.dir / "calls.log"
        proc, rep, md = self.run_bench(
            ["--allow-regression", "--base-beamc", str(beamc_a), "--base-beamrt", str(rt_a), "--beamc", str(beamc_b), "--beamrt", str(rt_b)],
            log,
        )
        calls = self.read_calls(log)
        self.assertEqual(calls.count("--version"), 2)
        self.assertTrue(any("--emit obj" in c for c in calls), calls)
        self.assertTrue(any("--emit exe" in c for c in calls), calls)
        self.assertFalse(rep["host"]["same_beamc"])
        self.assertTrue(rep["host"]["same_beamrt"])
        self.assertIn("cold_40mod", rep["compile_speed"])
        self.assertIn("binarytrees", rep["runtime_speed"])
        self.assertNotIn("SKIP (", md)
        self.assertNotIn("skipped=", proc.stderr)

    def test_single_arm_runs_everything(self) -> None:
        beamc = self.make_stub("beamc", "v1")
        rt = self.make_rt("rt.a", "rt1")
        log = self.dir / "calls.log"
        proc, rep, md = self.run_bench(["--beamc", str(beamc), "--beamrt", str(rt)], log)
        calls = self.read_calls(log)
        self.assertTrue(any("--emit obj" in c for c in calls), calls)
        self.assertTrue(any("--emit exe" in c for c in calls), calls)
        self.assertIn("cold_40mod", rep["compile_speed"])
        self.assertIn("binarytrees", rep["runtime_speed"])
        self.assertNotIn("same_beamc", rep["host"])
        self.assertNotIn("SKIP (", md)
        self.assertNotIn("skipped=", proc.stderr)

    def test_ab_both_identical_with_no_skip_runs_everything(self) -> None:
        beamc_a = self.make_stub("beamc_a", "v1")
        beamc_b = self.make_stub("beamc_b", "v1")
        rt_a = self.make_rt("rt_a.a", "rt1")
        rt_b = self.make_rt("rt_b.a", "rt1")
        log = self.dir / "calls.log"
        proc, rep, md = self.run_bench(
            [
                "--no-skip",
                "--allow-regression",
                "--base-beamc", str(beamc_a),
                "--base-beamrt", str(rt_a),
                "--beamc", str(beamc_b),
                "--beamrt", str(rt_b),
            ],
            log,
        )
        calls = self.read_calls(log)
        self.assertTrue(any("--emit obj" in c for c in calls), calls)
        self.assertTrue(any("--emit exe" in c for c in calls), calls)
        self.assertTrue(rep["host"]["same_beamc"])
        self.assertTrue(rep["host"]["same_beamrt"])
        self.assertTrue(rep["host"]["no_skip"])
        self.assertIn("cold_40mod", rep["compile_speed"])
        self.assertIn("binarytrees", rep["runtime_speed"])
        self.assertNotIn("SKIP (", md)
        self.assertNotIn("skipped=", proc.stderr)

    def test_host_cross_obj_reuses_cold_40mod_compile(self) -> None:
        beamc_a = self.make_stub("beamc_a", "v1")
        beamc_b = self.make_stub("beamc_b", "v2")
        rt_a = self.make_rt("rt_a.a", "rt1")
        rt_b = self.make_rt("rt_b.a", "rt1")
        log = self.dir / "calls.log"
        _, rep, _ = self.run_bench(
            ["--allow-regression", "--base-beamc", str(beamc_a), "--base-beamrt", str(rt_a), "--beamc", str(beamc_b), "--beamrt", str(rt_b)],
            log,
        )
        calls = self.read_calls(log)
        host_tgt = self.mod.host_target_name()
        if host_tgt in self.mod.CROSS_TARGETS:
            self.assertFalse(
                any(f"--emit obj --target {host_tgt} " in c for c in calls),
                calls,
            )
            for tgt in self.mod.CROSS_TARGETS:
                if tgt == host_tgt:
                    continue
                self.assertEqual(sum(1 for c in calls if f"--emit obj --target {tgt} " in c), 2, calls)
            for arm in ("base", "head"):
                self.assertEqual(
                    rep["binary_size"][arm]["cross_obj"][host_tgt],
                    {"file_bytes": 64, "text_bytes": 0, "rodata_bytes": 0},
                )

    def test_clone_cache_dir_hardlinks_immutable_only(self) -> None:
        src = self.dir / "seed_cache"
        dst = self.dir / "run_cache"
        dst_fallback = self.dir / "run_cache_fallback"
        loose_rel = Path("ab") / ("c" * 62 + ".o")
        pack_rel = Path("packs") / "irc-1-2.pack"
        copied_rels = [
            Path("LAYOUT"),
            Path("gc.lock"),
            Path("packs") / ".tmp-irc-3-4.pack",
            Path("ab") / ".tmp-1-deadbeef01234567",
            Path("ab") / "not-a-hash.o",
            Path("usage") / "123-4-0.use",
            Path("notes.txt"),
        ]
        for rel in (pack_rel, loose_rel, *copied_rels):
            p = src / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(b"data:" + rel.as_posix().encode("utf-8"))

        self.mod._clone_cache_dir(src, dst)
        for rel in (pack_rel, loose_rel):
            s_st = (src / rel).stat()
            d_st = (dst / rel).stat()
            self.assertEqual((s_st.st_dev, s_st.st_ino), (d_st.st_dev, d_st.st_ino), rel)
        for rel in copied_rels:
            s_st = (src / rel).stat()
            d_st = (dst / rel).stat()
            self.assertNotEqual(s_st.st_ino, d_st.st_ino, rel)
            self.assertEqual((src / rel).read_bytes(), (dst / rel).read_bytes(), rel)

        # Unlinking an immutable file or mutating copied metadata in dst must leave src intact.
        (dst / pack_rel).unlink()
        (dst / Path("usage") / "123-4-0.use").write_bytes(b"mutated")
        self.assertEqual((src / pack_rel).read_bytes(), b"data:" + pack_rel.as_posix().encode("utf-8"))
        self.assertEqual((src / Path("usage") / "123-4-0.use").read_bytes(), b"data:usage/123-4-0.use")

        # Cross-device / hardlink errors fall back cleanly to copy2.
        with mock.patch("os.link", side_effect=OSError(errno.EXDEV, "cross-device")):
            self.mod._clone_cache_dir(src, dst_fallback)
        for rel in (pack_rel, loose_rel, *copied_rels):
            self.assertNotEqual((src / rel).stat().st_ino, (dst_fallback / rel).stat().st_ino, rel)
            self.assertEqual((src / rel).read_bytes(), (dst_fallback / rel).read_bytes(), rel)


class BenchWorkflowPathsTest(unittest.TestCase):
    def setUp(self) -> None:
        self.mod = load_ci_bench()
        self.doc = yaml.safe_load(BENCH_YML.read_text(encoding="utf-8"))
        self.on = self.doc.get("on", self.doc.get(True))
        self.push_paths = self.on["push"]["paths"]
        self.pr_paths = self.on["pull_request"]["paths"]

    def test_push_and_pr_paths_match(self) -> None:
        self.assertEqual(self.push_paths, self.pr_paths)

    def test_all_real_ci_bench_inputs_match_and_non_inputs_excluded(self) -> None:
        corpora = self.mod.collect_corpora()
        used: set[Path] = set(corpora["popular_exe"]) | set(corpora["corpus_40"])
        clbg_dir = ROOT / "crates/beamc-driver/tests/clbg_fixtures"
        for task, check_arg, _, _ in self.mod.CLBG_TASKS:
            used.update(self.mod.clbg_world(task))
            used.add(clbg_dir / "expected" / f"{task}.out")
            if check_arg == "0":
                used.add(clbg_dir / f"{task}-input.txt")
        used.add(ROOT / "crates/beamc-driver/tests/warm_fixtures/base/warm_mod.beam")
        used.add(ROOT / "crates/beamc-driver/tests/warm_fixtures/body/warm_mod.beam")
        for p in used:
            rel = p.relative_to(ROOT).as_posix()
            self.assertTrue(gh_paths_match(self.push_paths, rel), f"missing input in bench.yml paths: {rel}")

        for excluded in (
            "crates/beamc-driver/tests/inflate_differential_tests.rs",
            "crates/beamc-driver/tests/common/mod.rs",
            "crates/beamc-driver/tests/clbg_fixtures/go/fasta/main.go",
            "crates/beamc-driver/tests/clbg_fixtures/README.md",
            "crates/beamc-driver/tests/clbg_fixtures/probe/rt_probe.beam",
            "crates/beamc-driver/tests/warm_fixtures/sig/warm_mod.beam",
            "crates/beamc-driver/tests/popular_apps_fixtures/gaps/pa_gap_bifs.beam",
        ):
            self.assertFalse(gh_paths_match(self.push_paths, excluded), f"unexpected match: {excluded}")

    def test_resolve_cache_keys_git_log_snippet(self) -> None:
        steps = self.doc["jobs"]["bench"]["steps"]
        step = next(s for s in steps if s.get("id") == "cache-keys")
        run_script = step["run"]
        with tempfile.TemporaryDirectory(prefix="test-bench-keys-") as td:
            repo = Path(td)
            gh_out = repo / "gh.out"

            def git(*args: str) -> str:
                return subprocess.run(
                    ("git", *args), cwd=repo, check=True, stdout=subprocess.PIPE, text=True
                ).stdout.strip()

            def commit_file(rel: str, text: str, msg: str) -> str:
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text, encoding="utf-8")
                git("add", rel)
                git("commit", "-q", "-m", msg)
                return git("rev-parse", "HEAD")

            def resolve(ref: str) -> str:
                gh_out.write_text("", encoding="utf-8")
                env = dict(os.environ, TARGET_REF=ref, GITHUB_OUTPUT=str(gh_out))
                subprocess.run(["bash", "-c", run_script], cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
                for line in gh_out.read_text().splitlines():
                    if line.startswith("bench_sha="):
                        return line.split("=", 1)[1]
                raise AssertionError("bench_sha not written")

            git("init", "-q", "-b", "main")
            git("config", "user.name", "t")
            git("config", "user.email", "t@example.com")

            c1 = commit_file("crates/beamc-driver/src/lib.rs", "pub fn f() {}\n", "driver")
            self.assertEqual(resolve("HEAD"), c1)
            commit_file("crates/beamc-driver/tests/foo.rs", "fn t() {}\n", "driver rs test")
            self.assertEqual(resolve("HEAD"), c1)
            commit_file("crates/beamc-driver/tests/clbg_fixtures/go/fasta/main.go", "package main\n", "go ref")
            self.assertEqual(resolve("HEAD"), c1)
            c2 = commit_file("crates/beamc-driver/tests/warm_fixtures/body/warm_mod.beam", "beam", "warm fixture")
            self.assertEqual(resolve("HEAD"), c2)
            commit_file("crates/beamc-driver/tests/warm_fixtures/sig/warm_mod.beam", "beam", "unused sig fixture")
            self.assertEqual(resolve("HEAD"), c2)
            c3 = commit_file("crates/beamc-driver/tests/clbg_fixtures/expected/fasta.out", "ok\n", "expected")
            self.assertEqual(resolve("HEAD"), c3)
            c4 = commit_file("crates/beamc-new/src/lib.rs", "pub fn g() {}\n", "new crate")
            self.assertEqual(resolve("HEAD"), c4)

    def test_run_bench_no_skip_diff_snippet(self) -> None:
        steps = self.doc["jobs"]["bench"]["steps"]
        step = next(s for s in steps if s.get("id") == "run_bench")
        run_script = step["run"]
        start = run_script.index('if [[ -z "${BASE_SHA}" ]]')
        end = run_script.index("\n  fi", start) + len("\n  fi")
        snippet = run_script[start:end]

        with tempfile.TemporaryDirectory(prefix="test-bench-noskip-") as td:
            repo = Path(td)

            def git(*args: str) -> str:
                return subprocess.run(
                    ("git", *args), cwd=repo, check=True, stdout=subprocess.PIPE, text=True
                ).stdout.strip()

            def commit_file(rel: str, text: str, msg: str) -> str:
                p = repo / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text, encoding="utf-8")
                git("add", rel)
                git("commit", "-q", "-m", msg)
                return git("rev-parse", "HEAD")

            def remove_file(rel: str, msg: str) -> str:
                git("rm", "-q", rel)
                git("commit", "-q", "-m", msg)
                return git("rev-parse", "HEAD")

            def passes_no_skip(base_sha: str) -> bool:
                script = "set -euo pipefail\nARGS=()\n" + snippet + '\nprintf "%s\\n" "${ARGS[@]}"\n'
                env = dict(os.environ, BASE_SHA=base_sha)
                out = subprocess.run(
                    ["bash", "-c", script], cwd=repo, env=env, check=True, stdout=subprocess.PIPE, text=True
                ).stdout.splitlines()
                return "--no-skip" in out

            git("init", "-q", "-b", "main")
            git("config", "user.name", "t")
            git("config", "user.email", "t@example.com")

            base = commit_file("tests/fixtures/sample.beam", "beam", "init fixture")
            commit_file("crates/beamrt/src/foo.rs", "pub fn f() {}\n", "beamrt edit")
            self.assertFalse(passes_no_skip(base))

            self.assertTrue(passes_no_skip(""))
            self.assertTrue(passes_no_skip("deadbeef" * 5))

            for rel in (
                "scripts/ci-bench.py",
                "scripts/bench-build.sh",
                ".github/workflows/bench.yml",
                "tests/fixtures/new.beam",
                "crates/beamc-driver/tests/clbg_fixtures/expected/fasta.out",
                "crates/beamc-driver/tests/warm_fixtures/body/warm_mod.beam",
                "crates/beamc-driver/tests/popular_apps_fixtures/eunit/a.beam",
            ):
                b = git("rev-parse", "HEAD")
                commit_file(rel, "v1\n", f"touch {rel}")
                self.assertTrue(passes_no_skip(b), f"expected --no-skip for {rel}")

            b = git("rev-parse", "HEAD")
            remove_file("tests/fixtures/sample.beam", "delete fixture")
            self.assertTrue(passes_no_skip(b), "expected --no-skip for deleted fixture")

            # Ensure run_bench pathspecs match bench.yml harness + fixture paths 1:1.
            expected_non_binary = {
                "scripts/ci-bench.py",
                "scripts/bench-*",
                ".github/workflows/bench.yml",
                "tests/fixtures/*.beam",
                *(p for p in self.push_paths if p.startswith("crates/beamc-driver/tests/")),
            }
            for pat in expected_non_binary:
                self.assertIn(pat, snippet, f"missing --no-skip pathspec: {pat}")


if __name__ == "__main__":
    unittest.main()
