#!/usr/bin/env python3
"""Unit tests for scripts/ci-cargo-mtime.py (run in temporary git repositories)."""

from __future__ import annotations

import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "ci-cargo-mtime.py"
PRUNE = ROOT / "scripts" / "ci-prune-cargo-target.sh"
WRAPPER = ROOT / "scripts" / "ci-rustc-unit-incremental.sh"
OLD_NS = 1_700_000_000_123_456_789  # a past mtime with a sub-second part
NS = 1_000_000_000


class CargoMtimeTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self._tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "t")
        self.git("config", "user.email", "t@example.com")
        self.write("src/a.rs", "fn a() {}\n")
        self.write("src/b.rs", "fn b() {}\n")
        self.write("Cargo.toml", "[package]\n")
        self.write(".gitignore", "/target\n")
        self.commit("one")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def git(self, *args: str) -> str:
        return subprocess.run(("git",) + args, cwd=self.repo, check=True,
                              stdout=subprocess.PIPE, text=True).stdout

    def write(self, rel: str, text: str) -> None:
        path = self.repo / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def commit(self, msg: str) -> None:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", msg)

    def run_script(self, mode: str, target: str = "target") -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, str(SCRIPT), mode, target], cwd=self.repo,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def mtime(self, rel: str) -> int:
        return (self.repo / rel).stat().st_mtime_ns

    def set_all(self, ns: int) -> None:
        for rel in ("src/a.rs", "src/b.rs", "Cargo.toml", ".gitignore"):
            if (self.repo / rel).exists():
                os.utime(self.repo / rel, ns=(ns, ns))

    def save_at_old(self) -> int:
        """A main build: sources at OLD_NS, then the manifest. Returns its saved_ns."""
        self.set_all(OLD_NS)
        out = self.run_script("save")
        self.assertEqual(out.returncode, 0, out.stdout)
        return self.manifest()["saved_ns"]

    def manifest(self) -> dict:
        return json.loads((self.repo / "target/.ci-src-manifest.json").read_text())

    def checkout_fresh(self) -> int:
        """What actions/checkout does: every file gets the current time."""
        now = time.time_ns()
        self.set_all(now)
        return now

    def test_save_records_blob_and_mtime(self) -> None:
        self.save_at_old()
        files = self.manifest()["files"]
        blob = self.git("rev-parse", "HEAD:src/a.rs").strip()
        self.assertEqual(files["src/a.rs"], [blob, OLD_NS])
        self.assertEqual(set(files), {"src/a.rs", "src/b.rs", "Cargo.toml", ".gitignore"})
        self.assertFalse((self.repo / "target/.ci-src-manifest.json.tmp").exists())

    def test_unchanged_files_get_exact_mtime(self) -> None:
        self.save_at_old()
        self.checkout_fresh()
        out = self.run_script("restore")
        self.assertEqual(out.returncode, 0, out.stdout)
        for rel in ("src/a.rs", "src/b.rs", "Cargo.toml"):
            self.assertEqual(self.mtime(rel), OLD_NS, rel)
        self.assertIn("restored 4/4 unchanged files, kept 0 changed/new files fresh", out.stdout)

    def test_same_length_one_byte_change_stays_fresh(self) -> None:
        saved = self.save_at_old()
        self.write("src/a.rs", "fn c() {}\n")
        self.commit("two")
        now = self.checkout_fresh()
        self.run_script("restore")
        self.assertGreaterEqual(self.mtime("src/a.rs"), max(now, saved + NS))
        self.assertEqual(self.mtime("src/b.rs"), OLD_NS)

    def test_older_blob_stays_fresh(self) -> None:
        self.write("src/a.rs", "fn a2() {}\n")
        self.commit("two")
        self.save_at_old()  # the cache is from the newer commit
        self.git("checkout", "-q", "HEAD~1")
        self.checkout_fresh()
        self.run_script("restore")
        self.assertGreater(self.mtime("src/a.rs"), OLD_NS)
        self.assertEqual(self.mtime("src/b.rs"), OLD_NS)

    def test_new_and_deleted_files(self) -> None:
        saved = self.save_at_old()
        self.write("src/new.rs", "fn n() {}\n")
        (self.repo / "src/b.rs").unlink()
        self.commit("two")
        self.checkout_fresh()
        os.utime(self.repo / "src/new.rs", ns=(OLD_NS, OLD_NS))  # even if older than the cache
        out = self.run_script("restore")
        self.assertEqual(out.returncode, 0, out.stdout)
        self.assertGreaterEqual(self.mtime("src/new.rs"), saved + NS)
        self.assertEqual(self.mtime("src/a.rs"), OLD_NS)
        self.assertIn("restored 3/4 unchanged files, kept 1 changed/new files fresh", out.stdout)

    def test_dirty_files_are_skipped(self) -> None:
        saved = self.save_at_old()
        self.write("src/a.rs", "fn a() { dirty }\n")
        self.git("checkout", "-q", "--", "src/b.rs")
        self.write("src/b.rs", "fn b() {}\n")  # rewritten with the same content: clean
        os.utime(self.repo / "src/a.rs", ns=(OLD_NS, OLD_NS))
        self.run_script("restore")
        self.assertGreaterEqual(self.mtime("src/a.rs"), saved + NS)
        # Staged but not committed counts as dirty too.
        self.git("add", "src/a.rs")
        self.write("src/a.rs", "fn a() {}\n")
        os.utime(self.repo / "src/a.rs", ns=(OLD_NS, OLD_NS))
        self.run_script("restore")
        self.assertGreaterEqual(self.mtime("src/a.rs"), saved + NS)

    def test_save_skips_dirty_files(self) -> None:
        self.write("src/a.rs", "fn a() { dirty }\n")
        self.save_at_old()
        self.assertNotIn("src/a.rs", self.manifest()["files"])
        self.assertIn("src/b.rs", self.manifest()["files"])

    def test_clock_behind_the_cache(self) -> None:
        self.save_at_old()
        data = self.manifest()
        future = time.time_ns() + 3600 * NS
        data["saved_ns"] = future
        (self.repo / "target/.ci-src-manifest.json").write_text(json.dumps(data))
        self.write("src/a.rs", "fn c() {}\n")
        self.commit("two")
        self.checkout_fresh()
        self.run_script("restore")
        self.assertEqual(self.mtime("src/a.rs"), future + NS)
        self.assertEqual(self.mtime("src/b.rs"), OLD_NS)

    def assert_fail_open(self, content: str | None) -> None:
        manifest = self.repo / "target/.ci-src-manifest.json"
        if content is not None:
            manifest.parent.mkdir(parents=True, exist_ok=True)
            manifest.write_text(content)
        now = self.checkout_fresh()
        out = self.run_script("restore")
        self.assertEqual(out.returncode, 0, out.stdout)
        self.assertIn("leaving mtimes as checked out", out.stdout)
        for rel in ("src/a.rs", "src/b.rs", "Cargo.toml"):
            self.assertEqual(self.mtime(rel), now, rel)

    def test_missing_manifest(self) -> None:
        self.assert_fail_open(None)

    def test_corrupt_manifest(self) -> None:
        self.assert_fail_open("{not json")

    def test_other_version(self) -> None:
        self.assert_fail_open(json.dumps({"version": 0, "saved_ns": 1, "files": {}}))

    def test_malformed_manifest(self) -> None:
        self.assert_fail_open(json.dumps({"version": 1, "saved_ns": "x", "files": []}))
        self.assert_fail_open("[]")

    def test_malformed_entry_stays_fresh(self) -> None:
        self.save_at_old()
        data = self.manifest()
        data["files"]["src/a.rs"] = "oops"
        (self.repo / "target/.ci-src-manifest.json").write_text(json.dumps(data))
        now = self.checkout_fresh()
        out = self.run_script("restore")
        self.assertEqual(out.returncode, 0, out.stdout)
        self.assertGreaterEqual(self.mtime("src/a.rs"), now)
        self.assertEqual(self.mtime("src/b.rs"), OLD_NS)

    def head_mtime(self) -> int:
        return (self.repo / ".git" / "HEAD").stat().st_mtime_ns

    def test_git_head_restored_when_exact_tag_unchanged(self) -> None:
        os.utime(self.repo / ".git" / "HEAD", ns=(OLD_NS, OLD_NS))
        self.save_at_old()
        self.assertEqual(self.manifest()["git_head"], [None, OLD_NS])
        os.utime(self.repo / ".git" / "HEAD", None)  # a new checkout
        out = self.run_script("restore")
        self.assertEqual(out.returncode, 0, out.stdout)
        self.assertIn(".git/HEAD restored", out.stdout)
        self.assertEqual(self.head_mtime(), OLD_NS)

    def test_git_head_fresh_when_exact_tag_changed(self) -> None:
        os.utime(self.repo / ".git" / "HEAD", ns=(OLD_NS, OLD_NS))
        self.save_at_old()
        self.git("tag", "v9.9.9")  # build.rs now bakes in another version
        now = time.time_ns()
        out = self.run_script("restore")
        self.assertIn(".git/HEAD kept fresh", out.stdout)
        self.assertGreaterEqual(self.head_mtime(), now)

    def test_git_head_without_record(self) -> None:
        self.save_at_old()
        data = self.manifest()
        del data["git_head"]
        (self.repo / "target" / ".ci-src-manifest.json").write_text(json.dumps(data))
        os.utime(self.repo / ".git" / "HEAD", None)
        before = self.head_mtime()
        out = self.run_script("restore")
        self.assertEqual(out.returncode, 0, out.stdout)
        self.assertEqual(self.head_mtime(), before)

    def test_prune_keeps_manifest(self) -> None:
        self.save_at_old()
        target = self.repo / "target"
        used = target / "debug/build/pkg/0123/fingerprint/lib-pkg"
        unused = target / "debug/build/old/4567/fingerprint/lib-old"
        for f in (used, unused):
            f.parent.mkdir(parents=True)
            f.write_text("x")
        subprocess.run(["bash", str(PRUNE), "mark", str(target)], check=True,
                       stdout=subprocess.DEVNULL)
        used.read_text()
        subprocess.run(["bash", str(PRUNE), "prune", str(target)], check=True,
                       stdout=subprocess.DEVNULL)
        self.assertTrue((target / ".ci-src-manifest.json").exists())
        self.assertTrue(used.exists())



WORKFLOWS = ROOT / ".github" / "workflows"
# Sample values of the expressions in Cargo cache keys.
SAMPLES = {
    "github.sha": "0123456789abcdef0123456789abcdef01234567",
    "runner.os": "Linux",
    "steps.rust.outputs.cachekey": "20261125abcd",
    "hashFiles('Cargo.lock')": "ab" * 32,
}


def steps_with(steps: list, text: str) -> list[int]:
    return [i for i, s in enumerate(steps) if text in str(s.get("run", ""))]


def runs_cargo(step: dict) -> bool:
    """A Cargo build of the workspace (directly, or through a script that runs one)."""
    run = str(step.get("run", ""))
    return bool(re.search(r"(^|[\s;&(])cargo (build|test|nextest|check|clippy|run)\b", run)
                or "scripts/bench-build.sh" in run
                or re.search(r"\b(run|test-[\w-]+)\.(sh|py)\b(?!.*--no-build)", run))


class UnitIncrementalTest(unittest.TestCase):
    def test_wrapper_arguments(self) -> None:
        # Stand in for the compiler and print the exact arguments it receives.
        def invoke(*args):
            data = subprocess.check_output([WRAPPER, "printf", "%s\\0", *args])
            return data.decode().split("\0")[:-1]

        unit = "/tmp/with spaces/debug/build/pkg/abcd"
        for out in (["--out-dir", unit + "/out"], ["--out-dir=" + unit + "/out"]):
            for flag in (["-C", "incremental="], ["-Cincremental="]):
                before = ["clippy-driver", "rustc", "--crate-name", "pkg", *out, *flag[:-1]]
                after = ["-C", "opt-level=1", "a b.rs"]
                self.assertEqual(invoke(*before, flag[-1] + "old", *after),
                                 [*before, flag[-1] + unit + "/incremental", *after])
        for args in (["-vV"], ["--print=cfg"], ["--out-dir", unit + "/out"],
                     ["--out-dir", "/tmp/debug/deps", "-C", "incremental=old"],
                     ["--out-dir", unit + "/extra/out", "-Cincremental=old"],
                     ["--out-dir", unit + "/out", "incremental=old"]):
            self.assertEqual(invoke(*args), args)

    def test_wasm_profiles_prune_independently(self):
        host = next(line.split()[1] for line in subprocess.check_output(
            ["rustc", "-vV"], text=True).splitlines() if line.startswith("host:"))
        profiles = ["release", "runtime", f"{host}/runtime", "wasm32-wasip1/runtime",
                    "wasm32-unknown-unknown/runtime", "wasm32-unknown-unknown/debug"]
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp)
            fixture = target / "beamrt-wasm-fixture"
            fixture.mkdir()

            def prune(mode):
                return subprocess.check_output(["bash", PRUNE, mode, target, "wasm"], text=True)

            for profile in profiles:
                for unit in ("live", "old"):
                    root = target / profile / "build/pkg" / unit
                    (root / "fingerprint").mkdir(parents=True)
                    (root / "fingerprint/lib-pkg").write_text("fingerprint")
                    (root / "incremental").mkdir()
            disabled = "pruning disabled" in prune("mark")
            for profile in profiles[:-1]:
                (target / profile / "build/pkg/live/fingerprint/lib-pkg").read_bytes()
            prune("prune")
            self.assertFalse(fixture.exists())
            for profile in profiles:
                root = target / profile / "build/pkg"
                self.assertTrue((root / "live/incremental").exists())
                self.assertEqual((root / "old").exists(), disabled or profile == profiles[-1], profile)

    def test_fresh_and_obsolete_units(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "target"
            debug = target / "debug"
            (root / "Cargo.toml").write_text('[workspace]\nmembers = ["live", "old"]\nresolver = "2"\n')
            for name in ("live", "old"):
                package = root / name
                (package / "src").mkdir(parents=True)
                (package / "Cargo.toml").write_text(
                    f'[package]\nname = "{name}"\nversion = "0.1.0"\nedition = "2021"\n')
                (package / "src/lib.rs").write_text("pub fn f() {}\n")

            def cargo(*args):
                subprocess.run(["cargo", *args, "--offline"], cwd=root, check=True,
                               env=dict(os.environ, CARGO_INCREMENTAL="1", CARGO_TARGET_DIR=str(target),
                                        RUSTC_WRAPPER=str(WRAPPER)))

            def prune(mode):
                return subprocess.check_output(["bash", PRUNE, mode, target], text=True)

            cargo("check", "--workspace")
            cargo("clippy", "--workspace", "--all-targets")
            units = list(debug.glob("build/*/*/fingerprint"))
            for name in ("live", "old"):
                # check, clippy and clippy's test target have distinct Cargo units.
                matching = [p.parent for p in units if p.parent.parent.name == name]
                self.assertGreaterEqual(len(matching), 3)
                for unit in matching:
                    self.assertTrue(any(unit.glob("incremental/*/s-*/dep-graph.bin")), unit)
            self.assertFalse(any((debug / "incremental").glob("*")))
            legacy = debug / "incremental/old-id/session/file"
            legacy.parent.mkdir(parents=True)
            legacy.write_text("old")
            if "pruning disabled" in prune("mark"):
                self.skipTest("filesystem does not update atime")
            self.assertIn("no unit fingerprint was read", prune("prune"))
            self.assertTrue(legacy.exists())
            self.assertTrue(all(p.exists() for p in units))

            prune("mark")
            # Only the live check unit is in the new graph. A fresh check must
            # preserve its existing session, even when clippy units go away.
            sessions = set(debug.glob("build/live/*/incremental/*/s-*/dep-graph.bin"))
            cargo("check", "-p", "live")
            self.assertIn(f"active=1 unused={len(units) - 1}", prune("prune"))
            kept = list(debug.glob("build/live/*/incremental/*/s-*/dep-graph.bin"))
            self.assertEqual(len(kept), 1)
            self.assertIn(kept[0], sessions)
            self.assertFalse(any((debug / "build/old").iterdir()))
            self.assertFalse((debug / "incremental").exists())


WASM_BUILD_STEP = "Start compiler and runtime builds"


class WorkflowContractTest(unittest.TestCase):
    """Every job that saves a Cargo target directory restores and records the source mtimes
    around it, and cache-prune.yml keeps only the newest of each of its main caches."""

    def setUp(self) -> None:
        try:
            import yaml
        except ImportError:
            self.skipTest("PyYAML not installed")
        self.docs = {p.name: yaml.safe_load(p.read_text()) for p in sorted(WORKFLOWS.glob("*.yml"))}
        prune = self.docs["cache-prune.yml"]["jobs"]["prune"]["steps"][0]["run"]
        start = prune.index("daily = re.compile(")
        end = prune.index("\n)", start) + 2
        self.daily = eval(prune[start + len("daily = "):end], {"re": re})

    def cargo_caches(self):
        """(workflow, job id, steps, restore index, save index) of each saved Cargo target."""
        found = []
        for wf, doc in self.docs.items():
            for job_id, job in doc["jobs"].items():
                steps = job.get("steps", [])
                for i, step in enumerate(steps):
                    if not str(step.get("uses", "")).startswith("actions/cache/save@"):
                        continue
                    paths = str(step["with"]["path"]).split()
                    if "target" not in paths:
                        continue
                    key = step["with"]["key"]
                    rid = key.split("steps.")[1].split(".outputs.cache-primary-key")[0]
                    restore = [j for j, s in enumerate(steps) if s.get("id") == rid]
                    self.assertEqual(len(restore), 1, f"{wf} {job_id}: restore step {rid}")
                    found.append((wf, job_id, job, steps, restore[0], i))
        return found

    def test_bench_and_machev_are_covered(self) -> None:
        names = {(wf, job) for wf, job, *_ in self.cargo_caches()}
        self.assertIn(("bench.yml", "bench"), names)
        self.assertIn(("machev-probe.yml", "machev-probe"), names)
        self.assertIn(("ci.yml", "check"), names)

    def test_bench_build_before_mtime_restore_is_rejected(self) -> None:
        steps = self.docs["bench.yml"]["jobs"]["bench"]["steps"]
        restore = steps_with(steps, "ci-cargo-mtime.py restore")[0]
        build = steps_with(steps, "scripts/bench-build.sh head")[0]
        steps.insert(restore, steps.pop(build))
        with self.assertRaisesRegex(AssertionError, "bench.yml bench: mtime restore after a Cargo build"):
            self.assert_mtime_order()

    def test_mtimes_restored_before_cargo_and_recorded_before_save(self) -> None:
        self.assert_mtime_order()

    def assert_mtime_order(self) -> None:
        for wf, job_id, _, steps, r, sv in self.cargo_caches():
            where = f"{wf} {job_id}"
            self.assertEqual(steps[r]["with"]["path"], steps[sv]["with"]["path"], where)
            restores = [i for i in steps_with(steps, "ci-cargo-mtime.py restore") if i > r]
            self.assertTrue(restores, f"{where}: no mtime restore after the cache restore")
            first_cargo = min(i for i in range(r + 1, len(steps)) if runs_cargo(steps[i]))
            self.assertLess(restores[0], first_cargo, f"{where}: mtime restore after a Cargo build")
            self.assertEqual(steps[restores[0]].get("if"), steps[r].get("if"),
                             f"{where}: mtime restore runs whenever the cache restore does")
            saves = [i for i in steps_with(steps, "ci-cargo-mtime.py save") if i < sv]
            self.assertTrue(saves, f"{where}: no mtime record before the cache save")
            self.assertFalse([i for i in range(saves[-1] + 1, sv) if runs_cargo(steps[i])],
                             f"{where}: a Cargo command between the mtime record and the save")
            self.assertEqual(steps[saves[-1]].get("if"), steps[sv]["if"], where)
            self.assertIn("refs/heads/main", steps[sv]["if"], f"{where}: only main saves")

    def test_rust_checks_build_incrementally(self) -> None:
        # dtolnay/rust-toolchain writes CARGO_INCREMENTAL=0 to GITHUB_ENV unless the job sets
        # it: without this the cached target/ holds no incremental state for the next run.
        jobs = self.docs["ci.yml"]["jobs"]
        for job_id, job in jobs.items():
            env = job.get("env", {})
            if job_id not in ("check", "check-aarch64"):
                # Wasm scopes the wrapper to three commands, never the gates.
                for step in job["steps"]:
                    self.assertNotIn("RUSTC_WRAPPER", step.get("env", {}))
                    if job_id != "wasm" or step.get("name") != WASM_BUILD_STEP:
                        self.assertNotIn("RUSTC_WRAPPER", step.get("run", ""))
                self.assertNotIn("RUSTC_WRAPPER", env)
                continue
            self.assertEqual(str(env.get("CARGO_INCREMENTAL")), "1", job_id)
            self.assertEqual(env["RUSTC_WRAPPER"], "${{ github.workspace }}/scripts/" + WRAPPER.name)
            restore = next(s["with"] for s in job["steps"] if s.get("id") == "check-cargo-cache")
            prefix = "ci-check-v8-" if job_id == "check" else "ci-check-aarch64-v7-"
            self.assertTrue(restore["key"].startswith(prefix))
            for key in restore["restore-keys"].splitlines():
                self.assertTrue(key.startswith(prefix), key)

    def test_wasm_incremental_build_and_cache(self):
        steps = self.docs["ci.yml"]["jobs"]["wasm"]["steps"]
        restore = next(s["with"] for s in steps if s.get("id") == "wasm-cargo-cache")
        for key in [restore["key"], *restore["restore-keys"].splitlines()]:
            self.assertTrue(key.startswith("ci-wasm-v5-"), key)
        start, = [i for i, step in enumerate(steps) if step.get("name") == WASM_BUILD_STEP]
        join, = [i for i, step in enumerate(steps) if step.get("name") == "Build compiler and runtimes"]
        self.assertLess(start, join)
        self.assertEqual(steps[start]["if"], "steps.wasm-paths.outputs.skip != 'true'")
        self.assertEqual(
            steps[join]["if"],
            "steps.wasm-paths.outputs.skip != 'true' && !(github.event_name == 'push' && github.ref == 'refs/heads/main' && needs.plan.outputs.warm_wasm == 'true')",
        )
        collect = steps[join]["run"]
        self.assertIn("for name in rust apt npm playwright", collect)
        self.assertLess(collect.index('flock "$dir/lock"'), collect.index('cat "$dir/status"'))
        self.assertLess(collect.index('[[ $status == 0 ]]'), collect.index('[[ $failed == 0 ]]'))
        self.assertLess(collect.index('[[ $failed == 0 ]]'), collect.index("target/runtime/libbeamrt.a"))
        build = steps[start]["run"]
        self.assertIn('bash "$RUNNER_TEMP/wasm-start" rust', build)
        self.assertIn(
            'if [[ "$WASM_WARM_ONLY" == true ]]; then\n'
            '  bash -eo pipefail "$RUNNER_TEMP/wasm-rust.sh"\n'
            'else\n'
            '  bash "$RUNNER_TEMP/wasm-start" rust < "$RUNNER_TEMP/wasm-rust.sh"\n'
            'fi',
            build,
        )
        self.assertIn('incremental=(env CARGO_INCREMENTAL=1 RUSTC_WRAPPER="$GITHUB_WORKSPACE/scripts/'
                      + WRAPPER.name + '")', build)
        commands = [line for line in build.replace("\\\n", " ").splitlines()
                    if re.search(r"\bcargo (?:check|build) ", line)]
        self.assertEqual(len(commands), 3)
        for command in commands:
            self.assertIn('"${incremental[@]}"', command)
        self.assertLess(build.index("ci-prune-cargo-target.sh mark target wasm"), build.index('"${incremental[@]}"'))
        record, = steps_with(steps, "ci-cargo-mtime.py save")
        self.assertLess(join, record)
        save = steps[record]["run"]
        self.assertLess(save.index("ci-prune-cargo-target.sh prune target wasm"), save.index("ci-cargo-mtime.py save"))

    def test_prune_groups_every_cargo_cache(self) -> None:
        for wf, job_id, job, steps, r, _ in self.cargo_caches():
            targets = [m["target"] for m in job.get("strategy", {}).get("matrix", {}).get("include", [])] or [None]
            restore = steps[r]["with"]
            for target in targets:
                key = restore["key"]
                for expr, value in dict(SAMPLES, **{"matrix.target": target}).items():
                    key = key.replace("${{ " + expr + " }}", str(value))
                self.assertNotIn("${{", key, f"{wf} {job_id}: no sample for {key}")
                self.assertTrue(self.daily.fullmatch(key), f"{wf} {job_id}: cache-prune.yml misses {key}")


if __name__ == "__main__":
    unittest.main()
