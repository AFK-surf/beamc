#!/usr/bin/env python3
"""Unit tests for scripts/ci-cargo-mtime.py (run in temporary git repositories)."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest


ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "ci-cargo-mtime.py"
PRUNE = ROOT / "scripts" / "ci-prune-cargo-target.sh"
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


if __name__ == "__main__":
    unittest.main()
