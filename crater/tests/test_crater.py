#!/usr/bin/env python3
"""Unit + anti-false-green tests for beamc crater.

    python3 -m unittest discover -s crater/tests -v

The adapter tests build tiny local Erlang (rebar3), Elixir (mix) and Gleam projects and run
the generated closed-world entry on the host OTP; they are skipped when the toolchain is
not on PATH. They prove a failing test turns the package red (`test_fail`) and a suite
with zero / too few tests is `zero_tests`, never `pass`.
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import report  # noqa: E402
import run_crater as rc  # noqa: E402


def pkg(pid, eco="erlang", tier="smoke", weight=1, **kw):
    p = {"id": pid, "ecosystem": eco, "tier": tier, "repo": f"https://example.invalid/{pid}",
         "rev": "0" * 40, "runner": rc.RUNNERS[eco], "weight": weight,
         "expected_min_tests": 1, "has_nif": False}
    p.update(kw)
    return p


class ManifestTests(unittest.TestCase):
    def test_repo_manifest_is_valid(self):
        pkgs = rc.load_manifest()
        ids = [p["id"] for p in pkgs]
        self.assertEqual(len(ids), len(set(ids)))
        for p in pkgs:
            self.assertRegex(p["rev"], r"^[0-9a-f]{40}$")
            self.assertGreaterEqual(p["expected_min_tests"], 1)
        smoke = [p for p in pkgs if p["tier"] == "smoke"]
        for eco in rc.ECOSYSTEMS:
            n = sum(1 for p in smoke if p["ecosystem"] == eco)
            self.assertTrue(3 <= n <= 4, (eco, n))
        self.assertTrue(36 <= len(pkgs) <= 48, len(pkgs))

    def test_rejects_bad_entries(self):
        bad = [
            [pkg("a"), pkg("a")],
            [pkg("a", rev="v1.0.0")],
            [pkg("a", rev="abc")],
            [pkg("a", expected_min_tests=0)],
            [pkg("a", expected_min_tests=True)],
            [pkg("a", runner="exunit")],
            [pkg("a", ecosystem="rust")],
            [pkg("a", subdir="../x")],
            [pkg("a", surprise=1)],
            [pkg("a", skip_tests=[{"test": "x"}])],
            [pkg("A-b")],
            [pkg("a", skip_tests=[{"test": "m:f", "reason": "db"}])],
        ]
        for case in bad:
            with self.assertRaises(rc.ManifestError, msg=case):
                rc.validate_manifest(case)
        rc.validate_manifest([pkg("a"), pkg("b", eco="gleam", skip_tests=[{"test": "m", "reason": "db"}]),
                              pkg("c", eco="elixir", skip_tests=[{"test": "test x: y", "reason": "db"}])])


class InputTests(unittest.TestCase):
    def test_packages_allowlist(self):
        known = {"jsx", "jason"}
        self.assertIsNone(rc.parse_packages_arg("", known))
        self.assertEqual(rc.parse_packages_arg("jsx, jason", known), ["jsx", "jason"])
        for raw in ("jsx;rm -rf /", "$(id)", "nope", "jsx,`x`", "../jsx"):
            with self.assertRaises(ValueError, msg=raw):
                rc.parse_packages_arg(raw, known)

    def test_refs(self):
        for ok in ("main", "feat/x-y", "v1.2.3", "a" * 40):
            self.assertEqual(rc.validate_ref(ok), ok)
        self.assertEqual(rc.validate_ref("", allow_empty=True), "")
        for bad in ("", "-x", "a..b", "x;y", "$(id)", "a b", "x.lock", "a@{1}", "a//b", "x" * 200):
            with self.assertRaises(ValueError, msg=bad):
                rc.validate_ref(bad)

    def test_plan_cli_rejects_injection(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "plan.json"
            self.assertEqual(rc.main(["plan", "--packages", "jsx;id", "--output", str(out)]), 2)
            self.assertEqual(rc.main(["plan", "--target-ref", "$(id)", "--output", str(out)]), 2)
            self.assertEqual(rc.main(["plan", "--mode", "ab-compare", "--output", str(out)]), 2)
            self.assertFalse(out.exists())
            self.assertEqual(rc.main(["plan", "--packages", "jsx,jason", "--tier", "full", "--shards", "4",
                                      "--output", str(out)]), 0)
            self.assertEqual(json.loads(out.read_text())["packages"], ["jason", "jsx"])


class PlanTests(unittest.TestCase):
    def test_lpt_balance_and_cover(self):
        pkgs = [pkg(f"p{i}", weight=w) for i, w in enumerate([8, 7, 6, 5, 4, 3, 2, 2, 1, 1])]
        shards = rc.lpt_shards(pkgs, 3)
        flat = [x for s in shards for x in s]
        self.assertEqual(sorted(flat), sorted(p["id"] for p in pkgs))
        w = {p["id"]: p["weight"] for p in pkgs}
        loads = [sum(w[x] for x in s) for s in shards]
        self.assertLessEqual(max(loads) - min(loads), 2)
        self.assertEqual(rc.lpt_shards(pkgs, 3), shards)  # deterministic

    def test_plan_clamps_and_filters(self):
        pkgs = [pkg("a"), pkg("b", eco="gleam"), pkg("c", tier="full")]
        plan = rc.make_plan(pkgs, "all", "smoke", None, 8, "check-only")
        self.assertEqual(plan["packages"], ["a", "b"])
        self.assertEqual(len(plan["shards"]), 2)
        plan = rc.make_plan(pkgs, "erlang", "full", None, 1, "check-only")
        self.assertEqual(plan["packages"], ["a", "c"])
        with self.assertRaises(ValueError):
            rc.make_plan(pkgs, "elixir", "smoke", None, 1, "check-only")


class ClassifyTests(unittest.TestCase):
    def out(self, rc_=0, timeout=False):
        return {"rc": rc_, "timeout": timeout, "ms": 1, "peak_rss_kb": 1}

    def res(self, **kw):
        base = {"kind": "eunit", "passed": 3, "failed": 0, "skipped": 0, "cancelled": 0}
        base.update(kw)
        return "CRATER_RESULT " + json.dumps(base) + "\nCRATER_DONE\n"

    def test_run_categories(self):
        self.assertEqual(rc.classify_run(self.out(), self.res(), 3)[0], "pass")
        self.assertEqual(rc.classify_run(self.out(), self.res(failed=1), 3)[0], "test_fail")
        self.assertEqual(rc.classify_run(self.out(), self.res(cancelled=1), 3)[0], "test_fail")
        self.assertEqual(rc.classify_run(self.out(), self.res(passed=0), 1)[0], "zero_tests")
        self.assertEqual(rc.classify_run(self.out(), self.res(passed=2), 3)[0], "zero_tests")
        self.assertEqual(rc.classify_run(self.out(timeout=True), self.res(), 3)[0], "timeout")
        # Result without the completion marker is never trusted.
        self.assertEqual(rc.classify_run(self.out(), self.res().replace("CRATER_DONE", ""), 3)[0],
                         "missing_marker")
        self.assertEqual(rc.classify_run(self.out(), "", 3)[0], "missing_marker")
        self.assertEqual(rc.classify_run(self.out(-11), "segfault", 3)[0], "runtime_crash")
        self.assertEqual(rc.classify_run(self.out(1), "{undef,[{foo,bar,[],[]}]}", 3)[0], "undef")
        self.assertEqual(rc.classify_run(self.out(1), "Failed to load NIF library", 3)[0], "nif_error")
        self.assertEqual(rc.classify_run(self.out(), self.res(crash="{error,undef}"), 3)[0], "undef")
        ex = "CRATER_RESULT " + json.dumps({"kind": "exunit", "passed": 5, "failed": 0,
                                            "invalid": 1}) + "\nCRATER_DONE\n"
        self.assertEqual(rc.classify_run(self.out(), ex, 1)[0], "test_fail")

    def test_compile_categories_and_signature(self):
        self.assertEqual(rc.classify_compile(self.out(1), "ld.lld: error: undefined symbol"), "link_error")
        self.assertEqual(rc.classify_compile(self.out(1), "beamc: codegen error in foo/2"),
                         "beamc_compile_error")
        self.assertEqual(rc.classify_compile(self.out(1, True), ""), "timeout")
        a = rc.signature("undef", "beamc: missing helper at 0x7f00 in /tmp/a/b.beam line 12")
        b = rc.signature("undef", "beamc: missing helper at 0x1234 in /home/x/c.beam line 99")
        self.assertEqual(a, b)


class OtpAlignmentTests(unittest.TestCase):
    """beamc counts must reproduce the OTP truth run, or the package is not green."""

    otp = {"tests_passed": 120, "tests_total": 120, "tests_skipped": 0}

    def test_skips_instead_of_tests_is_not_pass(self):
        out = {"rc": 0, "timeout": False, "ms": 1, "peak_rss_kb": 1}
        text = "CRATER_RESULT " + json.dumps({"kind": "eunit", "passed": 60, "failed": 0,
                                              "skipped": 60, "cancelled": 0}) + "\nCRATER_DONE\n"
        cat, cnt = rc.classify_run(out, text, 60)
        self.assertEqual(cat, "pass")  # expected_min alone would let it through...
        self.assertEqual(rc.align_with_otp(cat, cnt, self.otp), "count_mismatch")  # ...alignment does not

    def test_alignment(self):
        same = {"tests_passed": 120, "tests_total": 120, "tests_skipped": 0}
        self.assertEqual(rc.align_with_otp("pass", same, self.otp), "pass")
        self.assertEqual(rc.align_with_otp("pass", dict(same, tests_passed=119), self.otp), "count_mismatch")
        self.assertEqual(rc.align_with_otp("pass", dict(same, tests_total=121), self.otp), "count_mismatch")
        self.assertEqual(rc.align_with_otp("pass", dict(same, tests_skipped=1), self.otp), "count_mismatch")
        self.assertEqual(rc.align_with_otp("undef", {}, self.otp), "undef")


class PathTests(unittest.TestCase):
    def test_relative_tool_paths_survive_child_cwd(self):
        """CI passes toolchain/target/beamc relative to the workspace while children run in
        per-package work dirs: run paths are resolved up front."""
        import os
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d / "toolchain").mkdir()
            tool = d / "toolchain" / "beamc"
            tool.write_text("#!/bin/sh\necho fake-beamc-ok\n")
            tool.chmod(0o755)
            (d / "work" / "pkg").mkdir(parents=True)
            old = os.getcwd()
            os.chdir(d)
            try:
                args = type("A", (), {"beamc": "toolchain/beamc", "runtime": "toolchain/libbeamrt.a",
                                      "baseline_beamc": None, "baseline_runtime": None,
                                      "work": "work", "output": "out/s.json", "plan": "p.json"})()
                rc.resolve_run_paths(args)
                for k in ("beamc", "runtime", "work", "output", "plan"):
                    self.assertTrue(Path(getattr(args, k)).is_absolute(), k)
                log = d / "log"
                r = rc.run([args.beamc], d / "work" / "pkg", log, 10)
                self.assertEqual(r["rc"], 0, log.read_text())
                self.assertIn("fake-beamc-ok", log.read_text())
                with self.assertRaises(FileNotFoundError):  # what an unresolved path does
                    rc.run(["toolchain/beamc"], d / "work" / "pkg", log, 10)
            finally:
                os.chdir(old)


class ReportTests(unittest.TestCase):
    plan = {"mode": "ab-compare", "tier": "smoke", "ecosystem": "all",
            "packages": ["a", "b", "c", "d", "e", "f"], "shards": [{"index": 0}, {"index": 1}]}

    def rec(self, pid, eco, base, tgt, status=None):
        return {"id": pid, "ecosystem": eco, "status": status or tgt,
                "baseline": {"status": base, "compile_ms": 100, "stripped_elf_bytes": 1 << 20},
                "target": {"status": tgt, "compile_ms": 90, "stripped_elf_bytes": 1 << 19}}

    def results(self):
        return [self.rec("a", "erlang", "pass", "undef"),
                self.rec("b", "erlang", "undef", "pass"),
                self.rec("c", "elixir", "undef", "test_fail"),
                self.rec("d", "gleam", "pass", "pass"),
                self.rec("e", "gleam", "test_fail", "test_fail"),
                {"id": "f", "ecosystem": "elixir", "status": "adapter_fail"}]

    def test_ab_matrix(self):
        m = report.ab_matrix(self.results())
        self.assertEqual(m, {"regressed": ["a"], "fixed": ["b"], "stage-changed": ["c"],
                             "still-passing": ["d"], "still-failing": ["e"]})

    def test_complete_and_ledger(self):
        res = self.results()
        comp = report.check_complete(self.plan, res)
        md, rep = report.render(self.plan, res, comp, [])
        self.assertEqual(rep["status"], "COMPLETE")
        self.assertEqual(rep["ledger"]["all"]["comparable"], 5)
        self.assertEqual(rep["ledger"]["all"]["adapter_fail"], 1)
        self.assertIn("regressed | 1 | a", md)

    def test_ledger_uses_plan_ecosystems_for_missing(self):
        plan = dict(self.plan, pkg_ecosystems={"a": "erlang", "b": "erlang", "c": "elixir",
                                               "d": "gleam", "e": "gleam", "f": "elixir"})
        res = self.results()[:-1]
        comp = report.check_complete(plan, res)
        _, rep_ = report.render(plan, res, comp, [], {"target_rev": "a" * 40})
        led = rep_["ledger"]
        self.assertEqual(led["elixir"]["missing"], 1)
        for k in ("selected", "missing"):
            self.assertEqual(led["all"][k], sum(led[e][k] for e in report.ECOSYSTEMS), k)
        self.assertEqual(rep_["revs"], {"target_rev": "a" * 40})

    def test_budget_exhausted_is_counted_apart_and_incomplete(self):
        res = self.results()
        res[4] = {"id": "e", "ecosystem": "gleam", "status": "timeout",
                  "detail": "shard_budget_exhausted"}
        comp = report.check_complete(self.plan, res)
        md, rep_ = report.render(self.plan, res, comp, [])
        self.assertEqual(rep_["ledger"]["gleam"]["budget_exhausted"], 1)
        self.assertEqual(rep_["ledger"]["gleam"]["comparable"], 1)
        self.assertEqual(rep_["ledger"]["all"]["fail"], 2)  # a and c; e never ran
        self.assertEqual(rep_["status"], "INCOMPLETE")
        self.assertIn("shard budget exhausted): e", md)
        self.assertFalse(any("e" in c["packages"] for c in rep_["clusters"]))

    def test_missing_and_duplicate_are_incomplete(self):
        res = self.results()[:-1] + [self.results()[0]]
        comp = report.check_complete(self.plan, res)
        self.assertEqual(comp["missing"], ["f"])
        self.assertEqual(comp["duplicate"], ["a"])
        md, rep = report.render(self.plan, res, comp, [])
        self.assertEqual(rep["status"], "INCOMPLETE")
        self.assertIn("INCOMPLETE", md)

    def test_cli_exit_codes(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d / "plan.json").write_text(json.dumps(self.plan))
            s0 = {"shard": 0, "finished": "x", "results": self.results()[:3]}
            s1 = {"shard": 1, "finished": "x", "results": self.results()[3:]}
            (d / "shard-0.json").write_text(json.dumps(s0))
            args = ["--plan", str(d / "plan.json"), "--markdown", str(d / "r.md"),
                    "--json", str(d / "r.json")]
            # Only one of two shards: INCOMPLETE, non-zero.
            self.assertEqual(report.main(args + ["--shards", str(d / "shard-0.json")]), 3)
            (d / "shard-1.json").write_text(json.dumps(s1))
            self.assertEqual(report.main(args + ["--shard-dir", str(d)]), 0)
            self.assertEqual(report.main(args + ["--shard-dir", str(d), "--fail-on-regression"]), 4)
            # A shard that never finished is INCOMPLETE even with every package present.
            s1.pop("finished")
            (d / "shard-1.json").write_text(json.dumps(s1))
            self.assertEqual(report.main(args + ["--shard-dir", str(d)]), 3)


@unittest.skipUnless(shutil.which("erl"), "OTP not on PATH")
class ShardBudgetTests(unittest.TestCase):
    def test_exhausted_budget_records_timeout_and_finishes(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            plan = d / "plan.json"
            self.assertEqual(rc.main(["plan", "--packages", "getopt,gleam_json", "--output", str(plan)]), 0)
            out = d / "shard.json"
            code = rc.main(["run", "--plan", str(plan), "--shard", "0", "--beamc", "/nonexistent",
                            "--runtime", "/nonexistent", "--work", str(d / "w"), "--output", str(out),
                            "--shard-budget-sec", "1", "--min-package-sec", "600"])
            self.assertEqual(code, 0)
            doc = json.loads(out.read_text())
            self.assertIn("finished", doc)
            self.assertEqual(sorted(r["id"] for r in doc["results"]), ["getopt", "gleam_json"])
            self.assertTrue(all(r["status"] == "timeout" and r["detail"] == "shard_budget_exhausted"
                                for r in doc["results"]))


class KernelTests(unittest.TestCase):
    """How the beamc executable gets its kernel: it boots stock OTP."""

    def test_no_kernel_choice(self):
        ap_args = ["run", "--plan", "p", "--beamc", "b", "--runtime", "r", "--work", "w",
                   "--output", "o"]
        with self.assertRaises(SystemExit):
            rc.main(ap_args + ["--kernel", "adapters"])

    def test_boots_init_and_evaluates_what_the_truth_run_does(self):
        self.assertEqual(rc.KERNEL_ENTRY, "init:boot/1")
        argv = rc.run_argv("exe")
        # The script the executable carries, then the same -eval as `erl -noshell -eval`.
        self.assertEqual(argv[:3], ["exe", "-boot", "/__beamrt__/bin/start"])
        self.assertEqual(argv[3:], ["-progname", "erl", "-noshell", "-eval", rc.ENTRY_EVAL])
        self.assertIn("beamc_crater_entry:main([])", rc.ENTRY_EVAL)

    def test_boot_script_is_the_host_installation_s(self):
        class Tools:
            pass
        with tempfile.TemporaryDirectory() as root:
            tools = Tools()
            tools.otp_root = root
            with self.assertRaises(RuntimeError):
                rc.boot_script(tools)
            (Path(root) / "bin").mkdir()
            (Path(root) / "bin" / rc.BOOT_SCRIPT).write_bytes(b"boot")
            self.assertEqual(rc.boot_script(tools), Path(root) / "bin" / rc.BOOT_SCRIPT)


class AdapterUnitTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("erl"), "OTP not on PATH")
    def test_otp_application_closure_uses_package_specs_first(self):
        with tempfile.TemporaryDirectory() as root:
            root = Path(root)
            specs = {
                "package/ebin/fx.app": "{application, fx, [{applications, [direct]}]}.",
                "package/ebin/direct.app": "{application, direct, [{included_applications, ['leaf-app']} ]}.",
                "lib/direct-1/ebin/direct.app": "{application, direct, [{applications, [unrelated]}]}.",
                "lib/leaf-app-1/ebin/leaf-app.app":
                    "{application, 'leaf-app', [{applications, [fx]}, "
                    "{optional_applications, [present, absent]}]}.",
                "lib/present-1/ebin/present.app": "{application, present, []}.",
                "lib/unrelated-1/ebin/unrelated.app": "{application, unrelated, []}.",
            }
            for rel, spec in specs.items():
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(spec)
            tools = rc.Tools(None)
            tools.otp_root = root
            tools.elixir = None
            self.assertEqual(tools.app_closure_dirs([root / "package/ebin"], ["fx"]),
                             [root / "lib/leaf-app-1/ebin", root / "lib/present-1/ebin"])

    def test_eunit_dedup(self):
        lines = ["foo\tx_test", "foo_tests\ty_test", "bar_tests\tz_test", "CRATER_INDEX_DONE"]
        self.assertEqual(rc.eunit_test_modules(lines, None), ["bar_tests", "foo"])
        self.assertEqual(rc.eunit_test_modules(lines, {"bar_tests"}), ["bar_tests"])

    def test_gleam_module_names(self):
        with tempfile.TemporaryDirectory() as d:
            t = Path(d)
            (t / "gleam" / "x").mkdir(parents=True)
            (t / "gleam" / "x" / "dict_test.gleam").write_text("")
            (t / "helper.gleam").write_text("")  # not *_test-named: still discovered
            (t / "ffi_test.erl").write_text("")
            self.assertEqual(rc.gleam_module_names(t), {"gleam@x@dict_test", "helper", "ffi_test"})

    def test_failure_clusters_count_every_failure(self):
        fs = [f"'Elixir.T'.'test {i}': [{{error,undef,[{{logger,add_handler_filter,3}}]}}] line {i}"
              for i in range(600)] + ["m:f/0: {badmatch,<0.12.0>}", "m:g/0: {badmatch,<0.99.0>}"]
        cl = rc.failure_clusters(fs)
        self.assertEqual(sum(g["count"] for g in cl), 602)
        self.assertEqual(cl[0]["count"], 600)
        self.assertEqual(cl[1]["count"], 2)
        self.assertEqual(cl[1]["example"], "m:f/0")

    def test_erl_libs_only_real_app_ebins(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            app = d / "_build" / "test" / "lib" / "fx" / "ebin"
            app.mkdir(parents=True)
            (app / "fx.app").write_text("{application, fx, []}.\n")
            staging = d / "work" / "own_ebin"
            staging.mkdir(parents=True)
            (staging / "fx.app").write_text("{application, fx, []}.\n")
            empty = d / "deps" / "x" / "ebin"
            empty.mkdir(parents=True)
            self.assertEqual(rc.erl_libs([app, staging, empty]), [str(d / "_build" / "test" / "lib")])

    def test_scrubbed_env(self):
        import os
        os.environ["GITHUB_TOKEN"] = "secret"
        os.environ["ACTIONS_RUNTIME_TOKEN"] = "secret"
        try:
            env = rc.scrubbed_env()
            self.assertNotIn("GITHUB_TOKEN", env)
            self.assertNotIn("ACTIONS_RUNTIME_TOKEN", env)
        finally:
            del os.environ["GITHUB_TOKEN"], os.environ["ACTIONS_RUNTIME_TOKEN"]

    def test_timeout_kills_process_group(self):
        with tempfile.TemporaryDirectory() as d:
            log = Path(d) / "log"
            marker = Path(d) / "alive"
            r = rc.run(["sh", "-c", f"(sleep 3; touch {marker}) & sleep 30"], d, log, 1)
            self.assertTrue(r["timeout"])
            import time
            time.sleep(3.5)
            self.assertFalse(marker.exists(), "grandchild survived the group kill")


def have(*tools):
    return all(shutil.which(t) for t in tools)


class FakeArgs:
    pass


ERL_APP = {
    "rebar.config": "{erl_opts, [debug_info]}.\n",
    "src/fx.app.src": '{application, fx, [{vsn, "1"}, {applications, [kernel, stdlib]}]}.\n',
    "src/fx.erl": textwrap.dedent("""\
        -module(fx).
        -export([add/2]).
        add(A, B) -> A + B.
        -ifdef(TEST).
        -include_lib("eunit/include/eunit.hrl").
        inline_test() -> ?assertEqual(3, add(1, 2)).
        -endif.
        """),
}

EX_APP = {
    "mix.exs": textwrap.dedent("""\
        defmodule Fx.MixProject do
          use Mix.Project
          def project, do: [app: :fx, version: "0.1.0", deps: []]
              def application, do: [mod: {Fx.Application, []}]
        end
        """),
    "lib/fx.ex": "defmodule Fx do\n  def add(a, b), do: a + b\nend\n",
    "lib/fx/application.ex": textwrap.dedent("""\
        defmodule Fx.Application do
          use Application
          def start(_, _), do: Supervisor.start_link([], strategy: :one_for_one, name: Fx.Supervisor)
        end
        """),
    # The put_env is a test_helper side effect the suite relies on (replayed by crater).
    "test/test_helper.exs": ('Code.require_file("support/helper.exs", __DIR__)\n'
                             'unless Process.whereis(Fx.Supervisor), do: raise("application not started")\n'
                             'unless :clustered in ExUnit.configuration()[:exclude], do: raise("missing exclusion")\n'
                             'ExUnit.start(exclude: [:slow])\n'
                             'Application.put_env(:fx, :from_helper, 3)\n'),
    "test/support/helper.exs": "defmodule FxHelper do\n  def three, do: 3\nend\n",
}

GLEAM_APP = {
    "gleam.toml": 'name = "fx"\nversion = "1.0.0"\ntarget = "erlang"\n',
    "src/fx.gleam": "pub fn add(a: Int, b: Int) -> Int { a + b }\n",
}


@unittest.skipUnless(have("erl", "erlc"), "OTP not on PATH")
class AntiFalseGreenTests(unittest.TestCase):
    """Real adapters on host OTP: a red test must be red, a lost test must be red."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="crater-test-"))
        self.tools = rc.Tools(FakeArgs())

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def project(self, files: dict) -> Path:
        root = self.tmp / "proj"
        if root.exists():
            shutil.rmtree(root)
        for rel, text in files.items():
            p = root / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
        return root

    def outcome(self, eco, files, expected_min, **manifest):
        root = self.project(files)
        work = self.tmp / "work"
        if work.exists():
            shutil.rmtree(work)
        work.mkdir()
        p = pkg("fx", eco=eco, expected_min_tests=expected_min, **manifest)
        prep = rc.prepare(p, work, self.tools, work / "prep.log", local_src=root)
        self.assertNotIn("error", prep, rc.tail(work / "prep.log"))
        out, text = rc.otp_run(prep, self.tools, work / "otp.log")
        return rc.classify_run(out, text, expected_min)

    def check(self, eco, good, bad, n_good, **manifest):
        cat, cnt = self.outcome(eco, good, n_good, **manifest)
        self.assertEqual(cat, "pass", cnt)
        self.assertEqual(cnt["tests_passed"], n_good)
        cat, cnt = self.outcome(eco, bad, n_good, **manifest)
        self.assertEqual(cat, "test_fail", cnt)
        self.assertEqual(cnt["tests_failed"], 1)
        # Same suite but the manifest expects one more test than exists: red.
        cat, _ = self.outcome(eco, good, n_good + 1, **manifest)
        self.assertEqual(cat, "zero_tests")

    @unittest.skipUnless(have("rebar3"), "rebar3 not on PATH")
    def test_erlang(self):
        tests = ("-module(fx_tests).\n-include_lib(\"eunit/include/eunit.hrl\").\n"
                 "add_test() -> ?assertEqual(4, fx:add(2, 2)).\n"
                 "gen_test_() -> {setup, fun() -> 5 end, fun(_) -> ok end,\n"
                 "    fun(X) -> [?_assertEqual(5, X), ?_assert(true)] end}.\n")
        good = dict(ERL_APP, **{"test/fx_tests.erl": tests})
        bad = dict(ERL_APP, **{"test/fx_tests.erl": tests + "bad_test() -> ?assertEqual(1, fx:add(1, 1)).\n"})
        # inline_test (src, TEST macro) + add_test + 2 generated = 4
        self.check("erlang", good, bad, 4)
        empty = dict(ERL_APP, **{"src/fx.erl": "-module(fx).\n-export([add/2]).\nadd(A, B) -> A + B.\n"})
        self.assertEqual(self.outcome("erlang", empty, 1)[0], "zero_tests")

    @unittest.skipUnless(have("mix", "elixir"), "Elixir not on PATH")
    def test_elixir(self):
        tests = textwrap.dedent("""\
            defmodule FxTest do
              use ExUnit.Case, async: true
              doctest Fx
              test "add", do: assert Fx.add(1, 2) == FxHelper.three()
              test "helper side effect", do: assert Application.get_env(:fx, :from_helper) == 3
              @tag :slow
              test "excluded by test_helper", do: assert false
              @tag :clustered
              test "excluded by manifest", do: assert false
              describe "group" do
                test "two", do: assert Fx.add(1, 1) == 2
              end
            end
            """)
        good = dict(EX_APP, **{"test/fx_test.exs": tests})
        bad = dict(EX_APP, **{"test/fx_test.exs": tests.replace(
            "end\nend\n", "end\n  test \"bad\", do: assert Fx.add(1, 1) == 3\nend\n")})
        exclude_tags = [{"tag": "clustered", "reason": "fixture requiring peer nodes"}]
        self.check("elixir", good, bad, 3, exclude_tags=exclude_tags)
        empty = dict(EX_APP, **{"test/fx_test.exs": "defmodule FxTest do\n  use ExUnit.Case\nend\n"})
        self.assertEqual(self.outcome("elixir", empty, 1, exclude_tags=exclude_tags)[0], "zero_tests")

    @unittest.skipUnless(have("gleam"), "gleam not on PATH")
    def test_gleam(self):
        tests = ("import fx\n"
                 "pub fn add_test() { assert fx.add(1, 2) == 3 }\n"
                 "pub fn helper_fn() { panic as \"never run\" }\n")
        helper = "import fx\npub fn helper_module_test() { assert fx.add(0, 0) == 0 }\n"
        # Gleeunit semantics: any test/ module's public *_test/0 runs, not only *_test files.
        good = dict(GLEAM_APP, **{"test/fx_test.gleam": tests, "test/nested/helper.gleam": helper})
        bad = dict(good, **{"test/fx_test.gleam": tests + "pub fn bad_test() { assert fx.add(1, 1) == 3 }\n"})
        self.check("gleam", good, bad, 2)
        empty = dict(GLEAM_APP, **{"test/fx_test.gleam": "pub fn main() { Nil }\n"})
        self.assertEqual(self.outcome("gleam", empty, 1)[0], "zero_tests")


class HostOtpTests(unittest.TestCase):
    def test_erl_value_ignores_runtime_noise_on_stdout(self):
        # An OTP without libsctp prints an ESOCK warning on stdout at boot.
        with tempfile.TemporaryDirectory() as d:
            erl = Path(d) / "erl"
            erl.write_text(textwrap.dedent("""\
                #!/bin/sh
                printf '=ESOCK WARNING MSG==== 07-Dec-2026 ===\\r\\n'
                printf '[UNIX-ESSIO] Failed open sctp dynamic library: libsctp.so.1\\r\\n'
                printf '\\nCRATER_VALUE</opt/otp/lib/erlang>CRATER_VALUE\\n'
                """))
            erl.chmod(0o755)
            self.assertEqual(rc.erl_value(str(erl), "code:root_dir()"), "/opt/otp/lib/erlang")

    @unittest.skipUnless(have("erl"), "erl not on PATH")
    def test_erl_value_on_the_host(self):
        self.assertTrue(Path(rc.erl_value(shutil.which("erl"), "code:root_dir()"), "lib").is_dir())


class CaveatTests(unittest.TestCase):
    def test_caveats(self):
        self.assertEqual(rc.caveats({"otp": {"test_helper": "ok"}, "target": {}}), [])
        rec = {"otp": {"status": "pass", "first_attempt": {"tests_failed": 2}, "test_helper": "ok"},
               "target": {"test_helper": "{error,undef,[]}"},
               "test_helper_not_replayed": "invalid attribute"}
        self.assertEqual(rc.caveats(rec), ["otp_retried", "test_helper_not_replayed",
                                           "test_helper_failed:target"])

    def test_retried_only_when_the_retry_passed(self):
        rec = {"otp": {"status": "test_fail", "first_attempt": {"tests_failed": 1}}}
        self.assertEqual(rc.caveats(rec), [])

    def test_helper_not_replayed_from_prep_term(self):
        ok = "#{app => fx,test_helper_replayed => true,test_helper_error => nil}"
        self.assertIsNone(rc.helper_not_replayed(ok))
        self.assertIsNone(rc.helper_not_replayed("#{app => fx}"))
        bad = ('#{app => fx,test_helper_replayed => false,'
               'test_helper_error => <<"invalid \\"attr\\"">>}')
        self.assertEqual(rc.helper_not_replayed(bad), 'invalid \\"attr\\"')
        # A message `~p` prints as byte values still flags the package.
        raw = "#{test_helper_replayed => false,test_helper_error => <<226,128,153>>}"
        self.assertEqual(rc.helper_not_replayed(raw), "not replayed")

    def test_report_shows_caveats(self):
        plan = {"mode": "check-only", "tier": "smoke", "ecosystem": "all",
                "packages": ["a"], "shards": [{"index": 0}]}
        res = [{"id": "a", "ecosystem": "elixir", "status": "test_fail", "comparable": True,
                "otp": {"status": "pass"}, "target": {"status": "test_fail"},
                "caveats": ["otp_retried"]}]
        md, _ = report.render(plan, res, report.check_complete(plan, res), [])
        self.assertIn("| otp_retried |", md)
        self.assertIn("Caveats:", md)


class CommonTestTests(unittest.TestCase):
    def test_force_rmtree_removes_read_only_dirs(self):
        with tempfile.TemporaryDirectory() as d:
            ro = Path(d) / "src" / ".erlang.mk" / "ro"
            ro.mkdir(parents=True)
            (ro / "f").write_text("x")
            ro.chmod(0o555)
            rc.force_rmtree(Path(d) / "src")
            self.assertFalse((Path(d) / "src").exists())

    def test_suites_fold_into_one_result(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            fake = d / "runner"
            # Stands in for beamc_ct_runner: a_SUITE finishes, b_SUITE dies mid-way.
            fake.write_text(textwrap.dedent("""\
                #!/bin/sh
                case "$2" in
                a_SUITE)
                  test -f "$3/fixture.txt" || exit 7
                  echo x > "$3/written"
                  printf 'case output without a newline'
                  echo '{beamc_ct,{start,"one"}}' >&2
                  echo '{beamc_ct,{result,"one",pass,ok}}' >&2
                  echo '{beamc_ct,{result,"grp/two",fail,{testcase,error,boom}}}' >&2
                  echo '{beamc_ct,{result,"three",skip,why}}' >&2
                  echo '{beamc_ct,{start,"lost"}}' >&2
                  echo '{beamc_ct,{cleanup_fail,end_per_suite,[],error,x,[]}}' >&2
                  echo '{beamc_ct,done}' >&2;;
                b_SUITE)
                  echo '{beamc_ct,{result,"four",pass,ok}}' >&2
                  exit 1;;
                esac
                """))
            fake.chmod(0o755)
            fake2 = Path(tempfile.mkdtemp()) / "runner"
            shutil.copy(fake, fake2)
            sub = d / "pkg" / "test" / "sub"
            (sub / "a_SUITE_data").mkdir(parents=True)
            (sub / "a_SUITE.erl").write_text("")
            (sub / "a_SUITE_data" / "fixture.txt").write_text("x")
            (d / "w").mkdir()
            prep = {"pdir": d / "pkg", "modules": ["a_SUITE", "b_SUITE"]}
            out, text = rc.ct_run_all(prep, d / "w" / "ct.log", lambda: [fake], None, "otp")
            cat, cnt = rc.classify_run(out, text, 1)
            # Each run writes into its own copy of the data dir.
            self.assertFalse((sub / "a_SUITE_data" / "written").exists())
        self.assertEqual(cat, "test_fail")
        self.assertEqual((cnt["tests_passed"], cnt["tests_failed"], cnt["tests_skipped"]),
                         (2, 3, 1))
        self.assertTrue(cnt["failures"][0].startswith("a_SUITE:grp/two: fail"))
        self.assertEqual(cnt["failures"][1], "a_SUITE:lost: started without a result")
        self.assertIn("b_SUITE: suite did not finish cleanly (exit 1)", cnt["failures"][2])
        self.assertEqual(len(cnt["cleanup_failures"]), 1)
        self.assertEqual(rc.caveats({"otp": cnt}), ["ct_cleanup_failed:otp"])
        # A manifest skip_tests `Suite:case` entry is a skip on both engines.
        with tempfile.TemporaryDirectory() as d2:
            d2 = Path(d2)
            (d2 / "w").mkdir()
            (d2 / "pkg").mkdir()
            prep = {"pdir": d2 / "pkg", "modules": ["b_SUITE"], "ct_skip": {"b_SUITE:four"}}
            out, text = rc.ct_run_all(prep, d2 / "w" / "ct.log", lambda: [fake2], None, "otp")
            _, cnt2 = rc.classify_run(out, text, 1)
        self.assertEqual((cnt2["tests_passed"], cnt2["tests_skipped"]), (0, 1))
        # ... also when the skipped case started and never reported a result.
        with tempfile.TemporaryDirectory() as d3:
            d3 = Path(d3)
            (d3 / "w").mkdir()
            (d3 / "pkg" / "test" / "a_SUITE_data").mkdir(parents=True)
            (d3 / "pkg" / "test" / "a_SUITE.erl").write_text("")
            (d3 / "pkg" / "test" / "a_SUITE_data" / "fixture.txt").write_text("x")
            prep = {"pdir": d3 / "pkg", "modules": ["a_SUITE"], "ct_skip": {"a_SUITE:lost"}}
            out, text = rc.ct_run_all(prep, d3 / "w" / "ct.log", lambda: [fake2], None, "otp")
            _, cnt3 = rc.classify_run(out, text, 1)
        self.assertFalse([f for f in cnt3["failures"] if "lost" in f])
        # "three" reports a skip itself; "lost" is the manifest skip.
        self.assertEqual(cnt3["tests_skipped"], 2)

    def test_native_ct_run_leaves_out_skipped_suites(self):
        class T:
            make, rebar3 = "/usr/bin/make", "/usr/bin/rebar3"
            need = rc.Tools.need
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d / "erlang.mk").write_text("")
            (d / "Makefile").write_text("PROJECT = x\ninclude erlang.mk\n")
            (d / "test").mkdir()
            for s in ("a", "b", "upgrade"):
                (d / "test" / f"{s}_SUITE.erl").write_text("")
            p = pkg("x", runner="ct")
            self.assertEqual(rc.native_cmd(p, d, T()), ["/usr/bin/make", "ct"])
            # Per-case skips cannot be expressed to `make ct`; whole suites can.
            p["skip_tests"] = [{"test": "a_SUITE:one", "reason": "r"}]
            self.assertEqual(rc.native_cmd(p, d, T()), ["/usr/bin/make", "ct"])
            p["skip_tests"].append({"test": "upgrade_SUITE", "reason": "r"})
            self.assertEqual(rc.native_cmd(p, d, T()), ["/usr/bin/make", "ct", "CT_SUITES=a b"])
            p["runner"] = "eunit"
            self.assertEqual(rc.native_cmd(p, d, T()), ["/usr/bin/make", "eunit"])

    def test_missing_tool_is_named(self):
        class T:
            make = rebar3 = None
            need = rc.Tools.need
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d / "erlang.mk").write_text("")
            (d / "Makefile").write_text("include erlang.mk\n")
            with self.assertRaisesRegex(RuntimeError, "`make` is not on PATH"):
                rc.native_cmd(pkg("x", runner="ct"), d, T())

    def test_erlang_mk_detection(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d / "erlang.mk").write_text("")
            (d / "Makefile").write_text("PROJECT = ranch\ninclude erlang.mk\n")
            self.assertTrue(rc.is_erlang_mk(d))
            self.assertEqual(rc.app_name_erlang(d), "ranch")
            (d / "Makefile").write_text("PROJECT = ranch\n"
                                        "CT_OPTS += -pa test -ct_hooks ranch_ct_hook [] # x\n"
                                        "#CT_OPTS += -ct_hooks other []\ninclude erlang.mk\n")
            self.assertEqual(rc.ct_hooks_of(d), ["ranch_ct_hook"])
            ev = rc.ct_eval(["ranch_ct_hook"])
            self.assertIn("'ranch_ct_hook':init('ranch_ct_hook', [])", ev)
            # As in Common Test, the hooks run before the suite is loaded.
            self.assertLess(ev.index("'ranch_ct_hook':init("),
                            ev.index("code:ensure_loaded(list_to_atom(lists:nth(2, Args)))"))
            (d / "Makefile").write_text("PROJECT = x\n")
            self.assertFalse(rc.is_erlang_mk(d))

    def test_manifest_accepts_ct_only_for_erlang(self):
        rc.validate_manifest([pkg("a", runner="ct")])
        with self.assertRaises(rc.ManifestError):
            rc.validate_manifest([pkg("b", eco="elixir", runner="ct")])


if __name__ == "__main__":
    unittest.main()
