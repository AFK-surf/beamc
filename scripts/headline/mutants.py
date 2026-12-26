#!/usr/bin/env python3
"""Mutation escapes of two stage checkers, for the headline (`run.sh`).

usage: mutants.py <selection.json> <lower_rt.log> <lower_rt exit code> <modules>
  writes mutants.json on stdout; exits non-zero (not measured) when either input is not exactly
  what its producer writes.

- selection: `selection-mutants --target linux-x86_64` on the headline's .beam files (one JSON
  line): every op of every function `linear_check` accepts, mutated; `escapes` are accepted
  mutants not proved equivalent; `undecided` are the accepted ones of a function the tool cannot
  run symbolically (a runtime call it has no model of, ..), which it can call neither. Before
  `undecided` was counted apart, `escapes` held both.
- lower_rt: the test `stackmap_checker_mutants_corpus` (beamc-driver) over the same OTP's
  lib/*/ebin directories: safepoint tables and liveness certificates of each function, mutated
  (sampled: at most PER_CLASS = 64 mutants per class per function, by stride), checked again by
  `verify_lower_rt`; `missed` are mutants it accepts. Its modules plus the ones it skips (lift or
  opt fails) must be the headline's <modules>. The test asserts `missed == 0`, so it
  exits non-zero exactly when missed > 0; any other exit is not a measurement.
"""
import json, re, sys

sel_p, log_p, rc, want_modules = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])


def fail(msg):
    sys.exit(f"mutants: {msg}")


lines = [l for l in open(sel_p) if l.strip()]
if len(lines) != 1:
    fail(f"{sel_p}: {len(lines)} lines, expected one (--target linux-x86_64)")
sel = json.loads(lines[0])
if sel.get("target") != "linux-x86_64" or not isinstance(sel.get("escapes"), int):
    fail(f"{sel_p}: not a linux-x86_64 selection-mutants result")
if not isinstance(sel.get("undecided"), int) or sum(sel.get("undecided_by_reason", {}).values()) != sel["undecided"]:
    fail(f"{sel_p}: no count of undecided mutants, or its reasons do not add up to it")
if not sel.get("accepted") or not sel.get("mutants"):
    fail(f"{sel_p}: no accepted function or no mutants")

log = open(log_p, errors="replace").read()
REPORT = re.compile(
    r"^modules (\d+) \(skipped before lower_rt: (\d+)\), functions (\d+), safepoints (\d+), "
    r"roots (\d+), mutants (\d+), missed (\d+), certificate additions accepted (\d+)/(\d+), "
    r"verify time (.+)$", re.M)
found = REPORT.findall(log)
if len(found) != 1:
    fail(f"{log_p}: {len(found)} stackmap_checker_mutants_corpus report lines, expected one")
f = found[0]
keys = ("modules", "modules_skipped", "functions", "safepoints", "roots", "mutants", "missed",
        "certificate_additions_accepted", "certificate_additions")
lrt = {k: int(v) for k, v in zip(keys, f[:9])}
lrt["verify_time"] = f[9]
if (rc == 0) != (lrt["missed"] == 0):
    fail(f"{log_p}: exit {rc} with missed {lrt['missed']}")
if lrt["mutants"] == 0:
    fail(f"{log_p}: no mutants")
if lrt["modules"] + lrt["modules_skipped"] != want_modules:
    fail(f"{log_p}: {lrt['modules']} modules + {lrt['modules_skipped']} skipped, expected {want_modules}")
lrt["missed_examples"] = re.findall(r"^  missed: (.*)$", log, re.M)

json.dump({
    "selection": {
        "checker": "linear_check (mach_verify::linear)",
        "build": "certified (beamc_bench::headline::census selection)",
        "escapes": sel["escapes"],
        "undecided": sel["undecided"],
        "undecided_by_reason": sel["undecided_by_reason"],
        "definition": "accepted mutants of the final Mach of every function linear_check accepts "
                      "(op deleted / operand changed / jump retargeted / swapped), not proved "
                      "equivalent to the original; undecided: the accepted mutants of a function "
                      "that the equivalence check cannot run",
        "result": sel,
    },
    "lower_rt": {
        "checker": "verify_lower_rt (safepoint tables and liveness certificates)",
        "build": "production lower_rt, module by module (stackmap_checker_mutants_corpus)",
        "escapes": lrt["missed"],
        "definition": "mutated safepoint tables / liveness certificates the checker accepts; sampled "
                      "(at most 64 mutants per class per function, by stride), not exhaustive; "
                      "modules_skipped (lift or opt fails) are not measured",
        "result": lrt,
    },
}, sys.stdout, ensure_ascii=False, indent=1)
print()
