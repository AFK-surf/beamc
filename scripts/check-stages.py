#!/usr/bin/env python3
"""Keep crates/beamc-core/src/build_mode.rs and proofs/scoreboard/STAGES.tsv equal.

* Every `pub const OPT_* / LOWER_*: u32` stage id has exactly one row, with the same name, and
  every row names such a constant (`OPT_STAGE_END` is not a stage).
* `stage_proven` (what plain `--certified` runs) lists exactly the rows whose `proof` is not `-`,
  each as `stage == NAME` in its body.
* `stage_gated` (what `opt::optimize_certified` runs with `CERTIFIED_OPT`) lists exactly the rows
  whose `gate` is not `none`, the same way.
* Every `proof` names a theorem that exists under proofs/: `theorem <last component>` inside
  `namespace <the rest>` (or the full name declared as is).

Static, no Lean: run by the Rust CI (`check` job). Exit 1 with the differences.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RS = os.path.join(ROOT, "crates/beamc-core/src/build_mode.rs")
TSV = os.path.join(ROOT, "proofs/scoreboard/STAGES.tsv")
PROOFS = os.path.join(ROOT, "proofs")
GATES = {"checker", "same_cfg", "none"}

errors = []


def fn_body(src, name):
    m = re.search(r"pub fn %s\s*\([^)]*\)\s*->\s*bool\s*\{" % name, src)
    if not m:
        errors.append("build_mode.rs: no `pub fn %s(..) -> bool`" % name)
        return ""
    i, depth = m.end(), 1
    while depth and i < len(src):
        depth += {"{": 1, "}": -1}.get(src[i], 0)
        i += 1
    return src[m.end():i - 1]


def listed(body):
    return set(re.findall(r"\bstage\s*==\s*([A-Z][A-Z0-9_]*)", body))


def theorem_exists(full):
    ns, _, last = full.rpartition(".")
    decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?theorem\s+(\S+)", re.M)
    for d, _, files in os.walk(PROOFS):
        if "/.lake" in d or "/.deps" in d:
            continue
        for f in files:
            if not f.endswith(".lean"):
                continue
            text = open(os.path.join(d, f), encoding="utf-8").read()
            if last not in text:
                continue
            spaces = []
            for line in text.splitlines():
                m = re.match(r"\s*namespace\s+(\S+)", line)
                if m:
                    spaces.append(m.group(1))
                    continue
                m = re.match(r"\s*end\s+(\S+)\s*$", line)
                if m and spaces and spaces[-1] == m.group(1):
                    spaces.pop()
                    continue
                m = decl.match(line)
                if m:
                    cur = ".".join(spaces)
                    name = m.group(1)
                    if (cur + "." + name if cur else name) == full:
                        return True
    return False


def main():
    src = open(RS, encoding="utf-8").read()
    consts = {n: int(v) for n, v in re.findall(r"pub const ((?:OPT|LOWER)_[A-Z0-9_]+): u32 = (\d+);", src)}
    consts.pop("OPT_STAGE_END", None)
    rows = {}
    for ln, line in enumerate(open(TSV, encoding="utf-8"), 1):
        line = line.rstrip("\n")
        if not line or line.startswith("#") or line.startswith("stage_id\t"):
            continue
        cols = line.split("\t")
        if len(cols) != 4:
            errors.append("STAGES.tsv:%d: want 4 tab-separated columns" % ln)
            continue
        sid, name, gate, proof = cols
        if name in rows:
            errors.append("STAGES.tsv:%d: %s listed twice" % (ln, name))
        if gate not in GATES:
            errors.append("STAGES.tsv:%d: gate %r not one of %s" % (ln, gate, sorted(GATES)))
        if name not in consts:
            errors.append("STAGES.tsv:%d: %s is not a stage constant of build_mode.rs" % (ln, name))
        elif str(consts[name]) != sid:
            errors.append("STAGES.tsv:%d: %s is %d in build_mode.rs, %s here" % (ln, name, consts[name], sid))
        rows[name] = (gate, proof)
    for n in sorted(set(consts) - set(rows)):
        errors.append("build_mode.rs: stage %s (%d) has no STAGES.tsv row" % (n, consts[n]))
    for fn, want in (("stage_proven", {n for n, (_, p) in rows.items() if p != "-"}),
                     ("stage_gated", {n for n, (g, _) in rows.items() if g != "none"})):
        have = listed(fn_body(src, fn))
        for n in sorted(have - want):
            errors.append("%s lists %s, which STAGES.tsv does not" % (fn, n))
        for n in sorted(want - have):
            errors.append("STAGES.tsv puts %s in %s, which does not list it" % (n, fn))
    for n, (_, p) in sorted(rows.items()):
        if p != "-" and not theorem_exists(p):
            errors.append("STAGES.tsv: %s: no `theorem` %s under proofs/" % (n, p))
    if errors:
        print("\n".join("check-stages: " + e for e in errors))
        return 1
    print("check-stages: %d stages, %d proven, %d gated: build_mode.rs and STAGES.tsv agree"
          % (len(rows), sum(p != "-" for _, p in rows.values()), sum(g != "none" for g, _ in rows.values())))
    return 0


if __name__ == "__main__":
    sys.exit(main())
