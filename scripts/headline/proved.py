#!/usr/bin/env python3
"""Which stages are proved, decided mechanically from the proofs at this commit.

usage: proved.py <repo> <out.json>
env:   HEADLINE_PROOFS=1  build the proofs here and check them (needs `lake` and the proofs
                          build); otherwise nothing is checked and every row is unproved.
       BEAMC_SHA=<commit> the commit `repo` holds when it is not a git work tree
out:   <out.json> with `repo_sha`: `run.sh` takes a file made elsewhere (HEADLINE_PROVED, e.g.
       the merge gate's, which has the proofs built) only for the same commit.

The rows come from `proofs/BeamcProofs/Top/General.stages.tsv`, maintained with the statements
(columns: stage, lemma, statement, rust, obligation). A row is proved only when, at this commit,
`example : <statement> := @<lemma>` type-checks and `#print axioms <lemma>` lists only propext,
Classical.choice and Quot.sound. A stage is proved only when all of its rows are. The headline
may be non-zero only when the `headline` row is proved, and that row is fixed here: the
end-to-end theorem `endToEnd_all : Stmt.endToEnd` (V5), whose only premises are the fixed
production pipeline and runtime-model clauses that mention no program (`InFragmentAll`,
`LinkAgrees` are derived from the certified build accepting, not assumed). Rows are read
as they come (the table grows); nothing here depends on how many there are. Anything
missing (the table, a constant, the build) counts as unproved: fail closed.

The table's text is never trusted as Lean: both columns must be qualified names, the statement a
`Stmt.*` definition of `General.lean`, and the headline row is fixed here
(`endToEnd_all : Stmt.endToEnd`). A row that breaks this is unproved.
"""
import json, os, re, subprocess, sys, tempfile

repo, out_path = sys.argv[1:3]
TABLE = "proofs/BeamcProofs/Top/General.stages.tsv"
MODULE = "BeamcProofs.Top.General"
SOURCE = "proofs/BeamcProofs/Top/General.lean"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
STMT = MODULE + ".Stmt."
HEADLINE = (MODULE + ".endToEnd_all", STMT + "endToEnd")
CLEAN = {"propext", "Classical.choice", "Quot.sound"}


def repo_sha():
    if os.environ.get("BEAMC_SHA"):
        return os.environ["BEAMC_SHA"]
    g = subprocess.run(["git", "rev-parse", "HEAD"], cwd=repo, capture_output=True, text=True)
    if g.returncode != 0:
        return None
    d = subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=repo,
                       capture_output=True, text=True)
    return g.stdout.strip() + ("-dirty" if d.stdout.strip() else "")


def done(rows, reason):
    for r in rows:
        r.pop("ok", None)
    stages = {}
    for r in rows:
        stages.setdefault(r["stage"], []).append(r)
    json.dump({
        "repo_sha": repo_sha(),
        "table": TABLE,
        "checked": reason is None,
        "reason": reason,
        "headline_proved": bool(stages.get("headline")) and all(r["proved"] for r in stages["headline"]),
        "stages": {s: all(r["proved"] for r in rs) for s, rs in stages.items()},
        "rows": rows,
    }, open(out_path, "w"), indent=1)
    sys.exit(0)


path = os.path.join(repo, TABLE)
if not os.path.exists(path):
    done([], f"{TABLE} is not in this commit")
rows = []
for line in open(path):
    if line.startswith("#") or not line.strip():
        continue
    cols = line.rstrip("\n").split("\t")
    if len(cols) < 5:
        sys.exit(f"proved: {TABLE}: expected 5 columns: {line!r}")
    rows.append({"stage": cols[0], "lemma": cols[1], "statement": cols[2], "rust": cols[3],
                 "obligation": cols[4], "proved": False, "why": "not checked"})
if not any(r["stage"] == "headline" for r in rows):
    done(rows, f"{TABLE} has no headline row")
src = open(os.path.join(repo, SOURCE)).read() if os.path.exists(os.path.join(repo, SOURCE)) else ""
for r in rows:
    lemma, stmt = r["lemma"], r["statement"]
    if not (NAME.fullmatch(lemma) and NAME.fullmatch(stmt)):
        r["why"] = "malformed row: lemma and statement must be qualified Lean names"
    elif not (stmt.startswith(STMT) and re.search(
            rf"^def Stmt\.{re.escape(stmt[len(STMT):])} : Prop :=", src, re.M)):
        r["why"] = f"malformed row: the statement is not a Stmt.* definition of {SOURCE}"
    elif r["stage"] == "headline" and (lemma, stmt) != HEADLINE:
        r["why"] = "malformed row: the headline row must be {} : {}".format(*HEADLINE)
    else:
        r["ok"] = True
if os.environ.get("HEADLINE_PROOFS") != "1":
    done(rows, "proofs not checked here (HEADLINE_PROOFS=1 builds and checks them)")

proofs = os.path.join(repo, "proofs")
# Kernel checks switched off anywhere in the proofs would let `#print axioms` vouch for an
# unchecked declaration: then nothing counts.
for d, _, files in os.walk(proofs):
    if "/.lake" in d or "/.deps" in d:
        continue
    for n in files:
        if n.endswith(".lean") and "skipKernelTC" in open(os.path.join(d, n), errors="replace").read():
            done(rows, f"{os.path.relpath(os.path.join(d, n), repo)} turns off kernel checks (skipKernelTC)")
b = subprocess.run(["lake", "build", MODULE], cwd=proofs, capture_output=True, text=True)
if b.returncode != 0:
    for r in rows:
        if r.get("ok"):
            r["why"] = f"lake build {MODULE} failed"
    done(rows, f"lake build {MODULE} failed: {(b.stderr or b.stdout).strip().splitlines()[-1:]}")
lines = [f"import {MODULE}"]
where = {}
for i, r in enumerate(rows):
    if not r.get("ok"):
        continue
    lines.append(f"example : {r['statement']} := @{r['lemma']}")
    where[len(lines)] = i
    lines.append(f"#print axioms {r['lemma']}")
with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=proofs, delete=False) as f:
    f.write("\n".join(lines) + "\n")
    check = f.name
try:
    p = subprocess.run(["lake", "env", "lean", check], cwd=proofs, capture_output=True, text=True)
finally:
    os.unlink(check)
out = p.stdout + p.stderr
if p.returncode != 0 and not re.search(r":\d+:\d+: error", out):
    for r in rows:
        if r.get("ok"):
            r["why"] = f"lean exited {p.returncode} without a located error"
    done(rows, f"lean exited {p.returncode} without a located error")
bad = set()
for m in re.finditer(r":(\d+):\d+: error", out):
    ln = int(m.group(1))
    if ln in where:
        bad.add(where[ln])
    elif ln - 1 in where:  # the `#print axioms` line after it
        bad.add(where[ln - 1])
    else:
        done(rows, f"unexpected error at line {ln} of the check file")
for i, r in enumerate(rows):
    if not r.pop("ok", False):
        continue
    if i in bad:
        r["why"] = "does not type-check against its statement (or the constant is missing)"
        continue
    name = re.escape(r["lemma"])
    m = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", out)
    if m:
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = sorted(axioms - CLEAN)
        r["proved"] = not extra
        r["why"] = "proved" if not extra else "depends on " + ", ".join(extra)
    elif re.search(rf"'{name}' does not depend on any axioms", out):
        r["proved"], r["why"] = True, "proved"
    else:
        r["why"] = "no #print axioms output"
done(rows, None)
