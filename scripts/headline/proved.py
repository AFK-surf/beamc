#!/usr/bin/env python3
"""Which stages are proved, decided mechanically from the proofs at this commit.

usage: proved.py <repo> <out.json>
env:   HEADLINE_PROOFS=1  build the proofs here and check them (needs `lake` and the proofs
                          build); otherwise nothing is checked and every row is unproved.
       HEADLINE_PROVED_JSON=<file>  take the rows from a proved.json this script wrote with
                          HEADLINE_PROOFS=1 on another machine (the Lean gate's runner, on the tree
                          it built). Used only when its `tree` is this checkout's tree and its
                          `statement_sha256` is this checkout's; anything else counts as unproved
                          and `pending`. HEADLINE_PROVED_JSON=pending: the runner has none yet.
       BEAMC_TREE=<tree sha>  this checkout's tree when it is not a git work tree (in a git work
                          tree git's answer is used; a different BEAMC_TREE makes it pending).

The rows come from `proofs/BeamcProofs/Top/General.stages.tsv`, maintained with the statements
(columns: stage, lemma, statement, rust, obligation). A row is proved only when, at this commit,
`example : <statement> := @<lemma>` type-checks and `#print axioms <lemma>` lists only propext,
Classical.choice and Quot.sound. A stage is proved only when all of its rows are. The headline
may be non-zero only when the `headline` row (`endToEnd_all`, the end-to-end statement with
program-independent premises only, lead's D3 12-12) is proved. Rows are read
as they come (the table grows); nothing here depends on how many there are. Anything
missing (the table, a constant, the build) counts as unproved: fail closed.

The table's text is never trusted as Lean: both columns must be qualified names, the statement a
`Stmt.*` definition of `General.lean`, and the headline row is fixed here
(`endToEnd_all : Stmt.endToEnd`). A row that breaks this is unproved.

The headline statement's own text is pinned too: `STATEMENT_SHA256` is the sha256 of the
`def Stmt.endToEnd` block in `General.lean` (the `def` line through the last indented line after
it). When the text differs (the statement changed, weaker or not) the headline row is unproved
until the pin is changed here, in a reviewed commit. The pin covers that block's text only, not
the definitions it names.
"""
import hashlib, json, os, re, subprocess, sys, tempfile

repo, out_path = sys.argv[1:3]
TABLE = "proofs/BeamcProofs/Top/General.stages.tsv"
MODULE = "BeamcProofs.Top.General"
SOURCE = "proofs/BeamcProofs/Top/General.lean"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
STMT = MODULE + ".Stmt."
HEADLINE = (MODULE + ".endToEnd_all", STMT + "endToEnd")
CLEAN = {"propext", "Classical.choice", "Quot.sound"}
STATEMENT_SHA256 = "ed1494751b76aeb4f024337d37cce59d8d94f15e2644c4fddac49957f703289b"  # Stmt.endToEnd at main 8069d5fc


def statement_sha256(src):
    m = re.search(r"^def Stmt\.endToEnd : Prop :=\n(?:[ \t]+.*\n|\n(?=[ \t]))*", src, re.M)
    return hashlib.sha256(m.group(0).rstrip().encode()).hexdigest() if m else None


def tree_of(repo):
    """The checkout's tree from git; BEAMC_TREE only when git has none (a synced copy).
    Both present and different: None, so nothing is matched against it."""
    p = subprocess.run(["git", "-C", repo, "rev-parse", "HEAD^{tree}"], capture_output=True, text=True)
    git = p.stdout.strip() if p.returncode == 0 else None
    env = os.environ.get("BEAMC_TREE") or None
    if git and env and git != env:
        EXTRA["tree_conflict"] = f"BEAMC_TREE {env} differs from the checkout's tree {git}"
        return None
    return git or env


EXTRA = {}


def done(rows, reason):
    for r in rows:
        r.pop("ok", None)
    stages = {}
    for r in rows:
        stages.setdefault(r["stage"], []).append(r)
    json.dump({
        "table": TABLE,
        "checked": reason is None,
        "reason": reason,
        "headline_proved": bool(stages.get("headline")) and all(r["proved"] for r in stages["headline"]),
        "stages": {s: all(r["proved"] for r in rs) for s, rs in stages.items()},
        "rows": rows,
        **EXTRA,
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
EXTRA["tree"] = tree_of(repo)
EXTRA["statement_sha256"] = statement_sha256(src)
EXTRA["statement_pinned"] = EXTRA["statement_sha256"] == STATEMENT_SHA256
for r in rows:
    lemma, stmt = r["lemma"], r["statement"]
    if not (NAME.fullmatch(lemma) and NAME.fullmatch(stmt)):
        r["why"] = "malformed row: lemma and statement must be qualified Lean names"
    elif not (stmt.startswith(STMT) and re.search(
            rf"^def Stmt\.{re.escape(stmt[len(STMT):])} : Prop :=", src, re.M)):
        r["why"] = f"malformed row: the statement is not a Stmt.* definition of {SOURCE}"
    elif r["stage"] == "headline" and (lemma, stmt) != HEADLINE:
        r["why"] = "malformed row: the headline row must be {} : {}".format(*HEADLINE)
    elif r["stage"] == "headline" and not EXTRA["statement_pinned"]:
        r["why"] = (f"the text of Stmt.endToEnd (sha256 {EXTRA['statement_sha256']}) is not the pinned "
                    f"statement ({STATEMENT_SHA256}): change STATEMENT_SHA256 in a reviewed commit")
    else:
        r["ok"] = True
given = os.environ.get("HEADLINE_PROVED_JSON")
if given:
    EXTRA["pending"] = True
    if given == "pending":
        done(rows, "pending: the Lean gate has not checked the proofs of this tree yet")
    try:
        g = json.load(open(given))
    except Exception as e:
        done(rows, f"pending: HEADLINE_PROVED_JSON unreadable ({type(e).__name__})")
    if EXTRA.get("tree_conflict"):
        done(rows, "pending: " + EXTRA["tree_conflict"])
    if not g.get("checked") or g.get("tree") != EXTRA["tree"] or not EXTRA["tree"]:
        done(rows, f"pending: HEADLINE_PROVED_JSON is for tree {g.get('tree')}, not {EXTRA['tree']}, or unchecked")
    if g.get("statement_sha256") != EXTRA["statement_sha256"]:
        done(rows, "pending: HEADLINE_PROVED_JSON checked another Stmt.endToEnd text")
    EXTRA["pending"] = False
    EXTRA["checked_by"] = "HEADLINE_PROVED_JSON"
    theirs = {(x["stage"], x["lemma"], x["statement"]): x for x in g.get("rows", [])}
    for r in rows:
        x = theirs.get((r["stage"], r["lemma"], r["statement"]))
        if r.pop("ok", False) and x is not None:
            r["proved"], r["why"] = x.get("proved") is True, str(x.get("why", ""))[:300]
        elif x is None and r["why"] == "not checked":
            r["why"] = "not in HEADLINE_PROVED_JSON"
    done(rows, None)
if os.environ.get("HEADLINE_PROOFS") != "1":
    done(rows, "proofs not checked here (HEADLINE_PROOFS=1 builds and checks them)")

proofs = os.path.join(repo, "proofs")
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
