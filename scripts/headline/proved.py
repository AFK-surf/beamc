#!/usr/bin/env python3
"""Which stages are proved, decided mechanically from the proofs at this commit.

usage: proved.py <repo> <out.json>
       proved.py --targets <repo>   (the modules the check imports, one per line; no build)
env:   HEADLINE_PROOFS=1  build the proofs here and check them (needs `lake` and the proofs
                          build); otherwise nothing is checked and every row is unproved.
       HEADLINE_PROVED_JSON=<file>  take the rows from a proved.json this script wrote with
                          HEADLINE_PROOFS=1 on another machine (the Lean gate's runner, on the tree
                          it built). Used only when its `tree` is this checkout's tree, its
                          `closure_sha256` is the pinned one and its `deps` say every dependency
                          was the one pinned here; anything else counts as unproved
                          and `pending`. HEADLINE_PROVED_JSON=pending: the runner has none yet.
       HEADLINE_TREE=<tree sha>  this checkout's tree when it is not a git work tree (in a git work
                          tree git's answer is used; a different HEADLINE_TREE makes it pending).
                          BEAMC_TREE, its old name, is still read (run.sh moves it to HEADLINE_TREE).

The rows come from `proofs/BeamcProofs/Top/General.stages.tsv`, maintained with the statements
(columns: stage, lemma, statement, rust, obligation). A row is proved only when, at this commit,
`example : <statement> := @<lemma>` type-checks and `#print axioms <lemma>` lists only propext,
Classical.choice and Quot.sound. A stage is proved only when all of its rows are. The headline
may be non-zero only when the `headline` row (`endToEnd_all`, the end-to-end statement with
program-independent premises only, lead's D3 12-12) is proved. Rows are read
as they come (the table grows); nothing here depends on how many there are. Anything
missing (the table, a constant, the build) counts as unproved: fail closed.

Before the build, `proofs/scripts/check-deps.py` checks that the installed Lean dependencies are the
pinned ones, file by file; its result is `deps` in proved.json. When they are not, or it cannot tell,
nothing is built, proved.json says `checked: false`, and the exit status is 1.

The table's text is never trusted as Lean: both columns must be qualified names, the statement a
`Stmt.*` definition of `General.lean`, and the headline row is fixed here
(`endToEnd_all : Stmt.endToEnd`). A row that breaks this is unproved.

What the headline statement means is pinned: `CLOSURE_SHA256` is the sha256 of the constant
closure of `Stmt.endToEnd`, read in Lean (the same `lean` run as the rows, `CLOSURE_LEAN`): from
`Stmt.endToEnd`, every constant its type or value names, transitively, through everything under
`BeamcProofs` and `BeamcCore` (the walk stops at Lean / Mathlib / Aeneas). Every constant reached
is printed except those of the modules Aeneas wrote (`extracted_modules`: the code extracted from
Rust, which is what is verified and moves with the Rust): the hand-written specification
(`BeamcProofs`) and the hand-written trusted models under `BeamcCore` (`*External`, the
orchestration glue, the Rust std models), including those reached only through extracted code.
Each constant gives one line: its name, kind (inductives with their parameters, indices and constructors), type and, for a definition, its
value (theorems, opaques and axioms by type only), as Lean prints the terms. The lines are
sorted and hashed. Any change in that closure (the statement's text, `LoadsImage`, a field of a
structure it names, an ISA semantics definition it reaches) makes the headline row unproved
until the pin is changed here in a reviewed commit, like a change of the statement. The closure's
constants and their own hashes are in proved.json (`closure`), so a re-pin can be reviewed by
name. Terms are printed raw (`Expr.dbgToString`, no delaborator or pp options): a new Lean
toolchain changes every line, and the pin then fails loudly until re-pinned.
"""
import hashlib, json, os, re, subprocess, sys, tempfile, time

# `--targets <repo>`: print the modules the check imports (MODULE and the modules declaring the
# rows' lemmas), one per line on stdout, and nothing else; no build. The Lean gate's runner adds them
# to its own build so they are compiled in that one parallel build, not here one at a time.
TARGETS = sys.argv[1:2] == ["--targets"]
repo, out_path = (sys.argv[2], None) if TARGETS else tuple(sys.argv[1:3])
TABLE = "proofs/BeamcProofs/Top/General.stages.tsv"
MODULE = "BeamcProofs.Top.General"
SOURCE = "proofs/BeamcProofs/Top/General.lean"
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")
STMT = MODULE + ".Stmt."
HEADLINE = (MODULE + ".endToEnd_all", STMT + "endToEnd")
CLEAN = {"propext", "Classical.choice", "Quot.sound"}
CLOSURE_SHA256 = "7b7506e06e22e24466532c5692384766cac6061e5041f346f4bbdd8379dae896"  # 2977 constants, gate pin for train 8df3fcb173 on main b2ad37cb
CLOSURE_LEAN = r"""open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let extracted : NameSet := #[EXTRACTED].foldl (·.insert ·) {}
  -- walked: BeamcProofs and BeamcCore; printed: all of them but Aeneas's output
  let modOf (n : Name) : CoreM (Option Name) := findModuleOf? n
  let inScope (n : Name) : CoreM Bool := do
    match ← modOf n with
    | none => pure true
    | some m => pure (m.getRoot == `BeamcProofs || m.getRoot == `BeamcCore)
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`ROOT]
  let mut out : Array String := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => out := out.push s!"CLOSURE {n.toString.quote} \"missing\""
    | some ci =>
      let (kind, val?, more) : String × Option Expr × Array Name := match ci with
        | .defnInfo d => ("def", some d.value, #[])
        | .inductInfo i => (s!"inductive {i.numParams} {i.numIndices} {i.ctors}", none, i.ctors.toArray)
        | .ctorInfo c => (s!"ctor {c.induct} {c.cidx} {c.numParams} {c.numFields}", none, #[])
        | .thmInfo _ => ("theorem", none, #[])
        | .opaqueInfo _ => ("opaque", none, #[])
        | .axiomInfo _ => ("axiom", none, #[])
        | .quotInfo _ => ("quot", none, #[])
        | .recInfo _ => ("rec", none, #[])
      let deps := ci.type.getUsedConstants ++ (match val? with | some v => v.getUsedConstants | none => #[]) ++ more
      for d in deps do
        if !seen.contains d && (← inScope d) then todo := todo.push d
      let printed ← match ← modOf n with
        | some m => pure !(extracted.contains m)
        | none => pure true
      if printed then
        let v := match val? with | some e => toString e | none => ""
        out := out.push s!"CLOSURE {n.toString.quote} {kind.quote} {(toString ci.type).quote} {v.quote}"
  for l in out.qsort (· < ·) do IO.println l
"""


def defining_modules(repo, lemmas):
    """The modules under proofs/BeamcProofs that declare the last component of each lemma. A row's
    lemma may live outside the import closure of `MODULE` (a file that imports `Top.General` to
    prove a field of `GeneralObligations` cannot be imported back by it); the check imports these
    modules too, so such a lemma is found instead of reading as missing."""
    want = {l.rsplit(".", 1)[-1] for l in lemmas}
    decl = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                      r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)", re.M)
    base = os.path.join(repo, "proofs")
    mods = {}
    for dirpath, _, files in os.walk(os.path.join(base, "BeamcProofs")):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            path = os.path.join(dirpath, fn)
            with open(path, encoding="utf-8") as f:
                text = f.read()
            names = {m.group(1).rsplit(".", 1)[-1] for m in decl.finditer(text)} & want
            if names:
                mods[os.path.relpath(path, base)[:-len(".lean")].replace(os.sep, ".")] = names
    mods.pop(MODULE, None)
    return mods


def extracted_modules(repo):
    """The modules under proofs/BeamcCore that Aeneas wrote (first line: its banner), where the
    closure walk stops. Every other BeamcCore module (FunsExternal, TypesExternal, the orchestration
    glue, the Rust std models) is hand-written trusted model and is walked."""
    root = os.path.join(repo, "proofs")
    out = []
    for d, _, fs in os.walk(os.path.join(root, "BeamcCore")):
        for f in fs:
            if f.endswith(".lean"):
                path = os.path.join(d, f)
                with open(path, errors="replace") as h:
                    if h.readline().startswith("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS"):
                        out.append(os.path.relpath(path, root)[:-len(".lean")].replace(os.sep, "."))
    return sorted(out)


def tree_of(repo):
    """The checkout's tree from git; HEADLINE_TREE only when git has none (a synced copy).
    Both present and different: None, so nothing is matched against it."""
    p = subprocess.run(["git", "-C", repo, "rev-parse", "HEAD^{tree}"], capture_output=True, text=True)
    git = p.stdout.strip() if p.returncode == 0 else None
    env = os.environ.get("HEADLINE_TREE") or os.environ.get("BEAMC_TREE") or None
    if git and env and git != env:
        EXTRA["tree_conflict"] = f"HEADLINE_TREE {env} differs from the checkout's tree {git}"
        return None
    return git or env


EXTRA = {}


# Headline reading (a) (proofs/README.md, "The headline and its reservations"): the headline row,
# its axioms, and how many of the six fields of `GeneralObligations` (the statements
# the strict half of `endToEnd_all` is assembled from, `Top/Closure.lean`) are proved, by their `_all` rows. A field
# whose row is not in the table counts as not proved.
G_FIELDS = ("literalsTotal_all", "inFragment_all", "imageAtoms_all", "bootExported_all",
            "exportsEntered_all", "compose_all")


def check_deps(repo, *flags):
    """What `check-deps.py` of this checkout found; an `ok` of False when it gave no answer."""
    script = os.path.join(repo, "proofs/scripts/check-deps.py")
    p = subprocess.run([sys.executable, script, "--json", *flags, os.path.join(repo, "proofs")],
                       capture_output=True, text=True)
    try:
        r = json.loads(p.stdout)
        if p.returncode == 0 or r["ok"] is not True:
            return r
    except Exception:
        pass
    return {"ok": False, "packages": {}, "errors": [f"check-deps.py: exit {p.returncode}: {p.stderr.strip()[-300:]}"]}


def deps_as_pinned(theirs, pins):
    """`theirs`, the `deps` of a proved.json, is a full check that found every package `pins` (a
    `--static` check of this checkout) names, with the tree it names."""
    try:
        return (pins["ok"] is True and theirs["ok"] is True and theirs["static"] is False
                and theirs["manifest"] in ("repository", "local-path")
                and theirs["packages"].keys() == pins["packages"].keys()
                and all(theirs["packages"][n][k] == p[v] for n, p in pins["packages"].items()
                        for k, v in (("rev", "rev"), ("tree", "expected_tree")))
                and all(p["match"] is True for p in theirs["packages"].values()))
    except (AttributeError, KeyError, TypeError):
        return False


def done(rows, reason, status=0):
    if TARGETS:
        # a tree whose table is missing or malformed: only MODULE (the check reports why)
        print(MODULE)
        sys.exit(0)
    for r in rows:
        r.pop("ok", None)
    stages = {}
    for r in rows:
        stages.setdefault(r["stage"], []).append(r)
    by_name = {r["lemma"]: r for r in rows}
    head = by_name.get(HEADLINE[0])
    g = {n: bool(by_name.get(f"{MODULE}.{n}") and by_name[f"{MODULE}.{n}"]["proved"]) for n in G_FIELDS}
    reading = {
        "headline": "proved" if head and head["proved"] else (head["why"] if head else "missing from the table"),
        "axioms": head.get("axioms") if head else None,
        "g_fields": {"proved": sum(g.values()), "of": len(G_FIELDS), "rows": g},
    }
    ax = "not read" if reading["axioms"] is None else (", ".join(reading["axioms"]) or "none")
    reading["text"] = (f"endToEnd_all {'proved' if head and head['proved'] else 'not proved'}; "
                       f"axioms {ax}; G {reading['g_fields']['proved']}/{reading['g_fields']['of']}")
    json.dump({
        "table": TABLE,
        "reading_a": reading,
        "checked": reason is None,
        "reason": reason,
        "headline_proved": bool(stages.get("headline")) and all(r["proved"] for r in stages["headline"]),
        "stages": {s: all(r["proved"] for r in rs) for s, rs in stages.items()},
        "rows": rows,
        **EXTRA,
    }, open(out_path, "w"), indent=1)
    sys.exit(status)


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
if TARGETS:
    mods = [MODULE] + sorted(defining_modules(repo, [r["lemma"] for r in rows if r.get("ok")]))
    print("\n".join(mods))
    sys.exit(0)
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
    if g.get("closure_sha256") != CLOSURE_SHA256:
        done(rows, f"pending: HEADLINE_PROVED_JSON has closure {g.get('closure_sha256')}, not the pinned {CLOSURE_SHA256}")
    if not deps_as_pinned(g.get("deps"), check_deps(repo, "--static")):
        done(rows, "pending: HEADLINE_PROVED_JSON does not show that the proofs were checked against the pinned dependencies")
    EXTRA["deps"] = g["deps"]
    EXTRA["pending"] = False
    EXTRA["checked_by"] = "HEADLINE_PROVED_JSON"
    theirs = {(x["stage"], x["lemma"], x["statement"]): x for x in g.get("rows", [])}
    for r in rows:
        x = theirs.get((r["stage"], r["lemma"], r["statement"]))
        if r.pop("ok", False) and x is not None:
            r["proved"], r["why"] = x.get("proved") is True, str(x.get("why", ""))[:300]
            if isinstance(x.get("axioms"), list):
                r["axioms"] = [str(a) for a in x["axioms"]]
        elif x is None and r["why"] == "not checked":
            r["why"] = "not in HEADLINE_PROVED_JSON"
    done(rows, None)
if os.environ.get("HEADLINE_PROOFS") != "1":
    done(rows, "proofs not checked here (HEADLINE_PROOFS=1 builds and checks them)")

proofs = os.path.join(repo, "proofs")
EXTRA["deps"] = check_deps(repo)
if EXTRA["deps"]["ok"] is not True:
    why = "; ".join(EXTRA["deps"]["errors"])
    print(f"proved: the dependencies are not verified: {why}", file=sys.stderr)
    done(rows, f"dependencies not verified: {why}"[:2000], 1)
# One `lake build` for MODULE and every module declaring a row's lemma outside its import closure
# (one trace walk, one parallel build; on a tree the gate's runner built with `--targets` it builds
# nothing). Only when it fails are the modules built one at a time, to find which (a defining module
# that does not build leaves its rows missing, fail closed).
started = time.monotonic()
defining = defining_modules(repo, [r["lemma"] for r in rows if r.get("ok")])
extra_mods, import_failures, failed_names = sorted(defining), {}, set()
b = subprocess.run(["lake", "build", "--rehash", MODULE] + extra_mods, cwd=proofs, capture_output=True, text=True)
if b.returncode != 0:
    b = subprocess.run(["lake", "build", "--rehash", MODULE], cwd=proofs, capture_output=True, text=True)
    if b.returncode != 0:
        for r in rows:
            if r.get("ok"):
                r["why"] = f"lake build {MODULE} failed"
        done(rows, f"lake build {MODULE} failed: {(b.stderr or b.stdout).strip().splitlines()[-1:]}")
    extra_mods = []
    for mod, names in sorted(defining.items()):
        eb = subprocess.run(["lake", "build", "--rehash", mod], cwd=proofs, capture_output=True, text=True)
        if eb.returncode == 0:
            extra_mods.append(mod)
        else:
            import_failures[mod] = ((eb.stderr or eb.stdout).strip().splitlines() or [""])[-1][:300]
            failed_names |= {(n, mod) for n in names}
EXTRA["imports"] = [MODULE] + extra_mods
EXTRA["import_failures"] = import_failures
EXTRA["imports_build_seconds"] = round(time.monotonic() - started, 1)
lines = [f"import {m}" for m in [MODULE] + extra_mods]
where = {}
for i, r in enumerate(rows):
    if not r.get("ok"):
        continue
    lines.append(f"example : {r['statement']} := @{r['lemma']}")
    where[len(lines)] = i
    lines.append(f"#print axioms {r['lemma']}")
closure_from = len(lines) + 1
lines += (CLOSURE_LEAN.replace("`ROOT", "`" + HEADLINE[1])
          .replace("#[EXTRACTED]", "#[" + ", ".join("`" + m for m in extracted_modules(repo)) + "]")).splitlines()
with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=proofs, delete=False) as f:
    f.write("\n".join(lines) + "\n")
    check = f.name
started = time.monotonic()
try:
    p = subprocess.run(["lake", "env", "lean", check], cwd=proofs, capture_output=True, text=True)
finally:
    os.unlink(check)
EXTRA["check_seconds"] = round(time.monotonic() - started, 1)
out = p.stdout + p.stderr
bad = set()
for m in re.finditer(r":(\d+):\d+: error(?:: )?(.*)", out):
    ln = int(m.group(1))
    if ln in where:
        bad.add(where[ln])
    elif ln - 1 in where:  # the `#print axioms` line after it
        bad.add(where[ln - 1])
    else:  # the closure program, or anything else: nothing is proved
        for r in rows:
            r.pop("ok", None)
        done(rows, f"unexpected error at line {ln} of the check file" + (" (closure)" if ln >= closure_from else "")
             + ": " + m.group(2)[:300])
closure = sorted(l for l in out.splitlines() if l.startswith("CLOSURE "))
EXTRA["closure_sha256"] = hashlib.sha256("\n".join(closure).encode()).hexdigest() if closure else None
EXTRA["closure_pinned"] = EXTRA["closure_sha256"] == CLOSURE_SHA256
EXTRA["closure"] = [[l.split(" ", 2)[1].strip('"'), hashlib.sha256(l.encode()).hexdigest()] for l in closure]
for i, r in enumerate(rows):
    if not r.pop("ok", False):
        continue
    if i in bad:
        short = r["lemma"].rsplit(".", 1)[-1]
        failed = sorted(m for n, m in failed_names if n == short)
        r["why"] = (f"defining module {', '.join(failed)} failed to build" if failed else
                    "does not type-check against its statement (or the constant is missing)")
        continue
    name = re.escape(r["lemma"])
    m = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", out)
    if m:
        r["axioms"] = sorted(a.strip() for a in m.group(1).split(",") if a.strip())
    elif re.search(rf"'{name}' does not depend on any axioms", out):
        r["axioms"] = []
    if r["stage"] == "headline" and not EXTRA["closure_pinned"]:
        r["why"] = (f"the closure of Stmt.endToEnd (sha256 {EXTRA['closure_sha256']}, {len(closure)} constants) "
                    f"is not the pinned one ({CLOSURE_SHA256}): change CLOSURE_SHA256 in a reviewed commit")
        continue
    if "axioms" in r:
        extra = sorted(set(r["axioms"]) - CLEAN)
        r["proved"] = not extra
        r["why"] = "proved" if not extra else "depends on " + ", ".join(extra)
    else:
        r["why"] = "no #print axioms output"
done(rows, None)
