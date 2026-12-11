#!/usr/bin/env bash
# R12: the modules a PR's final build must build. Prints `lake build` targets, one per line:
#   BeamcProofs (the Top closure), then every module the PR changed and every module that
#   imports one of them, directly or not, inside proofs/ (closure or not).
# A change to a generated module (proofs/BeamcCore/**) pulls in its importers the same way. A
# deleted module has no target, but its former importers that remain are listed.
#
#   bash proofs/scripts/r12-targets.sh BASE [HEAD]     # HEAD defaults to the working tree
#   lake build $(bash scripts/r12-targets.sh origin/main)   # from proofs/
set -euo pipefail
base=$1; head=${2:-}
cd "$(git rev-parse --show-toplevel)"
mb=$(git merge-base "$base" "${head:-HEAD}")
if [ -n "$head" ]; then
  changed=$(git diff --name-only "$mb" "$head" -- 'proofs/*.lean')
else
  changed=$( { git diff --name-only "$mb" -- 'proofs/*.lean'; git ls-files --others --exclude-standard -- 'proofs/*.lean'; } | sort -u)
fi
python3 - "$changed" ${head:+"$head"} <<'PY'
import os, re, subprocess, sys
changed = [p for p in sys.argv[1].split("\n") if p]
rev = sys.argv[2] if len(sys.argv) > 2 else None
def files():
    if rev:
        out = subprocess.run(["git", "ls-tree", "-r", "--name-only", rev, "proofs"], capture_output=True, text=True, check=True).stdout
        return [p for p in out.split("\n") if p.endswith(".lean")]
    out = []
    for root, dirs, fs in os.walk("proofs"):
        dirs[:] = [d for d in dirs if d not in (".lake", ".deps")]
        out += [os.path.join(root, f) for f in fs if f.endswith(".lean")]
    return out
def read(p):
    if rev:
        return subprocess.run(["git", "show", "%s:%s" % (rev, p)], capture_output=True, text=True, check=True).stdout
    return open(p, encoding="utf-8").read()
def mod(p):
    return p[len("proofs/"):-len(".lean")].replace("/", ".")
imp = re.compile(r"^\s*import\s+(\S+)", re.M)
mods = {}
for p in files():
    m = mod(p)
    if m.split(".")[0] not in ("BeamcProofs", "BeamcCore"):
        continue   # executables' roots (DiffFuzzMain, SpecFuzz, ...) are built by their own targets
    head = read(p).split("\nnamespace", 1)[0]
    mods[m] = set(imp.findall(head))
rdeps = {}
for m, ims in mods.items():
    for i in ims:
        rdeps.setdefault(i, set()).add(m)
seeds = [mod(p) for p in changed]
seen, todo = set(), [s for s in seeds]
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    todo += rdeps.get(m, ())
out = ["BeamcProofs"] + sorted(m for m in seen if m in mods and m != "BeamcProofs")
print("\n".join(out))
PY
