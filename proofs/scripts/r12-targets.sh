#!/usr/bin/env bash
# R12: the modules a PR's final build must build. Prints `lake build` targets, one per line:
#   BeamcProofs (the Top closure), then every module the PR changed and every module that
#   imports one of them, directly or not, inside proofs/ (closure or not).
# A change to a generated module (proofs/BeamcCore/**) pulls in its importers the same way. A
# deleted module has no target, but its former importers that remain are listed.
#
# A change to the build configuration (lean-toolchain, lakefile.toml, lake-manifest.json) lists every
# module (BeamcProofs BeamcProofsExtra BeamcCore). A PR that changes Spec/** also lists the
# executables whose roots import it (lake_exe targets such as spec_fuzz, beam_diff_runner).
#
#   bash proofs/scripts/r12-targets.sh BASE [HEAD]     # HEAD defaults to the working tree
#   t=$(bash scripts/r12-targets.sh origin/main) && lake build $t   # from proofs/ (fails if the list fails)
set -euo pipefail
base=$1; head=${2:-}
cd "$(git rev-parse --show-toplevel)"
mb=$(git merge-base "$base" "${head:-HEAD}")
if [ -n "$head" ]; then
  changed=$(git diff --no-renames --name-only "$mb" "$head" -- 'proofs/*.lean')
  config=$(git diff --no-renames --name-only "$mb" "$head" -- proofs/lean-toolchain proofs/lakefile.toml proofs/lake-manifest.json)
else
  changed=$( { git diff --no-renames --name-only "$mb" -- 'proofs/*.lean'; git ls-files --others --exclude-standard -- 'proofs/*.lean'; } | sort -u)
  config=$(git diff --no-renames --name-only "$mb" -- proofs/lean-toolchain proofs/lakefile.toml proofs/lake-manifest.json)
fi
if [ -n "$config" ]; then
  printf 'BeamcProofs\nBeamcProofsExtra\nBeamcCore\n'
  exit 0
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
imp = re.compile(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)
mods = {}
for p in files():
    m = mod(p)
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
lib = lambda m: m.split(".")[0] in ("BeamcProofs", "BeamcCore")
out = ["BeamcProofs"] + sorted(m for m in seen if m in mods and m != "BeamcProofs" and lib(m))
# Executables: a reached module outside the two libraries is an executable's root or one of its
# modules; list the lake_exe whose root it is (lakefile.toml: name / root).
exes = {}
try:
    cfg = open("proofs/lakefile.toml", encoding="utf-8").read() if not rev else subprocess.run(
        ["git", "show", "%s:proofs/lakefile.toml" % rev], capture_output=True, text=True, check=True).stdout
    for blk in re.split(r"^\[\[", cfg, flags=re.M):
        if blk.startswith("lean_exe]]"):
            n = re.search(r'^name\s*=\s*"([^"]+)"', blk, re.M)
            r = re.search(r'^root\s*=\s*"([^"]+)"', blk, re.M)
            if n:
                exes[r.group(1) if r else n.group(1)] = n.group(1)
except subprocess.CalledProcessError:
    pass
out += sorted({exes[m] for m in seen if m in exes})
print("\n".join(out))
PY
