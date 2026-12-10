#!/usr/bin/env python3
"""Report generated declarations that two slices define under the same name.

Every slice emits into its own namespace (`BeamcCore.Opt`, `BeamcCore.LowerRt`, ...). A module
that opens two of them and refers to a name both define gets an "Ambiguous term" error, so a
slice must not re-emit what another slice it is opened with already provides: the projection
scripts drop those copies. This lists every name defined in more than one slice namespace and
exits non-zero for those that some Lean module (generated or proof) can see ambiguously, i.e.
it opens both namespaces.

Usage: check-slice-collisions.py [proofs-dir]
"""
import re
import sys
from collections import defaultdict
from pathlib import Path

root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent)
DECL = re.compile(
    r"^(?:@\[[^\]\n]*\]\s*)?(?:noncomputable\s+)?(?:def|structure|inductive|abbrev|impl_def|"
    r"instance|axiom|opaque)\s+([^\s:({\[]+)", re.M)
NAMESPACE = re.compile(r"^namespace\s+(BeamcCore\.[\w.]+)\s*$", re.M)
OPEN = re.compile(r"^open\s+([^\n]+)$", re.M)

defined = defaultdict(set)  # short name -> {namespace}
for path in sorted((root / "BeamcCore").rglob("*.lean")):
    text = path.read_text()
    spaces = NAMESPACE.findall(text)
    if not spaces:
        continue
    space = spaces[0]
    for name in DECL.findall(text):
        defined[name].add(space)

shared = {name: spaces for name, spaces in defined.items() if len(spaces) > 1}

# Namespaces a module can see unqualified: those it opens (and the one it is in).
def visible(text):
    """(own namespaces, opened namespaces). A name the module's own namespace defines wins over
    opened ones, so only the opened namespaces can make a reference ambiguous."""
    own = set(NAMESPACE.findall(text))
    opened = set()
    for line in OPEN.findall(text):
        for word in line.split():
            if word.startswith("BeamcCore."):
                opened.add(word)
    return own, opened

ambiguous = defaultdict(set)
for path in sorted(root.rglob("*.lean")):
    if ".lake" in path.parts:
        continue
    text = path.read_text()
    own, opened = visible(text)
    for name, spaces in shared.items():
        if spaces & own:
            continue
        both = spaces & opened
        if len(both) > 1 and re.search(rf"(?<![\w.]){re.escape(name)}(?![\w])", text):
            ambiguous[name].add(str(path.relative_to(root)))

for name in sorted(shared):
    mark = "AMBIGUOUS" if name in ambiguous else "shared"
    print(f"{mark}: {name} in {', '.join(sorted(shared[name]))}")
    for user in sorted(ambiguous.get(name, ())):
        print(f"    used ambiguously in {user}")
print(f"check-slice-collisions: {len(shared)} shared names, {len(ambiguous)} ambiguous")
sys.exit(1 if ambiguous else 0)
