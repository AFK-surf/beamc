#!/usr/bin/env python3
"""C32 (U-RT-MAP): every map argument and result of a probed run is well formed, `MapWF`, by beamrt's
own `cmp_exact`, `hash_term` and `map::get`. probe.py wrote the words of each term with a map
(PROBE_MAPS); check.py lists which of them are a call's arguments or its result (--map-sides); this
script feeds those to `map_wf` (crates/beamrt/examples/map_wf.rs), which puts the words back at their
addresses and judges them, and which must also refuse each map with a change in it.

usage: mapwf.py --maps maps.jsonl --sides sides.tsv --atoms atoms.bin --judge <map_wf> [--expect]
  --expect: the run must have judged flat and HAMT maps, compiled literals among them, and decided
    every map at an admitted row
exit: 0 every map well formed; 4 one is not; 2 the probe could not run or measured nothing.
"""
import argparse, collections, json, os, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import atom_names  # noqa: E402


def run_time_atoms(notes, program):
    """The names probe.py read of the atoms created at run time, in the order of their ids, which
    follow the `program` atoms' own."""
    out = []
    for t in notes:
        if t["atom"] != program + len(out):
            raise SystemExit("mapwf: atom %d follows atom %d in the run's atom table" % (t["atom"], program + len(out) - 1))
        out += [bytes.fromhex(n).decode() for n in t["names"]]
    return out


def records(terms, sides, atoms, stats):
    """The judge's input lines for the terms `sides` names, and the sides without memory."""
    yield from ("A " + n.encode().hex() for n in atoms)
    lits, left = None, dict(sides)
    for t in terms:
        key = (t["id"], t["side"])
        if key not in left:
            continue
        mfa, adm = left.pop(key)
        if t["undecided"] or t["lits"] is None:
            stats["undecided"] += 1
            continue
        if lits is None:
            lits = t["lits"]
            yield from ("L %x %x" % tuple(r) for r in lits)
        elif lits != t["lits"]:
            raise SystemExit("mapwf: the literal areas moved during the run")
        yield from ("M %x %s" % (a, b) for a, b in t["mem"] if b)
        yield from ("T %d:%s:%s:%s %x" % (key + (mfa.replace(" ", "_"), "admitted" if adm else "other", m)) for m in t["maps"])
        yield "E"
        stats["terms"] += 1
        stats["terms of admitted rows"] += adm
    stats["sides without memory"] = len(left)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for o in ("--maps", "--sides", "--atoms", "--judge"):
        ap.add_argument(o, required=True)
    ap.add_argument("--expect", action="store_true")
    a = ap.parse_args()
    atoms = atom_names(a.atoms)
    if not atoms:
        print("mapwf: the program's atom table does not decode"); sys.exit(2)
    sides = {}
    for l in open(a.sides):
        i, side, mfa, adm = l.rstrip("\n").split("\t")
        sides[int(i), side] = (mfa, int(adm))
    stats = collections.Counter()
    with open(a.maps) as f:
        notes = run_time_atoms((t for t in map(json.loads, f) if "atom" in t), len(atoms))
    stats["atoms created at run time"] = len(notes)
    with open(a.maps) as f:
        terms = (t for t in map(json.loads, f) if "atom" not in t)
        text = "".join(l + "\n" for l in records(terms, sides, atoms + notes, stats))
    r = subprocess.run([a.judge], input=text, capture_output=True, text=True)
    print(r.stdout, end="")
    if r.returncode not in (0, 3) or "#MAPWF" not in r.stdout:
        print("mapwf: the judge did not decide (status %d) %s" % (r.returncode, r.stderr[-2000:])); sys.exit(2)
    n = dict(f.split("=") for f in r.stdout.split("#MAPWF ")[1].split())
    print("- C32 map well-formedness (beamrt's cmp_exact / hash_term / map::get): " + ", ".join("%s %d" % kv for kv in sorted(stats.items())))
    if stats["sides without memory"]:
        print("mapwf: a map argument or result has no copied words (probe error)"); sys.exit(2)
    if a.expect:
        none = [k for k in ("flat", "flat_literal", "hamt", "changes_refused") if n[k] == "0"]
        open_ = [l for l in r.stdout.splitlines() if l.startswith("UNDECIDED") and ":admitted " in l]
        if none or stats["undecided"] or open_:
            print("mapwf: not observed: %s; terms without literal areas %d, maps at admitted rows undecided %d (probe error)" % (", ".join(none) or "-", stats["undecided"], len(open_))); sys.exit(2)
    sys.exit(4 if r.returncode == 3 else 0)


if __name__ == "__main__":
    main()
