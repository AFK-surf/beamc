"""C15, the Spec rows' clause (rt-row-family §6 "Spec kinds"; P1 12-16 03:50).

  python3 c15.py cases events.jsonl atoms.bin OUT   # OUT-cases.txt (sfterm lines for SpecFuzz),
                                                      # OUT-runtime.tsv (what the runtime answered)
  (cd proofs && lake env lean --run SpecFuzz/Main.lean OUT-cases.txt > OUT-spec.txt)
  python3 c15.py check OUT-runtime.tsv OUT-spec.txt   # exit 4 on a red call

For every probed call of a Spec row (`BifAdd / Sub / Mul`, `MachEv.specFnOf`):
(i)  the answer at the final return (a value in rax, or THE_NON_VALUE with the pending class and
     reason) equals `Prim.eval` (SpecFuzz/Main.lean, the specification itself, no Python copy) on
     the operands decoded at the FIRST entry; a stuck specification (`S`) or a parse error (`E`)
     is red, not skipped;
(ii) every suspension while the call is in flight has `yield_reason = Y_YIELD` (a reduction trap,
     R-RT-SpecTrap), never a wait or hibernate.
Operands of a kind the decoder does not render (binaries, maps, funs, ...) are sent as a
placeholder atom: `+ - *` raise `badarith` on any non-number whatever it holds
(`mixedArithmetic_none_of_nonNumber`). A result of such a kind cannot match a specification value
and is red. The trace is not compared (the Raise row's reading, `ret_excOf`).
"""
import json, sys, os
# C15 decodes bignums up to the 65535-limb limit (~1.26M decimal digits)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check import atom_names

Y_YIELD = 1
CLASSES = {1: "throw", 2: "error", 3: "exit"}  # abi::EXC_*

def render(v, names):
    """sfterm (scripts/specfuzz/sfterm.py); None when the value was not decoded."""
    if v is None:
        return None
    out, work = [], [v]
    while work:
        x = work.pop()
        if isinstance(x, str):
            out.append(x); continue
        k = x[0]
        if k == "int":
            # a bignum stays the decimal string of its JSON (_big_int): no int round trip
            out.append("I" + x[1] if isinstance(x[1], str) else "I%d" % x[1])
        elif k == "float":
            out.append("F%016x" % x[1])
        elif k == "atom":
            nm = names[x[1]] if names and x[1] < len(names) else "#%d" % x[1]
            out.append("A" + nm.encode().hex())
        elif k == "nil":
            out.append("N")
        elif k == "cons":
            work += [")", x[2], ",", x[1], "L("]
        elif k == "tuple":
            parts = ["T("]
            for j, e in enumerate(x[1]):
                if j:
                    parts.append(",")
                parts.append(e)
            parts.append(")")
            work += list(reversed(parts))
        else:
            out.append("A" + ("?" + k).encode().hex())
    return "".join(out)

def _big_int(s):
    """JSON integers past 40 digits stay their decimal string (sign included): CPython converts
    decimal to int and back in quadratic time, ~30s for the corpus's 65535-limb operands."""
    return s if len(s) > 40 else int(s)

def calls(events):
    for line in open(events):
        # only Spec-row calls (callee "rt.Bif*") are read; the other events are not parsed
        if '"rt.Bif' not in line:
            continue
        e = json.loads(line, parse_int=_big_int)
        if e.get("callee", "").startswith("rt.Bif") and e.get("pre", {}).get("spec_args") is not None:
            yield e

PRIM = {"rt.BifAdd": "add", "rt.BifSub": "sub", "rt.BifMul": "mul"}

def answer(post, names):
    o = post.get("spec_out") or {}
    if "raised" in o:
        return "X %s %s" % (CLASSES.get(o["raised"], "?%d" % o["raised"]), render(o["reason"], names))
    r = render(o.get("value"), names)
    return None if r is None else "V " + r

def main():
    mode = sys.argv[1]
    if mode == "cases":
        events, atoms, out = sys.argv[2:5]
        names = atom_names(atoms) if os.path.exists(atoms) else None
        with open(out + "-cases.txt", "w") as cf, open(out + "-runtime.tsv", "w") as rf:
            for e in calls(events):
                args = [render(a, names) for a in e["pre"]["spec_args"]]
                post = e.get("post")
                ans = None if post is None else answer(post, names)
                blocks = [] if post is None else post.get("spec_blocks", [])
                if None not in args:
                    cf.write("c%d\t%s\t%s\n" % (e["id"], PRIM[e["callee"]], " ".join(args)))
                rf.write("c%d\t%s\t%s\t%s\t%s\n" % (e["id"], e["callee"],
                         "?" if None in args else " ".join(args),
                         "-" if post is None else (ans or "?"), json.dumps(blocks)))
        return 0
    runtime, spec_path = sys.argv[2:4]
    spec = {}
    for line in open(spec_path):
        cid, _, out = line.rstrip("\n").partition("\t")
        spec[cid] = out
    stats, red = {}, []
    def count(k):
        stats[k] = stats.get(k, 0) + 1
    for line in open(runtime):
        cid, row, args, got, blocks = line.rstrip("\n").split("\t")
        blocks = json.loads(blocks)
        # Fail-closed: a call the probe cannot decide is red. No return: the corpus kills no
        # process inside a Spec call, so a missing return is a pairing failure, not an exit.
        # An operand the decoder could not read leaves nothing to compare.
        if got == "-":
            red.append("%s %s: no return observed" % (row, cid)); count((row, "red-no-return")); continue
        if args == "?":
            red.append("%s %s: operand not decoded" % (row, cid)); count((row, "red-undecided-operand")); continue
        want = spec.get(cid)
        if want is None or want == "S" or want.startswith("E "):
            red.append("%s %s %s: specification %s" % (row, cid, args, want)); count((row, "red")); continue
        if got != want:
            red.append("%s %s %s: runtime %s, spec %s" % (row, cid, args, got, want)); count((row, "red")); continue
        if any(b != Y_YIELD for b in blocks):
            red.append("%s %s: suspended with yield_reason %s" % (row, cid, blocks)); count((row, "red")); continue
        count((row, "trap-pass" if blocks else "pass"))
    # Coverage (an empty or partial run is not green): every Spec row is decided at least once,
    # and BifMul at least once through its reduction trap (sfrows:spec_arith/0's Huge * 2).
    for row in PRIM:
        if stats.get((row, "pass"), 0) + stats.get((row, "trap-pass"), 0) == 0:
            red.append("%s: no call decided green (coverage)" % row)
    if stats.get(("rt.BifMul", "trap-pass"), 0) == 0:
        red.append("rt.BifMul: no call through the reduction trap (coverage)")
    for (row, k), n in sorted(stats.items()):
        print("C15 %s %s %d" % (row, k, n))
    for r in red[:50]:
        print("C15 RED " + r)
    return 4 if red else 0

if __name__ == "__main__":
    sys.exit(main())
