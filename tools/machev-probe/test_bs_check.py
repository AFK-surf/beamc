"""C18 / C19 negative control (no gdb, no Lean): `c19.py check` on recorded-shape events
(`bs-fixture.jsonl`) with the specification lines `BsStep.lean` prints for them
(`bs-fixture-spec.txt`) is green, and every alteration below turns it red. The fixture covers a
bitstring and a non-bitstring start, GET_INTEGER, GET_UTF8 (é), GET_FLOAT (1.0), a NaN float and a
bad UTF-8 sequence (no match), and GET_TAIL. `python3 test_bs_check.py` (run.sh, before the probe)."""
import copy, json, os, subprocess, sys, tempfile

here = os.path.dirname(os.path.abspath(__file__))
fx = [json.loads(l) for l in open(os.path.join(here, "bs-fixture.jsonl"))]
spec = open(os.path.join(here, "bs-fixture-spec.txt")).read()

def run(events, sp=spec):
    d = tempfile.mkdtemp()
    with open(os.path.join(d, "rt.jsonl"), "w") as f:
        for e in events:
            f.write(json.dumps(e) + "\n")
    with open(os.path.join(d, "spec.txt"), "w") as f:
        f.write(sp)
    r = subprocess.run([sys.executable, os.path.join(here, "c19.py"), "check", os.path.join(d, "rt.jsonl"), os.path.join(d, "spec.txt")], capture_output=True, text=True)
    return r.returncode, r.stdout

def alter(i, f):
    ev = copy.deepcopy(fx)
    f(ev[i])
    return ev

ok, out = run(fx)
# the fixture has no GET_BINARY / SKIP sample and no unmatched INTEGER / TAIL one: no red, but not a
# pass either (exit 5, `UNSAMPLED`): a modeled op with a zero is never green
assert ok == 5 and "UNSAMPLED" in out and "RED" not in out, out
cases = {
    "start returns false on a bitstring": alter(0, lambda e: e["post"]["bs_out"].update(value=["atom", 0])),
    "start state bits differ": alter(0, lambda e: e["post"]["bs_out"]["ms_state"].update(bits="0" * 16)),
    "start state over a sub-binary": alter(0, lambda e: e["post"]["bs_out"]["ms_state"].update(bin_kind="subbin")),
    "start writes the slot on a non-bitstring": alter(1, lambda e: e["post"]["bs_out"]["ms_state"].update(raw="11" * 32)),
    "start returns true on a non-bitstring": alter(1, lambda e: e["post"]["bs_out"].update(value=["atom", 1])),
    "integer value": alter(2, lambda e: e["post"]["bs_out"].update(value=["int", 2])),
    "integer leaves the wrong rest": alter(2, lambda e: e["post"]["bs_out"]["ms_state"].update(nbits=16, bits="0000000100000010")),
    "utf8 value": alter(3, lambda e: e["post"]["bs_out"].update(value=["int", 0xC3])),
    "float value": alter(4, lambda e: e["post"]["bs_out"].update(value=["float", 0x3F800000])),
    "NaN matched": alter(5, lambda e: e["post"]["bs_out"].update(rax=0x5002, value=["float", 0x7FF8000000000000])),
    "failed match moves the state": alter(6, lambda e: e["post"]["bs_out"]["ms_state"].update(raw="11" * 32)),
    "tail bits": alter(7, lambda e: e["post"]["bs_out"].update(bits=[8, "0" * 8])),
    "matched returns THE_NON_VALUE": alter(2, lambda e: e["post"]["bs_out"].update(rax=0x13)),
    "a collection inside BsMatch": alter(2, lambda e: (e["pre"]["bs_in"].update(gc=3), e["post"]["bs_out"].update(gc=4))),
}
bad = [k for k, ev in cases.items() if run(ev)[0] != 4]
# an op the row does not model (UTF16: no behaviour) is red, not skipped
nb = spec.replace("4 V I 233 0", "4 N")
if run(fx, nb)[0] != 4:
    bad.append("no-behaviour op passes")
assert not bad, "alterations not caught: %r" % bad
print("test_bs_check: %d alterations red, fixture green" % (len(cases) + 1))
