"""C18 negative control (RT-COLLECT-DIFF): `check.c18_check` passes a collecting call whose stack
changed only at root slots, turns red on a word changed elsewhere, and counts an unpaired or
unreadable call as undecided, not as a pass. No gdb: `python3 tools/machev-probe/test_c18_check.py`
(run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402


def run(pre, post):
    stats, fails = collections.Counter(), []
    check.c18_check({"callee": "rt.Yield", "pre": {"c18": pre}, "post": {"c18": post}}, stats,
                    lambda cl, msg: fails.append((cl, msg)))
    return stats, fails


PRE = {"base": 0x1000, "len": 4096, "truncated": False, "chain": True, "root_slots": 3}

# only root slots moved (a collection relocated them): green, the writes counted
st, f = run(PRE, {"changed_roots": 2, "bad": [], "bad_count": 0})
assert not f and st[("rt.Yield", "c18-calls")] == 1 and st[("rt.Yield", "c18-root-writes")] == 2, (st, f)

# a word above the call's SP that is no root changed: red
st, f = run(PRE, {"changed_roots": 0, "bad": [[24, "00" * 8, "11" * 8]], "bad_count": 1})
assert [c for c, _ in f] == ["C18 RtWritable"], f

# undecided at either end: counted, never a pass
for pre, post in ((PRE, {"undecided": "returned on another SP"}), ({"undecided": "no stack map"}, None), (PRE, None)):
    st, f = run(pre, post)
    assert not f and st[("rt.Yield", "c18-undecided")] == 1 and not st[("rt.Yield", "c18-calls")], (st, f)

# an incomplete frame chain or a truncated copy is counted (the result is a lower bound)
st, f = run(dict(PRE, chain=False, truncated=True), {"changed_roots": 0, "bad": [], "bad_count": 0})
assert st[("rt.Yield", "c18-chain-incomplete")] == 1 and st[("rt.Yield", "c18-truncated")] == 1, st
# and where the run has to read every frame, no measurement
assert check.walk_cut(st) == ["c18-truncated in 1 calls", "c18-chain-incomplete in 1 calls"] and not check.walk_cut(collections.Counter({("rt.Yield", "c18-calls"): 1}))
assert check.walk_cut(run({"undecided": "stack unreadable"}, None)[0]) == ["c18-undecided in 1 calls"]
assert check.walk_cut(collections.Counter({("rt.Yield", "c21-undecided"): 2, ("rt.GcAlloc", "c10-undecided"): 1})) == ["c10-undecided: 1 roots", "c21-undecided: 2 roots"]
print("test_c18_check: ok")
