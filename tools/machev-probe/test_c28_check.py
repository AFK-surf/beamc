"""C28 negative control (R-RT-NC-VIEW, `RowSat`'s non-collecting branch, `HeapView.Le`): a real run of
a runtime that keeps the rule never turns C28 red, so these synthetic events check that
`check.c28_check` does: it must pass a call that keeps the view (also when the heap register rises,
which the rule allows) and turn red on each way a call can shrink it: a changed young, old,
fragment or binary range, a lowered heap register, a moved young start, a fragment chunk, old block
or binary that leaves the view, a collection inside the call. An unreadable range is undecided,
not passed. No gdb: `python3 tools/machev-probe/test_c28_check.py` (run.sh runs it first)."""
import collections, copy, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

PRE = {"young_lo": 0x1000, "hp": 0x1100, "mso_other": 0,
       "ranges": [["young", 0x1000, 0x100, "y"], ["old", 0x9000, 0x80, "o"], ["frags", 0x5018, 0x40, "f"],
                  ["pterm", 0x6818, 0x40, "p"]],
       "bins": [[0x7000, 0x8000, 100, "b"]], "cells": [[0x1010, 0x7000, 64]]}

def ev(post_edit=None, rehash_edit=None, gc=0):
    post = copy.deepcopy(PRE)
    rh = {"ranges": [r[3] for r in PRE["ranges"]], "bins": [b[3] for b in PRE["bins"]]}
    if post_edit:
        post_edit(post)
    if rehash_edit:
        rehash_edit(rh)
    return {"callee": "rt.Test", "id": 1, "site": "",
            "pre": {"c28": copy.deepcopy(PRE), "c28_gc": 0},
            "post": {"c28": post, "c28_rehash": rh, "c28_gc": gc}}

def setk(k, v):
    return lambda d: d.__setitem__(k, v)

CASES = [  # (name, event, red?, undecided?)
    ("kept", ev(), False, False),
    ("heap register rose (young words appended)", ev(post_edit=lambda p: (p.__setitem__("hp", 0x1180), p["ranges"].__setitem__(0, ["young", 0x1000, 0x180, "y2"]))), False, False),
    ("binary payload appended past its published size", ev(post_edit=lambda p: p["bins"].__setitem__(0, [0x7000, 0x8000, 140, "b2"])), False, False),
    ("a message arrived (new chunk) and a queued one was attached (chunk moved chains)",
     ev(post_edit=lambda p: (p["ranges"].__setitem__(2, ["frags", 0x5018, 0x40, "f"]), p["ranges"].append(["message", 0x6018, 0x20, "m"]))), False, False),
    ("young word changed", ev(rehash_edit=lambda r: r["ranges"].__setitem__(0, "y!")), True, False),
    ("old word changed", ev(rehash_edit=lambda r: r["ranges"].__setitem__(1, "o!")), True, False),
    ("fragment word changed", ev(rehash_edit=lambda r: r["ranges"].__setitem__(2, "f!")), True, False),
    ("published binary byte changed", ev(rehash_edit=lambda r: r["bins"].__setitem__(0, "b!")), True, False),
    ("heap register lowered", ev(post_edit=setk("hp", 0x10f8)), True, False),
    ("young start moved", ev(post_edit=setk("young_lo", 0x2000)), True, False),
    ("old top lowered", ev(post_edit=lambda p: p["ranges"].__setitem__(1, ["old", 0x9000, 0x40, "o"])), True, False),
    ("fragment chunk freed", ev(post_edit=lambda p: p["ranges"].pop(2)), True, False),
    ("persistent_term slab replaced or erased by another process (retired, still there)",
     ev(post_edit=lambda p: p["ranges"].__setitem__(3, ["pterm-retired", 0x6818, 0x40, "p"])), False, False),
    ("persistent_term word changed", ev(rehash_edit=lambda r: r["ranges"].__setitem__(3, "p!")), True, False),
    ("persistent_term slab dropped", ev(post_edit=lambda p: p["ranges"].pop(3)), True, False),
    ("binary left the MSO list", ev(post_edit=setk("bins", [])), True, False),
    ("collection inside the call", ev(gc=1), True, False),
    ("binary used lowered", ev(post_edit=lambda p: p["bins"].__setitem__(0, [0x7000, 0x8000, 60, "b"])), True, False),
    ("refc cell past its binary's used", ev(post_edit=None), True, False),
    ("re-read range unreadable", ev(rehash_edit=lambda r: r["ranges"].__setitem__(1, None)), False, True),
    ("re-read binary unreadable", ev(rehash_edit=lambda r: r["bins"].__setitem__(0, None)), False, True),
    ("unreadable range", ev(post_edit=None), False, True),
]
CASES[-4][1]["pre"]["c28"]["cells"] = [[0x1010, 0x7000, 120]]
CASES[-1][1]["pre"]["c28"]["ranges"][0][3] = None
errors = []
for name, e, red, und in CASES:
    stats, fails = collections.Counter(), []
    check.c28_check(e, stats, lambda cl, msg: fails.append((cl, msg)))
    if bool(fails) != red:
        errors.append("%s: expected %s, got %r" % (name, "red" if red else "pass", fails))
    if fails and any("GATE" not in cl for cl, _ in fails):
        errors.append("%s: C28 failure not a gate clause %r" % (name, fails))
    if (stats[("rt.Test", "c28-undecided")] == 1) != und:
        errors.append("%s: undecided %r" % (name, dict(stats)))
if errors:
    print("C28 negative control FAILED:\n  " + "\n  ".join(errors))
    sys.exit(1)
print("C28 negative control: %d cases ok (5 kept views pass, 14 shrunk views red, 3 unreadable undecided)" % len(CASES))
