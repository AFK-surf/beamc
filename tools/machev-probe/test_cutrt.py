"""cutrt.py's reading of what C16 / C17 and C29 did not decide, on check.py's own lines for the funs and the comparisons. No gdb: run.sh and cutrt.sh run it."""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402
import cutrt  # noqa: E402

LINE = "# MachEv row check (v1): 9 events\n- C16 rt.MakeFun: %s\n- rt.MakeFun events 3 hard-failures 0\n"
WHOLE = {"c16-caps-repr": 4, "c16-checked": 3, "funidx-arity-checked": 3, "funidx-checked": 3}
CASES = [("all decided", {}, 0), ("a capture not read", {"fun-undecided": 1}, 1), ("the module not read", {"c16-module-undecided": 1}, 1),
         ("a capture's term read in part", {"c16-caps-repr": 3, "c16-caps-undecided": 1}, 1),
         ("a region not read", {"fun-regions-incomplete": 1}, 1), ("no arity in the image's row", {"funidx-undecided": 1, "funidx-arity-checked": 2}, 2),
         ("no table", {"funidx-undecided": 3, "funidx-arity-checked": 0, "funidx-checked": 0}, 3),
         ("a return not read", {"fun-undecided": 1, "c16-checked": 2, "funidx-arity-checked": 2, "funidx-checked": 2}, 4)]

bad = 0
made = collections.Counter({"rt.MakeFun": 3})
for name, change, want in CASES:
    line = LINE % ", ".join("%s %d" % kv for kv in sorted({**WHOLE, **change}.items()) if kv[1])
    got = cutrt.funs_not_decided(line, made, made)
    if len(got) != want:
        print("FAIL %s: %r, not %d" % (name, got, want)); bad += 1
none = collections.Counter()
DECIDED = """- C17 rt.ApplyFun: c17-args-repr 134, c17-badarity 1, c17-badfun 1, c17-caps-repr 41, c17-checked 81, c17-export-addr 3, \
c17-export-badarity 1, c17-export-builtin 1, c17-export-entry 3, c17-export-undef 1, c17-lit-apart 73, c17-local 73, c17-none-undef 1, \
c17-xextra-write 2, funidx-arity-checked 73, funidx-checked 73
"""
for name, text, calls, returns, want in (("no line for the funs made", "", made, made, 3), ("a program without funs", "", none, none, 0),
                                  ("a fun the runtime did not make", "", collections.Counter({"rt.MakeFun": 1}), none, 1),
                                  ("a fun applied, not decided", "- C17 rt.ApplyFun: c17-checked 1, funidx-undecided 1\n", none, none, 1),
                                  ("terms of a fun applied read in part", "- C17 rt.ApplyFun: c17-args-undecided 1, c17-caps-undecided 2, c17-checked 1\n", none, none, 2),
                                  ("the counts of what was decided (run 51804885446)", DECIDED, none, none, 0)):
    got = cutrt.funs_not_decided(text, calls, returns)
    if len(got) != want:
        print("FAIL %s: %r, not %d" % (name, got, want)); bad += 1
# the names check.py's `repr_note` puts together: terms read in part, not written down, or without rows.json's FullRepr
PART, WHOLE_TERM = {"kinds": [], "truncated": True}, {"kinds": []}
def noted(dec, allows=lambda *_: True):
    stats = collections.Counter()
    fun = {"kind": "fun", **({} if dec is None else {"caps_dec": [dec]})}
    for e in ({"callee": "rt.MakeFun", "pre": {}, "post": {"fun_out": {"fun": fun}}},
              {"callee": "rt.ApplyFun", "pre": {"fun_in": {"fun": fun, **({} if dec is None else {"args_dec": [dec]})}}, "post": {}}):
        check.repr_note(e, allows, stats, collections.defaultdict(list), collections.Counter())
    return sorted(k for _, k in stats), all(cutrt.NOT_DECIDED.search(k) for _, k in stats)
for name, got, want in (("read in part", noted(PART), True), ("not written down", noted(None), True), ("no FullRepr", noted(WHOLE_TERM, None), True),
                        ("read", noted(WHOLE_TERM), False)):
    names3 = ["%s-%s" % (k, "undecided" if want else "repr") for k in ("c16-caps", "c17-args", "c17-caps")]
    if got != (names3, want):
        print("FAIL repr_note, %s: %r" % (name, got)); bad += 1
# nothing to read is not a term left unread: a fun without captures, a call without arguments, a callee that is no fun
for name, e in (("no captures", {"callee": "rt.MakeFun", "pre": {}, "post": {"fun_out": {"fun": {"kind": "fun", "caps_dec": []}}}}),
                ("no captures, no arguments", {"callee": "rt.ApplyFun", "pre": {"fun_in": {"fun": {"kind": "fun", "caps_dec": []}, "args_dec": []}}, "post": {}}),
                ("not a fun", {"callee": "rt.ApplyFun", "pre": {"fun_in": {"fun": {"kind": "other"}, "args_dec": []}}, "post": {}})):
    stats = collections.Counter()
    check.repr_note(e, lambda *_: True, stats, collections.defaultdict(list), collections.Counter())
    if stats:
        print("FAIL repr_note, %s: %r" % (name, dict(stats))); bad += 1
# C29's line, check.py's words: calls, order (lt, eq, gt, undecided), exact (eq, ne, undecided), slow path, undecided operands
CMP = ("- C29 termCmp rt.BifCmp  calls %d: order %d (lt %d, eq %d, gt %d, undecided %d), exact %d (eq %d, ne %d, undecided %d), slow path %d, "
       "operands FullRepr 8 (undecided %d), stack bytes compared 9 (undecided 0), ctx undecided 0, failures 0\n")
CMPS = [("decided", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 4, 1, 3, 0, 4, 0), 0), ("no line", "cutcmp", "", 1),
        ("an answer undecided", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 4, 1, 2, 1, 4, 0), 1),
        ("no equal answer", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 4, 0, 4, 0, 4, 0), 1),
        ("no unequal answer", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 0), 1),
        ("no slow path", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 4, 1, 3, 0, 0, 0), 1),
        ("an operand not read", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 4, 1, 3, 0, 4, 1), 1),
        ("a call without operands", "cutcmp", CMP % (4, 0, 0, 0, 0, 0, 3, 1, 2, 0, 4, 0), 1),
        ("a call that did not return", "cutcmp", CMP % (3, 0, 0, 0, 0, 0, 3, 1, 2, 0, 3, 0), 1),
        ("orders decided", "cutord", CMP % (4, 4, 1, 1, 2, 0, 0, 0, 0, 0, 4, 0), 0),
        ("no less", "cutord", CMP % (4, 4, 0, 2, 2, 0, 0, 0, 0, 0, 4, 0), 1), ("no equal order", "cutord", CMP % (4, 4, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0), 1),
        ("no greater", "cutord", CMP % (4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 4, 0), 1),
        ("an order undecided", "cutord", CMP % (4, 4, 1, 1, 1, 1, 0, 0, 0, 0, 4, 0), 1),
        ("orders on no slow path", "cutord", CMP % (4, 4, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0), 1),
        ("equalities where orders are due", "cutord", CMP % (4, 0, 0, 0, 0, 0, 4, 1, 3, 0, 4, 0), 3),
        ("orders where equalities are due", "cutcmp", CMP % (4, 4, 1, 1, 2, 0, 0, 0, 0, 0, 4, 0), 2),
        ("a program not listed", "cutrows", CMP % (4, 4, 1, 1, 2, 0, 0, 0, 0, 0, 4, 0), 1)]
for name, program, text, want in CMPS + [("a program without comparisons", "cutrows", None, 0)]:
    got = cutrt.cmps_not_decided(program, text or "", collections.Counter({} if text is None else {"rt.BifCmp": 4}))
    if len(got) != want:
        print("FAIL C29, %s: %r, not %d" % (name, got, want)); bad += 1
# what check.py itself holds against run.sh's C16 and C17
names = [k for c in ("C16", "C17") for k in check.OBSERVED[c][1]] + ["c17-none-undecided"]
for k in names:
    if not cutrt.NOT_DECIDED.search(k):
        print("FAIL: %s is not read as not decided" % k); bad += 1
print("test_cutrt: %d cases" % (len(CASES) + 14 + len(CMPS) + len(names)))
sys.exit(1 if bad else 0)
