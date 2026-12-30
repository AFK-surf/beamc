"""cutrt.py's reading of what C16 / C17, C29 and, for GcAlloc, C18 / C21 did not decide, on check.py's own lines, and its summary. No gdb: run.sh and cutrt.sh run it."""
import collections
import contextlib
import io
import json
import os
import sys
import tempfile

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
# C26's line, check.py's words, of the dynamic calls
DYN = ("- C26 applyMfa undef / terms (U-RT-APPLYMFA-TERMS): packed exportOf = none answered undef 0 (no export table: undef class only 0; "
       "a listed export answered undef 0; builtin outside ADMITTED 2), past xMax 0, undecided 0; "
       "rt.ApplyMfa calls %d: badarg %d, undef past xMax %d, admitted builtin %d (raised %d), export entry %d, exportOf = none undef %d "
       "(undecided %d, listed export undef %d), erlang:apply unwrapped (not covered) %d, builtin outside ADMITTED (not covered) %d, "
       "undecided %d, undef by an atom outside the linked table %d\n")
SAID = cutrt.DYN_GATED["cutdynname"]
DYNS = [("decided", "cutdyn", DYN % (5, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0), 5, 5, "", 0), ("no line", "cutdyn", "", 5, 5, "", 1),
        *(("column %d" % i, "cutdyn", DYN % tuple(9 if j == i else v for j, v in enumerate((5, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0))), 5, 5, "", 1) for i in range(13)),
        ("a call that did not return", "cutdyn", DYN % (4, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0), 5, 4, "", 3),
        ("badarg", "cutdynbad", DYN % (1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), 1, 1, "", 0),
        ("undef", "cutdynundef", DYN % (1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0), 1, 1, "", 0),
        ("a builtin that raises", "cutdynexit", DYN % (1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0), 1, 1, "", 0),
        ("an unlinked name", "cutdynnone", DYN % (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1), 1, 1, "", 0),
        ("an unlinked name, another answer", "cutdynnone", DYN % (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0), 1, 1, "", 2),
        ("the instance ended at the call", "cutdynname", "", 1, 0, SAID, 0), ("it ended elsewhere", "cutdynname", "", 1, 0, "", 1),
        ("it did not end", "cutdynname", DYN % (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1), 1, 1, "", 4),
        ("a program not listed", "cutrows", "", 1, 1, "", 1), ("a program without dynamic calls", "cutrows", "", 0, 0, "", 0)]
for name, program, text, made, returned, said, want in DYNS:
    with tempfile.NamedTemporaryFile("w") as log:
        log.write(said); log.flush()
        got = cutrt.applies_not_decided(program, text, collections.Counter({"rt.ApplyMfa": made}), collections.Counter({"rt.ApplyMfa": returned}), log.name)
    if len(got) != want:
        print("FAIL C26, %s: %r, not %d" % (name, got, want)); bad += 1
# C9's line of the sends: calls judged, undecided
SENT = "- C9 arguments of rt.Send: destination and message judged at %d calls (undecided %d)\n"
for name, text, calls, returned, want in (("decided", SENT % (4, 0), 4, 4, 0), ("none", "", 0, 0, 0), ("no line", "", 4, 4, 1),
                                          ("a word not read", SENT % (3, 1), 4, 4, 1), ("a call not judged", SENT % (3, 0), 4, 4, 1),
                                          ("a call that did not return", SENT % (4, 0), 4, 3, 1)):
    got = cutrt.sends_not_decided(text, collections.Counter({"rt.Send": calls}), collections.Counter({"rt.Send": returned}))
    if len(got) != want:
        print("FAIL Send, %s: %r, not %d" % (name, got, want)); bad += 1
# C18's and C21's lines of GcAlloc, check.py's words: (slots, registers, moved, undecided, truncated), (calls, undecided, truncated, incomplete)
GC = ("- C21 rt.GcAlloc at its calls that collected: stack slots %d, registers %d; at all its calls: moved %d, undecided %d, truncated %d\n"
      "- C18 rt.GcAlloc         calls %d  stack words compared 90  root-slot writes 4 (in 1 calls)  undecided %d  truncated %d  chain-incomplete %d  red 0\n"
      "- rt.GcAlloc             events      3  no-return    0  hard-failures 0  c10-roots 9 (moved 6, kept outside the evacuated block 3, undecided %d)\n")
ROOTS, STACK = (4, 3, 5, 0, 0), (3, 0, 0, 0, 0)
GCS = [("decided", GC % (ROOTS + STACK), 3, 1, 0), ("no call", "", 0, 0, 0), ("no call collected", GC % (ROOTS + STACK), 3, 0, 1),
       ("a call that did not return", GC % (ROOTS + (2, 0, 0, 0, 0)), 2, 1, 2), ("no lines", "", 3, 1, 1),
       *(("C21, column %d" % i, GC % (ROOTS[:i] + (int(i > 2),) + ROOTS[i + 1:] + STACK), 3, 1, 1) for i in range(5)),
       *(("C18, column %d" % i, GC % (ROOTS + STACK[:i] + (1,) + STACK[i + 1:]), 3, 1, 1) for i in range(5))]
for name, text, returned, collected, want in GCS:
    c = collections.Counter({} if name == "no call" else {"rt.GcAlloc": 3})
    got = cutrt.gc_not_decided(text, c, collections.Counter({"rt.GcAlloc": returned}), collected)
    if len(got) != want:
        print("FAIL GcAlloc, %s: %r, not %d" % (name, got, want)); bad += 1
for name, roots, collected, want in (("none collected", (0, 0, 0, 0, 0), 0, 0), ("a root not read", (0, 0, 0, 1, 0), 1, 1)):
    got = cutrt.gc_not_decided(GC % (roots + STACK), collections.Counter({"rt.GcAlloc": 3}), collections.Counter({"rt.GcAlloc": 3}), collected, False)
    if len(got) != want:
        print("FAIL GcAlloc of another program, %s: %r, not %d" % (name, got, want)); bad += 1
# a program of SWITCHED: C11's line (each builtin switched out in a call), and C9's, C21's and C18's of its 22 direct calls
C11 = "- C11 admitted builtins that yield part-way (calls switched out, of them with a signal fetch meanwhile): %s; processes ended by an exit meanwhile: 0\n"
YIELD = ("- thunk.bifDirect        events     22  no-return    0  hard-failures 0  csr-moved-as-root 0  c9-results %d (undecided %d)  c11 22  c10-roots 9 (moved 6, of them weak 0, kept outside the evacuated block 3, undecided %d)\n"
         "- C21 roots checked: stack slots 1 (at a call that collected 1), undecided %d; raw heap pointers 0; calls whose walk of the frames was cut short %d\n"
         "- C18 thunk.bifDirect    calls %d  stack words compared 90  root-slot writes 4 (in 1 calls)  undecided %d  truncated %d  chain-incomplete %d  red 0\n")
GOOD = (22, 0, 0, 0, 0, 22, 0, 0, 0)
ok = lambda ms, n=GOOD: C11 % (", ".join("%s 2 (0)" % m for m in ms) or "none") + YIELD % n
INTS = cutrt.SWITCHED["cutint"]
OUT = [("no lines", "cutint", "", 22, len(INTS) + 4), ("another program", "cutheap", "", 22, 0), ("a call that did not return", "cutint", ok(INTS), 21, 1),
       *(("column %d" % i, "cutint", ok(INTS, GOOD[:i] + (3,) + GOOD[i + 1:]), 22, 1) for i in range(len(GOOD))),
       *(("all of %s" % p, p, ok(ms), 22, 0) for p, ms in cutrt.SWITCHED.items()), *(("none of %s" % p, p, ok(()), 22, len(ms)) for p, ms in cutrt.SWITCHED.items()),
       *(("all but %s" % m, p, ok([o for o in ms if o != m]), 22, 1) for p, ms in cutrt.SWITCHED.items() for m in ms)]
for name, program, text, returned, want in OUT:
    got = cutrt.yields_not_decided(program, text, collections.Counter({"thunk.bifDirect": 22}), collections.Counter({"thunk.bifDirect": returned}))
    if len(got) != want:
        print("FAIL switched out, %s: %r, not %d" % (name, got, want)); bad += 1
# a program that raises on a wrong answer: cutrt.sh's rows for it hold the `halt/2` that ends it, so that one that raised is not measured
class Nm:
    stdout = ""
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cutrt.sh")) as f:
    ROWS = {l.split(" ")[0]: l.split(" ")[2].strip().strip('"') for l in f if l.startswith(("cutalloc ", "cutyield ", "cutint ", "cutwide "))}
if sorted(ROWS) != ["cutalloc", "cutint", "cutwide", "cutyield"]:
    print("FAIL: cutrt.sh's rows of the programs that raise on a wrong answer: %r" % ROWS); bad += 1
NATIVE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/abi_names/native_thunk.rs")
ENDS = [("halt", "thunk.applyMfaPacked", 0), ("raise", "rt.Raise", 1)]
cutrt.subprocess.run = lambda *a, **k: Nm
for program, rows in ROWS.items():
    for name, last, want in ENDS:
        with tempfile.TemporaryDirectory() as d:
            c = "rt.GcAlloc" if program == "cutalloc" else "thunk.bifDirect"
            n = 3 if program == "cutalloc" else 22
            done = {"callee": c, "site": "cut", "post": {"c21_collected": True}}
            with open(os.path.join(d, "events.jsonl"), "w") as f:
                f.write("".join(json.dumps(e) + "\n" for e in [done] * n + [{"callee": last, "site": "cut", "post": None if name == "halt" else {}}]))
            with open(os.path.join(d, "check.txt"), "w") as f:
                f.write((GC % (ROOTS + STACK) if program == "cutalloc" else ok(cutrt.SWITCHED[program])) + "- %s events 1 hard-failures 0\n" % last)
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as err:
                rc = cutrt.image("cut", program, rows, d, NATIVE)
        if rc != want or (want and err.getvalue() != "cutrt: %s is there for thunk.applyMfaPacked, which it did not call\n" % program):
            print("FAIL %s that ends in %s: %d %r" % (program, name, rc, err.getvalue())); bad += 1
# cutlate: the call that raises has to be the one the process was switched out in
def call(rax, was, now, callee="thunk.bifDirect"):
    return {"callee": callee, "site": "cut", "pre": {"rt": {"context_switches": was}}, "post": {"regs": {"rax": rax}, "rt": {"context_switches": now}}}
NV = int(json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rows.json")))["consts"]["theNonValue"], 0)
LATES = [("raised after it", [call(15, 1, 1), call(NV, 1, 2)], 0), ("raised, switched out in no call", [call(15, 1, 1), call(NV, 1, 1)], 1),
         ("switched out in the call before", [call(15, 1, 2), call(NV, 2, 2)], 1), ("nothing raised", [call(15, 1, 1), call(15, 1, 2)], 1),
         ("another callee", [call(15, 1, 1), call(15, 1, 1), call(NV, 1, 2, "thunk.applyMfaPacked")], 1)]
for name, events, want in LATES:
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, "events.jsonl"), "w") as f:
            f.write("".join(json.dumps(e) + "\n" for e in events))
        with open(os.path.join(d, "check.txt"), "w") as f:
            f.write(ok(cutrt.SWITCHED["cutlate"], (2,) + GOOD[1:5] + (2,) + GOOD[6:]) + "- thunk.applyMfaPacked events 1 hard-failures 0\n")
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as err:
            rc = cutrt.image("cut", "cutlate", "thunk.bifDirect", d, NATIVE)
    if rc != want or (want and err.getvalue() != "cutrt: cutlate: not decided: no builtin raised after the process was switched out in it\n"):
        print("FAIL cutlate, %s: %d %r" % (name, rc, err.getvalue())); bad += 1
suspends = {m for m, s in check.admitted_builtins().items() if s}
single = {m for ms in cutrt.SWITCHED.values() for m in ms}
if single & cutrt.CONCURRENT:
    print("FAIL: a concurrent-only switch also listed as certified"); bad += 1
listed = single | cutrt.CONCURRENT
# In the concurrent program, omitting any one of these calls must fail C11.
for missing in cutrt.CONCURRENT:
    seen = {m: [1, 1] for m in listed if m != missing}
    if check.yielding_missing(check.admitted_builtins(), seen, 1) != [missing + " never switched out in a call"]:
        print("FAIL: sfrows does not require a switch in " + missing); bad += 1
if suspends != listed:
    print("FAIL: ADMITTED's builtins that yield part-way and cutrt.py's differ: %s" % sorted(suspends ^ listed)); bad += 1
# the table's text: what does not change it, and what check.py cannot read
TABLE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/mach_verify/linear/table.rs")).read()
AFTER = "pauses: Pauses::AfterReading"
for name, new, want in [("spaces", "pauses :  Pauses :: AfterReading", 0), ("a comment", AFTER + ", // pauses: Pauses::Never\n", 0),
                        ("no pauses", "", 2), ("an unknown one", "pauses: Pauses::Sometimes", 2), ("a longer name", "pauses: Pauses::NeverMind", 2),
                        ("two of them", AFTER + ", pauses: Pauses::Never", 2), ("another column", AFTER + ", waits: true", 2)]:
    rows, rc = None, 0
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            rows = check.admitted_rows(TABLE.replace(AFTER, new, 1))
        except SystemExit as e:
            rc = e.code
    if AFTER not in TABLE or rc != want or (rc == 0 and rows != check.admitted_rows()):
        print("FAIL the table with %s: %r" % (name, rc)); bad += 1
# the summary: an entry that no program calls is refused only when every function of cutnot.erl that calls it is
HEAD = "name\tmodule_info\tnarrow\tlower_rt\tselection\tunmodeled_relocs\tthunks\n"
SUMMARY = [("refused", ["instr"], "", "refused", 0), ("one taken, one refused", ["instr", "accept"], "", "unknown", 1), ("no function", [], "", "unknown", 1),
           ("taken and called", ["accept"], "%s\tp\tGcAlloc\tlinked\t1\t1\t0\n", "called", 0),
           ("taken, and a program refused", ["accept"], "%s\tp\trt.GcAlloc\trefused\tno\t-\t-\n", "unknown", 1),
           ("refused, and a program refused", ["instr"], "%s\tp\trt.GcAlloc\trefused\tno\t-\t-\n", "refused", 0)]
for name, narrow, called, want, status in SUMMARY:
    with tempfile.TemporaryDirectory() as d:
        put = lambda f, text: (open(os.path.join(d, f), "w").write(text), os.path.join(d, f))[1]
        src = put("src", "    GcAlloc => beamrt_gc_alloc_thunk;\n")
        table = put("tsv", "".join(called % b for b in ("strict", "cut")) if called else "")
        cen = put("census", HEAD + "".join("cutnot:f%d/1\t0\t%s\taccept\taccept\t-\tbeamrt_gc_alloc_thunk\n" % kv for kv in enumerate(narrow)))
        with contextlib.redirect_stdout(io.StringIO()) as out:
            rc = cutrt.summary(table, cen, cen, src)
        if rc != status or [l.split("\t")[2] for l in out.getvalue().splitlines()] != [want] * 2:
            print("FAIL summary, %s: %d %r" % (name, rc, out.getvalue())); bad += 1
# what check.py itself holds against run.sh's C16 and C17
names = [k for c in ("C16", "C17") for k in check.OBSERVED[c][1]] + ["c17-none-undecided"]
for k in names:
    if not cutrt.NOT_DECIDED.search(k):
        print("FAIL: %s is not read as not decided" % k); bad += 1
print("test_cutrt: %d cases" % (len(CASES) + 14 + len(CMPS) + len(DYNS) + len(GCS) + 2 + len(OUT) + 1 + len(ENDS) * len(ROWS) + len(LATES) + len(SUMMARY) + len(names)))
sys.exit(1 if bad else 0)
