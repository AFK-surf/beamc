"""Argument-row negative control (K2 `ARG_ADMITTED`, #1772): `check.arg_rows` reads the table in
full (a row it cannot read, or a count that disagrees, exits 2) and `check.arg_row_match` matches a
call to a row only on the arguments the row names: the right atom, `[]`, a 2-tuple whose first
element is the atom; every other argument is no row (the call is not argument-admitted and its
clauses are the non-admitted ones); an unreadable word or an atom with no name is undecided, never
a match. No gdb: `python3 tools/machev-probe/test_argrow_check.py` (run.sh runs it first)."""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

# the table of #1772 (`2358334e`), as table.rs writes it
TABLE = '''
pub const ARG_ADMITTED_COUNT: usize = 8;
pub const ARG_ADMITTED: [ArgAdmitted; ARG_ADMITTED_COUNT] = [
    ArgAdmitted { module: "erlang", function: "finish_loading", arity: 1, pats: [ArgPat::Nil, ArgPat::Any] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("trap_exit"), ArgPat::Atom("true")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("priority"), ArgPat::Atom("max")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("priority"), ArgPat::Atom("high")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("message_queue_data"), ArgPat::Atom("off_heap")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("async_dist"), ArgPat::Atom("true")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Atom("monitor_nodes"), ArgPat::Atom("true")] },
    ArgAdmitted { module: "erlang", function: "process_flag", arity: 2, pats: [ArgPat::Pair("monitor_nodes"), ArgPat::Atom("true")] },
];
'''
NAMES = ["true", "false", "trap_exit", "priority", "max", "high", "low", "message_queue_data", "off_heap",
         "on_heap", "async_dist", "monitor_nodes", "other"]


def a(name):
    return NAMES.index(name) << 6 | 0x0B


NIL, PF, FL = 0x1B, "erlang:process_flag/2", "erlang:finish_loading/1"
CASES = [  # (name, mfa, argw, expected)
    ("finish_loading([])", FL, [[NIL, -1], [0, -1]], 0),
    ("finish_loading([x])", FL, [[0x1001, -1], [0, -1]], None),
    ("trap_exit true", PF, [[a("trap_exit"), -1], [a("true"), -1]], 1),
    ("trap_exit false", PF, [[a("trap_exit"), -1], [a("false"), -1]], None),
    ("priority max", PF, [[a("priority"), -1], [a("max"), -1]], 2),
    ("priority high", PF, [[a("priority"), -1], [a("high"), -1]], 3),
    ("priority low", PF, [[a("priority"), -1], [a("low"), -1]], None),
    ("message_queue_data off_heap", PF, [[a("message_queue_data"), -1], [a("off_heap"), -1]], 4),
    ("message_queue_data on_heap", PF, [[a("message_queue_data"), -1], [a("on_heap"), -1]], None),
    ("async_dist true", PF, [[a("async_dist"), -1], [a("true"), -1]], 5),
    ("monitor_nodes true", PF, [[a("monitor_nodes"), -1], [a("true"), -1]], 6),
    ("{monitor_nodes, Opts} true", PF, [[0x2002, a("monitor_nodes")], [a("true"), -1]], 7),
    ("{other, Opts} true", PF, [[0x2002, a("other")], [a("true"), -1]], None),
    ("a 3-tuple true", PF, [[0x2002, -1], [a("true"), -1]], None),
    ("a small integer flag", PF, [[0x1F, -1], [a("true"), -1]], None),
    ("unreadable tuple", PF, [[0x2002, None], [a("true"), -1]], "undecided"),
    ("an atom with no name", PF, [[99 << 6 | 0x0B, -1], [a("true"), -1]], "undecided"),
    ("no argument words", PF, None, "undecided"),
    ("another builtin", "erlang:process_flag/3", [[a("trap_exit"), -1], [a("true"), -1]], None),
]


def main():
    rows = check.arg_rows(TABLE)
    bad = 0
    if len(rows) != 8 or rows[7] != (PF, [("pair", "monitor_nodes"), ("atom", "true")]) or rows[0] != (FL, [("nil",), ("any",)]):
        print("FAIL parse: %r" % rows); bad += 1
    for name, mfa, argw, want in CASES:
        got = check.arg_row_match(rows, mfa, argw, NAMES)
        if got != want:
            print("FAIL %s: %r, expected %r" % (name, got, want)); bad += 1
    # a call that does not return: undecided when it matches a row or may match one, else not an argument row's
    for name, mfa, argw, want in CASES:
        got = check.arg_row_no_return(rows, mfa, argw, NAMES)
        if got != (None if want is None else "%s row %s" % (mfa, "?" if want == "undecided" else want)):
            print("FAIL no return, %s: %r" % (name, got)); bad += 1
    if check.arg_rows("no table here") != []:
        print("FAIL: a table.rs without ARG_ADMITTED must read as no rows"); bad += 1
    # fail closed: a short count, an unknown pattern
    for broken in (TABLE.replace("COUNT: usize = 8", "COUNT: usize = 9"), TABLE.replace('ArgPat::Atom("max")', 'ArgPat::Int(3)')):
        try:
            check.arg_rows(broken)
            print("FAIL: a table read short did not exit"); bad += 1
        except SystemExit as e:
            if e.code != 2:
                print("FAIL: exit %r, expected 2" % e.code); bad += 1
    if bad:
        sys.exit(1)
    print("test_argrow_check: %d matches, the table read in full, a short read exits 2" % len(CASES))


if __name__ == "__main__":
    main()
