"""Negative control of the U-ORACLE-CALLTYPES gate (calltypes.sh runs it first; needs escript, no
gdb): a synthetic probe record through ana.py and `r1.escript --check`. A record whose results lie
in their beam_call_types return types passes; each alteration must fail as it should: a result
outside its type and a float that is not finite exit 4, anything not read, not named or not judged exits 2, an empty or cut-off
record exits 2."""
import json, os, subprocess, sys, tempfile

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here = os.path.dirname(os.path.abspath(__file__))
repo = os.path.abspath(os.path.join(here, "../../.."))
ATOMS = ["erlang", "apply", "byte_size", "self", "tuple_to_list", "true", "atom_to_list", "node", "length", "map_keys", "maps", "keys", "halt", "spawn_monitor", "put", "float", "get"]
A = {n: i for i, n in enumerate(ATOMS)}


def packed(m, f, n):
    return A[m] | A[f] << 16 | n << 32


def lst(*xs):
    t = ["nil"]
    for x in reversed(xs):
        t = ["cons", x, t]
    return t


def b(m, f, args, res):
    return {"t": "B", "k": "A", "key": packed(m, f, len(args)), "args": args, "res": res}


FLT = lambda bits: ["float", bits]
MAX, INF, NAN = 0x7FEFFFFFFFFFFFFF, 0x7FF << 52, 0x7FF8 << 48
INT, BIN = ["int", 3], ["bin", 24, "616263"]
ATOM = lambda n: ["atom", A[n]]
w = lambda n: A[n] << 6 | 0x0B
END = {"t": "end", "bad": 0}
GOOD = [b("erlang", "byte_size", [BIN], INT), b("erlang", "self", [], ["pid"]),
        b("erlang", "tuple_to_list", [["tuple", [INT, BIN]]], lst(INT, BIN)),
        b("erlang", "byte_size", [["bin", 32768, None]], ["int", 4096]),
        b("erlang", "length", [lst(["int", -(1 << 70)], ["int", 1 << 20000])], ["int", 2]),
        b("maps", "keys", [["map", [["pid"], ["pid"]], [INT, BIN]]], lst(["pid"], ["pid"])),
        {"t": "B", "k": "P", "key": [w("erlang"), w("length"), 1], "args": [["big"]], "res": INT},
        b("erlang", "apply", [ATOM("erlang"), ATOM("byte_size"), lst(BIN)], INT)]


def add(*rs):
    return GOOD + list(rs) + [END]


CASES = [  # (name, records, ana's exit, r1's exit)
    ("results in their types", add(), 0, 0),
    ("byte_size answers an atom", add(b("erlang", "byte_size", [BIN], ATOM("true"))), 0, 4),
    ("byte_size answers a negative integer", add(b("erlang", "byte_size", [BIN], ["int", -1])), 0, 4),
    ("self answers a reference", add(b("erlang", "self", [], ["ref"])), 0, 4),
    ("spawn_monitor answers a pid and a reference", add(b("erlang", "spawn_monitor", [ATOM("maps"), ATOM("keys"), lst(INT)], ["tuple", [["pid"], ["ref"]]])), 0, 0),
    ("spawn_monitor answers them swapped", add(b("erlang", "spawn_monitor", [ATOM("maps"), ATOM("keys"), lst(INT)], ["tuple", [["ref"], ["pid"]]])), 0, 4),
    ("spawn_monitor answers an integer for the pid", add(b("erlang", "spawn_monitor", [ATOM("maps"), ATOM("keys"), lst(INT)], ["tuple", [INT, ["ref"]]])), 0, 4),
    ("a pid and a reference in a tuple", add(b("erlang", "spawn_monitor", [["big"]], ["tuple", [["pid"], ["ref"]]])), 0, 0),
    ("the two the wrong way round", add(b("erlang", "spawn_monitor", [["big"]], ["tuple", [["ref"], ["pid"]]])), 0, 4),
    ("a pid as a map's value", add(b("maps", "put", [INT, ["pid"], ["map", [], []]], ["map", [INT], [["pid"]]])), 0, 0),
    ("a reference for the pid put in a map", add(b("maps", "put", [INT, ["pid"], ["map", [], []]], ["map", [INT], [["ref"]]])), 0, 4),
    ("a pid in a list of a map's keys", add(b("maps", "keys", [["map", [["pid"]], [INT]]], lst(["pid"]))), 0, 0),
    ("a reference in it", add(b("maps", "keys", [["map", [["pid"]], [INT]]], lst(["ref"]))), 0, 4),
    ("tuple_to_list answers a tuple", add(b("erlang", "tuple_to_list", [["tuple", [INT]]], ["tuple", [INT]])), 0, 4),
    ("atom_to_list answers a binary", add(b("erlang", "atom_to_list", [ATOM("true")], BIN)), 0, 4),
    ("a dynamic call's wrong answer", add({"t": "B", "k": "P", "key": [w("erlang"), w("byte_size"), 1], "args": [BIN], "res": BIN}), 0, 4),
    ("the builtin behind erlang:apply/3 answers wrong", add(b("erlang", "apply", [ATOM("erlang"), ATOM("byte_size"), lst(BIN)], BIN)), 0, 4),
    ("an argument too large to read, a wrong answer", add(b("erlang", "length", [["big"]], ATOM("true"))), 0, 4),
    ("a NIF's answer of a builtin's name outside its type", add({"t": "N", "m": A["erlang"], "f": A["byte_size"], "a": 1, "args": [BIN], "res": ["nil"]}), 0, 4),
    ("a result over the node limit", add(b("erlang", "tuple_to_list", [["tuple", [INT]]], ["big"])), 2, None),
    ("an unreadable word in a result", add(b("erlang", "tuple_to_list", [["tuple", [INT]]], lst(["unreadable"]))), 2, None),
    ("a header word in a result", add(b("erlang", "self", [], ["raw", 64])), 2, None),
    ("an argument outside the type a returned call proves", add(b("erlang", "byte_size", [INT], INT)), 0, 4),
    ("an argument's fun descriptor not read", add(b("erlang", "length", [lst(["fun", None, []])], ["int", 1])), 2, None),
    ("finite floats in a result, an argument and a message", add(b("erlang", "float", [FLT(MAX)], FLT(MAX)), {"t": "M", "msg": lst(FLT(1), FLT(1 << 63))}), 0, 0),
    ("an infinity in a result", add(b("erlang", "float", [INT], FLT(INF))), 4, None),
    ("a NaN deep in a result", add(b("erlang", "get", [INT], ["map", [INT], [lst(["tuple", [INT, FLT(NAN)]])]])), 4, None),
    ("an infinity in an argument", add(b("erlang", "byte_size", [FLT(INF | 1 << 63)], INT)), 4, None),
    ("an infinity in a fun an argument holds", add(b("erlang", "length", [lst(["fun", {"arity": 0, "code": 1, "code_sym": "beamx"}, [FLT(INF)]])], ["int", 1])), 4, None),
    ("a NaN in a message", add({"t": "M", "msg": ["tuple", [FLT(NAN)]]}), 4, None),
    ("a NaN in a NIF's argument", add({"t": "N", "m": A["erlang"], "f": A["byte_size"], "a": 1, "args": [FLT(NAN)], "res": INT}), 4, None),
    ("an infinity beside a result not read", add(b("erlang", "tuple_to_list", [["tuple", [FLT(INF)]]], ["big"])), 4, None),
    ("a message over the node limit", add({"t": "M", "msg": ["big"]}), 2, None),
    ("an unreadable word in a message", add({"t": "M", "msg": lst(INT, ["tuple", [["unreadable"]]])}), 2, None),
    ("a header word in a message", add({"t": "M", "msg": ["raw", 64]}), 2, None),
    ("a message's fun descriptor not read", add({"t": "M", "msg": lst(["fun", None])}), 2, None),
    ("an infinity in a message with a word not read", add({"t": "M", "msg": lst(["unreadable"], FLT(INF))}), 4, None),
    ("a float not read in a message", add({"t": "M", "msg": ["float", None]}), 2, None),
    ("a direct id with no row", add({"t": "B", "k": "D", "key": 99999, "args": [], "res": INT}), 2, None),
    ("a name past the atom table", add({"t": "B", "k": "A", "key": 0xFFF0 | 1 << 32, "args": [INT], "res": INT}), 2, None),
    ("halt/2 did not return", add({"t": "L", "k": "A", "key": packed("erlang", "halt", 2)}), 0, 0),
    ("halt/2 did not return twice", add(*[{"t": "L", "k": "A", "key": packed("erlang", "halt", 2)}] * 2), 2, None),
    ("a plain builtin's return not seen", add({"t": "L", "k": "A", "key": packed("erlang", "byte_size", 1)}), 2, None),
    ("a call resolved to a function of the image", add({"t": "X", "k": "P", "key": [w("maps"), w("keys"), 1], "sym": "beamx__maps__keys__1"}), 0, 0),
    ("a builtin's answer taken for an entry", add({"t": "X", "k": "A", "key": packed("erlang", "byte_size", 1), "sym": "beamc_xret"}), 2, None),
    ("an address inside a function", add({"t": "X", "k": "A", "key": packed("maps", "keys", 1), "sym": "beamx__maps__keys__1+8"}), 2, None),
    ("a probe error", add({"t": "err", "e": "x"}), 2, None),
    ("a breakpoint not set", GOOD + [{"t": "end", "bad": 1}], 2, None),
    ("the record cut off", GOOD, 2, None),
    ("no builtin returned", [END], 2, None),
    ("only a function without a return type", [b("maps", "self", [], INT), END], 0, 2),
]


def main():
    bad = 0
    for name, recs, ea, er in CASES:
        with tempfile.TemporaryDirectory() as d:
            p = lambda f: os.path.join(d, f)
            json.dump(ATOMS, open(p("atoms.json"), "w"))
            with open(p("orc.jsonl"), "w") as f:
                f.write("".join(json.dumps(r) + "\n" for r in recs))
            a = subprocess.run([sys.executable, os.path.join(here, "ana.py"), p("orc.jsonl"), p("atoms.json"), repo, "-", p("out"), "erlang:halt/2"], capture_output=True, text=True)
            if a.returncode != ea:
                print("FAIL %s: ana.py exit %d, expected %d\n%s" % (name, a.returncode, ea, (a.stdout + a.stderr)[-600:])); bad += 1; continue
            if er is None:
                continue
            r = subprocess.run(["escript", os.path.join(here, "r1.escript"), "--check", p("out/r1-cases.txt")], capture_output=True, text=True)
            if r.returncode != er:
                print("FAIL %s: r1.escript exit %d, expected %d\n%s" % (name, r.returncode, er, (r.stdout + r.stderr)[-900:])); bad += 1
    if bad:
        sys.exit(1)
    print("test_calltypes: %d records, every wrong answer and every float that is not finite exits 4, everything not read or not judged exits 2" % len(CASES))


if __name__ == "__main__":
    main()
