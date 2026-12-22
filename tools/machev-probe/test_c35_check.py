"""C35 negative control (what compiled code hands the builtin thunks): synthetic calls, no gdb.
`python3 tools/machev-probe/test_c35_check.py` (run.sh runs it first)."""
import collections, json, os, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

ATOMS = ["erlang", "exit", "apply", "lists", "map", "put"]
DBIF = {0: "erlang:exit/1", 1: "erlang:put/2", 3: "erlang:halt/0", 4: "erlang:=:=/2"}
key = lambda i, mod=0: i << 20 | mod
mfa = lambda m, f, n: ATOMS.index(m) | ATOMS.index(f) << 16 | n << 32
D, P = "bifDirect", "applyMfa"
CASES = [  # name, sem, word, atoms, red on any image, red on a certified one, undecided
    ("an admitted direct builtin", D, key(0), ATOMS, 0, 0, 0),
    ("one that is not admitted", D, key(1), ATOMS, 0, 1, 0),
    ("an id past the table", D, key(2), ATOMS, 1, 1, 0),
    ("another module's atom", D, key(0, 3), ATOMS, 1, 1, 0),
    ("a module that is no atom", D, key(0, 99), ATOMS, 1, 1, 0),
    ("a high bit of the register set", D, key(0) | 1 << 32, ATOMS, 1, 1, 0),
    ("an admitted one whose name is no atom", D, key(3), ATOMS, 0, 1, 0),
    ("an admitted one with a colon in its name", D, key(4), ATOMS + ["=:="], 0, 0, 0),
    ("the same, whose name is no atom", D, key(4), ATOMS + ["="], 0, 1, 0),
    ("a direct key, no atom table", D, key(0), None, 0, 0, 1),
    ("a packed export", P, mfa("lists", "map", 2), ATOMS, 0, 0, 0),
    ("apply/3 at the resolver", P, mfa("erlang", "apply", 3), ATOMS, 0, 1, 0),
    ("apply/2 at the resolver", P, mfa("erlang", "apply", 2), ATOMS, 0, 1, 0),
    ("an apply/1 of the program's", P, mfa("erlang", "apply", 1), ATOMS, 0, 0, 0),
    ("a packed atom past the table", P, 99 | 1 << 32, ATOMS, 0, 0, 1),
]


def main():
    bad = 0
    for name, sem, word, atoms, any_image, certified_image, undecided in CASES:
        for certified, red in ((False, any_image), (True, certified_image)):
            stats, fails = collections.Counter(), []
            check.entry_check({"callee": "t"}, sem, word, stats, lambda cl, msg: fails.append(cl), DBIF, {"erlang:exit/1": False, "erlang:halt/0": False, "erlang:=:=/2": False}, atoms, certified)
            if len(fails) != red or stats[("t", "c35-undecided")] != undecided or any(not f.startswith("C35 GATE") for f in fails):
                print("FAIL %s (certified %s): %s %s" % (name, certified, fails, dict(stats))); bad += 1
    # check.py itself, one call, runs to its last line whatever the image's entry, and A1 misses the return of the thunk it names
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory() as tmp:
        events = os.path.join(tmp, "events.jsonl")
        with open(events, "w") as o:
            for e in ({"meta": {"code_start": 4096}},
                      {"callee": "thunk.applyMfaPacked", "pre": {"regs": dict.fromkeys(check.REGNO.values(), 0), "pe": "00" * 24}, "post": None}):
                o.write(json.dumps(e) + "\n")
        for entry in ("any", "packed", "direct"):
            run = subprocess.run([sys.executable, os.path.join(here, "check.py"), os.path.join(here, "rows.json"), events, "--certified-image", entry],
                                 capture_output=True, text=True)
            if run.returncode not in (0, 3, 4) or "- C11 admitted builtins" not in run.stdout or ("A1 not observed" in run.stdout) != (entry != "any"):
                print("FAIL check.py --certified-image %s: exit %d %s" % (entry, run.returncode, run.stderr[-300:])); bad += 1
    if bad:
        sys.exit(1)
    print("test_c35_check: %d calls, each on a certified image and on another" % len(CASES))


if __name__ == "__main__":
    main()
