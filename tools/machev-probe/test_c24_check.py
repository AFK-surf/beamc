"""C24 negative control (HEAP-ALIGN, `MachEv.HeapAlignKept`): real runs only enter rows with the heap
register aligned, so they cannot tell the preservation form (aligned at the call => aligned at the
return) from "a row that moves the register returns it aligned". These cases can: `check.c24_check`
must pass a row entered misaligned that moves the register by whole words (the runtime's relative
bumps do exactly this; the "moved => aligned" form would be false there), and turn red on a row
entered aligned that returns it misaligned. No gdb: `python3 tools/machev-probe/test_c24_check.py`
(run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

CASES = [  # (name, heap register at the call, at the return, C24 red?)
    ("aligned, kept", 0x7f0000001000, 0x7f0000001000, False),
    ("aligned, bumped 3 words", 0x7f0000001000, 0x7f0000001018, False),
    ("aligned, collected to a new block", 0x7f0000001000, 0x7f0000200000, False),
    ("misaligned entry, bumped 2 words (moved, still misaligned)", 0x7f0000001004, 0x7f0000001014, False),
    ("misaligned entry, kept", 0x7f0000001004, 0x7f0000001004, False),
    ("aligned entry, returned misaligned", 0x7f0000001000, 0x7f0000001004, True),
    ("aligned entry, kept-looking but off by one", 0x7f0000001008, 0x7f0000001009, True),
]
errors = []
for name, pre, post, red in CASES:
    stats, fails = collections.Counter(), []
    check.c24_check("rt.Test", pre, post, stats, lambda cl, msg: fails.append(cl))
    if bool(fails) != red:
        errors.append("%s: expected %s, got %r" % (name, "red" if red else "pass", fails))
    if (pre % 8 != 0) != (stats[("rt.Test", "C24 entered misaligned")] == 1):
        errors.append("%s: entered-misaligned count %r" % (name, dict(stats)))
if errors:
    print("C24 negative control FAILED:\n  " + "\n  ".join(errors))
    sys.exit(1)
print("C24 negative control: %d cases ok (2 misaligned entries pass, 2 aligned->misaligned red)" % len(CASES))
