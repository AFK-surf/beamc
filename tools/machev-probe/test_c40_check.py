"""C40 negative control (R-RT-ROW-DATA, P2 BsCreateBin): `bscreate.check` passes valid
`BsCreateBin` (opcode 48) fast-path/slow-path ok and `error:badarg` / `error:system_limit`
results, and catches non-bitstring returns, `CTX_EXC` writes on ok, wrong exception class or
reason, `pending_exit` mutation, and invalid `rax`."""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bscreate  # noqa: E402

ATOMS = ["false", "true", "badarg", "system_limit", "badmatch"]
ATOM_BADARG = (2 << 6) | 0x0B
ATOM_SYSTEM_LIMIT = (3 << 6) | 0x0B
ATOM_BADMATCH = (4 << 6) | 0x0B

EXC0 = {"class": 0, "reason": 0, "trace": 0}
EXC_BADARG = {"class": bscreate.EXC_ERROR, "reason": ATOM_BADARG, "trace": 0}
EXC_SYSLIM = {"class": bscreate.EXC_ERROR, "reason": ATOM_SYSTEM_LIMIT, "trace": 0}
EXC_BADMATCH = {"class": bscreate.EXC_ERROR, "reason": ATOM_BADMATCH, "trace": 0}


def ev(rax, post_is_bs=True, post_exc=None, post_gc=0, pe_pre="00", pe_post="00", op=48):
    return {
        "id": 1,
        "callee": "rt.Prim",
        "site": "t",
        "pre": {
            "bs_create": {
                "op": op,
                "nargs": 2,
                "exc": EXC0,
                "x0": 0,
                "x0_is_bitstring": False,
                "gc": 0,
                "pending_exit": pe_pre,
            }
        },
        "post": {
            "regs": {"rax": rax},
            "bs_create": {
                "exc": EXC0 if post_exc is None else post_exc,
                "x0": 0x1002 if post_is_bs else 0x0B,
                "x0_is_bitstring": post_is_bs,
                "gc": post_gc,
                "pending_exit": pe_post,
            },
        },
    }


def run(e):
    stats = collections.Counter()
    fails = []
    bscreate.check(e, ATOMS, stats, lambda cl, msg: fails.append((cl, msg)))
    return fails, stats


GOOD = [
    ("ok fast path", ev(1, post_is_bs=True, post_gc=0)),
    ("ok slow path collecting", ev(1, post_is_bs=True, post_gc=1)),
    ("fail badarg", ev(0, post_is_bs=False, post_exc=EXC_BADARG)),
    ("fail system_limit", ev(0, post_is_bs=False, post_exc=EXC_SYSLIM)),
]

RED = [
    ("bad op", ev(1, op=47), "C40 op"),
    ("bad rax", ev(2), "C40 result"),
    ("ok writes exc", ev(1, post_exc=EXC_BADARG), "C40 exc"),
    ("ok non-bitstring", ev(1, post_is_bs=False), "C40 result"),
    ("ok changes pending_exit", ev(1, pe_post="01"), "C40 pending_exit"),
    ("fail missing error class", ev(0, post_exc=EXC0), "C40 class"),
    ("fail wrong reason", ev(0, post_exc=EXC_BADMATCH), "C40 reason"),
    ("fail changes pending_exit", ev(0, post_exc=EXC_BADARG, pe_post="01"), "C40 pending_exit"),
]

for name, e in GOOD:
    fails, _ = run(e)
    assert not fails, "good %s failed: %r" % (name, fails)

for name, e, want in RED:
    fails, _ = run(e)
    assert any(cl == want for cl, _ in fails), "red %s expected %s, got %r" % (name, want, fails)

print("C40 negative control OK: %d good, %d red" % (len(GOOD), len(RED)))
