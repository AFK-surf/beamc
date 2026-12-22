"""C34 negative control (the receive rows of `U-RT-CALLS`): a real run never turns C34 red, so these
synthetic calls check that `check.recv_check` does. Queues are written as lanes of node numbers (a
message's word is its node * 16 + 15; `None` is a receive marker) with a cursor and the peeked lane.
Every right call passes; each wrong one (a message lost, added in front, swapped or changed, a
cursor or the peeked message moved, another result) is red; an unread queue is undecided. No gdb:
`python3 tools/machev-probe/test_c34_check.py` (run.sh runs it first)."""
import collections, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check  # noqa: E402

NIL, NV = check.MQ_NIL, check.NON_VALUE


def w(n):
    return n * 16 + 15


KINDS = {"kinds": [["small", False]], "truncated": False}


def q(prio=(), ord_=(), cp=NIL, co=NIL, peeked=0, words=None, **over):
    """A queue; a negative node is a marker. `words` replaces the word (and term) of a node."""
    lane = lambda ns: [[abs(n), NV, None, None] if n < 0 else [n] + list((words or {}).get(n, (w(n), "t%d" % n)))[:2] + [KINDS] for n in ns]
    out = {"prio": lane(prio), "ord": lane(ord_), "cur_prio": cp, "cur_ord": co, "peeked": peeked, "peeked_next": NIL,
           "prio_len": sum(n > 0 for n in prio), "len": sum(n > 0 for n in prio) + sum(n > 0 for n in ord_)}
    if peeked:
        ns, cur = [abs(n) for n in (prio if peeked == 2 else ord_)] + [NIL], cp if peeked == 2 else co
        out["peeked_next"] = ns[ns.index(cur) + 1]
    out.update(over)
    return out


def call(row, a, b, ret, timeout=NV, ignore=0, polls=(), exits=(0, 0), reasons=("ff", "ff")):
    """`exits`: the pending exit's tag at the entry and the return; `reasons`: the bytes after it."""
    return {"callee": "rt." + row, "id": 1, "pre": {"mq": a, "pe": "%02x" % exits[0] + reasons[0], "regs": {"rsi": timeout, "rdx": ignore}},
            "post": {"mq": b, "pe": "%02x" % exits[1] + reasons[1], "regs": {"rax": ret}, "rw": {"polls": [[0, 0, p] for p in polls]}}}


BLOCK, T5, T0, INF = check.RW_BLOCK, w(5), w(0), 0x10B
SEEN = q((), (4, 5), co=NIL)            # both ordinary messages seen
RIGHT = [
    ("peek the first", call("RecvPeek", q((), (4, 5), co=4), q((), (4, 5), co=4, peeked=1), w(4))),
    ("peek past a marker", call("RecvPeek", q((), (4, -6, 5), co=6), q((), (4, -6, 5), co=5, peeked=1), w(5))),
    ("peek nothing", call("RecvPeek", SEEN, SEEN, NV)),
    ("peek an arrival", call("RecvPeek", SEEN, q((), (4, 5, 7), co=7, peeked=1), w(7))),
    ("peek the priority lane first", call("RecvPeek", q((), (4,), co=4), q((9,), (4,), cp=9, co=4, peeked=2), w(9))),
    ("peek the new priority message, the old one seen", call("RecvPeek", q((8,), (4,), co=4), q((8, 9), (4,), cp=9, co=4, peeked=2), w(9))),
    ("next", call("RecvNext", q((), (4, 5), co=4, peeked=1), q((), (4, 5), co=5), 0)),
    ("next, nothing peeked", call("RecvNext", SEEN, SEEN, 0)),
    ("remove the middle", call("RecvRemove", q((), (4, 5, 7), co=5, peeked=1), q((), (4, 7), co=4), w(5))),
    ("remove from the priority lane", call("RecvRemove", q((8, 9), (4,), cp=9, co=NIL, peeked=2), q((8,), (4,), cp=8, co=4), w(9))),
    ("remove before a marker", call("RecvRemove", q((), (4, -6, 5), co=4, peeked=1), q((), (-6, 5), co=6), w(4))),
    ("remove after a marker", call("RecvRemove", q((), (4, -6, 5), co=5, peeked=1), q((), (4, -6), co=4), w(5))),
    ("an exit comes with a message left", call("RecvPeek", q((), (4,), co=4), q((), (4,), co=4, peeked=1), w(4), exits=(0, 1))),
    ("remove with an exit pending", call("RecvRemove", q((), (4,), co=4, peeked=1), q(), w(4), exits=(1, 1))),
    ("next, no exit: the bytes after the tag mean nothing", call("RecvNext", SEEN, SEEN, 0, reasons=("ff", "ee"))),
    ("remove, nothing peeked", call("RecvRemove", q((), (4, 5), co=5), q((), (4, 5), co=5), NV)),
    ("wait, a message", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, polls=(BLOCK, 0))),
    ("wait, moved by a collection", call("RecvWait", SEEN, q((), (4, 5, 7), co=7, words={4: (w(40), "t4")}), 0, polls=(BLOCK, 0))),
    ("wait, timed out", call("RecvWait", SEEN, q((), (4, 5), co=4), 1, timeout=T5, polls=(BLOCK, 1))),
    ("wait, infinity", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, timeout=INF, polls=(BLOCK, 0))),
    ("wait 0", call("RecvWait", SEEN, q((), (4, 5), co=4), 1, timeout=T0, polls=(1,))),
    ("wait 0, a message", call("RecvWait", SEEN, q((), (4, 5, 7), co=4), 1, timeout=T0, polls=(1,))),
    ("wait 0, a priority message", call("RecvWait", SEEN, q((9,), (4, 5), cp=9, co=4), 1, timeout=T0, polls=(1,))),
    ("wait 0 without clauses, a message", call("RecvWait", SEEN, q((), (4, 5, 7), co=4), 1, timeout=T0, ignore=1, polls=(1,))),
    ("a message is there at once", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, timeout=T5, polls=(0,))),
    ("no clauses, messages kept", call("RecvWait", q((), (4,), co=4), q((), (4, 7), co=4), 1, timeout=T5, ignore=1, polls=(BLOCK, 1))),
]
WRONG = [  # (name, call, a clause that must be red)
    ("peek skips a message", call("RecvPeek", q((), (4, 5), co=4), q((), (4, 5), co=5, peeked=1), w(5)), "cursor"),
    ("peek the ordinary lane first", call("RecvPeek", q((9,), (4,), cp=9, co=4), q((9,), (4,), cp=9, co=4, peeked=1), w(4)), "peeked"),
    ("peek rescans the priority lane", call("RecvPeek", q((8,), (4,), co=4), q((8, 9), (4,), cp=8, co=4, peeked=2), w(8)), "cursor"),
    ("peek returns another word", call("RecvPeek", q((), (4, 5), co=4), q((), (4, 5), co=4, peeked=1), w(5)), "result"),
    ("peek peeks nothing it returns", call("RecvPeek", q((), (4, 5), co=4), q((), (4, 5), co=4), w(4)), "peeked"),
    ("peek loses a message", call("RecvPeek", q((), (4, 5), co=5), q((), (5,), co=5, peeked=1), w(5)), "queue"),
    ("an arrival in front", call("RecvPeek", SEEN, q((), (7, 4, 5), co=7, peeked=1), w(7)), "queue"),
    ("two equal messages change places", call("RecvPeek", q((), (4, 5), words={4: (w(9), "t9"), 5: (w(9), "t9")}),
                                              q((), (5, 4), words={4: (w(9), "t9"), 5: (w(9), "t9")}), NV), "queue"),
    ("peek changes a word", call("RecvPeek", SEEN, q((), (4, 5), words={4: (w(40), "t4")}), NV), "queue"),
    ("a marker moves", call("RecvPeek", q((), (4, -6, 5), co=6), q((), (4, 5, -6), co=5, peeked=1), w(5)), "markers"),
    ("a marker is lost", call("RecvNext", q((), (4, -6), co=4, peeked=1), SEEN | {"ord": [[4, w(4), "t4"]], "len": 1}, 0), "markers"),
    ("a marker crosses the removed message", call("RecvRemove", q((), (4, 5, -6), co=4, peeked=1), q((), (-6, 5), co=6), w(4)), "markers"),
    ("peek returns nothing with an exit pending", call("RecvPeek", SEEN, SEEN, NV, exits=(0, 1)), "pending exit"),
    ("peek drops the exit", call("RecvPeek", q((), (4,), co=4), q((), (4,), co=4, peeked=1), w(4), exits=(1, 0)), "pending exit"),
    ("next changes the exit's reason", call("RecvNext", SEEN, SEEN, 0, exits=(1, 1), reasons=("ff", "ee")), "pending exit"),
    ("peek changes the exit's reason", call("RecvPeek", q((), (4,), co=4), q((), (4,), co=4, peeked=1), w(4), exits=(1, 1), reasons=("ff", "ee")), "pending exit"),
    ("next sets the exit", call("RecvNext", SEEN, SEEN, 0, exits=(0, 1)), "pending exit"),
    ("remove drops the exit", call("RecvRemove", q((), (4,), co=4, peeked=1), q(), w(4), exits=(1, 0)), "pending exit"),
    ("wait returns with an exit pending", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, polls=(BLOCK, 0), exits=(1, 1)), "pending exit"),
    ("next stays", call("RecvNext", q((), (4, 5), co=4, peeked=1), q((), (4, 5), co=4), 0), "cursor"),
    ("next skips two", call("RecvNext", q((), (4, 5), co=4, peeked=1), SEEN, 0), "cursor"),
    ("next keeps the peeked message", call("RecvNext", q((), (4, 5), co=4, peeked=1), q((), (4, 5), co=5, peeked=1), 0), "peeked"),
    ("next lets a message in", call("RecvNext", q((), (4, 5), co=4, peeked=1), q((), (4, 5, 7), co=5), 0), "queue"),
    ("next returns 1", call("RecvNext", SEEN, SEEN, 1), "result"),
    ("remove another message", call("RecvRemove", q((), (4, 5, 7), co=5, peeked=1), q((), (5, 7), co=5), w(5)), "queue"),
    ("remove returns another", call("RecvRemove", q((), (4, 5), co=5, peeked=1), q((), (4,), co=4), w(4)), "result"),
    ("remove keeps the cursor", call("RecvRemove", q((), (4, 5, 7), co=5, peeked=1), q((), (4, 7), co=7), w(5)), "cursor"),
    ("remove an unpeeked message", call("RecvRemove", q((), (4,), co=4), q((), (), co=NIL), w(4)), "queue"),
    ("remove nothing, the scan reset", call("RecvRemove", q((), (4, 5), co=5), q((), (4, 5), co=4), NV), "cursor"),
    ("remove nothing, a word returned", call("RecvRemove", q((), (4, 5), co=5), q((), (4, 5), co=5), w(4)), "result"),
    ("timeout 0 scans again", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, timeout=T0, polls=(0,)), "returned 0"),
    ("timeout 0, the scan not reset", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 1, timeout=T0, polls=(1,)), "cursor"),
    ("timeout 0 loses the message", call("RecvWait", SEEN, q((), (4, 5), co=4, len=3), 1, timeout=T0, polls=(1,)), "well formed"),
    ("returns 0 without a message", call("RecvWait", SEEN, SEEN, 0, timeout=T5, polls=(BLOCK, 0)), "returned 0"),
    ("returns 0 without clauses", call("RecvWait", q((), (4,), co=4), q((), (4,), co=4), 0, timeout=T5, ignore=1, polls=(0,)), "returned 0"),
    ("infinite wait times out", call("RecvWait", SEEN, q((), (4, 5), co=4), 1, timeout=INF, polls=(BLOCK, 1)), "timed out"),
    ("no `after` times out", call("RecvWait", SEEN, q((), (4, 5), co=4), 1, polls=(BLOCK, 1)), "timed out"),
    ("times out over an unseen message", call("RecvWait", SEEN, q((), (4, 5, 7), co=4), 1, timeout=T5, polls=(BLOCK, 1)), "timed out"),
    ("times out, the scan not reset", call("RecvWait", SEEN, SEEN, 1, timeout=T5, polls=(BLOCK, 1)), "cursor"),
    ("wait changes a term", call("RecvWait", SEEN, q((), (4, 5, 7), co=7, words={4: (w(40), "t9")}), 0, polls=(BLOCK, 0)), "queue"),
    ("wait returns 2", call("RecvWait", SEEN, SEEN, 2, timeout=T5, polls=(2,)), "RecvWait result"),
    ("a negative timeout", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, timeout=(1 << 64) - 1, polls=(BLOCK, 0)), "RecvWait timeout"),
    ("ignore 2", call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, ignore=2, polls=(BLOCK, 0)), "ignore"),
    ("a cursor off its lane", call("RecvNext", q((), (4,), co=9), SEEN, 0), "well formed"),
    ("a peeked marker", call("RecvNext", q((), (4, -6), co=6, peeked=1), SEEN, 0), "well formed"),
    ("a wrong successor", call("RecvNext", q((), (4, 5), co=4, peeked=1, peeked_next=NIL), SEEN, 0), "well formed"),
    ("a peeked lane that is none", call("RecvNext", SEEN, dict(SEEN, peeked=3), 0), "well formed"),
    ("a wrong length", call("RecvNext", SEEN, q((), (4, 5), len=3), 0), "well formed"),
    ("a wrong priority length", call("RecvNext", SEEN, q((), (4, 5), prio_len=1), 0), "well formed"),
]


def run(e, infinity=INF):
    stats, fails = collections.Counter(), []
    check.recv_check(e, stats, lambda cl, msg: fails.append(cl), infinity, lambda d: [k for k, _ in d["kinds"] if k == "?"])
    return stats, fails


def main():
    bad = 0
    for name, e in RIGHT:
        stats, fails = run(e)
        if fails or not stats[(e["callee"], "c34")]:
            print("FAIL %s: %s" % (name, fails)); bad += 1
    for name, e, clause in WRONG:
        stats, fails = run(e)
        if not any(f.startswith("C34 GATE") and clause in f for f in fails):
            print("FAIL %s: %s, no %r" % (name, fails, clause)); bad += 1
    for side, k in (("pre", "mq"), ("post", "mq"), ("pre", "pe"), ("post", "pe")):
        e = call("RecvNext", SEEN, SEEN, 0)
        e[side][k] = None
        stats, fails = run(e)
        if fails or not stats[("rt.RecvNext", "c34-undecided")] or stats[("rt.RecvNext", "c34")]:
            print("FAIL no queue at the %s: %s" % (side, fails)); bad += 1
    for name, t, und in (("infinity", INF, True), ("a number", T5, False), ("no `after`", NV, False)):
        stats, fails = run(call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, timeout=t, polls=(BLOCK, 0)), None)
        if fails or bool(stats[("rt.RecvWait", "c34-undecided")]) != und or bool(stats[("rt.RecvWait", "c34")]) == und:
            print("FAIL no atom table, timeout %s: %s" % (name, fails)); bad += 1
    # a term without a FullRepr is red, one not read to its end undecided: an arrival in each lane, and
    # the message taken; a message that was there before is not judged again
    for name, row, at, node in (
            ("an arrival", "RecvWait", ("post", "ord"), 7), ("a priority arrival", "RecvPeek", ("post", "prio"), 9),
            ("the message taken", "RecvRemove", ("pre", "ord"), 5)):
        for d, want in (({"kinds": [["?", False]], "truncated": False}, "red"), ({"kinds": [], "truncated": True}, "undecided"), (None, "undecided")):
            e = {"RecvWait": lambda: call("RecvWait", SEEN, q((), (4, 5, 7), co=7), 0, polls=(BLOCK, 0)),
                 "RecvPeek": lambda: call("RecvPeek", q((), (4,), co=4), q((9,), (4,), cp=9, co=4, peeked=2), w(9)),
                 "RecvRemove": lambda: call("RecvRemove", q((), (4, 5, 7), co=5, peeked=1), q((), (4, 7), co=4), w(5))}[row]()
            next(m for m in e[at[0]]["mq"][at[1]] if m[0] == node)[3] = d
            stats, fails = run(e)
            if fails != (["C34 GATE %s FullRepr" % row] if want == "red" else []) or bool(stats[("rt." + row, "c34-undecided")]) != (want == "undecided"):
                print("FAIL %s, %s: %s" % (name, want, fails)); bad += 1
    rows = collections.Counter(k for _, e in RIGHT for (_, k) in run(e)[0] if k.startswith("c34-row:"))
    if sorted(rows.values()) != [1, 1, 1, 2, 4]:
        print("FAIL the cases RowSem has no step for: %s" % dict(rows)); bad += 1
    if bad:
        sys.exit(1)
    print("test_c34_check: %d right calls pass, %d wrong ones red, an unread queue undecided" % (len(RIGHT), len(WRONG)))


if __name__ == "__main__":
    main()
