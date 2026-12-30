"""C36's reader and its judgement (procroots.py, check.py `c36_check`), no gdb: a process laid out in a made-up memory is
read at both ends of a collection that moves every term, and then with one place of it wrong at a time.
`python3 tools/machev-probe/test_c36_check.py` (run.sh and linkrest-a64.sh run it first)."""
import collections, os, struct, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check, procroots  # noqa: E402

CTX, NON, NIL = 0x1000, 0x3B, 0xFFFFFFFF
LAYOUT = {"mbox_nodes_ptr": 0, "mbox_nodes_len": 8, "mbox_len": 16, "mbox_prio_len": 24, "mbox_cur_prio": 32, "mbox_cur_ord": 36,
          "mbox_peeked": 40, "mbox_peeked_next": 44, "scan_node_bytes": 16, "scan_node_next": 8,
          "dict_slots_ptr": 48, "dict_slots_len": 56, "dict_slot_bytes": 24, "dict_slot_key": 0, "dict_slot_value": 8,
          "links_ptr": 64, "links_len": 72, "link_bytes": 16, "link_peer": 0, "monitors_ptr": 80, "monitors_len": 88,
          "monitor_bytes": 48, "monitor_tag": 24, "monitor_kinds": {"0": "out", "1": "out", "2": "in"},
          "monitor_out_ref": 0, "monitor_out_term": 8, "monitor_in_ref": 8, "monitor_in_term": 0, "roots_ptr": 96, "roots_len": 104}
YOUNG, OLD, TO = 0x100000, 0x200000, 0x300000
HEAP = [((YOUNG, YOUNG + 0x1000), (OLD, OLD + 0x1000)), ((TO, TO + 0x1000), None)]
BEFORE = {"prio": [YOUNG + 1], "ord": [YOUNG + 17, NON, OLD + 2], "dict": [(YOUNG + 34, YOUNG + 49), None, (0x1F, OLD + 18)],
          "links": [OLD + 34, 0x2F], "monitors": [(0, 7, YOUNG + 66), (2, 7, OLD + 50), (1, 9, 0x2F)], "roots": [YOUNG + 81]}


def moved(w):
    return w + TO - YOUNG if YOUNG <= w < OLD else w + TO + 0x800 - OLD if OLD <= w < TO else w


def place(x):
    """What a collection leaves of BEFORE: every pointer moved."""
    return x if x is None else moved(x) if isinstance(x, int) else (x[0], x[1], moved(x[2])) if len(x) == 3 else tuple(map(moved, x))


AFTER = {k: [place(x) for x in v] for k, v in BEFORE.items()}


def read(s, unread=None, odd=None):
    """The process `s` in memory, read by procroots.py; a term is known by where it was before the collection."""
    q = struct.pack
    # nodes 0 and 1 are the heads of the lanes
    nodes, links = [NON, NON], [NIL, NIL]
    for head, lane in enumerate(("prio", "ord")):
        last = head
        for w in s[lane]:
            links[last] = len(nodes)
            last = len(nodes)
            nodes.append(w)
            links.append(NIL)
    parts = {"mbox_nodes": b"".join(q("<QII", w, n, 0) for w, n in zip(nodes, links)),
             "dict_slots": b"".join(q("<QQQ", *(d or (NON, 0)), 5) for d in s["dict"]),
             "links": b"".join(q("<QQ", w, 1) for w in s["links"]),
             "monitors": b"".join(q("<QQQQQQ", *((ref, w) if tag < 2 else (w, ref)), 0, tag, 0, 0) for tag, ref, w in s["monitors"]),
             "roots": b"".join(q("<Q", w) for w in s["roots"])}
    sizes = {"mbox_nodes": 16, "dict_slots": 24, "links": 16, "monitors": 48, "roots": 8}
    ctx, mem = bytearray(112), {}
    for i, (name, b) in enumerate(parts.items()):
        mem[0x10000 * (i + 1)] = b
        struct.pack_into("<QQ", ctx, LAYOUT[name + "_ptr"], 0x10000 * (i + 1), len(b) // sizes[name])
    mem[CTX] = bytes(ctx)

    def rd(a, n):
        at = next((m for m in mem if m <= a and a + n <= m + len(mem[m])), None)
        return None if at is None or at == unread else mem[at][a - at:a - at + n]

    back = {moved(w): w for w in range(YOUNG, YOUNG + 0x100)} | {moved(w): w for w in range(OLD, OLD + 0x100)}
    name = lambda w: None if w == odd else "t%x" % back.get(w, w)
    return procroots.read(CTX, LAYOUT, rd, lambda a: (lambda b: b and struct.unpack("<Q", b)[0])(rd(a, 8)), NON, name)


def judge(post, collected=True, pre=None, mfa=None, heap=HEAP, switches=(5, 5), callee="rt.RecvWait"):
    stats, fails = collections.Counter(), []
    e = {"callee": callee, "pre": {"c36": read(BEFORE) if pre is None else pre, "c36_heap": heap[0]},
         "post": {"c36": post, "c36_heap": heap[1], "c36_collected": collected}}
    for side, n in zip(("pre", "post"), switches):
        e[side]["rt"] = {"context_switches": n}
    check.c36_check(e, mfa, stats, lambda clause, msg: fails.append(clause))
    return {k: v for (_, k), v in stats.items()}, sorted(set(fails))


def cases():
    """(what, the process after, the lists that must be red)"""
    def but(name, i, x):
        some = list(AFTER[name])
        some[i:i + 1] = [] if x is None else [x]
        return dict(AFTER, **{name: some})
    yield "all moved", AFTER, []
    new = OLD + 0x77 * 4 + 3  # an immediate no list has
    for lane, i in (("prio", 0), ("ord", 0), ("ord", 2)):
        yield "a message another term", but(lane, i, new), ["mailbox"]
        yield "a message not updated", but(lane, i, BEFORE[lane][i]), ["mailbox"]
        yield "a message gone", but(lane, i, None), ["mailbox"]
    yield "two messages exchanged", dict(AFTER, ord=AFTER["ord"][::-1]), ["mailbox"]
    yield "a message behind them", dict(AFTER, ord=AFTER["ord"] + [new]), []
    yield "a message before them", dict(AFTER, ord=[new] + AFTER["ord"]), ["mailbox"]
    yield "a marker taken away", but("ord", 1, None), []
    (k0, v0), _, (k2, v2) = AFTER["dict"]
    yield "a key another term", but("dict", 0, (new, v0)), ["dictionary"]
    yield "a value another term", but("dict", 2, (k2, new)), ["dictionary"]
    yield "a key not updated", but("dict", 0, (BEFORE["dict"][0][0], v0)), ["dictionary"]
    yield "a value not updated", but("dict", 2, (k2, BEFORE["dict"][2][1])), ["dictionary"]
    yield "a slot emptied", but("dict", 0, (NON, 0)), ["dictionary"]
    yield "a slot filled", but("dict", 1, (new, new)), ["dictionary"]
    yield "a link another process", but("links", 0, new), ["links"]
    yield "a link not updated", but("links", 0, BEFORE["links"][0]), ["links"]
    yield "a link ended", but("links", 0, None), []
    for i, (tag, ref, w) in enumerate(AFTER["monitors"]):
        yield "a monitor of another process", but("monitors", i, (tag, ref, new)), ["monitors"]
        yield "a monitor ended", but("monitors", i, None), []
        if w != 0x2F:
            yield "a monitor not updated", but("monitors", i, BEFORE["monitors"][i]), ["monitors"]
    yield "a root another term", but("roots", 0, new), ["roots"]
    yield "a root gone", but("roots", 0, None), ["roots"]


def main():
    n = 0
    for what, after, red in cases():
        stats, fails = judge(read(after))
        assert fails == ["C36 " + k for k in red] and not stats.get("c36-undecided"), (what, fails, stats)
        n += 1
    # every pointer of BEFORE is counted as moved, and each entry that ended
    count = lambda some, p: {k.split(":")[1]: v for k, v in some.items() if k.startswith(p)}
    assert count(judge(read(AFTER))[0], "c36-moved:") == {"mailbox": 3, "dictionary": 3, "links": 1, "monitors": 2, "roots": 1}
    ended = dict(AFTER, links=AFTER["links"][:1], monitors=AFTER["monitors"][1:])
    assert count(judge(read(ended))[0], "c36-ended:") == {"links": 1, "monitors": 1}
    # one link ended and another begun while the process waited, and only then; the one that stayed not updated
    other, stays, moved0 = 0x4F, AFTER["links"][1], AFTER["links"][0]
    for links, waited, red in (([stays, other], 1, 0), ([stays, other], 0, 1), ([other, BEFORE["links"][0]], 1, 1), ([BEFORE["links"][0]], 0, 1)):
        stats, fails = judge(read(dict(AFTER, links=links)), switches=(5, 5 + waited))
        assert fails == ["C36 links"] * red and (red or stats["c36-ended:links"] == 1), (links, waited, fails, stats)
    # a link not readable after is red wherever it is looked for, one not readable before undecided; and one that is another
    # where the other ended is red, but for a process that waited
    for links, odd, waited, red in ((AFTER["links"], moved0, 0, 1), (AFTER["links"], moved0, 1, 1), ([moved0], moved0, 0, 1), ([other], None, 0, 1), ([other], None, 1, 0)):
        stats, fails = judge(read(dict(AFTER, links=links), odd=odd), switches=(5, 5 + waited))
        assert fails == ["C36 links"] * red, (links, odd, waited, fails, stats)
    stats, fails = judge(read(dict(AFTER, links=[stays])), pre=read(BEFORE, odd=BEFORE["links"][0]))
    assert not fails and stats["c36-undecided"] == 1 and not stats.get("c36-ended:links"), (fails, stats)
    # one more of them, but two that are new: one that stayed was changed
    for links, waited, red in (([stays, moved0, other], 0, 0), ([stays, other, 0x5F], 0, 1), ([stays, other, 0x5F], 1, 0)):
        stats, fails = judge(read(dict(AFTER, links=links)), switches=(5, 5 + waited))
        assert fails == ["C36 links"] * red, (links, waited, fails, stats)
    # a heap check ends none, and one that ends elsewhere is named with where
    for name in ("links", "monitors"):
        some = read(dict(AFTER, **{name: AFTER[name][:-1]}))
        assert [judge(some, callee=c)[1] for c in ("rt.GcAlloc", "rt.RecvWait")] == [["C36 " + name], []], name
    assert "links 1 (1 moved, 2 ended at rt.RecvWait 2)" in check.c36_line(
        {("rt.RecvWait", "c36-ended:links"): 2, ("rt.GcAlloc", "c36-compared:links"): 1, ("rt.GcAlloc", "c36-moved:links"): 1})
    # nor is a link called compared where a collection ran and the heap it left is not known
    stats, fails = judge(read(dict(AFTER, links=[moved0])), heap=[None, None])
    assert not stats.get("c36-compared:links") and not stats.get("c36-ended:links") and stats["c36-undecided"], (fails, stats)
    # the dictionary where the builtin writes it, and only there
    written = read(dict(AFTER, dict=[None, None, None]))
    assert [judge(written, mfa=m)[1] for m in ("erlang:erase/0", "erlang:get/0")] == [[], ["C36 dictionary"]]
    # one message taken out where the builtin does that, and only there; not two, and the others are compared
    (p0,), (o0, mark, o1) = AFTER["prio"], AFTER["ord"]
    for some, red in (({"prio": []}, 0), ({"ord": [mark, o1]}, 0), ({"ord": [o0]}, 0), ({"ord": []}, 1), ({"prio": [], "ord": [o1]}, 1),
                      ({"ord": [mark, BEFORE["ord"][2]]}, 1)):
        taken = read(dict(AFTER, **some))
        assert [judge(taken, mfa=m)[1] for m in ("erlang:demonitor/2", "erlang:demonitor/1")] == [["C36 mailbox"] * red, ["C36 mailbox"]], some
    assert judge(read(AFTER), mfa="erlang:demonitor/2")[0].get("c36-taken:mailbox") is None
    assert judge(read(AFTER, odd=TO + 1), mfa="erlang:demonitor/2")[1] == ["C36 mailbox"]
    # no collection: a word that stayed is no stale one; an old block that stayed was not evacuated
    assert judge(read(BEFORE), collected=False)[1] == [] and len(judge(read(BEFORE))[1]) == 5
    kept = dict(BEFORE, prio=[], ord=[OLD + 2], dict=[], monitors=[], roots=[], links=[OLD + 34])
    assert judge(read(kept), pre=read(kept), heap=[HEAP[0], (HEAP[1][0], HEAP[0][1])])[1] == []
    # collected twice in one call: the heap is in the block it started in again; what lies past its top there is still stale
    assert judge(read(BEFORE), heap=[HEAP[0], HEAP[0]])[1] == []
    assert len(judge(read(BEFORE), heap=[HEAP[0], ((YOUNG, YOUNG), None)])[1]) == 5
    # not read: undecided before, red after; a tag of no kind is not read
    assert judge(read(AFTER), pre=read(BEFORE, odd=YOUNG + 1))[0]["c36-undecided"] == 1
    assert judge(read(AFTER, odd=TO + 1))[1] == ["C36 mailbox"]
    for i in range(5):
        assert read(BEFORE, unread=0x10000 * (i + 1)) is None, i
    assert read(dict(BEFORE, monitors=[(3, 1, 0x2F)])) is None
    assert judge(None)[1] == ["C36 not readable"]
    e = {"callee": "x", "pre": {"c36": None}, "post": {"c36": None}}
    stats = collections.Counter()
    check.c36_check(e, None, stats, None)
    assert stats == {("x", "c36-undecided"): 1}
    # the control leaves one moved term of each list as it was, and each list is red
    procroots.STALE = True
    assert judge(procroots.stale(read(BEFORE), read(AFTER)))[1] == ["C36 " + k for k in sorted(procroots.LISTS)]
    print("test_c36_check: %d processes after a collection, each list's wrong ones red" % n)


if __name__ == "__main__":
    main()
