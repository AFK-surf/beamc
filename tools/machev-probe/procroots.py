"""C36: the roots of a collection that the process holds outside its stack and `ctx` (`Relocated`'s `WordsKeep`, MachEv.lean:
`proc.mailbox`, `proc.dict`, `proc.peers`; gc.rs), as probe.py (x86-64) and aprobe.py (AArch64) read them: the messages of
both lanes, the process dictionary, the terms of the links and of the monitors, and the runtime's own root stack
(`Process.roots`). No gdb: the caller passes its memory readers and its fingerprint of a term. The offsets are layout.py's."""
import os, struct

import mqstate

# Negative control: of each of LISTS the first term that a collection moved is recorded as if it had not been updated.
STALE = os.environ.get("MACHEV_PROBE_STALE_ROOT") == "1"
LISTS = ("mailbox", "dictionary", "links", "monitors")
MOST = 1 << 16


def read(ctx, layout, rd, rd64, non_value, fp):
    """Per list its entries, {key: [word, fingerprint]}: a message by its lane and its place among the messages, a key or a
    value of the dictionary by its slot, a link and a root by its place, a monitor by its side and its reference. None
    when not read."""
    if "monitor_kinds" not in layout:
        return None

    def table(name, size):
        at, n = rd64(ctx + layout[name + "_ptr"]), rd64(ctx + layout[name + "_len"])
        if at is None or n is None or n > MOST:
            return None
        b = rd(at, n * size) if n else b""
        return None if b is None else [b[i * size:(i + 1) * size] for i in range(n)]

    word = lambda b, o: struct.unpack_from("<Q", b, o)[0]
    entry = lambda w: [w, fp(w)]
    q = mqstate.mq_state(ctx, layout, rd, rd64, non_value, MOST, fp)
    slots, links = table("dict_slots", layout["dict_slot_bytes"]), table("links", layout["link_bytes"])
    monitors, roots = table("monitors", layout["monitor_bytes"]), table("roots", 8)
    if q is None or None in (slots, links, monitors, roots):
        return None
    out = {"mailbox": {}, "dictionary": {}, "links": {}, "monitors": {}, "roots": {}}
    for lane in ("prio", "ord"):
        messages = [m for m in q[lane] if m[1] != non_value]  # the others are receive markers
        out["mailbox"].update(("%s %d" % (lane, i), [w, f]) for i, (_, w, f) in enumerate(messages))
    for i, s in enumerate(slots):
        if word(s, layout["dict_slot_key"]) != non_value:
            out["dictionary"].update(("%s %d" % (what, i), entry(word(s, layout["dict_slot_" + what]))) for what in ("key", "value"))
    out["links"] = {str(i): entry(word(b, layout["link_peer"])) for i, b in enumerate(links)}
    for b in monitors:
        kind = layout["monitor_kinds"].get(str(b[layout["monitor_tag"]]))
        if kind is None:
            return None
        out["monitors"]["%s %d" % (kind, word(b, layout["monitor_%s_ref" % kind]))] = entry(word(b, layout["monitor_%s_term" % kind]))
    out["roots"] = {str(i): entry(word(b, 0)) for i, b in enumerate(roots)}
    return out


def stale(pre, post):
    """The control: `post` with the first moved term of each list as it was before."""
    if STALE and pre is not None and post is not None:
        for name in LISTS:
            for key, (w, f) in pre[name].items():
                now = post[name].get(key)
                if now is not None and now[0] != w and now[1] == f:
                    now[0] = w
                    break
    return post
