"""C34: a process's `MsgQueue` (mailbox.rs) as the probes read it, for probe.py (x86-64) and aprobe.py
(AArch64). No gdb: the caller passes its memory readers and its fingerprint of a term."""
import struct


def mq_state(ctx, layout, rd, rd64, non_value, most, fp):
    """Each lane's nodes from its head in link order, as [node index, word, term fingerprint] (a receive
    marker holds THE_NON_VALUE, no fingerprint), the two cursors, the peeked lane and its successor, and the
    two lengths. None when unread."""
    if layout is None or "mbox_cur_ord" not in layout:
        return None
    nodes, nn = rd64(ctx + layout["mbox_nodes_ptr"]), rd64(ctx + layout["mbox_nodes_len"])
    sz, nxo = layout["scan_node_bytes"], layout["scan_node_next"]
    if nodes is None or nn is None or not 2 <= nn <= most:
        return None
    b = rd(nodes, nn * sz)
    if b is None:
        return None
    out = {"len": rd64(ctx + layout["mbox_len"]), "prio_len": rd64(ctx + layout["mbox_prio_len"])}
    for head, lane in ((0, "prio"), (1, "ord")):
        idx, out[lane] = struct.unpack_from("<I", b, head * sz + nxo)[0], []
        while idx != 0xFFFFFFFF:
            if idx >= nn or len(out[lane]) > nn:
                return None
            w = struct.unpack_from("<Q", b, idx * sz)[0]
            out[lane].append([idx, w, None if w == non_value else fp(w)])
            idx = struct.unpack_from("<I", b, idx * sz + nxo)[0]
    for k in ("cur_prio", "cur_ord", "peeked", "peeked_next"):
        v = rd(ctx + layout["mbox_" + k], 4)
        if v is None:
            return None
        out[k] = struct.unpack("<I", v)[0]
    return out
