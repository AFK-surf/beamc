#!/usr/bin/env python3
"""MachEv row checker (v1): does each probed runtime-call transition satisfy the mechanically
decidable clauses of its row's `RowSat` (proofs/BeamcProofs/Sim/MachEv.lean:697)?

usage: check.py rows.json events.jsonl [--stackmap sm.json] [--code-start ADDR] [--max-print N]
                [--rt-rows rt-rows.tsv [--atoms atoms.bin]] [--funtab funtab.json]
rows.json: exported from Lean (`tools/machev-probe/RowExport.lean`: `abiTable Arch.x86`, `abiReal`).
events.jsonl: from probe.py (pre / post snapshots around each call).

Clauses checked (x86-64): see README.md (C1 resume, C2 ctx register, C3 CSRs / StackMap
PhysReg roots, C4 regsKept, C5 ctx frame rule, C6 raise, C7 grow, C8 Relocated on immediate roots, C9 the result is a FullRepr,
C11 an oracle-row call suspends only when its thunk row or its builtin's row says so).
Every failure names the clause and shows the pre / post words.
"""
import collections, json, os, re, struct, sys
# C15's events carry bignums up to the 65535-limb limit (~1.26M decimal digits)
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import procroots  # noqa: E402

REGNO = {0: "rax", 1: "rcx", 2: "rdx", 3: "rbx", 4: "rsp", 5: "rbp", 6: "rsi", 7: "rdi",
         8: "r8", 9: "r9", 10: "r10", 11: "r11", 12: "r12", 13: "r13", 14: "r14", 15: "r15"}

def words(hexs):
    b = bytes.fromhex(hexs)
    return [struct.unpack_from("<Q", b, i)[0] for i in range(0, len(b) - 7, 8)]


def c18_check(e, stats, add_fail):
    """C18 RT-COLLECT-DIFF (RT-COLLECT-CONTRACT (I), `RtWritable`) on one event: a collecting thunk
    changes the process stack at or above the call's SP only at a `machRoots` slot (StackMap
    `StackSlot` roots of every frame, caller CSR roots in a younger frame's save slot); the probe
    diffs the stack from the call's SP to `Process.stack_hi` word by word (probe.py `c18_*`)."""
    c = e["callee"]
    c18p, c18q = e["pre"].get("c18"), (e.get("post") or {}).get("c18")
    if c18p is None:
        return
    if "undecided" in c18p or c18q is None or "undecided" in c18q:
        stats[(c, "c18-undecided")] += 1
        return
    stats[(c, "c18-calls")] += 1
    stats[(c, "c18-words")] += c18p["len"] // 8
    stats[(c, "c18-root-writes")] += c18q["changed_roots"]
    if c18q["changed_roots"]:
        stats[(c, "c18-root-write-calls")] += 1
    if c18p.get("truncated"):
        stats[(c, "c18-truncated")] += 1
    if not c18p.get("chain"):
        stats[(c, "c18-chain-incomplete")] += 1
        # why the frame walk stopped (probe.py stack_root_slots): only the allowed root set can
        # be short then (a caller frame's roots missing), never the words compared
        stats[(c, "c18-stop:" + c18p.get("chain_stop", "?").split(" (")[0].split(" at ")[0])] += 1
    if c18q["bad_count"]:
        add_fail("C18 RtWritable", "%d stack word(s) at or above the call's SP changed outside machRoots, first: %s" %
                 (c18q["bad_count"], ", ".join("SP%+d %s->%s" % (o - 8, a, b) for o, a, b in c18q["bad"][:4])))


def evacuated(w, before, after):
    """The block ("young", "old") a collection evacuated that the word `w` points into, else None. `before`, `after`: the
    heap's bounds at both ends (frames.py heap_bounds); an old block that is there after it was not collected. Nor is a
    word stale that points into a block the heap has now: a call that is switched out can be collected more than once, and
    the second time the runtime may take the block the first one gave back (heap.rs BLOCK_POOL). One collection never
    copies into the block it evacuates, so for a call with one this changes nothing."""
    (ylo, yhi), old = before
    if after and any(b is not None and b[0] <= w < b[1] for b in after):
        return None
    if ylo <= w < yhi:
        return "young"
    return "old" if old is not None and old != (after[1] if after else None) and old[0] <= w < old[1] else None


# What a builtin writes in the process dictionary itself, so that its slots are not compared across it.
DICT_WRITERS = ("erlang:put/2", "erlang:erase/0", "erlang:erase/1")
# With `flush` it takes the monitor's 'DOWN' out of the mailbox: one message, from anywhere in it.
MESSAGE_TAKER = "erlang:demonitor/2"


def without_taken(entries, now):
    """The mailbox `entries` less the first message that is not at its place in `now`, the ones behind it a place further
    on; None when all are there, or that place was not read. The last of a lane is not told from one that changed."""
    for key, (_, f) in entries.items():
        if key not in now or now[key][1] != f:
            if key in now and now[key][1] is None:
                return None
            lane, i = key.split()
            behind = lambda k: k.split()[0] == lane and int(k.split()[1]) > int(i)
            return {"%s %d" % (lane, int(k.split()[1]) - 1) if behind(k) else k: v for k, v in entries.items() if k != key}
    return None


def c36_check(e, mfa, stats, add_fail):
    """C36 (`Relocated`'s `WordsKeep` over `proc.mailbox`, `proc.dict` and `proc.peers`, MachEv.lean): the terms a
    process holds outside its stack and ctx (procroots.py), across a collecting call: a message is at its place in its
    lane (others may arrive behind it; `demonitor/2` may take one out), a key and a value of the dictionary in their
    slot (but where the builtin `mfa` writes it), a link's and a monitor's process with its entry; each is the same term, and after a collection of this
    process not a word into a block it evacuated. A signal taken during the call may end a link or a monitor: an entry
    that is gone is counted, whatever ended it. Links have no name of their own, and the last takes the place of one that
    ends (`swap_remove`): where their number is another, or the process was switched out in the call, each term is looked
    for in the whole list. Only in a call that switched it out may some end and others begin."""
    c, pre, post = e["callee"], e["pre"].get("c36"), e["post"].get("c36")
    if pre is None or post is None:
        if pre is not None:
            add_fail("C36 not readable", "the process's lists were read before the call, not after")
        else:
            stats[(c, "c36-undecided")] += 1
        return
    stats[(c, "c36")] += 1
    hb, hb_post = e["pre"].get("c36_heap"), e["post"].get("c36_heap")
    switches = [(e[s].get("rt") or {}).get("context_switches") for s in ("pre", "post")]
    waited = None not in switches and switches[0] != switches[1]

    def ended(name, key, w0):
        # a heap check takes no signal and runs no builtin (exports.rs `gc_alloc_impl`): nothing there ends one
        if c == "rt.GcAlloc":
            add_fail("C36 %s" % name, "%s: %#x is gone after a heap check" % (key, w0))
        else:
            stats[(c, "c36-ended:" + name)] += 1

    for name, entries in pre.items():
        now = post[name]
        if name == "dictionary" and mfa in DICT_WRITERS:
            stats[(c, "c36-dictionary-written")] += 1
            continue
        if name == "mailbox" and mfa == MESSAGE_TAKER:
            rest = without_taken(entries, now)
            if rest is not None:
                stats[(c, "c36-taken:mailbox")] += 1
                entries = rest
        if name == "links" and (len(now) != len(entries) or waited and [f for _, f in now.values()] != [f for _, f in entries.values()]):
            for key, (w1, _) in now.items():
                if e["post"].get("c36_collected") and hb and w1 & 3 in (1, 2) and evacuated(w1, hb, hb_post):
                    add_fail("C36 links", "%s: %#x points into the %s block a collection evacuated" % (key, w1, evacuated(w1, hb, hb_post)))
                if now[key][1] is None:
                    add_fail("C36 links", "%s: %#x not readable after" % (key, w1))
            left = collections.Counter(f for _, f in now.values())
            before = collections.Counter(f for _, f in entries.values())
            begun = sum((left - before).values())
            # as many may be new as there are more now, and as could not be read before
            if not waited and begun > max(0, len(now) - len(entries)) + before[None]:
                add_fail("C36 links", "%d before, %d after, %d of these not there before" % (len(entries), len(now), begun))
            for key, (w0, f) in entries.items():
                if f is None or (e["post"].get("c36_collected") and not hb):
                    stats[(c, "c36-undecided")] += 1
                elif left[f]:
                    stats[(c, "c36-compared:links")] += 1
                    left[f] -= 1
                else:
                    ended(name, key, w0)
            continue
        if name == "dictionary" and now.keys() != entries.keys():
            add_fail("C36 dictionary", "slots in use: %s before, %s after" % (sorted(entries), sorted(now)))
        for key, (w0, f0) in entries.items():
            if key not in now:
                if name == "monitors":
                    ended(name, key, w0)
                elif name != "dictionary":
                    add_fail("C36 %s" % name, "%s: %#x is gone" % (key, w0))
                continue
            w1, f1 = now[key]
            stats[(c, "c36-compared:" + name)] += 1
            if f0 is None or (e["post"].get("c36_collected") and not hb):
                stats[(c, "c36-undecided")] += 1
            elif f0 != f1:
                add_fail("C36 %s" % name, "%s: %#x -> %#x, %s" % (key, w0, w1, "not readable after" if f1 is None else "term changed"))
            elif w0 != w1:
                stats[(c, "c36-moved:" + name)] += 1
            elif e["post"].get("c36_collected") and w0 & 3 in (1, 2) and evacuated(w0, hb, hb_post):
                add_fail("C36 %s" % name, "%s: %#x still points into the %s block a collection evacuated (stale root)" % (key, w0, evacuated(w0, hb, hb_post)))


def c36_line(stats):
    n = lambda k: sum(v for (_, x), v in stats.items() if x == k)

    def ended(k):
        by = sorted((c, v) for (c, x), v in stats.items() if x == "c36-ended:" + k)
        return ", %d ended%s" % (sum(v for _, v in by), by and " at " + " / ".join("%s %d" % cv for cv in by) or "") if k in ("links", "monitors") else ""
    return "C36 terms held outside the stack and ctx: %d calls, %d undecided; %s; dictionary written by its builtin in %d calls, a message taken by demonitor/2 in %d" % (
        n("c36"), n("c36-undecided"), ", ".join("%s %d (%d moved%s)" % (k, n("c36-compared:" + k), n("c36-moved:" + k), ended(k))
                                                for k in (*procroots.LISTS, "roots")), n("c36-dictionary-written"), n("c36-taken:mailbox"))


def walk_cut(stats):
    """The roots of every frame are read, up to the last compiled one: a walk that ends before is no measurement, nor is a
    root whose term was not (larger than PROBE_DECODE_LIMIT nodes, or not readable)."""
    n = {k: sum(v for (_, x), v in stats.items() if x == k) for k in ("c10-undecided", "c18-undecided", "c18-truncated", "c18-chain-incomplete", "c21-undecided", "c21-truncated")}
    return ["%s in %d calls" % (k, v) if k not in ("c10-undecided", "c21-undecided") else "%s: %d roots" % (k, v) for k, v in n.items() if v]


def root_stack_held(stats):
    """`Process.roots` is empty at every call the programs here make of a row that collects, and TCB_UNTESTED says so: a
    term there is compared like the others, but the run is no measurement until that text is true again."""
    n = sum(v for (_, k), v in stats.items() if k == "c36-compared:roots")
    return ["C36 the runtime's root stack held %d terms, and is said to be empty" % n] if n else []


def c10_check(e, stats, add_fail):
    """C10 on one event: each caller CSR root in a younger frame's save slot (see main)."""
    c = e["callee"]
    collected = e["post"].get("c10_collected")
    hb, hb_post = e["pre"].get("c10_heap"), e["post"].get("c10_heap")
    for cp, cq in zip(e["pre"].get("c10") or [], e["post"].get("c10") or []):
        stats[(c, "c10-roots")] += 1
        w0, w1 = cp["word"], cq["word"]
        where = "caller root csr %d (frame %d, slot sp+%d)" % (cp["csr"], cp["depth"], cp["off"])
        if cp["fp"] is not None and cq["fp"] is None:
            add_fail("C10 R-GC-CSR", "%s: %#x readable before the collection, %#x not after" % (where, w0, w1 or 0))
            continue
        if cp["fp"] is None:
            stats[(c, "c10-undecided")] += 1
            continue
        if cp["fp"] != cq["fp"]:
            add_fail("C10 R-GC-CSR", "%s: %#x -> %#x, term changed" % (where, w0, w1))
            continue
        if w0 != w1:
            stats[(c, "c10-moved")] += 1
            if cp["fp"].endswith("~"):
                stats[(c, "c10-moved-weak")] += 1
            continue
        # unchanged word: stale if a collection ran and the word points into what it evacuated
        if collected and w0 & 3 in (1, 2):
            if not hb:
                stats[(c, "c10-undecided")] += 1
                continue
            left = evacuated(w0, hb, hb_post)
            if left:
                add_fail("C10 R-GC-CSR", "%s: %#x still points into the %s block a collection evacuated (stale root)" %
                         (where, w0, left))
                continue
            stats[(c, "c10-kept")] += 1

def moved_kinds(stats, what="c21-moved-kind"):
    """Of the roots C21 saw a collection move, how many hold a term of each kind (termfp.py KINDS)."""
    out = collections.Counter()
    for (_, k), v in stats.items():
        if k.startswith(what + ":"):
            out[k.split(":")[1]] += v
    return out

def c21_check(e, stats, add_fail, ctx_roots=()):
    """C21 (R-GC-1, U-RT-GC): each StackSlot root (tagged term) of every frame the StackMap names at
    a collecting call: the same term after the call (fingerprint), and, when a collection of this
    process ran, not a word still pointing into the block it evacuated (a stale root: the collector
    read a wrong row, or skipped the frame). RelocFn (U-RELOC-FN): over all of machRoots (these
    StackSlot roots, the CSR roots held in their register, the caller CSR roots in a younger
    frame's save slot that C10 reads, and `ctx_roots`, the row's ctx roots: excReason, excTrace and
    x0..x(liveX-1) the row does not write), roots holding the same word before the call hold the
    same word after it (one relocation function per call), an immediate unchanged."""
    c = e["callee"]
    collected = e["post"].get("c21_collected")
    hb, hb_post = e["pre"].get("c21_heap"), e["post"].get("c21_heap")
    stats[(c, "c21-other")] += e["pre"].get("c21_other") or 0
    if e["pre"].get("c21_truncated"):
        stats[(c, "c21-truncated")] += 1
    pairs = [(cp, cq, "frame %d slot sp+%d" % (cp["depth"], cp["off"]), "c21-slots")
             for cp, cq in zip(e["pre"].get("c21") or [], e["post"].get("c21") or [])]
    pairs += [(cp, cq, "csr %d (root held in the register)" % cp["csr"], "c21-regs")
              for cp, cq in zip(e["pre"].get("c21r") or [], e["post"].get("c21r") or [])]
    for cp, cq, where, kind in pairs:
        stats[(c, kind)] += 1
        if collected:
            stats[(c, kind + "-collected")] += 1
        w0, w1 = cp["word"], cq["word"]
        if cp["fp"] is not None and cq["fp"] is None:
            add_fail("C21 R-GC-1", "%s: %#x readable before the call, %#x not after" % (where, w0, w1 or 0))
            continue
        if cp["fp"] is None:
            stats[(c, "c21-undecided")] += 1
            continue
        if "altered" in cq:
            # the negative control: content of this kind was read as another (frames.py)
            stats[(c, "c21-altered-%s:%s" % ("seen" if cp["fp"] != cq["fp"] else "missed", cq["altered"]))] += 1
        if cp["fp"] != cq["fp"]:
            bs_prim = e["pre"].get("bs_prim")
            if (c == "rt.Prim" and bs_prim and bs_prim.get("op") in bsmatch.BS_MUTATE_OPS
                    and cp.get("mc_fp") is not None and cp["mc_fp"] == cq.get("mc_fp")):
                stats[(c, "c21-mc-pos-updated")] += 1
            else:
                add_fail("C21 R-GC-1", "%s: %#x -> %#x, term changed" % (where, w0, w1))
                continue
        if w0 != w1:
            stats[(c, "c21-moved")] += 1
            for k in cp["fp"][16:]:
                stats[(c, "c21-moved-kind:" + k)] += 1
            if "r" in cp["fp"][16:]:
                # a two-word reference inside a moved root, compared on its raw words (U-RT-REF-PORT)
                stats[(c, "c21-ref-moved")] += 1
            continue
        if collected and w0 & 3 in (1, 2):
            if not hb:
                stats[(c, "c21-undecided")] += 1
                continue
            left = evacuated(w0, hb, hb_post)
            if left:
                add_fail("C21 R-GC-1", "%s: %#x still points into the %s block a collection evacuated (stale root)" %
                         (where, w0, left))
                continue
            stats[(c, "c21-kept")] += 1
    # RelocFn (Relocated, U-RELOC-FN): one word-level function per call: roots that held the same
    # word before the call hold the same word after it, and an immediate (tag 11) is unchanged
    groups = {}
    roots = [(cp["word"], cq["word"], where, kind) for cp, cq, where, kind in pairs]
    roots += [(cp["word"], cq["word"], "caller root csr %d (save slot, frame %d sp+%d)" % (cp["csr"], cp["depth"], cp["off"]), "c10-saved")
              for cp, cq in zip(e["pre"].get("c10") or [], e["post"].get("c10") or [])]
    roots += [(w0, w1, where, "ctx") for w0, w1, where in ctx_roots]
    for w0, w1, where, kind in roots:
        if w0 is not None and w1 is not None:
            stats[(c, "c21-relocfn-roots-" + kind)] += 1
            groups.setdefault(w0, []).append((w1, where, kind))
    for w0, after in groups.items():
        stats[(c, "c21-relocfn-words")] += 1
        if len({k for _, _, k in after}) > 1:
            stats[(c, "c21-relocfn-cross-kind")] += 1
            if collected and after[0][0] != w0:
                stats[(c, "c21-relocfn-cross-kind-moved")] += 1
        if len(after) > 1:
            stats[(c, "c21-relocfn-shared")] += 1
            if collected:
                stats[(c, "c21-relocfn-shared-collected")] += 1
                if after[0][0] != w0:
                    stats[(c, "c21-relocfn-shared-moved")] += 1
        if len({w1 for w1, _, _ in after}) > 1:
            add_fail("C21 RelocFn", "%#x before the call became %s" %
                     (w0, ", ".join("%#x (%s)" % (w1, where) for w1, where, _ in after)))
        elif w0 & 3 == 3 and after[0][0] != w0:
            add_fail("C21 RelocFn", "immediate %#x became %#x (%s)" % (w0, after[0][0], after[0][1]))


def packed_mfa(x, atoms):
    """(name, arity) of the MFA packed in `x`: the layout of beamrt `bif_fast::apply_mfa_packed` (asm_ctx.rs), the
    same as RowExport's `sfUnpack`."""
    m, f, n = x & 0xFFFF, (x >> 16) & 0xFFFF, (x >> 32) & 0xFFFF
    if atoms and m < len(atoms) and f < len(atoms):
        return "%s:%s/%d" % (atoms[m], atoms[f], n), n
    return "atom#%d:atom#%d/%d" % (m, f, n), n


def outside_row(mfa, entered):
    """Why the x registers of an applyMfa call are not the row's roots, None when they are. `mfa`: what it was asked
    to call; `entered`: the symbol of the word it returned."""
    if mfa in ("erlang:apply/2", "erlang:apply/3"):
        # unwrapped by the resolver (C22's predicate): it writes the target's arguments into x0... The packed row has no
        # successor there (`resolveMfa`); `rt.ApplyMfa`'s says what it answers (`resolveUnwrapped`: C26
        # `unwrap_check`) and counts them all written
        return "apply-unwrap"
    if (entered or "").split(" in section")[0] == "beamx.error_5fhandler.undefined_5ffunction" and mfa != "error_handler:undefined_function/3":
        # The packed call entered `error_handler:undefined_function/3` (C25's `c25-undefined-function`: the target's
        # `-on_load` module not loaded yet, `resolve_unloaded_export` writes x0..x2 = M, F, Args). A certified build
        # refuses an `-on_load` module (SCOPE_REJECT CERTIFIED-NO-ON-LOAD): out of scope
        return "onload"
    return None


def row_at(callee, row, outside):
    """The row a call is judged by. `CallRt ApplyMfa` and `CallRt ApplyFun` write every x register, because they
    unwrap `erlang:apply/2,3` over them (and `ApplyFun` loads a local fun's captures into `x[Arity..]`,
    `abiTable_collect_xWrites`' exceptions, MachEv.lean): at any other call beamrt writes x0 alone among the
    live arguments `x0..x(Arity-1)` and its collection relocates them, which is checked although the row does
    not promise it."""
    if callee not in ("rt.ApplyMfa", "rt.ApplyFun") or outside:
        return row
    return dict(row, ctxWrites=[f for f in row["ctxWrites"] if f == "x0" or not f[1:].isdigit()])


def ctx_roots(e, row, rows, packed, outside, clause, stats):
    """(the ctx words that are machRoots of a collecting row, its liveX), as the exported model says (RowExport.lean):
    excReason, excTrace and x0..x(liveX-1), without those the row writes (`machRootsMinusWrites`). `liveXAtArity3` is
    the row's liveX on a state whose argument 1 packs arity 3 (3: the arity packed in it, bits 32..47; 0: none).
    `packed`: argument 1. `outside` (outside_row): the x registers are not the row's roots; excReason and excTrace
    still are. `clause`: whose count of those left out."""
    lx = (packed >> 32) & 0xFFFF if row.get("liveXAtArity3", 0) == 3 else 0
    roots = ["excReason", "excTrace"] + ["x%d" % i for i in range(min(lx, rows["abi"]["xRegs"]))]
    if rows.get("machRootsMinusWrites"):
        roots = [f for f in roots if f not in row["ctxWrites"]]
    if outside:
        left = {"apply-unwrap": "apply-unwrap-xregs-not-covered", "onload": "onload-xregs-out-of-scope"}[outside]
        stats[(e["callee"], "%s-%s" % (clause, left))] += sum(1 for f in roots if f.startswith("x"))
        roots = [f for f in roots if not f.startswith("x")]
    return roots, lx


def c8_check(e, row, rows, packed, outside, stats, fail):
    """C8 Relocated, immediate roots only (an immediate represents the same value in every view, so a collecting row
    must leave it unchanged): machRoots' ctx part (MachEv.lean). The number of roots compared."""
    if row.get("liveXAtArity3", 0) not in (0, 3):
        fail("C8 model", "liveX shape not understood: %r" % row.get("liveXAtArity3"))
    roots, lx = ctx_roots(e, row, rows, packed, outside, "c8", stats)
    if outside:
        stats[(e["callee"], {"apply-unwrap": "apply-unwrap-calls", "onload": "onload-out-of-scope-calls"}[outside])] += 1
    ca, cb, tnv = words(e["pre"]["ctx"]), words(e["post"]["ctx"]), int(rows["consts"]["theNonValue"], 0)
    n = 0
    for f in roots:
        w0, w1 = (c[rows["abi"]["ctxOff"][f] // 8] for c in (ca, cb))
        if (w0 & 3) == 3 and w0 != tnv:
            n += 1
            if w1 != w0:
                fail("C8 Relocated(immediate root)", "%s %#x -> %#x (liveX %d)" % (f, w0, w1, lx))
    return n


def restore_check(r, stats, fail):
    """C10, the restore: at the return of the younger frame that saved a caller's CSR root, the
    register holds the slot's word and stands for the same term as before the collection."""
    stats[("c10-restore", "n")] += 1
    # the slot's memory is read at the return: a frame that a tail call reused may have
    # overwritten it by then, so the slot word is informational; the term is the check
    if r["reg"] != r["slot"]:
        stats[("c10-restore", "slot reused")] += 1
    if r.get("word_post") is not None and r["word_post"] != r["word_pre"] and r["reg"] == r["word_pre"]:
        fail("C10 R-GC-CSR restore", "csr %d: restored register %#x is the pre-collection word; the slot was relocated to %#x (stale restore)" % (r["csr"], r["reg"], r["word_post"]))
    elif r["fp_before"] is None or r["fp_reg"] is None:
        stats[("c10-restore", "undecided")] += 1
    elif r["fp_before"] != r["fp_reg"]:
        fail("C10 R-GC-CSR restore", "csr %d: restored register %#x stands for a different term" % (r["csr"], r["reg"]))


C5_EXC = ("excReason", "excTrace")
# an x register that differs after a call that may collect: listed as not decided by frame_check. A live one is a root
# (live_x), judged as a term, as C5 does the exception fields, and by C8 and C21; RtWritable has a thunk write no other
X_MOVED = "C5 ctxFrame-relocatable (collects; Relocated is v2)"


def live_x(callee, args, row):
    """How many x registers are the row's roots (`liveX`, MachEv.lean `rowOf`): the arity, packed in argument 1, or
    ApplyFun's argument 2 or ApplyMfa's 3 (`liveXAtArity3` has argument 1's only). `args`: argument 1 and on."""
    if callee in ("rt.ApplyFun", "rt.ApplyMfa"):
        return args[1 if callee == "rt.ApplyFun" else 2]
    return (args[0] >> 32) & 0xFFFF if row.get("liveXAtArity3", 0) == 3 else 0


def x_moved(callee, live, stats, fail):
    """`fail` for frame_check: an x register that moved is counted, by whether it is one of the `live` first."""
    def add(clause, msg):
        if clause == X_MOVED:
            stats[(callee, "x-moved-live" if int(msg.split()[0][1:]) < live else "x-moved-not-live")] += 1
        else:
            fail(clause, msg)
    return add


def ctx_roots_check(e, row, rows, live, outside, stats, fail):
    """What a collecting row leaves of its roots in ctx: C8 the immediates, C5 the live x registers as terms (the
    exception fields are frame_check's), and C21 over them and the stack's."""
    # ctx_roots reads liveX packed in one argument: the row's own, given that way
    packed, by_arity = live << 32, dict(row, liveXAtArity3=3)
    stats[(e["callee"], "c8")] += c8_check(e, by_arity, rows, packed, outside, stats, fail)
    ca, cb = (words(s["ctx"]) for s in (e["pre"], e["post"]))
    at = lambda f: rows["abi"]["ctxOff"][f] // 8
    roots = ctx_roots(e, by_arity, rows, packed, outside, "c21", stats)[0]
    xs = [f for f in roots if f not in C5_EXC]
    stats[(e["callee"], "x-live")] += len(xs)
    c5_relocated_check(e, xs, stats, fail)
    c21_check(e, stats, fail, [(ca[at(f)], cb[at(f)], "ctx " + f) for f in roots])


def c5_relocated_check(e, fields, stats, add_fail):
    """C5 Relocated (R-GC-1) for the ctx exception fields of a collecting row, and its live x registers: the probe
    fingerprints them as terms at the call and at its return. Moved: the same term (counted,
    `~` fingerprints separately: compared by kind and size only); changed: red; readable before and
    not after: red (C21's dangling-pointer test); not moved after a collection of this process: a
    boxed word still pointing into the evacuated block is red (stale root, as C21)."""
    c = e["callee"]
    pre, post = e["pre"].get("c5") or {}, e["post"].get("c5") or {}
    collected = e["post"].get("c5_collected")
    hb, hb_post = e["pre"].get("c5_heap"), e["post"].get("c5_heap")
    for f in fields:
        p5, q5 = pre.get(f), post.get(f)
        if not p5 or not q5:
            stats[(c, "c5-unread:" + f)] += 1
            continue
        w0, w1 = p5["word"], q5["word"]
        boxed = w0 & 3 in (1, 2)
        if collected and boxed:
            stats[(c, "c5-boxed-collected:" + f)] += 1
        if p5["fp"] is not None and q5["fp"] is None:
            add_fail("C5 ctxFrame-relocatable (readable before, not after)", "%s %#x -> %#x" % (f, w0, w1))
            continue
        if p5["fp"] is None:
            if w0 != w1:
                add_fail("C5 ctxFrame-relocatable (v2: collects; not fingerprinted)", "%s %#x -> %#x" % (f, w0, w1))
            else:
                stats[(c, "c5-undecided:" + f)] += 1
            continue
        if p5["fp"] != q5["fp"]:
            add_fail("C5 ctxFrame-relocatable (term changed)", "%s %#x -> %#x" % (f, w0, w1))
            continue
        if w0 != w1:
            stats[(c, "c5-relocated:" + f)] += 1
            if p5["fp"].endswith("~"):
                stats[(c, "c5-relocated-weak:" + f)] += 1
            continue
        if collected and boxed:
            if not hb:
                stats[(c, "c5-undecided:" + f)] += 1
                continue
            left = evacuated(w0, hb, hb_post)
            if left:
                add_fail("C5 ctxFrame-relocatable (stale)", "%s %#x still points into the %s block a collection evacuated" %
                         (f, w0, left))
                continue
            stats[(c, "c5-kept:" + f)] += 1

def frame_check(e, row, rows, regno, stats, fail):
    """C1, C2, C4, C5: RowSat's clauses on the return address, the ctx register, `regsKept` and the ctx
    frame, the same for every row. C5 reads a ctx field the row does not write. `rows`: the file of `row` (rows.json);
    `regno`: its registers' names in the event."""
    arch, abi, off = rows["arch"], rows["abi"], rows["abi"]["ctxOff"]
    sp, ctxr = regno[arch["spReg"]], regno[arch["ctxReg"]]
    a, b = e["pre"]["regs"], e["post"]["regs"]
    ca, cb = words(e["pre"]["ctx"]), words(e["post"]["ctx"])
    cw = lambda c, f: c[off[f] // 8]
    stats[(e["callee"], "frame")] += 1
    # C1
    if row["resumes"] != "restart":
        if b["rip"] != e["ra"]:
            fail("C1 resume", "post pc %#x != ra %#x" % (b["rip"], e["ra"]))
        if b[sp] != a[sp] + arch["raPush"]:
            fail("C1 resume", "post SP %#x != pre SP %#x + %d" % (b[sp], a[sp], arch["raPush"]))
    # C2
    if b[ctxr] != a[ctxr]:
        fail("C2 ctxReg", "%#x -> %#x" % (a[ctxr], b[ctxr]))
    # C4
    for r in row["regsKept"]:
        n = regno[r]
        if b[n] != a[n]:
            fail("C4 regsKept", "%s %#x -> %#x" % (n, a[n], b[n]))
    # C5
    relocatable = {"excReason", "excTrace"} | {"x%d" % i for i in range(abi["xRegs"])}
    for f in off:
        if f in row["ctxWrites"]:
            continue
        if cw(ca, f) != cw(cb, f):
            if row["collects"] and f in C5_EXC:
                continue  # c5_relocated_check below, moved or not
            if row["collects"] and f in relocatable:
                fail(X_MOVED,
                     "%s %#x -> %#x" % (f, cw(ca, f), cw(cb, f)))
            else:
                fail("C5 ctxFrame", "%s %#x -> %#x" % (f, cw(ca, f), cw(cb, f)))
    if row["collects"]:
        c5_relocated_check(e, [f for f in C5_EXC if f in off and f not in row["ctxWrites"]], stats, fail)


def csr_check(e, row, arch, regno, roots, stats, fail):
    """C3: RowSat's clause on the callee-saved registers. `roots()`: (the registers that are machRoots PhysReg
    roots, those of them that are by the runtime's own semantics, whether the frame chain was walked to its end);
    `roots` is None without a StackMap."""
    a, b = e["pre"]["regs"], e["post"]["regs"]
    moved = [regno[r] for r in arch["csrs"] if b[regno[r]] != a[regno[r]]]
    if moved and not row["collects"]:
        for n in moved:
            fail("C3 csrs", "%s %#x -> %#x" % (n, a[n], b[n]))
    elif moved and roots is None:
        for n in moved:
            fail("C3 csr-moved (collects; needs --stackmap)", "%s %#x -> %#x" % (n, a[n], b[n]))
    elif moved:
        model, real, complete = roots()
        for n in moved:
            if n not in model and not complete:
                fail("C3 csrs (v2: frame chain incomplete in the snapshot; raise PROBE_STACK)",
                     "%s %#x -> %#x" % (n, a[n], b[n]))
            elif n not in model:
                fail("C3 csrs (collects: moved CSR not a machRoots PhysReg root)", "%s %#x -> %#x" % (n, a[n], b[n]))
            elif n not in real:
                # Allowed by RowSat (machRoots' F1 gap), not by the runtime's own semantics.
                fail("C3 csrs-real (v2: caller root saved by a younger frame; RowSat allows it)",
                     "%s %#x -> %#x" % (n, a[n], b[n]))
            else:
                stats[(e["callee"], "csr-moved-root")] += 1


def atom_names(path):
    """The program's static atom table (`beamc_atom_table`, extracted from the executable by
    run.sh), in the three layouts `beamrt::program::read_atoms` reads: header (count, extra);
    extra 0: count x {u32 offset, u32 len} then the blob; `PACKED_ATOMS` (1) / `_DEFLATED_DIR` (2):
    (directory length, name bytes), [u32 raw directory length], the directory (zlib-deflated for 2)
    of uleb (length << 1 | explicit start, [start]), then the name pool. None if unreadable."""
    import zlib
    try:
        t = open(path, "rb").read()
        n, extra = struct.unpack_from("<II", t, 0)
        if extra == 0:
            blob = 8 + 8 * n
            return [t[blob + o:blob + o + ln].decode(errors="replace")
                    for o, ln in (struct.unpack_from("<II", t, 8 + 8 * i) for i in range(n))]
        dlen, nb = struct.unpack_from("<II", t, 8)
        if extra == 2:
            d = zlib.decompress(t[20:20 + dlen]); pool = t[20 + dlen:20 + dlen + nb]
        elif extra == 1:
            d = t[16:16 + dlen]; pool = t[16 + dlen:16 + dlen + nb]
        else:
            return None
        out, i, nxt = [], [0], 0
        def uleb():
            v = s = 0
            while True:
                b = d[i[0]]; i[0] += 1; v |= (b & 127) << s; s += 7
                if b < 128:
                    return v
        for _ in range(n):
            c = uleb(); ln = c >> 1
            if c & 1:
                st = uleb()
            else:
                st = nxt; nxt += ln
            out.append(pool[st:st + ln].decode(errors="replace"))
        return out
    except Exception:
        return None

def sep_check(e, stats, add_fail):
    """C20 (R-RT-SEPARATED: RowSat's Separated and OffInMem for the blocks): at the call's return the
    young words [young start, heap_limit), the old block, the stack reservation [stack_lo, stack_hi)
    and the ctx words are pairwise apart, heap_limit + 2^31 does not pass 2^64
    (`Separated.limitRoom`), and the old block is readable; and every other block of
    `proc.off` (`off`, probe.py `off_chunks`: fragment chunks, queued messages, the persistent_term
    slabs the process may have borrowed from) lies apart from all four and is readable. Undecided
    without the layout (no young / stack bounds), or where `off` was asked for and not read."""
    post = e.get("post") or {}
    g = post.get("regions")
    if not g or "young" not in g or "stack" not in g or post.get("off", []) is None:
        stats[(e["callee"], "c20-undecided")] += 1
        return
    stats[(e["callee"], "c20")] += 1
    stats[(e["callee"], "c20-no-off")] += "off" not in post
    y = [g["young"][0], max(g["young"][0], g.get("young_limit", g["young"][1]))]
    parts = {"young": y, "stack": g["stack"], "ctx": g["ctx"]}
    if g.get("old"):
        parts["old"] = g["old"]
    names = sorted(parts)
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            (a0, a1), (b0, b1) = parts[a], parts[b]
            if a0 < a1 and b0 < b1 and not (a1 <= b0 or b1 <= a0):
                add_fail("C20 Separated", "%s [%#x, %#x) overlaps %s [%#x, %#x)" % (a, a0, a1, b, b0, b1))
    if y[1] + 2 ** 31 > 2 ** 64:
        add_fail("C20 Separated", "heap_limit %#x + 2^31 > 2^64" % y[1])
    if g.get("old_readable") is False:
        add_fail("C20 OffInMem", "old block [%#x, %#x) not readable" % tuple(g["old"]))
    for kind, lo, hi, readable in post.get("off", []):
        if kind == "old":
            continue
        stats[(e["callee"], "c20-off-" + kind)] += 1
        for a in names:
            a0, a1 = parts[a]
            if a0 < a1 and lo < a1 and a0 < hi:
                add_fail("C20 OffSeparated", "%s chunk [%#x, %#x) overlaps %s [%#x, %#x)" % (kind, lo, hi, a, a0, a1))
        if not readable:
            add_fail("C20 OffInMem", "%s chunk [%#x, %#x) not readable" % (kind, lo, hi))

def c30_check(lit, regions, off, stats, add_fail, callee):
    """C30 (U-RT-SEPARATED-LITERALS, `MachEv.OffSeparated`'s constant-area conjuncts): every word
    of the literal areas (`lit`: `ro` = `beamc_pure_literals`, `storage` = `beamc_literal_storage`,
    [lo, hi) at run time) lies apart from the young block [young start, max(young end,
    heap_limit)), the process stack reservation and the ctx words, does not wrap, and every block of
    `proc.off` (`off`: the old block and every fragment chunk, probe.py `off_chunks`) lies apart from
    every literal word. Undecided when the regions or `proc.off` were not read."""
    if not lit or not regions or "young" not in regions or "stack" not in regions or off is None:
        stats[(callee, "c30-undecided")] += 1
        return
    stats[(callee, "c30")] += 1
    y = [regions["young"][0], max(regions["young"][1], regions.get("young_limit", regions["young"][1]))]
    parts = [("young", y), ("stack", regions["stack"]), ("ctx", regions["ctx"])] + [(k, [lo, hi]) for k, lo, hi, _ in off]
    stats[(callee, "c30-off-blocks")] += len(off)
    for k, (lo, hi) in sorted(lit.items()):
        if not lo < hi <= 1 << 64:
            add_fail("C30 GATE literal area wraps", "%s [%#x, %#x)" % (k, lo, hi))
            continue
        for name, (b0, b1) in parts:
            if b0 < b1 and not (hi <= b0 or b1 <= lo):
                add_fail("C30 GATE literal area apart", "%s [%#x, %#x) overlaps %s [%#x, %#x)" % (k, lo, hi, name, b0, b1))

def place_check(word, regions, top, off, lit, stats, add_fail, callee):
    """C9 on the word `persistent_term:get/1,2` returns, which can point into memory other processes
    see: a cons or boxed word points into what the model reads for this process, the young words up to
    the heap top `top`, a block of `proc.off` (`off`, probe.py `off_chunks`) or a literal area. So a
    value that is lent and not recorded, which no walk of `proc.off` would list, is red. Undecided
    when the regions or `off` were not read."""
    if word & 3 not in (1, 2):
        return
    if off is None or not regions or "young" not in regions:
        stats[(callee, "c9-place-undecided")] += 1
        return
    at = word & ~3
    places = [("young", regions["young"][0], top)] + [(k, lo, hi) for k, lo, hi, _ in off] + \
        [("literal", lo, hi) for lo, hi in (lit or {}).values()]
    place = next((k for k, lo, hi in places if lo <= at < hi), None)
    if place is None:
        add_fail("C9 result place", "%#x lies in no block of the process: %s" % (
            word, ", ".join("%s [%#x, %#x)" % p for p in places)))
    else:
        stats[(callee, "c9-place-" + place)] += 1

def c31_check(regions, bins, stats, add_fail, callee):
    """C31 (U-RT-SEPARATED, `RowSat`'s `BinsInMem s' ∧ BinsSeparated abi s'`): at a return, every
    off-heap binary the process reaches (`bins`, probe.py `bins_state`: [rc, data, used, static,
    header readable, payload ends readable]) has its 40-byte `RcBinary` header and its payload
    `[data, data + used)` readable and not wrapping (BinsInMem: the header's `data` word and the
    payload's bytes are in memory), and apart from the young block [young start, max(young end,
    heap_limit)), the process stack reservation and the ctx words (BinsSeparated). Undecided when
    the regions or the walk were not read."""
    if bins is None or not regions or "young" not in regions or "stack" not in regions:
        stats[(callee, "c31-undecided")] += 1
        return
    stats[(callee, "c31")] += 1
    y = [regions["young"][0], max(regions["young"][1], regions.get("young_limit", regions["young"][1]))]
    parts = [("young", y), ("stack", regions["stack"]), ("ctx", regions["ctx"])]
    for rc, data, used, static, hdr_ok, ok in bins:
        stats[(callee, "c31-bins")] += 1
        if static:
            stats[(callee, "c31-static")] += 1
        if not hdr_ok or data is None or used is None or not ok:
            add_fail("C31 GATE BinsInMem", "binary %#x: header %s, payload [%s, +%s) %s" % (
                rc, "readable" if hdr_ok else "unreadable", "%#x" % data if data is not None else "?", used,
                "readable" if ok else "unreadable"))
            continue
        for name, lo, n in (("header", rc, 40), ("payload", data, used)):
            if n == 0:
                continue
            hi = lo + n
            if hi > 1 << 64:
                add_fail("C31 GATE BinsSeparated", "binary %#x %s [%#x, +%d) wraps" % (rc, name, lo, n))
                continue
            for pn, (b0, b1) in parts:
                if b0 < b1 and not (hi <= b0 or b1 <= lo):
                    add_fail("C31 GATE BinsSeparated", "binary %#x %s [%#x, %#x) overlaps %s [%#x, %#x)" % (rc, name, lo, hi, pn, b0, b1))

def pid_check(e, stats, add_fail):
    """C27 (RowSat's `s'.proc.pid = s.proc.pid`): the Process id (layout.py `id`, read through the
    context register at the entry and at the return) is the same at the return of every probed call
    that returns. Undecided without the layout's `id`."""
    a, b = (e.get("pre") or {}).get("pid"), (e.get("post") or {}).get("pid")
    if a is None or b is None:
        stats[(e["callee"], "c27-undecided")] += 1
        return
    stats[(e["callee"], "c27")] += 1
    if a != b:
        add_fail("C27 RowSat pid", "Process id %#x at the entry, %#x at the return" % (a, b))

def pending(h):
    """Whether `Process.pending_exit` holds one, by its bytes in hex (None: not read). `PendingExit` is
    #[repr(u8)] with None = NO_PENDING_EXIT = 0 (process.rs): the first byte decides; the payload bytes of
    None are whatever the field last held."""
    return None if h is None else h[:2] != "00"

def exit_check(e, xc, add_fail):
    """A1 (RowSat's per-row exit clause): a call of any row but RecvPeek that was entered with no pending
    exit and returns to compiled code returns with none. RecvPeek, which the clause leaves out, is counted (A2)."""
    c, pre, post = e["callee"], pending(e["pre"].get("pe")), e["post"]
    if c == "rt.RecvPeek":
        if post is not None and pending(post.get("pe")):
            xc[(c, "returned-pending")] += 1
    elif pre:
        xc[(c, "entered-pending")] += 1
    elif pre is None or (post is not None and pending(post.get("pe")) is None):
        xc[(c, "unread")] += 1
    elif post is None:
        xc[(c, "ended-in-call")] += 1
    elif pending(post["pe"]):
        xc[(c, "failed")] += 1
        add_fail("A1 exit pending at the return", "%s: no pending exit at the entry, %s at the return" % (c, post["pe"]))
    else:
        xc[(c, "checked")] += 1

def exit_blind(xc, want):
    """What keeps A1 from being observed: a row of `want` with no return compared, or a call not read."""
    return (["no return of %s" % c for c in sorted(want) if not xc[(c, "checked")] + xc[(c, "failed")]] +
            ["%s unread %d" % (c, n) for (c, k), n in sorted(xc.items()) if k == "unread" and n])

def stack_check(e, stats, add_fail):
    """C33 (RowSat's `s'.stackTop = s.stackTop` and `s'.stackLo = s.stackLo`, U-RT-CALLS): the
    bounds of the process's stack, Process.stack_hi and Process.stack_lo + 8 * CTX_X_EXTRA_COUNT
    (the model's stackTop and stackLo, as xprobe.py reads them at the first entry), are the same at
    the return of every probed call that returns as at its entry. The process's SP lies between them
    at both ends: they are the bounds of the stack the call runs on, not some other two words. It is
    the SP register, except where the probe stops in a helper's Rust body, which runs on the
    scheduler's stack: there it is the SP the thunk saved (`ctx.saved_sp`). Which of the two is
    decided by the place (the helper was called from a runtime thunk, `thunk_ra`, or returns into
    one, `site`), never by the value. Undecided without the layout or when a word is not read."""
    a, b = (e.get("pre") or {}), (e.get("post") or {})
    sa, sb = a.get("stk") or [None], b.get("stk") or [None]
    if None in sa or None in sb:
        stats[(e["callee"], "c33-undecided")] += 1
        return
    stats[(e["callee"], "c33")] += 1
    ra, rb = a.get("rt") or {}, b.get("rt") or {}
    if None not in (ra.get("context_switches"), rb.get("context_switches")) and rb["context_switches"] > ra["context_switches"]:
        stats[(e["callee"], "c33-switched")] += 1
    for i, name in ((0, "stackLo"), (1, "stackTop")):
        if sa[i] != sb[i]:
            add_fail("C33 GATE RowSat %s" % name, "Process.%s %#x at the entry, %#x at the return" % (
                ("stack_lo", "stack_hi")[i], sa[i], sb[i]))
    body = e.get("site", "").startswith("beamrt_")
    for when, (lo, hi, saved), s in (("entry", sa, a), ("return", sb, b)):
        off = body or "thunk_ra" in s
        stats[(e["callee"], "c33-saved-sp")] += off
        sp = saved if off else s["regs"]["rsp"]
        if not lo + 8 * 240 <= sp < hi:
            add_fail("C33 GATE SP in the stack", "%s %#x at the %s outside [%#x, %#x)" % ("ctx.saved_sp" if off else "SP", sp, when, lo + 8 * 240, hi))

# beamrt's STACK_GUARD (exports.rs, R-RT-STACK-LIMIT: STACK_LOW_WATER + 4096 = 16384 + 4096): the
# limit grow_stack_impl keeps above Process.stack_lo (`LimitOk`, Sim/LimitKeep.lean)
STACK_GUARD = 20480

def align16(n):
    return (n + 15) // 16 * 16

def grow7(e, ctx_words):
    """The grow call's (stack_limit, Process.stack_lo, frame): the limit from the ctx dump, stack_lo
    from the x_extra probe (layout.py), the frame from r10 (`mov r10, frame` before the call).
    None when the layout or r10 is missing."""
    x = (e.get("pre") or {}).get("xextra")
    regs = (e.get("pre") or {}).get("regs") or {}
    if not x or x.get("stack_lo") is None or "r10" not in regs or not ctx_words:
        return None
    return ctx_words[OFF_STACK_LIMIT // 8], x["stack_lo"], regs["r10"]

def xextra_check(e, stats, add_fail, buf_roots=0, apply_unwrap=False):
    """C22 (XEXTRA-PIN-PROBE, RowSat's XExtraPlaced / buffer frame): at the call and at its return
    `ctx.x_extra + 8 * 240` is stackLo (= Process.stack_lo + 8 * CTX_X_EXTRA_COUNT, so x_extra =
    stack_lo), and the 240 buffer words are unchanged across the call: every row but `ApplyFun`
    and `applyMfaPacked` has `bufWrites = false` and `liveX = 0` (abiTable_noBuffer_except).
    `ApplyFun` writes its captures past x15 there (`bufWrites` every word), so only its pin is
    checked (C17 compares the captures). `applyMfaPacked` writes no buffer word but roots
    x_extra[0..arity-16) (`liveX` = the packed arity; `buf_roots` = arity - xRegs): at a packed
    arity past x15 a collection may relocate those words (Relocated), so the frame is not compared
    (counted `c22-buffer-rooted`); the probe reads only the buffer's digest, so the words past the roots
    are compared word by word by C25 (`xx_check`). Undecided without
    the layout or an unreadable buffer. A call of `erlang:apply/2,3`
    (`apply_unwrap`): the resolver unwraps it and writes the target's arguments, x_extra included. The
    packed row has no successor there (MachEv.lean `resolveMfa`), `rt.ApplyMfa`'s counts every word
    written (`bufWrites`), so only its pin is checked (`c22-apply-unwrap-row-not-covered`, as C17's
    `c17-export-apply-row-not-covered`)."""
    a, b = (e.get("pre") or {}).get("xextra"), (e.get("post") or {}).get("xextra")
    if not a or not b or a.get("stack_lo") is None or a.get("buf") is None or b.get("buf") is None:
        stats[(e["callee"], "c22-undecided")] += 1
        return
    stats[(e["callee"], "c22")] += 1
    for when, x in (("entry", a), ("return", b)):
        if x["x_extra"] != x["stack_lo"]:
            add_fail("C22 XExtraSep pin", "at the %s ctx.x_extra %#x, Process.stack_lo %#x" % (when, x["x_extra"], x["stack_lo"] or 0))
    if e["callee"] == "rt.ApplyFun":
        stats[(e["callee"], "c22-buffer-written-row")] += 1
    elif apply_unwrap:
        stats[(e["callee"], "c22-apply-unwrap-row-not-covered")] += 1
    elif buf_roots > 0:
        stats[(e["callee"], "c22-buffer-rooted")] += 1
    elif a["buf"] != b["buf"]:
        add_fail("C22 x_extra buffer frame", "the 240-word buffer at %#x changed across the call" % a["x_extra"])

def xx_check(e, stats, add_fail, called_mfa=None):
    """C25 (U-APPLY-MFA-XEXTRA): an ApplyMfaPacked call of packed arity n > xRegs (the probe's `xx`).
    RowSem.applyMfa reads argument j through `xWord` (x_extra[j - 16] from j = 16 on,
    MachEv.lean `xWord` / `xExtraWord`) and roots x_extra[0..n-16) (liveX = n); bufWrites is false.
    (i) the export arm (rax a compiled function's entry: MachEv.lean `applyMfa`, `exportOf ... =
    some entry`): every x0..x(n-1) stands for the same term at the return as at the call (decoded
    values; a word the decoder cannot read is undecided); (ii) buffer words n-16..239 are the same
    words (no row write reaches them); (iii) each rooted word x_extra[k], k < n-16: an immediate is
    the same word, a list or boxed word stands for the same term (fingerprint), a moved one counted
    `c25-root-moved` (a collection relocated it). A builtin of arity past 16 does not exist (no
    F0Builtin), so any other return is counted, not decided."""
    a, b = (e.get("pre") or {}).get("xx"), (e.get("post") or {}).get("xx")
    if not a:
        return
    c = e["callee"]
    if not b or a.get("words") is None or b.get("words") is None:
        stats[(c, "c25-undecided")] += 1
        return
    n = a["arity"]
    nb = max(0, min(n, 256) - 16)
    stats[(c, "c25")] += 1
    stats[(c, "c25-arity-%d" % n)] += 1
    rs = (e.get("post") or {}).get("rax_sym", "").split(" in section")[0]
    # (a program's own `error_handler:undefined_function/3` call reaches the same x-entry through
    # the export arm, x0..x2 its real arguments: compared as an export, not counted here)
    if rs == "beamx.error_5fhandler.undefined_5ffunction" and called_mfa != "error_handler:undefined_function/3":
        # the target module is not loaded yet (an -on_load module, deferred under the OTP boot
        # entry): the resolver enters error_handler:undefined_function/3 with x0..x2 = M, F, Args.
        # No row arm: a certified image has no on_load hook (`certified::gate_on_load_hooks`)
        stats[(c, "c25-undefined-function")] += 1
    elif rs.startswith(("beam.", "beamx.")) and " + " not in rs:
        stats[(c, "c25-export")] += 1
        for i, (v0, v1) in enumerate(zip(a["x"], b["x"])):
            if v0 is None or v1 is None:
                stats[(c, "c25-x-undecided")] += 1
            elif v0 != v1:
                add_fail("C25 applyMfa export args", "x%d (%s) %r -> %r" % (i, "x_extra[%d]" % (i - 16) if i >= 16 else "ctx", v0, v1))
            else:
                stats[(c, "c25-x-equal")] += 1
    else:
        stats[(c, "c25-not-export")] += 1
    if a["x_extra"] != b["x_extra"]:
        add_fail("C25 x_extra pin", "%#x -> %#x" % (a["x_extra"] or 0, b["x_extra"] or 0))
        return
    for k in range(nb, len(a["words"])):
        if a["words"][k] != b["words"][k]:
            add_fail("C25 x_extra past the roots", "x_extra[%d] %#x -> %#x (arity %d)" % (k, a["words"][k], b["words"][k], n))
    for k in range(nb):
        w0, w1 = a["words"][k], b["words"][k]
        if (w0 & 3) not in (1, 2):
            if w0 != w1:
                add_fail("C25 x_extra root (immediate)", "x_extra[%d] %#x -> %#x" % (k, w0, w1))
            continue
        f0, f1 = a["fp"][k], b["fp"][k]
        if f0 is None or f1 is None:
            stats[(c, "c25-root-undecided")] += 1
        elif f0 != f1:
            add_fail("C25 x_extra root (term)", "x_extra[%d] %#x -> %#x stands for another term" % (k, w0, w1))
        else:
            stats[(c, "c25-root-moved" if w0 != w1 else "c25-root-kept")] += 1

def gcroom_check(e, stats, add_fail):
    """C23 (RowSem.gcAlloc.3): after beamrt_gc_alloc_thunk returns, heap_top + 8 * words <= heap_limit."""
    g = (e.get("post") or {}).get("gc_room")
    if e["callee"] != "rt.GcAlloc":
        return
    if not g:
        stats[(e["callee"], "c23-undecided")] += 1
        return
    stats[(e["callee"], "c23")] += 1
    if g["heap_top"] + 8 * g["words"] > g["heap_limit"]:
        add_fail("C23 gcAlloc room", "heap_top %#x + 8 * %d > heap_limit %#x" % (g["heap_top"], g["words"], g["heap_limit"]))

PAUSES = {"Never": False, "ArgumentsOnly": True, "AfterReading": True, "OneAction": True}

def admitted_rows(src=None):
    """The admitted builtins (`mach_verify::linear::table::ADMITTED`, the runtime gate's list and
    `f0Builtins`): `m:f/a` -> its columns, `pauses` the variant's name. Fail closed (exit 2): a list
    or a column this does not read would silently turn C11's or F1's gate off."""
    import re
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/mach_verify/linear/table.rs")
    if src is None:
        src = open(p).read() if os.path.exists(p) else ""
    def refuse(what):
        print("check.py: ADMITTED in %s: %s" % (p, what))
        sys.exit(2)
    columns = {"module": r'"([^"]+)"', "function": r'"([^"]+)"', "arity": r"(\d+)", "footprint": r"(\w+(?:\s*\|\s*\w+)*)",
               "collects": r"(true|false)", "pauses": r"Pauses\s*::\s*(%s)" % "|".join(PAUSES),
               "may_exit": r"(true|false)", "fetch_local": r"(true|false)"}
    table = re.search(r"pub const ADMITTED: \[Admitted; ADMITTED_COUNT\] = \[(.*?)\n\];", src, re.S)
    count = re.search(r"pub const ADMITTED_COUNT: usize = (\d+);", src)
    if not table or not count:
        refuse("not found")
    rows = {}
    # (no string of the table has `//` or a brace in it)
    text = re.sub(r"//[^\n]*", "", table.group(1))
    for body in re.findall(r"\bAdmitted\s*\{([^}]*)\}", text):
        row = {}
        for field in filter(None, map(str.strip, body.split(","))):
            name, _, value = map(str.strip, field.partition(":"))
            read = re.fullmatch(columns.get(name, r"(?!)"), value)
            if not read or name in row:
                refuse("cannot read `%s`" % field)
            row[name] = read.group(1)
        if set(row) != set(columns):
            refuse("no %s in `%s`" % (", ".join(sorted(set(columns) - set(row))), " ".join(body.split())))
        rows["%(module)s:%(function)s/%(arity)s" % row] = row
    if len(rows) != int(count.group(1)):
        refuse("%d rows read, ADMITTED_COUNT is %s" % (len(rows), count.group(1)))
    return rows

def admitted_builtins():
    """`m:f/a` -> whether the admitted row says that the builtin suspends (`pauses`)."""
    return {name: PAUSES[row["pauses"]] for name, row in admitted_rows().items()}

def admitted_fetch_local():
    """`m:f/a` -> the admitted row's `fetch_local` (R-RT-FETCH-LOCAL; F1 checks the true ones)."""
    return {name: row["fetch_local"] == "true" for name, row in admitted_rows().items()}

def f1_check(suspends, fetches, switches):
    """F1 for one call of an admitted `fetch_local` builtin: None, or what is wrong. The builtin itself fetches nothing.
    While one that yields part-way (its row's `pauses` is not `Never`) is switched out, the scheduler fetches once before each
    turn it gives the process (`scheduler.rs` `prepare_slice`): at most one fetch per context switch."""
    allowed = switches if suspends else 0
    if fetches > allowed:
        return "%d fetch_signals inside the call%s" % (fetches, " and %d context switches" % switches if suspends else "")

def yielding_missing(admitted, yielded, killed):
    """What the run (sfrows) did not show of the admitted builtins that yield part-way, each a probe error.
    `yielded`: `m:f/a` -> [calls switched out, calls with a fetch meanwhile]; `killed`: exits taken inside one."""
    rows = [m for m, suspends in sorted(admitted.items()) if suspends]
    out = ["%s never switched out in a call" % m for m in rows if not yielded.get(m, [0, 0])[0]]
    if rows and not any(yielded.get(m, [0, 0])[1] for m in rows):
        out.append("no signal fetch while one was switched out")
    if rows and not killed:
        out.append("no process ended by an exit signal while one was switched out")
    return out

def arg_rows(src=None):
    """The argument rows (`mach_verify::linear::table::ARG_ADMITTED`, K2 #1772: a builtin admitted
    for some arguments only): [(m:f/a, [pattern, ...])], a pattern ("any",), ("nil",),
    ("atom", name), ("self",) or ("pair", name). [] when the table has no ARG_ADMITTED (main before
    K2); fail closed (exit 2) when it has one this parse does not read in full."""
    import re
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/mach_verify/linear/table.rs")
    if src is None:
        src = open(p).read() if os.path.exists(p) else ""
    if "pub const ARG_ADMITTED" not in src:
        return []
    n = re.search(r"pub const ARG_ADMITTED_COUNT: usize = (\d+);", src)
    out = []
    for m in re.finditer(r'ArgAdmitted \{\s*module:\s*"([^"]+)",\s*function:\s*"([^"]+)",\s*arity:\s*(\d+),\s*pats:\s*\[([^\]]*)\]\s*\}', src):
        pats = []
        for t in [x.strip() for x in m.group(4).split(",") if x.strip()]:
            pm = re.fullmatch(r'ArgPat::(Any|Nil|SelfPid)|ArgPat::(Atom|Pair)\("([^"]+)"\)', t)
            if pm is None:
                print("check.py: ARG_ADMITTED pattern %r not understood" % t)
                sys.exit(2)
            pats.append(({"Any": ("any",), "Nil": ("nil",), "SelfPid": ("self",)}[pm.group(1)] if pm.group(1)
                         else ("atom" if pm.group(2) == "Atom" else "pair", pm.group(3))))
        out.append(("%s:%s/%s" % m.groups()[:3], pats))
    if not n or len(out) != int(n.group(1)):
        print("check.py: read %d rows of ARG_ADMITTED from %s, ARG_ADMITTED_COUNT says %s" % (len(out), p, n.group(1) if n else "nothing"))
        sys.exit(2)
    return out

def arg_row_match(rows, mfa, argw, atoms):
    """The index of the first argument row `mfa`'s call matches with its first argument words
    `argw` (probe.py `arg_shallow`: [word, first element of a 2-tuple or -1]), None when none does, or
    "undecided" when a row of that MFA could match but a word or name is not read. `SelfPid` is
    not decided (no row uses it): undecided."""
    und = False
    for i, (m, pats) in enumerate(rows):
        if m != mfa:
            continue
        ok = True
        for j, pt in enumerate(pats[:int(m.rsplit("/", 1)[1])]):
            if pt[0] == "any":
                continue
            if argw is None or j >= len(argw):
                ok = None; break
            w, first = argw[j]
            def atom_is(x, name):
                if x is None:
                    return None
                if x & 0x3F != 0x0B:
                    return False
                return None if not atoms or (x >> 6) >= len(atoms) else atoms[x >> 6] == name
            r = (w == 0x1B if pt[0] == "nil" else atom_is(w, pt[1]) if pt[0] == "atom" else
                 (False if first == -1 else atom_is(first, pt[1])) if pt[0] == "pair" else None)
            if r is None:
                ok = None; break
            if not r:
                ok = False; break
        if ok:
            return i
        if ok is None:
            und = True
    return "undecided" if und else None

def arg_row_no_return(rows, mfa, argw, atoms):
    """What a call of `mfa` that does not return counts as among the argument rows: None when it matches none
    of them, else a name to print. The clauses AR holds a row's call to are read at its return, so such a call
    is undecided, never passed."""
    row = arg_row_match(rows, mfa, argw, atoms)
    return None if row is None else "%s row %s" % (mfa, "?" if row == "undecided" else row)

def suspend_keys():
    """NativeThunk keys of the RT_ENTRIES rows with `suspends: true`
    (crates/beamc-core/src/mach_verify/linear/table.rs); None when the table has no RT_ENTRIES."""
    import re
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/mach_verify/linear/table.rs")
    src = open(p).read() if os.path.exists(p) else ""
    if "RT_ENTRIES" not in src:
        return None
    rows = re.findall(r"RtEntry \{\s*key:\s*NativeThunk::(\w+),(.*?)\}", src, re.S)
    n = re.search(r"RT_ENTRIES: \[RtEntry; (\d+)\]", src)
    # fail closed: as ADMITTED, the rows read must be the array's declared length
    if not rows or not n or len(rows) != int(n.group(1)):
        print("check.py: read %d rows of RT_ENTRIES from %s, its type says %s" % (len(rows), p, n.group(1) if n else "nothing"))
        sys.exit(2)
    return {k for k, body in rows if re.search(r"suspends: true", body)}

_RT_BIFS = None

def runtime_bifs():
    """The builtins `resolve_call` answers before the export table: beamrt's BIF index
    (crates/beamrt/src/bif.rs, `"m":"f"/a => handler` rows), the closed-world overrides
    (crates/beamc-core/src/abi_names.rs `closed_world_overrides!`, the same row form), the optional
    families' rows (abi_names/bif_family.rs, the same row form) and the direct
    BIFs (`direct_bifs`). `exportOf = none` is decided only for an MFA outside them (a builtin
    outside ADMITTED is not the row's: R-RT-BIF-GATE)."""
    global _RT_BIFS
    if _RT_BIFS is None:
        here = os.path.dirname(os.path.abspath(__file__))
        _RT_BIFS = set()
        for rel, least in (("../../crates/beamrt/src/bif.rs", 100), ("../../crates/beamc-core/src/abi_names.rs", 10),
                           # the optional families' own rows (e.g. the dist family's erlang:nodes/0,1,2)
                           ("../../crates/beamc-core/src/abi_names/bif_family.rs", 10)):
            p = os.path.join(here, rel)
            src = open(p).read() if os.path.exists(p) else ""
            rows = {"%s:%s/%s" % m for m in re.findall(r'"([^"]+)":"([^"]+)"/(\d+)\s*=>', src)}
            # fail closed: an index not read would turn its builtins into missing exports
            if len(rows) < least:
                print("check.py: read %d builtin rows from %s" % (len(rows), p))
                sys.exit(2)
            _RT_BIFS |= rows
        _RT_BIFS |= set(direct_bifs().values())
        # The module families and built-in NIF modules beamrt registers outside those rows, each
        # kept whole as `module:*` (an over-approximation: a missing function of such a module is
        # counted, not decided): the optional families (beamc-core abi_names/bif_family.rs
        # `FAMILIES`; `re` lists its entries by hand), a `bif_family!(.., "module", Some(entry))`,
        # `builtin_nif!("module", ..)` and the built-in NIF entries `entry!(c"module", ..)` under
        # crates/beamrt/src. A `bif_family!(.., "module", None; rows)` adds its rows only.
        mods = set(re.findall(r'module:\s*"([^"]+)"', open(os.path.join(here, "../../crates/beamc-core/src/abi_names/bif_family.rs")).read()))
        for root, _, files in os.walk(os.path.join(here, "../../crates/beamrt/src")):
            for fn in files:
                if fn.endswith(".rs"):
                    src = open(os.path.join(root, fn)).read()
                    for m in re.finditer(r'^bif_family!\(\s*"[^"]*",\s*\w+,\s*"([^"]+)",\s*(None|Some)', src, re.M):
                        if m.group(2) == "Some":
                            # a module entry: it answers every function of the module
                            mods.add(m.group(1))
                        else:
                            # its rows only (`"f"/a => ..`, up to the closing `);`)
                            end = src.find(");", m.end())
                            _RT_BIFS.update("%s:%s/%s" % (m.group(1), f, ar) for f, ar in
                                            re.findall(r'"([^"]+)"/(\d+)\s*=>', src[m.end():end]))
                    mods |= set(re.findall(r'^builtin_nif!\(\s*"([^"]+)"', src, re.M))
                    mods |= set(re.findall(r'\bentry!\(\s*c"([^"]+)"', src))
        mods.discard("beamrt_test_export_publication")
        # fail closed: the families this reads today (re, ets, prim_file, prim_socket, prim_tty, ...)
        if not {"re", "ets", "prim_file", "prim_socket", "prim_tty"} <= mods:
            print("check.py: builtin families / NIF modules read: %s" % sorted(mods))
            sys.exit(2)
        _RT_BIFS |= {"%s:*" % m for m in mods}
    return _RT_BIFS


def is_runtime_bif(mfa):
    """`m:f/a` is a builtin `resolve_call` answers first (`runtime_bifs`, a module family included)."""
    b = runtime_bifs()
    return mfa in b or "%s:*" % mfa.split(":", 1)[0] in b

def c32_arity(sem, mfa, n):
    """The number of arguments of a CallBifDirect / ApplyMfaPacked call; None when not known: a direct
    BIF id with no row in direct_bif.rs."""
    if sem != "bifDirect":
        return n
    return int(mfa.rsplit("/", 1)[1]) if mfa.rsplit("/", 1)[-1].isdigit() else None

def c32_term(stats, mfa, side, adm, d):
    """Counts one argument or result (`d`: probe.py `decode`, None when there is no word) and says whether
    it was read in full. One that was not is undecided, whatever was seen of it: a map in the part not
    reached, or one with a key the probe cannot name, is in no list."""
    if d is not None and not d["truncated"]:
        return True
    stats[("c32", "undecided-%d" % adm)] += 1
    # the control: sfrows hands phash2/1 (not admitted) a map with a map for a key
    stats[("c32", "control")] += (mfa, side) == ("erlang:phash2/1", "arg0")
    return False

def c32_missing(stats):
    """What keeps C32 from having judged every map of a run (sfrows), each a probe error."""
    out = []
    if not all(stats[("c32", "arg-%s-1" % k)] for k in ("flatmap", "hamtmap")):
        out.append("no admitted row took a flat map, or none took a HAMT map")
    out += ["%s had a map" % w for w, k in (("no CallRt Raise reason", "of-CallRt Raise"), ("no CallRt BifCmp operand", "of-CallRt BifCmp")) if not stats[("c32", k)]]
    if not stats[("c32", "no-return")]:
        out.append("no call that did not return had a map")
    if stats[("c32", "undecided-1")]:
        out.append("%d terms at admitted rows not read in full" % stats[("c32", "undecided-1")])
    if stats[("c32", "arity-unknown")]:
        out.append("%d calls of unknown arity" % stats[("c32", "arity-unknown")])
    if stats[("c32", "control")] != 1:
        out.append("sfrows' undecidable map was reported %d times, not once: such terms are dropped" % stats[("c32", "control")])
    return out

def direct_bifs():
    """`call_bif_direct`'s BIF ids (crates/beamc-core/src/abi_names/direct_bif.rs)."""
    import os, re
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../crates/beamc-core/src/abi_names/direct_bif.rs")
    src = open(p).read() if os.path.exists(p) else ""
    rows = {int(m.group(1)): "%s:%s/%s" % (m.group(2), m.group(3), m.group(4))
            for m in re.finditer(r'(\d+) => "([^"]+)", "([^"]+)", (\d+);', src)}
    # fail closed: every `N =>` row line parsed, and the ids are 0..n-1 (the table has no count
    # constant; its ids are dense)
    lines = len(re.findall(r'^\s*\d+ => "', src, re.M))
    if not rows or lines != len(rows) or sorted(rows) != list(range(len(rows))):
        print("check.py: read %d direct BIF rows of %d row lines from %s (ids dense: %s)" % (len(rows), lines, p, sorted(rows) == list(range(len(rows)))))
        sys.exit(2)
    return rows

# rt-rows report columns (one row per MFA reached through a result row's builtin branch)
RT_COLS = ["mfa", "calls", "returned", "raised", "collected", "switched", "mbox_changed",
           "pending_exit_set", "signals(calls/hits)", "self_changed", "world_changed", "ctx_fields_written",
           "c9_args_not_fullrepr"]

FUN_ROWS = {"rt.MakeFun", "rt.ApplyFun", "rt.ApplyMfa"}
# C28: non-collecting rows rows.json does not carry (the checker's barriers, nc_rows.py)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nc_rows import NC_EXTRA  # noqa: E402
from termfp import KINDS  # noqa: E402
import bsmatch  # noqa: E402  (C38)
import excprim  # noqa: E402  (C37)
import mapprim  # noqa: E402  (C39)

def sym_module(sym):
    """The module of an x-entry's symbol (`beamx__<mod>__<fun>__<arity>[__f<id>]`, each name
    `mangle_into`-escaped, so `__` only separates; encode/mod.rs `xentry_symbol`), or None. gdb
    prints a name that reads as an Ada one with `.` for `__` (`beamx.<mod>.<fun>...`)."""
    m = re.match(r"beamx(?:__(.*?)__|\.(.*?)\.)", sym or "")
    if not m:
        return None
    return re.sub(r"_([0-9a-fA-F]{2})", lambda h: chr(int(h.group(1), 16)), m.group(1) or m.group(2))

def index_check(c, fe, stats, fail, funtab, clause):
    """`Image.funIndexOf` against the run: the descriptor `beamrt_make_fun` interned
    (`exports::intern_fun_entry`, through `program::local_fun`) carries the image's local fun row
    for its (x-entry, num_free), read from the executable by funtab-extract.py, not through the
    runtime: there is such a row, and module, name and FunT index (`new_index`, row +20) equal
    the row's (the runtime's fallback for a missing row, index 0 under `fun_owner`'s names, is
    red), and its arity is the image's function's: the parameters its x-entry symbol gives less
    `num_free` (`ValidEntryValue.localFun`; without a symbol, those the line table gives, linetab.py). `funtab` is `{"code_start": run-time address, "rows":
    {(xentry offset, num_free): (mod_atom, fun_atom, new_index, arity, module)}}`, or None (not decided);
    a row whose arity neither gives (None) is not decided either."""
    if funtab is None:
        stats[(c, "funidx-undecided")] += 1
        return
    r = funtab["rows"].get((fe["code"] - funtab["code_start"], fe["num_free"]))
    if r is None:
        fail(clause, "x-entry %#x / num_free %d: no local fun row in the image" % (fe["code"], fe["num_free"]))
        return
    stats[(c, "funidx-checked")] += 1
    if fe["index"] != r[2] or fe["module"] != (r[0] << 6) | 0x0B or fe["name"] != (r[1] << 6) | 0x0B:
        fail(clause, "descriptor module/name/index %#x/%#x/%d, image row atoms %d/%d index %d" %
             (fe["module"], fe["name"], fe["index"], r[0], r[1], r[2]))
    if r[3] is None:
        stats[(c, "funidx-undecided")] += 1
        return
    stats[(c, "funidx-arity-checked")] += 1
    if fe["arity"] != r[3]:
        fail(clause, "descriptor arity %d, the image's function takes %d and %d free" % (fe["arity"], r[3], fe["num_free"]))

_ADMITTED = None

def export_check(c, fi, fo, fun, arity, stats, fail, atoms, atom_is, exc_error, tag="c17", label="C17 applyFun", exports=None, unwrap=None):
    """C17's export arm (`RowSem.applyFun` on `FullRepr.exportFun`): a wrong arity is `badarity`; the
    right one is `resolveMfa` of the cell's `M:F/A` (MachEv.lean): no NIF, not `erlang:apply/2,3`,
    an admitted builtin returns through `beamc_xret` (or `0` with its exception), any other MFA
    returns its export's x-entry with `x0..x(A-1)` unchanged, else `0` with `error:undef`.
    `exportOf` is decided with the image's export table (`exports`, `export_map`: the rows of
    `beamc_export_table`, read by globals.py): the entry returned is the row's own address
    (`entry_addr_check`), and an MFA that is neither an
    admitted builtin nor `erlang:apply/2,3` nor a row must return `0` with `error:undef`
    (`<tag>-none-undef`); returning a compiled entry there is red. A builtin outside ADMITTED is
    still counted, not decided (its answer comes before the table). Without the table the arm is
    counted `<tag>-none-undecided`. Not decidable here: an MFA with a row answered `undef` (an
    `-on_load` module not loaded yet without an error handler, outside the certified scope;
    counted `<tag>-export-listed-undef`); an installed NIF (ROW-APPLY-NIF) is not told apart."""
    def atom_id(w):
        return w >> 6 if w is not None and w & 0x3F == 0x0B else None
    m, f, aw = atom_id(fun.get("m")), atom_id(fun.get("f")), fun.get("arity_word")
    if (fun.get("header_arity") != 3 or m is None or f is None or aw is None or aw & 0xF != 0xF
            or (aw >> 4) >= 256):
        # no FullRepr.exportFun for this cell: the row has no behaviour
        stats[(c, tag + "-export-no-repr-row-not-covered")] += 1
        return
    a = aw >> 4
    if atoms is None or m >= len(atoms) or f >= len(atoms):
        # a name outside the linked table is no export's: `undef`. On another answer it is not decided (only a certified
        # image ends at a builtin so named)
        undef = tag == "c26" and atoms is not None and fo["rax"] == 0 and exc_error is not None and fo["excClass"] == exc_error and atom_is(fo["excReason"], "undef")
        stats[(c, tag + "-unlinked-undef" if undef else "fun-undecided")] += 1
        return
    mn, fn = atoms[m], atoms[f]
    raised = exc_error is not None and fo["excClass"] == exc_error
    if a != arity:
        stats[(c, tag + "-export-badarity")] += 1
        r = fo["excReason"]
        ok = (fo["rax"] == 0 and r is not None and r[0] == "tuple" and len(r[1]) == 2 and atom_is(r[1][0], "badarity")
              and r[1][1][0] == "tuple" and len(r[1][1][1]) == 2)
        if ok:
            lst, args = r[1][1][1][1], []
            while lst and lst[0] == "cons":
                args.append(lst[1]); lst = lst[2]
            rf = fo.get("reason_fun") or {}
            ok = (lst == ["nil"] and (None in fi["x"][:arity] or args == fi["x"][:arity])
                  and rf.get("kind") == "export" and (rf.get("m"), rf.get("f"), rf.get("arity_word")) == (fun["m"], fun["f"], aw))
        if not ok:
            fail(label + " export badarity", "rax %#x, reason %r" % (fo["rax"], r))
        if not raised:
            fail(label + " export badarity class", "exc_class %r, error is %r" % (fo["excClass"], exc_error))
        return
    if mn == "erlang" and fn == "apply" and a in (2, 3):
        # the resolver unwraps it (`is_apply`): C17 / C26 check the call it unwraps to (`unwrap_check`)
        if unwrap is not None:
            unwrap()
            return
        stats[(c, tag + "-export-apply-row-not-covered")] += 1
        return
    if arity > 16:
        # arguments past x15 are in `x_extra`; a collection in the MFA loop roots them (the row's
        # `liveX` is the arity, `Relocated`): modelled, compared like the rest
        stats[(c, tag + "-export-xextra")] += 1
    rs = (fo.get("rax_sym") or "").split(" in section")[0]
    global _ADMITTED
    if _ADMITTED is None:
        _ADMITTED = admitted_builtins()
    builtin = "%s:%s/%d" % (mn, fn, a) in _ADMITTED
    # `exportOf = none`: no row of the image's export table (None: the table was not read)
    none = None if exports is None else (not builtin and (m, f, a) not in exports
                                         and not is_runtime_bif("%s:%s/%d" % (mn, fn, a)))
    if fo["rax"] == 0:
        r = fo["excReason"]
        if builtin:
            # `ExcOf` of the builtin's exception, any class
            stats[(c, tag + "-export-builtin-raised")] += 1
        elif atom_is(r, "undef"):
            stats[(c, tag + "-export-undef")] += 1
            stats[(c, tag + ("-none-undecided" if none is None else "-none-undef" if none else "-export-listed-undef"))] += 1
            if not raised:
                fail(label + " export raise class", "exc_class %r, error is %r" % (fo["excClass"], exc_error))
        elif none:
            fail(label + " exportOf none", "%s:%s/%d has no export row and is no builtin, raised %r (not error:undef)" % (mn, fn, a, r))
        else:
            # a builtin outside the admitted list raising, or an `undef` mismatch: only the former is
            # out of the row (R-RT-BIF-GATE fail-stops it in a certified image); not told apart here
            stats[(c, tag + "-export-nonadmitted-builtin-row-not-covered")] += 1
        return
    if rs == "beamc_xret":
        if builtin:
            stats[(c, tag + "-export-builtin")] += 1
        elif none:
            fail(label + " exportOf none", "%s:%s/%d has no export row and is no builtin, returned through beamc_xret" % (mn, fn, a))
        else:
            # a builtin outside the admitted list: the row's export / undef arms do not cover it
            stats[(c, tag + "-export-nonadmitted-builtin-row-not-covered")] += 1
        return
    if builtin:
        fail(label + " export order", "%s:%s/%d is an admitted builtin, returned %s" % (mn, fn, a, rs or hex(fo["rax"])))
        return
    if none:
        fail(label + " exportOf none", "%s:%s/%d has no export row, returned %s (not 0 with error:undef)" % (mn, fn, a, rs or hex(fo["rax"])))
        return
    stats[(c, tag + "-export-entry")] += 1
    # the export's x-entry (`encode/mod.rs` `xentry_symbol`, `beamx__<mod>__<fun>__<arity>`, names
    # `mangle_into`-escaped) or, for a function gdb names by its dotted alias, `beamx.<mod>.<fun>`
    # (gdb shows the dotted alias with each name `mangle_into`-escaped, `beamx.init.get_5fargument`)
    if not (is_xentry(rs, mn, fn, a) or unnamed_entry(rs, (m, f, a), exports)):
        fail(label + " export entry", "%s:%s/%d returned %s" % (mn, fn, a, rs or hex(fo["rax"])))
    entry_addr_check(c, tag, label, (m, f, a), fo["rax"], exports, stats, fail)
    if any(v is None for v in fi["x"][:a] + fo["x"][:a]):
        stats[(c, "fun-undecided")] += 1
    elif fo["x"][:a] != fi["x"][:a]:
        fail(label + " export x registers", "after %r, arguments %r" % (fo["x"][:a], fi["x"][:a]))

def export_map(rows, code_start):
    """`exportOf` as the image has it: globals.py's rows as {(module, function, arity): run-time
    x-entry}, the address `None` when the run's code start was not read; `None` without the table."""
    return None if rows is None else {tuple(r[:3]): code_start + r[3] if code_start else None for r in rows}

def entry_addr_check(c, tag, label, key, rax, exports, stats, fail):
    """`resolveMfa`'s `retReg = entry` with `exportOf m f a = some entry`: the word returned is the
    address in the image's own row for the MFA. Its symbol (`is_xentry`) cannot tell this: gdb's dotted
    alias has no arity. Without a row or the code start: undecided."""
    want = exports.get(key) if exports is not None else None
    if want is None:
        stats[(c, tag + "-export-addr-undecided")] += 1
        return
    stats[(c, tag + "-export-addr")] += 1
    if rax != want:
        fail(label + " export entry address", "returned %#x, the image's export row has %#x" % (rax, want))

def unnamed_entry(rs, key, exports):
    """Is the word returned at no symbol (gdb's answer), as all compiled code of a certified image is, with
    an address in the image's row for `key` to compare it with? Then `entry_addr_check` alone decides it.
    Any other image keeps its symbols: there such a word is no x-entry."""
    return "--certified-image" in sys.argv and rs.startswith("No symbol matches ") and exports is not None and exports.get(key) is not None

def mangle(name):
    """`encode/mod.rs` `mangle_into`: alphanumerics kept, every other byte `_%02x`."""
    return "".join(ch if ch.isascii() and ch.isalnum() else "".join("_%02x" % b for b in ch.encode()) for ch in name)

def is_xentry(rs, mn, fn, a):
    """Is `rs` the symbol of `mn:fn/a`'s x-entry? (its dotted alias has no arity)"""
    dotted = ("beamx.%s.%s" % (mn, fn), "beamx.%s.%s" % (mangle(mn), mangle(fn)))
    return rs in dotted or (sym_module(rs) == mn and
                            re.fullmatch(r"beamx__.*?__%s__%d" % (re.escape(mangle(fn)), a), rs, re.I) is not None)

def bif_args_check(e, mfa, admitted, n_cargs, allows, stats, fail):
    """C9 on the arguments of a direct call (`RowSem.bifDirect.2` / `.4`): ctx, the key and the builtin's
    arguments fit the C argument registers, and every argument has a FullRepr. An id with no name (so no
    arity) is undecided, and an argument not read to its end when the builtin is admitted. The row says nothing of
    another builtin (`F0Builtin`): there an unread argument is counted apart (sfrows has one on purpose, a map
    with a map for a key), a wrong one is red all the same."""
    c, name, slash, n = e["callee"], *mfa.rpartition("/")
    args = (e["pre"].get("args") or [])[:int(n)] if slash else []
    if slash and 2 + int(n) > n_cargs:
        fail("C9 direct arity", "%s: %d C arguments, %d registers" % (mfa, 2 + int(n), n_cargs))
    if not slash or len(args) < int(n) or any(d is None or d.get("truncated") for d in args):
        stats[(c, "c9-args-undecided" if admitted or not slash else "c9-args-unread-not-admitted")] += 1
        return
    stats[(c, "c9-args" if admitted else "c9-args-not-admitted")] += 1
    args_repr(args, mfa, allows, fail)

def args_repr(args, what, allows, fail):
    for j, d in enumerate(args):
        bad = sorted({k[0] for k in d["kinds"] if not allows(k[0], k[1], d["kinds"])})
        if bad:
            fail("C9 args FullRepr", "%s: argument %d without a FullRepr: %s" % (what, j, ", ".join(bad)))

def send_args_check(e, allows, stats, fail):
    """C9 on `beamrt_send_thunk(ctx, dest, msg)` (`RowSem.send.1` / `.2`): both words have a FullRepr at the call."""
    args = e["pre"].get("args") or []
    if len(args) != 2 or any(d is None or d.get("truncated") for d in args):
        stats[(e["callee"], "c9-send-undecided")] += 1
        return
    stats[(e["callee"], "c9-send")] += 1
    args_repr(args, "send", allows, fail)

def unwrap_check(c, fi, fo, stats, fail, raised_with, resolve_fun, resolve_export):
    """C26, `resolveUnwrapped` (APPLY-ERLANG-STUB): what a dynamic call of `erlang:apply/2,3` answers, against the levels
    the probe read at the call (funcells.py `unwrapped`), in `resolve_call`'s order: an `M` or `F` that is no atom is
    `badarg`; a list of 1,024 cells is `system_limit`, whatever follows; one that does not end in `[]` is `badarg`; 256
    elements or more are `undef` for `apply/3` (for `apply/2`: `badfun`, or `badarity`, which every fun then has). A
    target that is `erlang:apply/2,3` is unwrapped again. The last one is answered as if it had been called with the
    list's elements in the x registers: C17's cases for a fun, the export arm for an `M:F`. Each count is `c26-uw-…`."""
    tag, label = "c26-uw", "C26 applyMfa unwrap"
    stats[(c, tag)] += 1
    for level, st in enumerate(fi.get("uw") or [{"unread": True}]):
        if st.get("unread"):
            break
        n, mfa = st["cells"], st["n"] == 3
        no_mf = mfa and not all(w & 0x3F == 0x0B for w in (st["m"], st["f"]))
        why, reason = (("badarg-mf", "badarg") if no_mf else ("system-limit-list", "system_limit") if n >= 1024 else
                       ("badarg-improper", "badarg") if not st["nil"] else ("undef-xmax", "undef") if mfa and n >= 256 else (None, None))
        if why is None:
            fun = {"kind": "export", "header_arity": 3, "m": st["m"], "f": st["f"], "arity_word": n << 4 | 0xF} if mfa else st["fun"]
            if (n in (2, 3) and fun.get("kind") == "export" and fun.get("arity_word") == n << 4 | 0xF
                    and (fun["m"], fun["f"]) == (fi["a1"], fi["a2"])):
                continue
        stats[(c, tag + ("-nested" if level else "-once"))] += 1
        if why is not None:
            stats[(c, tag + "-" + why)] += 1
            if not raised_with(reason):
                fail(label + " " + reason, "level %d, %d cells: returned %#x, class %r, reason %r"
                     % (level, n, fo["rax"], fo["excClass"], fo["excReason"]))
        elif mfa:
            resolve_export(dict(fi, x=st["x"]), fun, n, tag, label)
        else:
            resolve_fun(dict(fi, x=st["x"], fun_value=st["fun_value"]), fun, n, tag, label)
        return
    stats[(c, tag + "-undecided")] += 1

def applymfa_terms_check(c, fi, fo, stats, fail, atoms, atom_is, exc_error, exports=None, resolve_fun=None):
    """C26 (U-RT-APPLYMFA-TERMS (2)): `RowSem.applyMfa .terms` on a call of
    `beamrt_apply_mfa_thunk(ctx, M, F, Arity)` (CallRt ApplyMfa, the dynamic M:F(Args)), in the
    runtime's order (`resolve_call`, exports.rs): a non-atom `M` or `F` is `error:badarg` (`bad_apply`,
    before the arity), then an arity at or past CTX_X_MAX_ARGS = 256 is `error:undef`, then
    `resolveMfa` of the atom pair, C17's export arm read on `{M, F, Arity}` (an admitted builtin
    through `beamc_xret`, an export's x-entry with x0..x(Arity-1) unchanged, else `0` with
    `error:undef`; `erlang:apply/2,3` is `unwrap_check`'s). A raise returns `0` (retReg) with `excClass = EXC_ERROR`."""
    m, f, arity = fi["a1"], fi["a2"], fi["a3"]
    stats[(c, "c26-checked")] += 1
    def is_atom(w):
        return w & 0x3F == 0x0B
    def raised_with(name):
        return (fo["rax"] == 0 and exc_error is not None and fo["excClass"] == exc_error
                and atom_is(fo["excReason"], name))
    if not (is_atom(m) and is_atom(f)):
        stats[(c, "c26-badarg")] += 1
        if not raised_with("badarg"):
            fail("C26 applyMfa terms badarg", "M %r, F %r: returned %#x, class %r, reason %r"
                 % (fi.get("m_value"), fi.get("f_value"), fo["rax"], fo["excClass"], fo["excReason"]))
        return
    if arity >= 256:
        stats[(c, "c26-undef-xmax")] += 1
        if not raised_with("undef"):
            fail("C26 applyMfa terms undef past xMax", "arity %d: returned %#x, class %r, reason %r"
                 % (arity, fo["rax"], fo["excClass"], fo["excReason"]))
        return
    def resolve_export(fi, fun, arity, tag, label):
        export_check(c, fi, fo, fun, arity, stats, fail, atoms, atom_is, exc_error, tag=tag, label=label, exports=exports)
    if arity in (2, 3) and atoms is not None and all(w >> 6 < len(atoms) for w in (m, f)) and (atoms[m >> 6], atoms[f >> 6]) == ("erlang", "apply"):
        unwrap_check(c, fi, fo, stats, fail, raised_with, resolve_fun, resolve_export)
        return
    resolve_export(fi, {"header_arity": 3, "m": m, "f": f, "arity_word": (arity << 4) | 0xF}, arity, "c26", "C26 applyMfa terms")

def c26_packed_check(e, key, rax, cls, reason, stats, fail, atoms, exc_error, exports=None):
    """C26 (U-RT-APPLYMFA-TERMS (1)): the undef arms of `RowSem.applyMfa .packed`, word by word at the
    return of `beamrt_apply_mfa_packed_thunk` (retReg = 0, excClass = EXC_ERROR, excReason =
    atom(undef): MachEv.lean `ExcOf ... error undef`). (a) A packed arity at or past
    CTX_X_MAX_ARGS = 256 is `undef` (`resolve_call`, exports.rs; the row's `else`). (b) Below it,
    `resolveMfa`'s `exportOf = none`: the packed `{M, F, A}` is neither an admitted builtin nor
    `erlang:apply/2,3` nor a row of the image's export table (`exports`, globals.py), so the call
    must return `0` with `error:undef`; a compiled entry there is red, and a builtin outside ADMITTED
    (`beamc_xret`, or `0` with another reason) is counted, not decided. Without the table, a raise
    whose reason is `undef` has only its class checked (`c26-packed-none-undecided`)."""
    c = e["callee"]
    m, f, n = key & 0xFFFF, (key >> 16) & 0xFFFF, (key >> 32) & 0xFFFF
    if atoms is None or "undef" not in atoms or exc_error is None:
        stats[(c, "c26-undecided")] += 1
        return
    undef = (atoms.index("undef") << 6) | 0x0B
    is_undef = rax == 0 and cls == exc_error and reason == undef
    if n >= 256:
        stats[(c, "c26-packed-undef-xmax")] += 1
        if not is_undef:
            fail("C26 applyMfaPacked undef past xMax", "arity %d: returned %#x, class %#x, reason %#x" % (n, rax, cls, reason))
        return
    if m >= len(atoms) or f >= len(atoms):
        stats[(c, "c26-undecided")] += 1
        return
    stats[(c, "c26-packed")] += 1
    mfa = "%s:%s/%d" % (atoms[m], atoms[f], n)
    global _ADMITTED
    if _ADMITTED is None:
        _ADMITTED = admitted_builtins()
    if mfa in _ADMITTED or mfa in ("erlang:apply/2", "erlang:apply/3"):
        return
    if is_runtime_bif(mfa):
        # a builtin outside ADMITTED, any answer (e.g. erlang:call_on_load_function/1 returning
        # the -on_load function's entry): not the row's (R-RT-BIF-GATE), counted
        stats[(c, "c26-packed-nonadmitted-builtin-row-not-covered")] += 1
        return
    rs = ((e.get("post") or {}).get("rax_sym") or "").split(" in section")[0]
    if exports is None:
        if rax == 0 and reason == undef:
            stats[(c, "c26-packed-none-undecided")] += 1
            if cls != exc_error:
                fail("C26 applyMfaPacked undef class", "class %#x, error is %#x" % (cls, exc_error))
        return
    if (m, f, n) in exports:
        if rax == 0 and reason == undef:
            # a row answered undef: an -on_load module not loaded yet (outside the certified scope)
            stats[(c, "c26-packed-listed-undef")] += 1
        elif rs == "beamx.error_5fhandler.undefined_5ffunction" and mfa != "error_handler:undefined_function/3":
            # the same module, with an error handler: C25's `c25-undefined-function`, outside the scope too
            stats[(c, "c26-packed-undefined-function")] += 1
        else:
            # `exportOf = some entry`: the export's own x-entry. Its arguments are C25's, past x15 only
            stats[(c, "c26-packed-export-entry")] += 1
            stats[(c, "c26-packed-export-args-undecided")] += n <= 16
            if not (is_xentry(rs, atoms[m], atoms[f], n) or unnamed_entry(rs, (m, f, n), exports)):
                fail("C26 applyMfaPacked export entry", "%s returned %s" % (mfa, rs or hex(rax)))
            entry_addr_check(c, "c26-packed", "C26 applyMfaPacked", (m, f, n), rax, exports, stats, fail)
        return
    if is_undef:
        stats[(c, "c26-packed-none-undef")] += 1
    elif rax == 0 and reason == undef:
        fail("C26 applyMfaPacked undef class", "%s: class %#x, error is %#x" % (mfa, cls, exc_error))
    else:
        # neither a builtin (every index above) nor an export: only error:undef is the runtime's answer
        fail("C26 applyMfaPacked exportOf none", "%s has no export row and is no builtin, returned %s, reason %#x (not 0 with error:undef)"
             % (mfa, rs or hex(rax), reason))

def entry_check(e, sem, word, stats, fail, dbif, admitted, atoms, certified):
    """C35 (`RowSem.bifDirect.1` / `.3`, `resolveMfa.2`): what compiled code hands the two builtin thunks.
    `word` is the call's key or packed MFA. On any image a direct key's id is a row of direct_bif.rs and its
    module atom is that row's module. On a certified image (`--certified-image`) the row's function name is an
    atom of the image, too (`prog.bifOfKey`), the builtin is admitted (`F0Builtin`), and no `erlang:apply/2,3`
    reaches the resolver; other images hold none of these three, so there they are only counted. Without the
    atom table a call is undecided."""
    c = e["callee"]
    if sem == "bifDirect":
        # the whole register, as `directBifKeyOf` reads it: a high bit set is an id past the table
        mfa, mod = dbif.get(word >> 20), word & 0xFFFFF
        if mfa is None:
            fail("C35 GATE direct key", "id %d is no row of direct_bif.rs" % (word >> 20))
            return
        if not atoms:
            stats[(c, "c35-undecided")] += 1
            return
        if mod >= len(atoms) or atoms[mod] != mfa.split(":")[0]:
            fail("C35 GATE direct key", "%s with the module atom %s" % (mfa, atoms[mod] if mod < len(atoms) else mod))
        # the runtime goes by the id; the model and the certified checker (segprod.rs direct_bif_fun) want the name's atom, too
        why = "not admitted" if mfa not in admitted else "its function's name is no atom of the image"
        bad = mfa not in admitted or mfa.split(":", 1)[1].rsplit("/", 1)[0] not in atoms
    else:
        m, f, n = word & 0xFFFF, (word >> 16) & 0xFFFF, (word >> 32) & 0xFFFF
        if not atoms or m >= len(atoms) or f >= len(atoms):
            stats[(c, "c35-undecided")] += 1
            return
        mfa = "%s:%s/%d" % (atoms[m], atoms[f], n)
        why, bad = "at the resolver", mfa in ("erlang:apply/2", "erlang:apply/3")
    stats[(c, "c35")] += 1
    if bad and certified:
        fail("C35 GATE certified call", "%s: %s" % (mfa, why))
    stats[(c, "c35-outside")] += bad

MQ_NIL, NON_VALUE = 0xFFFFFFFF, 0x13
C34_FIRST = {}  # case -> the first event that shows it

def mq_abs(q):
    """A recorded `MsgQueue` as `MailboxW` sees it, or why it is not well formed: per lane the
    messages in order, `unseen` the number of them from the lane's cursor on (the messages
    `MailboxW.peek` still considers; markers are no messages), `peeked` the lane and node of the
    peeked message, `end` whether the last look found none (`Peeked::End`)."""
    out = {"unseen": {}, "peeked": None, "markers": {}, "end": q["peeked"] == 3}
    for lane, cur in (("prio", q["cur_prio"]), ("ord", q["cur_ord"])):
        idx = [n[0] for n in q[lane]]
        if cur != MQ_NIL and cur not in idx:
            return "the %s cursor %d is no node of its lane" % (lane, cur)
        at = idx.index(cur) if cur != MQ_NIL else len(idx)
        out[lane] = [n for n in q[lane] if n[1] != NON_VALUE]
        # each receive marker with the number of messages before it (`ReceiveMarker.after`)
        out["markers"][lane] = [(n[0], sum(1 for m in q[lane][:i] if m[1] != NON_VALUE))
                                for i, n in enumerate(q[lane]) if n[1] == NON_VALUE]
        out["unseen"][lane] = sum(1 for n in q[lane][at:] if n[1] != NON_VALUE)
        if q["peeked"] == {"prio": 2, "ord": 1}[lane]:
            if at == len(idx) or q[lane][at][1] == NON_VALUE:
                return "the peeked %s node is no message" % lane
            if q["peeked_next"] != (idx + [MQ_NIL])[at + 1]:
                return "peeked_next %d is not the peeked node's successor" % q["peeked_next"]
            out["peeked"] = (lane, cur)
    if q["peeked"] not in (0, 1, 2, 3):
        return "peeked lane %d" % q["peeked"]
    if q["prio_len"] != len(out["prio"]) or q["len"] != len(out["prio"]) + len(out["ord"]):
        return "lengths %d, %d for %d priority and %d ordinary messages" % (q["len"], q["prio_len"], len(out["prio"]), len(out["ord"]))
    return out

def mq_next(a):
    """`MailboxW.peek`: the first unseen message, the priority lane first, as (lane, node); or None."""
    for lane in ("prio", "ord"):
        if a["unseen"][lane]:
            return lane, a[lane][-a["unseen"][lane]]
    return None

def recv_check(e, stats, fail, infinity=None):
    """C34 (`RowSem.recvPeek`, `recvNext`, `recvRemove`, `recvWait`; U-RT-CALLS): the message queue
    before a receive call, moved by the operation, is the queue after it, and the call returns what
    the operation says. A message is its node and its term (a collection during a wait may move the
    word: the term is compared then). Messages may arrive in `RecvPeek` and `RecvWait`: they are the
    nodes after the old ones in each lane, unseen, and move nothing else. No call moves a receive
    marker among the messages, nor the pending exit but as said below.

      RecvPeek    arrivals, then the first unseen message, the priority lane first: it is peeked and
                  returned; none: nothing peeked, the end reached, THE_NON_VALUE;
      RecvNext    the peeked message is seen, nothing peeked; returns 0;
      RecvRemove  the peeked message leaves the queue and is returned; every message unseen (nothing
                  peeked: THE_NON_VALUE, the queue as it was);
      RecvWait    (timeout) arrivals; 0 (a message came): the timeout is not 0, and either the last
                  look found none and a message is unseen, or there was no such look and one arrived
                  after the call was suspended; the queue otherwise as it was, the end forgotten;
                  1 (timed out): the timeout is finite, and it is 0, or the last look found none, or
                  there was no such look and the call was suspended; every message unseen, nothing
                  peeked. So a timeout of 0, and a time that is over, ends the wait whatever has
                  arrived, as in OTP.

    The word is the thunk's: `recv_wait_impl` answers 0 where `recv_wait_body` answers 1, and 1 where
    it answers 0. This is what beamrt does and what `RowSem` says. The cases counted under `c34-row:` are
    those `RowSem` had no step for before #1947; `C34_NEED` keeps them reached."""
    c = e["callee"]
    qa, qb = e["pre"].get("mq"), e["post"].get("mq")
    if qa is None or qb is None:
        stats[(c, "c34-undecided")] += 1
        return
    # PendingExit's tag byte (`NO_PENDING_EXIT` = 0)
    xa, xb = e["pre"].get("pe"), e["post"].get("pe")
    if not xa or not xb:
        stats[(c, "c34-undecided")] += 1
        return
    xa, xb = xa[:2] != "00", xb[:2] != "00"
    a, b = mq_abs(qa), mq_abs(qb)
    if isinstance(a, str) or isinstance(b, str):
        fail("C34 GATE queue well formed", "%s: %s" % (("at the entry", a) if isinstance(a, str) else ("at the return", b)))
        return
    stats[(c, "c34")] += 1
    ret = e["post"]["regs"]["rax"]

    stats[(c, "c34-with-markers")] += any(a["markers"].values())

    def note(case):
        stats[(c, "c34-row:" + case)] += 1
        C34_FIRST.setdefault(case, e["id"])

    def same(x, y):
        # the same message: its node, and its word or (moved by a collection) its term
        if x[0] != y[0]:
            return False
        if x[1] != y[1] and c == "rt.RecvWait" and x[2] is not None and x[2] == y[2]:
            stats[(c, "c34-moved" + ("-weak" if "~" in x[2] else ""))] += 1
            return True
        return x[1] == y[1]

    want = {"prio": list(a["prio"]), "ord": list(a["ord"]), "unseen": dict(a["unseen"]), "peeked": a["peeked"],
            "markers": dict(a["markers"]), "end": a["end"]}
    arrived = {"prio": 0, "ord": 0}
    if c in ("rt.RecvPeek", "rt.RecvWait"):
        for lane in arrived:
            new = b[lane][len(a[lane]):]
            arrived[lane] = len(new)
            want[lane] += new
            want["unseen"][lane] += len(new)
        stats[(c, "c34-arrived-prio")] += arrived["prio"]
        stats[(c, "c34-arrived-ord")] += arrived["ord"]
    new = sum(arrived.values())
    first = mq_next(want)

    def reset():
        want["unseen"] = {lane: len(want[lane]) for lane in arrived}
        want["peeked"], want["end"] = None, False

    if arrived["prio"] and ret != 1 and a["unseen"]["prio"] < len(a["prio"]):
        note("a priority message arrives, an older one is seen")
    if c == "rt.RecvPeek":
        want["peeked"], want["end"] = first and (first[0], first[1][0]), not first
        wret = first[1][1] if first else NON_VALUE
        stats[(c, "c34-peek-" + (first[0] if first else "none"))] += 1
    elif c == "rt.RecvNext":
        wret = 0
        if a["peeked"]:
            want["unseen"][a["peeked"][0]] -= 1
            want["peeked"] = None
        else:
            stats[(c, "c34-next-nothing-peeked")] += 1
    elif c == "rt.RecvRemove":
        if a["peeked"]:
            lane, node = a["peeked"]
            wret = next(m[1] for m in a[lane] if m[0] == node)
            stats[(c, "c34-remove-" + ("middle" if a[lane][0][0] != node else "first"))] += 1
            i = [m[0] for m in want[lane]].index(node)
            want["markers"][lane] = [(k, n - (n > i)) for k, n in want["markers"][lane]]
            want[lane] = [m for m in want[lane] if m[0] != node]
            reset()
        else:
            wret = NON_VALUE
            stats[(c, "c34-remove-nothing-peeked")] += 1
    else:
        timeout = e["pre"]["regs"]["rsi"]
        finite = timeout & 0xF == 0xF and timeout >> 63 == 0
        zero = finite and timeout >> 4 == 0
        if infinity is None and timeout & 0x3F == 0x0B:
            # an atom, and the run gives no atom table (`--atoms`) to name it
            stats[(c, "c34-undecided")] += 1
            stats[(c, "c34")] -= 1
            return
        if not finite and timeout != NON_VALUE and timeout != infinity:
            fail("C34 GATE RecvWait timeout", "timeout word %#x is no timeout" % timeout)
        wret = ret
        blocked = any(p[1] == RW_BLOCK for p in (e["post"].get("rw") or {}).get("polls") or [])
        stats[(c, "c34-wait-%s" % (("returned-%d" % ret) if ret in (0, 1) else "other"))] += 1
        if ret == 0:
            if zero or not (first if a["end"] else new and blocked):
                fail("C34 GATE RecvWait returned 0", "timeout 0: %s, after a look that found none: %s, unseen: %s, arrived: %d, suspended: %s"
                     % (zero, a["end"], bool(first), new, blocked))
            want["end"] = False
        elif ret == 1:
            if not finite or not (zero or a["end"] or blocked):
                fail("C34 GATE RecvWait timed out", "finite %s, after a look that found none: %s, suspended: %s"
                     % (finite, a["end"], blocked))
            reset()
        else:
            fail("C34 GATE RecvWait result", "returned %#x" % ret)
        if timeout == NON_VALUE:
            note("no `after`, the timeout word is no term")
        if zero and new:
            stats[(c, "c34-wait-0-arrival")] += 1
        if not a["end"] and mq_next(a):
            note("no clauses, a message is queued")
        if not a["end"] and ret == 0:
            note("no clauses, a message came")
        if ret == 1 and new:
            note("timed out, messages arrived in the wait")
        if ret == 0 and not blocked and not mq_next(a):
            note("a message is there at once, no yield")
    for lane in arrived:
        if len(want[lane]) != len(b[lane]) or not all(same(x, y) for x, y in zip(want[lane], b[lane])):
            fail("C34 GATE %s queue" % c[3:], "%s lane %s, expected %s" % (lane, [m[:2] for m in b[lane]], [m[:2] for m in want[lane]]))
        if b["markers"][lane] != want["markers"][lane]:
            fail("C34 GATE %s markers" % c[3:], "%s lane markers %s, expected %s" % (lane, b["markers"][lane], want["markers"][lane]))
        if b["unseen"][lane] != want["unseen"][lane]:
            fail("C34 GATE %s cursor" % c[3:], "%d unseen %s messages, expected %d" % (b["unseen"][lane], lane, want["unseen"][lane]))
    if b["end"] != want["end"]:
        fail("C34 GATE %s end" % c[3:], "the end reached: %s, expected %s" % (b["end"], want["end"]))
    if b["peeked"] != want["peeked"]:
        fail("C34 GATE %s peeked" % c[3:], "peeked %s, expected %s" % (b["peeked"], want["peeked"]))
    # the pending exit: `RecvNext` and `RecvRemove` keep it, `RecvWait` returns with none; a fetch in
    # `RecvPeek` may set it, and then the call returns only with a message
    if (c == "rt.RecvWait" and (xa or xb)) or (c != "rt.RecvPeek" and xa != xb) or \
            (c == "rt.RecvPeek" and ((xa and not xb) or (xb and not first))):
        fail("C34 GATE %s pending exit" % c[3:], "pending exit %s at the entry, %s at the return" % (xa, xb))
    if ret != wret:
        fail("C34 GATE %s result" % c[3:], "returned %#x, expected %#x" % (ret, wret))

# the cases sfrecv.erl reaches whatever the timing (`--recv-rows`); the two races are only counted
C34_NEED = [("rt.RecvPeek", "c34-peek-prio"), ("rt.RecvPeek", "c34-peek-ord"), ("rt.RecvPeek", "c34-peek-none"),
            ("rt.RecvPeek", "c34-with-markers"), ("rt.RecvRemove", "c34-with-markers"),
            ("rt.RecvNext", "c34"), ("rt.RecvRemove", "c34-remove-first"), ("rt.RecvRemove", "c34-remove-middle"),
            ("rt.RecvWait", "c34-wait-returned-0"), ("rt.RecvWait", "c34-wait-returned-1"),
            (None, "c34-row:a priority message arrives, an older one is seen"),  # in the peek or the wait
            ("rt.RecvWait", "c34-row:no `after`, the timeout word is no term"),
            ("rt.RecvWait", "c34-row:no clauses, a message is queued"),
            ("rt.RecvWait", "c34-row:no clauses, a message came"),
            ("rt.RecvWait", "c34-row:timed out, messages arrived in the wait")]

RW_BLOCK = (1 << 64) - 2

def recv_wait_check(e, stats, fail, arch):
    """B1 (RT-BLOCKING-THUNK, RowSem.recvWait's poll that waits on, with Resume.poll): a
    CallRt RecvWait is a run of polls (`recv_wait_impl`, probe.py RwPoll) inside the blocking_thunk!
    `beamrt_recv_wait`: every poll but the last answered BLOCK, and the process was switched out
    exactly once per such poll (Process.context_switches: one evYield per blocked poll),
    every poll ran with the first poll's argument (timeout: the call's arguments
    kept), every poll fetched the process's signals exactly once (`scheduler::fetch_signals`; the
    fetches of the slices between two polls are not the wait's and are not counted), the last
    answered 0 or 1 and that is the call's result; at the return to compiled code
    the stack pointer is the call's (+8, the return address popped), and the callee-saved
    registers (rows.json `arch.csrs`) and the ctx register are the call's (a CSR holding a heap
    pointer may have been relocated by a collection during the wait: counted, C21 compares it)."""
    rw = e["post"].get("rw")
    if rw is None:
        stats[(e["callee"], "b1-undecided")] += 1
        return
    polls = rw["polls"]
    # the scheduler's switches of the process during the call (Process.context_switches, rtstate):
    # the compact thunk suspends through its own path, so the probe reads the count, not a symbol
    r0, r1 = e["pre"].get("rt") or {}, e["post"].get("rt") or {}
    if r0.get("context_switches") is None or r1.get("context_switches") is None:
        stats[(e["callee"], "b1-undecided")] += 1
        return
    sw = r1["context_switches"] - r0["context_switches"]
    stats[(e["callee"], "b1-checked")] += 1
    stats[(e["callee"], "b1-polls")] += len(polls)
    if not polls or any(p[1] is None for p in polls):
        fail("B1 polls", "%d polls, results %r" % (len(polls), [p[1] for p in polls])); return
    blocked = sum(1 for p in polls if p[1] == RW_BLOCK)
    if blocked:
        stats[(e["callee"], "b1-blocked-calls")] += 1
    stats[(e["callee"], "b1-blocked-polls")] += blocked
    if any(p[1] != RW_BLOCK for p in polls[:-1]) or polls[-1][1] not in (0, 1):
        fail("B1 poll results", "results %r: BLOCK before the last, 0 / 1 last" % [p[1] for p in polls])
    if sw != blocked:
        fail("B1 evYield per blocked poll", "%d blocked polls, %d ctx switches" % (blocked, sw))
    if any(p[0] != polls[0][0] for p in polls):
        fail("B1 poll arguments kept", "polls ran with %r" % [p[0] for p in polls])
    counted = [p[2] for p in polls if p[2] is not None]
    stats[(e["callee"], "b1-fetch-polls")] += len(counted)
    stats[(e["callee"], "b1-fetch-undecided")] += len(polls) - len(counted)
    if any(n != 1 for n in counted):
        fail("B1 one fetch per poll", "%r fetch_signals in the polls" % counted)
    a, b = e["pre"]["regs"], e["post"]["regs"]
    if b["rax"] != polls[-1][1]:
        fail("B1 result", "returned %#x, last poll answered %#x" % (b["rax"], polls[-1][1]))
    if b["rsp"] != a["rsp"] + 8:
        fail("B1 return SP", "rsp %#x at the call, %#x at the return" % (a["rsp"], b["rsp"]))
    names = {3: "rbx", 5: "rbp", 12: "r12", 15: "r15"}
    collected = r0.get("gc_count") != r1.get("gc_count")
    for r in list(arch["csrs"]) + [15]:
        n = names.get(r)
        if n and a[n] != b[n]:
            if r != 15 and collected and a[n] & 3 in (1, 2) and b[n] & 3 == a[n] & 3:
                # a CSR root (StackMap PhysReg) a collection during the wait relocated: the same
                # term at its new address is C21's check (CSR roots held in their register)
                stats[(e["callee"], "b1-csr-relocated")] += 1
            else:
                fail("B1 callee-saved / ctx kept", "%s %#x -> %#x" % (n, a[n], b[n]))

def repr_note(e, allows, stats, fails, reprk):
    # ROW-REPR (closed ROW-REPR-BIFDIRECT-APPLY; hv_probe probe:C16 / C17): the fun rows' terms are FullRepr: a
    # makeFun result's captures, an applyFun fun's captures and its arguments x0..x(arity-1)
    # (probe.py `fun_cell` caps_dec, `args_of`), judged by `allows` (main's fr_allows, None without
    # rows.json's FullRepr) as C9's results; terms the probe did not write down are not decided
    c = e["callee"]
    if e["post"] is None or c not in ("rt.MakeFun", "rt.ApplyFun"):
        return
    pre = "c16" if c == "rt.MakeFun" else "c17"
    def judge(tag, decs):
        for d in [None] if decs is None or allows is None else decs:
            if d is None or d.get("truncated"):
                stats[(c, "%s-%s-undecided" % (pre, tag))] += 1
                continue
            bad = [k for k in d["kinds"] if not allows(k[0], k[1], d["kinds"])]
            stats[(c, "%s-%s-%s" % (pre, tag, "no-repr" if bad else "repr"))] += 1
            if bad:
                # red, not only counted: hv_probe judges RowSem.makeFun.3 / applyFun.4 by
                # C16 / C17 since ROW-REPR-BIFDIRECT-APPLY closed (Fable P2, #2087)
                fails[(c, "%s %s FullRepr" % (pre.upper(), tag))].append(
                    (e["id"], e.get("site", ""), "%s without a FullRepr: %s" % (tag, ", ".join(sorted({k[0] for k in bad})))))
            for k in bad:
                reprk[(c, tag, k[0])] += 1
    if c == "rt.MakeFun":
        f = (e["post"].get("fun_out") or {}).get("fun") or {}
        if f.get("kind") == "fun":
            judge("caps", f.get("caps_dec"))
    else:
        fi = e["pre"].get("fun_in") or {}
        f = fi.get("fun") or {}
        if f.get("kind") == "fun":
            judge("caps", f.get("caps_dec"))
        judge("args", fi.get("args_dec"))


def fun_check(e, stats, fail, atoms, fun_ids, exc_error=None, funtab=None, exports=None):
    """C16 `RowSem.makeFun` / C17 `RowSem.applyFun` (#1631, U-RT-FUN-ROWS), against the words the
    probe read at the call and at its return (`fun_in` / `fun_out`, probe.py `fun_cell`)."""
    c = e["callee"]
    fi, fo = e["pre"].get("fun_in"), e["post"].get("fun_out")
    if fi is None or fo is None:
        stats[(c, "fun-undecided")] += 1
        return
    def atom_is(v, name):
        return (v is not None and v[0] == "atom" and atoms is not None and v[1] < len(atoms)
                and atoms[v[1]] == name)
    def apart(a, n, regs):
        return all(a + n <= lo or hi <= a for (lo, hi) in regs.values())
    if "stack" not in fo["regions"] or "young" not in fo["regions"]:
        stats[(c, "fun-regions-incomplete")] += 1
    def descriptor_apart(fe, cl):
        """`OffSeparated` on the descriptor's 40 bytes, words of `proc.off` no list of heap blocks has
        (C20 / C30 read those): apart from young / old / stack / ctx, and from the constant area
        (`lit`, probe.py `lit_ranges`; a run without PROBE_LITAREAS has none)."""
        if not apart(fe["addr"], 40, fo["regions"]):
            fail(cl + " OffSeparated", "FunEntry %#x meets %r" % (fe["addr"], fo["regions"]))
        if fo.get("lit"):
            stats[(c, cl.lower() + "-lit-apart")] += 1
            if not apart(fe["addr"], 40, fo["lit"]):
                fail(cl + " OffSeparated constant area", "FunEntry %#x meets %r" % (fe["addr"], fo["lit"]))
    def resolve_fun(fi, fun, arity, tag, label):
        """What the resolver answers for `fun` called with the arguments `fi["x"]` (`RowSem.applyFun`'s cases)."""
        k = fun.get("kind")
        if k == "export":
            def raised_with(name):
                return (fo["rax"] == 0 and exc_error is not None and fo["excClass"] == exc_error
                        and atom_is(fo["excReason"], name))
            def do_unwrap():
                unwrap_check(c, dict(fi, a1=fun["m"], a2=fun["f"]), fo, stats, fail, raised_with, resolve_fun,
                             lambda fi_, fun_, ar_, tag_, lbl_: export_check(c, fi_, fo, fun_, ar_, stats, fail, atoms, atom_is, exc_error, tag=tag_, label=lbl_, exports=exports))
            export_check(c, fi, fo, fun, arity, stats, fail, atoms, atom_is, exc_error, tag, label, exports, unwrap=do_unwrap if c == "rt.ApplyFun" else None)
            return
        if k == "fun" and not (fun.get("entry") and fun["entry"]["code"] != 0):
            # an HDR_FUN without a FullRepr (descriptor unreadable, or `code = 0`: a remote descriptor
            # the ETF decoder interned): the row has no behaviour for it. Counted, and red: hv_probe
            # judges RowSem.applyFun.1 probe:C17 since ROW-REPR-BIFDIRECT-APPLY closed (Fable P2, #2087)
            stats[(c, tag + "-fun-no-repr-row-not-covered")] += 1
            fail(label + " fun FullRepr", "%s: an HDR_FUN without a FullRepr (descriptor unreadable or code 0)" % e.get("site", ""))
            return
        def raised_error():
            return exc_error is not None and fo["excClass"] == exc_error
        if k == "fun":
            fe, caps = fun["entry"], fun["caps"]
            if fe["arity"] == arity:
                if arity + len(caps) > 256:
                    # `resolve_local_fun` (exports.rs:1810-1813): more than CTX_X_MAX_ARGS arguments
                    # and captures raise `system_limit`, `0` returned
                    stats[(c, tag + "-system-limit")] += 1
                    r = fo["excReason"]
                    if not (fo["rax"] == 0 and raised_error() and atom_is(r, "system_limit")):
                        fail(label + " system_limit", "%d arguments + %d captures: returned %#x, reason %r"
                             % (arity, len(caps), fo["rax"], r))
                    return
                if caps and arity + len(caps) > 16:
                    # captures written past x15 into `x_extra`: the row writes the buffer (`bufWrites`,
                    # `AbiRow.TouchesBuf`, under `XExtraSep`); compared like the rest
                    stats[(c, tag + "-xextra-write")] += 1
                elif arity + len(caps) > 16:
                    stats[(c, tag + "-xextra")] += 1
                stats[(c, tag + "-local")] += 1
                index_check(c, fe, stats, fail, funtab, label.split()[0] + " funIndexAt image")
                if fo["rax"] != fe["code"]:
                    fail(label + " entry", "returned %#x, closure code %#x" % (fo["rax"], fe["code"]))
                if any(v is None for v in fi["x"][:arity] + fo["x"][:arity + len(caps)] + caps):
                    stats[(c, "fun-undecided")] += 1
                elif fo["x"][:arity + len(caps)] != fi["x"][:arity] + caps:
                    fail(label + " x registers", "after %r, expected args %r ++ captures %r" % (fo["x"][:arity + len(caps)], fi["x"][:arity], caps))
                if fo["heap_top"] != fi["heap_top"] or fo["gc"] != fi["gc"]:
                    fail(label + " allocates", "heap top %#x -> %#x, collections %d -> %d" % (fi["heap_top"], fo["heap_top"], fi["gc"], fo["gc"]))
                descriptor_apart(fe, label.split()[0])
                return
            stats[(c, tag + "-badarity")] += 1
            r = fo["excReason"]
            ok = (fo["rax"] == 0 and r is not None and r[0] == "tuple" and len(r[1]) == 2 and atom_is(r[1][0], "badarity")
                  and r[1][1][0] == "tuple" and len(r[1][1][1]) == 2)
            if ok:
                lst, args = r[1][1][1][1], []
                while lst and lst[0] == "cons":
                    args.append(lst[1]); lst = lst[2]
                ok = lst == ["nil"] and (None in fi["x"][:arity] or args == fi["x"][:arity])
                rf = fo.get("reason_fun") or {}
                # the Fun in the reason is the applied closure: same descriptor, same captures
                ok = ok and rf.get("kind") == "fun" and rf.get("entry") is not None and \
                    rf["entry"]["addr"] == fe["addr"] and rf["caps"] == caps
            if not ok:
                fail(label + " badarity", "rax %#x, reason %r" % (fo["rax"], r))
            if not raised_error():
                fail(label + " badarity class", "exc_class %r, error is %r" % (fo["excClass"], exc_error))
            return
        stats[(c, tag + "-badfun")] += 1
        r = fo["excReason"]
        if not (fo["rax"] == 0 and r is not None and r[0] == "tuple" and len(r[1]) == 2 and atom_is(r[1][0], "badfun")
                and (fi["fun_value"] is None or r[1][1] == fi["fun_value"])):
            fail(label + " badfun", "rax %#x, reason %r, fun %r" % (fo["rax"], r, fi["fun_value"]))
        if not raised_error():
            fail(label + " badfun class", "exc_class %r, error is %r" % (fo["excClass"], exc_error))
    if c == "rt.ApplyMfa":
        applymfa_terms_check(c, fi, fo, stats, fail, atoms, atom_is, exc_error, exports, resolve_fun)
        return
    if c == "rt.MakeFun":
        xentry, arity, nfree = fi["a1"], fi["a2"], fi["a3"]
        f = fo.get("fun") or {}
        stats[(c, "c16-checked")] += 1
        if f.get("kind") != "fun":
            fail("C16 makeFun result", "result %#x is a %s, not a fun cell" % (fo["rax"], f.get("kind"))); return
        if f["cell"] % 8:
            fail("C16 makeFun cell", "cell at %#x, not on a word" % f["cell"])
        if f["header_arity"] != 1 + nfree:
            fail("C16 makeFun cell", "header arity %d, nfree %d" % (f["header_arity"], nfree))
        fe = f.get("entry")
        if fe is None:
            fail("C16 makeFun FunEntry", "descriptor unreadable"); return
        if fe["code"] != xentry or fe["code"] == 0:
            fail("C16 makeFun FunEntry", "code %#x, x-entry argument %#x" % (fe["code"], xentry))
        if fe["arity"] != arity or fe["num_free"] != nfree:
            fail("C16 makeFun FunEntry", "arity %d / num_free %d, arguments %d / %d" % (fe["arity"], fe["num_free"], arity, nfree))
        # `prog.modAtom f`: the descriptor's module word is the atom of the module the x-entry
        # belongs to (named by the executable's symbol for it; an image without one: by the line
        # table's row for the function its code jumps to, funtab-extract.py's `module`)
        sm = sym_module(fe.get("code_sym"))
        row = funtab["rows"].get((fe["code"] - funtab["code_start"], fe["num_free"])) if funtab else None
        if sm is None and row and row[4] is not None:
            stats[(c, "c16-module-line-table")] += 1
            if fe["module"] != (row[4] << 6) | 0x0B:
                fail("C16 makeFun module", "descriptor module %#x, x-entry in the module of atom %d" % (fe["module"], row[4]))
        elif sm is None or atoms is None or fe["module"] & 0x3F != 0x0B or (fe["module"] >> 6) >= len(atoms):
            stats[(c, "c16-module-undecided")] += 1
        elif atoms[fe["module"] >> 6] != sm:
            fail("C16 makeFun module", "descriptor module %r, x-entry in module %r" % (atoms[fe["module"] >> 6], sm))
        if sm is not None and row and row[4] is not None and atoms is not None:
            # both readings of the image: they have to agree
            stats[(c, "c16-module-both")] += 1
            if row[4] >= len(atoms) or atoms[row[4]] != sm:
                fail("C16 makeFun module line table", "x-entry in module %r by its symbol, of atom %d by the line table" % (sm, row[4]))
        prev = fun_ids.setdefault(xentry, (fe["module"], fe["index"], fe["addr"]))
        if prev[:2] != (fe["module"], fe["index"]):
            fail("C16 funIndexAt", "x-entry %#x: module/index %r then %r" % (xentry, prev[:2], (fe["module"], fe["index"])))
        index_check(c, fe, stats, fail, funtab, "C16 funIndexAt image")
        if nfree > 256:
            # `make_fun_impl` clamps nfree to CTX_X_MAX_ARGS (exports.rs:1913) and returns: the
            # row has no behaviour past it (erlc emits no such lambda)
            stats[(c, "c16-caps-beyond-max-args")] += 1
        elif any(v is None for v in fi["x"]) or any(v is None for v in f["caps"]):
            stats[(c, "fun-undecided")] += 1
        elif f["caps"] != fi["x"][:nfree]:
            fail("C16 makeFun captures", "captures %r, x0..x%d at the call %r" % (f["caps"], nfree - 1, fi["x"][:nfree]))
        descriptor_apart(fe, "C16")
        return
    # C17 applyFun
    arity = fi["a2"]
    fun = fi.get("fun") or {}
    stats[(c, "c17-checked")] += 1
    if arity > 256:
        # past CTX_X_MAX_ARGS the row has no behaviour, and no compiled call has that many arguments
        fail("C17 applyFun arity past xMax", "%d arguments" % arity)
        return
    resolve_fun(fi, fun, arity, "c17", "C17 applyFun")

def c28_check(e, stats, add_fail):
    """C28 (R-RT-NC-VIEW, `RowSat`'s non-collecting branch, `HeapView.Le`; closes `TCB_UNTESTED`
    `U-RT-NC-VIEW`): across a call of a row that does not collect (rows.json `collects` false, and
    the checker's non-collecting barriers, nc_rows.py) every word the heap view reads before the
    call reads the same after it, and every binary keeps its published bytes. Before the call the
    view is the young words [young start, heap register) and `proc.off` as the runtime lists it
    (gc.rs apart assertion): the old block up to `old_top`, the chunks of `frags`, `overflow`,
    `survivors`, every queued message's fragment and the persistent_term slabs the process may have
    borrowed from, also those replaced or erased since (probe.py `pterm_tails`); the binaries are the refc binaries of
    `heap.mso`, `heap.old_mso` and every chunk's MSO, each to its published length
    `RcBinary.used` (probe.py `nc_view`). After it: the young start is the same and the heap
    register not lower (else young words leave the view), the old block starts at the same
    address with `old_top` not lower, every fragment chunk is still in the view (in any chain: a
    message may be attached) with at least as many used words, every binary is still listed with
    `used` not lower, and every pre range and binary prefix hashes as before; every refc cell's
    byte size is at most its binary's `used`. A collection of this process inside the call is red
    too. Chunks, messages and binaries that appear during the call are growth, not red. Memory the
    probe could not read, before or after, is undecided, not passed (run.sh fails on it)."""
    a, b = (e.get("pre") or {}).get("c28"), (e.get("post") or {}).get("c28")
    rh = (e.get("post") or {}).get("c28_rehash")
    c = e["callee"]
    if a is None or b is None or rh is None or any(r[3] is None for r in a["ranges"] + b["ranges"]) \
            or any(x[3] is None for x in a["bins"] + b["bins"]) or None in rh["ranges"] or None in rh["bins"]:
        stats[(c, "c28-undecided")] += 1
        return
    stats[(c, "c28")] += 1
    stats[(c, "c28-words")] += sum(r[2] for r in a["ranges"]) // 8
    stats[(c, "c28-bins")] += len(a["bins"])
    stats[(c, "c28-bin-bytes")] += sum(x[2] for x in a["bins"])
    for k, kind in (("c28-msg-chunks", "message"), ("c28-pterm", "pterm"), ("c28-pterm-retired", "pterm-retired")):
        stats[(c, k)] += sum(1 for r in a["ranges"] if r[0] == kind)
    for k, n in (a.get("mso_src") or {}).items():
        stats[(c, "c28-mso-" + k)] += n
    if b["hp"] != a["hp"]:
        stats[(c, "c28-hp-moved")] += 1
    fail = lambda msg: add_fail("C28 GATE nc-view", msg)
    if e["post"].get("c28_gc", 0) > e["pre"].get("c28_gc", 0):
        fail("a collection of this process ran inside a non-collecting row")
    if b["young_lo"] != a["young_lo"]:
        fail("young start %#x -> %#x" % (a["young_lo"], b["young_lo"]))
    if b["hp"] < a["hp"]:
        fail("heap register lowered %#x -> %#x" % (a["hp"], b["hp"]))
    kind = lambda r: r[0] if r[0] in ("young", "old") else "frag"
    post_r = {(kind(r), r[1]): r[2] for r in b["ranges"]}
    for r, h in zip(a["ranges"], rh["ranges"]):
        if kind(r) != "young" and post_r.get((kind(r), r[1]), -1) < r[2]:
            fail("%s range [%#x, +%d) left the view (after: %r)" % (r[0], r[1], r[2], post_r.get((kind(r), r[1]))))
        if h != r[3]:
            fail("%s words [%#x, +%d) changed" % (r[0], r[1], r[2]))
    post_b = {x[0]: x[2] for x in b["bins"]}
    for x, h in zip(a["bins"], rh["bins"]):
        if post_b.get(x[0], -1) < x[2]:
            fail("binary %#x: published %d bytes, after %r" % (x[0], x[2], post_b.get(x[0])))
        if h != x[3]:
            fail("binary %#x: published %d bytes changed" % (x[0], x[2]))
    used = {x[0]: x[2] for x in a["bins"]}
    for cell, rc, size in a.get("cells", []):
        if size > used.get(rc, -1):
            fail("refc cell %#x: byte size %d past its binary %#x's used %r" % (cell, size, rc, used.get(rc)))

# C29 (U-RT-BIFCMP, `RowSem.termCmp`): the four `ProcessCtx` fields `cmp_on_os` (the slow path of
# `beamrt_bif_cmp_thunk`, asm_ctx.rs) stores; the fast path stores none
C29_CTX = ("savedPc", "savedSp", "heapTop", "redsLeft")

def c29_check(e, names, off, stats, fail):
    """C29 (U-RT-BIFCMP, BIFCMP-ROW-TRUSTED (d)): at the return of `beamrt_bif_cmp_thunk(ctx, a, b,
    exact)` (`RowSem.termCmp`), with the operands read as values at the call (cmpval.py):
    - exact = 0: the result word is canonical (-1, 0 or 1, `cmp_impl`'s `Ordering as i64`) and,
      where `compareTerm names a b` is decided (`names` the linked atom table), it is
      `termCmpCanon` of it (the clause's sign, zero and canonical conjuncts);
    - exact != 0: the word is 0 or 1 and, where `exactEq a b` is decided, 0 exactly when they are
      equal (`if va.exactEq vb then 0 else 1`);
    - two maps are counted by layout: `=:=` between them is decided, the order only where they are
      one value (`compareTerm` leaves it undefined otherwise);
    - the stack at and above the call's SP (the words from the return address up, PROBE_STACK
      bytes) reads the same after the call: no stack word of the caller is written;
    - every `ProcessCtx` word but the four the slow path stores (`C29_CTX`) is unchanged.
    The operands' FullRepr (`RowSem.termCmp.4`) is main's (`fr_allows`), the registers the row keeps
    (r13 / r14, the callee-saved ones, `ctx`) and the resume are C1-C4 on the row."""
    import cmpval
    c = e["pre"].get("bifcmp")
    if c is None:
        stats[(e["callee"], "c29-undecided(no operands)")] += 1
        return
    r = e["post"]["regs"]["rax"]
    # two maps of one layout and one size: what beamrt reads both of in full
    maps = [x for x in (c["a"], c["b"]) if x is not None and x[0] == "map"]
    lay = maps[0][2] if len(maps) == 2 and maps[0][2] == maps[1][2] and len(maps[0][1]) == len(maps[1][1]) else None
    if c["exact"] == 0:
        stats[(e["callee"], "c29-order")] += 1
        if r not in (0, 1, (1 << 64) - 1):
            fail("C29 GATE canonical", "order result %#x not -1/0/1" % r)
        o = cmpval.compare(c["a"], c["b"], names or [])
        if o is None:
            stats[(e["callee"], "c29-order-undecided")] += 1
        else:
            stats[(e["callee"], "c29-order-" + o)] += 1
            if lay:
                stats[(e["callee"], "c29-map-order-%s-%s" % (lay, o))] += 1
            if r != cmpval.canon(o):
                fail("C29 GATE compareTerm", "result %#x, compareTerm says %s (%#x)" % (r, o, cmpval.canon(o)))
    else:
        stats[(e["callee"], "c29-exact")] += 1
        if r not in (0, 1):
            fail("C29 GATE canonical", "exact result %#x not 0/1" % r)
        q = cmpval.exact_eq(c["a"], c["b"])
        if q is None:
            stats[(e["callee"], "c29-exact-undecided")] += 1
        else:
            stats[(e["callee"], "c29-exact-%s" % ("eq" if q else "ne"))] += 1
            if lay:
                stats[(e["callee"], "c29-map-exact-%s-%s" % (lay, "eq" if q else "ne"))] += 1
            if (r == 0) != q:
                fail("C29 GATE exactEq", "result %#x, exactEq says %s" % (r, q))
    sa, sb = e["pre"].get("stack"), e["post"].get("stack")
    if sa is None or sb is None or e["post"]["regs"]["rsp"] != e["pre"]["regs"]["rsp"] + 8:
        stats[(e["callee"], "c29-stack-undecided")] += 1
    else:
        a, b = bytes.fromhex(sa)[8:], bytes.fromhex(sb)
        n = min(len(a), len(b))
        if a[:n] != b[:n]:
            i = next(j for j in range(n) if a[j] != b[j]) // 8 * 8
            fail("C29 GATE stack kept", "word at SP+%d (from the return address on) changed %s -> %s"
                 % (i, a[i:i + 8].hex(), b[i:i + 8].hex()))
        stats[(e["callee"], "c29-stack-bytes")] += n
    ca, cb = e["pre"].get("ctx"), e["post"].get("ctx")
    if ca is None or cb is None:
        stats[(e["callee"], "c29-ctx-undecided")] += 1
        return
    wa, wb = words(ca), words(cb)
    # the slow path ran (`cmp_on_os` stored the return address into `saved_pc`): counted, so the
    # run shows both paths were measured
    spc = off["savedPc"] // 8
    stats[(e["callee"], "c29-slow" if wb[spc] == e["ra"] and wa[spc] != e["ra"] else "c29-fast-or-same-pc")] += 1
    keep = {off[f] // 8 for f in C29_CTX}
    name_at = {v // 8: k for k, v in off.items()}
    for i in range(min(len(wa), len(wb))):
        if i not in keep and wa[i] != wb[i]:
            fail("C29 GATE ctx kept", "%s %#x -> %#x" % (name_at.get(i, "off%d" % (8 * i)), wa[i], wb[i]))

def c24_check(callee, pre, post, stats, fail):
    """C24 (HEAP-ALIGN, R-RT-SEPARATED, `MachEv.HeapAlignKept`): a heap register 8-aligned at the
    call is 8-aligned at the return. Counts the returns where it moved and those entered misaligned
    (the clause says nothing there)."""
    if post != pre:
        stats[(callee, "C24 heap moved")] += 1
    stats[(callee, "c24")] += 1
    if pre % 8 != 0:
        stats[(callee, "C24 entered misaligned")] += 1
    elif post % 8 != 0:
        fail("C24 heap-align", "%#x -> %#x" % (pre, post))


# The clauses a `probe:` verdict of hv_probe.py cites, and B1 and C34: a failure of one is red in
# report mode too (`hv_probe.py --check` refuses a verdict that cites another clause). A class marked v2 is a change its row
# allows and the probe does not follow (C5: an x register of a collecting row), never red.
GATED = frozenset("A1 B1 C2 C4 C5 C6 C9 C11 C16 C17 C20 C22 C23 C24 C25 C26 C27 C28 C29 C30 C31 C33 C34 C35 C36 C37 F1".split())

# What a clause of GATED counts when it compared a call, and when it could not: on a run that is there to
# measure it (sfrows, `--entity-rows`) the first must not be 0 and the second must be. The others a verdict
# may cite say "not observed" themselves (SELF); C2 / C4 / C5 are counted by FRAME, C25's calls by xxrun.sh.
SELF = frozenset("A1 B1 C2 C4 C5 C25 C29 C30 C31 C33 C34 F1".split())
# the cases of `erlang:apply/2,3` at CallRt ApplyMfa (`unwrap_check`) that sfrows' unwrap_rows/1 calls, each at least once
UNWRAP_CASES = tuple("c26-uw-" + k for k in (
    "once", "nested", "badarg-mf", "badarg-improper", "system-limit-list", "undef-xmax", "export-entry", "export-addr", "export-xextra",
    "export-builtin", "export-builtin-raised", "none-undef", "export-badarity", "local", "xextra", "xextra-write", "badarity", "badfun"))
OBSERVED = {
    "C6": (("c6",), ()),
    "C9": (("c9-args", "c9-checked", "c9-send", "c9-place-pterm"), ("c9-args-undecided", "c9-undecided", "c9-send-undecided", "c9-place-undecided")),
    "C16": (("c16-checked", "c16-lit-apart"), ("c16-module-undecided", "c16-caps-undecided")),
    "C17": (("c17-checked", "c17-export-addr", "c17-lit-apart"), ("c17-export-addr-undecided", "c17-export-listed-undef", "fun-undecided", "fun-regions-incomplete", "c17-caps-undecided", "c17-args-undecided")),
    "C20": (("c20", "c20-off-pterm", "c20-off-pterm-retired"), ("c20-undecided",)),
    "C22": (("c22",), ("c22-undecided",)),
    "C23": (("c23",), ("c23-undecided",)),
    "C24": (("c24",), ()),
    "C26": (("c26-packed", "c26-checked", "c26-export-addr", *UNWRAP_CASES), ("c26-uw-undecided", "c26-uw-none-undecided", "c26-uw-export-addr-undecided", "c26-uw-export-listed-undef",
                                              "c26-uw-export-nonadmitted-builtin-row-not-covered", "c26-export-addr-undecided", "c26-packed-export-addr-undecided", "c26-undecided", "c26-packed-none-undecided", "c26-none-undecided",
                                              "c26-packed-export-args-undecided", "c26-export-listed-undef", "c26-packed-listed-undef")),
    "C27": (("c27",), ("c27-undecided",)),
    "C28": (("c28", "c28-pterm", "c28-pterm-retired", "c28-mso-pterm"), ("c28-undecided",)),
    "C35": (("c35",), ("c35-undecided",)),
    "C37": (("c37-get", "c37-reraise", "c37-collected", "c37-trace-heapbin", "c37-trace-refcbin", "c37-trace-cons", "c37-trace-frame"), ("c37-undecided",)),
    "C36": (("c36", *("c36-moved:" + k for k in procroots.LISTS)), ("c36-undecided",)),
}

X_LIVE = ("rt.ApplyFun", "rt.ApplyMfa", "thunk.applyMfaPacked")  # the rows with a live x register (live_x)


def x_live_moved(stats, callee):
    """How many terms in live x registers a collection moved in the calls of `callee` (sfrows:live_x_rows/1)."""
    return sum(v for (c, k), v in stats.items() if c == callee and k.startswith("c5-relocated:x"))


def not_observed(stats, counted=True, clauses=tuple(OBSERVED), without=()):
    """The clauses of OBSERVED the run left without a call compared (`counted`) or with one undecided. `without`: counts
    this run has not."""
    n = lambda ks: sum(v for (_, k), v in stats.items() if k in ks)
    return ["%s compared %d, undecided %d" % (c, n(ks), n(us)) for c, (ks, us) in OBSERVED.items() if c in clauses
            if n(us) or (counted and any(not n((k,)) for k in ks if k not in without))]

def is_gate(cl):
    return "GATE" in cl or (cl.split()[0] in GATED and "v2" not in cl)

def main():
    rows = json.load(open(sys.argv[1]))
    # The same 65535-limb C15 operands recur across calls. Cache only large conversions,
    # keeping the exact integer even for fields outside C15.
    from functools import lru_cache
    big_int = lru_cache(maxsize=8)(int)
    def parse_int(s):
        return big_int(s) if len(s) > 4000 else int(s)

    evs = [json.loads(l, parse_int=parse_int) for l in open(sys.argv[2])]
    meta = next((e["meta"] for e in evs if "meta" in e), {})
    if not any("callee" in e for e in evs):
        print("no event recorded: the probe did not run")
        sys.exit(1)
    restores = [e["c10restore"] for e in evs if "c10restore" in e]
    abandoned = sum(e["c10abandoned"] for e in evs if "c10abandoned" in e)
    evs_all = evs
    sigfuns = next((e["meta_signals"] for e in evs if "meta_signals" in e), None)
    c12_sets = [e["c12"] for e in evs if "c12" in e]
    c12_between = [e["c12between"] for e in evs if "c12between" in e]
    c30e = next((e["c30entry"] for e in evs if "c30entry" in e), None)
    evs = [e for e in evs if "callee" in e]
    maxp = int(sys.argv[sys.argv.index("--max-print") + 1]) if "--max-print" in sys.argv else 5
    tnv = int(rows.get("consts", {}).get("theNonValue", "0"), 0) if rows.get("consts") else None
    nil = int(rows.get("consts", {}).get("termNil", "0"), 0) if rows.get("consts") else None
    exc_err = int(rows["consts"]["excError"], 0) if "excError" in rows.get("consts", {}) else None
    arch, abi, R, others = rows["arch"], rows["abi"], rows["rows"], rows["others"]
    off = abi["ctxOff"]
    global OFF_STACK_LIMIT
    OFF_STACK_LIMIT = off["stackLimit"]
    sp, ctxr, ret = REGNO[arch["spReg"]], REGNO[arch["ctxReg"]], REGNO[arch["retReg"]]
    heapr = REGNO[arch["heapReg"]]
    args = [REGNO[r] for r in arch["cArgs"]]
    sm = None
    if "--stackmap" in sys.argv:
        smj = json.load(open(sys.argv[sys.argv.index("--stackmap") + 1]))
        sm = {r[0]: r for r in smj["rows"]}
        # pc offsets are relative to `beamc_code_start` (encode/mod.rs); the probe records its
        # run-time address, older event files need --code-start.
        code = meta.get("code_start") or int(sys.argv[sys.argv.index("--code-start") + 1], 0)
        base = 0
    csr_names = [REGNO[r] for r in arch["csrs"]]
    def csr_roots(e):
        """CSR roots at this site, two ways. `model`: machRoots (MachEv.lean) counts the PhysReg
        roots of the call site and of every caller frame as `.reg r` (its "known gap for F1": a
        caller's root saved by a younger frame lives in the save slot). `real`: the same, but a
        caller's CSR only while no younger frame on the chain saved it (SavedCsrMask), as the
        runtime has it. PhysReg index k = arch.csrs[k] (asm_ctx.rs: rbx, rbp, r12). The third
        value says whether the frame chain was walked to its end (False: the stack snapshot ended
        first, so caller roots may be missing)."""
        stk = bytes.fromhex(e["pre"]["stack"]); pc = e["ra"] - base - code; sp = 8
        model, real, saved = set(), set(), set()
        for _ in range(64):
            r = sm.get(pc)
            if r is None:
                # Out of compiled code (the boot frame): the chain ends here.
                return model, real, True
            for (lk, rk, slot) in r[2]:
                if lk == 0:
                    model.add(csr_names[slot])
                    if slot not in saved:
                        real.add(csr_names[slot])
            for (lk, rk, slot) in r[2]:
                if lk == 2:
                    saved |= {k for k in range(len(csr_names)) if slot >> k & 1}
            off = sp + r[1]
            if off + 8 > len(stk):
                return model, real, False
            pc = struct.unpack_from("<Q", stk, off)[0] - base - code; sp = off + 8
        return model, real, False
    # C9: which term shapes FullRepr covers, from its constructors as Lean has them (RowExport.lean
    # `fullRepr` / `refinesVal`: constructor names). A `legacy` leaf is a `RefinesVal` constructor
    # other than cons / tuple; cons cells and tuples are FullRepr's own constructors when it has
    # them (then a cell's words represent any value, binaries included), otherwise only through
    # `legacy`, whose cells hold RefinesVal values only (no binary inside); `binary` covers heap
    # and refc binaries, `subBinary` sub-binaries over them. Any other kind (maps, funs, other
    # headers or immediates) no constructor covers.
    fr = rows.get("fullRepr")
    # probe.py kinds of boxed pids, ports and references -> their EntityAt constructor
    ENTITY_KINDS = {"ref": "ref2", "ref4": "ref4", "resource": "resource", "extref": "extRef",
                    "extpid": "extPid", "extport": "extPort"}
    def fr_allows(kind, nested, kinds):
        frc, rvc = set(fr["fullRepr"]), set(fr["refinesVal"])
        legacy_leaf = kind in rvc - {"cons", "tuple"} and "legacy" in frc
        if kind in ("heapbin", "refcbin"):
            ok = "binary" in frc
        elif kind == "subbin":
            ok = "subBinary" in frc
        elif kind in ("cons", "tuple"):
            ok = kind in frc or (kind in rvc and "legacy" in frc)
        elif kind == "fun":
            ok = "closure" in frc
        elif kind == "export":
            ok = "exportFun" in frc
        elif kind in ENTITY_KINDS:
            # FullRepr.entity with the EntityAt layout (RowExport.lean `entityAt`); before it, `ref`
            # covered the two-word layout only
            ok = ("entity" in frc and ENTITY_KINDS[kind] in fr.get("entityAt", [])) or (kind == "ref" and "ref" in frc)
        elif kind == "port":
            ok = "port" in frc
        elif kind in ("flatmap", "hamtmap"):
            # FullRepr.flatMap / .hamtMap (keys and values walked as their own nodes); inside a cell
            # only when cells are FullRepr's own constructors, as a binary
            return ({"flatmap": "flatMap", "hamtmap": "hamtMap"}[kind] in frc
                    and (not nested or ("cons" in frc and "tuple" in frc)))
        else:
            return legacy_leaf
        if not ok:
            return False
        if kind in ("heapbin", "refcbin", "subbin", "fun", "export", "port") + tuple(ENTITY_KINDS) and nested:
            # a binary inside a cell: only when cells are FullRepr's own constructors
            return "cons" in frc and "tuple" in frc
        return True
    stats = collections.Counter(); fails = collections.defaultdict(list); noret = collections.Counter()
    f1 = collections.Counter()
    reprk = collections.Counter()
    fun_ids = {}
    rt_rows = None
    if "--rt-rows" in sys.argv:
        rt_rows = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    ap = sys.argv[sys.argv.index("--atoms") + 1] if "--atoms" in sys.argv else None
    atoms = atom_names(ap) if ap and os.path.exists(ap) else None
    # C17 / C26 `exportOf`: the image's export rows (globals.py), at the run's code start (its meta)
    exports = None
    if "--globals" in sys.argv:
        gj = json.load(open(sys.argv[sys.argv.index("--globals") + 1]))
        exports = export_map(gj.get("exports"), meta.get("code_start"))
    # C16 / C17 index clause: the image's local fun table (funtab-extract.py), keyed by offsets
    # from `beamc_code_start`; the run-time code start is the probe's meta
    funtab = None
    if "--funtab" in sys.argv:
        ft = json.load(open(sys.argv[sys.argv.index("--funtab") + 1]))
        if ft["rows"] is not None and meta.get("code_start"):
            funtab = {"code_start": meta["code_start"], "rows": {(r[0], r[1]): tuple(r[2:7]) for r in ft["rows"]}}
    dbif = direct_bifs()
    admitted = admitted_builtins()
    yielded = {}  # the admitted builtins seen switched out in a call (`yielding_missing`)
    fetch_local = admitted_fetch_local()
    # argument rows (K2 #1772, `ARG_ADMITTED`): a call matching one is held to the clauses of an
    # admitted builtin (R-RT-ROW-DATA (3) / (4)): C11 (no context switch: the row family's
    # `Pauses::Never`), F1 (no fetch_signals inside: fetch_local), C9 (its arguments and result
    # FullRepr, the result apply-free); counted per row (`argrow`)
    argrows = arg_rows()
    argrow_n = collections.Counter()
    susp = suspend_keys()
    name_at = {v: k for k, v in off.items()}
    def mfa_of(e, row, a):
        x = a[args[1]]
        if row["sem"] == "bifDirect":
            return dbif.get((x & 0xFFFFFFFF) >> 20, "bif#%d" % ((x & 0xFFFFFFFF) >> 20)), 0
        return packed_mfa(x, atoms)
    c32_sides, c32_und = [], []
    def c32_side(e, side, mfa, adm, d, fail):
        """An argument or the result of a runtime call: its maps are judged (mapwf.py reads the list)"""
        what = "result" if side in ("rax", "x0", "excReason") else "arg"
        if not c32_term(stats, mfa, side, adm, d) and len(c32_und) < 5:
            c32_und.append("%s %s" % (mfa, side))
        if d is None:
            return
        kinds = {k[0] for k in d["kinds"]}
        if "map?" in kinds:
            fail("C32 map layout", "%s %s: a map node in no FullRepr layout" % (mfa, side))
        for k in kinds & {"flatmap", "hamtmap"}:
            stats[("c32", "%s-%s-%d" % (what, k, adm))] += 1
        if kinds & {"flatmap", "hamtmap", "map?"} and not d["truncated"]:
            stats[("c32", "of-" + mfa)] += mfa.startswith("CallRt ")
            c32_sides.append("%d\t%s\t%s\t%d" % (e["id"], side, mfa, adm))
    def c32_args(e, row, a, fail):
        """C32 on what a call was given, whether or not it returned: the arguments its arity names (the
        probe also decodes registers past it), a Raise's reason, a BifCmp's operands."""
        pre, mfa, adm = e["pre"], None, False
        if row["sem"] in ("bifDirect", "applyMfa"):
            mfa, n = mfa_of(e, row, a)
            n = c32_arity(row["sem"], mfa, n)
            adm = mfa in admitted or isinstance(arg_row_match(argrows, mfa, pre.get("argw"), atoms), int)
            if n is None:
                stats[("c32", "arity-unknown")] += 1
            args = (pre.get("args") or [])[:n or 0]
            if len(args) < (n or 0):
                c32_side(e, "args", mfa, adm, None, fail)
            for j, d in enumerate(args):
                c32_side(e, "arg%d" % j, mfa, adm, d, fail)
        elif row["sem"] == "raise":
            c32_side(e, "reason", "CallRt Raise", True, pre.get("reason"), fail)
        elif row["sem"] == "termCmp":
            # not an admitted row, but the one that reads the structure of its map operands
            for side in ("a", "b"):
                c32_side(e, side, "CallRt BifCmp", False, (pre.get("bifcmp") or {}).get("d" + side), fail)
        return mfa, adm
    def rt_note(e, row, a, b, ca, cb, r0, r1):
        mfa, n = mfa_of(e, row, a)
        if row["sem"] == "bifDirect":
            n = int(mfa.rsplit("/", 1)[1]) if "/" in mfa and mfa.rsplit("/", 1)[1].isdigit() else 0
        t = rt_rows[mfa]
        t["n"]["calls"] += 1
        raised = (b[ret] == tnv) if row["sem"] == "bifDirect" else b[ret] == 0
        t["n"]["raised" if raised else "returned"] += 1
        if (r0.get("gc_count"), r0.get("gc_hits"), r0.get("young_ptr")) != (r1.get("gc_count"), r1.get("gc_hits"), r1.get("young_ptr")):
            t["n"]["collected"] += 1
        if r0.get("context_switches") != r1.get("context_switches"):
            t["n"]["switched"] += 1
        if r0.get("mbox_len") != r1.get("mbox_len"):
            t["n"]["mbox_changed"] += 1
        if r0.get("pending_exit") != r1.get("pending_exit"):
            t["n"]["pending_exit_set"] += 1
        # per calling thread: a call the process was switched out of may return on another
        # thread, so its count is not measured
        if "signals" in r0 and "signals" in r1 and r0.get("context_switches") == r1.get("context_switches"):
            d = r1["signals"] - r0["signals"]
            t["n"]["signal_hits"] += d
            t["n"]["signal_calls"] += 1 if d else 0
        else:
            t["n"]["signals_unmeasured"] += 1
        for k in ("dict_len", "monitors_len", "trap_exit", "name"):
            if r0.get(k) != r1.get(k):
                t["self"][k] += 1
        for k in ("atoms_dynamic", "pterm_retired_gen", "ets_next_tid"):
            if r0.get(k) != r1.get(k):
                t["world"][k] += 1
        for i in range(min(len(ca), len(cb))):
            if ca[i] != cb[i]:
                t["ctx"][name_at.get(i * 8, "off%d" % (i * 8))] += 1
        if fr is not None and row["sem"] == "bifDirect" and "/" not in mfa:
            # an unknown BIF id: its arity, so which of rdx/rcx/r8 are arguments, is not known
            t["args"]["undecided(arity)"] += 1
        elif fr is not None:
            # only the first n decoded words are arguments (bifDirect: rdx, rcx, r8; the rest
            # hold whatever the caller left there)
            for j, d in enumerate((e["pre"].get("args") or [])[:n]):
                if d and d.get("truncated"):
                    t["args"]["x%d:undecided" % j] += 1
                elif d:
                    for k in d["kinds"]:
                        if not fr_allows(k[0], k[1], d["kinds"]):
                            t["args"]["x%d:%s" % (j, k[0])] += 1
    prim_marks = set()
    for e in evs:
        if e["callee"] not in R:
            # a probed runtime call outside rows.json's `rows`: the clauses below; the frame rule for `others`
            stats[(e["callee"], "events")] += 1
            if e["post"] is None:
                noret[e["callee"]] += 1
                continue
            c10_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            sep_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            if "bins" in e["post"]:
                c31_check(e["post"].get("regions"), e["post"]["bins"], stats,
                          lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)), e["callee"])
            if c30e is not None:
                c30_check(c30e["lit"], e["post"].get("regions"), e["post"].get("off"), stats,
                          lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)), e["callee"])
            pid_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            stack_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            # rt.ApplyMfa roots x_extra[0..Arity-16) (liveX = Arity, `rowOf`), like applyMfaPacked; an
            # erlang:apply/2,3 it unwraps writes the target's arguments (C22's apply_unwrap)
            fi22 = e["pre"].get("fun_in") or {}
            roots22 = max(0, min(fi22.get("a3", 0), 256) - 16) if e["callee"] == "rt.ApplyMfa" else 0
            named22 = e["callee"] == "rt.ApplyMfa" and atoms is not None and all(
                w & 0x3F == 0x0B and (w >> 6) < len(atoms) for w in (fi22.get("a1", 0), fi22.get("a2", 0)))
            unwrap22 = named22 and (
                atoms[fi22["a1"] >> 6], atoms[fi22["a2"] >> 6], fi22.get("a3")) in (("erlang", "apply", 2), ("erlang", "apply", 3))
            xextra_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)),
                         buf_roots=roots22, apply_unwrap=unwrap22)
            gcroom_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            c18_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            if e["callee"] in NC_EXTRA:
                c28_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            ga, gb = e["pre"]["regs"], e["post"]["regs"]
            c24_check(e["callee"], ga[heapr], gb[heapr], stats,
                      lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            if e["callee"] in others:
                other = others[e["callee"]]
                flx = lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg))
                live = live_x(e["callee"], [ga[r] for r in args[1:]], other)
                mfa22 = "%s:%s/%d" % (atoms[fi22["a1"] >> 6], atoms[fi22["a2"] >> 6], fi22["a3"]) if named22 else None
                outside22 = outside_row(mfa22, (e["post"].get("fun_out") or {}).get("rax_sym")) if named22 else None
                other = row_at(e["callee"], other, outside22)
                frame_check(e, other, rows, REGNO, stats, x_moved(e["callee"], live, stats, flx))
                csr_check(e, other, arch, REGNO, (lambda: csr_roots(e)) if sm is not None else None, stats, flx)
                if other["collects"]:
                    c36_check(e, mfa22, stats, flx)
                    ctx_roots_check(e, other, rows, live, outside22, stats, flx)
                else:
                    c21_check(e, stats, flx)
            else:
                c21_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            if e["callee"] in FUN_ROWS:
                fun_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)),
                          atoms, fun_ids, exc_err, funtab, exports)
                repr_note(e, fr_allows if fr is not None else None, stats, fails, reprk)
            if e["callee"] == "rt.ApplyMfa" and named22 and admitted.get(mfa22):
                # erlc always rewrites static calls to erlang:=</2, erlang:>/2, maps:get/2 and
                # maps:is_key/2, so sfrows invokes them via apply(M, F, Args) (rt.ApplyMfa); count
                # a mid-call yield on its builtin return path the same way as RESULT_ROWS below.
                r0, r1 = e["pre"].get("rt"), e["post"].get("rt")
                fo = e["post"].get("fun_out") or {}
                is_builtin_ret = fo.get("rax") == 0 or (fo.get("rax_sym") or "").startswith("beamc_xret")
                if (is_builtin_ret and r0 and r1 and "context_switches" in r0 and "context_switches" in r1
                        and e["pre"].get("fetches") is not None and e["post"].get("fetches") is not None):
                    n = r1["context_switches"] - r0["context_switches"]
                    d = e["post"]["fetches"] - e["pre"]["fetches"]
                    if n:
                        seen = yielded.setdefault(mfa22, [0, 0])
                        seen[0] += 1
                        seen[1] += d > 0
            if e["callee"] in ("rt.BsStartMatch", "rt.BsMatch"):
                bsmatch.check_thunk(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
                continue
            if e["callee"] == "rt.Prim":
                if "bs_prim" in e["pre"]:
                    bsmatch.check_prim(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
                elif "map_prim" in e["pre"]:
                    mapprim.check(e, atoms, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
                else:
                    excprim.check(e, atoms, fr_allows if fr is not None else None, prim_marks, stats,
                                  lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            if e["callee"] == "rt.Send" and fr is not None:
                send_args_check(e, fr_allows, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)))
            if e["callee"] in ("rt.RecvPeek", "rt.RecvNext", "rt.RecvRemove", "rt.RecvWait"):
                recv_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)),
                           (atoms.index("infinity") << 6) | 0x0B if atoms and "infinity" in atoms else None)
            if e["callee"] == "rt.RecvWait":
                recv_wait_check(e, stats, lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e.get("site", ""), msg)), arch)
            continue
        row = R[e["callee"]]
        stats[(e["callee"], "events")] += 1
        if row["sem"] == "bifDirect" and fr is not None:
            bif = mfa_of(e, row, e["pre"]["regs"])[0]
            bif_args_check(e, bif, bif in admitted, len(args), fr_allows, stats,
                           lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e["site"], msg)))
        if e["post"] is None:
            noret[e["callee"]] += 1
            if argrows and row["sem"] in ("bifDirect", "applyMfa"):
                name = arg_row_no_return(argrows, mfa_of(e, row, e["pre"]["regs"])[0], e["pre"].get("argw"), atoms)
                if name:
                    argrow_n["undecided"] += 1
                    print("ARG row call without a return: event %s, %s" % (e["id"], name))
            n32 = len(c32_sides)
            c32_args(e, row, e["pre"]["regs"], lambda cl, msg: fails[(e["callee"], cl)].append((e["id"], e["site"], msg)))
            stats[("c32", "no-return")] += len(c32_sides) - n32
            # C7, STACK-EXIT (THUNK-RETURN's grow clause): a grow call that does not return ends
            # the process only where the reservation cannot fit the frame (`MachEv.StackExit`:
            # stack_limit < stack_lo + STACK_GUARD + align16(frame), with the ghost stackLo =
            # Process.stack_lo + 8 * 240 and stackGuard + 16 + 1920 = STACK_GUARD)
            if row["sem"] == "grow":
                g7 = grow7(e, words(e["pre"]["ctx"]))
                if g7 is None:
                    stats[(e["callee"], "c7-undecided")] += 1
                else:
                    lim, lo, frame = g7
                    stats[(e["callee"], "c7-exhausted")] += 1
                    if lim >= lo + STACK_GUARD + align16(frame):
                        fails[(e["callee"], "C7 StackExit")].append((e["id"], e["site"],
                            "no return with room: stack_limit %#x >= stack_lo %#x + %d + %d" % (lim, lo, STACK_GUARD, align16(frame))))
            continue
        a, b = e["pre"]["regs"], e["post"]["regs"]
        ca, cb = words(e["pre"]["ctx"]), words(e["post"]["ctx"])
        cw = lambda c, f: c[off[f] // 8]
        def fail(cl, msg):
            fails[(e["callee"], cl)].append((e["id"], e["site"], msg))
        sep_check(e, stats, fail)
        if "bins" in e["post"]:
            c31_check(e["post"].get("regions"), e["post"]["bins"], stats, fail, e["callee"])
        if c30e is not None:
            c30_check(c30e["lit"], e["post"].get("regions"), e["post"].get("off"), stats, fail, e["callee"])
        pid_check(e, stats, fail)
        stack_check(e, stats, fail)
        # the row's buffer roots: liveX past xRegs (applyMfaPacked: the packed arity, bits 32..47 of
        # argument 1, as C8 below; every other row with a model row has liveX 0)
        lx22 = (a[args[1]] >> 32) & 0xFFFF if row.get("liveXAtArity3", 0) == 3 else 0
        # its x registers are not compared by C8 / C21 then (counted)
        outside = outside_row(mfa_of(e, row, a)[0], e["post"].get("rax_sym")) if row["sem"] == "applyMfa" else None
        xextra_check(e, stats, fail, buf_roots=max(0, lx22 - abi["xRegs"]), apply_unwrap=outside == "apply-unwrap")
        xx_check(e, stats, fail, mfa_of(e, row, a)[0] if row["sem"] == "applyMfa" else None)
        if row["sem"] in ("bifDirect", "applyMfa"):
            entry_check(e, row["sem"], a[args[1]], stats, fail, dbif, admitted, atoms, "--certified-image" in sys.argv)
        if row["sem"] == "applyMfa":
            c26_packed_check(e, a[args[1]], b[ret], cw(cb, "excClass"), cw(cb, "excReason"), stats, fail, atoms, exc_err, exports)
        gcroom_check(e, stats, fail)
        if not row["collects"]:
            c28_check(e, stats, fail)
        row = row_at(e["callee"], row, outside)
        live = live_x(e["callee"], [a[r] for r in args[1:]], row)
        frame_check(e, row, rows, REGNO, stats, x_moved(e["callee"], live, stats, fail))
        c24_check(e["callee"], a[heapr], b[heapr], stats, fail)
        csr_check(e, row, arch, REGNO, (lambda: csr_roots(e)) if sm is not None else None, stats, fail)
        # C29 (U-RT-BIFCMP): RowSem.termCmp's result word and operands, the stack and ctx kept
        if row["sem"] == "termCmp":
            c29_check(e, atoms, off, stats, fail)
            cb29 = e["pre"].get("bifcmp") or {}
            for tag in ("a", "b"):
                d = cb29.get("d" + tag)
                if fr is None or d is None or d.get("truncated"):
                    stats[(e["callee"], "c29-repr-undecided")] += 1
                    continue
                bad = sorted({k[0] for k in d["kinds"] if not fr_allows(k[0], k[1], d["kinds"])})
                stats[(e["callee"], "c29-repr-" + ("no" if bad else "ok"))] += 1
                if bad:
                    fail("C29 GATE operands FullRepr", "operand %s without a FullRepr: %s" % (tag, ", ".join(bad)))
        # C6
        if row["sem"] == "raise":
            cls, rsn = a[args[1]], a[args[2]]
            stats[(e["callee"], "c6")] += 1
            if b[ret] != tnv:
                fail("C6 raise", "ret %#x != THE_NON_VALUE %#x" % (b[ret], tnv))
            if cls == 0:
                for f in ("excClass", "excReason", "excTrace"):
                    if cw(ca, f) != cw(cb, f):
                        fail("C6 raise", "class 0 but %s %#x -> %#x" % (f, cw(ca, f), cw(cb, f)))
            else:
                if cw(cb, "excClass") != cls or cw(cb, "excReason") != rsn:
                    fail("C6 raise", "class/reason (%#x,%#x) != args (%#x,%#x)" %
                         (cw(cb, "excClass"), cw(cb, "excReason"), cls, rsn))
                if cw(cb, "excTrace") != nil:
                    fail("C6 raise", "excTrace %#x != NIL" % cw(cb, "excTrace"))
        # C9 the result is a FullRepr (RowSem bifDirect / applyMfa, MachEv.lean): bifDirect returned
        # -> rax, raised (rax = theNonValue) -> excReason; applyMfa builtin returned (rax = xret) ->
        # x0, raised (rax = 0) -> excReason, export (rax = a function's entry) -> no result.
        # the argument row this call matches (None: none; "undecided": not read)
        arow = None
        if argrows and row["sem"] in ("bifDirect", "applyMfa"):
            arow = arg_row_match(argrows, mfa_of(e, row, a)[0], e["pre"].get("argw"), atoms)
        dec = e["post"].get("decoded")
        # C32 (U-RT-MAP): the arguments and, below, the word that is the result
        c32_mfa, c32_adm = c32_args(e, row, a, fail)
        if dec is not None and fr is not None:
            if row["sem"] == "bifDirect":
                which = "excReason" if b[ret] == tnv else "rax"
            elif row["sem"] == "applyMfa":
                # identified positively: rax = the xret stub (`beamc_xret`) -> x0; rax = a compiled
                # function's entry (`beam.*` / `beamx.*`, no offset) -> export, no result; anything else is
                # counted unclassified (undecided), never read as x0
                rs = e["post"].get("rax_sym", "").split(" in section")[0]
                which = ("excReason" if b[ret] == 0 else "x0" if rs == "beamc_xret" else
                         "export" if rs.startswith(("beam.", "beamx.")) and " + " not in rs else "unclassified")
            else:
                which = None
            if which == "export":
                which = None
            elif which == "unclassified":
                stats[(e["callee"], "c9-checked")] += 1
                stats[(e["callee"], "c9-undecided")] += 1
                c32_side(e, "x0", c32_mfa, c32_adm, None, fail)
                which = None
            if which is not None:
                stats[(e["callee"], "c9-checked")] += 1
                d = dec[which]
                if which != "excReason" and c32_mfa in ("persistent_term:get/1", "persistent_term:get/2"):
                    if "off" in e["post"]:
                        place_check(b[ret] if which == "rax" else cw(cb, which), e["post"].get("regions"), b[heapr],
                                    e["post"]["off"], c30e["lit"] if c30e else None, stats, fail, e["callee"])
                    else:
                        stats[(e["callee"], "c9-place-not-asked")] += 1
                c32_side(e, which, c32_mfa, c32_adm, d, fail)
                if d["truncated"]:
                    stats[(e["callee"], "c9-undecided")] += 1
                else:
                    bad = [k for k in d["kinds"] if not fr_allows(k[0], k[1], d["kinds"])]
                    # U-RT-REF-PORT: results holding a two-word reference / a local port that
                    # FullRepr.entity / FullRepr.port accepted (a `ref?` / `*?` shape is `bad`)
                    for kind in ("ref", "port") + tuple(k for k in ENTITY_KINDS if k != "ref"):
                        if not bad and any(k[0] == kind for k in d["kinds"]):
                            stats[(e["callee"], "c9-" + kind)] += 1
                    # R-RT-BIF-APPLYFREE (Spec/ApplyFree.lean, APPLY-VIA-CALLFUN-MACH step 2): an
                    # admitted builtin's result holds no export fun naming erlang:apply/2,3 and no
                    # code-0 fun (`fun?`, which `fr_allows` already refuses)
                    if mfa_of(e, row, a)[0] in admitted or isinstance(arow, int):
                        stats[(e["callee"], "c9-admitted:" + mfa_of(e, row, a)[0])] += 1
                        for (em, ef, ea) in d.get("exports", []):
                            if not (atoms and em < len(atoms) and ef < len(atoms)):
                                # an export whose names this run cannot read: not decided (run.sh
                                # turns a non-zero count into a probe error)
                                stats[(e["callee"], "c9-applyfree-undecided")] += 1
                            elif atoms[em] == "erlang" and atoms[ef] == "apply" and ea in (2, 3):
                                fail("C9 R-RT-BIF-APPLYFREE", "%s %s: an export fun erlang:apply/%d in an admitted builtin's result" %
                                     (mfa_of(e, row, a)[0], which, ea))
                        if any(k[0] == "fun?" for k in d["kinds"]):
                            fail("C9 R-RT-BIF-APPLYFREE", "%s %s: a code-0 fun in an admitted builtin's result" %
                                 (mfa_of(e, row, a)[0], which))
                    if bad:
                        fail("C9 result FullRepr", "%s %#x: %s not representable (FullRepr ctors %s)" %
                             (which, b[ret] if which == "rax" else cw(cb, which),
                              ", ".join("%s%s" % (k[0], " (inside a cell)" if k[1] else "") for k in bad),
                              ",".join(fr["fullRepr"])))
                    # FULLREPR maps: results holding a flat / HAMT map FullRepr accepted
                    for kind in ("flatmap", "hamtmap"):
                        if not bad and any(k[0] == kind for k in d["kinds"]):
                            stats[(e["callee"], "c9-" + kind)] += 1
        # C11 (rt-row family §6) on a result row's builtin branch (bifDirect; applyMfa returned
        # through xret or raised): the process's context-switch count is the same at the return as at
        # the entry, unless the builtin's row says where it pauses (the thunk rows CallBifDirect /
        # ApplyMfaPacked say `suspends: false`). Everything else §6 reads (collects, mailbox, pending exit,
        # signals pushed, the process's own fields, world counters, ctx fields written, the
        # arguments' FullRepr) is per MFA, recorded in the rt-rows report (`--rt-rows`).
        r0, r1 = e["pre"].get("rt"), e["post"].get("rt")
        builtin = row["sem"] == "bifDirect" or (row["sem"] == "applyMfa" and dec is not None and
                                                 (b[ret] == 0 or e["post"].get("rax_sym", "").startswith("beamc_xret")))
        # F1 (R-RT-FETCH-LOCAL, TCB_UNTESTED U-RT-FETCH-LOCAL): an admitted builtin whose row says
        # fetch_local = true reads no inbound signal: no fetch_signals of the calling process runs
        # inside the call (probe.py counts them per process at every entry and return), so its
        # answer cannot depend on an early drain of the queue; red: a fetch inside such a call, but
        # those the scheduler makes while a builtin that yields part-way is out (`f1_check`)
        if builtin and fetch_local.get(mfa_of(e, row, a)[0]):
            mfa = mfa_of(e, row, a)[0]
            if e["pre"].get("fetches") is None or e["post"].get("fetches") is None or (
                    admitted[mfa] and not (r0 and r1 and "context_switches" in r0)):
                f1["(undecided)"] += 1
            else:
                d = e["post"]["fetches"] - e["pre"]["fetches"]
                n = r1["context_switches"] - r0["context_switches"] if admitted[mfa] else 0
                f1[mfa] += 1
                if n:
                    seen = yielded.setdefault(mfa, [0, 0])
                    seen[0] += 1
                    seen[1] += d > 0
                bad = f1_check(admitted[mfa], d, n)
                if bad:
                    fail("F1 fetch_local (admitted builtin fetched signals)", "%s: %s" % (mfa, bad))
        if builtin and arow is not None:
            # an argument-row call: C11, F1 and the arguments' FullRepr decided, else undecided
            # (run.sh: an undecided call or a row no call reached is a probe error)
            if arow == "undecided":
                argrow_n["undecided"] += 1
            else:
                mfa, n = mfa_of(e, row, a)[0], int(mfa_of(e, row, a)[0].rsplit("/", 1)[1])
                tag = "%d %s %s" % (arow, mfa, " ".join(":".join(p) for p in argrows[arow][1][:n]))
                ok = True
                if not (r0 and r1 and "context_switches" in r0) or e["pre"].get("fetches") is None or e["post"].get("fetches") is None:
                    argrow_n["undecided"] += 1; ok = False
                else:
                    if r1["context_switches"] != r0["context_switches"]:
                        fail("C11 GATE argument row suspends", "%s: context switches %d -> %d during the call" % (tag, r0["context_switches"], r1["context_switches"]))
                    if e["post"]["fetches"] != e["pre"]["fetches"]:
                        fail("F1 GATE argument row fetched signals", "%s: %d fetch_signals inside the call" % (tag, e["post"]["fetches"] - e["pre"]["fetches"]))
                ads = (e["pre"].get("args") or [])[:n]
                if fr is None or len(ads) < n or any(d is None or d.get("truncated") for d in ads):
                    if ok:
                        argrow_n["undecided"] += 1
                    ok = False
                else:
                    for j, d in enumerate(ads):
                        bad = sorted({k[0] for k in d["kinds"] if not fr_allows(k[0], k[1], d["kinds"])})
                        if bad:
                            fail("C9 GATE argument row args FullRepr", "%s: x%d without a FullRepr: %s" % (tag, j, ", ".join(bad)))
                if ok:
                    argrow_n[tag] += 1
        if builtin and r0 and r1 and "context_switches" in r0:
            stats[(e["callee"], "c11-checked")] += 1
            if r1["context_switches"] != r0["context_switches"]:
                mfa = mfa_of(e, row, a)[0]
                # The combined test, as C12b (call_suspends(t, b) = t.suspends || b.suspends, P1
                # 12-15 / 12-16): the call may switch the process out when the thunk row
                # (RT_ENTRIES) or the builtin's row (ADMITTED `suspends`) says so; a builtin
                # without a row (not admitted, or not named) counts as suspending. Only an
                # admitted builtin whose row says false, behind a thunk row that says false,
                # breaks a trusted row: a gate failure even in report mode.
                thunk = "CallBifDirect" if row["sem"] == "bifDirect" else "ApplyMfaPacked"
                if (susp is not None and thunk in susp) or admitted.get(mfa, True):
                    stats[(e["callee"], "c11-suspends-allowed")] += 1
                else:
                    fail("C11 suspends (admitted builtin: GATE)", "%s: context switches %d -> %d during the call (thunk row %s and the builtin's row say suspends: false)" %
                         (mfa, r0["context_switches"], r1["context_switches"], thunk))
            if rt_rows is not None:
                rt_note(e, row, a, b, ca, cb, r0, r1)
        # C10 R-GC-CSR (machRoots' frameLoc, MachEv): a caller frame's CSR root that a younger frame
        # saved lives in that frame's save slot; a collection relocates it there. Per such root
        # (the probe locates it with the StackMap): the term it stands for is the same after the
        # collection (fingerprint: contents, not addresses). A word that did not move is counted
        # as a non-moving witness, not a pass of the moving case.
        c10_check(e, stats, fail)
        c18_check(e, stats, fail)
        if row["collects"]:
            c36_check(e, mfa_of(e, row, a)[0] if row["sem"] in ("bifDirect", "applyMfa") else None, stats, fail)
        # C21 R-GC-1: every StackSlot root of every frame, the same term after a collecting call;
        # RelocFn over all of machRoots, the row's ctx roots included (as C8 reads them)
        if row["collects"]:
            ctx_roots_check(e, row, rows, live, outside, stats, fail)
        else:
            c21_check(e, stats, fail)
        # ROWPRE-NONDEGENERATE (META-RT, #1873): an applyMfa call whose state meets the row's
        # precondition (the packed key unpacks to atoms of the image, arity <= xRegs, an admitted
        # builtin, x0..x(n-1) FullRepr) and that returned through beamc_xret: a witness on this run
        if row["sem"] == "applyMfa" and atoms:
            mfa, n = mfa_of(e, row, a)
            xargs = (e["pre"].get("args") or [])[:n]
            if (not mfa.startswith("atom#") and n <= abi["xRegs"] and mfa in admitted and len(xargs) == n
                    and all(d and not d.get("truncated") and all(fr_allows(k[0], k[1], d["kinds"]) for k in d["kinds"]) for d in xargs)
                    and (e["post"].get("rax_sym") or "").startswith("beamc_xret")):
                stats[("rowpre", "witness")] += 1
        # C16 / C17: the rows' semantics (`RowSem.makeFun` / `.applyFun`), after C1-C5 / C8 / C10
        # checked their facts above
        if e["callee"] in FUN_ROWS:
            fun_check(e, stats, fail, atoms, fun_ids, exc_err, funtab, exports)
            repr_note(e, fr_allows if fr is not None else None, stats, fails, reprk)
        # C7 (RowSem.grow, from LimitOk): the limit at the call is at least stack_lo + STACK_GUARD
        # (THUNK-RETURN-GROW-GUARD's precondition), at the return it is still there and lowered
        # by at least the 16-aligned frame (r10 at the thunk entry)
        if row["sem"] == "grow":
            if cw(cb, "stackLimit") > cw(ca, "stackLimit"):
                fail("C7 grow", "stack_limit raised %#x -> %#x" % (cw(ca, "stackLimit"), cw(cb, "stackLimit")))
            g7 = grow7(e, ca)
            if g7 is None:
                stats[(e["callee"], "c7-undecided")] += 1
            else:
                lim, lo, frame = g7
                lim2 = cw(cb, "stackLimit")
                stats[(e["callee"], "c7")] += 1
                if lim < lo + STACK_GUARD:
                    fail("C7 LimitOk", "at the call stack_limit %#x < stack_lo %#x + %d" % (lim, lo, STACK_GUARD))
                if lim2 < lo + STACK_GUARD:
                    fail("C7 grow guard", "at the return stack_limit %#x < stack_lo %#x + %d" % (lim2, lo, STACK_GUARD))
                if lim - lim2 < align16(frame):
                    fail("C7 grow frame", "stack_limit lowered by %d < align16(frame %d)" % (lim - lim2, frame))
    for r in restores:
        restore_check(r, stats, lambda cl, msg: fails[("rt.c10restore", cl)].append((r["event"], "", msg)))
    if rt_rows is not None:
        fmt = lambda c: ", ".join("%s:%d" % kv for kv in sorted(c.items())) or "0"
        with open(sys.argv[sys.argv.index("--rt-rows") + 1], "w") as o:
            o.write("\t".join(RT_COLS) + "\n")
            for mfa in sorted(rt_rows):
                t = rt_rows[mfa]; n = t["n"]
                sig = "%d/%d" % (n["signal_calls"], n["signal_hits"]) + (" (+%d unmeasured)" % n["signals_unmeasured"] if n["signals_unmeasured"] else "")
                o.write("\t".join(map(str, [mfa, n["calls"], n["returned"], n["raised"], n["collected"], n["switched"],
                                             n["mbox_changed"], n["pending_exit_set"], sig, fmt(t["self"]),
                                             fmt(t["world"]), fmt(t["ctx"]), fmt(t["args"])])) + "\n")
    print("# MachEv row check (v1): %d events" % len(evs))
    for c, pre in (("rt.MakeFun", "c16"), ("rt.ApplyFun", "c17")):
        ks = sorted(k for (cc, k) in stats if cc == c and (k.startswith(pre) or k.startswith("fun-") or k.startswith("funidx-")))
        if ks:
            print("- %s %s: %s" % (pre.upper(), c, ", ".join("%s %d" % (k, stats[(c, k)]) for k in ks)))
    ks = sorted(k for (cc, k) in stats if cc == "rt.Prim" and k.startswith("c37"))
    if ks:
        print("- C37 rt.Prim (GetException, ReRaise): %s; failures %d" % (", ".join("%s %d" % (k, stats[("rt.Prim", k)]) for k in ks),
              sum(len(v) for k, v in fails.items() if k[1].startswith("C37"))))
    c38ks = sorted((cc, k) for (cc, k) in stats if k.startswith("c38"))
    if c38ks:
        print("- C38 bs_match (thunks + OP_BS_*): %s; failures %d" % (
              ", ".join("%s:%s %d" % (cc, k, stats[(cc, k)]) for (cc, k) in c38ks),
              sum(len(v) for k, v in fails.items() if k[1].startswith("C38"))))
    c39ks = sorted(k for (cc, k) in stats if cc == "rt.Prim" and k.startswith("c39"))
    if c39ks:
        print("- C39 rt.Prim (Map 8/11/12/13): %s; failures %d" % (
              ", ".join("%s %d" % (k, stats[("rt.Prim", k)]) for k in c39ks),
              sum(len(v) for k, v in fails.items() if k[1].startswith("C39"))))
    b1 = lambda k: stats[("rt.RecvWait", k)]
    print("- B1 RecvWait (RT-BLOCKING-THUNK): calls returned %d (checked %d, undecided %d), polls %d, polls whose fetches were counted %d (undecided %d), blocked calls %d, blocked polls %d, CSR roots relocated during the wait %d, ended in the call %d, failures %d" %
          (b1("events") - noret["rt.RecvWait"], b1("b1-checked"), b1("b1-undecided"), b1("b1-polls"), b1("b1-fetch-polls"), b1("b1-fetch-undecided"), b1("b1-blocked-calls"), b1("b1-blocked-polls"), b1("b1-csr-relocated"),
           noret["rt.RecvWait"], sum(len(v) for k, v in fails.items() if k[0] == "rt.RecvWait" and k[1].startswith("B1 "))))
    if b1("b1-fetch-undecided"):
        print("B1 not observed: %d polls whose fetches were not counted" % b1("b1-fetch-undecided"))
    if not b1("b1-blocked-calls") or b1("b1-undecided"):
        print("B1 not observed: %s" % ("no RecvWait call that blocked was checked" if not b1("b1-blocked-calls") else "%d RecvWait calls undecided" % b1("b1-undecided")))
    if reprk:
        print("- ROW-REPR fun-row terms without FullRepr (row / captures or arguments / kind): " +
              ", ".join("%s %s %s %d" % (c, t, k, v) for (c, t, k), v in sorted(reprk.items())))
    cs = lambda k: sum(v for (c, kk), v in stats.items() if kk == k)
    c20n = sum(v for (c, k), v in stats.items() if k == "c20")
    c20u = sum(v for (c, k), v in stats.items() if k == "c20-undecided")
    offs = {k[1][8:]: 0 for k in stats if k[1].startswith("c20-off-")}
    for (c, k), v in stats.items():
        if k.startswith("c20-off-"):
            offs[k[8:]] += v
    print("- C20 separation checked at %d returns (undecided %d: no layout); chunks of proc.off beside the old block: %s%s" % (
        c20n, c20u, ", ".join("%s %d" % kv for kv in sorted(offs.items())) or "none",
        "; proc.off not read at %d returns (no PROBE_LITAREAS)" % cs("c20-no-off") if cs("c20-no-off") else ""))
    print("- C9 where persistent_term:get/1,2 pointed: %s; undecided %d, proc.off not read %d" % (
        ", ".join("%s %d" % (k, cs("c9-place-" + k)) for k in ("pterm", "young", "old", "literal")), cs("c9-place-undecided"), cs("c9-place-not-asked")))
    print("- C22 x_extra pin and buffer frame checked at %d calls (undecided %d); C23 gcAlloc room checked at %d returns (undecided %d)" %
          (cs("c22"), cs("c22-undecided"), cs("c23"), cs("c23-undecided")))
    print("- C27 RowSat pid kept checked at %d returns (undecided %d: no layout id)" % (cs("c27"), cs("c27-undecided")))
    print("- C25 applyMfaPacked past x15 (U-APPLY-MFA-XEXTRA): calls %d (undecided %d; arity 17 %d, arity 20 %d), export arm %d (args equal %d, undecided %d), entered error_handler:undefined_function (module not loaded yet, outside the certified scope) %d, other arm %d; rooted buffer words kept %d, moved by a collection %d, undecided %d" %
          (cs("c25"), cs("c25-undecided"), cs("c25-arity-17"), cs("c25-arity-20"), cs("c25-export"), cs("c25-x-equal"), cs("c25-x-undecided"),
           cs("c25-undefined-function"), cs("c25-not-export"), cs("c25-root-kept"), cs("c25-root-moved"), cs("c25-root-undecided")))
    print("- C8 / C21 at an erlang:apply/2,3 the resolver unwraps (C22's predicate; the x registers are the target's arguments, not the row's roots): calls %d, x-register roots not compared: C8 %d, C21 %d" %
          (cs("apply-unwrap-calls"), cs("c8-apply-unwrap-xregs-not-covered"), cs("c21-apply-unwrap-xregs-not-covered")))
    print("- C8 / C21 out of scope, CERTIFIED-NO-ON-LOAD (the packed call entered error_handler:undefined_function/3, C25's predicate; it writes x0..x2): calls %d, x-register roots not compared: C8 %d, C21 %d" %
          (cs("onload-out-of-scope-calls"), cs("c8-onload-xregs-out-of-scope"), cs("c21-onload-xregs-out-of-scope")))
    print("- C26 applyMfa undef / terms (U-RT-APPLYMFA-TERMS)%s: packed exportOf = none answered undef %d (no export table: undef class only %d; "
          "a listed export answered undef %d; builtin outside ADMITTED %d), past xMax %d, undecided %d; "
          "rt.ApplyMfa calls %d: badarg %d, undef past xMax %d, admitted builtin %d (raised %d), export entry %d, exportOf = none undef %d "
          "(undecided %d, listed export undef %d), erlang:apply unwrapped %d, builtin outside ADMITTED (not covered) %d, "
          "undecided %d, undef by an atom outside the linked table %d" %
          ("" if exports is not None else " [no export table: exportOf = none undecided]",
           cs("c26-packed-none-undef"), cs("c26-packed-none-undecided"), cs("c26-packed-listed-undef"),
           cs("c26-packed-nonadmitted-builtin-row-not-covered"), cs("c26-packed-undef-xmax"), cs("c26-undecided"),
           cs("c26-checked"), cs("c26-badarg"), cs("c26-undef-xmax"), cs("c26-export-builtin"), cs("c26-export-builtin-raised"),
           cs("c26-export-entry"), cs("c26-none-undef"), cs("c26-none-undecided"), cs("c26-export-listed-undef"),
           cs("c26-uw"), cs("c26-export-nonadmitted-builtin-row-not-covered"),
           stats[("rt.ApplyMfa", "fun-undecided")], cs("c26-unlinked-undef")))
    print("- C26 erlang:apply/2,3 at rt.ApplyMfa: %s; undecided %d" % (
        ", ".join("%s %d" % (k[7:], cs(k)) for k in UNWRAP_CASES), cs("c26-uw-undecided")))
    print("- C17 / C26 entry returned against the image's own export row: ApplyFun %d, ApplyMfa %d, packed %d; undecided %d" % (
        cs("c17-export-addr"), cs("c26-export-addr"), cs("c26-packed-export-addr"),
        cs("c17-export-addr-undecided") + cs("c26-export-addr-undecided") + cs("c26-packed-export-addr-undecided")))
    print("- C26 packed export entry %d (x0..x15 compared by nothing, arity <= 16: %d), the error handler of a module not loaded yet %d" % (
        cs("c26-packed-export-entry"), cs("c26-packed-export-args-undecided"), cs("c26-packed-undefined-function")))
    # sfxx (`--packed-args`): the packed export arm, entry and every argument
    c25u = {k: cs(k) for k in ("c25-undecided", "c25-x-undecided", "c25-root-undecided", "c26-packed-export-args-undecided", "c26-packed-listed-undef",
                                "c17-export-listed-undef", "c26-export-listed-undef", "c17-export-addr-undecided", "c26-export-addr-undecided", "c26-packed-export-addr-undecided")}
    if "--packed-args" in sys.argv and (any(c25u.values()) or walk_cut(stats) or not cs("c25-export") or not cs("c26-packed-export-entry")):
        print("C25 not observed: probe error (export arm %d, entries compared %d; %s)" % (
            cs("c25-export"), cs("c26-packed-export-entry"), ", ".join(["%s %d" % kv for kv in c25u.items()] + walk_cut(stats))))
    print("- C9 arguments of direct calls: every argument's FullRepr judged at %d calls of admitted builtins (undecided %d) and %d of others (not read %d)" % (
        cs("c9-args"), cs("c9-args-undecided"), cs("c9-args-not-admitted"), cs("c9-args-unread-not-admitted")))
    print("- C9 arguments of rt.Send: destination and message judged at %d calls (undecided %d)" % (cs("c9-send"), cs("c9-send-undecided")))
    c21 = lambda k: sum(v for (c, kk), v in stats.items() if kk == k)
    print("- C21 roots checked: stack slots %d (at a call that collected %d), CSR roots held in their register %d (at a call that collected %d); moved %d, kept outside the evacuated block %d, undecided %d; raw heap pointers / match bases not compared %d; calls whose walk of the frames was cut short %d" %
          (c21("c21-slots"), c21("c21-slots-collected"), c21("c21-regs"), c21("c21-regs-collected"), c21("c21-moved"), c21("c21-kept"), c21("c21-undecided"), c21("c21-other"), c21("c21-truncated")))
    for c in sorted(set(k[0] for k in stats if k[1] in ("c21-slots-collected", "c21-regs-collected"))):
        print("- C21 %s at its calls that collected: stack slots %d, registers %d; at all its calls: moved %d, undecided %d, truncated %d" % (
            c, *(stats[(c, "c21-" + k)] for k in ("slots-collected", "regs-collected", "moved", "undecided", "truncated"))))
    print("- C21 RelocFn (U-RELOC-FN): roots grouped: stack slots %d, CSRs in their register %d, CSRs in a save slot %d, ctx (excReason / excTrace / live x) %d; distinct root words before a call %d, of them held by more than one root %d (at a call that collected %d, moved by it %d), held by roots of more than one kind %d (moved by a collection %d)" %
          (c21("c21-relocfn-roots-c21-slots"), c21("c21-relocfn-roots-c21-regs"), c21("c21-relocfn-roots-c10-saved"), c21("c21-relocfn-roots-ctx"),
           c21("c21-relocfn-words"), c21("c21-relocfn-shared"), c21("c21-relocfn-shared-collected"), c21("c21-relocfn-shared-moved"),
           c21("c21-relocfn-cross-kind"), c21("c21-relocfn-cross-kind-moved")))
    c5k = lambda c, k, f: stats[(c, "c5-%s:%s" % (k, f))]
    c5c = sorted(set((c, k.split(":", 1)[1]) for (c, k) in stats if k.startswith("c5-")))
    print("- C5 relocated ctx fields of collecting rows (term fingerprint at the call and the return): %s" %
          ("; ".join("%s %s: boxed at a call that collected %d, moved same term %d (of them weak %d), kept outside the evacuated block %d, undecided %d, unread %d" %
                     (c, f, c5k(c, "boxed-collected", f), c5k(c, "relocated", f), c5k(c, "relocated-weak", f),
                      c5k(c, "kept", f), c5k(c, "undecided", f), c5k(c, "unread", f)) for c, f in c5c) or "none"))
    print("- ROWPRE-NONDEGENERATE witnesses (applyMfa: RowSem pre holds and the call returned through beamc_xret): %d" %
          stats[("rowpre", "witness")])
    print("- C10 restores checked %d (undecided %d, slot reused by then %d, frames left another way %d)" % (stats[("c10-restore", "n")], stats[("c10-restore", "undecided")], stats[("c10-restore", "slot reused")], abandoned))
    for c in sorted(set(k[0] for k in stats) - {"c10-restore"}):
        n = stats[(c, "events")]
        bad = sum(len(v) for k, v in fails.items() if k[0] == c and "v2" not in k[1])
        print("- %-22s events %6d  no-return %4d  hard-failures %d  csr-moved-as-root %d  c9-results %d (undecided %d)  c11 %d  c10-roots %d (moved %d, of them weak %d, kept outside the evacuated block %d, undecided %d)" % (c, n, noret[c], bad, stats[(c, "csr-moved-root")], stats[(c, "c9-checked")], stats[(c, "c9-undecided")], stats[(c, "c11-checked")], stats[(c, "c10-roots")], stats[(c, "c10-moved")], stats[(c, "c10-moved-weak")], stats[(c, "c10-kept")], stats[(c, "c10-undecided")]))
    c18_calls = sum(v for k, v in stats.items() if k[1] == "c18-calls")
    c18_rw = sum(v for k, v in stats.items() if k[1] == "c18-root-write-calls")
    print("- C18 total: calls compared %d; root-slot writes in %d calls, %d words" %
          (c18_calls, c18_rw, sum(v for k, v in stats.items() if k[1] == "c18-root-writes")))
    if not c18_calls:
        # no call compared is a probe failure, not a pass (run.sh turns this line into an error)
        print("C18 compared no call: probe error")
    for c in sorted(set(k[0] for k in stats if k[1].startswith("c18-"))):
        print("- C18 %-18s calls %d  stack words compared %d  root-slot writes %d (in %d calls)  undecided %d  truncated %d  chain-incomplete %d  red %d" %
              (c, stats[(c, "c18-calls")], stats[(c, "c18-words")], stats[(c, "c18-root-writes")], stats[(c, "c18-root-write-calls")], stats[(c, "c18-undecided")],
               stats[(c, "c18-truncated")], stats[(c, "c18-chain-incomplete")], len(fails.get((c, "C18 RtWritable"), []))))
        stops = sorted((k[1][len("c18-stop:"):], v) for k, v in stats.items() if k[0] == c and k[1].startswith("c18-stop:"))
        if stops:
            print("  C18 %s frame walks stopped early: %s" % (c, ", ".join("%s %d" % sv for sv in stops)))
    c24 = lambda k: sum(v for (cc, kk), v in stats.items() if kk == k)
    print("- C24 heap-align: returns %d, heap moved %d, entered misaligned %d, failures %d" % (
        sum(stats[(c, "events")] - noret[c] for c in set(k[0] for k in stats)),
        c24("C24 heap moved"), c24("C24 entered misaligned"),
        sum(len(v) for k, v in fails.items() if k[1] == "C24 heap-align")))
    print("  C24 per callee (returns / heap moved): " + ", ".join(
        "%s %d/%d" % (c, stats[(c, "events")] - noret[c], stats[(c, "C24 heap moved")])
        for c in sorted(set(k[0] for k in stats) - {"c10-restore"})))
    nc = sorted({k for k, v in R.items() if not v["collects"]} | NC_EXTRA)
    for c in nc:
        print("- C28 nc-view %-10s calls %d, checked %d (undecided %d), heap register moved %d, view words compared %d, binaries %d (%d bytes), message chunks %d, persistent_term slabs %d (retired %d), MSO entries heap %d / old %d / chunk %d / slab %d (boxed-Vec chunks %d), failures %d" % (
            c, stats[(c, "events")], stats[(c, "c28")], stats[(c, "c28-undecided")], stats[(c, "c28-hp-moved")],
            stats[(c, "c28-words")], stats[(c, "c28-bins")], stats[(c, "c28-bin-bytes")], stats[(c, "c28-msg-chunks")],
            stats[(c, "c28-pterm")] + stats[(c, "c28-pterm-retired")], stats[(c, "c28-pterm-retired")],
            stats[(c, "c28-mso-heap")], stats[(c, "c28-mso-old")], stats[(c, "c28-mso-chunk")], stats[(c, "c28-mso-pterm")], stats[(c, "c28-mso-chunk_many")],
            len(fails.get((c, "C28 GATE nc-view"), []))))
    # C30 (U-RT-SEPARATED-LITERALS): the literal areas at the first beamrt_call_xentry (measured
    # words, apart) and at every probed return; with --litareas a run that measured no literal word,
    # or left the entry or a return undecided, is a probe error (run.sh / twin.sh)
    if c30e is not None:
        c30_check(c30e["lit"], c30e["regions"], c30e["off"], stats,
                  lambda cl, msg: fails[("c30-entry", cl)].append((0, "beamrt_call_xentry", msg)), "c30-entry")
        n30 = sum(v for k, v in stats.items() if k[1] == "c30" and k[0] != "c30-entry")
        u30 = sum(v for k, v in stats.items() if k[1] == "c30-undecided")
        w = c30e["words"]
        print("- C30 literal areas %s: words read %d (differ %d, unread %d); apart at the first beamrt_call_xentry %s, at %d returns (undecided %d), proc.off blocks compared %d; failures %d" % (
            ", ".join("%s [%#x, %#x)" % (k, v[0], v[1]) for k, v in sorted(c30e["lit"].items())), w[0], w[1], w[2],
            "checked" if stats[("c30-entry", "c30")] else "undecided", n30, u30,
            sum(v for k, v in stats.items() if k[1] == "c30-off-blocks"),
            sum(len(v) for k, v in fails.items() if k[1].startswith("C30"))))
        if w[1]:
            fails[("c30-entry", "C30 GATE literal words")].append((0, "beamrt_call_xentry", "%d words of the literal areas differ from the decoded areas" % w[1]))
    if "--litareas" in sys.argv:
        if c30e is None:
            print("C30 not observed: probe error (no beamrt_call_xentry record)")
        elif not c30e["words"][0] or c30e["words"][2] or not stats[("c30-entry", "c30")] or \
                sum(v for k, v in stats.items() if k[1] == "c30-undecided"):
            print("C30 not observed: probe error (words read %d, unread %d, entry %s, undecided returns %d)" % (
                c30e["words"][0], c30e["words"][2], "checked" if stats[("c30-entry", "c30")] else "undecided",
                sum(v for k, v in stats.items() if k[1] == "c30-undecided" and k[0] != "c30-entry")))
    # C31 (U-RT-SEPARATED): the reachable off-heap binaries at every probed return; sfrows
    # (`--entity-rows`) must check at least one binary and sfstatic (`--static-bins`) one static
    # (embedded-file) binary, with no return undecided, else a probe error (run.sh)
    g31 = lambda k: sum(v for kk, v in stats.items() if kk[1] == k)
    print("- C31 off-heap binaries (BinsInMem / BinsSeparated): returns checked %d (undecided %d), binaries checked %d, of them static (embedded file, BlobOwner::Static) %d; failures %d" % (
        g31("c31"), g31("c31-undecided"), g31("c31-bins"), g31("c31-static"),
        sum(len(v) for k, v in fails.items() if k[1].startswith("C31"))))
    if ("--entity-rows" in sys.argv and (not g31("c31-bins") or g31("c31-undecided"))) or \
            ("--static-bins" in sys.argv and (not g31("c31-static") or g31("c31-undecided"))):
        print("C31 not observed: probe error (binaries %d, static %d, undecided returns %d)" % (g31("c31-bins"), g31("c31-static"), g31("c31-undecided")))
    # C33 (RowSat's stackTop / stackLo): sfrows must check a stack growth and a call its process was
    # switched out in (the two that could move a stack), with no return undecided, else a probe error
    grown = stats[("grow", "c33")]
    print("- C33 RowSat stackTop / stackLo kept: returns checked %d (undecided %d), of them stack growths %d, calls the process was switched out in %d; SP read from ctx.saved_sp %d times (in a helper's body); failures %d" % (
        g31("c33"), g31("c33-undecided"), grown, g31("c33-switched"), g31("c33-saved-sp"), sum(len(v) for k, v in fails.items() if k[1].startswith("C33"))))
    if "--entity-rows" in sys.argv and (not grown or not g31("c33-switched") or g31("c33-undecided")):
        print("C33 not observed: probe error (stack growths %d, calls switched out in %d, undecided returns %d)" % (grown, g31("c33-switched"), g31("c33-undecided")))
    # C1 / C2 / C4 / C5 on every row: sfrows and sfrecv must reach the entries of `others` they call
    frames = {c: stats[(c, "frame")] for c in sorted(set(R) | set(others))}
    print("- FRAME (C1 / C2 / C4 / C5) returns checked: %s" % ", ".join("%s %d" % kv for kv in frames.items()))
    want = ((set(R) | set(others)) - {"rt.RecvNext"} if "--entity-rows" in sys.argv else
            {c for c in others if c.startswith("rt.Recv")} if "--recv-rows" in sys.argv else set())
    if any(not frames[c] for c in want):
        print("FRAME not observed: probe error (no return of %s)" % ", ".join(sorted(c for c in want if not frames[c])))
    # sfrows compares every clause of OBSERVED; sfrecv leaves none undecided (it raises, makes a fun, .. or not)
    if "--entity-rows" in sys.argv or "--recv-rows" in sys.argv:
        blind = not_observed(stats, "--entity-rows" in sys.argv)
        blind += root_stack_held(stats) + walk_cut(stats)
        if "--entity-rows" in sys.argv:
            blind += ["C5 no term moved in a live x register of %s" % c for c in X_LIVE if not x_live_moved(stats, c)]
        if blind:
            print("GATED not observed: probe error (%s)" % "; ".join(blind))
    print("- " + c36_line(stats))
    c35 = lambda k: stats[("thunk.bifDirect", k)] + stats[("thunk.applyMfaPacked", k)]
    print("- C35 builtin entries: direct %d, packed %d; undecided %d; %s %d; failures %d" % (
        stats[("thunk.bifDirect", "c35")], stats[("thunk.applyMfaPacked", "c35")], c35("c35-undecided"),
        "not as a certified image has them (red)" if "--certified-image" in sys.argv else "not as a certified image would have them (counted)",
        c35("c35-outside"), sum(len(v) for k, v in fails.items() if k[1].startswith("C35"))))
    if "--certified-image" in sys.argv:  # its value: the thunk the program is there to call, or `any`
        entry = sys.argv[sys.argv.index("--certified-image") + 1]
        seen = c35("c35") if entry == "any" else stats[({"direct": "thunk.bifDirect", "packed": "thunk.applyMfaPacked"}[entry], "c35")]
        if not seen or c35("c35-undecided"):
            print("C35 not observed: probe error (%s entry: decided %d; undecided %d)" % (entry, seen, c35("c35-undecided")))
    # C34 (the receive rows): sfrecv (`--recv-rows`) must reach every case of C34_NEED, none undecided
    print("- C34 receive rows (queue moved as MailboxW's operation, result): %s; undecided %d, failures %d" % (
        ", ".join("%s %d" % (r[3:], stats[(r, "c34")]) for r in ("rt.RecvPeek", "rt.RecvNext", "rt.RecvRemove", "rt.RecvWait")),
        g31("c34-undecided"), sum(len(v) for k, v in fails.items() if k[1].startswith("C34"))))
    c34d = sorted((c[3:], k[4:], v) for (c, k), v in stats.items() if k.startswith("c34-") and not k.startswith("c34-row:") and k != "c34-undecided")
    if c34d:
        print("- C34 cases: %s" % ", ".join("%s %s %d" % x for x in c34d))
    for (c, k), v in sorted(stats.items()):
        if k.startswith("c34-row:"):
            print("- C34 no step in the rows before #1947 / #2160: %s: %s: %d (first: event %s)" % (c[3:], k[8:], v, C34_FIRST.get(k[8:])))
    if "--recv-rows" in sys.argv:
        c34m = [(c or "any call", k) for c, k in C34_NEED if not (stats[(c, k)] if c else g31(k))]
        if c34m or g31("c34-undecided"):
            print("C34 not observed: probe error (undecided %d, not reached: %s)" % (g31("c34-undecided"), "; ".join("%s %s" % k for k in c34m) or "none"))
    # C29 (U-RT-BIFCMP): every BifCmp call decided against compareTerm / exactEq where the model
    # defines it; the run must decide each answer (lt, eq, gt; equal, not equal) on both paths of
    # the thunk, or C29 is a probe error (run.sh), never an empty green
    tc = [c for c, v in R.items() if v["sem"] == "termCmp"]
    for c in tc:
        g = lambda k: stats[(c, k)]
        print("- C29 termCmp %-10s calls %d: order %d (lt %d, eq %d, gt %d, undecided %d), exact %d (eq %d, ne %d, undecided %d), "
              "slow path %d, operands FullRepr %d (undecided %d), stack bytes compared %d (undecided %d), ctx undecided %d, failures %d" % (
                  c, g("events") - noret[c], g("c29-order"), g("c29-order-lt"), g("c29-order-eq"), g("c29-order-gt"), g("c29-order-undecided"),
                  g("c29-exact"), g("c29-exact-eq"), g("c29-exact-ne"), g("c29-exact-undecided"), g("c29-slow"),
                  g("c29-repr-ok"), g("c29-repr-undecided"), g("c29-stack-bytes"), g("c29-stack-undecided"), g("c29-ctx-undecided"),
                  sum(len(v) for k, v in fails.items() if k[0] == c and k[1].startswith("C29"))))
    if "--entity-rows" in sys.argv:
        g = lambda k: sum(stats[(c, k)] for c in tc)
        need = ["c29-order-lt", "c29-order-eq", "c29-order-gt", "c29-exact-eq", "c29-exact-ne", "c29-slow"]
        # two maps of one size, flat and HAMT, equal and unequal
        two = ["c29-map-exact-flat-eq", "c29-map-exact-flat-ne", "c29-map-exact-hamt-eq", "c29-map-exact-hamt-ne",
               "c29-map-order-flat-eq", "c29-map-order-hamt-eq"]
        print("- C29 two maps of one size: %s" % ", ".join("%s %d" % (k[8:], g(k)) for k in two))
        need += two
        missing = [k[4:] for k in need if not g(k)]
        if not tc:
            print("C29 not observed: probe error (rows.json has no termCmp row)")
        elif missing or g("c29-undecided(no operands)") or g("c29-repr-undecided") or g("c29-stack-undecided") or g("c29-ctx-undecided"):
            print("C29 not observed: probe error (%s)" % ", ".join(missing + [k for k in ("c29-undecided(no operands)", "c29-repr-undecided", "c29-stack-undecided", "c29-ctx-undecided") if g(k)]))
    # argument rows (K2 `ARG_ADMITTED`): calls decided per row; sfrows (`--entity-rows`) must reach
    # every row with no call undecided, else a probe error (run.sh)
    if not argrows:
        print("- argument rows (ARG_ADMITTED): none in table.rs")
    else:
        print("- argument rows (ARG_ADMITTED %d): calls checked (C11, F1, C9 arguments and result): %s; undecided %d" % (
            len(argrows), ", ".join("%s %d" % kv for kv in sorted(argrow_n.items()) if kv[0] != "undecided") or "none",
            argrow_n["undecided"]))
        if "--entity-rows" in sys.argv:
            hit = {int(k.split(" ")[0]) for k in argrow_n if k != "undecided"}
            missing = [str(i) for i in range(len(argrows)) if i not in hit]
            if missing or argrow_n["undecided"]:
                print("ARG rows not observed: probe error (rows %s not reached, %d calls undecided)" % (", ".join(missing) or "none", argrow_n["undecided"]))
    if "--map-sides" in sys.argv:
        with open(sys.argv[sys.argv.index("--map-sides") + 1], "w") as o:
            o.write("".join(l + "\n" for l in c32_sides))
        c32 = lambda what, k, adm: stats[("c32", "%s-%s-%d" % (what, k, adm))]
        print("- C32 terms with a map to judge: CallRt Raise reasons %d, CallRt BifCmp operands %d, of calls that did not return %d" %
              (stats[("c32", "of-CallRt Raise")], stats[("c32", "of-CallRt BifCmp")], stats[("c32", "no-return")]))
        n_und = {adm: stats[("c32", "undecided-%d" % adm)] for adm in (True, False)}
        print("- C32 terms not read in full (undecided): at admitted rows %d, at others %d (%s)" % (n_und[True], n_und[False], "; ".join(c32_und) or "-"))
        print("- C32 maps at runtime calls (well-formedness: mapwf.py): arguments of admitted rows flat %d, hamt %d; of others flat %d, hamt %d; results of admitted rows flat %d, hamt %d; of others flat %d, hamt %d; calls of unknown arity %d" %
              (tuple(c32(w, k, adm) for w in ("arg", "result") for adm in (True, False) for k in ("flatmap", "hamtmap")) + (stats[("c32", "arity-unknown")],)))
        for l in c32_missing(stats):
            print("C32 not observed: %s (probe error)" % l)
    if fr is None:
        print("C9 not checked: rows.json has no `fullRepr` (re-export it with RowExport.lean)")
    else:
        # maps: sfrows must decode and accept a flat and a HAMT map result (`map_rows/0`; run.sh
        # stops on "not observed", a probe error); another corpus only reports the counts
        n_map = {k: sum(v for kk, v in stats.items() if kk[1] == "c9-" + k) for k in ("flatmap", "hamtmap")}
        print("- C9 map results decoded and accepted: flatmap %d, hamtmap %d" % (n_map["flatmap"], n_map["hamtmap"]))
        if any(c in fr["fullRepr"] and not n_map[k] for k, c in (("flatmap", "flatMap"), ("hamtmap", "hamtMap"))):
            print("C9 map not observed")
        # U-RT-REF-PORT: the run must decode at least one reference and one port result against
        # their constructors; none decoded is a probe failure (run.sh), never an empty green
        n_ref = sum(v for k, v in stats.items() if k[1] == "c9-ref")
        n_port = sum(v for k, v in stats.items() if k[1] == "c9-port")
        print("- C9 ref / port results decoded and accepted: ref %d, port %d" % (n_ref, n_port))
        print("- C9 other entity results accepted: " + ", ".join("%s %d" % (k, sum(v for kk, v in stats.items() if kk[1] == "c9-" + k))
                                                         for k in ENTITY_KINDS if k != "ref"))
        # the collection half: a reference a collection moved, its words compared (C21)
        n_ref_gc = sum(v for k, v in stats.items() if k[1] == "c21-ref-moved")
        print("- C21 roots holding a two-word reference moved by a collection, compared on its words: %d" % n_ref_gc)
        has_ref = "ref" in fr["fullRepr"] or ("entity" in fr["fullRepr"] and "ref2" in fr.get("entityAt", []))
        if (has_ref and not (n_ref and n_ref_gc)) or ("port" in fr["fullRepr"] and not n_port):
            print("C9 ref/port not observed: probe error")
        held = moved_kinds(stats)
        print("- C21 moved roots by what they hold, compared by content: %s; by kind and size only: %d" %
              (", ".join("%s %d" % (name, held[k]) for k, name in KINDS.items()), held["~"]))
        if "--entity-rows" in sys.argv and not all(held[k] for k in KINDS):
            print("C21 kinds not observed: probe error (%s)" % ", ".join(name for k, name in KINDS.items() if not held[k]))
        # FULLREPR entities (`--entity-rows`, run.sh's sfrows workload only: a real boot such as
        # hello88 builds no four-word or external identities): every EntityAt layout the
        # constructors cover must be decoded and accepted at least once (sfrows:entity_rows/0);
        # none is a probe failure, never an empty green
        if "--entity-rows" in sys.argv and "entity" in fr["fullRepr"]:
            missing = [k for k, c in ENTITY_KINDS.items() if k != "ref" and c in fr.get("entityAt", [])
                       and not sum(v for kk, v in stats.items() if kk[1] == "c9-" + k)]
            if missing:
                print("C9 entity kinds not observed: probe error (%s)" % ", ".join(missing))
        adm = collections.Counter()
        for k, v in stats.items():
            if k[1].startswith("c9-admitted:"):
                adm[k[1][len("c9-admitted:"):]] += v
        n_adm = sum(adm.values())
        print("- C9 R-RT-BIF-APPLYFREE: admitted builtins' results checked %d (%s)" % (
            n_adm, ", ".join("%s %d" % kv for kv in sorted(adm.items()))))
        n_und = sum(v for k, v in stats.items() if k[1] == "c9-applyfree-undecided")
        print("- C9 R-RT-BIF-APPLYFREE: export funs in admitted results whose names were not read: %d" % n_und)
        if not n_adm or n_und:
            print("C9 admitted results not observed: probe error")
        # C7 (THUNK-RETURN's grow clause): the run must check at least one grow call that returned
        # and one that ended the process (sfrows:stack_exit_rows/0), else a probe error (run.sh)
        n_c7 = sum(v for k, v in stats.items() if k[1] == "c7")
        n_c7x = sum(v for k, v in stats.items() if k[1] == "c7-exhausted")
        print("- C7 grow calls checked: returned %d, exhausted (no return) %d" % (n_c7, n_c7x))
        if not (n_c7 and n_c7x):
            print("C7 grow not observed: probe error")
    for (c, cl), lst in sorted(fails.items()):
        print("\n## %s / %s: %d" % (c, cl, len(lst)))
        for eid, site, msg in lst[:maxp]:
            print("  #%d at %s: %s" % (eid, site, msg))
    # C12 (exit signals as the environment's end): (a) every pending exit is set inside
    # fetch_signals: a change of pending_exit between two fetches, or a consumed pending exit no
    # fetch set, fails unless its caller is a scoped end (grow's system_limit: STACK-EXIT);
    # (b) a killed compiled process's last runtime entry is a row that suspends (RT_ENTRIES
    # `suspends: true`, read from table.rs; not checked while there is no RT_ENTRIES).
    # A dispatch thunk's call suspends when its row or the builtin behind it does
    # (call_suspends(t, b) = t.suspends || b.suspends, P1 12-15): an admitted builtin does if
    # the ADMITTED row's `pauses` is not `Never`, any other builtin (or one this check cannot name) has no row
    # and counts as suspending.
    c12b = {"suspends": 0, "other": 0, "not_compiled": 0}
    def builtin_of(c):
        x = c.get("last_arg")
        if x is None:
            return None
        if c["last_entry"] == "CallBifDirect":
            return dbif.get((x & 0xFFFFFFFF) >> 20)
        m, f, n = x & 0xFFFF, (x >> 16) & 0xFFFF, (x >> 32) & 0xFFFF
        return "%s:%s/%d" % (atoms[m], atoms[f], n) if atoms and m < len(atoms) and f < len(atoms) else None
    dispatch = ("CallBifDirect", "ApplyMfaPacked", "ApplyMfa", "ApplyFun")
    for c in c12_sets:
        if c.get("last_entry") is None:
            c12b["not_compiled"] += 1
        elif susp is None:
            pass
        elif c["last_entry"] in susp:
            c12b["suspends"] += 1
        elif c["last_entry"] in dispatch and admitted.get(builtin_of(c), True):
            # the builtin's row says suspends, or it has no row (or is not named): suspends
            c12b["suspends"] += 1
            stats[("c12", "admitted-suspends" if admitted.get(builtin_of(c)) else "builtin-suspends")] += 1
        else:
            c12b["other"] += 1
            fails[("c12", "C12b killed outside a suspending entry")].append(
                (0, "", "process %d: last runtime entry %s%s is not a suspends row (RT_ENTRIES: %s); taken in %s" %
                 (c["pid"], c["last_entry"], " (" + str(builtin_of(c)) + ", admitted)" if c["last_entry"] in dispatch else "",
                  ",".join(sorted(susp)), c.get("caller"))))
    for b in c12_between:
        bt = b.get("bt", "")
        # STACK-EXIT: grow's own system_limit only (the pending reason is the atom system_limit,
        # preassigned id 17: an immediate atom word in the PendingExit bytes)
        sl = struct.pack("<Q", (17 << 6) | 0x0B).hex()
        if ("grow_stack" in bt or "stack_exhausted" in bt) and sl in (b.get("pe") or ""):
            stats[("c12", "stack-exit")] += 1
            continue
        frames = [l.split(" in ")[-1].split(" (")[0] for l in bt.splitlines() if l.startswith("#")][:6]
        fails[("c12", "C12a pending exit set outside fetch_signals")].append(
            (0, "", "process %d%s: %s" % (b["pid"], " consumed at " + b["consumed_at"] if b.get("consumed_at") else "", " <- ".join(frames))))
    rm = next((e["meta_ret_misses"] for e in evs_all if "meta_ret_misses" in e), None)
    if rm:
        print("- return breakpoints hit with no call to pair (top sites): " + ", ".join("%s %d" % kv for kv in rm.items()))
    c12_meta = next((e["meta_c12"] for e in evs_all if "meta_c12" in e), None)
    if c12_meta is None:
        print("- C12 not armed (no meta_c12: the probe predates C12 or its layout lacks pending_exit / id)")
    elif not c12_sets and not c12_between:
        print("- C12: no exit observed (fetch_signals breakpoints: %d)" % c12_meta.get("fetch", 0))
    if c12_sets or c12_between:
        print("- C12 exits set in fetch_signals %d (callers %s); set elsewhere %d (stack-exit %d); killed compiled processes: last entry suspends %d (of them through an admitted builtin that yields part-way %d, a builtin without a row %d), other %d, not compiled %d%s" %
              (len(c12_sets), dict(collections.Counter(c.get("caller") for c in c12_sets)), len(c12_between), stats[("c12", "stack-exit")],
               c12b["suspends"], stats[("c12", "admitted-suspends")], stats[("c12", "builtin-suspends")], c12b["other"], c12b["not_compiled"], "" if susp is not None else " (C12b not checked: no RT_ENTRIES in table.rs)"))
    print("- C11 admitted builtins that yield part-way (calls switched out, of them with a signal fetch meanwhile): %s; processes ended by an exit meanwhile: %d" %
          (", ".join("%s %d (%d)" % (m, n, d) for m, (n, d) in sorted(yielded.items())) or "none", stats[("c12", "admitted-suspends")]))
    if "--entity-rows" in sys.argv:
        for l in yielding_missing(admitted, yielded, stats[("c12", "admitted-suspends")]):
            print("C11 not observed: %s (probe error)" % l)
    # The per-row exit clause (R-RT-FETCH, Front C's NO-EXIT-SIGNAL lift, 12-18 12:58), A1: a call
    # of a certified runtime entry (Yield, Raise, ApplyMfaPacked, ...) entered with no pending exit
    # that returns to compiled code returns with no pending exit. Yield: the scheduler's
    # `prepare_slice` fetches the signals and finalizes a process with an exit pending. Raise
    # fetches nothing. ApplyMfaPacked: for the admitted builtins only (none of them fetches
    # signals, R-RT-ROW-DATA's fetch_local reading; one that yields part-way returns BLOCK to the scheduler,
    # whose `prepare_slice` fetches and finalizes); `collect_at_call` fetches nothing, so
    # `resolve_mfa_impl`'s pending check stops only an exit pending at the entry, outside A1.
    # Known counterexample, not admitted: erlang:suspend_process/2 fetches signals (`bif.rs`
    # `suspend_process`) and can return to compiled code with an exit pending; the probe checks
    # every call, so a corpus that reaches it turns A1 red, as it should. A2, observed only:
    # RecvPeek's fast path may return with an exit pending (`asm_ctx.rs`; not a certified row).
    # bifDirect: the admitted builtins fetch nothing; a trapping one goes through the scheduler as above.
    # GcAlloc and MakeFun allocate / collect and fetch nothing; ApplyFun enters a local closure or an
    # export resolved through the ApplyMfa helper; the other rows: `exit_check`.
    EXIT_ROWS = sorted((set(R) | set(others)) - {"rt.RecvPeek"})
    xc = collections.Counter()
    for e in evs:
        exit_check(e, xc, lambda cl, msg: fails[("exit", cl)].append((e["id"], e.get("site", ""), msg)))
    # the kill samples A1 relies on: an exit fetch_signals set during a call of the row (C12's
    # record: the process's last runtime entry is the row's thunk) and the process's last call
    # event is of that row and did not return (the process ended inside it)
    # (the packed thunk resolves through the ApplyMfa helper, the last entry C12 records for it)
    ROW_KEY = {"rt.Yield": ("Yield",), "thunk.applyMfaPacked": ("ApplyMfaPacked", "ApplyMfa"), "rt.Raise": ("Raise",),
               "thunk.bifDirect": ("CallBifDirect",), "rt.GcAlloc": ("GcAlloc",), "rt.MakeFun": ("MakeFun",),
               "rt.ApplyFun": ("ApplyFun", "ApplyMfa")}
    last_ev = {}
    for e in evs:
        pid = e["pre"].get("pid")
        if pid is not None and (pid not in last_ev or e["id"] > last_ev[pid]["id"]):
            last_ev[pid] = e
    for cs in c12_sets:
        e = last_ev.get(cs.get("pid"))
        if e is not None and e["callee"] in EXIT_ROWS and cs.get("last_entry") in ROW_KEY.get(e["callee"], ()) and e["post"] is None:
            xc[(e["callee"], "killed-in-call")] += 1
    # the counter is live: the run's fetch_signals calls (the largest per-process count seen)
    fmax = collections.Counter()
    for x in evs:
        for side in (x["pre"], x["post"]):
            if side is not None and side.get("pid") is not None:
                fmax[side["pid"]] = max(fmax[side["pid"]], side.get("fetches") or 0)
    nfetch = sum(fmax.values())
    f1u = f1.pop("(undecided)", 0)
    print("- F1 fetch_local (R-RT-FETCH-LOCAL): admitted fetch_local builtin calls checked %d (%s), undecided %d (no fetch count), fetch_signals inside any of them: %d (fetch_signals counted in the run: %d)" %
          (sum(f1.values()), ", ".join("%s %d" % kv for kv in sorted(f1.items())) or "none", f1u,
           sum(len(v) for k, v in fails.items() if k[1].startswith("F1 ")), nfetch))
    # never an empty green: no admitted call checked, a call not decided, or a dead counter
    if not f1 or f1u or not nfetch:
        print("F1 not observed: %s (probe error)" % ("no admitted fetch_local call checked" if not f1 else
              "%d calls without a fetch count" % f1u if f1u else "no fetch_signals counted"))
    if not any(e["pre"].get("pe") is not None for e in evs):
        print("- exit clause A1 not checked: no pending_exit read (the layout lacks it)")
    else:
        print("- exit clause A1 (every probed row entered with no pending exit, returned with none): %s; A2 RecvPeek returned with an exit pending (observed): %d" %
              ("; ".join("%s checked %d, ended in the call %d (of them an exit fetch_signals set inside that call %d), entered with an exit pending %d, unread %d" %
                         (c, xc[(c, "checked")], xc[(c, "ended-in-call")], xc[(c, "killed-in-call")], xc[(c, "entered-pending")], xc[(c, "unread")]) for c in EXIT_ROWS),
               sum(v for (c, k), v in xc.items() if k == "returned-pending")))
    # sfrows (`--entity-rows`) returns from every row but RecvNext, sfrecv (`--recv-rows`) from the receive rows
    # a certified image: the thunk its program is there to call returns to compiled code (halt/2 of twinlit does, too)
    certified = "--certified-image" in sys.argv
    if certified:
        want = want | {"direct": {"thunk.bifDirect"}, "packed": {"thunk.applyMfaPacked"}}.get(sys.argv[sys.argv.index("--certified-image") + 1], set())
    blind = exit_blind(xc, want - {"rt.RecvPeek"}) if want or certified else []
    if blind:
        print("A1 not observed: probe error (%s)" % "; ".join(blind))
    for k in sorted(k for k in fails if k[0] == "exit"):
        print("## exit / %s: %d" % (k[1], len(fails[k])))
        for eid, site, msg in fails[k][:maxp]:
            print("  #%s %s" % (eid, msg))
    for k in sorted(k for k in fails if k[0] == "c12"):
        print("## c12 / %s: %d" % (k[1], len(fails[k])))
        for eid, site, msg in fails[k][:maxp]:
            print("  %s" % msg)
    print("- C11 admitted builtins (ADMITTED): %d; signal functions probed: %s" %
          (len(admitted), ", ".join(sigfuns) if sigfuns else "none (signals unmeasured)"))
    hard = sum(len(v) for k, v in fails.items() if "v2" not in k[1])
    gate = sum(len(v) for k, v in fails.items() if is_gate(k[1]))
    if gate:
        # 4: a gate clause failed: red in report mode too
        sys.exit(4)
    # 3: some clause failed (report mode turns only this into a warning); any other non-zero
    # exit is the checker itself failing.
    sys.exit(3 if hard else 0)

if __name__ == "__main__":
    main()
