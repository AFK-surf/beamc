"""gdb -q -batch -x layout.py <exe linked with a runtime built with debug info>   (env LAYOUT_OUT)
The byte offsets C10 reads from a `Process` (whose first field is its `ProcessCtx`, `from_ctx`):
the young block's pointer and size, the old block's `Option` tag and pointer and size. Type layout
does not depend on debug info, so the offsets hold for the same source built without it (the
build `run.sh` probes)."""
import gdb, json, os

def field(t, name):
    for f in t.strip_typedefs().fields():
        if f.name == name:
            return f
    raise SystemExit("layout: no field %s in %s" % (name, t))

def path(t, names):
    off = 0
    for n in names:
        f = field(t, n)
        off += f.bitpos // 8
        t = f.type
    return off, t

P = gdb.lookup_type("beamrt::process::Process")
heap, H = path(P, ["heap"])
yptr, _ = path(H, ["young", "allocation", "value", "ptr"])
ywords, _ = path(H, ["young", "allocation", "value", "words"])
old, O = path(H, ["old"])
some = field(O, "Some")
# the tag C10 reads must be a word of its own: no niche, the payload after it
blk = gdb.lookup_type("beamrt::heap::Block")
if not (O.strip_typedefs().sizeof >= blk.sizeof + 8 and some.bitpos // 8 + field(some.type, "__0").bitpos // 8 >= 8):
    raise SystemExit("layout: Option<Block> has no separate tag word (niche layout); C10 cannot read the old block")
optr, _ = path(some.type, ["__0", "allocation", "value", "ptr"])
owords, _ = path(some.type, ["__0", "allocation", "value", "words"])
out = {"young_ptr": heap + yptr, "young_words": heap + ywords, "old_tag": heap + old,
       "old_ptr": heap + old + some.bitpos // 8 + optr, "old_words": heap + old + some.bitpos // 8 + owords}
json.dump(out, open(os.environ.get("LAYOUT_OUT", "layout.json"), "w"))
print("LAYOUT", out)

# SF rt-rows (§6 of the runtime-entry table design): more Process words, read at every result-row
# call's entry and return; the dynamic atom count's place inside beamrt::atom::TABLE.
def vec_len_off(t):
    """Offset of `len` inside a Vec<T>."""
    return field(t, "len").bitpos // 8

def find_path(t, pred, depth=0, seen=None):
    """First field path from t (through structs, unions, enum variants) to a type satisfying pred."""
    t = t.strip_typedefs()
    if depth > 12 or t.code not in (gdb.TYPE_CODE_STRUCT, gdb.TYPE_CODE_UNION):
        return None
    for f in t.fields():
        if f.bitpos is None or not hasattr(f, "type") or f.type is None:
            continue
        ft = f.type.strip_typedefs()
        if pred(ft):
            return [f.name], f.bitpos // 8, ft
        r = find_path(ft, pred, depth + 1)
        if r:
            return [f.name] + r[0], f.bitpos // 8 + r[1], r[2]
    return None

extra = {}
gc, _ = path(H, ["gc_count"]); extra["gc_count"] = heap + gc
for k, p in (("context_switches", ["context_switches"]), ("pending_exit", ["pending_exit"]),
             ("trap_exit", ["trap_exit"]), ("reductions", ["reductions"]), ("id", ["id"]),
             ("yield_reason", ["yield_reason"]), ("stack_lo", ["stack_lo"]), ("stack_hi", ["stack_hi"])):
    extra[k], _ = path(P, p)
mb, MB = path(P, ["mbox"]); extra["mbox_len"] = mb + field(MB, "len").bitpos // 8
dc, DC = path(P, ["dict"]); extra["dict_len"] = dc + field(DC, "len").bitpos // 8
mo, MO = path(P, ["monitors", "entries"]); extra["monitors_len"] = mo + vec_len_off(MO)
nm_, NM = path(P, ["name"]); extra["name"] = nm_; extra["name_bytes"] = NM.strip_typedefs().sizeof
pe = field(P, "pending_exit").type.strip_typedefs(); extra["pending_exit_bytes"] = pe.sizeof
try:
    tab = gdb.lookup_static_symbol("beamrt::atom::TABLE") or gdb.lookup_global_symbol("beamrt::atom::TABLE")
    r = find_path(tab.type, lambda t: t.name is not None and t.name.endswith("atom::Inner"))
    off_inner = r[1]; inner = r[2]
    nf = field(inner, "names")
    at = off_inner + nf.bitpos // 8
    extra["atoms_names_len"] = at + vec_len_off(nf.type.strip_typedefs())
    extra["atoms_names_ptr"] = at + find_path(nf.type, lambda t: t.code == gdb.TYPE_CODE_PTR)[1]
    extra["atoms_first_id"] = off_inner + field(inner, "first_id").bitpos // 8
    extra["atoms_table_sym"] = tab.linkage_name
    # the registered program names (`ProgramAtoms.names`, a boxed slice of `&'static str`), for
    # linkimage.py: the slice's pointer and length words
    r = find_path(tab.type, lambda t: t.name is not None and t.name.endswith("atom::ProgramAtoms"))
    nf = field(r[2], "names")
    box = nf.type.strip_typedefs()
    at = r[1] + nf.bitpos // 8
    extra["atoms_program_ptr"] = at + field(box, "data_ptr").bitpos // 8
    extra["atoms_program_len"] = at + field(box, "length").bitpos // 8
except Exception as e:
    extra["atoms_error"] = str(e)
# The two stores of a process's scope (xprobe.py, `tables`): how many entries each map of its ETS registry
# (`ets.rs` `Registry`) and its persistent_term snapshot (`pterm.rs` `Store.ptr`) hold. A `Process` points
# at its `Scope`, which has the registry in it and a `OnceLock` of a pointer to the `Store`.
is_ptr = lambda t: t.code == gdb.TYPE_CODE_PTR
sc, SC = path(P, ["scope"]); extra["scope"] = sc + find_path(SC, is_ptr)[1]
SCOPE = gdb.lookup_type("beamrt::scope::Scope")
at, T = path(SCOPE, ["tables"])
r = find_path(T, lambda t: t.name == "beamrt::ets::Registry")
for k in ("by_tid", "by_name", "by_owner"):
    f = field(r[2], k)
    m = find_path(f.type, lambda t: t.name is not None and t.name.endswith("raw::RawTableInner"))
    extra["ets_" + k] = at + r[1] + f.bitpos // 8 + m[1] + field(m[2], "items").bitpos // 8
at, T = path(SCOPE, ["terms", "store"])
once, box = field(T, "once"), field(T, "value")
extra["pterm_store"] = at + box.bitpos // 8 + find_path(box.type, is_ptr)[1]
state = find_path(once.type, lambda t: t.sizeof == 4)
if once.type.strip_typedefs().sizeof != 4 or state is None:
    raise SystemExit("layout: the state of %s is not a word" % once.type)
extra["pterm_store_once"] = at + once.bitpos // 8
STO = gdb.lookup_type("beamrt::ets::pterm::Store")
f = field(STO, "ptr")
extra["pterm_ptr"] = f.bitpos // 8 + find_path(f.type, is_ptr)[1]
extra["pterm_len"] = field(gdb.lookup_type("beamrt::ets::pterm::Snapshot"), "len").bitpos // 8
# C28 (R-RT-NC-VIEW): the rest of `proc.off` the heap view reads, and the binaries. The old
# block's allocated top, the fragment chains (each a `HeapFrag`, one `tail` pointer of a circular
# list of `MbufHeader`s), the survivor fragments (`Vec<HeapFrag>`) and the MSO list
# (`Vec<*mut u64>`, the heap cells of the refc binaries the process holds).
def vec_ptr_off(t):
    """Offset of the data pointer inside a Vec<T>."""
    r = find_path(t, lambda x: x.code == gdb.TYPE_CODE_PTR)
    if r is None:
        raise SystemExit("layout: no pointer inside %s" % t)
    return r[1]
try:
    extra["old_top"] = heap + path(H, ["old_top"])[0]
    for k in ("frags", "overflow"):
        o, T = path(H, [k])
        extra[k] = heap + o + field(T, "tail").bitpos // 8
    for k in ("survivors", "mso", "old_mso"):
        o, T = path(H, [k])
        T = T.strip_typedefs()
        extra[k + "_ptr"] = heap + o + vec_ptr_off(T)
        extra[k + "_len"] = heap + o + vec_len_off(T)
    # a Vec<*mut u64> on its own (a fragment chunk's `CompactFragMso` "many" Vec)
    _, VT = path(H, ["mso"])
    extra["vec_ptr"], extra["vec_len"] = vec_ptr_off(VT.strip_typedefs()), vec_len_off(VT.strip_typedefs())
    mb = gdb.lookup_type("beamrt::heap::MbufHeader")
    extra["mbuf_next"] = field(mb, "next").bitpos // 8
    extra["mbuf_used"] = field(mb, "used_words").bitpos // 8
    extra["mbuf_mso"] = field(mb, "mso").bitpos // 8
    extra["mbuf_hdr_bytes"] = mb.sizeof
    # the mailbox (`Process.mbox`, `MsgQueue`): `nodes` (ScanNode: term +0, next u32 +8) and the
    # `frags` HeapFrag of each node, walked as `MsgQueue::visit_messages` does
    mq, MQ = path(P, ["mbox"])
    for k in ("nodes", "frags"):
        f = field(MQ, k)
        extra["mbox_" + k + "_ptr"] = mq + f.bitpos // 8 + vec_ptr_off(f.type.strip_typedefs())
        extra["mbox_" + k + "_len"] = mq + f.bitpos // 8 + vec_len_off(f.type.strip_typedefs())
    sn = gdb.lookup_type("beamrt::mailbox::ScanNode")
    extra["scan_node_bytes"] = sn.sizeof
    extra["scan_node_next"] = field(sn, "next").bitpos // 8
    # C34: the scan state beside them (cursors and peeked lane u32, the lengths a word)
    for k in ("cur_prio", "cur_ord", "peeked", "peeked_next", "prio_len"):
        extra["mbox_" + k] = mq + field(MQ, k).bitpos // 8
    # C36 (procroots.py): the dictionary's slots, the links, the monitors, the runtime's root stack
    o, T = path(P, ["dict", "slots"])
    slot = field(T, "data_ptr").type.target()
    extra["dict_slots_ptr"], extra["dict_slots_len"] = (o + field(T, k).bitpos // 8 for k in ("data_ptr", "length"))
    entry = gdb.lookup_type("beamrt::process::MonEntry")
    for name, at, T in (("dict_slot", None, slot), ("link", ["links"], gdb.lookup_type("beamrt::process::Link")),
                        ("monitor", ["monitors", "entries"], entry), ("root", ["roots"], None)):
        if T is not None:
            extra[name + "_bytes"] = T.sizeof
        if at is not None:
            o, V = path(P, at)
            V = V.strip_typedefs()
            extra[name + "s_ptr"], extra[name + "s_len"] = o + vec_ptr_off(V), o + vec_len_off(V)
    for k in ("key", "value"):
        extra["dict_slot_" + k] = field(slot, k).bitpos // 8
    extra["link_peer"] = field(gdb.lookup_type("beamrt::process::Link"), "peer").bitpos // 8
    for kind, term in (("Out", "target"), ("In", "watcher")):
        v = field(entry, kind)
        for k, name in (("ref", "ref_id"), ("term", term)):
            extra["monitor_%s_%s" % (kind.lower(), k)] = (v.bitpos + field(v.type, name).bitpos) // 8
except Exception as e:
    extra["c28_error"] = str(e)
# C28 / C30 / C31: the persistent_term slabs a process may have borrowed a value from (`pterm.rs`
# `borrowable`; probe.py `pterm_tails`): what the process recorded, the entries of the current
# snapshot and the retired slabs. An `Option<SnapshotEntry>` slot keeps its tag in the niche of the
# `shares_value` bool (0 / 1: Some, 2: None): probe.py counts the Some slots against `Snapshot.len`.
def whole(t, name):
    if t.strip_typedefs().name != name:
        raise SystemExit("layout: %s where %s is expected" % (t, name))
    return t.strip_typedefs()
def futex(t):
    """Offset of the lock word of a std Mutex (0: free)."""
    f = field(field(t, "inner").type, "futex")
    if f.type.strip_typedefs().sizeof != 4:
        raise SystemExit("layout: the futex of %s is %s" % (t, f.type))
    return field(t, "inner").bitpos // 8 + f.bitpos // 8
CELL = gdb.lookup_type("beamrt::process::ProcCell")
if [f.bitpos for f in CELL.fields() if f.name != "sh"] != [0]:
    raise SystemExit("layout: a Process is not at the start of its ProcCell")
extra["literal_borrower"] = path(P, ["literal_borrower"])[0]
extra["literal_generation"] = path(CELL, ["sh", "literal_generation"])[0]
extra["pterm_writer"] = field(STO, "writer").bitpos // 8 + futex(field(STO, "writer").type)
SNAP, ENT = gdb.lookup_type("beamrt::ets::pterm::Snapshot"), gdb.lookup_type("beamrt::ets::pterm::SnapshotEntry")
slots = field(SNAP, "slots")
extra["pterm_slots_ptr"] = slots.bitpos // 8 + vec_ptr_off(slots.type)
extra["pterm_slots_len"] = slots.bitpos // 8 + vec_len_off(slots.type)
if gdb.lookup_type("core::option::Option<beamrt::ets::pterm::SnapshotEntry>").sizeof != ENT.sizeof:
    raise SystemExit("layout: Option<SnapshotEntry> has a tag word of its own")
extra["pterm_slot_bytes"] = ENT.sizeof
extra["pterm_slot_tag"] = field(ENT, "shares_value").bitpos // 8
def arc_slab(t):
    """(offset of the pointer in an Arc<PersistentSlab>, offset of the slab where it points)."""
    a = find_path(t, lambda x: x.code == gdb.TYPE_CODE_PTR)
    d = field(a[2].target(), "data")
    whole(d.type, "beamrt::ets::pterm::PersistentSlab")
    return a[1], d.bitpos // 8
f = field(ENT, "slab")
a, extra["pterm_arc_data"] = arc_slab(f.type)
extra["pterm_slot_slab"] = f.bitpos // 8 + a
# Once published, a writer can suspend before the last old slab reaches
# retired. Recover its pending retirement(s) as borrowable() does.
cleanup, opt = path(STO, ["writer", "data", "value", "cleanup"])
at, typ = path(opt, ["Some", "__0"])
cleanup_tag = field(opt, None)
if cleanup_tag.type.sizeof != 8 or cleanup_tag.bitpos != (at + path(typ, ["parity"])[0]) * 8:
    raise SystemExit("layout: unexpected cleanup discriminant")
extra["pterm_cleanup_tag"] = cleanup + cleanup_tag.bitpos // 8
extra["pterm_clear"] = cleanup + at + path(typ, ["clear"])[0]
old = field(typ, "old")
extra["pterm_old"] = cleanup + at + old.bitpos // 8 + find_path(old.type, is_ptr)[1]
removed = field(typ, "removed")
if removed.type.sizeof != 8:
    raise SystemExit("layout: Option<Arc<PersistentSlab>> has a separate tag")
extra["pterm_removed"] = cleanup + at + removed.bitpos // 8 + arc_slab(removed.type)[0]
RET, SLAB = gdb.lookup_type("beamrt::ets::pterm::RetiredSlab"), gdb.lookup_type("beamrt::ets::pterm::PersistentSlab")
f = field(RET, "slab")
extra["pterm_retired_slab"] = f.bitpos // 8 + arc_slab(f.type)[0]
extra["pterm_retired_gen_of"] = field(RET, "generation").bitpos // 8
extra["pterm_retired_bytes"] = RET.sizeof
for k in ("key", "value"):
    extra["pslab_" + k] = field(SLAB, k).bitpos // 8
rng = field(SLAB, "range")
extra["pslab_lo"], extra["pslab_hi"] = [rng.bitpos // 8 + field(rng.type, k).bitpos // 8 for k in ("__0", "__1")]
extra["pslab_tail"] = path(SLAB, ["storage", "tail"])[0]
ret, RETIRED = path(SCOPE, ["terms", "retired"])
extra["pterm_retired_lock"] = ret + futex(RETIRED)
v = path(RETIRED, ["data", "value"])
extra["pterm_retired_ptr"], extra["pterm_retired_len"] = ret + v[0] + vec_ptr_off(v[1]), ret + v[0] + vec_len_off(v[1])
extra["pterm_retired_gen"] = path(SCOPE, ["terms", "retired_gen"])[0]
# Which byte of a `MonEntry` tells its two kinds apart, and by which value, is the compiler's choice (a niche): gdb, which
# reads it from the debug info, is asked what each small tag stands for, on a stack of the program at its first instruction.
def monitor_tag():
    entry = gdb.lookup_type("beamrt::process::MonEntry")
    gdb.execute("starti", to_string=True)
    gdb.execute("set language rust")
    sp, seen = (int(gdb.parse_and_eval("$sp")) & (1 << 64) - 1) - 4096 & ~63, {}
    # Option<Cleanup> uses the third value of the Option<usize>
    # discriminant. Verify that against this compiler's debug info.
    for value, variant in enumerate(("Some", "Some", "None")):
        b = bytearray(opt.sizeof)
        off = cleanup_tag.bitpos // 8
        b[off:off + 8] = value.to_bytes(8, "little")
        gdb.selected_inferior().write_memory(sp, bytes(b))
        v = gdb.Value(sp).cast(opt.pointer()).dereference()
        field(v.type, variant)
    for at in range(entry.sizeof):
        for tag in range(4):
            b = bytearray(entry.sizeof)
            b[at] = tag
            gdb.selected_inferior().write_memory(sp, bytes(b))
            shown = str(gdb.Value(sp).cast(entry.pointer()).dereference())
            kind = [k for k in ("Out", "In") if "MonEntry::%s{" % k in shown.replace(" ", "")]
            seen.setdefault(at, {})[str(tag)] = kind[0].lower() if len(kind) == 1 else None
    gdb.execute("kill")
    tells = {at: k for at, k in seen.items() if len(set(k.values()) - {None}) == 2}
    if len(tells) != 1:
        raise SystemExit("layout: the tag of MonEntry was not found: %s; %s" % (seen, shown))
    (at, kinds), = tells.items()
    return at, {k: v for k, v in kinds.items() if v}
extra["monitor_tag"], extra["monitor_kinds"] = monitor_tag()
# Option<Box<Marks>> is one nullable pointer. Read the Vec and Mark offsets
# from this build's DWARF, not from a guessed Rust layout.
extra["return_marks"], opt = path(P, ["return_marks"])
if opt.sizeof != 8:
    raise SystemExit("layout: return_marks is not a nullable pointer")
ms = gdb.lookup_type("beamrt::gc::marks::Marks")
mark = gdb.lookup_type("beamrt::gc::marks::Mark")
vec, vt = path(ms, ["stack"])
extra["marks_ptr"] = vec + find_path(vt, is_ptr)[1]
extra["marks_len"] = vec + vec_len_off(vt)
extra["mark_size"] = mark.sizeof
for k in ("cfa", "pc"):
    extra["mark_" + k], _ = path(mark, [k])
out.update(extra)
json.dump(out, open(os.environ.get("LAYOUT_OUT", "layout.json"), "w"))
print("LAYOUT+", extra)
