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
li, LI = path(P, ["links"]); extra["links_len"] = li + vec_len_off(LI)
nm_, NM = path(P, ["name"]); extra["name"] = nm_; extra["name_bytes"] = NM.strip_typedefs().sizeof
pe = field(P, "pending_exit").type.strip_typedefs(); extra["pending_exit_bytes"] = pe.sizeof
try:
    tab = gdb.lookup_static_symbol("beamrt::atom::TABLE") or gdb.lookup_global_symbol("beamrt::atom::TABLE")
    r = find_path(tab.type, lambda t: t.name is not None and t.name.endswith("atom::Inner"))
    off_inner = r[1]; inner = r[2]
    nf = field(inner, "names")
    extra["atoms_names_len"] = off_inner + nf.bitpos // 8 + vec_len_off(nf.type.strip_typedefs())
    extra["atoms_table_sym"] = tab.linkage_name
except Exception as e:
    extra["atoms_error"] = str(e)
out.update(extra)
json.dump(out, open(os.environ.get("LAYOUT_OUT", "layout.json"), "w"))
print("LAYOUT+", extra)
