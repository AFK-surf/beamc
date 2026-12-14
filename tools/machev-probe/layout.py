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
