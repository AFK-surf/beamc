"""gdb -q -batch -x imgread.py --args <exe>   (env IMGREAD_PLAN: a JSON file, IMGREAD_OUT: a directory)
Runs the image and writes, for linkimage.py, what the process has at three points. The plan's
addresses are link-time ones:
  main     the address of `main` (gives the load bias);
  ranges   [[start, size], ...];
  atoms    [pointer word, length word] of the registered program names (beamrt::atom::TABLE's
           `ProgramAtoms.names`, a boxed slice of `&'static str`);
  tamper   [[address, xor], ...], `atom` the index of a name.
  entry    at the first entry into compiled code (`beamrt_call_xentry`: the loader and the runtime's
           start-up are done);
  tamper   the same moment with every tamper byte changed in the process's memory and the length of
           name `atom` one less (the negative control of the whole read; put back before the process
           goes on);
  exit     when the process makes its `exit_group` system call: after the whole run.
Files: <point>-<range>.bin, <point>-atoms.json (the names, hex), and meta.json: the load bias and the
mappings (start, end, permissions, file) at the entry and at the exit."""
import gdb, json, os, re, struct

gdb.execute("set pagination off")
gdb.execute("set confirm off")
out = os.environ["IMGREAD_OUT"]
plan = json.load(open(os.environ["IMGREAD_PLAN"]))
gdb.execute("break beamrt_call_xentry")
gdb.execute("run", to_string=True)
inf = gdb.selected_inferior()
bias = int(gdb.parse_and_eval("(unsigned long)&main")) - plan["main"]


def rd(addr, size):
    return bytes(inf.read_memory(addr, size)) if size else b""


def names_at():
    return [struct.unpack("<Q", rd(a + bias, 8))[0] for a in plan["atoms"]]


def names():
    ptr, n = names_at()
    if not 0 < n < 1 << 21:
        return []
    strs = list(struct.iter_unpack("<QQ", rd(ptr, 16 * n)))
    if any(l > 4096 for _, l in strs):
        return []
    # the names lie in one pool: read it once
    lo, hi = min(p for p, _ in strs), max(p + l for p, l in strs)
    if hi - lo > 1 << 28:
        return []
    pool = rd(lo, hi - lo)
    return [pool[p - lo:p - lo + l].hex() for p, l in strs]


def dump(tag):
    for i, (start, size) in enumerate(plan["ranges"]):
        with open(os.path.join(out, "%s-%d.bin" % (tag, i)), "wb") as f:
            f.write(rd(start + bias, size))
    with open(os.path.join(out, tag + "-atoms.json"), "w") as f:
        json.dump(names() if plan["atoms"] else None, f)


def mappings():
    ms = []
    for l in open("/proc/%d/maps" % inf.pid):
        m = re.match(r"([0-9a-f]+)-([0-9a-f]+) (\S+) \S+ \S+ \S+\s*(.*)", l)
        ms.append([int(m.group(1), 16), int(m.group(2), 16), m.group(3), m.group(4)])
    return ms


dump("entry")
meta = {"bias": bias, "entry_maps": mappings(), "exit": False}
undo = []


def poke(addr, new):
    undo.append((addr, rd(addr, len(new))))
    inf.write_memory(addr, new)


for at, x in plan["tamper"]:
    poke(at + bias, bytes([rd(at + bias, 1)[0] ^ x]))
if plan["atoms"]:
    at = names_at()[0] + 16 * plan["atom"] + 8
    poke(at, struct.pack("<Q", struct.unpack("<Q", rd(at, 8))[0] - 1))
dump("tamper")
for addr, old in reversed(undo):
    inf.write_memory(addr, old)
gdb.execute("delete breakpoints")
gdb.execute("handle all nostop noprint pass", to_string=True)
gdb.execute("catch syscall exit_group", to_string=True)
gdb.execute("continue", to_string=True)
if gdb.selected_inferior().pid:
    inf = gdb.selected_inferior()
    dump("exit")
    meta["exit"], meta["exit_maps"] = True, mappings()
    gdb.execute("kill")
json.dump(meta, open(os.path.join(out, "meta.json"), "w"))
print("IMGREAD bias %#x, %d ranges, exit %s" % (bias, len(plan["ranges"]), meta["exit"]))
