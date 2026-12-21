"""gdb -q -batch -x imgread.py --args <exe>   (env IMGREAD_RANGES: a file of `start size` lines,
link-time addresses; IMGREAD_MAIN_LINK: the link-time address of `main`, hex; IMGREAD_TAMPER: a
link-time address in a range; IMGREAD_OUT: a directory)
Runs the image and writes, for linkimage.py, the bytes of each range as the process has them:
  entry-<i>.bin    at its first entry into compiled code (`beamrt_call_xentry`: the loader and the
                   runtime's start-up are done);
  tamper-<i>.bin   the range that holds IMGREAD_TAMPER, read again with that one byte flipped in the
                   process's memory (the negative control of the whole read; put back before the
                   process goes on);
  exit-<i>.bin     when the process makes its `exit_group` system call: the code after the whole run;
and meta.json: the load bias, the tampered address and the mappings (start, end, permissions, file)
at the entry and at the exit."""
import gdb, json, os, re

gdb.execute("set pagination off")
gdb.execute("set confirm off")
out = os.environ["IMGREAD_OUT"]
gdb.execute("break beamrt_call_xentry")
gdb.execute("run", to_string=True)
inf = gdb.selected_inferior()
bias = int(gdb.parse_and_eval("(unsigned long)&main")) - int(os.environ["IMGREAD_MAIN_LINK"], 16)
ranges = [tuple(int(x, 0) for x in l.split()) for l in open(os.environ["IMGREAD_RANGES"])]


def dump(tag):
    for i, (start, size) in enumerate(ranges):
        with open(os.path.join(out, "%s-%d.bin" % (tag, i)), "wb") as f:
            f.write(bytes(inf.read_memory(start + bias, size)))


def mappings():
    ms = []
    for l in open("/proc/%d/maps" % inf.pid):
        m = re.match(r"([0-9a-f]+)-([0-9a-f]+) (\S+) \S+ \S+ \S+\s*(.*)", l)
        ms.append([int(m.group(1), 16), int(m.group(2), 16), m.group(3), m.group(4)])
    return ms


dump("entry")
meta = {"bias": bias, "entry_maps": mappings(), "exit": False}
at = int(os.environ["IMGREAD_TAMPER"], 0)
which = next(i for i, (s, n) in enumerate(ranges) if s <= at < s + n)
old = bytes(inf.read_memory(at + bias, 1))
inf.write_memory(at + bias, bytes([old[0] ^ 1]))
with open(os.path.join(out, "tamper-%d.bin" % which), "wb") as f:
    f.write(bytes(inf.read_memory(ranges[which][0] + bias, ranges[which][1])))
inf.write_memory(at + bias, old)
meta["tamper"] = [which, at]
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
print("IMGREAD bias %#x, %d ranges, exit %s" % (bias, len(ranges), meta["exit"]))
