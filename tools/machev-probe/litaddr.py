"""gdb -q -batch -x litaddr.py --args <exe>   (env LITADDR_NAMES: a file of symbol names, one per
line; LITADDR_RANGES: a file of `start size` lines, link-time addresses; LITADDR_OUT: JSON out)
Runs the image to its first entry into compiled code (`beamrt_call_xentry`: the loader and
the runtime's start-up, the literal area's initialisation included, are done) and records, for
linkdata.py: the load bias (the PIE base: the runtime address of link-time address 0), the
runtime address gdb resolves for each named symbol, and the bytes at each range (link-time
address plus the bias) as hex."""
import gdb, json, os

gdb.execute("set pagination off")
gdb.execute("set confirm off")
gdb.execute("break beamrt_call_xentry")
gdb.execute("run", to_string=True)
inf = gdb.selected_inferior()
names = [l.strip() for l in open(os.environ["LITADDR_NAMES"]) if l.strip()]
# the bias: the runtime address of `main` minus its link-time address (the symbol table's value)
main_rt = int(gdb.parse_and_eval("(unsigned long)&main"))
main_link = int(os.environ["LITADDR_MAIN_LINK"], 16)
bias = main_rt - main_link
addrs = {}
for n in names:
    try:
        addrs[n] = int(gdb.parse_and_eval("(unsigned long)&'%s'" % n))
    except gdb.error as e:
        addrs[n] = None
ranges = []
for l in open(os.environ["LITADDR_RANGES"]):
    start, size = (int(x, 0) for x in l.split())
    ranges.append([start, size, bytes(inf.read_memory(start + bias, size)).hex()])
json.dump({"bias": bias, "addrs": addrs, "ranges": ranges}, open(os.environ["LITADDR_OUT"], "w"))
print("LITADDR bias %#x, %d symbols, %d ranges" % (bias, len(addrs), len(ranges)))
gdb.execute("kill")
