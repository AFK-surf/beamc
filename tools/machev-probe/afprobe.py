"""gdb -q -batch -x afprobe.py --args <exe>   (env AFPROBE_OUT): every beamrt_apply_fun_thunk call
(CallRt ApplyFun), its Fun word classified; for an export fun (HDR_EXPORT) the cell's module /
function atom ids and arity. Counts only."""
import gdb, json, os, struct, collections
OUT = os.environ.get("AFPROBE_OUT", "afprobe.json")
MASK = (1 << 64) - 1
stats = collections.Counter()
exports = collections.Counter()
inf = None

def rd64(a):
    try:
        return struct.unpack("<Q", bytes(inf.read_memory(a, 8)))[0]
    except gdb.MemoryError:
        return None

class AF(gdb.Breakpoint):
    def stop(self):
        fr = gdb.selected_frame()
        fun = int(fr.read_register("rsi")) & MASK
        arity = int(fr.read_register("rdx")) & MASK
        stats["calls"] += 1
        if fun & 3 != 2:
            stats["not-boxed"] += 1
            return False
        hw = rd64(fun - 2)
        if hw is None:
            stats["unreadable"] += 1
            return False
        sub = hw & 0x3F
        if sub == 0x14:
            stats["local-fun"] += 1
        elif sub == 0x1C:
            stats["export-fun"] += 1
            m, f, a = rd64(fun + 6), rd64(fun + 14), rd64(fun + 22)
            exports[(m >> 6 if m is not None else -1, f >> 6 if f is not None else -1,
                     (a >> 4) if a is not None else -1, arity)] += 1
        else:
            stats["other-boxed"] += 1
        return False

gdb.execute("set confirm off")
gdb.execute("set breakpoint pending on")
gdb.execute("set print thread-events off")
gdb.execute("handle SIGUSR1 SIGUSR2 SIGPIPE SIGALRM SIGSEGV SIGBUS nostop noprint pass")
gdb.execute("starti")
inf = gdb.selected_inferior()
bp = AF("beamrt_apply_fun_thunk", internal=True)
if bp.pending or not bp.locations:
    stats["symbol-missing"] += 1
try:
    gdb.execute("continue")
except gdb.error as e:
    stats["gdb-error"] += 1
json.dump({"stats": dict(stats), "exports": [[list(k), n] for k, n in exports.items()]}, open(OUT, "w"))
