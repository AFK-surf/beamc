"""gdb -q -batch -x gccount.py --args <exe built with --keep-symbols>
Counts the collections beamrt runs (`beamrt::gc::collect`, which every collecting entry calls)
from the first `erlang:garbage_collect/0` request on (`b_garbage_collect`: sfgc.erl makes it only
after taking the `Before` values, so earlier collections are not counted); prints
`GC_COLLECTIONS <n>` after the program exits, or `GC_PROBE_ERROR <why>`."""
import gdb
state = {"on": False, "n": 0}


class Collect(gdb.Breakpoint):
    def stop(self):
        if state["on"]:
            state["n"] += 1
        return False


class Request(gdb.Breakpoint):
    def stop(self):
        state["on"] = True
        return False


gdb.execute("set breakpoint pending off")
gdb.execute("set pagination off")
try:
    Collect("beamrt::gc::collect")
    Request("beamrt::bif::b_garbage_collect")
except gdb.error as e:
    print("GC_PROBE_ERROR %s" % str(e).replace("\n", " "))
    raise SystemExit(0)
gdb.execute("run")
print("GC_COLLECTIONS %d" % state["n"] if state["on"] else "GC_PROBE_ERROR garbage_collect request never hit")
