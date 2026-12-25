"""Where a static of beamrt sits in the probed executable (probe.py, xprobe.py; inside gdb)."""
import gdb, subprocess

STATICS = {}

def static_at(path, size):
    """The address of beamrt's static `path` (mangled, after the crate's name): one symbol, of the type's size."""
    if path not in STATICS:
        exe = gdb.current_progspace().filename
        hits = [l.split() for l in subprocess.run(["nm", "-S", exe], capture_output=True, text=True).stdout.splitlines()
                if l.endswith("6beamrt" + path)]
        if len(hits) != 1 or len(hits[0]) != 4 or int(hits[0][1], 16) != size:
            raise RuntimeError("static %s of %d bytes: the image has %s" % (path, size, hits))
        STATICS[path] = int(gdb.parse_and_eval("&'%s'" % hits[0][3]).cast(gdb.lookup_type("long")))
    return STATICS[path]
