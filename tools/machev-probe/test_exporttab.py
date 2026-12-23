"""Negative control of exporttab.py (U-RT-FUN-ROWS): a table whose rows are the executable's exported
x-entries passes, every altered table is red; and globals.py's three encodings of one table (plain,
compact, compact with deflated rows) read the same rows. No gdb, no beamc:
`python3 tools/machev-probe/test_exporttab.py` (run.sh runs it first)."""
import json, os, stat, struct, subprocess, sys, tempfile, zlib

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import exporttab  # noqa: E402

ATOMS = ["", "m", "n_1", "f", "-g/1-"]
ROWS = [[1, 3, 0, 0x40], [1, 3, 1, 0x80], [1, 4, 1, 0xC0], [2, 3, 1, 0x100]]
SYMS = {0x40: {"beamx__m__f__0"}, 0x80: {"beamx__m__f__1"}, 0xC0: {"beamx__m___2dg_2f1_2d__1"},
        0x100: {"beamx__n_5f1__f__1"}, 0x140: {"beamx__m__f__2__f9"}}
errors = []
if exporttab.table_errors(ROWS, SYMS, ATOMS):
    errors.append("the image's own table: %r" % exporttab.table_errors(ROWS, SYMS, ATOMS))


def but(i, j, v):
    return [[v if (a, b) == (i, j) else x for b, x in enumerate(r)] for a, r in enumerate(ROWS)]


ALTERED = [
    ("another function's entry", but(0, 3, 0x100), SYMS, "x-entry 0x100 is"),
    ("the entry of another arity", but(0, 3, 0x80), SYMS, "x-entry 0x80 is"),
    ("two entries swapped", [ROWS[0][:3] + [0x80], ROWS[1][:3] + [0x40]] + ROWS[2:], SYMS, "x-entry 0x80 is"),
    ("an entry inside its function", but(2, 3, 0xC4), SYMS, "is no symbol"),
    ("a local function's entry", but(1, 3, 0x140), SYMS, "x-entry 0x140 is"),
    ("entry 0", but(3, 3, 0), SYMS, "x-entry 0"),
    ("another arity", but(3, 2, 2), SYMS, "x-entry 0x100 is"),
    ("another module", but(3, 0, 4), SYMS, "x-entry 0x100 is"),
    ("no such atom", but(3, 1, 9), SYMS, "no such atom"),
    ("rows out of order", [ROWS[1], ROWS[0]] + ROWS[2:], SYMS, "not strictly increasing"),
    ("a row twice", ROWS[:1] + ROWS, SYMS, "not strictly increasing"),
    ("a row left out", ROWS[:1] + ROWS[2:], SYMS, "beamx__m__f__1 at 0x80: an exported x-entry without a row"),
    ("an export the table does not know", ROWS, {**SYMS, 0x180: {"beamx__m__h__0"}}, "without a row"),
]
for name, rows, syms, want in ALTERED:
    bad = exporttab.table_errors(rows, syms, ATOMS)
    if not any(want in b for b in bad):
        errors.append("%s: no %r (got %r)" % (name, want, bad))

# globals.py on a file that is one LOAD segment at 0x1000 with the table at its start; `nm` / `readelf`
# answered by scripts of this test
def compact(deflated):
    ent = b"".join(struct.pack("<II", f << 8 | a, x) for _, f, a, x in ROWS)
    directory = struct.pack("<IIII", 1, 0, 2, 3)
    if not deflated:
        body = struct.pack("<II", 2, 0) + directory + ent
    else:
        # two blocks: one deflated, one stored raw (len bit 31)
        a, b = zlib.compress(ent[:16]), ent[16:]
        body = (struct.pack("<II", 2, 1) + directory + struct.pack("<I", 2) + struct.pack("<III", 16, 0, len(a))
                + struct.pack("<III", 16, len(a), len(b) | 1 << 31) + a + b)
        body += b"\0" * (-len(body) % 8)
    return struct.pack("<II", len(ROWS), 1 << 31 | 1 << 2 | 8 + len(body)) + body


plain = b"".join(struct.pack("<IIIIII", m, f, a, 7, 8, x) for m, f, a, x in ROWS)
IMAGES = [("plain", struct.pack("<II", 4, 1) + plain, ROWS), ("compact", compact(False), ROWS), ("deflated", compact(True), ROWS),
          ("absolute rows", struct.pack("<II", 4, 0) + plain, None), ("short", struct.pack("<II", 5, 1) + plain, None)]
with tempfile.TemporaryDirectory() as d:
    for tool, line in (("nm", "0000000000001000 R beamc_export_table"), ("readelf", "LOAD 0x0 0x1000 0x1000 $size 0 R 8")):
        p = os.path.join(d, tool)
        with open(p, "w") as f:
            f.write('#!/bin/sh\nfor f in "$@"; do :; done\nsize=$(printf "0x%%x" $(wc -c < "$f"))\necho "%s"\n' % line)
        os.chmod(p, os.stat(p).st_mode | stat.S_IXUSR)
    for name, image, want in IMAGES:
        exe, out = os.path.join(d, "exe"), os.path.join(d, "g.json")
        with open(exe, "wb") as f:
            f.write(image)
        subprocess.run([sys.executable, os.path.join(here, "globals.py"), exe, out, os.path.join(d, "atoms")], check=True,
                       env={**os.environ, "PATH": d + os.pathsep + os.environ["PATH"]}, stderr=subprocess.DEVNULL)
        got = json.load(open(out)).get("exports")
        if got != want:
            errors.append("globals.py, %s table: %r, not %r" % (name, got, want))

for e in errors:
    print("FAIL", e)
print("test_exporttab: %d altered tables, %d images, %s" % (len(ALTERED), len(IMAGES), "ok" if not errors else "%d failed" % len(errors)))
sys.exit(1 if errors else 0)
