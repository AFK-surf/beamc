"""Which function an x-entry belongs to, from an executable's bytes: for an image that keeps no symbol for it
(a certified link prunes the local ones). The x-entry's code (encode/x86_64.rs `encode_xentry`) is `mov`s from
`ctx` and one `jmp` to its function's first instruction, and the line table (`beamc_pcln_table`) has a row there
that opens the function's run: its module, name and parameter count (encode/mod.rs `function_meta`)."""
import struct

COMPACT_PCLN, PAGED_PCLN = 1 << 31, 1 << 30
PAGE_SHIFT = 12
LINE_BITS = 32 - PAGE_SHIFT

def function_entries(t):
    """{pc offset: (mod_atom, fun_atom, parameters)} of the first row of each function's run, or None when the table
    is packed (obj_pcln.rs: only one of more than 128 KB) or of the old flat form. A table that does not
    read as encode/pcln.rs writes it is an error."""
    count, extra = struct.unpack_from("<2I", t, 0)
    if not extra & COMPACT_PCLN:
        return None
    nmod = extra & ~(COMPACT_PCLN | PAGED_PCLN)
    nfun, npar = struct.unpack_from("<2I", t, 8)
    at = 16
    if extra & PAGED_PCLN:
        pages, = struct.unpack_from("<I", t, at)
        first = struct.unpack_from("<%dI" % (pages + 1), t, at + 4)
        at += 4 + 4 * (pages + 1)
        if first[0] != 0 or first[-1] != count or any(a > b for a, b in zip(first, first[1:])):
            raise ValueError("line table: page directory %r for %d rows" % (first[:8], count))
        words = struct.unpack_from("<%dI" % count, t, at)
        at += 4 * count
        pcs = [(p << PAGE_SHIFT) + (w >> LINE_BITS) for p in range(pages) for w in words[first[p]:first[p + 1]]]
    else:
        pcs = [struct.unpack_from("<I", t, at + 8 * i)[0] for i in range(count)]
        at += 8 * count
    if any(a > b for a, b in zip(pcs, pcs[1:])):
        raise ValueError("line table: rows out of order")
    out, prev = {}, -1
    for i in range(nfun):
        row, m, f, arity, _ = struct.unpack_from("<3I2H", t, at + 16 * i)
        if not prev < row < count or pcs[row] in out:
            raise ValueError("line table: function run %d starts at row %d of %d" % (i, row, count))
        out[pcs[row]], prev = (m, f, arity), row
    if at + 16 * nfun + 8 * npar + 4 * nmod != len(t):
        raise ValueError("line table: %d bytes, its header gives %d" % (len(t), at + 16 * nfun + 8 * npar + 4 * nmod))
    return out

def jump_target(code):
    """Where the `jmp rel32` that ends the x-entry `code` begins with goes, relative to its first byte; None when anything but
    64-bit `mov`s between a register and `[base + disp]` comes before it."""
    i = 0
    while i + 5 <= len(code):
        if code[i] == 0xE9:
            return i + 5 + struct.unpack_from("<i", code, i + 1)[0]
        mod, rm = code[i + 2] >> 6, code[i + 2] & 7
        if code[i] & 0xF8 != 0x48 or code[i + 1] not in (0x8B, 0x89) or mod == 3 or rm == 4 or (mod == 0 and rm == 5):
            return None
        i += 3 + (0, 1, 4)[mod]
    return None

def xentry_function(code, xentry, entries):
    """(mod_atom, fun_atom, parameters) of the function whose first instruction the x-entry at offset `xentry`
    jumps to (`code`: the bytes from there), or None."""
    to = jump_target(code)
    return None if to is None else entries.get(xentry + to)
