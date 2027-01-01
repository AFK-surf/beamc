"""C28 (R-RT-NC-VIEW): the runtime rows that do not collect, other than the `rows.json` rows with
`collects` false: the checker's non-collecting barriers (`certcheck_mach.rs` `barrier_collects`),
each with the runtime entry symbol the probe breaks on. One source for probe.py (`SYMS`,
`NC_ROWS`) and check.py (`NC_EXTRA`).

`python3 nc_rows.py [root]` (run.sh runs it first): reads `barrier_collects` from the source (the
barrier key, or since BIFCMP-ROW-TRUSTED (a) the barrier's runtime row) and exits 2
unless every barrier it says does not collect is listed here, so a barrier made non-collecting is
covered by C28 by construction, as a `rows.json` row is."""
import os, re, sys

# barrier constant -> (probe callee name, entry symbol)
NC_BARRIERS = {
    "B_BIFCMP": ("rt.BifCmp", "beamrt_bif_cmp_thunk"),
    # the helper their thunk calls, where C15 probes the same calls
    "B_ADD": ("rt.BifAdd", "beamrt_bif_add"),
    "B_SUB": ("rt.BifSub", "beamrt_bif_sub"),
    "B_BS_START": ("rt.BsStartMatch", "beamrt_bs_start_match_thunk"),
}
NC_EXTRA = {callee for callee, _ in NC_BARRIERS.values()}


def source_nc_barriers(root):
    """The barriers `barrier_collects` returns false for, in one of two forms (anything else is
    refused, exit 2):
    - `op != ...::B_X && ...` (the barrier key itself: every other barrier collects);
    - `match barrier_rt_row(op) { Some(e) => e.collects, None => true }` (BIFCMP-ROW-TRUSTED (a),
      #2108: read from the runtime row): the barriers `barrier_rt_row` maps to a row, `op == B_X`
      to `rt_row(NativeThunk::Y)`, whose `RT_ENTRIES` row (`table.rs`) says `collects: false`."""
    src = open(os.path.join(root, "crates/beamc-core/src/certcheck_mach.rs")).read()
    m = re.search(r"pub fn barrier_collects\(op: u32\) -> bool \{(.*?)\n\}", src, re.S)
    if m is None:
        raise SystemExit("nc_rows: barrier_collects not found")
    body = m.group(1).strip()
    if re.fullmatch(r"match barrier_rt_row\(op\) \{\s*Some\(e\) => e\.collects,\s*None => true,?\s*\}", body):
        return row_nc_barriers(root, src)
    terms = [t.strip() for t in body.split("&&")]
    out = []
    for t in terms:
        tm = re.fullmatch(r"op != (?:[\w:]+::)?(B_[A-Z0-9_]+)", t)
        if tm is None:
            raise SystemExit("nc_rows: barrier_collects is not of the form `op != B_X && ...` "
                             "or `match barrier_rt_row(op) { Some(e) => e.collects, None => true }`: %r" % body)
        out.append(tm.group(1))
    return out


def row_nc_barriers(root, src):
    """`barrier_rt_row`'s barriers whose row does not collect. Its body must be a chain of
    `if op == ...::B_X { ...rt_row(...NativeThunk::Y) } else ...` ending in `None`; the row is read
    from `RT_ENTRIES` (`table.rs`), all of it parsed (the declared length) as check.py does."""
    m = re.search(r"fn barrier_rt_row\(op: u32\) -> Option<[\w:]+> \{(.*?)\n\}", src, re.S)
    if m is None:
        raise SystemExit("nc_rows: barrier_rt_row not found")
    body = m.group(1)
    arms = re.findall(r"op == (?:[\w:]+::)?(B_[A-Z0-9_]+) \{\s*(?:[\w:]+::)?rt_row\((?:[\w:]+::)?NativeThunk::(\w+)\)\s*\}", body)
    rest = re.sub(r"(?:else )?if op == (?:[\w:]+::)?B_[A-Z0-9_]+ \{\s*(?:[\w:]+::)?rt_row\((?:[\w:]+::)?NativeThunk::\w+\)\s*\}", "", body)
    if not arms or re.fullmatch(r"\s*else \{\s*None\s*\}\s*", rest) is None:
        raise SystemExit("nc_rows: barrier_rt_row is not a chain of `if op == B_X { rt_row(NativeThunk::Y) }` "
                         "ending in `else { None }`: %r" % body)
    tsrc = open(os.path.join(root, "crates/beamc-core/src/mach_verify/linear/table.rs")).read()
    rows = re.findall(r"RtEntry \{\s*key:\s*NativeThunk::(\w+),(.*?)\}", tsrc, re.S)
    n = re.search(r"RT_ENTRIES: \[RtEntry; (\d+)\]", tsrc)
    if not rows or not n or len(rows) != int(n.group(1)):
        raise SystemExit("nc_rows: read %d rows of RT_ENTRIES, its type says %s" % (len(rows), n.group(1) if n else "nothing"))
    collects = {}
    for k, b in rows:
        c = re.search(r"collects: (true|false)", b)
        if c is None:
            raise SystemExit("nc_rows: RT_ENTRIES row %s has no collects column" % k)
        collects[k] = c.group(1) == "true"
    out = []
    for bar, key in arms:
        if key not in collects:
            raise SystemExit("nc_rows: barrier_rt_row maps %s to NativeThunk::%s, which has no RT_ENTRIES row" % (bar, key))
        if not collects[key]:
            out.append(bar)
    return out


if __name__ == "__main__":
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
    found = source_nc_barriers(root)
    missing = [b for b in found if b not in NC_BARRIERS]
    stale = [b for b in NC_BARRIERS if b not in found]
    if missing or stale:
        print("nc_rows: non-collecting barriers in barrier_collects %s; not in NC_BARRIERS %s; listed but collecting %s"
              % (found, missing, stale))
        sys.exit(2)
    print("nc_rows: non-collecting barriers %s all probed by C28" % ", ".join(found))
