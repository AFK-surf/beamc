"""C26 (R-RT-NC-VIEW): the runtime rows that do not collect, other than the `rows.json` rows with
`collects` false: the checker's non-collecting barriers (`certcheck_mach.rs` `barrier_collects`),
each with the runtime entry symbol the probe breaks on. One source for probe.py (`SYMS`,
`NC_ROWS`) and check.py (`NC_EXTRA`).

`python3 nc_rows.py` (run.sh runs it first): reads `barrier_collects` from the source and exits 2
unless every barrier it says does not collect is listed here, so a barrier made non-collecting is
covered by C26 by construction, as a `rows.json` row is."""
import os, re, sys

# barrier constant -> (probe callee name, entry symbol)
NC_BARRIERS = {
    "B_BIFCMP": ("rt.BifCmp", "beamrt_bif_cmp_thunk"),
}
NC_EXTRA = {callee for callee, _ in NC_BARRIERS.values()}


def source_nc_barriers(root):
    """The barriers `barrier_collects` returns false for. Its body must be `op != ...::B_X` joined
    by `&&` (the fail-closed form: every other barrier collects); anything else is refused."""
    src = open(os.path.join(root, "crates/beamc-core/src/certcheck_mach.rs")).read()
    m = re.search(r"pub fn barrier_collects\(op: u32\) -> bool \{(.*?)\n\}", src, re.S)
    if m is None:
        raise SystemExit("nc_rows: barrier_collects not found")
    body = m.group(1).strip()
    terms = [t.strip() for t in body.split("&&")]
    out = []
    for t in terms:
        tm = re.fullmatch(r"op != (?:[\w:]+::)?(B_[A-Z0-9_]+)", t)
        if tm is None:
            raise SystemExit("nc_rows: barrier_collects is not of the form `op != B_X && ...`: %r" % body)
        out.append(tm.group(1))
    return out


if __name__ == "__main__":
    root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../.."))
    found = source_nc_barriers(root)
    missing = [b for b in found if b not in NC_BARRIERS]
    stale = [b for b in NC_BARRIERS if b not in found]
    if missing or stale:
        print("nc_rows: non-collecting barriers in barrier_collects %s; not in NC_BARRIERS %s; listed but collecting %s"
              % (found, missing, stale))
        sys.exit(2)
    print("nc_rows: non-collecting barriers %s all probed by C26" % ", ".join(found))
