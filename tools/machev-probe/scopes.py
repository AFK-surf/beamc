"""What the scope of a process holds (`scope.rs` `Scope`), by layout.py's offsets (probe.py, xprobe.py; inside gdb)."""

# The states of a std `Once` that nobody is in (`library/std/src/sys/sync/once/futex.rs`).
COMPLETE, INCOMPLETE = 0, 3

def pterm_store(layout, rd64, scope):
    """The address of the scope's persistent_term `Store`, 0 before its first use (what the
    `OnceLock` has in the pointer's place means nothing then), None when unreadable or on its way."""
    state = rd64(scope + layout["pterm_store_once"])
    if state is None or state & 0xFFFFFFFF not in (COMPLETE, INCOMPLETE):
        return None
    return rd64(scope + layout["pterm_store"]) if state & 0xFFFFFFFF == COMPLETE else 0
