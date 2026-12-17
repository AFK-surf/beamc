//! The local fun table the reflection tail carries (`LocalFunEntry` rows, read back by the
//! runtime's `program::local_fun`), checked against the selected program (`check_local_funs`,
//! fail closed, in `finish_checked`).
//!
//! The rows come from the ends (`module_reflection::reflection_parts`), outside the validated
//! encoding. A closure's identity at run time is the row keyed by its code's x-entry and its free
//! variable count, so each row must name a function of the program, with that function's module
//! and name, and every `MakeFun` of the program must have its row. In the certified build the
//! rows are exactly the program's `MakeFun` targets.

use crate::encode::CompiledProgram;
use crate::mach::{MachOp, PhysMachProgram, RtSym, SymRef};
use crate::Target;
use alloc::vec::Vec;

/// No `MakeFun` of this function (`make_fun_counts`), or no row for it (`check_local_funs`).
const NO_COUNT: u32 = u32::MAX;

/// Byte size of a `LocalFunEntry` row (`abi_names::tables::LocalFunEntry`).
const ROW: usize = 28;

/// Byte size of a reflection module row (`abi_names::tables::ModuleReflectionEntry`).
const MODULE_ROW: usize = 32;

// The row offsets `check_local_funs` and `check_linked_indices` read (`at + 4` num_free, `at + 8`
// mod_atom, `at + 12` fun_atom, `at + 20` new_index) and the row size are `LocalFunEntry`'s.
const _: () = {
    use crate::abi_names::tables::LocalFunEntry;
    use core::mem::{offset_of, size_of};
    assert!(size_of::<LocalFunEntry>() == ROW);
    assert!(offset_of!(LocalFunEntry, xentry) == 0);
    assert!(offset_of!(LocalFunEntry, num_free) == 4);
    assert!(offset_of!(LocalFunEntry, mod_atom) == 8);
    assert!(offset_of!(LocalFunEntry, fun_atom) == 12);
    assert!(offset_of!(LocalFunEntry, new_index) == 20);
};

fn rd32(b: &[u8], at: usize) -> u32 {
    if at < b.len() {
        if b.len() - at >= 4 {
            u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
        } else {
            0
        }
    } else {
        0
    }
}

/// The argument registers `beamrt_make_fun` reads its code, user arity and free count from
/// (`mach::sel_make_fun`: `ctx, XEntry(callee), arity, num_free`).
fn make_fun_args(target: Target) -> (u8, u8, u8) {
    match target {
        Target::LinuxX86_64 => (crate::mach::X86_ARGS[1], crate::mach::X86_ARGS[2], crate::mach::X86_ARGS[3]),
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            (crate::mach::A64_ARGS[1], crate::mach::A64_ARGS[2], crate::mach::A64_ARGS[3])
        }
    }
}

/// Whether `op` is the runtime call `beamrt_make_fun`.
fn is_make_fun(op: &MachOp) -> bool {
    matches!(op, MachOp::CallRt { sym: RtSym::MakeFun, .. })
}

/// The callee of `LeaSym { dst: reg, sym: XEntry(callee) }`, or `NO_COUNT`.
fn xentry_load(op: &MachOp, reg: u8) -> u32 {
    match op {
        MachOp::LeaSym { dst, sym: SymRef::XEntry(g) } => {
            if *dst == reg {
                *g
            } else {
                NO_COUNT
            }
        }
        _ => NO_COUNT,
    }
}

/// The immediate of `MovRI { dst: reg, imm }` (below `2^32`), or `None`.
fn imm_load(op: &MachOp, reg: u8) -> Option<u32> {
    match op {
        MachOp::MovRI { dst, imm } => {
            if (*dst == reg) & (*imm < 0x1_0000_0000) {
                Some(*imm as u32)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Whether `op` is `MovRR { dst, src }`.
fn reg_copy(op: &MachOp, dst: u8, src: u8) -> bool {
    match op {
        MachOp::MovRR { dst: d, src: s } => (*d == dst) & (*s == src),
        _ => false,
    }
}

/// The `(callee, free count)` of the `MakeFun` call at `ops[k]` (`ops[k]` is `beamrt_make_fun`):
/// the three argument loads `sel_make_fun` emits right before it, the free count either an
/// immediate or a copy of the arity register (equal immediates). `None` when they are not there.
fn make_fun_site(ops: &[MachOp], k: usize, args: (u8, u8, u8)) -> Option<(u32, u32, u32)> {
    if k < 3 {
        return None;
    }
    let (code, arity, free) = args;
    let callee = xentry_load(&ops[k - 3], code);
    let user = imm_load(&ops[k - 2], arity);
    match user {
        Some(user) => {
            let count = match imm_load(&ops[k - 1], free) {
                Some(n) => Some(n),
                None => {
                    if reg_copy(&ops[k - 1], free, arity) {
                        Some(user)
                    } else {
                        None
                    }
                }
            };
            match count {
                Some(n) => {
                    if callee == NO_COUNT {
                        None
                    } else {
                        Some((callee, user, n))
                    }
                }
                None => None,
            }
        }
        None => None,
    }
}

/// Per function of `prog`: the free variable count of its `MakeFun` sites (`NO_COUNT` when there
/// is none). `None` when a `MakeFun` call is not the shape `sel_make_fun` emits, names no
/// function, splits the callee's parameters other than `arity + free = nparams`, or two `MakeFun`
/// of one function disagree on the free count.
pub(crate) fn make_fun_counts(prog: &PhysMachProgram, target: Target) -> Option<Vec<u32>> {
    let n = prog.functions.len();
    let args = make_fun_args(target);
    let mut counts = alloc::vec![NO_COUNT; n];
    let mut ok = true;
    let mut fi = 0;
    while fi < n {
        let ops = &prog.functions[fi].ops;
        let mut k = 0;
        while k < ops.len() {
            if is_make_fun(&ops[k]) {
                match make_fun_site(ops, k, args) {
                    Some((callee, user, free)) => {
                        let g = callee as usize;
                        if (g < n) & (free != NO_COUNT) {
                            if u64::from(user) + u64::from(free) == u64::from(prog.functions[g].nparams) {
                                if counts[g] == NO_COUNT {
                                    counts[g] = free;
                                } else {
                                    ok &= counts[g] == free;
                                }
                            } else {
                                ok = false;
                            }
                        } else {
                            ok = false;
                        }
                    }
                    None => ok = false,
                }
            }
            k += 1;
        }
        fi += 1;
    }
    if ok {
        Some(counts)
    } else {
        None
    }
}

/// The byte offset of the local fun table in the reflection tail `tail` (header, module rows,
/// blobs, then the table 8-aligned: `module_reflection::reflection_tail`), or `None` when the
/// header does not fit.
pub(crate) fn table_start(tail: &[u8]) -> Option<usize> {
    if tail.len() < 8 {
        return None;
    }
    let modules = rd32(tail, 0) as usize;
    let blobs = rd32(tail, 4) as usize;
    if modules > (tail.len() - 8) / MODULE_ROW {
        return None;
    }
    let rows_end = 8 + MODULE_ROW * modules;
    if blobs > tail.len() - rows_end {
        return None;
    }
    Some(rows_end + blobs)
}

/// Where the local fun rows of the reflection tail `tail` start and how many there are: after the
/// module rows and blobs (`table_start`), 8-aligned, a header `(rows, 0)` with `rows > 0` and
/// exactly `rows` rows to the end of `tail` when `local_funs`; no rows and nothing after the blobs
/// otherwise. `None` when `tail` is not so shaped.
#[allow(clippy::question_mark)]
pub(crate) fn table_rows(tail: &[u8], local_funs: bool) -> Option<(usize, usize)> {
    let start = match table_start(tail) {
        Some(start) => start,
        None => return None,
    };
    if local_funs {
        let first = start + (8 - start % 8) % 8;
        if first > tail.len() {
            return None;
        }
        if tail.len() - first < 8 {
            return None;
        }
        if rd32(tail, first + 4) != 0 {
            return None;
        }
        let rows = rd32(tail, first) as usize;
        if rows == 0 {
            return None;
        }
        if rows > (tail.len() - first - 8) / ROW {
            return None;
        }
        if tail.len() - first - 8 != ROW * rows {
            return None;
        }
        Some((first + 8, rows))
    } else if tail.len() != start {
        None
    } else {
        Some((start, 0))
    }
}

/// **The reflection tail's local fun rows are the program's closures** (fail closed):
/// - the tail is the module rows and blobs, then (exactly when `local_funs`) a local fun table
///   and nothing else;
/// - the rows' x-entries strictly increase (the runtime binary-searches the rows), and every
///   row's x-entry is the x-entry of exactly one function `g` of `prog` (`out.funcs[g]`; the
///   non-zero x-entries increase with `g`), with `g`'s module and name, and a free count at most
///   `g`'s parameters;
/// - every `MakeFun g free` of `prog` has the row `(xentry g, free)`;
/// - in the certified build (`certified`), every row's function is a `MakeFun` target, so the
///   rows are exactly the program's closures.
///
/// The function's user arity is `nparams - free`, as `beamrt_make_fun` builds the closure.
///
/// Not checked: a row's `old_index`, `new_index` and `old_uniq` (bytes 16..28), the BEAM FunT
/// identity `erlang:fun_info`, fun equality and `term_to_binary` report. They are reflection
/// metadata outside the program's semantics (a local closure is `(module, function index)` with
/// its free count), so a wrong value there changes what those BIFs report, not which code runs.
pub(crate) fn check_local_funs(
    prog: &PhysMachProgram,
    out: &CompiledProgram,
    tail: &[u8],
    local_funs: bool,
    certified: bool,
) -> bool {
    let n = prog.functions.len();
    if out.funcs.len() != n {
        return false;
    }
    let counts = match make_fun_counts(prog, out.target) {
        Some(counts) => counts,
        None => return false,
    };
    let (first, rows) = match table_rows(tail, local_funs) {
        Some(p) => p,
        None => return false,
    };
    // The functions' non-zero x-entries increase with the function index, so an x-entry names at
    // most one function.
    let mut ok = true;
    let mut prev = 0;
    let mut g = 0;
    while g < n {
        let x = out.funcs[g].xentry;
        if x != 0 {
            ok &= prev < x;
            prev = x;
        }
        g += 1;
    }
    // The rows, by strictly increasing x-entry (the runtime binary-searches them by
    // `(xentry, num_free)`), matched against the functions in the same order.
    let mut row_free = alloc::vec![NO_COUNT; n];
    let mut last = 0;
    let mut g = 0;
    let mut r = 0;
    while r < rows {
        let at = first + ROW * r;
        let x = rd32(tail, at);
        let free = rd32(tail, at + 4);
        ok &= last < x;
        last = x;
        let mut seek = true;
        while seek {
            if g < n {
                if out.funcs[g].xentry < x {
                    g += 1;
                } else {
                    seek = false;
                }
            } else {
                seek = false;
            }
        }
        if g < n {
            if (out.funcs[g].xentry == x) & (free != NO_COUNT) {
                let f = &prog.functions[g];
                ok &= (rd32(tail, at + 8) == f.mod_atom)
                    & (rd32(tail, at + 12) == f.fun_atom)
                    & (free <= f.nparams)
                    & ((counts[g] == NO_COUNT) | (counts[g] == free))
                    & (!certified | (counts[g] != NO_COUNT));
                row_free[g] = free;
            } else {
                ok = false;
            }
        } else {
            ok = false;
        }
        r += 1;
    }
    let mut g = 0;
    while g < n {
        ok &= (counts[g] == NO_COUNT) | (row_free[g] == counts[g]);
        g += 1;
    }
    ok
}

/// Whether `v` is function `g`'s FunT index `fun_index[g]`, which exists (in bounds and not
/// `ssa::program::NO_FUN_INDEX`).
fn index_ok(fun_index: &[u32], g: usize, v: u32) -> bool {
    if g < fun_index.len() {
        (fun_index[g] != crate::ssa::program::NO_FUN_INDEX) & (fun_index[g] == v)
    } else {
        false
    }
}

/// Row `g`'s free count `v` is the FunT's (`fun_free[g]`, a FunT entry exists).
fn free_ok(fun_free: &[u32], g: usize, v: u32) -> bool {
    if g < fun_free.len() {
        (fun_free[g] != crate::ssa::program::NO_FUN_INDEX) & (fun_free[g] == v)
    } else {
        false
    }
}

/// **The linked local fun rows carry the functions' FunT indices** (FUNINDEX-OF-IMAGE, fail
/// closed): the rows of `out`'s `.rodata` read as the runtime reads them (the export table's
/// header word at `+ 4`: `REFLECTION` set, the displacement to the reflection tail, `LOCAL_FUNS`
/// the low bit; the tail's rows, `table_rows`), and as the proofs read them (`localFunRows`), give
/// the function `g` whose x-entry a row has the row's `new_index` (bytes 20..24) equal to
/// `fun_index[g]`, the FunT index the lift gives `g` (`ssa::program::fun_index_table`). Also
/// checked, so that "the row of an x-entry" is one row: the rows' x-entries strictly increase and
/// the functions' non-zero x-entries increase with the function index (as `check_local_funs`).
///
/// The row's `num_free` (bytes 4..8) is also checked equal to `fun_free[g]`, the FunT's free count
/// (IMAGE-FUNS: the image's closure signature is the FunT's).
///
/// `beamrt_make_fun` interns a closure of `g` under that `new_index` (`program::local_fun`), the
/// `Prog.funIndexAt g` of `RowSem.makeFun` (`ProgOfImage.funIndexAt`). No rows (no `REFLECTION`
/// header, or a tail without a local fun table) is no closure identity to check.
///
/// Why accepting an unreadable table is safe: this reads the rows exactly as the runtime's loader
/// and the proofs' `localFunIndexedRows` do (the export header's `REFLECTION` bit and
/// displacement, then `table_rows`). When this finds no rows, the runtime has no local fun row to
/// intern a closure under and the model's table (`programFuns`) is empty, so there is no identity
/// to disagree on; `check_local_funs` (in `finish_checked`, before this check) has already refused
/// a certified image whose `MakeFun` targets have no row.
pub(crate) fn check_linked_indices(out: &CompiledProgram, fun_index: &[u32], fun_free: &[u32]) -> bool {
    let rodata = &out.rodata;
    let off = match crate::encode::verify::export_table_offset(out) {
        Some(off) => off,
        None => return true,
    };
    if off > rodata.len() {
        return true;
    }
    if rodata.len() - off < 8 {
        return true;
    }
    let fmt = rd32(rodata, off + 4);
    if fmt >> 31 == 0 {
        return true;
    }
    let disp = (fmt & 0x7fff_ffff) as usize - (fmt % 8) as usize;
    if disp > rodata.len() - off {
        return true;
    }
    let tail = &rodata[off + disp..];
    let (first, rows) = match table_rows(tail, fmt % 8 == 1) {
        Some(p) => p,
        None => return true,
    };
    let n = out.funcs.len();
    let mut ok = true;
    let mut prev = 0;
    let mut g = 0;
    while g < n {
        let x = out.funcs[g].xentry;
        if x != 0 {
            ok &= prev < x;
            prev = x;
        }
        g += 1;
    }
    let mut last = 0;
    let mut g = 0;
    let mut r = 0;
    while r < rows {
        let at = first + ROW * r;
        let x = rd32(tail, at);
        ok &= last < x;
        last = x;
        let mut seek = true;
        while seek {
            if g < n {
                if out.funcs[g].xentry < x {
                    g += 1;
                } else {
                    seek = false;
                }
            } else {
                seek = false;
            }
        }
        if g < n && out.funcs[g].xentry == x {
            ok &= index_ok(fun_index, g, rd32(tail, at + 20));
            ok &= free_ok(fun_free, g, rd32(tail, at + 4));
        }
        r += 1;
    }
    ok
}

/// **The linked local fun rows' closure identities are distinct** (CLOSURE-KEY-UNIQUE, fail
/// closed): no two rows of `out`'s `.rodata`, read as `check_linked_indices` reads them, share
/// the key `(mod_atom, new_index)` (bytes 8..12 and 20..24).
///
/// The runtime finds a closure's row by `(x-entry, num_free)` (`program::local_fun`, a binary
/// search) and gives the closure that row's `(mod_atom, new_index)`; the proofs' table
/// (`programFuns`) finds a closure's signature by `(mod_atom, new_index)`, the first such row.
/// The x-entries are distinct (`check_linked_indices`), so the runtime's row is the only row
/// with its x-entry; with this check it is also the only row with its key, so the first row
/// `programFuns` takes is that row. Today the validator's per-module FunT index and label
/// uniqueness and `check_linked_indices` already imply it; this states it on the image, where
/// the loader and `programFuns` read it, so no later change to the FunT plan can break it
/// silently. No rows is no key to repeat.
pub(crate) fn check_linked_keys_unique(out: &CompiledProgram) -> bool {
    let rodata = &out.rodata;
    let off = match crate::encode::verify::export_table_offset(out) {
        Some(off) => off,
        None => return true,
    };
    if off > rodata.len() {
        return true;
    }
    if rodata.len() - off < 8 {
        return true;
    }
    let fmt = rd32(rodata, off + 4);
    if fmt >> 31 == 0 {
        return true;
    }
    let disp = (fmt & 0x7fff_ffff) as usize - (fmt % 8) as usize;
    if disp > rodata.len() - off {
        return true;
    }
    let tail = &rodata[off + disp..];
    let (first, rows) = match table_rows(tail, fmt % 8 == 1) {
        Some(p) => p,
        None => return true,
    };
    let mut keys: Vec<u64> = Vec::with_capacity(rows);
    let mut r = 0;
    while r < rows {
        let at = first + ROW * r;
        keys.push(((rd32(tail, at + 8) as u64) << 32) | rd32(tail, at + 20) as u64);
        r += 1;
    }
    crate::opt::util::sort_u64(&mut keys);
    let mut ok = true;
    let mut k = 1;
    while k < keys.len() {
        ok &= keys[k - 1] < keys[k];
        k += 1;
    }
    ok
}
