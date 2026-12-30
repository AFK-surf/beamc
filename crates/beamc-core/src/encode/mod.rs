//! V7: Pure Rust x86-64 & AArch64 machine code encoders + metadata tables (Track 2: opus-backend).
//!
//! Output (`CompiledProgram`) is object-format neutral: `.text` bytes, `.rodata` bytes (pure data),
//! `relro` bytes (data with absolute relocations, emitted as `.data.rel.ro` / `__DATA,__const`),
//! relocations against named symbols, and symbol definitions. `beamc-driver` turns it into
//! ELF64 or Mach-O relocatable objects.
//!
//! Static tables (all little-endian, 8-byte aligned, symbol names without the Mach-O `_` prefix):
//! - `beamc_atom_table` (rodata): `u32 count, u32 0`, then `count × {u32 offset, u32 len}` into the
//!   string blob that follows the entries.
//! - `beamc_export_table` (rodata): a header and 24-byte entries sorted by module, function and
//!   arity. Code, C-ABI wrapper and x-entry are offsets from `beamc_code_start`; absent wrappers
//!   and x-entries use zero.
//! - `beamc_literals` (relro) and `beamc_pure_literals` (rodata): static literal objects.
//! - `beamc_record_table` (rodata): a header, `count × {u32 mod, u32 name, u32 exported,
//!   u32 nfields, u32 first_field, u32 0}`, then fields `{u32 atom, u32 has_default, u64 term}`.
//! - `beamc_on_load_table` (rodata): a header followed by module IDs and x-entry offsets.
//! - `beamc_prim_table` (rodata): `u32 count, u32 0`, `count × {u32 opcode, u32 payload_off,
//!   u32 payload_len, u32 0}`, payload blob (see `serialize_prim`); indexed by the `desc`
//!   argument of `beamrt_prim(ctx, desc, nargs)`.
//! - `beamc_stackmap_table` (rodata): `u32 count, u32 nroots`, then `count × {u32 pc_offset,
//!   u16 frame_size, u16 nroots, u32 first_root, u32 0}` sorted by `pc_offset`, then
//!   `nroots × {u8 loc_kind, u8 root_kind, i16 reg_or_slot}`.
//! - `beamc_pcln_table` (rodata): PC-sorted line rows, a sparse array of inline parents,
//!   and an MFA per run of rows. The table ends with sorted unique module IDs.
//!
//! `pc_offset`s are relative to the `beamc_code_start` symbol (offset 0 of `.text`); a StackMap
//! `pc_offset` is the return address of the call (`ctx.saved_pc` for runtime calls), and every
//! StackSlot root is an `sp`-relative byte offset in the frame of that pc.

// The Aeneas-extractable subset is written on purpose with explicit `while` loops, `match`
// instead of `Option` combinators, comparisons instead of `Range::contains`, and `Vec::resize`.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_map,
    clippy::manual_filter,
    clippy::manual_is_multiple_of,
    clippy::manual_div_ceil,
    clippy::match_like_matches_macro,
    clippy::collapsible_match,
    clippy::implicit_saturating_add,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]

pub mod aarch64;
pub mod x86_64;

use crate::abi::{self, PclnEntry, StackMapEntry};
use crate::abi::{
    encode_atom, encode_small, make_header, HDR_BIGNUM_NEG, HDR_BIGNUM_POS, HDR_EXPORT, HDR_FLOAT,
    HDR_HEAP_BIN, HDR_MAP, HDR_NATIVE_RECORD, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_LIST,
    TERM_NIL, TERM_THE_NON_VALUE, ATOM_FALSE, ATOM_TRUE, NATIVE_RECORD_FIXED_WORDS,
};
use crate::mach::{MachOp, PhysMachFunction, PhysMachProgram, SymRef, SYM_XRET};
use crate::ssa::{BsKind, FloatOp, LitNode, PrimOp, RecordRef, RecordScope, TypeTest};
use crate::{CompileError, Target};
use alloc::string::String;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocKind {
    /// x86-64 `call rel32` / `jmp rel32` to a symbol (`R_X86_64_PLT32`, addend -4).
    X86PcRel32,
    /// x86-64 PC-relative data reference (`R_X86_64_PC32`, addend -4).
    X86Pc32,
    /// AArch64 `bl`/`b` (`R_AARCH64_CALL26` / `ARM64_RELOC_BRANCH26`).
    AArch64Call26,
    /// AArch64 `adrp` (`R_AARCH64_ADR_PREL_PG_HI21` / `ARM64_RELOC_PAGE21`).
    AArch64AdrpPage21,
    /// AArch64 `add #lo12` (`R_AARCH64_ADD_ABS_LO12_NC` / `ARM64_RELOC_PAGEOFF12`).
    AArch64AddLo12,
    /// 64-bit absolute address (`R_X86_64_64` / `R_AARCH64_ABS64` / `ARM64_RELOC_UNSIGNED`).
    Abs64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Relocation {
    pub offset: u32,
    pub symbol: String,
    pub kind: RelocKind,
    pub addend: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymSection {
    Text,
    Rodata,
    Relro,
    Bss,
}
/// A symbol defined by the compiled program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefinedSymbol {
    pub name: String,
    pub section: SymSection,
    pub offset: u32,
    pub size: u32,
    pub global: bool,
    pub is_func: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledFunc {
    pub symbol: String,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub text_offset: u32,
    pub text_len: u32,
    /// Code-relative x-entry offset, or zero when this function has no x-entry.
    pub xentry: u32,
    /// C-ABI entry wrapper (`uint64_t sym(ProcessCtx*, args...)`), when generated.
    pub cabi_symbol: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledProgram {
    pub target: Target,
    pub atom_table: Vec<String>,
    pub text: Vec<u8>,
    /// Relocations applied to `.text`.
    pub relocs: Vec<Relocation>,
    pub funcs: Vec<CompiledFunc>,
    pub rodata: Vec<u8>,
    pub relro: Vec<u8>,
    pub literal_bss_size: u32,
    pub relro_relocs: Vec<Relocation>,
    pub symbols: Vec<DefinedSymbol>,
    pub stack_maps: Vec<StackMapEntry>,
    pub pcln: Vec<PclnEntry>,
    /// Atoms the program's module reflection data (`Attr`/`CInf`, read back by
    /// `module_info/1`) yields at run time beyond `atom_table`, recorded by
    /// `module_reflection::attach`.
    pub reflection_atoms: Vec<String>,
    /// The reduction-check sites of `.text` (`REDS-SITE`): `(address, cost)` of every
    /// `reds_left -= cost` + `jle yield` pair `verify::verify_encoded` walked, sorted by address.
    /// Filled only by a validated encoding (`encode_program`, the driver with validation on);
    /// empty otherwise.
    pub reds_sites: Vec<(u32, u32)>,
    /// The address of every step of the encoder's witness (`EncodeWitness::steps`), per function
    /// and per step, as `verify_encoded` walked them: where the step's own bytes are (the
    /// function body, or the stub an outlined step's bytes live in). An outlined step's address
    /// is inside the stub shared by all its call sites, so the steps of several callers get the
    /// same address. A zero-length step at a function's end has the function's end address.
    /// Filled only by a validated encoding; empty otherwise.
    pub step_addrs: Vec<Vec<u32>>,
    /// Every safepoint (`PhysMachFunction::safepoints`), per function and per safepoint, as
    /// `verify_encoded` walked and checked it: `(return address, kept)`. The return address is
    /// the code-relative byte offset its call returns to; `kept` says whether `stack_maps` holds
    /// the safepoint's row there (a safepoint referenced only by calls that need no stack map has
    /// none). Filled only by a validated encoding; empty otherwise.
    pub safepoint_rets: Vec<Vec<(u32, bool)>>,
}

/// Encode `prog` and validate the final `.text` and its metadata against `prog`
/// (`verify::verify_encoded`, fail-closed). It validates **unconditionally**: only the driver
/// has the off-by-default switch. A caller pays the validator's cost (+13 % to +20 % of a cold
/// 4-thread build at the time of writing); `encode_program_witness` is the unvalidated form.
pub fn encode_program(
    prog: &PhysMachProgram,
    target: Target,
) -> Result<CompiledProgram, CompileError> {
    match encode_program_witness(prog, target) {
        Ok((out, w)) => match verify::verify_encoded_layout(prog, &out, &w) {
            Ok((sites, steps, rets)) => {
                let mut out = out;
                out.reds_sites = sites;
                out.step_addrs = steps;
                out.safepoint_rets = rets;
                Ok(out)
            }
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// Encode `prog` without validation, returning the untrusted witness for
/// `verify::verify_encoded` (tests and mutation checks).
pub fn encode_program_witness(
    prog: &PhysMachProgram,
    target: Target,
) -> Result<(CompiledProgram, EncodeWitness), CompileError> {
    match target {
        Target::LinuxX86_64 => x86_64::encode_witness(prog),
        Target::LinuxAArch64 | Target::MacOSAArch64 => aarch64::encode_witness(prog, target),
    }
}

/// `encode_program_witness` in the plain encoding (`EncodeCtx::plain`): the certified build's
/// encoder, whose every step the validator's certified rules cover.
pub fn encode_program_witness_plain(
    prog: &PhysMachProgram,
    target: Target,
) -> Result<(CompiledProgram, EncodeWitness), CompileError> {
    match target {
        Target::LinuxX86_64 => x86_64::encode_witness_with(prog, true),
        Target::LinuxAArch64 | Target::MacOSAArch64 => aarch64::encode_witness_with(prog, target, true),
    }
}

/// How the encoder grouped each function's Mach ops (untrusted; see `verify`).
#[derive(Clone, Debug)]
pub struct EncodeWitness {
    pub steps: Vec<Vec<verify::Step>>,
    prims: PrimTable,
}

/// Straight-line outlineable instruction run inside a function's `text` (x86-64).
/// Guaranteed: no internal labels, branches, safepoints, relocations, fixups, or `[rsp]` accesses
/// within the call-eligible prefix `insn_ends[..call_end_count]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutlineRun {
    /// Post-relax byte offset of the first instruction in `FuncCode::text`.
    pub start: u32,
    /// Cumulative byte lengths of each instruction from `start` (strictly increasing).
    pub insn_ends: Vec<u16>,
    /// Leading instructions eligible for `call`-outlining (no `FrameExit`/`Ret`).
    pub call_end_count: u16,
    /// Bit 0: `is_cold`, Bit 1: `is_tail` (ends in `Ret`), Bit 2: `in_loop`, Bit 3: `no_call_outline`.
    pub flags: u8,
    /// `(rel_disp_pos, width)` of `[rsp + off]` `Load`/`Store` displacements inside this run
    /// (shifted by `+8` inside `call`-outlined stubs; untouched in `jmp` tail stubs).
    pub rsp_disps: Vec<(u16, u8)>,
}

/// Function-local PC-relative displacement updated when `FuncCode::text` shrinks during outlining.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutlinePatch {
    /// Byte offset of the displacement field in `FuncCode::text`.
    pub disp_pos: u32,
    /// Reference PC from which `target` is measured (`disp = target - base_pc`).
    pub base_pc: u32,
    /// Target byte offset in `FuncCode::text` (pre-outlining).
    pub target: u32,
    /// Displacement width in bytes: `1` (`rel8`) or `4` (`rel32`).
    pub width: u8,
}

/// Per-function outlining metadata carried in `FuncCode` for cross-function machine-code outlining.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct OutlineInfo {
    pub runs: Vec<OutlineRun>,
    pub patches: Vec<OutlinePatch>,
    /// True if the function's hot CFG contains any backedge or direct self-recursion, even when
    /// it has no outlineable runs (used to seed transitive hot-callee protection).
    pub has_hot_loop: bool,
    /// Number of leading entries in `FuncCode::func_fixups` emitted before the function's cold
    /// section. Always populated (even when `runs` is empty) so transitive hot-callee protection
    /// never propagates across cold calls.
    pub hot_fixup_count: u32,
}

/// The machine code of one function, encoded on its own (Track 8B): positions (`text`
/// offsets of relocations, call fixups and safepoint pcs, `layout.start == 0`) are relative to
/// the function's first byte, which is aligned to `FuncCode::align` in the final `.text`. Encoding a
/// function reads its body and the encoding context, so the driver can encode functions
/// concurrently before `assemble_program` lays them out in order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncCode {
    pub text: Vec<u8>,
    pub relocs: Vec<Relocation>,
    pub func_fixups: Vec<FuncFixup>,
    pub prim_fixups: Vec<PrimFixup>,
    /// x86-64 `lea rip` references to x-entries / `beamc_xret` (AArch64: always empty).
    pub sym_fixups: Vec<(u32, SymRef)>,
    pub layout: FuncLayout,
    pub meta: FuncMeta,
    /// Required `.text` entry alignment in bytes (`16` for hot looping/recursive functions,
    /// `4` for jump-table or AArch64 cold functions, `1` for x86-64 cold functions).
    pub align: u8,
    /// Per-function outlining metadata (x86-64 and AArch64).
    pub outline: OutlineInfo,
    /// Untrusted encoding witness for `verify`: how the encoder grouped the Mach ops.
    pub steps: Vec<verify::Step>,
}

/// A function's symbol and its StackMap / Pcln entries (pcs relative to the function's
/// start until `assemble_functions` places it; Pcln starts with the function-entry row).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncMeta {
    pub symbol: String,
    pub stack_maps: Vec<StackMapEntry>,
    pub pcln: Vec<PclnEntry>,
    /// Some safepoint has no emitted call (reported by `finish_program`).
    pub missing_safepoint: bool,
}

/// Shared export information and the primitive descriptor plan for assembly.
#[derive(Debug)]
pub struct EncodeCtx {
    prims: PrimTable,
    exports: Vec<u32>,
    /// Plain encoding (the certified build, `encode_program_witness_plain`): every Mach op on
    /// its own (`emit_op`), except a primitive descriptor, a runtime call, a jump table and a
    /// stack growth, each one lowered sequence of per-op emission. No cold copies, setup groups,
    /// fused pairs, primitive call sites or outlining.
    plain: bool,
}

pub fn encode_context(prog: &PhysMachProgram) -> Result<EncodeCtx, CompileError> {
    EncodeCtx::from_parts(
        &prog.functions,
        &prog.exports,
    )
}

/// `encode_context` for the plain encoding (see `EncodeCtx::plain`).
pub fn encode_context_plain(prog: &PhysMachProgram) -> Result<EncodeCtx, CompileError> {
    let mut ctx = encode_context(prog)?;
    ctx.plain = true;
    Ok(ctx)
}

/// Placeholder `FuncMeta` (filled by `encode_function_code`).
pub fn empty_meta() -> FuncMeta {
    FuncMeta {
        symbol: String::new(),
        stack_maps: Vec::new(),
        pcln: Vec::new(),
        missing_safepoint: false,
    }
}

/// Encode function `fi` of `prog` on its own.
pub fn encode_function_code(
    prog: &PhysMachProgram,
    ctx: &EncodeCtx,
    fi: usize,
    target: Target,
) -> Result<FuncCode, CompileError> {
    if fi >= prog.functions.len() || fi >= ctx.exports.len() {
        return Err(enc_err("function index out of range"));
    }
    let r = match target {
        Target::LinuxX86_64 => x86_64::encode_function_code_with(prog, fi, ctx.plain),
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            aarch64::encode_function_code_with(prog, fi, ctx.wide_prim_ids(target), ctx.plain)
        }
    };
    match r {
        Ok(mut c) => {
            c.meta = function_meta(prog, fi, ctx.exports[fi] != u32::MAX, &c.layout);
            Ok(c)
        }
        Err(e) => Err(e),
    }
}

/// Symbol, StackMap and Pcln entries of function `fi` from its layout: the entry row, then
/// one StackMap + Pcln row per safepoint in pc order (safepoint pcs are emitted in increasing
/// order except that cold paths follow the main body; insertion sort, stable).
/// Whether a runtime helper call requires `StackMap` / `Pcln` metadata at its return PC.
/// Fail-closed: only runtime helpers proven to never allocate on the process heap, trigger GC,
/// raise an exception, or walk the stack return `false`.
fn rt_sym_needs_stack_map(sym: crate::mach::RtSym) -> bool {
    match sym {
        crate::mach::RtSym::BifCmp => false,
        _ => true,
    }
}

pub fn function_meta(
    prog: &PhysMachProgram,
    fi: usize,
    exported: bool,
    lay: &FuncLayout,
) -> FuncMeta {
    let f = &prog.functions[fi];
    let mut m = FuncMeta {
        symbol: func_symbol(prog, f, exported),
        stack_maps: Vec::with_capacity(f.safepoints.len()),
        pcln: Vec::with_capacity(f.safepoints.len() + 1),
        missing_safepoint: false,
    };
    m.pcln.push(PclnEntry {
        pc_offset: lay.start,
        mod_atom: f.mod_atom,
        fun_atom: f.fun_atom,
        arity: f.arity,
        line: 0,
        inline_parent: -1,
    });
    let mut k = 0;
    while k < f.safepoints.len() {
        if lay.safepoint_pcs[k] == u32::MAX {
            m.missing_safepoint = true;
        }
        k += 1;
    }
    let mut order: Vec<usize> = Vec::new();
    k = 0;
    while k < f.safepoints.len() {
        let mut pos = order.len();
        order.push(k);
        while pos > 0 && lay.safepoint_pcs[order[pos - 1]] > lay.safepoint_pcs[k] {
            order[pos] = order[pos - 1];
            pos -= 1;
        }
        order[pos] = k;
        k += 1;
    }
    // Fail-closed safepoint metadata filtering: retain StackMap/Pcln by default, omitting a
    // safepoint only when it is referenced at least once and every reference satisfies
    // `!rt_sym_needs_stack_map(sym)`.
    let mut sp_seen_any = alloc::vec![false; f.safepoints.len()];
    let mut sp_seen_needed = alloc::vec![false; f.safepoints.len()];
    let mut op_i = 0;
    while op_i < f.ops.len() {
        match f.ops[op_i] {
            MachOp::CallRt { sym, safepoint } => {
                let si = safepoint as usize;
                if si < sp_seen_any.len() {
                    sp_seen_any[si] = true;
                    if rt_sym_needs_stack_map(sym) {
                        sp_seen_needed[si] = true;
                    }
                }
            }
            MachOp::CallFunc { safepoint, .. } | MachOp::CallInd { safepoint, .. } => {
                let si = safepoint as usize;
                if si < sp_seen_any.len() {
                    sp_seen_any[si] = true;
                    sp_seen_needed[si] = true;
                }
            }
            _ => {}
        }
        op_i += 1;
    }
    k = 0;
    while k < order.len() {
        let si = order[k];
        if sp_seen_any[si] && !sp_seen_needed[si] {
            k += 1;
            continue;
        }
        let pc = lay.safepoint_pcs[si];
        m.stack_maps.push(StackMapEntry {
            pc_offset: pc,
            frame_size: f.frame_size as u16,
            roots: f.safepoints[si].roots.clone(),
        });
        m.pcln.push(PclnEntry {
            pc_offset: pc,
            mod_atom: f.mod_atom,
            fun_atom: f.fun_atom,
            arity: f.arity,
            line: f.safepoints[si].line,
            inline_parent: -1,
        });
        k += 1;
    }
    m
}

/// Patch local primitive IDs, lay out function code and emit wrappers and static tables.
pub fn assemble_program(
    prog: &PhysMachProgram,
    ctx: EncodeCtx,
    target: Target,
    mut codes: Vec<FuncCode>,
) -> Result<CompiledProgram, CompileError> {
    if codes.len() != prog.functions.len() {
        return Err(enc_err("one encoded body per function expected"));
    }
    ctx.prims.patch(target, &mut codes)?;
    match target {
        Target::LinuxX86_64 => x86_64::assemble_code(prog, codes, ctx.prims),
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            aarch64::assemble_code(prog, target, codes, ctx.prims)
        }
    }
}

/// Text being assembled from per-function code (see `FuncCode`), with absolute positions.
pub struct Assembly {
    pub text: Vec<u8>,
    pub relocs: Vec<Relocation>,
    pub func_fixups: Vec<FuncFixup>,
    pub sym_fixups: Vec<(u32, SymRef)>,
    pub layouts: Vec<FuncLayout>,
    pub metas: Vec<FuncMeta>,
}

/// Choose the `.text` entry alignment for function `fi`:
/// - `16` bytes if the hot body (`0..cold_start`) contains a backward branch (loop backedge)
///   or calls/tail-jumps itself (recursion), preserving front-end fetch/decode alignment on
///   hot loops (ignoring cold-tail rejoin jumps from `GrowStack` / `Yield` / `GcAlloc` stubs);
/// - at least `4` bytes if the function contains inline 4-byte jump tables;
/// - `min_align` otherwise (`1` on x86-64, `4` on AArch64).
pub(super) fn function_alignment(
    f: &PhysMachFunction,
    fi: usize,
    target: Target,
    min_align: usize,
) -> usize {
    let ret0 = crate::mach::reg_info(target).rets[0];
    let cold_start = crate::mach::find_cold_start(&f.ops, ret0, target == Target::LinuxX86_64);
    let mut seen = alloc::vec![false; f.num_labels as usize];
    let mut i = 0;
    while i < cold_start {
        match f.ops[i] {
            MachOp::Label(l) => {
                if (l as usize) < seen.len() {
                    seen[l as usize] = true;
                }
            }
            MachOp::Jmp { label } | MachOp::Jcc { label, .. } => {
                if (label as usize) < seen.len() && seen[label as usize] {
                    return 16;
                }
            }
            MachOp::CallFunc { func, .. } | MachOp::TailJmpFunc { func, .. } => {
                if func as usize == fi {
                    return 16;
                }
            }
            _ => {}
        }
        i += 1;
    }
    if !f.jump_tables.is_empty() && min_align < 4 {
        4
    } else {
        min_align.max(1)
    }
}

/// Compute a deterministic `.text` function placement order that clusters boot/entry-reachable
/// hot paths and hot loops at the front of `.text` while pushing cold/rarely-reached functions to
/// the tail, reducing page-cache `RssFile` fragmentation at zero binary-size cost.
///
/// `PhysMachProgram` does not carry CLI `--entry`, so Tier 0 seeds the first input module
/// (`prog.functions[0].mod_atom`), all `on_load` hooks, and any exported `main/0` or `main/1`
/// entry points, then expands via deterministic BFS over hot-region static call edges
/// (`func_fixups[..hot_fixup_count]`).
pub(super) fn compute_text_order(codes: &[FuncCode], prog: &PhysMachProgram) -> Vec<usize> {
    let n = codes.len();
    let mut order = Vec::with_capacity(n);
    if n <= 1 {
        if n == 1 {
            order.push(0);
        }
        return order;
    }
    let mut placed = alloc::vec![false; n];
    let n_funcs = prog.functions.len().min(n);

    // Tier 0: Seed first module, `on_load` hooks, and exported `main/0..=1` in O(N + |on_load| + |exports|),
    // then expand via deterministic BFS over hot-region static call edges.
    let mut is_seed = alloc::vec![false; n_funcs];
    if n_funcs > 0 {
        let first_mod = prog.functions[0].mod_atom;
        let mut fi = 0;
        while fi < n_funcs {
            if prog.functions[fi].mod_atom == first_mod {
                is_seed[fi] = true;
            }
            fi += 1;
        }
    }
    let mut oi = 0;
    while oi < prog.on_load.len() {
        let fi = prog.on_load[oi].0 as usize;
        if fi < n_funcs {
            is_seed[fi] = true;
        }
        oi += 1;
    }
    let mut ei = 0;
    while ei < prog.exports.len() {
        let (_, fun_atom, arity, func_id) = prog.exports[ei];
        let fi = func_id.0 as usize;
        if arity <= 1
            && fi < n_funcs
            && (fun_atom as usize) < prog.atom_table.len()
            && prog.atom_table[fun_atom as usize] == "main"
        {
            is_seed[fi] = true;
        }
        ei += 1;
    }
    let mut queue = Vec::new();
    let mut fi = 0;
    while fi < n_funcs {
        if is_seed[fi] {
            placed[fi] = true;
            queue.push(fi);
        }
        fi += 1;
    }
    let mut head = 0;
    while head < queue.len() {
        let caller = queue[head];
        head += 1;
        order.push(caller);
        let fixups = &codes[caller].func_fixups;
        let hot_limit = (codes[caller].outline.hot_fixup_count as usize).min(fixups.len());
        let mut ei = 0;
        while ei < hot_limit {
            let callee = fixups[ei].func as usize;
            if callee < n_funcs && !placed[callee] {
                placed[callee] = true;
                queue.push(callee);
            }
            ei += 1;
        }
    }

    // Tier 1: Remaining hot-loop / 16-byte-aligned functions (clustered together after boot).
    fi = 0;
    while fi < n_funcs {
        if !placed[fi] && (codes[fi].outline.has_hot_loop || codes[fi].align >= 16) {
            placed[fi] = true;
            order.push(fi);
        }
        fi += 1;
    }

    // Tier 2: Remaining non-boot/cold functions (and trailing cold-pool stubs) in module order.
    fi = 0;
    while fi < n {
        if !placed[fi] {
            placed[fi] = true;
            order.push(fi);
        }
        fi += 1;
    }
    order
}

/// Append every function's code at its required `FuncCode::align` boundary (padding with the
/// 4-byte pattern `fill`, e.g. `int3` ×4 or `brk #0`), relocating its positions.
pub fn assemble_functions(codes: Vec<FuncCode>, fill: [u8; 4]) -> Assembly {
    let mut order = Vec::with_capacity(codes.len());
    let mut i = 0;
    while i < codes.len() {
        order.push(i);
        i += 1;
    }
    assemble_functions_ordered(codes, fill, &order)
}

/// Append functions into `.text` in `order` while keeping `Assembly::layouts` and `Assembly::metas`
/// indexed by original function ID (`0..codes.len()`).
pub(super) fn assemble_functions_ordered(
    mut codes: Vec<FuncCode>,
    fill: [u8; 4],
    order: &[usize],
) -> Assembly {
    let n = codes.len();
    #[cfg(debug_assertions)]
    {
        debug_assert_eq!(order.len(), n, "assemble_functions_ordered: order length mismatch");
        let mut seen = alloc::vec![false; n];
        let mut idx = 0;
        while idx < order.len() {
            let fi = order[idx];
            debug_assert!(
                fi < n && !seen[fi],
                "assemble_functions_ordered: invalid permutation"
            );
            seen[fi] = true;
            idx += 1;
        }
    }
    let mut total = 0usize;
    let mut i = 0;
    while i < n {
        let align = usize::from(codes[i].align.max(1));
        total += codes[i].text.len() + (align - 1);
        i += 1;
    }
    let mut layouts = Vec::with_capacity(n);
    let mut metas = Vec::with_capacity(n);
    i = 0;
    while i < n {
        layouts.push(FuncLayout {
            start: 0,
            len: 0,
            safepoint_pcs: Vec::new(),
        });
        metas.push(FuncMeta {
            symbol: String::new(),
            stack_maps: Vec::new(),
            pcln: Vec::new(),
            missing_safepoint: false,
        });
        i += 1;
    }
    let mut a = Assembly {
        text: Vec::with_capacity(total),
        relocs: Vec::new(),
        func_fixups: Vec::new(),
        sym_fixups: Vec::new(),
        layouts,
        metas,
    };
    let mut oi = 0;
    while oi < order.len() {
        let fi = order[oi];
        let align = usize::from(codes[fi].align.max(1));
        while !a.text.len().is_multiple_of(align) {
            let k = a.text.len() % 4;
            a.text.push(fill[k]);
        }
        let base = a.text.len() as u32;
        let c = &mut codes[fi];
        a.text.extend_from_slice(&c.text);
        let mut k = 0;
        while k < c.relocs.len() {
            c.relocs[k].offset += base;
            k += 1;
        }
        a.relocs.append(&mut c.relocs);
        k = 0;
        while k < c.func_fixups.len() {
            a.func_fixups.push(FuncFixup {
                pos: c.func_fixups[k].pos + base,
                func: c.func_fixups[k].func,
            });
            k += 1;
        }
        k = 0;
        while k < c.sym_fixups.len() {
            a.sym_fixups.push((c.sym_fixups[k].0 + base, c.sym_fixups[k].1));
            k += 1;
        }
        let mut pcs = core::mem::take(&mut c.layout.safepoint_pcs);
        k = 0;
        while k < pcs.len() {
            if pcs[k] != u32::MAX {
                pcs[k] += base;
            }
            k += 1;
        }
        a.layouts[fi] = FuncLayout {
            start: c.layout.start + base,
            len: c.layout.len,
            safepoint_pcs: pcs,
        };
        let mut m = FuncMeta {
            symbol: core::mem::take(&mut c.meta.symbol),
            stack_maps: core::mem::take(&mut c.meta.stack_maps),
            pcln: core::mem::take(&mut c.meta.pcln),
            missing_safepoint: c.meta.missing_safepoint,
        };
        k = 0;
        while k < m.stack_maps.len() {
            m.stack_maps[k].pc_offset = m.stack_maps[k].pc_offset.wrapping_add(base);
            k += 1;
        }
        k = 0;
        while k < m.pcln.len() {
            m.pcln[k].pc_offset = m.pcln[k].pc_offset.wrapping_add(base);
            k += 1;
        }
        a.metas[fi] = m;
        oi += 1;
    }
    a
}

pub(crate) fn enc_err(msg: &str) -> CompileError {
    CompileError::new("encode", String::from(msg))
}

// ---------------------------------------------------------------------------------------------
// Symbol naming.
// ---------------------------------------------------------------------------------------------

fn hex_digit(n: u8) -> char {
    if n < 10 {
        (b'0' + n) as char
    } else {
        (b'a' + n - 10) as char
    }
}

/// Append `s`, escaping every byte outside `[A-Za-z0-9]` as `_xx` (so `__` never occurs).
pub fn mangle_into(out: &mut String, s: &str) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        let plain =
            (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') || (c >= b'0' && c <= b'9');
        if plain {
            out.push(c as char);
        } else {
            out.push('_');
            out.push(hex_digit(c >> 4));
            out.push(hex_digit(c & 15));
        }
        i += 1;
    }
}

pub fn push_u64_dec(out: &mut String, v: u64) {
    let mut digits: Vec<u8> = Vec::new();
    let mut x = v;
    if x == 0 {
        digits.push(b'0');
    }
    while x > 0 {
        digits.push(b'0' + (x % 10) as u8);
        x /= 10;
    }
    let mut i = digits.len();
    while i > 0 {
        i -= 1;
        out.push(digits[i] as char);
    }
}

fn atom_name_into(out: &mut String, atoms: &[String], id: u32) {
    if (id as usize) < atoms.len() {
        mangle_into(out, &atoms[id as usize]);
    } else {
        out.push('a');
        push_u64_dec(out, id as u64);
    }
}

/// `beam__<mod>__<fun>__<arity>` for exported functions, `...__f<id>` for all others.
pub fn func_symbol(prog: &PhysMachProgram, f: &PhysMachFunction, exported: bool) -> String {
    let mut s = String::from("beam__");
    atom_name_into(&mut s, &prog.atom_table, f.mod_atom);
    s.push_str("__");
    atom_name_into(&mut s, &prog.atom_table, f.fun_atom);
    s.push_str("__");
    push_u64_dec(&mut s, f.arity as u64);
    if !exported {
        s.push_str("__f");
        push_u64_dec(&mut s, f.id.0 as u64);
    }
    s
}

/// `beamc_cabi__<mod>__<fun>__<arity>`.
pub fn cabi_symbol(prog: &PhysMachProgram, f: &PhysMachFunction) -> String {
    let mut s = String::from("beamc_cabi__");
    atom_name_into(&mut s, &prog.atom_table, f.mod_atom);
    s.push_str("__");
    atom_name_into(&mut s, &prog.atom_table, f.fun_atom);
    s.push_str("__");
    push_u64_dec(&mut s, f.arity as u64);
    s
}

/// `export_index(prog)[fi]`: index into `prog.exports` of the first export naming function
/// `fi` (`u32::MAX`: none), i.e. `export_of` for every function in one O(F + E) pass.
fn export_index(n: usize, exports: &[(u32, u32, u32, crate::ssa::FuncId)]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    out.resize(n, u32::MAX);
    let mut i = 0;
    while i < exports.len() {
        let f = exports[i].3 .0 as usize;
        if f < out.len() && out[f] == u32::MAX {
            out[f] = i as u32;
        }
        i += 1;
    }
    out
}

/// `per_function[fi]`: whether some entry of `list` (`(function, start, len)`, e.g. the
/// x-entries) belongs to function `fi`.
pub fn has_entry(n: usize, list: &[(usize, u32, u32)]) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    out.resize(n, false);
    let mut i = 0;
    while i < list.len() {
        if list[i].0 < n {
            out[list[i].0] = true;
        }
        i += 1;
    }
    out
}

/// Index into `prog.exports` of the export naming function `fi` (first match), if any.
pub fn export_of(prog: &PhysMachProgram, fi: usize) -> Option<usize> {
    let mut i = 0;
    let mut found = None;
    while i < prog.exports.len() {
        if found.is_none() && prog.exports[i].3 .0 as usize == fi {
            found = Some(i);
        }
        i += 1;
    }
    found
}

// ---------------------------------------------------------------------------------------------
// Little-endian helpers.
// ---------------------------------------------------------------------------------------------

pub fn put_u16(buf: &mut Vec<u8>, v: u16) {
    buf.push((v & 0xFF) as u8);
    buf.push((v >> 8) as u8);
}

pub fn put_u32(buf: &mut Vec<u8>, v: u32) {
    let mut i = 0;
    while i < 4 {
        buf.push(((v >> (8 * i)) & 0xFF) as u8);
        i += 1;
    }
}

pub fn put_u64(buf: &mut Vec<u8>, v: u64) {
    let mut i = 0;
    while i < 8 {
        buf.push(((v >> (8 * i)) & 0xFF) as u8);
        i += 1;
    }
}

// ---------------------------------------------------------------------------------------------
// ABI constants used by the per-op emitters (`{x86_64,aarch64}::emit_op`).
//
// The Lean proofs translate `crate::abi` / `crate::mach` items in their own `abi` slice, and a
// slice cannot re-translate them, so the `encode` slice reads these mirrors instead. Each one is
// checked equal to the ABI original at compile time (and by `rfl` in the proofs).
// ---------------------------------------------------------------------------------------------

pub const CTX_OFF_HEAP_TOP: i32 = 0x00;
pub const CTX_OFF_SCHED_OS_SP: i32 = 0x18;
pub const CTX_OFF_REDS_LEFT: i32 = 0x20;
pub const CTX_OFF_SAVED_PC: i32 = 0x50;
pub const CTX_OFF_SAVED_SP: i32 = 0x58;
/// x86-64 System V integer argument registers (`mach::X86_ARGS`).
pub const X86_ARGS: [u8; 6] = [7, 6, 2, 1, 8, 9];

const _: () = {
    assert!(CTX_OFF_HEAP_TOP == crate::abi::CTX_OFF_HEAP_TOP);
    assert!(CTX_OFF_SCHED_OS_SP == crate::abi::CTX_OFF_SCHED_OS_SP);
    assert!(CTX_OFF_REDS_LEFT == crate::abi::CTX_OFF_REDS_LEFT);
    assert!(CTX_OFF_SAVED_PC == crate::abi::CTX_OFF_SAVED_PC);
    assert!(CTX_OFF_SAVED_SP == crate::abi::CTX_OFF_SAVED_SP);
    let mut i = 0;
    while i < X86_ARGS.len() {
        assert!(X86_ARGS[i] == crate::mach::X86_ARGS[i]);
        i += 1;
    }
    assert!(X86_ARGS.len() == crate::mach::X86_ARGS.len());
};

pub fn patch_u32(buf: &mut [u8], pos: usize, v: u32) {
    let mut i = 0;
    while i < 4 {
        buf[pos + i] = ((v >> (8 * i)) & 0xFF) as u8;
        i += 1;
    }
}

pub fn read_u32(buf: &[u8], pos: usize) -> u32 {
    (buf[pos] as u32)
        | ((buf[pos + 1] as u32) << 8)
        | ((buf[pos + 2] as u32) << 16)
        | ((buf[pos + 3] as u32) << 24)
}

fn align_to(buf: &mut Vec<u8>, a: usize) {
    while buf.len() % a != 0 {
        buf.push(0);
    }
}

// ---------------------------------------------------------------------------------------------
// Shared per-program encoding state.
// ---------------------------------------------------------------------------------------------

/// Pending reference to a compiled function's entry (resolved after layout).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FuncFixup {
    pub pos: u32,
    pub func: u32,
}

/// Per-function code record collected by an architecture encoder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FuncLayout {
    pub start: u32,
    pub len: u32,
    /// Return-address offsets indexed by safepoint index (`u32::MAX` = not emitted).
    pub safepoint_pcs: Vec<u32>,
}

/// Build symbols, StackMap/Pcln entries and the static tables once code layout is known.
/// `relocs` in offset order (stable bottom-up merge sort): a function's symbol references are
/// resolved after its other fixups, so the assembler's list is not in text order. The certified
/// validator requires the windows in order and disjoint (`verify::relocs_disjoint`).
fn relocs_by_offset(relocs: Vec<Relocation>) -> Vec<Relocation> {
    let n = relocs.len();
    let mut a: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        a.push(i as u32);
        i += 1;
    }
    let mut b: Vec<u32> = Vec::new();
    b.resize(n, 0);
    let mut width = 1;
    while width < n {
        let mut lo = 0;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n { lo + 2 * width } else { n };
            let mut x = lo;
            let mut y = mid;
            let mut o = lo;
            while o < hi {
                let take_x = if x < mid && y < hi {
                    relocs[a[x] as usize].offset <= relocs[a[y] as usize].offset
                } else {
                    x < mid
                };
                if take_x {
                    b[o] = a[x];
                    x += 1;
                } else {
                    b[o] = a[y];
                    y += 1;
                }
                o += 1;
            }
            lo = hi;
        }
        core::mem::swap(&mut a, &mut b);
        width *= 2;
    }
    let mut out = Vec::with_capacity(n);
    let mut k = 0;
    while k < n {
        out.push(relocs[a[k] as usize].clone());
        k += 1;
    }
    out
}

fn finish_program(
    prog: &PhysMachProgram,
    prims: PrimTable,
    target: Target,
    text: Vec<u8>,
    relocs: Vec<Relocation>,
    layouts: &[FuncLayout],
    wrappers: &[(usize, u32, u32)],
    xentries: &[(usize, u32, u32)],
    xret: (u32, u32),
    mut metas: Vec<FuncMeta>,
) -> Result<CompiledProgram, CompileError> {
    let relocs = relocs_by_offset(relocs);
    if metas.len() != prog.functions.len() || layouts.len() != prog.functions.len() {
        return Err(enc_err(
            "one layout and symbol table entry per function expected",
        ));
    }
    let mut symbols = Vec::new();
    let mut funcs = Vec::new();
    let mut stack_maps = Vec::new();
    let mut pcln = Vec::new();
    let mut modules = Vec::with_capacity(prog.functions.len());
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_CODE_START),
        section: SymSection::Text,
        offset: 0,
        size: 0,
        global: true,
        is_func: false,
    });
    let mut missing = false;
    let mut total_sm = 0;
    let mut total_pc = 0;
    let mut fi = 0;
    while fi < metas.len() {
        total_sm += metas[fi].stack_maps.len();
        total_pc += metas[fi].pcln.len();
        fi += 1;
    }
    stack_maps.reserve(total_sm);
    pcln.reserve(total_pc);
    let exp = export_index(prog.functions.len(), &prog.exports);
    let mut xentry_offsets = Vec::new();
    xentry_offsets.resize(prog.functions.len(), 0);
    for &(index, offset, _) in xentries {
        if let Some(slot) = xentry_offsets.get_mut(index) {
            *slot = offset;
        }
    }
    let mut cabi_offsets = Vec::new();
    cabi_offsets.resize(prog.functions.len(), 0);
    // Wrappers are emitted in increasing function order: walk them with a cursor.
    let mut w = 0;
    while w + 1 < wrappers.len() {
        if wrappers[w].0 >= wrappers[w + 1].0 {
            missing = true;
        }
        w += 1;
    }
    if missing {
        return Err(enc_err("C-ABI wrappers out of function order"));
    }
    w = 0;
    fi = 0;
    while fi < prog.functions.len() {
        let f = &prog.functions[fi];
        let lay = &layouts[fi];
        let exported = exp[fi] != u32::MAX;
        let sym = core::mem::take(&mut metas[fi].symbol);
        let mut cabi = None;
        while w < wrappers.len() && wrappers[w].0 == fi {
            let cs = cabi_symbol(prog, f);
            symbols.push(DefinedSymbol {
                name: cs.clone(),
                section: SymSection::Text,
                offset: wrappers[w].1,
                size: wrappers[w].2,
                global: true,
                is_func: true,
            });
            cabi_offsets[fi] = wrappers[w].1;
            cabi = Some(cs);
            w += 1;
        }
        symbols.push(DefinedSymbol {
            name: sym.clone(),
            section: SymSection::Text,
            offset: lay.start,
            size: lay.len,
            global: exported,
            is_func: true,
        });
        funcs.push(CompiledFunc {
            symbol: sym,
            mod_atom: f.mod_atom,
            fun_atom: f.fun_atom,
            arity: f.arity,
            text_offset: lay.start,
            text_len: lay.len,
            xentry: xentry_offsets[fi],
            cabi_symbol: cabi,
        });
        modules.push(f.mod_atom);
        if metas[fi].missing_safepoint {
            missing = true;
        }
        fi += 1;
    }
    if missing {
        return Err(enc_err("safepoint without emitted call"));
    }
    // Emit stack_maps and pcln in ascending `.text` PC placement order (required by
    // `write_stack_maps` and `pcln::write` when `assemble_functions_ordered` clusters `.text`).
    let mut pc_order = Vec::with_capacity(prog.functions.len());
    fi = 0;
    while fi < prog.functions.len() {
        pc_order.push(fi);
        fi += 1;
    }
    pc_order.sort_unstable_by_key(|&idx| layouts[idx].start);
    let mut pi = 0;
    while pi < pc_order.len() {
        let m = &mut metas[pc_order[pi]];
        stack_maps.append(&mut m.stack_maps);
        pcln.append(&mut m.pcln);
        pi += 1;
    }
    // --- rodata: atom table, record table, stack maps, pcln.
    let mut rodata = Vec::new();
    let atom_off = rodata.len() as u32;
    TableHeader {
        count: prog.atom_table.len() as u32,
        extra: 0,
    }
    .write_to(&mut rodata);
    let mut blob_off = 0u32;
    let mut a = 0;
    while a < prog.atom_table.len() {
        let len = prog.atom_table[a].len() as u32;
        AtomTableEntry {
            offset: blob_off,
            len,
        }
        .write_to(&mut rodata);
        blob_off += len;
        a += 1;
    }
    a = 0;
    while a < prog.atom_table.len() {
        let bytes = prog.atom_table[a].as_bytes();
        let mut j = 0;
        while j < bytes.len() {
            rodata.push(bytes[j]);
            j += 1;
        }
        a += 1;
    }
    let atom_size = rodata.len() as u32 - atom_off;
    align_to(&mut rodata, 8);
    let sm_off = rodata.len() as u32;
    write_stack_maps(&stack_maps, &mut rodata)?;
    let sm_size = rodata.len() as u32 - sm_off;
    align_to(&mut rodata, 8);
    let pc_off = rodata.len() as u32;
    for &(module, _, _, fid) in &prog.exports {
        if xentry_offsets
            .get(fid.0 as usize)
            .is_some_and(|&off| off != 0)
        {
            modules.push(module);
        }
    }
    modules.sort_unstable();
    modules.dedup();
    pcln::write(&pcln, &modules, &mut rodata)?;
    let pc_size = rodata.len() as u32 - pc_off;
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_ATOM_TABLE),
        section: SymSection::Rodata,
        offset: atom_off,
        size: atom_size,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_STACKMAP_TABLE),
        section: SymSection::Rodata,
        offset: sm_off,
        size: sm_size,
        global: true,
        is_func: false,
    });
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_PCLN_TABLE),
        section: SymSection::Rodata,
        offset: pc_off,
        size: pc_size,
        global: true,
        is_func: false,
    });
    align_to(&mut rodata, 8);
    let export_offset = rodata.len() as u32;
    let mut exports = Vec::with_capacity(prog.exports.len());
    for &(mod_atom, fun_atom, arity, fid) in &prog.exports {
        let index = fid.0 as usize;
        let Some(func) = funcs.get(index) else {
            return Err(enc_err("export of unknown function"));
        };
        exports.push(CodeExportEntry {
            mod_atom,
            fun_atom,
            arity,
            code: func.text_offset,
            cabi: cabi_offsets[index],
            xentry: xentry_offsets[index],
        });
    }
    exports.sort_unstable_by_key(CodeExportEntry::key);
    if exports
        .windows(2)
        .any(|pair| pair[0].key() == pair[1].key())
    {
        return Err(enc_err("duplicate export"));
    }
    TableHeader {
        count: exports.len() as u32,
        extra: CODE_OFFSET_TABLE,
    }
    .write_to(&mut rodata);
    for entry in exports {
        entry.write_to(&mut rodata);
    }
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_EXPORT_TABLE),
        section: SymSection::Rodata,
        offset: export_offset,
        size: rodata.len() as u32 - export_offset,
        global: true,
        is_func: false,
    });
    align_to(&mut rodata, 8);
    let on_load_offset = rodata.len() as u32;
    TableHeader {
        count: prog.on_load.len() as u32,
        extra: ON_LOAD_MODULE_TABLE,
    }
    .write_to(&mut rodata);
    for fid in &prog.on_load {
        let index = fid.0 as usize;
        match xentry_offsets.get(index) {
            Some(&xentry) if xentry != 0 => OnLoadEntry {
                mod_atom: prog.functions[index].mod_atom,
                xentry,
            }
            .write_to(&mut rodata),
            _ => return Err(enc_err("on_load function without x-entry")),
        }
    }
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_ON_LOAD_TABLE),
        section: SymSection::Rodata,
        offset: on_load_offset,
        size: rodata.len() as u32 - on_load_offset,
        global: true,
        is_func: false,
    });

    let mut relro = Vec::new();
    let mut relro_relocs = Vec::new();
    let mut xi = 0;
    while xi < xentries.len() {
        symbols.push(DefinedSymbol {
            name: xentry_symbol_of(
                prog,
                xentries[xi].0,
                xentries[xi].0 < exp.len() && exp[xentries[xi].0] != u32::MAX,
            ),
            section: SymSection::Text,
            offset: xentries[xi].1,
            size: xentries[xi].2,
            global: false,
            is_func: true,
        });
        xi += 1;
    }
    symbols.push(DefinedSymbol {
        name: String::from(SYM_XRET),
        section: SymSection::Text,
        offset: xret.0,
        size: xret.1,
        global: true,
        is_func: true,
    });
    let literal_bss_size = emit_data_tables(
        prog,
        prims,
        &mut rodata,
        &mut relro,
        &mut relro_relocs,
        &mut symbols,
    )?;
    Ok(CompiledProgram {
        target,
        atom_table: prog.atom_table.clone(),
        text,
        relocs,
        funcs,
        rodata,
        relro,
        literal_bss_size,
        relro_relocs,
        symbols,
        stack_maps,
        pcln,
        reflection_atoms: Vec::new(),
        reds_sites: Vec::new(),
        step_addrs: Vec::new(),
        safepoint_rets: Vec::new(),
    })
}

fn root_key(root: &abi::StackMapRoot) -> u32 {
    let [lo, hi] = root.reg_or_slot.to_le_bytes();
    u32::from_le_bytes([root.loc_kind as u8, root.root_kind as u8, lo, hi])
}

fn write_stack_maps(entries: &[StackMapEntry], out: &mut Vec<u8>) -> Result<(), CompileError> {
    if entries.windows(2).any(|w| w[0].pc_offset >= w[1].pc_offset) {
        return Err(enc_err("stack map PCs must be strictly increasing"));
    }
    // Group likely matches by fingerprint, then share only exactly equal root slices.
    let mut sorted = Vec::new();
    for (index, entry) in entries.iter().enumerate() {
        if !entry.roots.is_empty() {
            let mut hash = 0u64;
            for root in &entry.roots {
                hash = (hash.rotate_left(5) ^ u64::from(root_key(root)))
                    .wrapping_mul(0x517c_c1b7_2722_0a95);
            }
            sorted.push((hash, index));
        }
    }
    sorted.sort_unstable_by_key(|&(hash, _)| hash);
    let mut roots = Vec::new();
    let mut first_roots = Vec::new();
    first_roots.resize(entries.len(), 0);
    let mut previous: &[abi::StackMapRoot] = &[];
    let mut first = 0;
    let root_size = core::mem::size_of::<StackMapTableRoot>();
    for (_, index) in sorted {
        let current = &entries[index].roots;
        if *current != previous {
            first = (roots.len() / root_size) as u32;
            for root in current {
                StackMapTableRoot {
                    loc_kind: root.loc_kind as u8,
                    root_kind: root.root_kind as u8,
                    reg_or_slot: root.reg_or_slot,
                }
                .write_to(&mut roots);
            }
            previous = current;
        }
        first_roots[index] = first;
    }
    if stackmaps::write_compact(entries, &first_roots, &roots, out)? {
        return Ok(());
    }
    TableHeader {
        count: entries.len() as u32,
        extra: (roots.len() / root_size) as u32,
    }
    .write_to(out);
    for (i, entry) in entries.iter().enumerate() {
        let root_count = u16::try_from(entry.roots.len())
            .map_err(|_| enc_err("too many roots at one safepoint"))?;
        StackMapTableEntry {
            pc_offset: entry.pc_offset,
            frame_size: entry.frame_size,
            root_count,
            first_root: first_roots[i],
            reserved: 0,
        }
        .write_to(out);
    }
    out.extend_from_slice(&roots);
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// Literal area, record table, primitive descriptors (relro / rodata).
// ---------------------------------------------------------------------------------------------

pub fn literal_symbol(n: u32) -> String {
    let mut s = String::from("beamc_lit_");
    push_u64_dec(&mut s, n as u64);
    s
}

/// `beamx__<mod>__<fun>__<arity>[__f<id>]`: x-entry (arguments in `ctx.x_regs`).
pub fn xentry_symbol(prog: &PhysMachProgram, fi: usize) -> String {
    xentry_symbol_of(prog, fi, export_of(prog, fi).is_some())
}

/// `xentry_symbol` given whether `fi` is exported (`export_index`).
pub fn xentry_symbol_of(prog: &PhysMachProgram, fi: usize, exported: bool) -> String {
    let f = &prog.functions[fi];
    let base = func_symbol(prog, f, exported);
    let mut s = String::from("beamx");
    let bytes = base.as_bytes();
    let mut i = 4; // skip "beam"
    while i < bytes.len() {
        s.push(bytes[i] as char);
        i += 1;
    }
    s
}

pub fn sym_ref_name(prog: &PhysMachProgram, r: SymRef) -> String {
    match r {
        SymRef::Literal(n) => literal_symbol(n),
        SymRef::XEntry(f) => xentry_symbol(prog, f as usize),
        SymRef::XRet => String::from(SYM_XRET),
    }
}

/// Static literal objects (BEAM heap layout, 8-byte words). `vals[i]` is the term of node `i`
/// when `is_ptr[i]` is false; otherwise the term is `area + ptr_off[i]` (offset includes the tag).
pub struct LitArea {
    pub words: Vec<u64>,
    /// `(word index, area-relative target offset incl. tag)` for every pointer word.
    pub relocs: Vec<(u32, u32)>,
    pub vals: Vec<u64>,
    pub is_ptr: Vec<bool>,
    pub ptr_off: Vec<u32>,
}

fn lit_child(a: &mut LitArea, parent: usize, c: u32) -> bool {
    let ci = c as usize;
    if ci >= parent {
        false
    } else {
        if a.is_ptr[ci] {
            a.relocs.push((a.words.len() as u32, a.ptr_off[ci]));
            a.words.push(0);
        } else {
            a.words.push(a.vals[ci]);
        }
        true
    }
}

fn lit_children(a: &mut LitArea, parent: usize, cs: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < cs.len() {
        if !lit_child(a, parent, cs[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

fn lit_obj_start(a: &mut LitArea, i: usize, tag: u64) {
    a.is_ptr[i] = true;
    a.ptr_off[i] = (a.words.len() as u32) * 8 + tag as u32;
}

/// Lay out the literal pool. Layouts (documented for `beamrt`):
/// Float `[hdr(FLOAT,1), bits]`; bignum `[hdr(BIGNUM_POS|NEG, n), limb0..]` (little-endian u64
/// limbs); tuple `[hdr(TUPLE,n), e..]`; cons `[head, tail]`; binary `[hdr(HEAP_BIN,1+w),
/// bit_size, bytes..]`; flatmap `[hdr(MAP,1+2n), n, keys.., values..]`; external fun
/// `[hdr(EXPORT,3), mod, fun, arity]`; native record `[hdr(NATIVE_RECORD,3+2n), mod, name,
/// is_exported, field atoms.., values..]` (`abi::NATIVE_RECORD_*`).
pub fn build_literals(lits: &[LitNode]) -> Result<LitArea, CompileError> {
    let n = lits.len();
    let mut a = LitArea {
        words: Vec::new(),
        relocs: Vec::new(),
        vals: Vec::new(),
        is_ptr: Vec::new(),
        ptr_off: Vec::new(),
    };
    a.vals.resize(n, 0);
    a.is_ptr.resize(n, false);
    a.ptr_off.resize(n, 0);
    let mut ok = true;
    let mut i = 0;
    while i < n {
        match &lits[i] {
            LitNode::Small(v) => match encode_small(*v) {
                Some(b) => a.vals[i] = b,
                None => ok = false,
            },
            LitNode::Atom(x) => a.vals[i] = encode_atom(*x),
            LitNode::Nil => a.vals[i] = TERM_NIL,
            LitNode::FloatBits(b) => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(HDR_FLOAT, 1));
                a.words.push(*b);
            }
            LitNode::BigInt {
                negative,
                magnitude_le,
            } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                let nl = (magnitude_le.len() + 7) / 8;
                let st = if *negative {
                    HDR_BIGNUM_NEG
                } else {
                    HDR_BIGNUM_POS
                };
                a.words.push(make_header(st, nl as u64));
                let mut l = 0;
                while l < nl {
                    let mut w: u64 = 0;
                    let mut k = 0;
                    while k < 8 {
                        let bi = l * 8 + k;
                        if bi < magnitude_le.len() {
                            w |= (magnitude_le[bi] as u64) << (8 * k);
                        }
                        k += 1;
                    }
                    a.words.push(w);
                    l += 1;
                }
            }
            LitNode::Tuple(es) => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(HDR_TUPLE, es.len() as u64));
                if !lit_children(&mut a, i, es) {
                    ok = false;
                }
            }
            LitNode::Cons { head, tail } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_LIST);
                if !lit_child(&mut a, i, *head) || !lit_child(&mut a, i, *tail) {
                    ok = false;
                }
            }
            LitNode::Binary { bytes, bit_size } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                let nw = (bytes.len() + 7) / 8;
                a.words.push(make_header(HDR_HEAP_BIN, 1 + nw as u64));
                a.words.push(*bit_size);
                let mut l = 0;
                while l < nw {
                    let mut w: u64 = 0;
                    let mut k = 0;
                    while k < 8 {
                        let bi = l * 8 + k;
                        if bi < bytes.len() {
                            w |= (bytes[bi] as u64) << (8 * k);
                        }
                        k += 1;
                    }
                    a.words.push(w);
                    l += 1;
                }
            }
            LitNode::Map { keys, values } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words
                    .push(make_header(HDR_MAP, 1 + 2 * keys.len() as u64));
                match encode_small((keys.len() as i64) << crate::abi_names::term_layout::MAP_KIND_SHIFT) {
                    Some(b) => a.words.push(b),
                    None => ok = false,
                }
                if keys.len() != values.len()
                    || !lit_children(&mut a, i, keys)
                    || !lit_children(&mut a, i, values)
                {
                    ok = false;
                }
            }
            LitNode::ExternalFun {
                mod_atom,
                fun_atom,
                arity,
            } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(HDR_EXPORT, 3));
                a.words.push(encode_atom(*mod_atom));
                a.words.push(encode_atom(*fun_atom));
                match encode_small(*arity as i64) {
                    Some(b) => a.words.push(b),
                    None => ok = false,
                }
            }
            LitNode::NativeRecord {
                mod_atom,
                name_atom,
                exported,
                field_atoms,
                values,
            } => {
                lit_obj_start(&mut a, i, TAG_PRIMARY_BOXED);
                a.words.push(make_header(
                    HDR_NATIVE_RECORD,
                    NATIVE_RECORD_FIXED_WORDS + 2 * field_atoms.len() as u64,
                ));
                a.words.push(encode_atom(*mod_atom));
                a.words.push(encode_atom(*name_atom));
                a.words.push(encode_atom(if *exported { ATOM_TRUE } else { ATOM_FALSE }));
                let mut k = 0;
                while k < field_atoms.len() {
                    a.words.push(encode_atom(field_atoms[k]));
                    k += 1;
                }
                if field_atoms.len() != values.len() || !lit_children(&mut a, i, values) {
                    ok = false;
                }
            }
        }
        i += 1;
    }
    if ok {
        Ok(a)
    } else {
        Err(enc_err(
            "malformed literal pool (child after parent, out-of-range small, or arity mismatch)",
        ))
    }
}

fn put_vec_u32(out: &mut Vec<u8>, vs: &[u32]) {
    put_u32(out, vs.len() as u32);
    let mut i = 0;
    while i < vs.len() {
        put_u32(out, vs[i]);
        i += 1;
    }
}

fn put_bytes_padded(out: &mut Vec<u8>, bs: &[u8]) {
    put_u32(out, bs.len() as u32);
    let mut i = 0;
    while i < bs.len() {
        out.push(bs[i]);
        i += 1;
    }
    while out.len() % 4 != 0 {
        out.push(0);
    }
}

/// Kind word of an encoded `RecordRef` (`put_record_ref`): `{kind, mod_atom, name_atom}`.
pub const RECORD_REF_ANY: u32 = 0;
pub const RECORD_REF_LOCAL: u32 = 1;
pub const RECORD_REF_EXTERNAL: u32 = 2;
/// Kind word of an encoded `RecordScope` (`IsRecordAccessible`): `{kind, mod_atom}`.
pub const RECORD_SCOPE_EXTERNAL: u32 = 0;
pub const RECORD_SCOPE_MODULE: u32 = 1;

fn put_record_ref(out: &mut Vec<u8>, r: &RecordRef) {
    match r {
        RecordRef::Any => {
            put_u32(out, RECORD_REF_ANY);
            put_u32(out, 0);
            put_u32(out, 0);
        }
        RecordRef::Local(x) => {
            put_u32(out, RECORD_REF_LOCAL);
            put_u32(out, x.mod_atom);
            put_u32(out, x.name_atom);
        }
        RecordRef::External(x) => {
            put_u32(out, RECORD_REF_EXTERNAL);
            put_u32(out, x.mod_atom);
            put_u32(out, x.name_atom);
        }
    }
}

pub fn type_test_code(t: TypeTest) -> u32 {
    crate::ssa::type_test_code(t)
}

pub fn bs_kind_code(k: BsKind) -> u32 {
    crate::ssa::bs_kind_code(k)
}

pub use crate::ssa::{
    BSK_APPEND, BSK_BINARY, BSK_FLOAT, BSK_INTEGER, BSK_PRIVATE_APPEND, BSK_STRING, BSK_UTF16,
    BSK_UTF32, BSK_UTF8, PRIM_BS_CREATE_BIN, PRIM_BS_ENSURE_AT_LEAST, PRIM_BS_ENSURE_EXACTLY,
    PRIM_BS_EQUAL, PRIM_BS_GET, PRIM_BS_GET_POSITION, PRIM_BS_GET_TAIL, PRIM_BS_INIT_WRITABLE,
    PRIM_BS_MATCH_STRING, PRIM_BS_SET_POSITION, PRIM_BS_SKIP, PRIM_BS_START_MATCH,
    PRIM_BS_TEST_TAIL, PRIM_BS_TEST_UNIT,
    PRIM_BUILD_STACKTRACE, PRIM_CATCH_VALUE, PRIM_CHECK_TIMEOUT, PRIM_CMP, PRIM_FLOAT_ARITH,
    PRIM_FLOAT_BOX, PRIM_FLOAT_FROM_TERM, PRIM_FLOAT_UNBOX, PRIM_GET_EXCEPTION,
    PRIM_GET_RECORD_ELEMENTS, PRIM_GET_RECORD_FIELD, PRIM_HAS_MAP_FIELDS, PRIM_IS_FUNCTION_ARITY,
    PRIM_IS_NATIVE_RECORD, PRIM_IS_RECORD_ACCESSIBLE, PRIM_IS_TAGGED_TUPLE, PRIM_MAP_GET_ELEMENTS,
    PRIM_MAP_PUT_ASSOC, PRIM_MAP_PUT_EXACT, PRIM_NIF_START, PRIM_OP_CORE_ONLY, PRIM_PUT_RECORD,
    PRIM_RAISE, PRIM_RAW_RAISE, PRIM_RECV_MARKER_BIND, PRIM_RECV_MARKER_CLEAR,
    PRIM_RECV_MARKER_RESERVE, PRIM_RECV_MARKER_USE, PRIM_RECV_NEXT, PRIM_RECV_TIMEOUT,
    PRIM_RE_RAISE, PRIM_TEST_ARITY, PRIM_TUPLE_SET_ELEMENT, PRIM_TYPE_TEST, PRIM_UPDATE_RECORD,
};

/// Serialize a `PrimOp` payload (u32 little-endian fields; vectors are length-prefixed; byte
/// strings are length-prefixed and padded to 4). Returns `crate::ssa::prim_opcode(op)`.
pub fn serialize_prim(op: &PrimOp, out: &mut Vec<u8>) -> u32 {
    match op {
        PrimOp::TypeTest(t) => {
            put_u32(out, type_test_code(*t));
        }
        PrimOp::TestArity(n) => {
            put_u32(out, *n);
        }
        PrimOp::IsTaggedTuple { arity, tag_atom } => {
            put_u32(out, *arity);
            put_u32(out, *tag_atom);
        }
        PrimOp::IsNativeRecord(r) => {
            put_u32(out, r.mod_atom);
            put_u32(out, r.name_atom);
        }
        PrimOp::IsRecordAccessible(scope) => match scope {
            RecordScope::External => {
                put_u32(out, RECORD_SCOPE_EXTERNAL);
                put_u32(out, 0);
            }
            RecordScope::Module { mod_atom } => {
                put_u32(out, RECORD_SCOPE_MODULE);
                put_u32(out, *mod_atom);
            }
        },
        PrimOp::Cmp(c) => {
            put_u32(out, crate::ssa::cmp_op_code(*c));
        }
        PrimOp::TupleSetElement { idx } => {
            put_u32(out, *idx);
        }
        PrimOp::UpdateRecord {
            size,
            idxs,
            inplace,
        } => {
            put_u32(out, *size);
            put_u32(out, if *inplace { 1 } else { 0 });
            put_vec_u32(out, idxs);
        }
        PrimOp::PutRecord {
            record,
            create,
            keys,
        } => {
            put_record_ref(out, record);
            put_u32(out, if *create { 1 } else { 0 });
            put_vec_u32(out, keys);
        }
        PrimOp::GetRecordElements { keys } => {
            put_vec_u32(out, keys);
        }
        PrimOp::GetRecordField { record, field } => {
            put_record_ref(out, record);
            put_u32(out, *field);
        }
        PrimOp::Raise { class } => {
            put_u64(out, *class);
        }
        // Selected inline only (`mach::sel_float_arith` raises through `FloatArith(Mul)`,
        // `mach::sel_bif` calls the BIF): never in the table; no payload bytes emitted.
        PrimOp::FloatArith(FloatOp::Sqrt) => {}
        PrimOp::FloatArith(f) => {
            put_u32(out, crate::ssa::float_op_code(*f));
        }
        PrimOp::BsTestTail { bits } => {
            put_u64(out, *bits);
        }
        PrimOp::BsTestUnit { unit } => {
            put_u32(out, *unit);
        }
        PrimOp::BsEnsureAtLeast { bits, unit } => {
            put_u64(out, *bits);
            put_u32(out, *unit);
        }
        PrimOp::BsEnsureExactly { bits } => {
            put_u64(out, *bits);
        }
        PrimOp::BsMatchString { bits, bytes } => {
            put_u64(out, *bits);
            put_bytes_padded(out, bytes);
        }
        PrimOp::BsEqual { bits, value } => {
            put_u32(out, *bits);
            put_u64(out, *value);
        }
        PrimOp::BsGet { kind, unit, flags } | PrimOp::BsSkip { kind, unit, flags } => {
            put_u32(out, bs_kind_code(*kind));
            put_u32(out, *unit);
            put_u32(out, *flags);
        }
        PrimOp::BsCreateBin { unit, segments } => {
            put_u32(out, *unit);
            put_u32(out, segments.len() as u32);
            let mut i = 0;
            while i < segments.len() {
                put_u32(out, bs_kind_code(segments[i].kind));
                put_u32(out, segments[i].unit);
                put_u32(out, segments[i].flags);
                put_bytes_padded(out, &segments[i].bytes);
                i += 1;
            }
        }
        // Payload-free runtime primitives and core-only primitives emit no payload bytes.
        PrimOp::IsFunctionArity
        | PrimOp::HasMapFields
        | PrimOp::MapGetElements
        | PrimOp::MapPutAssoc
        | PrimOp::MapPutExact
        | PrimOp::GetException
        | PrimOp::CatchValue
        | PrimOp::BuildStacktrace
        | PrimOp::RawRaise
        | PrimOp::ReRaise
        | PrimOp::FloatFromTerm
        | PrimOp::FloatUnbox
        | PrimOp::FloatBox
        | PrimOp::FloatArithUnchecked(_)
        | PrimOp::Bif { .. }
        | PrimOp::FloatCmp(_)
        | PrimOp::FloatTrunc { .. }
        | PrimOp::IntBitOp(_)
        | PrimOp::CheckTimeout
        | PrimOp::RecvNext
        | PrimOp::RecvTimeout
        | PrimOp::RecvMarkerReserve
        | PrimOp::RecvMarkerBind
        | PrimOp::RecvMarkerUse
        | PrimOp::RecvMarkerClear
        | PrimOp::BsStartMatch
        | PrimOp::BsGetPosition
        | PrimOp::BsSetPosition
        | PrimOp::BsGetTail
        | PrimOp::BsInitWritable
        | PrimOp::NifStart => {}
    }
    crate::ssa::prim_opcode(op)
}

/// Opcode for a payload-free `PrimOp` whose `serialize_prim` writes zero payload bytes.
/// Derived directly from [`serialize_prim`] (SSOT) so it can never drift from table encoding.
pub(super) fn payload_free_prim_opcode(op: &PrimOp) -> Option<u32> {
    let mut buf = Vec::new();
    let opcode = serialize_prim(op, &mut buf);
    if buf.is_empty() && opcode != PRIM_OP_CORE_ONLY && opcode <= u32::from(u16::MAX) {
        Some(opcode)
    } else {
        None
    }
}

/// The pairing key of primitive `op` (T14, `B_PRIM`): its serialized opcode, then each payload
/// byte [`serialize_prim`] writes, one word per byte. The E2 producer (`segprod::rt_row_call`,
/// from the `PrimDesc` before a `CallRt Prim`) and the source side
/// (`certcheck_mach::path_check::prim_query_key`) both key a primitive call by it, so two
/// primitives pair only when their whole descriptor is equal (`TypeTest(is_atom)` never pairs
/// with `TypeTest(is_integer)`). Returns the opcode too (the `ADMITTED_PRIMS` lookup key).
pub fn prim_key(op: &PrimOp) -> (u32, Vec<u64>) {
    let mut payload = Vec::new();
    let code = serialize_prim(op, &mut payload);
    let mut key = Vec::new();
    key.push(code as u64);
    let mut i = 0;
    while i < payload.len() {
        key.push(payload[i] as u64);
        i += 1;
    }
    (code, key)
}

/// Emits the literal image and the read-only record and primitive tables.
#[allow(clippy::too_many_arguments)]
fn emit_data_tables(
    prog: &PhysMachProgram,
    prims: PrimTable,
    rodata: &mut Vec<u8>,
    relro: &mut Vec<u8>,
    relro_relocs: &mut Vec<Relocation>,
    symbols: &mut Vec<DefinedSymbol>,
) -> Result<u32, CompileError> {
    // Literal area.
    let lit = build_literals(&prog.literals)?;
    align_to(rodata, 8);
    align_to(relro, 8);
    let packed = literals::pack_literals(&lit, rodata, relro, relro_relocs, symbols)?;
    // Root symbols for literals materialized by code.
    let mut used: Vec<bool> = Vec::new();
    used.resize(prog.literals.len(), false);
    let mut fi = 0;
    while fi < prog.functions.len() {
        let ops = &prog.functions[fi].ops;
        let mut k = 0;
        while k < ops.len() {
            if let MachOp::LeaSym {
                sym: SymRef::Literal(n),
                ..
            } = &ops[k]
            {
                if (*n as usize) < used.len() {
                    used[*n as usize] = true;
                }
            }
            k += 1;
        }
        fi += 1;
    }
    let mut n = 0;
    while n < used.len() {
        if used[n] && lit.is_ptr[n] {
            let reference = packed.references[lit.ptr_off[n] as usize / 8];
            let (section, base) = if reference.readonly {
                (SymSection::Rodata, packed.ro_base)
            } else {
                (SymSection::Bss, 0)
            };
            symbols.push(DefinedSymbol {
                name: literal_symbol(n as u32),
                section,
                offset: base + reference.offset,
                size: 0,
                global: false,
                is_func: false,
            });
        }
        n += 1;
    }
    // Record table: header, 24-byte entries, then 16-byte fields {u32 atom, u32 has_default,
    // u64 default term}.
    align_to(rodata, 8);
    let rec = rodata.len() as u32;
    TableHeader {
        count: prog.records.len() as u32,
        extra: packed.format(),
    }
    .write_to(rodata);
    let mut first = 0u32;
    let mut i = 0;
    while i < prog.records.len() {
        let d = &prog.records[i];
        RecordTableEntry {
            mod_atom: d.mod_atom,
            name_atom: d.name_atom,
            exported: u32::from(d.exported),
            field_count: d.field_atoms.len() as u32,
            first_field: first,
            reserved: 0,
        }
        .write_to(rodata);
        first += d.field_atoms.len() as u32;
        i += 1;
    }
    let mut ok = true;
    i = 0;
    while i < prog.records.len() {
        let d = &prog.records[i];
        if d.field_defaults.len() != d.field_atoms.len() {
            ok = false;
        }
        let mut k = 0;
        while k < d.field_atoms.len() {
            let def = if k < d.field_defaults.len() {
                d.field_defaults[k]
            } else {
                None
            };
            let (has_default, default) = match def {
                None => (0, TERM_THE_NON_VALUE),
                Some(node) if node as usize >= lit.vals.len() => {
                    ok = false;
                    (0, TERM_THE_NON_VALUE)
                }
                Some(node) if lit.is_ptr[node as usize] => {
                    let reference = packed.references[lit.ptr_off[node as usize] as usize / 8];
                    let kind = if reference.readonly {
                        RECORD_DEFAULT_RODATA
                    } else {
                        RECORD_DEFAULT_RELRO
                    };
                    (kind, u64::from(reference.offset))
                }
                Some(node) => (RECORD_DEFAULT_IMMEDIATE, lit.vals[node as usize]),
            };
            RecordTableField {
                atom: d.field_atoms[k],
                has_default,
                default,
            }
            .write_to(rodata);
            k += 1;
        }
        i += 1;
    }
    if !ok {
        return Err(enc_err("malformed record definition"));
    }
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_RECORD_TABLE),
        section: SymSection::Rodata,
        offset: rec,
        size: rodata.len() as u32 - rec,
        global: true,
        is_func: false,
    });
    // Primitive descriptor table (rodata): header, 16-byte entries {opcode, payload_off,
    // payload_len, 0}, then the payload blob (offsets relative to the blob start).
    align_to(rodata, 8);
    let pt = rodata.len() as u32;
    prims.write_to(rodata);
    symbols.push(DefinedSymbol {
        name: String::from(abi::SYM_PRIM_TABLE),
        section: SymSection::Rodata,
        offset: pt,
        size: rodata.len() as u32 - pt,
        global: true,
        is_func: false,
    });
    Ok(packed.storage_len)
}

use crate::abi_names::tables::{
    AtomTableEntry, CodeExportEntry, OnLoadEntry, RecordTableEntry, RecordTableField,
    StackMapTableEntry, StackMapTableRoot, TableHeader, CODE_OFFSET_TABLE,
    ON_LOAD_MODULE_TABLE, RECORD_DEFAULT_IMMEDIATE, RECORD_DEFAULT_RELRO, RECORD_DEFAULT_RODATA,
};
use core::mem::{offset_of, size_of};

mod literals;
mod native;
mod thunk_calls;
pub mod verify;
mod pcln;
mod prim_table;
mod stackmaps;

pub use prim_table::PrimFixup;
use prim_table::PrimTable;

impl EncodeCtx {
    pub fn from_parts(
        functions: &[PhysMachFunction],
        exports: &[(u32, u32, u32, crate::ssa::FuncId)],
    ) -> Result<Self, CompileError> {
        Ok(Self {
            prims: PrimTable::build(functions)?,
            exports: export_index(functions.len(), exports),
            plain: false,
        })
    }

    pub fn wide_prim_ids(&self, target: Target) -> bool {
        target != Target::LinuxX86_64 && self.prims.needs_wide_ids()
    }
}

/// Choose the startup descriptor version from the tables the program emits.
pub fn program_desc_magic(program: &CompiledProgram) -> u64 {
    use crate::abi_names::tables::{COMPACT_PCLN, COMPACT_STACK_MAPS, PAGED_PCLN, PROGRAM_DESC_MAGIC_PAGED_PCLN};
    use crate::abi_names::{PROGRAM_DESC_MAGIC, PROGRAM_DESC_MAGIC_PAGED_STACK_MAPS};

    if table_uses_flags(program, abi::SYM_PCLN_TABLE, COMPACT_PCLN | PAGED_PCLN) {
        PROGRAM_DESC_MAGIC_PAGED_PCLN
    } else if table_uses_flags(program, abi::SYM_STACKMAP_TABLE, COMPACT_STACK_MAPS) {
        PROGRAM_DESC_MAGIC_PAGED_STACK_MAPS
    } else {
        PROGRAM_DESC_MAGIC
    }
}

fn table_uses_flags(program: &CompiledProgram, symbol: &str, flags: u32) -> bool {
    program.symbols.iter().find(|d| d.name == symbol)
        .and_then(|d| {
            let offset = d.offset as usize + offset_of!(TableHeader, extra);
            program.rodata.get(offset..offset + size_of::<u32>())?.try_into().ok()
        })
        .is_some_and(|extra| u32::from_le_bytes(extra) & flags == flags)
}

mod entries;
pub use entries::{
    assemble_program_with_options, assemble_program_with_options_witness, unverified_functions,
    AssemblyOptions,
};

#[cfg(test)]
mod align_tests {
    use super::*;
    use crate::mach::{JumpTable, RegAllocSource, RtSym};
    use crate::ssa::FuncId;
    use crate::witness::FuncRegAllocWitness;

    fn dummy_func(ops: Vec<MachOp>, num_labels: u32, jump_tables: Vec<JumpTable>) -> PhysMachFunction {
        PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 0,
            nparams: 0,
            nrets: 1,
            frame_size: 24,
            saved_csr_mask: 0,
            num_labels,
            ops,
            jump_tables,
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness {
                func: FuncId(0),
                frame_size: 24,
                assignments: Vec::new(),
            },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        }
    }

    #[test]
    fn hot_loop_and_self_recursion_align_to_16() {
        let loop_fn = dummy_func(
            alloc::vec![
                MachOp::Label(0),
                MachOp::Jmp { label: 0 },
            ],
            1,
            Vec::new(),
        );
        assert_eq!(function_alignment(&loop_fn, 0, Target::LinuxX86_64, 1), 16);
        assert_eq!(function_alignment(&loop_fn, 0, Target::LinuxAArch64, 4), 16);

        let rec_fn = dummy_func(
            alloc::vec![
                MachOp::TailJmpFunc { func: 3 },
            ],
            0,
            Vec::new(),
        );
        assert_eq!(function_alignment(&rec_fn, 3, Target::LinuxX86_64, 1), 16);
        assert_eq!(function_alignment(&rec_fn, 3, Target::LinuxAArch64, 4), 16);
    }

    #[test]
    fn cold_rejoin_jumps_do_not_force_16_and_jump_tables_require_4() {
        // Cold GrowStack stub jumping back to hot rejoin label 0 must NOT trigger 16B alignment.
        let cold_rejoin_fn = dummy_func(
            alloc::vec![
                MachOp::Label(0),
                MachOp::Ret,
                MachOp::Label(1),
                MachOp::GrowStack { frame: 24 },
                MachOp::Jmp { label: 0 },
            ],
            2,
            Vec::new(),
        );
        assert_eq!(function_alignment(&cold_rejoin_fn, 0, Target::LinuxX86_64, 1), 1);
        assert_eq!(function_alignment(&cold_rejoin_fn, 0, Target::LinuxAArch64, 4), 4);

        // Cold Yield stub jumping back to hot rejoin label 0 must NOT trigger 16B alignment.
        let yield_rejoin_fn = dummy_func(
            alloc::vec![
                MachOp::Label(0),
                MachOp::Ret,
                MachOp::Label(1),
                MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
                MachOp::Jmp { label: 0 },
            ],
            2,
            Vec::new(),
        );
        assert_eq!(function_alignment(&yield_rejoin_fn, 0, Target::LinuxX86_64, 1), 1);
        assert_eq!(function_alignment(&yield_rejoin_fn, 0, Target::LinuxAArch64, 4), 4);

        // Non-looping function with a jump table requires >= 4B alignment on x86-64.
        let jt_fn = dummy_func(
            alloc::vec![MachOp::Ret],
            0,
            alloc::vec![JumpTable::dense(0, alloc::vec![0])],
        );
        assert_eq!(function_alignment(&jt_fn, 0, Target::LinuxX86_64, 1), 4);
        assert_eq!(function_alignment(&jt_fn, 0, Target::LinuxAArch64, 4), 4);
    }

    #[test]
    fn payload_free_prim_opcode_matches_serialize_prim_and_filters_payload_or_core_only() {
        for op in [
            PrimOp::MapGetElements,
            PrimOp::MapPutAssoc,
            PrimOp::BsStartMatch,
            PrimOp::GetException,
            PrimOp::NifStart,
        ] {
            let mut buf = Vec::new();
            let code = serialize_prim(&op, &mut buf);
            assert!(buf.is_empty());
            assert_eq!(payload_free_prim_opcode(&op), Some(code));
        }
        assert_eq!(payload_free_prim_opcode(&PrimOp::TestArity(3)), None);
        assert_eq!(payload_free_prim_opcode(&PrimOp::Raise { class: 1 }), None);
        assert_eq!(payload_free_prim_opcode(&PrimOp::FloatArith(FloatOp::Sqrt)), None);
    }

    #[test]
    fn function_meta_fail_closed_prunes_only_exclusive_bif_cmp_safepoints() {
        use crate::mach::MachSafepoint;

        let mut f = dummy_func(
            alloc::vec![
                MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 0 },
                MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 1 },
                MachOp::CallFunc { func: 0, safepoint: 1 },
                MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 2 },
                MachOp::Ret,
            ],
            0,
            Vec::new(),
        );
        // sp0: BifCmp only -> omitted; sp1: BifCmp + CallFunc -> kept;
        // sp2: GcAlloc -> kept; sp3: unreferenced -> kept (fail-closed).
        f.safepoints = alloc::vec![
            MachSafepoint { roots: Vec::new(), line: 10 },
            MachSafepoint { roots: Vec::new(), line: 20 },
            MachSafepoint { roots: Vec::new(), line: 30 },
            MachSafepoint { roots: Vec::new(), line: 40 },
        ];
        let prog = PhysMachProgram {
            atom_table: alloc::vec![String::from("m"), String::from("f")],
            functions: alloc::vec![f],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let lay = FuncLayout {
            start: 0,
            len: 64,
            safepoint_pcs: alloc::vec![8, 16, 24, 32],
        };
        let meta = function_meta(&prog, 0, false, &lay);
        let sm_pcs: Vec<u32> = meta.stack_maps.iter().map(|e| e.pc_offset).collect();
        let pcln_pcs: Vec<u32> = meta.pcln.iter().map(|e| e.pc_offset).collect();
        assert_eq!(sm_pcs, [16, 24, 32]);
        assert_eq!(pcln_pcs, [0, 16, 24, 32]);
    }

    #[test]
    fn text_order_clusters_boot_and_hot_before_cold_with_sorted_pcs() {
        let mut f0 = dummy_func(alloc::vec![MachOp::Ret], 0, Vec::new());
        f0.id = FuncId(0);
        f0.mod_atom = 0; // entry module
        let mut f1 = dummy_func(alloc::vec![MachOp::Ret], 0, Vec::new());
        f1.id = FuncId(1);
        f1.mod_atom = 1; // cold unreachable module
        let mut f2 = dummy_func(alloc::vec![MachOp::Ret], 0, Vec::new());
        f2.id = FuncId(2);
        f2.mod_atom = 2; // hot loop (non-boot)
        let mut f3 = dummy_func(alloc::vec![MachOp::Ret], 0, Vec::new());
        f3.id = FuncId(3);
        f3.mod_atom = 3; // boot hot callee (called from f0)
        let prog = PhysMachProgram {
            atom_table: alloc::vec![
                String::from("boot"),
                String::from("cold"),
                String::from("hotloop"),
                String::from("callee"),
            ],
            functions: alloc::vec![f0, f1, f2, f3],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let make_code = |fi: usize, has_loop: bool, align: u8, fixups: Vec<FuncFixup>, hot_fx: u32| FuncCode {
            text: alloc::vec![0x90; 8],
            relocs: Vec::new(),
            func_fixups: fixups,
            prim_fixups: Vec::new(),
            sym_fixups: Vec::new(),
            layout: FuncLayout { start: 0, len: 8, safepoint_pcs: alloc::vec![4] },
            meta: FuncMeta {
                symbol: alloc::format!("f{fi}"),
                stack_maps: alloc::vec![StackMapEntry { pc_offset: 4, frame_size: 0, roots: Vec::new() }],
                pcln: alloc::vec![PclnEntry { pc_offset: 0, mod_atom: fi as u32, fun_atom: 0, arity: 0, line: 1, inline_parent: -1 }],
                missing_safepoint: false,
            },
            align,
            outline: OutlineInfo {
                runs: Vec::new(),
                patches: Vec::new(),
                has_hot_loop: has_loop,
                hot_fixup_count: hot_fx,
            },
            steps: Vec::new(),
        };
        // f0 calls f3 on hot edge and f1 on cold edge; f2 has hot loop; f1 is cold.
        let codes = alloc::vec![
            make_code(
                0,
                false,
                1,
                alloc::vec![FuncFixup { pos: 0, func: 3 }, FuncFixup { pos: 4, func: 1 }],
                1,
            ),
            make_code(1, false, 1, Vec::new(), 0),
            make_code(2, true, 16, Vec::new(), 0),
            make_code(3, false, 1, Vec::new(), 0),
        ];
        let order = compute_text_order(&codes, &prog);
        assert_eq!(order, [0, 3, 2, 1], "boot -> boot hot callee -> hot loop -> cold");

        let asm = assemble_functions_ordered(codes, [0xCC; 4], &order);
        assert!(asm.layouts[0].start < asm.layouts[3].start);
        assert!(asm.layouts[3].start < asm.layouts[2].start);
        assert!(asm.layouts[2].start < asm.layouts[1].start);
        assert_eq!(asm.layouts[2].start % 16, 0);
        // Verify finish_program produces strictly increasing stack_maps & pcln PCs.
        let prims = PrimTable::build(&prog.functions).expect("prims");
        let compiled = finish_program(
            &prog,
            prims,
            Target::LinuxX86_64,
            asm.text,
            asm.relocs,
            &asm.layouts,
            &[],
            &[],
            (0, 0),
            asm.metas,
        )
        .expect("finish_program must succeed with reordered text");
        assert!(compiled.stack_maps.windows(2).all(|w| w[0].pc_offset < w[1].pc_offset));
        assert!(compiled.pcln.windows(2).all(|w| w[0].pc_offset < w[1].pc_offset));
    }

    #[test]
    fn pure_literals_dedup_and_emit_in_first_occurrence_order() {
        let lits = alloc::vec![
            LitNode::Binary { bytes: alloc::vec![b'z'; 16], bit_size: 128 },
            LitNode::Binary { bytes: alloc::vec![b'a'; 16], bit_size: 128 },
            LitNode::Binary { bytes: alloc::vec![b'z'; 16], bit_size: 128 }, // duplicate of 0
            LitNode::Binary { bytes: alloc::vec![b'm'; 16], bit_size: 128 },
        ];
        let area = build_literals(&lits).expect("build_literals");
        let mut rodata = Vec::new();
        let mut relro = Vec::new();
        let mut relro_relocs = Vec::new();
        let mut symbols = Vec::new();
        let layout = literals::pack_literals(&area, &mut rodata, &mut relro, &mut relro_relocs, &mut symbols)
            .expect("pack_literals");
        let r0 = layout.references[area.ptr_off[0] as usize / 8];
        let r1 = layout.references[area.ptr_off[1] as usize / 8];
        let r2 = layout.references[area.ptr_off[2] as usize / 8];
        let r3 = layout.references[area.ptr_off[3] as usize / 8];
        assert!(r0.readonly && r1.readonly && r2.readonly && r3.readonly);
        assert_eq!(r0.offset, r2.offset, "duplicate pure leaves must still deduplicate to the same offset");
        assert!(r0.offset < r1.offset && r1.offset < r3.offset, "unique pure leaves must emit in first-occurrence order");
    }

    #[test]
    fn type_test_bs_kind_and_prim_opcode_tables_roundtrip() {
        use crate::abi_names::tables::{
            BootArgEntry, BundleDesc, BundleLayout, EmbeddedAppEntry, EmbeddedFileEntry,
            IslandEntry, StaticNifEntry, BUNDLE_VERSION,
        };
        use crate::ssa::{
            bs_kind_from_code, cmp_op_code, cmp_op_from_code, float_op_code, float_op_from_code,
            inline_bif_code, inline_bif_from_code, prim_opcode, type_test_from_code,
        };
        use core::mem::{offset_of, size_of};

        // 17 TypeTest codes: 0..=16 roundtrip.
        for code in 0..17u32 {
            let t = type_test_from_code(code).expect("valid TypeTest code");
            assert_eq!(type_test_code(t), code);
        }
        assert!(type_test_from_code(17).is_none());

        // 9 BsKind codes: 0..=8 roundtrip.
        for code in 0..9u32 {
            let k = bs_kind_from_code(code).expect("valid BsKind code");
            assert_eq!(bs_kind_code(k), code);
        }
        assert!(bs_kind_from_code(9).is_none());

        // 6 CmpOp codes: 0..=5 roundtrip.
        for code in 0..6u32 {
            let c = cmp_op_from_code(code).expect("valid CmpOp code");
            assert_eq!(cmp_op_code(c), code);
        }
        assert!(cmp_op_from_code(6).is_none());

        // 6 FloatOp codes: 0..=5 roundtrip (`Sqrt` stays core-only in serialize_prim).
        for code in 0..6u32 {
            let f = float_op_from_code(code).expect("valid FloatOp code");
            assert_eq!(float_op_code(f), code);
        }
        assert!(float_op_from_code(6).is_none());

        // 16 InlineBif codes: 0..=15 roundtrip.
        for code in 0..16u32 {
            let b = inline_bif_from_code(code).expect("valid InlineBif code");
            assert_eq!(inline_bif_code(b), code);
        }
        assert!(inline_bif_from_code(16).is_none());

        // BundleLayout header bytes and section offsets.
        let layout = BundleLayout::new(2, 3, 4, 5, 6);
        let mut hdr = Vec::new();
        layout.header().write_to(&mut hdr);
        assert_eq!(hdr.len(), size_of::<BundleDesc>());
        assert_eq!(u32::from_le_bytes(hdr[0..4].try_into().unwrap()), BUNDLE_VERSION);
        assert_eq!(u32::from_le_bytes(hdr[4..8].try_into().unwrap()), 0);
        assert_eq!(
            layout.sections(),
            [
                (offset_of!(BundleDesc, static_nifs), 88, 2),
                (offset_of!(BundleDesc, apps), 88 + 2 * size_of::<StaticNifEntry>(), 3),
                (
                    offset_of!(BundleDesc, files),
                    88 + 2 * size_of::<StaticNifEntry>() + 3 * size_of::<EmbeddedAppEntry>(),
                    4,
                ),
                (
                    offset_of!(BundleDesc, boot_args),
                    88 + 2 * size_of::<StaticNifEntry>()
                        + 3 * size_of::<EmbeddedAppEntry>()
                        + 4 * size_of::<EmbeddedFileEntry>(),
                    5,
                ),
                (
                    offset_of!(BundleDesc, islands),
                    88 + 2 * size_of::<StaticNifEntry>()
                        + 3 * size_of::<EmbeddedAppEntry>()
                        + 4 * size_of::<EmbeddedFileEntry>()
                        + 5 * size_of::<BootArgEntry>(),
                    6,
                ),
            ]
        );
        assert_eq!(layout.end, layout.islands_at + 6 * size_of::<IslandEntry>());

        // Check prim_opcode matches serialize_prim for core-only and runtime ops.
        assert_eq!(prim_opcode(&PrimOp::GetException), PRIM_GET_EXCEPTION);
        assert_eq!(prim_opcode(&PrimOp::FloatArith(FloatOp::Sqrt)), PRIM_OP_CORE_ONLY);
    }
}
