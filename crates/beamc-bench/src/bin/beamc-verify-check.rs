//! `beamc-verify-check`: zero-false-reject, timing and mutation audit of
//! `encode::verify::verify_encoded` (V1b) on a closed-world unit.
//!
//! ```text
//! cargo run -p beamc-bench --release --bin beamc-verify-check -- \
//!     [--target linux-x86_64|linux-aarch64|macos-aarch64]... [--mutations N] [--seed S] DIR|FILE.beam...
//! ```
//!
//! For every target: encodes the unit (`encode_program_witness`), validates it, then applies
//! `N` single-byte mutations to verified `.text` bytes and single-field mutations to every
//! metadata table, and counts the mutants the validator accepts (escapes).

use std::path::PathBuf;
use std::time::Instant;

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::encode::verify::verify_encoded_coverage;
use beamc_core::encode::{encode_program_witness, CompiledProgram, EncodeWitness};
use beamc_core::mach::{MachOp, PhysMachProgram};
use beamc_core::Target;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn parse_target(s: &str) -> Target {
    match s {
        "linux-x86_64" => Target::LinuxX86_64,
        "linux-aarch64" => Target::LinuxAArch64,
        "macos-aarch64" => Target::MacOSAArch64,
        _ => panic!("unknown target {s}"),
    }
}

fn label(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "linux-x86_64",
        Target::LinuxAArch64 => "linux-aarch64",
        Target::MacOSAArch64 => "macos-aarch64",
    }
}

fn rejects(prog: &PhysMachProgram, out: &CompiledProgram, w: &EncodeWitness) -> bool {
    verify_encoded_coverage(prog, out, w).is_err()
}

/// Counting allocator: the malformed-input check bounds what the validator allocates.
struct Counting;
static LIVE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static PEAK: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
// SAFETY: forwards to the system allocator; only counts bytes.
unsafe impl std::alloc::GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
        let n = LIVE.fetch_add(l.size(), std::sync::atomic::Ordering::Relaxed) + l.size();
        PEAK.fetch_max(n, std::sync::atomic::Ordering::Relaxed);
        std::alloc::System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
        LIVE.fetch_sub(l.size(), std::sync::atomic::Ordering::Relaxed);
        std::alloc::System.dealloc(p, l)
    }
}
#[global_allocator]
static GLOBAL: Counting = Counting;

/// Peak bytes allocated (above what was live before) while running `f`.
fn peak_during<R>(f: impl FnOnce() -> R) -> (R, usize) {
    let base = LIVE.load(std::sync::atomic::Ordering::Relaxed);
    PEAK.store(base, std::sync::atomic::Ordering::Relaxed);
    let r = f();
    (r, PEAK.load(std::sync::atomic::Ordering::Relaxed).saturating_sub(base))
}

/// Mach-input mutants: one op of the program changed (a register, an immediate, an offset or
/// a branch target) while the bytes and the witness stay the same: `(name, function, mutant)`.
fn mach_mutants(mach: &PhysMachProgram, rng: &mut Rng, n: usize) -> Vec<(String, usize, PhysMachProgram)> {
    let mut cands = Vec::new();
    for (fi, f) in mach.functions.iter().enumerate() {
        for (k, op) in f.ops.iter().enumerate() {
            let ok = match op {
                MachOp::MovRR { .. } | MachOp::MovRI { .. } | MachOp::Load { .. } | MachOp::Store { .. } | MachOp::Lea { .. } => true,
                MachOp::AluRR { .. } | MachOp::AluRI { .. } | MachOp::CmpRR { .. } | MachOp::CmpRI { .. } => true,
                MachOp::Jmp { .. } | MachOp::Jcc { .. } => f.num_labels > 1,
                _ => false,
            };
            if ok {
                cands.push((fi, k));
            }
        }
    }
    let mut v = Vec::new();
    if cands.is_empty() {
        return v;
    }
    for _ in 0..n {
        let (fi, k) = cands[rng.below(cands.len())];
        let mut m = mach.clone();
        let nl = m.functions[fi].num_labels;
        let reg = |r: u8, d: u8| if r < 16 { (r + d) % 16 } else { r ^ d };
        let d = 1 + rng.below(3) as u8;
        let name = match &mut m.functions[fi].ops[k] {
            MachOp::MovRR { src, .. } => { *src = reg(*src, d); "mach.movrr.src" }
            MachOp::MovRI { imm, .. } => { *imm ^= 1 << rng.below(40); "mach.movri.imm" }
            MachOp::Load { off, .. } => { *off ^= 8; "mach.load.off" }
            MachOp::Store { base, .. } => { *base = reg(*base, d); "mach.store.base" }
            MachOp::Lea { off, .. } => { *off ^= 16; "mach.lea.off" }
            MachOp::AluRR { dst, .. } => { *dst = reg(*dst, d); "mach.alurr.dst" }
            MachOp::AluRI { imm, .. } => { *imm ^= 1 << rng.below(20); "mach.aluri.imm" }
            MachOp::CmpRR { b, .. } => { *b = reg(*b, d); "mach.cmprr.b" }
            MachOp::CmpRI { imm, .. } => { *imm ^= 1 << rng.below(20); "mach.cmpri.imm" }
            MachOp::Jmp { label } | MachOp::Jcc { label, .. } => { *label = (*label + 1 + rng.below(nl as usize - 1) as u32) % nl; "mach.branch.label" }
            _ => unreachable!(),
        };
        v.push((format!("{name} f{fi} op{k}"), fi, m));
    }
    v
}

/// Witness mutants: one `Step` changed (`first`, `count`, `kind`, `out`, `phase`, `aux`).
fn witness_mutants(w: &EncodeWitness, rng: &mut Rng, n: usize) -> Vec<(String, EncodeWitness)> {
    let with: Vec<usize> = (0..w.steps.len()).filter(|&i| !w.steps[i].is_empty()).collect();
    let mut v = Vec::new();
    if with.is_empty() {
        return v;
    }
    for _ in 0..n {
        let fi = with[rng.below(with.len())];
        let mut m = w.clone();
        let k = rng.below(m.steps[fi].len());
        let s = &mut m.steps[fi][k];
        let name = match rng.below(7) {
            0 => { s.first = s.first.wrapping_add(1); "step.first+1" }
            1 => { s.first = s.first.wrapping_sub(1); "step.first-1" }
            2 => { s.count = s.count.wrapping_add(1); "step.count+1" }
            3 => { s.count = s.count.wrapping_sub(1); "step.count-1" }
            4 => { s.kind = (s.kind + 1 + rng.below(8) as u8) % 9; "step.kind" }
            5 => { s.out = (s.out + 1) % 5; "step.out" }
            _ => { s.phase ^= 1 + rng.below(3) as u8; "step.phase" }
        };
        v.push((format!("{name} f{fi} s{k}"), m));
    }
    v
}

/// Malformed outputs: truncated sections and corrupted length / offset fields.
fn malformed_mutants(out: &CompiledProgram, rng: &mut Rng, n: usize) -> Vec<(String, CompiledProgram)> {
    let mut v = Vec::new();
    let big = [u32::MAX, u32::MAX - 3, 1 << 31, 0x0100_0000];
    for _ in 0..n {
        let mut m = out.clone();
        let name = match rng.below(9) {
            0 => { let l = rng.below(m.text.len() + 1); m.text.truncate(l); "text.truncate" }
            1 => { let l = rng.below(m.rodata.len() + 1); m.rodata.truncate(l); "rodata.truncate" }
            2 => { let i = rng.below(m.funcs.len()); m.funcs[i].text_len = big[rng.below(4)]; "func.text_len" }
            3 => { let i = rng.below(m.funcs.len()); m.funcs[i].text_offset = big[rng.below(4)]; "func.text_offset" }
            4 => { let i = rng.below(m.symbols.len()); m.symbols[i].size = big[rng.below(4)]; "symbol.size" }
            5 => { let i = rng.below(m.symbols.len()); m.symbols[i].offset = big[rng.below(4)]; "symbol.offset" }
            6 if !m.relocs.is_empty() => { let i = rng.below(m.relocs.len()); m.relocs[i].offset = big[rng.below(4)]; "reloc.offset" }
            7 if !m.rodata.is_empty() => {
                // A 32-bit count or length field somewhere in `.rodata`.
                let p = rng.below(m.rodata.len()) & !3;
                if p + 4 <= m.rodata.len() {
                    m.rodata[p..p + 4].copy_from_slice(&big[rng.below(4)].to_le_bytes());
                }
                "rodata.word"
            }
            _ => { let l = rng.below(m.funcs.len() + 1); m.funcs.truncate(l); "funcs.truncate" }
        };
        v.push((name.to_string(), m));
    }
    v
}

/// Outcome counts of the Mach, witness and malformed-input checks on one program.
#[derive(Default, Debug)]
struct Robust {
    mach: usize,
    mach_rejected: usize,
    /// Accepted Mach mutants whose re-encoding gives the same `.text` (an equivalent program).
    mach_equivalent: usize,
    mach_escapes: Vec<String>,
    witness: usize,
    witness_rejected: usize,
    /// Witness mutants that were accepted: sound, since the bytes and the Mach are unchanged.
    witness_accepted: usize,
    witness_panics: Vec<String>,
    malformed: usize,
    malformed_rejected: usize,
    malformed_panics: Vec<String>,
    /// Largest validator allocation on a malformed input over the one on the valid input.
    alloc_ratio: f64,
}

fn robustness(mach: &PhysMachProgram, out: &CompiledProgram, wit: &EncodeWitness, target: Target, n: usize, seed: u64) -> Robust {
    let mut rng = Rng(seed);
    let mut r = Robust::default();
    for (name, fi, m) in mach_mutants(mach, &mut rng, n) {
        r.mach += 1;
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| verify_encoded_coverage(&m, out, wit).is_err()));
        match res {
            Ok(true) => r.mach_rejected += 1,
            Ok(false) => {
                // Accepted: an escape unless the mutated program encodes to the same bytes.
                let same = encode_program_witness(&m, target).map(|(o, _)| o.text == out.text).unwrap_or(false);
                if same {
                    r.mach_equivalent += 1;
                } else {
                    r.mach_escapes.push(format!("{name} (fn {fi})"));
                }
            }
            Err(_) => r.mach_escapes.push(format!("{name}: panic")),
        }
    }
    for (name, m) in witness_mutants(wit, &mut rng, n) {
        r.witness += 1;
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| verify_encoded_coverage(mach, out, &m).is_err())) {
            Ok(true) => r.witness_rejected += 1,
            Ok(false) => r.witness_accepted += 1,
            Err(_) => r.witness_panics.push(name),
        }
    }
    let (_, base) = peak_during(|| verify_encoded_coverage(mach, out, wit).is_ok());
    let mut worst = 0usize;
    for (name, m) in malformed_mutants(out, &mut rng, n) {
        r.malformed += 1;
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| peak_during(|| verify_encoded_coverage(mach, &m, wit).is_err())));
        match res {
            Ok((rejected, peak)) => {
                worst = worst.max(peak);
                if rejected {
                    r.malformed_rejected += 1;
                }
            }
            Err(_) => r.malformed_panics.push(name),
        }
    }
    r.alloc_ratio = worst as f64 / base.max(1) as f64;
    r
}


/// Metadata mutants: `(name, mutated program)`.
fn metadata_mutants(out: &CompiledProgram, rng: &mut Rng, per_kind: usize) -> Vec<(String, CompiledProgram)> {
    let mut v = Vec::new();
    for _ in 0..per_kind {
        if !out.stack_maps.is_empty() {
            let mut m = out.clone();
            let i = rng.below(m.stack_maps.len());
            m.stack_maps[i].pc_offset ^= 1 << rng.below(4);
            v.push(("stackmap.pc".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.stack_maps.len());
            m.stack_maps[i].frame_size ^= 8;
            v.push(("stackmap.frame".into(), m));
            let with_roots: Vec<usize> =
                (0..out.stack_maps.len()).filter(|&i| !out.stack_maps[i].roots.is_empty()).collect();
            if !with_roots.is_empty() {
                let mut m = out.clone();
                let i = with_roots[rng.below(with_roots.len())];
                let r = rng.below(m.stack_maps[i].roots.len());
                m.stack_maps[i].roots[r].reg_or_slot ^= 8;
                v.push(("stackmap.root".into(), m));
            }
        }
        if !out.pcln.is_empty() {
            let mut m = out.clone();
            let i = rng.below(m.pcln.len());
            m.pcln[i].line ^= 1;
            v.push(("pcln.line".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.pcln.len());
            m.pcln[i].pc_offset ^= 1;
            v.push(("pcln.pc".into(), m));
        }
        if !out.relocs.is_empty() {
            let mut m = out.clone();
            let i = rng.below(m.relocs.len());
            m.relocs[i].offset ^= 1;
            v.push(("reloc.offset".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.relocs.len());
            m.relocs[i].addend += 1;
            v.push(("reloc.addend".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.relocs.len());
            m.relocs[i].symbol.push('x');
            v.push(("reloc.symbol".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.relocs.len());
            let dup = m.relocs[i].clone();
            m.relocs.push(dup);
            v.push(("reloc.duplicate".into(), m));
        }
        // `.relro` relocations: exactly the literal area header's (`lits::relro_relocs_ok`).
        if !out.relro_relocs.is_empty() {
            let mut m = out.clone();
            m.relro_relocs.clear();
            v.push(("relro_reloc.dropped".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.relro_relocs.len());
            m.relro_relocs[i].addend += 8;
            v.push(("relro_reloc.addend".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.relro_relocs.len());
            m.relro_relocs[i].symbol.push('x');
            v.push(("relro_reloc.symbol".into(), m));
            let mut m = out.clone();
            let i = rng.below(m.relro_relocs.len());
            m.relro_relocs[i].offset += 8;
            v.push(("relro_reloc.offset".into(), m));
            let mut m = out.clone();
            let mut extra = m.relro_relocs[0].clone();
            extra.offset = 16;
            m.relro_relocs.push(extra);
            v.push(("relro_reloc.extra".into(), m));
        }
        let mut m = out.clone();
        let i = rng.below(m.funcs.len());
        m.funcs[i].text_offset ^= 1;
        v.push(("func.offset".into(), m));
        let mut m = out.clone();
        let i = rng.below(m.symbols.len());
        m.symbols[i].offset ^= 1;
        v.push(("symbol.offset".into(), m));
        for name in [
            beamc_core::abi::SYM_STACKMAP_TABLE,
            beamc_core::abi::SYM_PCLN_TABLE,
            beamc_core::abi::SYM_EXPORT_TABLE,
            beamc_core::abi::SYM_PRIM_TABLE,
        ] {
            if let Some(s) = out.symbols.iter().find(|s| s.name == name) {
                if s.size > 0 {
                    let mut m = out.clone();
                    let p = s.offset as usize + rng.below(s.size as usize);
                    m.rodata[p] ^= 1 << rng.below(8);
                    v.push((format!("rodata.{name}"), m));
                }
            }
        }
    }
    v
}

/// `(pc, frame_size, sorted_roots)`.
type StackMapRow = (u32, u16, Vec<(u8, u8, u16)>);

/// Independently decode `rodata.beamc_stackmap_table` (plain or paged-compact) into
/// its rows for semantic-equivalence checks.
fn decode_stackmap_rows(out: &CompiledProgram) -> Option<Vec<StackMapRow>> {
    use beamc_core::abi_names::tables::{
        COMPACT_STACK_MAPS, STACK_MAP_DESCRIPTOR_BITS, STACK_MAP_DESCRIPTOR_MASK,
        STACK_MAP_PAGE_SHIFT,
    };
    let s = out.symbols.iter().find(|s| s.name == beamc_core::abi::SYM_STACKMAP_TABLE)?;
    let start = s.offset as usize;
    let end = start.checked_add(s.size as usize)?;
    let t = out.rodata.get(start..end)?;
    let rd16 = |p: usize| -> Option<u16> {
        Some(u16::from_le_bytes(t.get(p..p + 2)?.try_into().ok()?))
    };
    let rd32 = |p: usize| -> Option<u32> {
        Some(u32::from_le_bytes(t.get(p..p + 4)?.try_into().ok()?))
    };
    let count = rd32(0)? as usize;
    let extra = rd32(4)?;
    let compact = (extra & COMPACT_STACK_MAPS) != 0;
    let root_count = (extra & !COMPACT_STACK_MAPS) as usize;
    let (pages, dir, map, descs, desc, roots_off) = if compact {
        let pages = rd32(8)? as usize;
        let descs = rd32(12)? as usize;
        let dir = 16usize;
        let map = dir.checked_add(pages.checked_add(1)?.checked_mul(4)?)?;
        let desc = map.checked_add(count.checked_mul(4)?)?;
        let roots_off = desc.checked_add(descs.checked_mul(8)?)?;
        (pages, dir, map, descs, desc, roots_off)
    } else {
        let roots_off = 8usize.checked_add(count.checked_mul(16)?)?;
        (0, 0, 0, 0, 0, roots_off)
    };
    if roots_off.checked_add(root_count.checked_mul(4)?)? != t.len() {
        return None;
    }
    let mut rows = Vec::with_capacity(count);
    let mut page = 0usize;
    for i in 0..count {
        let (pc, first, frame, nroots) = if compact {
            while page < pages && rd32(dir + 4 * (page + 1))? as usize <= i {
                page += 1;
            }
            if rd32(dir + 4 * page)? as usize > i {
                return None;
            }
            let row = rd32(map + 4 * i)?;
            let id = (row & STACK_MAP_DESCRIPTOR_MASK) as usize;
            if id >= descs {
                return None;
            }
            let pc = ((page as u32) << STACK_MAP_PAGE_SHIFT) | (row >> STACK_MAP_DESCRIPTOR_BITS);
            let d = desc + 8 * id;
            (pc, rd32(d)? as usize, rd16(d + 4)?, rd16(d + 6)? as usize)
        } else {
            let e = 8 + 16 * i;
            (rd32(e)?, rd32(e + 8)? as usize, rd16(e + 4)?, rd16(e + 6)? as usize)
        };
        if first.checked_add(nroots)? > root_count {
            return None;
        }
        let mut roots = Vec::with_capacity(nroots);
        for k in 0..nroots {
            let r = roots_off + 4 * (first + k);
            roots.push((t[r], t[r + 1], rd16(r + 2)?));
        }
        roots.sort_unstable();
        rows.push((pc, frame, roots));
    }
    if compact && rd32(dir + 4 * pages)? as usize != count {
        return None;
    }
    Some(rows)
}

fn stackmap_rows_equal(orig: &CompiledProgram, mutated: &CompiledProgram) -> bool {
    matches!(
        (decode_stackmap_rows(orig), decode_stackmap_rows(mutated)),
        (Some(a), Some(b)) if a == b
    )
}

/// Corrupt verified `.text` bytes (`mutations` of them, one at a time) and the metadata (20
/// rounds of every metadata mutant kind); every corruption must be rejected unless it produces
/// semantically equivalent stack map rows. Returns the text escapes, the number of text
/// mutations on fixup fields, the metadata escapes, the number of metadata mutants, and the
/// number of semantically equivalent metadata mutants.
fn mutation_escapes(
    mach: &PhysMachProgram,
    out: &CompiledProgram,
    wit: &EncodeWitness,
    cov: &[u8],
    mutations: usize,
    seed: u64,
) -> (Vec<String>, usize, Vec<String>, usize, usize) {
    let positions: Vec<usize> = (0..cov.len()).filter(|&i| cov[i] != 0).collect();
    let mut rng = Rng(seed);
    let mut escapes = Vec::new();
    let mut field_muts = 0usize;
    for _ in 0..mutations {
        let p = positions[rng.below(positions.len())];
        let x = (1 + rng.below(255)) as u8;
        let mut m = out.clone();
        m.text[p] ^= x;
        if cov[p] == 2 {
            field_muts += 1;
        }
        if !rejects(mach, &m, wit) {
            escapes.push(format!("text[{p:#x}] ^= {x:#04x} (cov {})", cov[p]));
        }
    }
    let stackmap_name = format!("rodata.{}", beamc_core::abi::SYM_STACKMAP_TABLE);
    let mut meta_escapes = Vec::new();
    let mut meta_count = 0usize;
    let mut meta_equivalent = 0usize;
    for _ in 0..20 {
        for (name, m) in metadata_mutants(out, &mut rng, 1) {
            meta_count += 1;
            if !rejects(mach, &m, wit) {
                if name == stackmap_name && stackmap_rows_equal(out, &m) {
                    meta_equivalent += 1;
                } else {
                    meta_escapes.push(name);
                }
            }
        }
    }
    (escapes, field_muts, meta_escapes, meta_count, meta_equivalent)
}

/// Every file as its own program: count accepted / rejected / not compiled per target.
fn run_each(files: &[PathBuf], targets: &[Target], plain: bool) {
    let mut text_bytes = vec![0usize; targets.len()];
    let mut accepted = vec![0usize; targets.len()];
    let mut rejected = vec![0usize; targets.len()];
    let mut skipped = 0usize;
    for file in files {
        let raw = std::fs::read(file).expect("read");
        let Ok(module) = decode_module(&raw) else {
            skipped += 1;
            continue;
        };
        let beam = BeamProgram { modules: vec![module] };
        let Ok(ssa) = beamc_core::ssa::lift_program(&beam) else {
            skipped += 1;
            continue;
        };
        let witness = beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64);
        let Ok((opt, _)) = beamc_core::opt::optimize_program_with_stats(&ssa, &witness) else {
            skipped += 1;
            continue;
        };
        for (ti, &target) in targets.iter().enumerate() {
            let regalloc = if target == Target::LinuxX86_64 {
                witness.regalloc.clone()
            } else {
                opt.functions.iter().map(|f| beamc_oracle::regalloc::allocate_function(f, target).0).collect()
            };
            let Ok(low) = beamc_core::lower_rt::lower_program(&opt, target) else { continue };
            // `--plain`: the certified build's selection (no jump tables), encoder and validator.
            let Ok(mach) = beamc_core::mach::select_and_validate_mode(&low, target, &regalloc, &[], plain) else { continue };
            let encoded = if plain {
                beamc_core::encode::encode_program_witness_plain(&mach, target)
            } else {
                encode_program_witness(&mach, target)
            };
            let Ok((out, wit)) = encoded else { continue };
            let checked = if plain {
                beamc_core::encode::verify::verify_encoded_layout_certified(&mach, &out, &wit).map(|_| ())
            } else {
                verify_encoded_coverage(&mach, &out, &wit).map(|_| ())
            };
            match checked {
                Ok(()) => {
                    accepted[ti] += 1;
                    text_bytes[ti] += out.text.len();
                }
                Err(e) => {
                    rejected[ti] += 1;
                    println!("REJECTED {} {}: {}", label(target), file.display(), e.message);
                }
            }
        }
    }
    for (ti, &target) in targets.iter().enumerate() {
        println!(
            "{}: accepted {} rejected {} text bytes {}",
            label(target), accepted[ti], rejected[ti], text_bytes[ti]
        );
    }
    println!("not compiled by the front end: {skipped}");
    if rejected.iter().any(|&r| r != 0) {
        std::process::exit(1);
    }
}

fn main() {
    let mut targets = Vec::new();
    let mut mutations = 2000usize;
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut files: Vec<PathBuf> = Vec::new();
    let mut each = false;
    let mut plain = false;
    let mut distinct = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--target" => targets.push(parse_target(&args.next().expect("target"))),
            "--mutations" => mutations = args.next().expect("n").parse().expect("n"),
            "--seed" => seed = args.next().expect("seed").parse().expect("seed"),
            "--each" => each = true,
            "--distinct" => distinct = true,
            "--plain" => plain = true,
            _ => {
                let p = PathBuf::from(&a);
                if p.is_dir() {
                    let mut v: Vec<PathBuf> = std::fs::read_dir(&p)
                        .expect("dir")
                        .filter_map(|e| e.ok().map(|e| e.path()))
                        .filter(|p| p.extension().is_some_and(|x| x == "beam"))
                        .collect();
                    v.sort();
                    files.extend(v);
                } else {
                    files.push(p);
                }
            }
        }
    }
    if targets.is_empty() {
        targets = vec![Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];
    }
    if each {
        run_each(&files, &targets, plain);
        return;
    }
    let raws: Vec<Vec<u8>> = files.iter().map(|f| std::fs::read(f).expect("read")).collect();
    let t_front = Instant::now();
    let modules = raws.iter().map(|r| decode_module(r).expect("decode")).collect();
    let beam = BeamProgram { modules };
    let ssa = beamc_core::ssa::lift_program(&beam).expect("lift");
    let witness = beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64);
    let (opt, _) = beamc_core::opt::optimize_program_with_stats(&ssa, &witness).expect("opt");
    let front = t_front.elapsed().as_secs_f64();
    println!("modules: {}  functions: {}  frontend+opt {:.3} s", files.len(), ssa.functions.len(), front);
    let mut total_escapes = 0usize;
    for target in targets {
        let regalloc = if target == Target::LinuxX86_64 {
            witness.regalloc.clone()
        } else {
            opt.functions.iter().map(|f| beamc_oracle::regalloc::allocate_function(f, target).0).collect()
        };
        let t_back = Instant::now();
        let low = beamc_core::lower_rt::lower_program(&opt, target).expect("lower");
        let mach = beamc_core::mach::select_and_validate(&low, target, &regalloc).expect("select");
        let back = t_back.elapsed().as_secs_f64();
        let t0 = Instant::now();
        let (out, wit) = encode_program_witness(&mach, target).expect("encode");
        if distinct {
            // Dedup potential of re-emission: distinct (step kind, op group) keys over all
            // steps. The emitter state is ignored, so this is an upper bound on the hit rate.
            let mut keys: std::collections::HashSet<String> = Default::default();
            let mut op_keys: std::collections::HashSet<String> = Default::default();
            let (mut steps, mut op_steps) = (0usize, 0usize);
            for (fi, fs) in wit.steps.iter().enumerate() {
                let f = &mach.functions[fi];
                for st in fs {
                    let ops = &f.ops[st.first as usize..(st.first + st.count) as usize];
                    let k = format!("{}{:?}", st.kind, ops);
                    steps += 1;
                    if st.kind == 0 {
                        op_steps += 1;
                        op_keys.insert(k.clone());
                    }
                    keys.insert(k);
                }
            }
            println!(
                "{}: distinct step keys {} of {} steps ({:.1}% repeats); op steps {} of {} ({:.1}% repeats)",
                label(target), keys.len(), steps, 100.0 * (1.0 - keys.len() as f64 / steps.max(1) as f64),
                op_keys.len(), op_steps, 100.0 * (1.0 - op_keys.len() as f64 / op_steps.max(1) as f64)
            );
            continue;
        }
        let t_enc = t0.elapsed();
        let t1 = Instant::now();
        let res = verify_encoded_coverage(&mach, &out, &wit);
        let t_ver = t1.elapsed();
        let (stats, cov) = match res {
            Ok(v) => v,
            Err(e) => {
                println!("{}: REJECTED (false reject): {}: {}", label(target), e.stage, e.message);
                total_escapes += 1;
                continue;
            }
        };
        let covered = cov.iter().filter(|&&c| c != 0).count();
        println!(
            "{}: accepted; encode {:.3} s, verify {:.3} s (+{:.1}%); .text {} B, verified {} B ({:.2}%); steps {} rel8 {} stubs {} prim-ids {} outlined-sites {}",
            label(target),
            t_enc.as_secs_f64(),
            t_ver.as_secs_f64(),
            100.0 * t_ver.as_secs_f64() / t_enc.as_secs_f64(),
            out.text.len(),
            covered,
            100.0 * covered as f64 / out.text.len().max(1) as f64,
            stats[0], stats[1], stats[2], stats[3], stats[4]
        );
        let mut rules = String::new();
        for (k, name) in beamc_core::encode::verify::RULE_NAMES.iter().enumerate() {
            let n = stats[beamc_core::encode::verify::STAT_RULE + k];
            if n != 0 {
                rules.push_str(&format!("\n    {name}: {n}"));
            }
        }
        println!("{}: steps per rule (R1 short/relaxed {}, outlined sites {}, veneers {}):{}", label(target), stats[1], stats[4], stats[5], rules);
        let total = front + back + t_enc.as_secs_f64();
        println!(
            "{}: pipeline without verify {:.3} s (frontend+opt {:.3}, lower+select {:.3}, encode {:.3}); verify adds {:.3} s = {:.1}%",
            label(target), total, front, back, t_enc.as_secs_f64(), t_ver.as_secs_f64(),
            100.0 * t_ver.as_secs_f64() / total
        );
        // Rule histogram: (kind, ops per step) -> steps; outlining placement counts.
        let mut hist: std::collections::BTreeMap<(u8, u32), u64> = Default::default();
        let mut outl = [0u64; 5];
        for fs in &wit.steps {
            for s in fs {
                *hist.entry((s.kind, s.count.min(9))).or_default() += 1;
                outl[s.out as usize] += 1;
            }
        }
        const KINDS: [&str; 9] =
            ["op", "sites", "prim", "table", "rt-thunk", "grow", "a64-prim-site", "a64-setup", "a64-pair"];
        let mut line = String::new();
        for ((k, c), n) in &hist {
            line.push_str(&format!(" {}x{}={}", KINDS[*k as usize], c, n));
        }
        println!("{}: rules:{}", label(target), line);
        // Approximate `.text` share per step kind: a step's bytes run to the next step's offset
        // (or the function end); bytes outside every function are shared stubs, pools, entries.
        let mut kbytes = [0u64; 9];
        let mut in_funcs = 0u64;
        for (fi, fs) in wit.steps.iter().enumerate() {
            let len = out.funcs[fi].text_len as u64;
            in_funcs += len;
            for (k, st) in fs.iter().enumerate() {
                let end = fs.get(k + 1).map_or(len, |n| n.off as u64);
                kbytes[st.kind as usize] += end.saturating_sub(st.off as u64);
            }
        }
        let total = out.text.len().max(1) as f64;
        let mut line = String::new();
        for (k, b) in kbytes.iter().enumerate() {
            if *b != 0 {
                line.push_str(&format!(" {}={:.1}%", KINDS[k], 100.0 * *b as f64 / total));
            }
        }
        let outside = out.text.len() as u64 - in_funcs.min(out.text.len() as u64);
        println!("{}: .text share by step kind:{} outside-functions={:.1}%", label(target), line, 100.0 * outside as f64 / total);
        println!(
            "{}: outlined steps: call-first {} call-next {} tail-first {} tail-next {}",
            label(target), outl[1], outl[2], outl[3], outl[4]
        );
        if cov.is_empty() {
            println!("{}: no coverage (target not validated yet)", label(target));
            continue;
        }
        let (escapes, field_muts, meta_escapes, meta_count, meta_equivalent) = mutation_escapes(&mach, &out, &wit, &cov, mutations, seed ^ (target as u64 + 1));
        println!(
            "{}: text mutations {} (fields {}), escapes {}",
            label(target),
            mutations,
            field_muts,
            escapes.len()
        );
        for e in escapes.iter().take(20) {
            println!("  escape: {e}");
        }
        total_escapes += escapes.len();
        println!(
            "{}: metadata mutations {}, equivalent {}, escapes {}",
            label(target),
            meta_count,
            meta_equivalent,
            meta_escapes.len()
        );
        for e in meta_escapes.iter().take(20) {
            println!("  escape: {e}");
        }
        total_escapes += meta_escapes.len();
        let rb = robustness(&mach, &out, &wit, target, (mutations / 3).max(50), seed ^ (target as u64 + 7));
        println!(
            "{}: mach mutations {} (rejected {}, equivalent {}), escapes {}",
            label(target), rb.mach, rb.mach_rejected, rb.mach_equivalent, rb.mach_escapes.len()
        );
        println!(
            "{}: witness mutations {} (rejected {}, accepted with unchanged bytes and Mach {}), panics {}",
            label(target), rb.witness, rb.witness_rejected, rb.witness_accepted, rb.witness_panics.len()
        );
        println!(
            "{}: malformed outputs {} (rejected {}), panics {}, peak allocation {:.2}x the valid input's",
            label(target), rb.malformed, rb.malformed_rejected, rb.malformed_panics.len(), rb.alloc_ratio
        );
        for e in rb.mach_escapes.iter().chain(&rb.witness_panics).chain(&rb.malformed_panics).take(20) {
            println!("  escape: {e}");
        }
        total_escapes += rb.mach_escapes.len() + rb.witness_panics.len() + rb.malformed_panics.len();
    }
    std::process::exit(if total_escapes == 0 { 0 } else { 1 });
}

#[cfg(test)]
mod tests {
    use super::*;

    /// CI mutation gate for `verify_encoded` (off by default in the driver): on the repository
    /// fixtures compiled as one program, on every native target, the validator accepts the
    /// output; rejects every text and metadata corruption and every Mach-input change that
    /// encodes differently; never panics on a changed witness or a malformed output; and
    /// allocates at most 4x on a malformed output what it does on the valid one.
    #[test]
    fn verify_encoded_rejects_every_mutation() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
        let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
            .expect("fixtures")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "beam"))
            .collect();
        files.sort();
        let raws: Vec<Vec<u8>> = files.iter().map(|f| std::fs::read(f).expect("read")).collect();
        let beam = BeamProgram { modules: raws.iter().map(|r| decode_module(r).expect("decode")).collect() };
        let ssa = beamc_core::ssa::lift_program(&beam).expect("lift");
        let witness = beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64);
        let (opt, _) = beamc_core::opt::optimize_program_with_stats(&ssa, &witness).expect("opt");
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            let regalloc = if target == Target::LinuxX86_64 {
                witness.regalloc.clone()
            } else {
                opt.functions.iter().map(|f| beamc_oracle::regalloc::allocate_function(f, target).0).collect()
            };
            let low = beamc_core::lower_rt::lower_program(&opt, target).expect("lower");
            let mach = beamc_core::mach::select_and_validate(&low, target, &regalloc).expect("select");
            let (out, wit) = encode_program_witness(&mach, target).expect("encode");
            let (_, cov) = verify_encoded_coverage(&mach, &out, &wit).expect("false reject");
            let (text, _, meta, n_meta, _) = mutation_escapes(&mach, &out, &wit, &cov, 200, 0x9E37_79B9 ^ target as u64);
            assert!(n_meta > 0, "{}: no metadata mutants", label(target));
            assert!(text.is_empty() && meta.is_empty(), "{}: escapes: {text:?} {meta:?}", label(target));
            // Every primitive-table row's payload offset is pinned, an empty payload's too and one
            // pointing at another copy of the same bytes (random metadata mutants hit these rarely).
            let ps = out.symbols.iter().find(|s| s.name == beamc_core::abi::SYM_PRIM_TABLE).expect("prim table");
            let base = ps.offset as usize;
            let rows = u32::from_le_bytes(out.rodata[base..base + 4].try_into().unwrap()) as usize;
            assert!(rows > 0, "{}: empty primitive table", label(target));
            for r in 0..rows {
                let at = base + 8 + 16 * r + 4;
                for bit in [0u32, 2] {
                    let mut m = out.clone();
                    let o = u32::from_le_bytes(m.rodata[at..at + 4].try_into().unwrap()) ^ (1 << bit);
                    m.rodata[at..at + 4].copy_from_slice(&o.to_le_bytes());
                    assert!(rejects(&mach, &m, &wit), "{}: primitive row {r} offset ^ {} accepted", label(target), 1u32 << bit);
                }
            }
            let rb = robustness(&mach, &out, &wit, target, 100, 0x51_7CC1 ^ target as u64);
            assert!(rb.mach > 0 && rb.witness > 0 && rb.malformed > 0, "{}: no mutants: {rb:?}", label(target));
            assert!(rb.mach_escapes.is_empty(), "{}: Mach mutations accepted: {:?}", label(target), rb.mach_escapes);
            assert!(rb.witness_panics.is_empty(), "{}: witness mutations panicked: {:?}", label(target), rb.witness_panics);
            assert!(rb.malformed_panics.is_empty(), "{}: malformed outputs panicked: {:?}", label(target), rb.malformed_panics);
            reds_sites_check(&mach, &out, &wit, target);
            assert!(rb.alloc_ratio <= 4.0, "{}: allocation on malformed input {:.1}x the valid one", label(target), rb.alloc_ratio);
        }
        // Each fixture on its own: there the encoder outlines steps shared by several callers,
        // so one site address is walked more than once (`verify_encoded_site_visits`) and
        // `reds_sites` merges it. At least one sample must exercise that.
        let mut shared = 0usize;
        for raw in &raws {
            let one = BeamProgram { modules: vec![decode_module(raw).expect("decode")] };
            let ssa = beamc_core::ssa::lift_program(&one).expect("lift");
            let witness = beamc_oracle::analyze_program_for(&one, &ssa, Target::LinuxX86_64);
            let (opt, _) = beamc_core::opt::optimize_program_with_stats(&ssa, &witness).expect("opt");
            for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
                let regalloc = if target == Target::LinuxX86_64 {
                    witness.regalloc.clone()
                } else {
                    opt.functions.iter().map(|f| beamc_oracle::regalloc::allocate_function(f, target).0).collect()
                };
                let low = beamc_core::lower_rt::lower_program(&opt, target).expect("lower");
                let mach = beamc_core::mach::select_and_validate(&low, target, &regalloc).expect("select");
                let (out, wit) = encode_program_witness(&mach, target).expect("encode");
                let (n_sites, n_visits) = reds_sites_check(&mach, &out, &wit, target);
                shared += n_visits - n_sites;
            }
        }
        assert!(shared > 0, "no fixture has a reduction check in a step shared by several callers");
    }

    /// REDS-SITE on one program: `reds_sites` is strictly increasing by address; each site is the
    /// plain `reds_left -= cost` decrement at that address; the walk visits exactly one site per
    /// reduction check of the Mach program (`AluRI Sub reds` + `Jcc Le`); every visited address is
    /// a site and every site was visited (the merge neither drops nor invents a site). Returns
    /// `(sites, visits)`.
    fn reds_sites_check(mach: &PhysMachProgram, out: &CompiledProgram, wit: &EncodeWitness, target: Target) -> (usize, usize) {
        let sites = beamc_core::encode::verify::verify_encoded_sites(mach, out, wit).expect("sites");
        assert!(!sites.is_empty(), "{}: no reduction-check sites", label(target));
        assert!(sites.windows(2).all(|w| w[0].0 < w[1].0), "{}: reds_sites not strictly increasing", label(target));
        // `encode_program` hands the same sites out with the validated program.
        let validated = beamc_core::encode::encode_program(mach, target).expect("encode_program");
        assert_eq!(validated.reds_sites, sites, "{}: CompiledProgram.reds_sites", label(target));
        // `step_addrs`: one address per witness step. A step in the function body lies inside
        // the function; an outlined step lies past every function body (its shared stub); every
        // reduction-check site is the address of the step that starts that check.
        assert_eq!(validated.step_addrs.len(), wit.steps.len(), "{}: step_addrs per function", label(target));
        let bodies_end = out.funcs.iter().map(|f| f.text_offset + f.text_len).max().unwrap_or(0);
        let mut check_addrs = Vec::new();
        for (fi, (ss, addrs)) in wit.steps.iter().zip(&validated.step_addrs).enumerate() {
            assert_eq!(ss.len(), addrs.len(), "{}: f{fi}: one address per step", label(target));
            let f = &out.funcs[fi];
            for (s, &a) in ss.iter().zip(addrs) {
                // `<=`: a zero-length step at a function's end sits at the function's end.
                assert!((a as usize) <= out.text.len(), "{}: f{fi}: step address past .text", label(target));
                if s.out == 0 {
                    assert!(a >= f.text_offset && a <= f.text_offset + f.text_len, "{}: f{fi}: step {} at {a:#x} outside its function", label(target), s.first);
                } else {
                    assert!(a >= bodies_end, "{}: f{fi}: outlined step {} at {a:#x} inside the function bodies", label(target), s.first);
                }
                let ops = &mach.functions[fi].ops;
                let k = s.first as usize;
                if k + 1 < ops.len()
                    && matches!(ops[k], MachOp::AluRI { op: beamc_core::mach::AluOp::Sub, dst, imm } if dst == (if target == Target::LinuxX86_64 { beamc_core::mach::X86_REGS.reds } else { beamc_core::mach::A64_REGS.reds }) && imm > 0)
                    && matches!(ops[k + 1], MachOp::Jcc { cond: beamc_core::mach::Cond::Le, .. })
                {
                    check_addrs.push(a);
                }
            }
        }
        check_addrs.sort_unstable();
        check_addrs.dedup();
        assert_eq!(check_addrs, sites.iter().map(|s| s.0).collect::<Vec<_>>(), "{}: the sites are the addresses of the reduction-check steps", label(target));
        let reds = if target == Target::LinuxX86_64 { beamc_core::mach::X86_REGS.reds } else { beamc_core::mach::A64_REGS.reds };
        let pattern = mach
            .functions
            .iter()
            .flat_map(|f| f.ops.windows(2))
            .filter(|w| {
                matches!(w[0], MachOp::AluRI { op: beamc_core::mach::AluOp::Sub, dst, imm } if dst == reds && imm > 0)
                    && matches!(w[1], MachOp::Jcc { cond: beamc_core::mach::Cond::Le, .. })
            })
            .count();
        let visits = beamc_core::encode::verify::verify_encoded_site_visits(mach, out, wit).expect("visits");
        assert_eq!(visits.len(), pattern, "{}: one visited site per reduction check", label(target));
        assert!(sites.len() <= pattern, "{}: more sites than reduction checks", label(target));
        assert!(
            visits.iter().all(|v| sites.binary_search_by_key(&v.0, |s| s.0).is_ok_and(|i| sites[i] == *v)),
            "{}: a reduction check's address is not a site",
            label(target)
        );
        assert!(
            sites.iter().all(|s| visits.contains(s)),
            "{}: a site no reduction check was walked at",
            label(target)
        );
        for &(at, cost) in &sites {
            let b = &out.text[at as usize..];
            let ok = if target == Target::LinuxX86_64 {
                // sub r14, imm8 / imm32 (REX.WB 83 /5 ib or 81 /5 id).
                (b[..3] == [0x49, 0x83, 0xEE] && u32::from(b[3]) == cost)
                    || (b[..3] == [0x49, 0x81, 0xEE] && u32::from_le_bytes(b[3..7].try_into().unwrap()) == cost)
            } else {
                // subs x27, x27, #cost (the Lean `A64Reduction` shape).
                let w = u32::from_le_bytes(b[..4].try_into().unwrap());
                w & 0xFFC0_03FF == 0xF100_037B && (w >> 10) & 0xFFF == cost
            };
            assert!(ok, "{}: site {at:#x} (cost {cost}) is not a reductions decrement: {:02x?}", label(target), &b[..8]);
        }
        (sites.len(), visits.len())
    }

    #[test]
    fn stackmap_root_slice_alias_is_equivalent_only_when_rows_match() {
        use beamc_core::abi_names::tables::{
            COMPACT_STACK_MAPS, STACK_MAP_DESCRIPTOR_BITS,
        };
        use beamc_core::encode::{DefinedSymbol, SymSection};

        let mut rodata = Vec::new();
        let push_u32 = |buf: &mut Vec<u8>, v: u32| buf.extend_from_slice(&v.to_le_bytes());
        let push_u16 = |buf: &mut Vec<u8>, v: u16| buf.extend_from_slice(&v.to_le_bytes());
        let push_root = |buf: &mut Vec<u8>, loc: u8, kind: u8, slot: u16| {
            buf.push(loc);
            buf.push(kind);
            buf.extend_from_slice(&slot.to_le_bytes());
        };
        // Header: count=2, compact, root_count=4, pages=1, descs=2
        push_u32(&mut rodata, 2);
        push_u32(&mut rodata, 4 | COMPACT_STACK_MAPS);
        push_u32(&mut rodata, 1);
        push_u32(&mut rodata, 2);
        // Page directory (pages + 1 = 2 entries): [0, 2]
        push_u32(&mut rodata, 0);
        push_u32(&mut rodata, 2);
        // Row map (2 entries): pc=0x10 desc=0, pc=0x20 desc=1
        let map_off = rodata.len();
        push_u32(&mut rodata, 0x10 << STACK_MAP_DESCRIPTOR_BITS);
        push_u32(&mut rodata, (0x20 << STACK_MAP_DESCRIPTOR_BITS) | 1);
        // Descriptors (2 entries): both have frame=48, nroots=2; roots[0..2] and roots[2..4] are swapped duplicates.
        let desc_off = rodata.len();
        push_u32(&mut rodata, 0);
        push_u16(&mut rodata, 48);
        push_u16(&mut rodata, 2);
        push_u32(&mut rodata, 2);
        push_u16(&mut rodata, 48);
        push_u16(&mut rodata, 2);
        // Roots (4 entries): [(2,0,3), (0,0,0), (0,0,0), (2,0,3)]
        let roots_off = rodata.len();
        push_root(&mut rodata, 2, 0, 3);
        push_root(&mut rodata, 0, 0, 0);
        push_root(&mut rodata, 0, 0, 0);
        push_root(&mut rodata, 2, 0, 3);

        let make = |buf: Vec<u8>| CompiledProgram {
            target: Target::LinuxAArch64,
            atom_table: Vec::new(),
            text: Vec::new(),
            relro: Vec::new(),
            relro_relocs: Vec::new(),
            literal_bss_size: 0,
            rodata: buf.clone(),
            funcs: Vec::new(),
            relocs: Vec::new(),
            symbols: vec![DefinedSymbol {
                name: beamc_core::abi::SYM_STACKMAP_TABLE.to_string(),
                section: SymSection::Rodata,
                offset: 0,
                size: buf.len() as u32,
                is_func: false,
                global: false,
            }],
            stack_maps: Vec::new(),
            pcln: Vec::new(),
            reflection_atoms: Vec::new(),
            reds_sites: Vec::new(),
            step_addrs: Vec::new(),
            safepoint_rets: Vec::new(),
        };

        let orig = make(rodata.clone());
        // 1. Alias desc[0].first_root from 0 to 2 (swapped duplicate slice): equivalent.
        let mut alias = rodata.clone();
        alias[desc_off..desc_off + 4].copy_from_slice(&2u32.to_le_bytes());
        assert!(stackmap_rows_equal(&orig, &make(alias)));
        // 2. Mutate a root slot: not equivalent.
        let mut bad_root = rodata.clone();
        bad_root[roots_off + 2..roots_off + 4].copy_from_slice(&5u16.to_le_bytes());
        assert!(!stackmap_rows_equal(&orig, &make(bad_root)));
        // 3. Mutate frame_size: not equivalent.
        let mut bad_frame = rodata.clone();
        bad_frame[desc_off + 4..desc_off + 6].copy_from_slice(&64u16.to_le_bytes());
        assert!(!stackmap_rows_equal(&orig, &make(bad_frame)));
        // 4. Mutate pc_offset: not equivalent.
        let mut bad_pc = rodata.clone();
        bad_pc[map_off..map_off + 4].copy_from_slice(&(0x14u32 << STACK_MAP_DESCRIPTOR_BITS).to_le_bytes());
        assert!(!stackmap_rows_equal(&orig, &make(bad_pc)));
    }
}
