//! `beamc-driver` library: the untrusted-oracle + verified-core compilation pipeline, object
//! writers (ELF64 / Mach-O), CAS build cache, the standalone-executable startup glue and native
//! linking against `libbeamrt.a`.

pub mod archive;
pub mod cas;
pub mod link;
pub mod obj_elf;
pub mod obj_macho;

use beamc_core::abi;
use beamc_core::encode::{CompiledProgram, DefinedSymbol, RelocKind, Relocation, SymSection};
use beamc_core::ssa::SsaProgram;
use beamc_core::witness::ProgramWitness;
use beamc_core::{CompileError, Target};

/// Serialize a compiled program in the target's native relocatable object format.
pub fn write_object(p: &CompiledProgram) -> Result<Vec<u8>, String> {
    match p.target {
        Target::LinuxX86_64 | Target::LinuxAArch64 => obj_elf::write_elf(p),
        Target::MacOSAArch64 => obj_macho::write_macho(p),
    }
}

/// Backend-only pipeline (V4 → V7) for an already lifted/optimized `SsaProgram`.
pub fn compile_ssa(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
) -> Result<CompiledProgram, CompileError> {
    let low = beamc_core::lower_rt::lower_program(prog, target)?;
    let mach = beamc_core::mach::select_and_validate(&low, target, &witness.regalloc)?;
    beamc_core::encode::encode_program(&mach, target)
}

/// Full pipeline for raw `.beam` files: decode + lift (verified core), untrusted
/// `beamc-oracle` analysis (type/escape/inline/SROA plans and register allocation, every
/// witness re-checked by the core), verified optimizer, lowering, isel and encoding.
/// `use_oracle = false` (`--no-opt`) compiles with an empty witness (A/B baseline, debugging).
///
/// Track 6E: the oracle returns the verified-core optimizer's output (`OracleResult`)
/// alongside the witness, so V3 never runs twice on a full build.
pub fn compile_beams(
    raw: &[&[u8]],
    target: Target,
    use_oracle: bool,
) -> Result<CompiledProgram, CompileError> {
    let mut modules = Vec::with_capacity(raw.len());
    for m in raw {
        modules.push(beamc_core::beam::decode_module(m)?);
    }
    let beam = beamc_core::beam::BeamProgram { modules };
    let ssa = beamc_core::ssa::lift_program(&beam)?;
    let (opt, witness) = if use_oracle {
        let r = beamc_oracle::analyze_and_optimize_for(&beam, &ssa, target);
        (r.optimized_ssa, r.witness)
    } else {
        let w = ProgramWitness::default();
        let o = beamc_core::opt::optimize_program(&ssa, &w)?;
        (o, w)
    };
    compile_ssa(&opt, target, &witness)
}

/// Compile ONE module as its own single-module closed world and return the relocatable
/// object bytes. Cross-module calls become `CallApply`, resolved by `beamrt`'s apply
/// resolver at runtime — the trade `beamc-driver` makes for per-module caching (Track 6E).
///
/// This mirrors the per-unit path exercised by `corpus_tests.rs::bundled_fixtures_full_pipeline_all_targets`
/// — one `.beam` in, one object out, identical to what the audit's "per-module, 8 threads"
/// column of `docs/CORPUS_AUDIT.md` §5 measures.
pub fn compile_module_object(
    raw: &[u8],
    target: Target,
    use_oracle: bool,
) -> Result<Vec<u8>, String> {
    let compiled = compile_beams(&[raw], target, use_oracle)
        .map_err(|e| format!("compile error [{}]: {}", e.stage, e.message))?;
    write_object(&compiled)
}

/// Per-module incremental build summary (hits + misses + skipped failures).
#[derive(Debug, Default)]
pub struct IncrementalReport {
    pub members: Vec<(String, Vec<u8>)>,
    pub hits: usize,
    pub misses: usize,
    /// `(module_name, "stage: message")` for modules that failed to compile. These are
    /// excluded from `members`, so upstream failures (`mach` arity overflow, SROA F3,
    /// MakeFun arity mismatch) don't break the archive — they show up in the report
    /// exactly as the audit tool lists them.
    pub failures: Vec<(String, String)>,
}

/// Compile a program incrementally: every input module is compiled in isolation
/// (`compile_module_object`) with its own `.o` cached under `module_key(target, bytes,
/// spec_signature)`. `members` is in input order, ready for `archive::write_archive` or
/// direct use as linker inputs.
///
/// Cache correctness: because each module compiles open-world (no cross-module witness),
/// a module's object depends only on its bytes + target + flags, so changing one module
/// invalidates exactly that module. For Cue's 6,900 modules this flips the audit's "any
/// change recompiles everything" into "any change recompiles one".
pub fn compile_incremental(
    modules: &[(String, Vec<u8>)],
    target: Target,
    use_oracle: bool,
    cache: &cas::Cas,
) -> IncrementalReport {
    let salt: &[u8] = if use_oracle { b"opt" } else { b"no-opt" };
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;
    let n = modules.len();
    let hits = AtomicUsize::new(0);
    let misses = AtomicUsize::new(0);
    type Slot = Mutex<Option<Result<Vec<u8>, String>>>;
    let slots: Vec<Slot> = (0..n).map(|_| Mutex::new(None)).collect();
    let cursor = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism()
        .map(|t| t.get())
        .unwrap_or(1)
        .min(n.max(1));
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| loop {
                let i = cursor.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break;
                }
                let (_, bytes) = &modules[i];
                let key = cas::module_key(target, bytes, salt);
                let r = if let Some(cached) = cache.get(&key) {
                    hits.fetch_add(1, Ordering::Relaxed);
                    Ok(cached)
                } else {
                    match compile_module_object(bytes, target, use_oracle) {
                        Ok(obj) => {
                            let _ = cache.put(&key, &obj);
                            misses.fetch_add(1, Ordering::Relaxed);
                            Ok(obj)
                        }
                        Err(e) => Err(e),
                    }
                };
                *slots[i].lock().unwrap() = Some(r);
            });
        }
    });
    let mut out = IncrementalReport::default();
    for (i, slot) in slots.into_iter().enumerate() {
        let r = slot
            .into_inner()
            .unwrap()
            .expect("every worker filled its slot");
        match r {
            Ok(obj) => out.members.push((modules[i].0.clone(), obj)),
            Err(e) => out.failures.push((modules[i].0.clone(), e)),
        }
    }
    out.hits = hits.load(Ordering::Relaxed);
    out.misses = misses.load(Ordering::Relaxed);
    out
}

pub fn parse_target(s: &str) -> Option<Target> {
    match s {
        "linux-x86_64" | "x86_64-linux" => Some(Target::LinuxX86_64),
        "linux-aarch64" | "aarch64-linux" => Some(Target::LinuxAArch64),
        "macos-aarch64" | "aarch64-macos" | "arm64-macos" => Some(Target::MacOSAArch64),
        _ => None,
    }
}

pub fn object_extension(_t: Target) -> &'static str {
    "o"
}

// ---------------------------------------------------------------------------------------------
// Standalone executable startup glue.
// ---------------------------------------------------------------------------------------------

/// Program descriptor symbol handed to `beamrt_entry_main` by the generated `main`.
pub const PROGRAM_DESC_SYMBOL: &str = "beamc_program_desc";
/// `beamc_program_desc` magic (`"beamc\0\0\x01"`, little-endian u64).
pub const PROGRAM_DESC_MAGIC: u64 = 0x0100_0063_6d61_6562;

/// Symbols (in order) whose addresses follow `{magic, text_len}` in `beamc_program_desc`.
/// Layout (all u64, matching `beamrt::exports::ProgramDesc`):
/// `magic, text_len, code_start, atom_table, export_table, record_table, stackmap_table,
/// pcln_table, on_load_table, prim_table, literals, xret, entry_xentry, entry_arity`
/// (`entry_arity` 0: `mod:fun()`; 1: `mod:fun(Argv)` with the command-line arguments as a
/// list of strings).
pub const PROGRAM_DESC_TABLES: [&str; 10] = [
    abi::SYM_CODE_START,
    abi::SYM_ATOM_TABLE,
    abi::SYM_EXPORT_TABLE,
    abi::SYM_RECORD_TABLE,
    abi::SYM_STACKMAP_TABLE,
    abi::SYM_PCLN_TABLE,
    abi::SYM_ON_LOAD_TABLE,
    abi::SYM_PRIM_TABLE,
    abi::SYM_LITERALS,
    abi::SYM_XRET,
];

/// x-entry symbol (`beamx__…`) of the exported function `module:function/arity`.
pub fn entry_xentry_symbol(
    p: &CompiledProgram,
    module: &str,
    function: &str,
    arity: u16,
) -> Result<String, String> {
    let atom = |s: &str| p.atom_table.iter().position(|a| a == s).map(|i| i as u32);
    let (m, f) = match (atom(module), atom(function)) {
        (Some(m), Some(f)) => (m, f),
        _ => {
            return Err(format!(
                "entry {module}:{function}/{arity} is not part of the program"
            ))
        }
    };
    let func = p
        .funcs
        .iter()
        .find(|c| {
            c.mod_atom == m
                && c.fun_atom == f
                && c.arity == arity
                && p.symbols.iter().any(|d| d.global && d.name == c.symbol)
        })
        .ok_or_else(|| format!("entry {module}:{function}/{arity} is not an exported function"))?;
    let x = format!("beamx{}", &func.symbol[4..]);
    if !p.symbols.iter().any(|d| d.name == x) {
        return Err(format!("entry {module}:{function}/{arity} has no x-entry"));
    }
    Ok(x)
}

fn align_vec(v: &mut Vec<u8>, a: usize, fill: u8) {
    while !v.len().is_multiple_of(a) {
        v.push(fill);
    }
}

/// Appends the standalone-executable startup glue to `p`: the read-only program descriptor
/// `beamc_program_desc` (absolute pointers to every compiled table, `beamc_xret` and the
/// entry x-entry) and a tiny C `main(argc, argv)` that tail-calls
/// `beamrt_entry_main(argc, argv, &beamc_program_desc)`. Nothing else (no C stub) is linked.
pub fn append_entry_glue(
    p: &mut CompiledProgram,
    entry_xentry: &str,
    entry_arity: u16,
) -> Result<(), String> {
    if entry_arity > 1 {
        return Err("the entry function must have arity 0 or 1 (argv)".into());
    }
    let text_len = p.text.len() as u64;
    // Descriptor in relro.
    align_vec(&mut p.relro, 8, 0);
    let desc_off = p.relro.len() as u32;
    p.relro.extend_from_slice(&PROGRAM_DESC_MAGIC.to_le_bytes());
    p.relro.extend_from_slice(&text_len.to_le_bytes());
    let mut targets: Vec<&str> = PROGRAM_DESC_TABLES.to_vec();
    targets.push(entry_xentry);
    for t in targets {
        if !p.symbols.iter().any(|d| d.name == t) {
            return Err(format!(
                "startup glue: compiled program does not define `{t}`"
            ));
        }
        p.relro_relocs.push(Relocation {
            offset: p.relro.len() as u32,
            symbol: t.to_string(),
            kind: RelocKind::Abs64,
            addend: 0,
        });
        p.relro.extend_from_slice(&0u64.to_le_bytes());
    }
    p.relro
        .extend_from_slice(&(entry_arity as u64).to_le_bytes());
    p.symbols.push(DefinedSymbol {
        name: PROGRAM_DESC_SYMBOL.into(),
        section: SymSection::Relro,
        offset: desc_off,
        size: p.relro.len() as u32 - desc_off,
        global: true,
        is_func: false,
    });
    // `main`.
    let fill = if p.target == Target::LinuxX86_64 {
        0xCC
    } else {
        0
    };
    align_vec(&mut p.text, 16, fill);
    let main_off = p.text.len() as u32;
    let entry = beamc_core::abi::SYM_ENTRY_MAIN.to_string();
    match p.target {
        Target::LinuxX86_64 => {
            // lea rdx, [rip + beamc_program_desc]; jmp beamrt_entry_main
            p.text.extend_from_slice(&[0x48, 0x8D, 0x15, 0, 0, 0, 0]);
            p.relocs.push(Relocation {
                offset: main_off + 3,
                symbol: PROGRAM_DESC_SYMBOL.into(),
                kind: RelocKind::X86Pc32,
                addend: -4,
            });
            p.text.extend_from_slice(&[0xE9, 0, 0, 0, 0]);
            p.relocs.push(Relocation {
                offset: main_off + 8,
                symbol: entry,
                kind: RelocKind::X86PcRel32,
                addend: -4,
            });
        }
        Target::LinuxAArch64 | Target::MacOSAArch64 => {
            let words: [u32; 7] = [
                0xA9BF_7BFD, // stp x29, x30, [sp, #-16]!
                0x9100_03FD, // mov x29, sp
                0x9000_0002, // adrp x2, beamc_program_desc
                0x9100_0042, // add x2, x2, :lo12:beamc_program_desc
                0x9400_0000, // bl beamrt_entry_main
                0xA8C1_7BFD, // ldp x29, x30, [sp], #16
                0xD65F_03C0, // ret
            ];
            for w in words {
                p.text.extend_from_slice(&w.to_le_bytes());
            }
            for (off, kind, sym) in [
                (
                    8,
                    RelocKind::AArch64AdrpPage21,
                    PROGRAM_DESC_SYMBOL.to_string(),
                ),
                (
                    12,
                    RelocKind::AArch64AddLo12,
                    PROGRAM_DESC_SYMBOL.to_string(),
                ),
                (16, RelocKind::AArch64Call26, entry.clone()),
            ] {
                p.relocs.push(Relocation {
                    offset: main_off + off,
                    symbol: sym,
                    kind,
                    addend: 0,
                });
            }
        }
    }
    p.symbols.push(DefinedSymbol {
        name: "main".into(),
        section: SymSection::Text,
        offset: main_off,
        size: p.text.len() as u32 - main_off,
        global: true,
        is_func: true,
    });
    Ok(())
}
