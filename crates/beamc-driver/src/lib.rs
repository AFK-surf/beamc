//! `beamc-driver` library: the untrusted-oracle + verified-core compilation pipeline, object
//! writers (ELF64 / Mach-O), CAS build cache, the standalone-executable startup glue and native
//! linking against `libbeamrt.a`.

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
    let witness = if use_oracle {
        beamc_oracle::analyze_program_for(&beam, &ssa, target)
    } else {
        ProgramWitness::default()
    };
    let opt = beamc_core::opt::optimize_program(&ssa, &witness)?;
    compile_ssa(&opt, target, &witness)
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
