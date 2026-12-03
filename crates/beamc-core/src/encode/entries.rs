//! Entry reachability and output policy for closed-world program assembly.

use alloc::vec::Vec;

use crate::mach::{PhysMachProgram, SymRef};
use crate::module_reflection::ModuleReflection;
use crate::{CompileError, Target};

use super::{aarch64, enc_err, x86_64, CompiledProgram, EncodeCtx, FuncCode, RelocKind};

/// Assembly policy. Without complete module reflection, retain all eligible x-entries.
pub struct AssemblyOptions<'a> {
    pub emit_cabi_wrappers: bool,
    pub reflection: Option<&'a [ModuleReflection]>,
}

impl Default for AssemblyOptions<'_> {
    fn default() -> Self {
        Self {
            emit_cabi_wrappers: true,
            reflection: None,
        }
    }
}

pub fn assemble_program_with_options(
    prog: &PhysMachProgram,
    ctx: EncodeCtx,
    target: Target,
    mut codes: Vec<FuncCode>,
    options: AssemblyOptions<'_>,
) -> Result<CompiledProgram, CompileError> {
    if codes.len() != prog.functions.len() {
        return Err(enc_err("one encoded body per function expected"));
    }
    ctx.prims.patch(target, &mut codes)?;
    let xentries = if let Some(reflection) = options.reflection {
        let mut needed: Vec<_> = ctx.exports.iter().map(|&id| id != u32::MAX).collect();
        for id in &prog.on_load {
            let slot = needed
                .get_mut(id.0 as usize)
                .ok_or_else(|| enc_err("on_load function without x-entry"))?;
            *slot = true;
        }
        retain_referenced_entries(target, &codes, &mut needed)?;
        // Static fun literals are external MFA references, covered by exports. Local fun
        // identities from FunT must also survive when the optimizer removes a MakeFun.
        crate::module_reflection::retain_fun_entries(prog, reflection, &mut needed);
        Some(needed)
    } else {
        None
    };
    match target {
        Target::LinuxX86_64 => x86_64::assemble_code_with_entries(
            prog,
            codes,
            ctx.prims,
            options.emit_cabi_wrappers,
            xentries.as_deref(),
        ),
        Target::LinuxAArch64 | Target::MacOSAArch64 => aarch64::assemble_code_with_entries(
            prog,
            target,
            codes,
            ctx.prims,
            options.emit_cabi_wrappers,
            xentries.as_deref(),
        ),
    }
}

fn retain_referenced_entries(
    target: Target,
    codes: &[FuncCode],
    needed: &mut [bool],
) -> Result<(), CompileError> {
    if target == Target::LinuxX86_64 {
        for code in codes {
            for &(_, sym) in &code.sym_fixups {
                if let SymRef::XEntry(id) = sym {
                    let slot = needed
                        .get_mut(id as usize)
                        .ok_or_else(|| enc_err("reference to unknown x-entry"))?;
                    *slot = true;
                }
            }
        }
    } else {
        // AArch64 materializes an x-entry with an ADRP/ADD relocation pair. Compare
        // the complete symbol suffix, including the function ID for private entries.
        let mut targets: Vec<_> = codes
            .iter()
            .flat_map(|code| &code.relocs)
            .filter(|rel| rel.kind == RelocKind::AArch64AdrpPage21)
            .filter_map(|rel| rel.symbol.strip_prefix("beamx"))
            .collect();
        targets.sort_unstable();
        targets.dedup();
        for (code, keep) in codes.iter().zip(needed) {
            if code
                .meta
                .symbol
                .strip_prefix("beam")
                .is_some_and(|name| targets.binary_search(&name).is_ok())
            {
                *keep = true;
            }
        }
    }
    Ok(())
}
