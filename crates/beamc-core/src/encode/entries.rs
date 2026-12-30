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

/// Assemble the encoded functions and, when every function was encoded in this build (none came
/// from a code cache without a witness), validate the result with `verify::verify_encoded`
/// **unconditionally**: only the driver has the off-by-default switch, so a caller pays the
/// validator's cost (+13 % to +20 % of a cold 4-thread build at the time of writing).
/// `assemble_program_with_options_witness` is the unvalidated form.
pub fn assemble_program_with_options(
    prog: &PhysMachProgram,
    ctx: EncodeCtx,
    target: Target,
    codes: Vec<FuncCode>,
    options: AssemblyOptions<'_>,
) -> Result<CompiledProgram, CompileError> {
    // Functions taken from a code cache carry no witness (and the program carries only their
    // headers): the output is validated only when every function was encoded in this build.
    let fresh = unverified_functions(&codes) == 0;
    match assemble_inner(prog, ctx, target, codes, options) {
        Ok((out, w)) => {
            if fresh {
                match super::verify::verify_encoded(prog, &out, &w) {
                    Ok(_) => Ok(out),
                    Err(e) => Err(e),
                }
            } else {
                Ok(out)
            }
        }
        Err(e) => Err(e),
    }
}

/// `assemble_program_with_options` without validation, returning the encoding witness: a
/// driver validates with `verify::prepare_function` (per function, in parallel) and
/// `verify::verify_prepared` when `unverified_functions` was zero.
pub fn assemble_program_with_options_witness(
    prog: &PhysMachProgram,
    ctx: EncodeCtx,
    target: Target,
    codes: Vec<FuncCode>,
    options: AssemblyOptions<'_>,
) -> Result<(CompiledProgram, super::EncodeWitness), CompileError> {
    assemble_inner(prog, ctx, target, codes, options)
}

fn assemble_inner(
    prog: &PhysMachProgram,
    ctx: EncodeCtx,
    target: Target,
    mut codes: Vec<FuncCode>,
    options: AssemblyOptions<'_>,
) -> Result<(CompiledProgram, super::EncodeWitness), CompileError> {
    if codes.len() != prog.functions.len() {
        return Err(enc_err("one encoded body per function expected"));
    }
    ctx.prims.patch(target, &mut codes)?;
    let xentries = needed_entries(prog, &ctx, target, &codes, &options)?;
    match target {
        Target::LinuxX86_64 => x86_64::assemble_code_witness(
            prog,
            codes,
            ctx.prims,
            options.emit_cabi_wrappers,
            xentries.as_deref(),
        ),
        Target::LinuxAArch64 | Target::MacOSAArch64 => aarch64::assemble_code_witness(
            prog,
            target,
            codes,
            ctx.prims,
            options.emit_cabi_wrappers,
            xentries.as_deref(),
        ),
    }
}

/// Encoded functions without a witness (taken from a code cache): when non-zero,
/// `assemble_program_with_options` does not validate the output (V1.7b closes this).
pub fn unverified_functions(codes: &[FuncCode]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < codes.len() {
        if codes[i].steps.is_empty() {
            n += 1;
        }
        i += 1;
    }
    n
}

/// The x-entries to keep (all eligible ones without module reflection).
fn needed_entries(
    prog: &PhysMachProgram,
    ctx: &EncodeCtx,
    target: Target,
    codes: &[FuncCode],
    options: &AssemblyOptions<'_>,
) -> Result<Option<Vec<bool>>, CompileError> {
    if let Some(reflection) = options.reflection {
        let mut needed: Vec<_> = ctx.exports.iter().map(|&id| id != u32::MAX).collect();
        for id in &prog.on_load {
            let slot = needed
                .get_mut(id.0 as usize)
                .ok_or_else(|| enc_err("on_load function without x-entry"))?;
            *slot = true;
        }
        retain_referenced_entries(target, codes, &mut needed)?;
        // Static fun literals are external MFA references, covered by exports. Local fun
        // identities from FunT must also survive when the optimizer removes a MakeFun.
        crate::module_reflection::retain_fun_entries(prog, reflection, &mut needed);
        Ok(Some(needed))
    } else {
        Ok(None)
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
