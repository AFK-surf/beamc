use beamc_core::beam::{self, BeamProgram};
use beamc_core::module_reflection::ModuleReflection;
use beamc_core::CompileError;

/// Preserve the validated ETF payloads and hash the original object before lifting,
/// optionally pruning unreachable functions inside kept partial modules before extracting
/// [`ModuleReflection`] and lifting to SSA.
///
/// Returns `(program, reflection, actual_pruned_functions)`.
pub(crate) fn decode_with_func_masks(
    raw: &[&[u8]],
    func_masks: Option<&[Option<Vec<bool>>]>,
) -> Result<(BeamProgram, Vec<ModuleReflection>, usize), CompileError> {
    let decoded = crate::pipeline::par_map(raw, |idx, raw| {
        let bytes = crate::beam_bytes(raw)?;
        let mut module = beam::decode_module(&bytes)?;
        let pruned = if let Some(Some(mask)) = func_masks.and_then(|m| m.get(idx)) {
            crate::treeshake::prune_beam_module_functions(&mut module, mask)
        } else {
            0
        };
        let reflection = ModuleReflection::from_module(&mut module, &bytes);
        Ok((module, reflection, pruned))
    });
    let (mut modules, mut reflection) = (
        Vec::with_capacity(decoded.len()),
        Vec::with_capacity(decoded.len()),
    );
    let mut total_pruned = 0usize;
    for result in decoded {
        let (module, data, pruned) = result?;
        modules.push(module);
        reflection.push(data);
        total_pruned += pruned;
    }
    Ok((BeamProgram { modules }, reflection, total_pruned))
}
