use beamc_core::beam::{self, BeamModule, BeamProgram};
use beamc_core::module_reflection::ModuleReflection;
use beamc_core::CompileError;

/// Preserve the validated ETF payloads and hash the original object before lifting,
/// optionally pruning unreachable functions inside kept partial modules before extracting
/// [`ModuleReflection`] and lifting to SSA.
///
/// When `predecoded` is `Some(modules)` (matching `raw.len()`), the already-decoded
/// [`BeamModule`]s from tree-shaking are reused directly instead of decoding `.beam` files a
/// second time.
///
/// Returns `(program, reflection, actual_pruned_functions)`.
pub(crate) fn decode_with_func_masks(
    raw: &[&[u8]],
    func_masks: Option<&[Option<Vec<bool>>]>,
    predecoded: Option<Vec<BeamModule>>,
) -> Result<(BeamProgram, Vec<ModuleReflection>, usize), CompileError> {
    if let Some(pre) = predecoded {
        if pre.len() == raw.len() {
            struct PredecodedSlot {
                idx: usize,
                module: Option<BeamModule>,
                reflection: Option<ModuleReflection>,
                pruned: usize,
                err: Option<CompileError>,
            }
            let mut work: Vec<PredecodedSlot> = pre
                .into_iter()
                .enumerate()
                .map(|(idx, module)| PredecodedSlot {
                    idx,
                    module: Some(module),
                    reflection: None,
                    pruned: 0,
                    err: None,
                })
                .collect();
            crate::pipeline::par_for_each_chunk_mut(&mut work, |chunk| {
                for slot in chunk {
                    let bytes = match crate::beam_bytes(raw[slot.idx]) {
                        Ok(b) => b,
                        Err(e) => {
                            slot.err = Some(e);
                            continue;
                        }
                    };
                    let mut module = slot.module.take().expect("predecoded module slot populated");
                    debug_assert_eq!(
                        beam::decode_module(&bytes).ok().map(|m| m.name),
                        Some(module.name.clone()),
                        "predecoded module at index {} does not match raw BEAM bytes",
                        slot.idx
                    );
                    let pruned = if let Some(Some(mask)) = func_masks.and_then(|m| m.get(slot.idx))
                    {
                        crate::treeshake::prune_beam_module_functions(&mut module, mask)
                    } else {
                        0
                    };
                    let reflection = ModuleReflection::from_module(&mut module, &bytes);
                    slot.module = Some(module);
                    slot.reflection = Some(reflection);
                    slot.pruned = pruned;
                }
            });
            let (mut modules, mut reflection) = (
                Vec::with_capacity(work.len()),
                Vec::with_capacity(work.len()),
            );
            let mut total_pruned = 0usize;
            for slot in work {
                if let Some(e) = slot.err {
                    return Err(e);
                }
                modules.push(slot.module.expect("predecoded module slot preserved"));
                reflection.push(slot.reflection.expect("reflection populated"));
                total_pruned += slot.pruned;
            }
            return Ok((BeamProgram { modules }, reflection, total_pruned));
        }
    }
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
