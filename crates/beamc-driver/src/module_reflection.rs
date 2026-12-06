use beamc_core::beam::{self, BeamModule, BeamProgram};
use beamc_core::module_reflection::ModuleReflection;
use beamc_core::CompileError;

/// Lightweight BEAM module-name reader for `debug_assert_eq!` alignment checks: scans IFF chunk
/// headers for `AtU8`/`Atom` and decodes only atom 1 (the module name) instead of re-decoding the
/// entire module.
fn read_beam_module_name(bytes: &[u8]) -> Option<String> {
    if bytes.len() < 12 || &bytes[..4] != b"FOR1" || &bytes[8..12] != b"BEAM" {
        return None;
    }
    let form_size = u32::from_be_bytes(bytes[4..8].try_into().ok()?) as usize;
    let end = (8usize.checked_add(form_size)?).min(bytes.len());
    let mut pos = 12usize;
    let mut atu8: Option<&[u8]> = None;
    let mut atom: Option<&[u8]> = None;
    while pos + 8 <= end {
        let tag = &bytes[pos..pos + 4];
        let len = u32::from_be_bytes(bytes[pos + 4..pos + 8].try_into().ok()?) as usize;
        let data_start = pos + 8;
        let data_end = data_start.checked_add(len)?;
        if data_end > end {
            return None;
        }
        if tag == b"AtU8" && atu8.is_none() {
            atu8 = Some(&bytes[data_start..data_end]);
        } else if tag == b"Atom" && atom.is_none() {
            atom = Some(&bytes[data_start..data_end]);
        }
        pos = data_end.next_multiple_of(4);
    }
    let (data, utf8) = match (atu8, atom) {
        (Some(d), _) => (d, true),
        (None, Some(d)) => (d, false),
        (None, None) => return None,
    };
    if data.len() < 4 {
        return None;
    }
    let raw_count = i32::from_be_bytes(data[..4].try_into().ok()?);
    let compact = raw_count < 0;
    if (compact && !utf8) || raw_count == 0 {
        return None;
    }
    let rest = &data[4..];
    let (len, name_start): (usize, usize) = if compact {
        let b0 = *rest.first()?;
        if (b0 & 0x07) != 0 {
            return None;
        }
        if (b0 & 0x08) == 0 {
            ((b0 >> 4) as usize, 1)
        } else if (b0 & 0x10) == 0 {
            let b1 = *rest.get(1)?;
            ((((b0 & 0xe0) as usize) << 3) | (b1 as usize), 2)
        } else {
            return None;
        }
    } else {
        (*rest.first()? as usize, 1)
    };
    let name_bytes = rest.get(name_start..name_start.checked_add(len)?)?;
    if utf8 {
        String::from_utf8(name_bytes.to_vec()).ok()
    } else {
        Some(name_bytes.iter().map(|&b| char::from(b)).collect())
    }
}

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
                        read_beam_module_name(&bytes),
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
