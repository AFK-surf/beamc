use beamc_core::beam::{self, BeamModule, BeamProgram};
use beamc_core::module_reflection::ModuleReflection;
use beamc_core::CompileError;

/// Lightweight BEAM module-name reader (alignment checks, the Wasm `crypto` rule): scans IFF chunk
/// headers for `AtU8`/`Atom` and decodes only atom 1 (the module name) instead of re-decoding the
/// entire module.
pub(crate) fn read_beam_module_name(bytes: &[u8]) -> Option<String> {
    let chunks = scan_chunks(bytes)?;
    atom_table(&chunks, Some(1))?.into_iter().next()
}

/// An `ImpT` entry resolved to `(module, function, arity)` names.
pub(crate) type ImportName = (String, String, u32);

/// Lightweight import reader (the Wasm `crypto` diagnostic): the module's name and its
/// `ImpT` entries resolved through the atom table, without decoding code.
pub(crate) fn read_beam_imports(bytes: &[u8]) -> Option<(String, Vec<ImportName>)> {
    let chunks = scan_chunks(bytes)?;
    let atoms = atom_table(&chunks, None)?;
    let imports = chunks.imports?;
    let count = u32::from_be_bytes(imports.get(..4)?.try_into().ok()?) as usize;
    let entries = imports.get(4..)?;
    if entries.len() / 12 < count {
        return None;
    }
    // Atom indices are 1-based.
    let atom = |i: u32| atoms.get((i as usize).checked_sub(1)?).cloned();
    let resolved = entries
        .as_chunks::<12>()
        .0
        .iter()
        .take(count)
        .map(|entry| {
            let word = |at: usize| u32::from_be_bytes(entry[at..at + 4].try_into().unwrap());
            Some((atom(word(0))?, atom(word(4))?, word(8)))
        })
        .collect::<Option<Vec<_>>>()?;
    Some((atoms.first()?.clone(), resolved))
}

struct Chunks<'a> {
    atu8: Option<&'a [u8]>,
    atom: Option<&'a [u8]>,
    imports: Option<&'a [u8]>,
}

fn scan_chunks(bytes: &[u8]) -> Option<Chunks<'_>> {
    if bytes.len() < 12 || &bytes[..4] != b"FOR1" || &bytes[8..12] != b"BEAM" {
        return None;
    }
    let form_size = u32::from_be_bytes(bytes[4..8].try_into().ok()?) as usize;
    let end = (8usize.checked_add(form_size)?).min(bytes.len());
    let mut pos = 12usize;
    let mut chunks = Chunks {
        atu8: None,
        atom: None,
        imports: None,
    };
    while pos + 8 <= end {
        let tag = &bytes[pos..pos + 4];
        let len = u32::from_be_bytes(bytes[pos + 4..pos + 8].try_into().ok()?) as usize;
        let data_start = pos + 8;
        let data_end = data_start.checked_add(len)?;
        if data_end > end {
            return None;
        }
        let data = &bytes[data_start..data_end];
        if tag == b"AtU8" && chunks.atu8.is_none() {
            chunks.atu8 = Some(data);
        } else if tag == b"Atom" && chunks.atom.is_none() {
            chunks.atom = Some(data);
        } else if tag == b"ImpT" && chunks.imports.is_none() {
            chunks.imports = Some(data);
        }
        pos = data_end.next_multiple_of(4);
    }
    Some(chunks)
}

/// Decodes the first `limit` atoms (all without a limit) of `AtU8`, or of a Latin-1 `Atom`.
fn atom_table(chunks: &Chunks<'_>, limit: Option<usize>) -> Option<Vec<String>> {
    let (data, utf8) = match (chunks.atu8, chunks.atom) {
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
    let count = (raw_count.unsigned_abs() as usize).min(limit.unwrap_or(usize::MAX));
    let mut rest = &data[4..];
    let mut atoms = Vec::with_capacity(count.min(rest.len()));
    for _ in 0..count {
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
        let name_end = name_start.checked_add(len)?;
        let name_bytes = rest.get(name_start..name_end)?;
        atoms.push(if utf8 {
            String::from_utf8(name_bytes.to_vec()).ok()?
        } else {
            name_bytes.iter().map(|&b| char::from(b)).collect()
        });
        rest = &rest[name_end..];
    }
    Some(atoms)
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
    decode_with_reflection(raw, func_masks, predecoded, ModuleReflection::from_module)
}

pub(crate) fn decode_with_reflection<R: Send>(
    raw: &[&[u8]],
    func_masks: Option<&[Option<Vec<bool>>]>,
    predecoded: Option<Vec<BeamModule>>,
    reflect: impl Fn(&mut BeamModule, &[u8]) -> R + Sync,
) -> Result<(BeamProgram, Vec<R>, usize), CompileError> {
    if let Some(pre) = predecoded {
        if pre.len() == raw.len() {
            struct PredecodedSlot<R> {
                idx: usize,
                module: Option<BeamModule>,
                reflection: Option<R>,
                pruned: usize,
                err: Option<CompileError>,
            }
            let mut work: Vec<PredecodedSlot<R>> = pre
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
                    let reflection = reflect(&mut module, &bytes);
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
        let reflection = reflect(&mut module, &bytes);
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

#[cfg(test)]
mod tests {
    use super::*;

    fn build_minimal_beam(atom_tag: &[u8; 4], atom_payload: &[u8]) -> Vec<u8> {
        let mut body = Vec::new();
        body.extend_from_slice(b"BEAM");
        let push_chunk = |out: &mut Vec<u8>, tag: &[u8; 4], data: &[u8]| {
            out.extend_from_slice(tag);
            out.extend_from_slice(&(data.len() as u32).to_be_bytes());
            out.extend_from_slice(data);
            while !out.len().is_multiple_of(4) {
                out.push(0);
            }
        };
        push_chunk(&mut body, atom_tag, atom_payload);
        // Minimal valid Code chunk (sub_size=16, version=0, max_op=3, labels=1, funcs=0, int_code_end=3)
        let mut code = Vec::new();
        code.extend_from_slice(&16u32.to_be_bytes());
        code.extend_from_slice(&0u32.to_be_bytes());
        code.extend_from_slice(&3u32.to_be_bytes());
        code.extend_from_slice(&1u32.to_be_bytes());
        code.extend_from_slice(&0u32.to_be_bytes());
        code.push(3); // OP_INT_CODE_END
        push_chunk(&mut body, b"Code", &code);
        push_chunk(&mut body, b"StrT", &[]);
        push_chunk(&mut body, b"ImpT", &0u32.to_be_bytes());
        push_chunk(&mut body, b"ExpT", &0u32.to_be_bytes());

        let mut out = Vec::with_capacity(8 + body.len());
        out.extend_from_slice(b"FOR1");
        out.extend_from_slice(&(body.len() as u32).to_be_bytes());
        out.extend_from_slice(&body);
        out
    }

    #[test]
    fn read_beam_module_name_matches_decode_module() {
        // 1. Standard AtU8 (positive count, 1-byte length)
        let mut atu8_std = Vec::new();
        atu8_std.extend_from_slice(&1i32.to_be_bytes());
        atu8_std.push(7);
        atu8_std.extend_from_slice(b"mod_std");
        let beam_std = build_minimal_beam(b"AtU8", &atu8_std);
        assert_eq!(
            read_beam_module_name(&beam_std),
            Some(beam::decode_module(&beam_std).expect("decode std AtU8").name)
        );

        // 2. Compact AtU8 (OTP 28+ negative count, 1-byte u-tag length <= 15)
        let mut atu8_c1 = Vec::new();
        atu8_c1.extend_from_slice(&(-1i32).to_be_bytes());
        atu8_c1.push(6u8 << 4);
        atu8_c1.extend_from_slice(b"mod_c1");
        let beam_c1 = build_minimal_beam(b"AtU8", &atu8_c1);
        assert_eq!(
            read_beam_module_name(&beam_c1),
            Some(beam::decode_module(&beam_c1).expect("decode compact-1 AtU8").name)
        );

        // 3. Compact AtU8 (OTP 28+ negative count, 2-byte u-tag length > 15)
        let long_name = "module_with_compact_two_byte_len";
        let n = long_name.len();
        let mut atu8_c2 = Vec::new();
        atu8_c2.extend_from_slice(&(-1i32).to_be_bytes());
        atu8_c2.push((((n >> 8) as u8) << 5) | 0x08);
        atu8_c2.push((n & 0xff) as u8);
        atu8_c2.extend_from_slice(long_name.as_bytes());
        let beam_c2 = build_minimal_beam(b"AtU8", &atu8_c2);
        assert_eq!(
            read_beam_module_name(&beam_c2),
            Some(beam::decode_module(&beam_c2).expect("decode compact-2 AtU8").name)
        );

        // 4. Legacy Latin-1 Atom chunk (includes non-ASCII byte 0xE9 -> 'é')
        let mut atom_latin1 = Vec::new();
        atom_latin1.extend_from_slice(&1i32.to_be_bytes());
        atom_latin1.push(4);
        atom_latin1.extend_from_slice(&[b'c', b'a', b'f', 0xe9]);
        let beam_latin1 = build_minimal_beam(b"Atom", &atom_latin1);
        assert_eq!(
            read_beam_module_name(&beam_latin1),
            Some(beam::decode_module(&beam_latin1).expect("decode Atom").name)
        );
    }
}
