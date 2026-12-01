use std::collections::HashMap;
use std::mem::offset_of;

use beamc_core::abi::SYM_EXPORT_TABLE;
use beamc_core::abi_names::tables::{ModuleReflectionEntry, TableHeader, CODE_EXPORT_REFLECTION};
use beamc_core::beam::{self, BeamProgram};
use beamc_core::beam_md5::module_digest;
use beamc_core::encode::CompiledProgram;
use beamc_core::CompileError;

pub(crate) struct ModuleReflection {
    name: String,
    attributes: Vec<u8>,
    compile: Vec<u8>,
    md5: [u8; 16],
}

/// Preserve the validated ETF payloads and hash the original object before lifting.
pub(crate) fn decode(raw: &[&[u8]]) -> Result<(BeamProgram, Vec<ModuleReflection>), CompileError> {
    let decoded = crate::pipeline::par_map(raw, |_, raw| {
        let bytes = crate::beam_bytes(raw)?;
        let mut module = beam::decode_module(&bytes)?;
        let reflection = ModuleReflection {
            name: module.name.clone(),
            attributes: std::mem::take(&mut module.attr_chunk),
            compile: std::mem::take(&mut module.cinf_chunk),
            // Some compiler-only fixtures omit the BEAM import or export chunk.
            md5: module_digest(&bytes).unwrap_or_default(),
        };
        Ok((module, reflection))
    });
    let (mut modules, mut reflection) = (
        Vec::with_capacity(decoded.len()),
        Vec::with_capacity(decoded.len()),
    );
    for result in decoded {
        let (module, data) = result?;
        modules.push(module);
        reflection.push(data);
    }
    Ok((BeamProgram { modules }, reflection))
}

/// Add the data to .rodata and link it via a displacement in the export header.
pub(crate) fn attach(
    program: &mut CompiledProgram,
    modules: Vec<ModuleReflection>,
) -> Result<(), CompileError> {
    let error = |msg: &str| CompileError::new("module reflection", msg.into());
    let table = program
        .symbols
        .iter()
        .find(|symbol| symbol.name == SYM_EXPORT_TABLE)
        .ok_or_else(|| error("missing export table"))?;
    let export_offset = table.offset as usize;
    let marker = export_offset + offset_of!(TableHeader, extra);

    let by_name: HashMap<_, _> = modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let blob_len: usize = modules
        .iter()
        .map(|module| module.attributes.len() + module.compile.len())
        .sum();
    let len32 = |len| u32::try_from(len).map_err(|_| error("reflection table is too large"));

    crate::align_vec(&mut program.rodata, 8, 0);
    let displacement = len32(program.rodata.len() - export_offset)?;
    if displacement & CODE_EXPORT_REFLECTION != 0 {
        return Err(error("reflection table is out of range"));
    }
    let mut entries = Vec::with_capacity(modules.len());
    let mut blob_offset = 0;
    for (atom, name) in program.atom_table.iter().enumerate() {
        if let Some(module) = by_name.get(name.as_str()) {
            let entry = ModuleReflectionEntry {
                mod_atom: atom as u32,
                offset: len32(blob_offset)?,
                attributes_len: len32(module.attributes.len())?,
                compile_len: len32(module.compile.len())?,
                md5: module.md5,
            };
            entries.push((entry, module));
            blob_offset += module.attributes.len() + module.compile.len();
        }
    }
    program.rodata[marker..marker + 4]
        .copy_from_slice(&(CODE_EXPORT_REFLECTION | displacement).to_le_bytes());
    TableHeader {
        count: len32(entries.len())?,
        extra: len32(blob_len)?,
    }
    .write_to(&mut program.rodata);
    for (entry, _) in &entries {
        entry.write_to(&mut program.rodata);
    }
    for (_, module) in entries {
        program.rodata.extend_from_slice(&module.attributes);
        program.rodata.extend_from_slice(&module.compile);
    }
    Ok(())
}
