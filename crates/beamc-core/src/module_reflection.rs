//! Metadata shared by the sequential core and parallel driver pipelines.

use alloc::string::String;
use alloc::vec::Vec;
use core::mem::{offset_of, take};

use crate::abi::SYM_EXPORT_TABLE;
use crate::abi_names::tables::{ModuleReflectionEntry, TableHeader, CODE_EXPORT_REFLECTION};
use crate::beam::BeamModule;
use crate::beam_md5::module_digest;
use crate::encode::CompiledProgram;
use crate::CompileError;

pub struct ModuleReflection {
    name: String,
    attributes: Vec<u8>,
    compile: Vec<u8>,
    md5: [u8; 16],
}

impl ModuleReflection {
    /// Preserve the original metadata before the lifted program discards BEAM chunks.
    pub fn from_module(module: &mut BeamModule, original: &[u8]) -> Self {
        Self {
            name: module.name.clone(),
            attributes: take(&mut module.attr_chunk),
            compile: take(&mut module.cinf_chunk),
            // Some compiler-only fixtures omit the BEAM import or export chunk.
            md5: module_digest(original).unwrap_or_default(),
        }
    }
}

/// Add the data to .rodata and link it via a displacement in the export header.
pub fn attach(
    program: &mut CompiledProgram,
    mut modules: Vec<ModuleReflection>,
) -> Result<(), CompileError> {
    let error = |msg: &str| CompileError::new("module reflection", msg.into());
    let table = program
        .symbols
        .iter()
        .find(|symbol| symbol.name == SYM_EXPORT_TABLE)
        .ok_or_else(|| error("missing export table"))?;
    let export_offset = table.offset as usize;
    let marker = export_offset + offset_of!(TableHeader, extra);

    modules.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    let len32 = |len| u32::try_from(len).map_err(|_| error("reflection table is too large"));

    let aligned = (program.rodata.len() + 7) & !7;
    program.rodata.resize(aligned, 0);
    let displacement = len32(program.rodata.len() - export_offset)?;
    if displacement & CODE_EXPORT_REFLECTION != 0 {
        return Err(error("reflection table is out of range"));
    }
    let mut entries = Vec::with_capacity(modules.len());
    let mut blob_offset = 0;
    for (atom, name) in program.atom_table.iter().enumerate() {
        if let Ok(index) = modules.binary_search_by(|module| module.name.cmp(name)) {
            let module = &modules[index];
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
        extra: len32(blob_offset)?,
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
