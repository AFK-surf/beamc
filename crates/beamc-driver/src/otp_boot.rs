use std::collections::HashMap;
use std::mem::{offset_of, size_of};

use beamc_core::abi;
use beamc_core::abi_names::tables::{
    OnLoadEntry, TableHeader, ON_LOAD_DIGEST_LEN, ON_LOAD_OTP_BOOT_TABLE,
};
use beamc_core::beam::BeamProgram;
use beamc_core::encode::CompiledProgram;
use beamc_core::CompileError;

use crate::cas::Sha256;

pub(crate) type SourceDigests = HashMap<String, [u8; ON_LOAD_DIGEST_LEN]>;

pub(crate) fn source_digests(
    beam: &BeamProgram,
    raw: &[&[u8]],
) -> Result<SourceDigests, CompileError> {
    beam.modules
        .iter()
        .zip(raw)
        .filter(|(module, _)| module.on_load.is_some())
        .map(|(module, bytes)| {
            let bytes = crate::beam_bytes(bytes)?;
            Ok((module.name.clone(), Sha256::digest(&bytes)))
        })
        .collect()
}

/// Bind each boot callback to the original input bytes.
pub(crate) fn attach_source_digests(
    program: &mut CompiledProgram,
    digests: &SourceDigests,
) -> Result<(), CompileError> {
    let error = |reason| CompileError::new("otp boot", reason);
    let table = program
        .symbols
        .iter_mut()
        .find(|symbol| symbol.name == abi::SYM_ON_LOAD_TABLE)
        .ok_or_else(|| error("missing on-load table".into()))?;
    let start = table.offset as usize;
    let end = start + table.size as usize;
    let mut data = program.rodata[start..end].to_vec();
    let marker = offset_of!(TableHeader, extra);
    data[marker..marker + size_of::<u32>()].copy_from_slice(&ON_LOAD_OTP_BOOT_TABLE.to_le_bytes());
    let atom_offset = offset_of!(OnLoadEntry, mod_atom);
    let (rows, _) = program.rodata[start + size_of::<TableHeader>()..end]
        .as_chunks::<{ size_of::<OnLoadEntry>() }>();
    for row in rows {
        let atom = u32::from_le_bytes(
            row[atom_offset..atom_offset + size_of::<u32>()]
                .try_into()
                .unwrap(),
        );
        let module = &program.atom_table[atom as usize];
        let digest = digests
            .get(module)
            .ok_or_else(|| error(format!("missing on-load source for {module}")))?;
        data.extend_from_slice(digest);
    }

    crate::align_vec(&mut program.rodata, 8, 0);
    table.offset = program.rodata.len() as u32;
    table.size = data.len() as u32;
    program.rodata.extend_from_slice(&data);
    Ok(())
}
