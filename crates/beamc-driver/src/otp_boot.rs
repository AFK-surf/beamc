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

/// The certified build with the OTP boot entry: its on_load table is empty (core refuses a
/// module with an on_load hook, `certified_no_on_load`), so only the table header's `extra` is set
/// to `ON_LOAD_OTP_BOOT_TABLE`, in place: the runtime reads it as the OTP boot lifecycle
/// (`beamrt::program`, `otp_boot`). No byte is appended and no symbol moves, so the image
/// `Image.ofProgram` reads is unchanged but for that word (scoreboard ASSUMED_DRIVER
/// `META-DRIVER-OTP-BOOT-MARK`).
pub(crate) fn mark_otp_boot_empty(program: &mut CompiledProgram) -> Result<(), CompileError> {
    let error = |reason| CompileError::new("otp boot", reason);
    let table = program
        .symbols
        .iter()
        .find(|symbol| symbol.name == abi::SYM_ON_LOAD_TABLE)
        .ok_or_else(|| error("missing on-load table".into()))?;
    let start = table.offset as usize;
    if table.size as usize != size_of::<TableHeader>() {
        return Err(error("the certified on-load table is not empty".into()));
    }
    // `Image.ofProgram` reads `.rodata` only inside the export table's range (`exportRows`,
    // `localFunRows`): the marked word must lie outside it (fail closed).
    let exports = program
        .symbols
        .iter()
        .find(|symbol| symbol.name == abi::SYM_EXPORT_TABLE)
        .ok_or_else(|| error("missing export table".into()))?;
    let (lo, hi) = (exports.offset as usize, exports.offset as usize + exports.size as usize);
    if start < hi && lo < start + size_of::<TableHeader>() {
        return Err(error("the on-load table overlaps the export table".into()));
    }
    let marker = start + offset_of!(TableHeader, extra);
    program.rodata[marker..marker + size_of::<u32>()]
        .copy_from_slice(&ON_LOAD_OTP_BOOT_TABLE.to_le_bytes());
    Ok(())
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
