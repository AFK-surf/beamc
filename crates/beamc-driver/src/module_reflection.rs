use beamc_core::beam::{self, BeamProgram};
use beamc_core::module_reflection::ModuleReflection;
use beamc_core::CompileError;

/// Preserve the validated ETF payloads and hash the original object before lifting.
pub(crate) fn decode(raw: &[&[u8]]) -> Result<(BeamProgram, Vec<ModuleReflection>), CompileError> {
    let decoded = crate::pipeline::par_map(raw, |_, raw| {
        let bytes = crate::beam_bytes(raw)?;
        let mut module = beam::decode_module(&bytes)?;
        let reflection = ModuleReflection::from_module(&mut module, &bytes);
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
