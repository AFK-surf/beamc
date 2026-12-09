use crate::bif::BifResult;
use crate::process::Process;
use crate::term::Eterm;

pub fn set_signal(p: &mut Process, _args: &[Eterm]) -> BifResult {
    Ok(crate::heap::make_tuple(
        p,
        &[crate::atom!("error"), crate::atom!("enotsup")],
    ))
}
