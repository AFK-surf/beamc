//! BIFs that must keep their ABI slots when the native network drivers are absent.

pub(crate) mod prim_inet {
    use crate::bif::BifResult;
    use crate::process::Process;
    use crate::term::Eterm;

    pub(crate) fn bif_send2(p: &mut Process, _: &[Eterm]) -> BifResult {
        Ok(crate::heap::make_tuple(
            p,
            &[crate::atom!("error"), crate::atom!("enotsup")],
        ))
    }

    pub(crate) use bif_send2 as bif_send3;
}
