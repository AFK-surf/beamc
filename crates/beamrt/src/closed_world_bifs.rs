//! BIF boundaries for features that require a BEAM loader or interpreter.

use crate::atom::atom;
use crate::bif::{BifResult, Exc};
use crate::heap::make_tuple;
use crate::{process::Process, Eterm};

pub(crate) fn debugger_supported(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::FALSE)
}

// OTP's debugger BIFs raise undef when ERTS starts with debugger support disabled.
pub(crate) fn debugger_disabled(_: &mut Process, _: &[Eterm]) -> BifResult {
    Err(Exc::error(atom("undef")))
}

// No process can have a reference to old code in a statically linked program.
pub(crate) fn no_old_code(_: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[0].is_atom() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::FALSE)
}

pub(crate) fn badarg(_: &mut Process, _: &[Eterm]) -> BifResult {
    Err(Exc::badarg())
}

pub(crate) fn notsup(_: &mut Process, _: &[Eterm]) -> BifResult {
    Err(Exc::error(atom("notsup")))
}

pub(crate) fn prepare_loading(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[0].is_atom() || !args[1].is_binary() {
        return Err(Exc::badarg());
    }
    if crate::on_load::enabled() {
        if let Some(bytes) = crate::binary::as_bytes(args[1]) {
            if let Some(prepared) = crate::on_load::prepare(p, args[0], bytes) {
                return Ok(prepared);
            }
        }
    }
    Ok(make_tuple(
        p,
        &[Eterm::ERROR, atom("dynamic_code_loading_disabled")],
    ))
}

pub(crate) fn finish_loading(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0].is_nil() {
        Ok(Eterm::OK)
    } else if args[0].is_cons() && args[0].tail().is_nil() {
        crate::on_load::queue(p, args[0].head())
    } else {
        Err(Exc::badarg())
    }
}
