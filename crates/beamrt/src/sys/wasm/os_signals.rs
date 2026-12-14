//! `os:set_signal/2` where no OS signal is ever delivered. A disposition changes what
//! happens when the OS delivers the signal, and here it never does: every valid call has
//! done all it can, and returns `ok` as OTP does. Invalid arguments raise `badarg`, as in
//! OTP 29 (`os_set_signal_2`, `erts/emulator/beam/erl_bif_os.c`).

use crate::bif::{BifResult, Exc};
use crate::process::Process;
use crate::term::Eterm;

pub fn set_signal(_: &mut Process, args: &[Eterm]) -> BifResult {
    let disposition = [crate::atom!("ignore"), crate::atom!("default"), crate::atom!("handle")];
    if !disposition.contains(&args[1]) {
        return Err(Exc::badarg());
    }
    let known = crate::atom::name(args[0].atom_id())
        .filter(|_| args[0].is_atom())
        .is_some_and(|name| crate::os_signal_names::OTP_SIGNALS.contains(&name));
    if !known {
        return Err(Exc::badarg());
    }
    Ok(Eterm::OK)
}
