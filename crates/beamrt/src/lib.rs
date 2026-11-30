//! Soft real-time BEAM runtime (`beamrt`):
//! - Track 4 (opus-runtime): `term`, `process`, `gc`, `scheduler`, `mailbox`, `bif`, `port`
//! - Track 5 (opus-nif-dist-ets): `nif`, `ets`, `dist`
//!
//! ZERO bytecode interpreter, ZERO JIT.

pub mod dist;
pub mod ets;
pub mod nif;
pub mod process;
pub mod term;

#[no_mangle]
pub extern "C" fn beamrt_yield(_ctx: *mut process::ProcessCtx) {}
