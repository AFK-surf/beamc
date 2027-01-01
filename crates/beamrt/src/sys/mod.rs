//! Host primitives used by the runtime. Platform implementations live here so
//! runtime code can share policies such as heap sizing and timer scheduling.

#[cfg(not(target_arch = "wasm32"))]
mod unix;
#[cfg(target_arch = "wasm32")]
mod wasm;

#[cfg(not(target_arch = "wasm32"))]
pub use unix::nif;
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use unix::{clock, fd, memory, signal, thread, tty};
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) use unix::random;

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub(crate) use wasm::env;
#[cfg(target_arch = "wasm32")]
pub use wasm::nif;
#[cfg(target_arch = "wasm32")]
pub(crate) use wasm::{clock, errno, fd, memory, random, tty};

pub(crate) fn process_id() -> u32 {
    #[cfg(target_arch = "wasm32")]
    {
        // Use a single virtual process identity on hosts without OS processes.
        1
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::process::id()
    }
}
