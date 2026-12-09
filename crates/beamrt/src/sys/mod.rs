//! Host primitives used by the runtime. Platform implementations live here so
//! runtime code can share policies such as heap sizing and timer scheduling.

mod unix;

pub use unix::nif;
pub(crate) use unix::{clock, fd, memory, signal, thread, tty};
