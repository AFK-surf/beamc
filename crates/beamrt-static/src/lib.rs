//! `libbeamrt.a`: the runtime library (`crates/beamrt`) and its global allocator, which ends
//! the instance when an allocation fails (`fatal::FailStop`). The allocator lives here, not in
//! the library, so that Rust hosts linking the library keep their own, and the archive
//! programs link always has this one.

#[global_allocator]
static GLOBAL: runtime::fatal::FailStop = runtime::fatal::FailStop;
