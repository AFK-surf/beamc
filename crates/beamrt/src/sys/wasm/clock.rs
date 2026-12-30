#[cfg(not(target_os = "wasi"))]
use std::time::Duration;

#[cfg(target_os = "wasi")]
pub(crate) use std::time::Instant;

#[cfg(not(target_os = "wasi"))]
#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "monotonic_ms"]
    fn host_monotonic_ms() -> u64;
    #[link_name = "system_time_ms"]
    fn host_system_time_ms() -> i64;
}

#[cfg(not(target_os = "wasi"))]
#[derive(Clone, Copy, Debug)]
pub struct Instant(u64);

#[cfg(not(target_os = "wasi"))]
impl Instant {
    pub fn now() -> Self {
        Self(monotonic_ms())
    }

    pub fn elapsed(self) -> Duration {
        Self::now().duration_since(self)
    }

    pub fn duration_since(self, start: Self) -> Duration {
        Duration::from_millis(self.0.saturating_sub(start.0))
    }
}

#[cfg(target_os = "wasi")]
pub(crate) fn monotonic_ns() -> u128 {
    static EPOCH: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    EPOCH.get_or_init(Instant::now).elapsed().as_nanos()
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn monotonic_ns() -> u128 {
    u128::from(monotonic_ms()) * 1_000_000
}

#[cfg(target_os = "wasi")]
pub(crate) fn monotonic_ms() -> u64 {
    (monotonic_ns() / 1_000_000) as u64
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn monotonic_ms() -> u64 {
    // The host supplies a monotonic sample in milliseconds.
    unsafe { host_monotonic_ms() }
}

#[cfg(target_os = "wasi")]
pub(crate) fn system_time_ns() -> i128 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos() as i128)
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn system_time_ns() -> i128 {
    // The host supplies a signed Unix timestamp in milliseconds.
    i128::from(unsafe { host_system_time_ms() }) * 1_000_000
}

pub(crate) fn process_cpu_ms() -> i64 {
    // Neither target exposes a process CPU clock.
    0
}

pub(crate) fn thread_cpu_ns() -> u64 {
    // Nor one for its thread: that one is taken to have had all the time there was.
    monotonic_ns() as u64
}
