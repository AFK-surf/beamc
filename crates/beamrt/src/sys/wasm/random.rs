//! Cryptographically secure random bytes: the reactor's `random_bytes` import
//! or WASI `random_get`.

/// The largest range passed to the host in one call, matching the Web Crypto
/// `getRandomValues` limit.
pub(crate) const CHUNK: usize = 65_536;

#[cfg(not(target_os = "wasi"))]
#[link(wasm_import_module = "beamrt_host")]
extern "C" {
    #[link_name = "random_bytes"]
    fn host_random_bytes(ptr: *mut u8, len: usize) -> i32;
}

#[cfg(target_os = "wasi")]
#[link(wasm_import_module = "wasi_snapshot_preview1")]
extern "C" {
    #[link_name = "random_get"]
    fn host_random_bytes(ptr: *mut u8, len: usize) -> i32;
}

/// Fills `out` in chunks of at most [`CHUNK`] bytes. Returns the first nonzero host status.
pub(crate) fn fill(out: &mut [u8]) -> Result<(), i32> {
    for chunk in out.chunks_mut(CHUNK) {
        // The chunk stays borrowed through the synchronous host call.
        let status = unsafe { host_random_bytes(chunk.as_mut_ptr(), chunk.len()) };
        if status != 0 {
            return Err(status);
        }
    }
    Ok(())
}
