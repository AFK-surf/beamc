//! Compiled-code access to the runtime's loaded-module bitmap.

/// Offset of the bitmap pointer after the five fixed extension words.
pub const NIF_MODULES_PTR: i32 = crate::abi::CTX_SIZE_BYTES as i32 + 5 * 8;

/// The word offset and bit holding a module atom id in the bitmap.
pub const fn module_bit(atom: u32) -> (u32, u32) {
    (atom / u64::BITS, atom % u64::BITS)
}
