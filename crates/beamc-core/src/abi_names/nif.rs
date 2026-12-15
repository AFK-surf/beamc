//! Compiled-code access to the runtime's loaded-module bitmap.

/// Atoms the runtime's table holds (`beamrt::atom::MAX_ATOMS` is this one).
pub const MAX_ATOMS: u32 = 1 << 20;

/// Words of the loaded-module bitmap (`beamrt::nif::NIF_MODULES`): one bit per atom.
pub const NIF_MODULE_WORDS: u32 = MAX_ATOMS / u64::BITS;

/// Offset of the bitmap pointer after the five fixed extension words.
pub const NIF_MODULES_PTR: i32 = crate::abi::CTX_SIZE_BYTES as i32 + 5 * 8;

/// The word offset and bit holding a module atom id in the bitmap.
pub const fn module_bit(atom: u32) -> (u32, u32) {
    (atom / u64::BITS, atom % u64::BITS)
}
