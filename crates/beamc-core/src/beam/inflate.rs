//! Minimal pure-Rust `no_std` zlib (RFC 1950) + DEFLATE (RFC 1951) decoder for BEAM `LitT`.
//!
//! Only used for the legacy (OTP <= 27, or `+compressed_literals`) zlib-compressed `LitT`
//! chunk. Delegates the bounded RFC 1950/1951 decoding to [`crate::encode::verify::inflate`]
//! while preserving the original `LitT` contract: exact output length (`out.len() == expected_len`),
//! 32 KiB DEFLATE window (with header `CINFO <= 7` checked), trailing bytes after Adler-32
//! permitted, and `beam_inflate` [`CompileError`] on failure.

use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;

fn inflate_err(msg: &str) -> CompileError {
    CompileError::new("beam_inflate", String::from(msg))
}

/// Decompress a zlib stream whose decompressed size must be exactly `expected_len` bytes.
pub fn zlib_decompress(data: &[u8], expected_len: usize) -> Result<Vec<u8>, CompileError> {
    let (out, _consumed) =
        match crate::encode::verify::inflate::inflate_zlib_prefix(data, expected_len, false) {
            Some(decoded) => decoded,
            None => return Err(inflate_err("invalid or oversize zlib stream")),
        };
    if out.len() != expected_len {
        return Err(inflate_err("inflated size differs from declared size"));
    }
    Ok(out)
}
