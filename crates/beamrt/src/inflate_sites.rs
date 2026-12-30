//! The runtime's zlib decoders of the object's compressed tables, for the differential test against
//! the extracted core decoder (`beamc-driver/tests/inflate_differential_tests.rs`, TCB-RT-INFLATE).
//! Not used by the runtime.

/// What each decoding site answers on `input`: `Some(bytes)` when it accepts it. `len` is the
/// uncompressed length the table's record declares; every site but the literal stream's requires
/// it exactly.
pub fn decode_all(input: &[u8], len: usize) -> [(&'static str, Option<Vec<u8>>); 4] {
    let mut buf = vec![0u8; len + 1];
    let pcln = crate::pcln::inflate(input, &mut buf).filter(|&n| n == len).map(|n| {
        buf.truncate(n);
        buf
    });
    [
        ("lazy_blocks", crate::lazy_blocks::inflate_zlib(input, len)),
        ("pcln", pcln),
        ("reflection", crate::program::inflate_reflection_for_test(input, len)),
        ("literals", crate::program::inflate_literals_for_test(input)),
    ]
}
