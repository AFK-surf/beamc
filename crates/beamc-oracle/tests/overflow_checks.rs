//! The compiler checks its arithmetic in every build, `--release` included (`[profile.release]`), as
//! the Lean functions extracted from `beamc-core` do. A debug build always does; CI's `wasm` job runs
//! this test in release.
//!
//! It is here and not in `beamc-core`: rustc generates a small, `#[inline]` or generic function of
//! `beamc-core` again in the crate that calls it, with that crate's setting. `decode` is such a
//! function, so with checks in `beamc-core` alone this test fails.

use beamc_core::abi_names::tables::CompactStackMapDescriptor;

#[test]
#[should_panic(expected = "attempt to multiply with overflow")]
fn an_overflow_in_beamc_core_panics_in_its_caller_too() {
    // 126 frame units (the largest that is not the escape) of 65535 bytes do not fit the `u16` size.
    let descriptor = CompactStackMapDescriptor { bits: std::hint::black_box(126 << 25) };
    std::hint::black_box(descriptor.decode(std::hint::black_box(u16::MAX)));
}
