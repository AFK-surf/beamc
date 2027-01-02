//! Conversion between the scheduler's turn and measured kernel work.
use beamc_core::abi::CONTEXT_REDS;

// Size one full turn to the scheduler monitor period (one millisecond).
// Round work up so that even a partial unit is eventually paid for.
const NS_PER_RED: u64 = 1_000_000 / CONTEXT_REDS as u64;

#[inline]
pub(crate) const fn reds_for_ns(ns: u64) -> i64 {
    ns.div_ceil(NS_PER_RED) as i64
}

const _: () = assert!(reds_for_ns(1_000_000) == CONTEXT_REDS);
