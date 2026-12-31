//! Seeded schedules (`beamrt_wasm_set_schedule_seed`).
//!
//! By default a process runs until it waits or spends its reductions, and the ready queues are
//! first in, first out, so two adjacent runtime calls (an ETS lookup and the insert that depends
//! on it) are never separated. With a seed, a generator decides
//!
//! - which ready process of the chosen priority runs next,
//! - how many reductions its slice gets, and
//! - whether it is switched out right before a builtin, NIF or dynamic call or a send.
//!
//! A process affects others and observes them through such calls and `receive`, whose loop is a
//! reduction check. The choices depend only on the seed and on what the program does, so the same
//! seed and the same host inputs repeat a run.

use crate::process::{Process, Y_YIELD};
use beamc_core::abi::CONTEXT_REDS;
use core::cell::Cell;

#[derive(Clone, Copy)]
struct Generator {
    state: u64,
    /// A process is switched out before one call in `2^preempt_shift`.
    preempt_shift: u32,
}

/// Seeds differ in how often they switch: a bug may need a switch at a certain call, or a long
/// run without one.
const PREEMPT_SHIFTS: u64 = 6;

thread_local! {
    static GENERATOR: Cell<Option<Generator>> = const { Cell::new(None) };
}

impl Generator {
    /// SplitMix64: every seed gives a full-period sequence, consecutive seeds unrelated ones.
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

pub(super) fn set_seed(seed: u64) {
    GENERATOR.set((seed != 0).then(|| {
        let mut generator = Generator { state: seed, preempt_shift: 0 };
        generator.preempt_shift = 1 + (generator.next() % PREEMPT_SHIFTS) as u32;
        generator
    }));
}

fn draw() -> Option<(u64, Generator)> {
    let mut generator = GENERATOR.get()?;
    let value = generator.next();
    GENERATOR.set(Some(generator));
    Some((value, generator))
}

/// An index below `n`; 0 without a seed.
pub(crate) fn choose(n: usize) -> usize {
    if n < 2 {
        return 0;
    }
    draw().map_or(0, |(value, _)| (value % n as u64) as usize)
}

/// The reductions of the next slice, at most `limit`: a power of two, so that short slices are as
/// likely as long ones.
pub(crate) fn slice_limit(limit: i64) -> i64 {
    draw().map_or(limit, |(value, _)| {
        limit.min(1 << (value % (u64::from(CONTEXT_REDS.ilog2()) + 2)))
    })
}

/// Whether to switch `p` out before the call it is about to make. The caller suspends it and
/// makes the call when it resumes.
pub(crate) fn preempt(p: &mut Process) -> bool {
    let taken = draw().is_some_and(|(value, generator)| value >> (64 - generator.preempt_shift) == 0);
    if taken {
        p.yield_reason = Y_YIELD;
    }
    taken
}
