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

// Prices for work outside compiled reduction checks. Count completed units, not
// capacity, the size of a borrowed binary or the size of a successful result.
// Short runs are included in the instruction's base cost. In particular they
// never have to look up the current process.
// Linux x86-64 paravirtual vCPU, 2027-01-02. For copy / GC / hash,
// warm medians were 6.4 / 6.6 / 2.9 ns per word. A shuffled 256 MiB
// working set, one cons per cache line, took 199.8 / 159.6 / 80.4 ns
// per word at p95. Billing the cold tail on every turn would starve
// processes with hot heaps. OTP-29.1.2 erts/emulator/beam/erl_gc.c,
// gc_cost, bills 10 live words or 100 resize words per reduction.
pub(crate) const HEAP_WORDS: usize = 16;
pub(crate) const COPY_WORDS: usize = 8;
pub(crate) const HASH_WORDS: usize = 16;
pub(crate) const GC_WORDS: usize = 8;
// Same setup, hot medians: a 64 KiB copy took 0.244 ns/byte,
// a 4,096,000-byte copy 0.208 ns/byte (0.306 with allocation).
// A no-hit byte scan at 1 MiB took 1.14 ns/byte.
pub(crate) const BYTES: usize = 1024;
pub(crate) const SCAN_BYTES: usize = 256;
pub(crate) const ELEMENTS: usize = 16;
pub(crate) const DICT_SLOTS: usize = 4;
pub(crate) const PROBES: usize = 16;
pub(crate) const REINDEX_ROWS: usize = 4;
pub(crate) const BAG_OBJECTS: usize = 2;
// BTreeSet does not expose node visits. Approximate one level for
// every three key bits and four comparisons per level. Structural
// comparisons additionally bill the words they visit. No TLS per key
// comparison, and no charge on a small tree.
const ORDERED_LEVELS: usize = 2;

#[inline]
pub(crate) fn ordered_search(size: usize) {
    let bits = usize::BITS - size.leading_zeros();
    count(bits as usize / 3, ORDERED_LEVELS);
}
// Queue push + drain: 903 us (p95) per 8,000 messages. Releasing 16,000
// retired chunks took 1,588 us. Both are charged in pairs.
pub(crate) const SIGNALS: usize = 2;
pub(crate) const FRAGMENTS: usize = 2;
// Below this size, keep the existing single pool borrow during collection.
pub(crate) const INLINE_FREE: usize = 64;

#[inline]
pub(crate) fn count(units: usize, per_red: usize) {
    if units >= per_red {
        crate::account::charge_running(None, (units / per_red) as i64);
    }
}

/// For passes already guarded by scope::pass. A confined Meter accumulates
/// even its unpolled work, so it owns the entire pass. Small passes bypass
/// both the guard and the scope lookup.
#[inline]
pub(crate) fn after_pass(units: usize, per_red: usize, guarded: bool) {
    if guarded {
        count_in_root(units, per_red);
    } else {
        count(units, per_red);
    }
}

#[cold]
fn count_in_root(units: usize, per_red: usize) {
    if crate::scope::confined().is_none() {
        count(units, per_red);
    }
}

// Keep short messages and small boxed operands entirely off RUNNING.
#[inline]
pub(crate) fn copy(words: usize) {
    if words >= 16 {
        count(words, COPY_WORDS);
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use crate::{account, gc, heap, term::{Eterm, hash_term}, process::{Entry, Process}};
    use crate::mailbox::{Signal, SignalQueue};
    use std::{hint::black_box, time::Instant};

    fn process() -> Process {
        Process::new(1_000_000_095, Entry::Rust(None), 500_000, crate::asm_ctx::alloc_stack(64 * 1024))
    }

    #[test]
    fn short_operations_use_the_base_charge() {
        let mut p = process();
        let small = heap::make_list(&mut p, &[Eterm::OK; 6]);
        let other = heap::make_list(&mut p, &[Eterm::OK; 6]);
        p.ctx.reds_left.set(super::CONTEXT_REDS);
        account::preempt_at_limit(p.ctx_ptr(), || {
            for _ in 0..1000 {
                black_box(hash_term(small, 0));
                black_box(heap::OwnedTerm::copy_of(small));
                assert!(crate::term::work_cmp(small, other, true).is_eq());
            }
        });
        assert_eq!(p.ctx.reds_left.get(), super::CONTEXT_REDS);
    }

    // Offline calibration. Never fail CI for a noisy sample.
    #[test]
    #[ignore]
    fn calibrate_reductions() {
        fn sample(name: &str, units: usize, mut f: impl FnMut()) {
            let mut times = [0; 21];
            for time in &mut times {
                let start = Instant::now();
                f();
                *time = start.elapsed().as_nanos();
            }
            times.sort_unstable();
            println!("{name} {units} units, median {} ns, p95 {} ns", times[10], times[19]);
        }
        let mut p = process();
        account::preempt_at_limit(p.ctx_ptr(), || {
            let list = heap::make_list(&mut p, &vec![Eterm::small(17); 32_000]);
            p.roots.push(list);
            sample("hash", 64_000, || { black_box(hash_term(list, 0)); });
            sample("copy", 64_000, || { black_box(heap::OwnedTerm::copy_of(list)); });
            sample("gc", 64_000, || gc::collect(&mut p, 0, true));
            let bytes = vec![0u8; 4_096_000];
            sample("bytes", bytes.len(), || {
                black_box(heap::OwnedTerm::build(|f| heap::make_binary(f, black_box(&bytes))));
            });
            sample("scan", bytes.len(), || { black_box(black_box(&bytes).iter().position(|&b| b == 10)); });
            let q = SignalQueue::new();
            sample("messages", 8000, || {
                for _ in 0..8000 {
                    q.push(Signal::Msg(heap::OwnedTerm::immediate(Eterm::NIL)));
                }
                q.drain_all(drop);
            });
            let mut parts = heap::HeapFrag::new();
            for _ in 0..16_000 {
                parts.absorb(heap::HeapFrag::with_capacity(4));
            }
            let start = Instant::now();
            let n = parts.release_retired(16_000);
            println!("release {n} chunks in {:?}", start.elapsed());
        });
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
#[test]
#[ignore]
fn calibrate_cold_walks() {
    use crate::{account, gc, heap::{OwnedTerm, TermAlloc}, process::{Entry, Process}, term::{Eterm, hash_term}};
    use std::{hint::black_box, time::Instant};

    // One live cons per cache line across 256 MiB. The full-period LCG
    // permutes their addresses, and each collection gets fresh from-space.
    const N: usize = 1 << 22;
    let mut samples = [[0u128; 21]; 3];
    for run in 0..21 {
        let mut p = Process::new(1_000_000_095, Entry::Rust(None), 8 * N + 16, crate::asm_ctx::alloc_stack(64 * 1024));
        let base = p.alloc_words(8 * N);
        let mut list = Eterm::NIL;
        let mut next: usize = run;
        for _ in 0..N {
            next = next.wrapping_mul(1664525).wrapping_add(1013904223) & (N - 1);
            // SAFETY: all 8*N words belong to p. Only the first two words
            // of each cache line are reachable, initialized as a cons cell.
            unsafe {
                let cell = base.add(next * 8);
                cell.write(Eterm::small(17).0);
                cell.add(1).write(list.0);
                list = Eterm::make_cons(cell);
            }
        }
        p.roots.push(list);
        account::preempt_at_limit(p.ctx_ptr(), || {
            let start = Instant::now();
            black_box(hash_term(list, 0));
            samples[0][run] = start.elapsed().as_nanos();
            let start = Instant::now();
            black_box(OwnedTerm::copy_of(list));
            samples[1][run] = start.elapsed().as_nanos();
            let start = Instant::now();
            gc::collect(&mut p, 0, true);
            samples[2][run] = start.elapsed().as_nanos();
        });
    }
    for (label, mut times) in ["hash", "copy", "gc"].into_iter().zip(samples) {
        times.sort_unstable();
        println!("{label} {} cold words, median {} ns, p95 {} ns", 2 * N, times[10], times[19]);
    }
}
