//! Bounds on what one builtin does. A term is a graph whose unfolding (what a copy, a comparison
//! or a hash of it goes through) can be exponentially larger than the memory it takes, and a
//! builtin is not preempted. In a scope with a limit a term therefore counts at its unfolded
//! size wherever a builtin goes through it: one that would not fit in the scope's memory ends the
//! scope as any other lack of memory does, and the builtin gives up with a result of no meaning
//! that nobody sees. What builtins go through is charged as reductions, too, and a builtin that
//! goes on far beyond its turn without giving it up ends the scope in the same way.
//!
//! A builtin that goes through terms in turns ([`Turn`](crate::term::Turn)) needs no such bound: each turn is
//! charged and ends, and the scope can be stopped between any two. Only what it keeps and makes counts.
//!
//! What takes time goes on as far as a [`Paced`] says, which is one type for all that it can be bound by. The loops that
//! are for small terms, too, and are not left are generic over [`Walk`], and choose once, where a term turns out to be
//! nested. The bounded ones are in [`Confined`](super::confined::Confined).

use super::{confined, ScopeRef};
use crate::term::Eterm;
use std::sync::atomic::Ordering;

/// What a word of a term counts for in a [`Walk`]: the bytes compared or hashed in the time of one word. So
/// all that is gone through is counted without a remainder.
pub(crate) const WORD: u64 = 64;

pub(crate) trait Walk {
    /// Goes through `words` more words; whether to go on.
    fn goes(&mut self, words: usize) -> bool;
}

/// Goes through anything: the root scope.
pub(crate) struct Free;

impl Walk for Free {
    #[inline(always)]
    fn goes(&mut self, _: usize) -> bool {
        true
    }
}

/// Goes through so much, and counts it.
pub(crate) struct Paced {
    /// How much is left of `most` ([`WORD`]), which is less than nothing after something that was done at once.
    left: i64,
    most: i64,
    /// What took more time than it counts for in the size of a term: so much of the time.
    slow: u64,
    then: Then,
}

/// What comes after that.
enum Then {
    End,
    /// The same again.
    Again,
    /// The scope is told, and it goes on unless that ends.
    Tell(Told),
}

struct Told {
    scope: ScopeRef,
    /// What may still be gone through; nothing any more if it is `None`.
    left: Option<u64>,
}

impl Paced {
    fn having(most: u64, then: Then) -> Self {
        let most = most.min(i64::MAX as u64) as i64;
        Self { left: most, most, slow: 0, then }
    }

    /// Stops after so many words.
    #[inline]
    pub(crate) fn new(words: usize) -> Self {
        Self::having((words as u64).saturating_mul(WORD), Then::End)
    }

    /// Never stops, for who does not come back and is in no scope with a limit.
    pub(crate) fn free() -> Self {
        Self::having(u64::MAX, Then::Again)
    }

    /// `go` goes through as much as `budget` is worth, `words` words a unit. What it did not is left of that, and a
    /// part of a unit is none.
    pub(crate) fn spend<T>(budget: &mut usize, words: usize, go: impl FnOnce(&mut Self) -> T) -> T {
        let mut walk = Self::new(budget.saturating_mul(words));
        let result = go(&mut walk);
        *budget = walk.rest() / words;
        result
    }

    /// Whether to go on.
    #[inline(always)]
    pub(crate) fn more(&mut self) -> bool {
        self.left > 0 || self.goes_on()
    }

    #[cold]
    #[inline(never)]
    fn goes_on(&mut self) -> bool {
        let slow = std::mem::take(&mut self.slow);
        self.most = match &mut self.then {
            Then::End => return false,
            Then::Again => i64::MAX,
            Then::Tell(told) => {
                told.tell((self.most - self.left) as u64, slow);
                told.left.map_or(0, |left| left.min(POLL) as i64)
            }
        };
        self.left = self.most;
        !matches!(self.then, Then::Tell(Told { left: None, .. }))
    }

    /// Something was gone through that took `time` ([`WORD`]).
    #[inline(always)]
    pub(crate) fn took(&mut self, time: u64) {
        // (All that there is in memory is far less than fits.)
        self.left = self.left.wrapping_sub(time as i64);
    }

    /// `bits` of a bitstring were gone through, a byte at a time or more, or a word at a time where they
    /// begin within a byte.
    #[inline]
    pub(crate) fn took_bits(&mut self, bits: u64, by_the_byte: bool) {
        if by_the_byte {
            self.took(bits / 8);
        } else {
            self.took(bits);
            self.slow += bits - bits / 8;
        }
    }

    #[inline(always)]
    pub(crate) fn words(&mut self, words: usize) {
        self.took(words as u64 * WORD);
    }

    /// Goes through `words` more words; whether to go on.
    #[inline]
    pub(crate) fn goes(&mut self, words: usize) -> bool {
        self.words(words);
        self.more()
    }

    /// All that one that stops went through, which can be more than it was to ([`WORD`]).
    #[inline]
    pub(crate) fn time(&self) -> u64 {
        (self.most - self.left) as u64
    }

    /// The same in words.
    #[inline]
    pub(crate) fn gone(&self) -> usize {
        self.time().div_ceil(WORD) as usize
    }

    /// The words that are left. What was gone through beyond all of them is charged to the running process.
    pub(crate) fn rest(self) -> usize {
        if self.left < 0 {
            crate::account::charge_running(-self.left / PER_RED as i64);
        }
        (self.left.max(0) as u64 / WORD) as usize
    }
}

/// Goes through what fits in the scope's memory.
pub(crate) struct Meter(Paced);

/// A walk tells its scope of so much time.
const POLL: u64 = WORD << 14;
/// Of a long bitstring so much is compared, hashed or copied between two looks at whether to go on.
pub(crate) const STRETCH_BITS: u64 = 8 * POLL;
/// How many times what fits in the scope's memory one call of a builtin may go through.
const TIMES_ALL: usize = 8;
/// Objects of more words, where they are gone through without a [`Walk`], are given to [`pass`].
pub(crate) const WIDE: usize = 256;
/// The same for bytes compared or hashed.
pub(crate) const WIDE_BYTES: usize = WIDE * WORD as usize;
/// See [`crowd`]. Tables are at most half full, where not one in 2^100 places is this crowded.
pub(crate) const CROWD: usize = 1024;
/// Words that take as long as a reduction should.
pub(crate) const WORDS_PER_RED: usize = 64;
pub(crate) const PER_RED: u64 = WORDS_PER_RED as u64 * WORD;

pub(super) fn pass_metered(words: usize) -> bool {
    // (No more than any scope has.)
    Meter::new().goes((words as u64).min(1 << 48) as usize)
}

pub(super) fn admit_metered(terms: &mut dyn Iterator<Item = Eterm>) -> bool {
    Meter::new().admit(terms)
}

/// A builtin goes through `words` more words at once; whether to go on. Whoever calls it does so
/// for large objects only.
#[cold]
#[inline(never)]
pub(crate) fn pass(words: usize) -> bool {
    confined().is_none_or(|confined| (confined.pass)(words))
}

/// [`pass`] where the size is not looked at otherwise: what is not wide costs one comparison.
#[inline]
pub(crate) fn pass_wide(words: usize) -> bool {
    words <= WIDE || pass(words)
}

/// `keys` keys share one place of a hash table. More than [`CROWD`] do so by design only, whoever
/// put them there: every look at the place goes through them all, so a scope with a limit ends.
#[inline]
pub(crate) fn crowd(keys: usize) {
    if keys > CROWD {
        pass(usize::MAX);
    }
}

/// [`pass`] for bytes that are compared or hashed.
#[cold]
#[inline(never)]
pub(crate) fn pass_bytes(bytes: usize) -> bool {
    pass(bytes / WORD as usize)
}

/// Whether the scope has room for `bytes` more, which a builtin is about to take all at once. If
/// not, the scope ends, and what the builtin gives up with does not matter.
#[cold]
#[inline(never)]
pub(crate) fn has_room(bytes: usize) -> bool {
    let scope = super::current();
    let room = bytes <= scope.room();
    if !room {
        scope.account().line().pass_limit();
    }
    room
}

impl Told {
    /// Charges what was gone through, with what walks too short to be charged for did before. (`slow` of it is not in
    /// the size of what that was.)
    fn tell(&mut self, much: u64, slow: u64) {
        let Some(left) = self.left.and_then(|left| left.checked_sub(much - slow)) else {
            return self.refuse();
        };
        self.left = Some(left);
        let untold = &self.scope.island().untold;
        if untold.fetch_add(much, Ordering::Relaxed) + much >= POLL {
            let much = untold.swap(0, Ordering::Relaxed);
            untold.fetch_add(much % PER_RED, Ordering::Relaxed);
            let reds = (much / PER_RED) as i64;
            let all = self.scope.account().limit().saturating_add(crate::heap::literal_bytes()) / size_of::<u64>();
            let most = (TIMES_ALL * (all / WORDS_PER_RED)).max(beamc_core::abi::CONTEXT_REDS as usize);
            if crate::account::charge_running(reds) < -(most as i64) {
                return self.refuse();
            }
        }
        if self.scope.is_ending() {
            self.left = None;
        }
    }

    fn refuse(&mut self) {
        self.left = None;
        self.scope.account().line().pass_limit();
    }
}

impl Meter {
    /// The bound on a walk that starts now in the current scope.
    pub(crate) fn new() -> Self {
        let scope = super::current();
        // The program's constants count for no scope, and any may be compared. What is refused
        // once is refused again.
        let bytes = scope.account().limit().saturating_add(crate::heap::literal_bytes());
        let left = (!scope.is_ending()).then(|| (bytes as u64).saturating_mul(WORD / size_of::<u64>() as u64));
        Self(Paced::having(left.map_or(0, |left| left.min(POLL)), Then::Tell(Told { scope, left })))
    }

    /// The same for one that has gone through `much` already.
    pub(crate) fn having_gone(much: u64) -> Self {
        let mut meter = Self::new();
        meter.0.took(much);
        meter
    }

    pub(crate) fn paced(&mut self) -> &mut Paced {
        &mut self.0
    }

    /// Goes through all of `terms`, so that a walk of each that follows is within the bound:
    /// for work that relies on what its walks tell, such as a sort. Whether they are.
    fn admit(&mut self, terms: &mut dyn Iterator<Item = Eterm>) -> bool {
        let mut stack: Vec<Eterm> = Vec::new();
        for term in terms {
            stack.push(term);
            while let Some(term) = stack.pop() {
                if term.is_immed() {
                    continue;
                }
                if !self.goes(object_words(term)) {
                    return false;
                }
                crate::heap::for_each_child(term, |child| stack.push(child));
            }
        }
        true
    }
}

/// [`Meter::admit`] where there is a bound.
#[inline]
pub(crate) fn admit(mut terms: impl Iterator<Item = Eterm>) -> bool {
    confined().is_none_or(|confined| (confined.admit)(&mut terms))
}

impl Drop for Meter {
    fn drop(&mut self) {
        if self.0.left != self.0.most {
            self.0.goes_on();
        }
    }
}

impl Walk for Meter {
    #[inline]
    fn goes(&mut self, words: usize) -> bool {
        self.0.goes(words)
    }
}

/// What a walk goes through in the object `term` points to.
fn object_words(term: Eterm) -> usize {
    if term.is_cons() {
        2
    } else if term.is_boxed() {
        let size = if term.is_bitstring() {
            crate::binary::parts(term).2 as usize / (8 * WORD as usize)
        } else if term.is_map() {
            2 * crate::map::size(term)
        } else {
            0
        };
        1 + term.arity() + size
    } else {
        1
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use crate::heap::{self, OwnedTerm};
    use crate::bif::BifResult;
    use crate::process::{Entry, Proc, Process};
    use crate::scheduler::{self, spawn_and_wait, SpawnOpts};
    use crate::scope::runner::tests::open_plain;
    use crate::term::{self, Eterm};
    use std::time::{Duration, Instant};

    /// `{T, T}` of `{T, T}` and so on: a few words each, 2^60 when unfolded.
    fn folded(h: &mut Proc) -> Eterm {
        let mut t = h.list(&[Eterm::small(1)]);
        for _ in 0..60 {
            t = h.tuple(&[t, t]);
        }
        t
    }

    /// The same as text that is no Latin-1, some at once: it is really put together up to the limit.
    fn folded_text(h: &mut Proc) -> Eterm {
        let mut t = h.binary("\u{4e2d}".repeat(1000).as_bytes());
        for _ in 0..60 {
            t = h.list(&[t, t]);
        }
        t
    }

    fn run_re(h: &mut Proc, subject: Eterm, pattern: Eterm, capture: Eterm) {
        let mut options = vec![crate::atom!("unicode")];
        if capture.is_tuple() {
            options.push(capture);
        }
        let options = h.list(&options);
        while matches!(crate::re::run(h.process(), &[subject, pattern, options]), Err(e) if e.is_trap()) {
            h.yield_now();
        }
    }

    fn call(h: &mut Proc, f: fn(&mut Process, &[Eterm]) -> BifResult, args: &[Eterm]) -> Eterm {
        loop {
            match f(h.process(), args) {
                Err(e) if e.is_trap() => h.yield_now(),
                Err(_) => {
                    // Only in a scope that has ended, and in that nothing goes on.
                    h.yield_now();
                    panic!("refused");
                }
                Ok(value) => return value,
            }
        }
    }

    /// What becomes of a scope whose entry function is `f`.
    fn outcome(f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
        let told = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
        let tell = told.clone();
        let owner = move |h: &mut Proc| {
            let entry = Entry::Rust(Some(Box::new(f)));
            open_plain(h.process(), 16 << 20, entry, Eterm::NIL);
            let down = h.receive_any(Some(Duration::from_secs(30))).expect("the scope ends");
            *tell.lock().unwrap() = down.tuple_elems()[4].to_string();
        };
        assert_eq!(spawn_and_wait(owner, SpawnOpts::default()).term, Eterm::NORMAL);
        let told = told.lock().unwrap().clone();
        told
    }

    #[test]
    fn a_term_too_large_when_unfolded_ends_the_scope() {
        let ways: [fn(&mut Proc, Eterm); 14] = [
            |h, t| h.send(h.pid(), t),
            |h, t| assert!(term::eq_exact(t, folded(h))),
            |h, t| assert!(term::cmp(t, folded(h)).is_eq()),
            |_, t| assert_ne!(term::hash_term(t, 0), 1),
            |h, t| {
                let tail = h.list(&[t, t]);
                heap::copy_term(tail, h.process());
            },
            |h, t| {
                let args = [crate::atom!("name"), Eterm::NIL];
                let table = call(h, crate::bif_ext::ets_new, &args);
                call(h, crate::bif_ext::ets_insert, &[table, t]);
                call(h, crate::bif_ext::ets_insert, &[table, t]);
                call(h, crate::bif_ext::ets_lookup, &[table, t]);
            },
            |h, t| {
                call(h, crate::bif_ext::pt_put, &[t, t]);
            },
            |h, t| {
                // Keys only a walk can order.
                let mut keys: Vec<_> = (0..40).map(|_| folded(h)).map(|key| (key, t)).collect();
                term::sort_pairs_by_key_exact(&mut keys);
                term::sort_map_entries(&mut keys);
                crate::map::from_pairs(h.process(), &keys);
            },
            |_, t| {
                scheduler::send_after(1 << 30, Eterm::NIL, OwnedTerm::copy_of(t));
            },
            |h, t| {
                while matches!(crate::bif_apps::term_to_string(h.process(), &[t, Eterm::UNDEFINED]), Err(e) if e.is_trap()) {
                    h.yield_now();
                }
            },
            |h, _| {
                let (text, folded) = (h.binary(b"a"), folded_text(h));
                // Not as the pattern: that is read no further than one can be long.
                let options = h.list(&[crate::atom!("unicode")]);
                while matches!(crate::re::replace(h.process(), &[text, text, folded, options]), Err(e) if e.is_trap()) {
                    h.yield_now();
                }
            },
            |h, _| {
                let (text, folded) = (h.binary(b"a"), folded_text(h));
                run_re(h, folded, text, Eterm::NIL);
            },
            |h, _| {
                let (text, folded) = (h.binary(b"a"), folded_text(h));
                let names = h.list(&[folded]);
                let capture = h.tuple(&[crate::atom!("capture"), names]);
                run_re(h, text, text, capture);
            },
            |h, _| {
                // What is found is told as often as it is asked for.
                let text = h.binary(b"a");
                let groups = h.list(&vec![Eterm::small(0); 300_000]);
                let capture = h.tuple(&[crate::atom!("capture"), groups]);
                run_re(h, text, text, capture);
            },
        ];
        for (i, way) in ways.into_iter().enumerate() {
            let begun = Instant::now();
            let outcome = outcome(move |h| {
                let t = folded(h);
                way(h, t);
                h.yield_now();
            });
            assert_eq!(outcome, "memory_exceeded", "way {i}");
            assert!(begun.elapsed() < Duration::from_secs(10), "way {i}");
        }
    }

    /// The scope is asked again in the midst of a long binary, not only before it.
    #[test]
    fn a_long_binary_is_gone_through_no_further_than_the_scope_goes() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        const STRETCH: usize = super::STRETCH_BITS as usize / 8;
        let parts = std::sync::Arc::new(AtomicUsize::new(0));
        // (If the end comes before the first stretch of one, it comes later in that of the other.)
        for before in [0, 3] {
            let parts = parts.clone();
            let outcome = outcome(move |h| {
                let binary = h.binary(&vec![b'a'; 4 * STRETCH]);
                let all = term::hash_term(binary, 0);
                assert!((0..before).all(|_| super::pass_bytes(STRETCH)));
                let last = std::iter::repeat_with(|| term::hash_term(binary, 0)).find(|&hash| hash != all).unwrap();
                assert!(super::super::current().is_ending());
                // Of which nothing is read any more.
                let nothing = term::hash_term(binary, 0);
                assert_ne!(nothing, all);
                parts.fetch_add((last != nothing) as usize, Ordering::Relaxed);
                h.yield_now();
            });
            assert_eq!(outcome, "memory_exceeded");
        }
        assert_ne!(parts.load(Ordering::Relaxed), 0);
    }

    /// What a walk goes through counts once, however deep it is found and whatever has not been charged yet.
    #[test]
    fn what_is_gone_through_counts_once() {
        use super::{PER_RED, POLL, WIDE, WIDE_BYTES, WORD};
        use std::sync::atomic::Ordering;
        const BYTES: usize = 40_000 * WORD as usize;
        let outcome = outcome(|h| {
            type Way<'a> = &'a dyn Fn(Eterm, Eterm);
            let counted = |h: &mut Proc, before: u64, way: Way, [a, b]: [Eterm; 2]| {
                let scope = super::super::current();
                let island = scope.island();
                island.untold.store(before, Ordering::Relaxed);
                h.process().ctx.reds_left = 4000;
                way(a, b);
                let reds = 4000 - h.process().ctx.reds_left;
                reds as u64 * PER_RED + island.untold.load(Ordering::Relaxed) - before
            };
            let hash = |a, _| assert_ne!(term::hash_term(a, 0), 1);
            let equal = |a, b| assert!(term::eq_exact(a, b));
            let order = |a, b| assert!(term::cmp(a, b).is_eq());
            let ways: [Way; 3] = [&hash, &equal, &order];
            let within: [fn(&mut Proc, Eterm) -> Eterm; 3] =
                [|_, t| t, |h, t| h.tuple(&[Eterm::small(1), t]), |h, t| h.list(&[Eterm::small(1), t])];
            for (i, wrap) in within.into_iter().enumerate() {
                for (j, way) in ways.into_iter().enumerate() {
                    let of = [0, 1, 63, 64, 65].map(|more| {
                        let terms = [(); 2].map(|()| {
                            let t = h.binary(&vec![b'a'; BYTES + more]);
                            wrap(h, t)
                        });
                        let of = [0, 5000, POLL - 1].map(|before| counted(h, before, way, terms));
                        assert_eq!(of, [of[0]; 3], "{i} {j}");
                        h.gc(true);
                        of[0] - more as u64
                    });
                    assert_eq!(of, [of[0]; 5], "{i} {j}");
                    assert!((BYTES as u64..BYTES as u64 + 10 * WORD).contains(&of[0]), "{i} {j}: {}", of[0]);
                }
            }
            // Around where a binary becomes long, one or many of them, whole bytes or not.
            for (off, long) in [(0, 8 * WIDE_BYTES as u64), (3, WIDE_BYTES as u64)] {
                for bits in [long / 32, long - 8, long, long + 7, long + 8] {
                    h.gc(true);
                    let backing = [(); 2].map(|()| h.binary(&vec![b'a'; WIDE_BYTES + 3]));
                    let views = backing.map(|t| heap::make_sub_binary(h.process(), t, off, bits));
                    for many in [1usize, 2, 39, 40, 255, 256, 257] {
                        let each = if off == 0 { bits / 8 } else { bits };
                        let tuples = views.map(|t| h.tuple(&vec![t; many]));
                        let nested = tuples.map(|t| h.tuple(&[t; 3]));
                        let lists = tuples.map(|t| h.list(&[t]));
                        let maps = views.map(|t| {
                            let pairs: Vec<_> = (0..32).map(|i| (Eterm::small(i), t)).collect();
                            crate::map::from_pairs(h.process(), &pairs)
                        });
                        for (i, (terms, times)) in [(tuples, many), (nested, 3 * many), (lists, many), (maps, 32)].into_iter().enumerate() {
                            for (j, way) in ways.into_iter().enumerate() {
                                let all = counted(h, 0, way, terms);
                                // What a quick look has settled is not known to the scope.
                                let least = (times as u64 * each).saturating_sub(WIDE as u64 * WORD);
                                let most = times as u64 * (each + 4 * WORD) + 200 * WORD;
                                assert!((least..=most).contains(&all), "{off} {bits} {many} {i} {j}: {all} of {least}..{most}");
                            }
                        }
                    }
                }
            }
            // Large integers, one or many of them.
            for limbs in [2, 255, 256, 257, 3000] {
                for many in [1, 39, 300] {
                    h.gc(true);
                    let terms = [(); 2].map(|()| {
                        let t = heap::make_bignum(h.process(), limbs == 256, &vec![7; limbs]);
                        h.tuple(&vec![t; many])
                    });
                    let (least, most) = ((many * limbs).saturating_sub(WIDE) as u64 * WORD, (many * (limbs + 4) + 200) as u64 * WORD);
                    for (j, way) in ways.into_iter().enumerate() {
                        let all = counted(h, 0, way, terms);
                        assert!((least..=most).contains(&all), "{limbs} {many} {j}: {all} of {least}..{most}");
                    }
                }
            }
            // Tuples in a tuple, on both sides of what a quick look takes.
            for n in [255, 256, 257] {
                let deep = [(); 2].map(|()| {
                    let inner = h.tuple(&vec![Eterm::small(1); n]);
                    h.tuple(&vec![inner; n])
                });
                let all = (n * n) as u64 * WORD;
                for (j, way) in ways.into_iter().enumerate() {
                    let found = counted(h, 0, way, deep);
                    assert!((all..all + (4 * n as u64 + 20) * WORD).contains(&found), "{n} {j}: {found} of {all}");
                }
            }
            // What tells large terms apart early counts for little.
            let numbers = |h: &mut Proc, first| {
                let mut numbers = vec![Eterm::small(1); 100_000];
                numbers[0] = Eterm::small(first);
                h.tuple(&numbers)
            };
            let terms = [numbers(h, 1), numbers(h, 2)];
            let found = counted(h, 0, &|a, b| assert!(term::cmp(a, b).is_lt()), terms);
            assert!(found < 10 * WORD, "{found}");
            // One question within another: the order of keys within that of the maps.
            let maps = [(); 2].map(|()| {
                let pairs: Vec<_> = (0..40)
                    .map(|i| {
                        let mut key = vec![Eterm::small(1); 1000];
                        key.push(Eterm::small(i));
                        (h.list(&key), Eterm::NIL)
                    })
                    .collect();
                crate::map::from_pairs(h.process(), &pairs)
            });
            let found = counted(h, 0, &order, maps);
            assert!(found >= 2 * 40 * 1000 * WORD, "{found}");
            h.yield_now();
        });
        assert_eq!(outcome, "{returned,normal}");
    }

    /// A builtin that goes on in a scope that has just run out of memory may give up before it has
    /// taken what it left the last time. That is in nobody's way until the scope is stopped.
    #[test]
    fn a_scope_that_is_ending_resumes_nothing() {
        let outcome = outcome(|h| {
            let bytes = vec![b'a'; 1 << 16];
            let subject = h.binary(&bytes);
            let pattern = h.binary(b"a|b");
            let options = h.list(&[crate::atom!("global")]);
            let args = [subject, pattern, pattern, options];
            let traps = |h: &mut Proc, f: fn(&mut Process, &[Eterm]) -> BifResult, args: &[Eterm]| {
                h.process().ctx.reds_left = 1;
                matches!(f(h.process(), args), Err(e) if e.is_trap())
            };
            assert!(traps(h, crate::re::replace, &args));
            assert!(!super::pass(usize::MAX));
            assert!(super::super::current().is_ending());
            // Left there by the one, and in the way of the other.
            assert!(h.process().trap.is_some());
            let list = [h.list(&vec![Eterm::NIL; 1 << 16])];
            let length = crate::bif::every_entry().into_iter().find(|entry| entry.module == "erlang" && entry.name == "length");
            assert!(traps(h, length.expect("a builtin").f, &list));
            h.yield_now();
            unreachable!("the scope has ended");
        });
        assert_eq!(outcome, "memory_exceeded");
    }

    /// `ets:match_spec_run_r/3` gives up its turns, so that it ends when its scope does.
    #[test]
    fn a_match_specification_is_run_on_a_list_in_slices() {
        let run = |h: &mut Proc, list: Eterm| {
            let var = Eterm::from_atom(crate::atom::try_intern("$1").unwrap());
            let body = h.list(&[var]);
            let clause = h.tuple(&[var, Eterm::NIL, body]);
            let spec = h.list(&[clause]);
            let spec = call(h, crate::bif_ext::ets_match_spec_compile, &[spec]);
            let mut turns = 1;
            loop {
                match crate::bif_ext::ets_match_spec_run_r(h.process(), &[list, spec, Eterm::NIL]) {
                    Err(e) if e.is_trap() => h.yield_now(),
                    answer => return (turns, answer.ok()),
                }
                turns += 1;
            }
        };
        const N: i64 = 100_000;
        let outcome = outcome(move |h| {
            let items: Vec<_> = (0..N).map(Eterm::small).collect();
            let list = h.list(&items);
            let (turns, answer) = run(h, list);
            assert!(turns > 1);
            assert!(answer.unwrap().list_iter().eq(items.iter().rev().copied()));
            let improper = heap::make_list_with_tail(h.process(), &items, Eterm::small(1));
            assert!(run(h, improper).1.is_none());
        });
        assert_eq!(outcome, "{returned,normal}");
    }

    /// The first `n` integers of which `hash` has the same `bits` high bits.
    fn colliding(n: usize, bits: u32, hash: impl Fn(Eterm) -> u64) -> Vec<Eterm> {
        let keys = (0..1 << 28).map(Eterm::small).filter(|&key| hash(key) >> (64 - bits) == 1).take(n).collect::<Vec<_>>();
        assert_eq!(keys.len(), n);
        keys
    }

    /// Keys that all share one place of a table make each look at it go through all the others.
    #[test]
    fn keys_chosen_to_collide_end_the_scope() {
        let dictionary = |key| crate::process::proc_dict::key_hash(key) << 52;
        // One shard, and there places next to each other.
        let table = |key: Eterm| {
            let hash = crate::ets::key_hash(key.0);
            hash << 58 | hash.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 57 << 51
        };
        type Way = fn(&mut Proc, Vec<Eterm>);
        let ways: [(Vec<Eterm>, Way); 2] = [
            (colliding(super::CROWD + 600, 12, dictionary), |h, keys| {
                for key in keys {
                    h.process().dict.put(key, Eterm::NIL);
                    h.yield_now();
                }
            }),
            (colliding(super::CROWD + 600, 13, table), |h, keys| {
                let args = [crate::atom!("name"), Eterm::NIL];
                let table = call(h, crate::bif_ext::ets_new, &args);
                for key in keys {
                    let entry = h.tuple(&[key]);
                    call(h, crate::bif_ext::ets_insert, &[table, entry]);
                    h.yield_now();
                }
            }),
        ];
        for (i, (keys, way)) in ways.into_iter().enumerate() {
            assert_eq!(outcome(move |h| way(h, keys)), "memory_exceeded", "way {i}");
        }
        // As many that do not are no matter.
        let outcome = outcome(|h| {
            for i in 0..2 * super::CROWD as i64 {
                h.process().dict.put(Eterm::small(i), Eterm::NIL);
            }
        });
        assert_eq!(outcome, "{returned,normal}");
    }

    #[test]
    fn a_term_that_fits_goes_through_every_walk() {
        let outcome = outcome(|h| {
            let mut lists = [Eterm::NIL; 2];
            for list in &mut lists {
                for i in 0..100_000 {
                    let item = h.tuple(&[Eterm::small(i)]);
                    *list = h.cons(item, *list);
                }
            }
            let [a, b] = lists;
            assert!(term::eq_exact(a, b) && term::cmp(a, b).is_eq());
            assert_eq!(term::hash_term(a, 7), term::hash_term(b, 7));
            assert_eq!(heap::size_of_term(a), 400_000);
        });
        assert_eq!(outcome, "{returned,normal}");
    }
}
