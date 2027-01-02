//! Bounds on what one builtin does. A term is a graph whose unfolding (what a copy, a comparison
//! or a hash of it goes through) can be exponentially larger than the memory it takes, and a
//! builtin is not preempted. In a scope with a limit a term therefore counts at its unfolded
//! size wherever a builtin goes through it: one that would not fit in the scope's memory ends the
//! scope as any other lack of memory does, and the builtin gives up. What it returns then says nothing,
//! but is still what the compiler was promised: compiled code goes on with it until its turn ends.
//! What builtins go through is charged as reductions, too, and a builtin that goes on far beyond its
//! turn without giving it up ends the scope in the same way.
//!
//! The loops are generic over [`Walk`], and choose once, where a term turns out to be nested. The bounded
//! ones are in [`Confined`](super::confined::Confined).

use super::confined;
use crate::account::{self, Line};
use crate::term::{Eterm, InlineStack, Refused};
use std::sync::atomic::Ordering;

pub(crate) trait Walk {
    /// Goes through `words` more words; whether to go on.
    fn words(&mut self, words: usize) -> bool;
    /// Goes through the object `term` points to; whether to go on.
    fn object(&mut self, term: Eterm) -> bool;
    // Compiled comparisons keep their current reduction contract. Bulk
    // runtime operations opt into accounting for bytes actually compared.
    const COUNT_BYTES: bool = false;
    /// Whether there is room for `bytes` more, to be allocated at once.
    fn room(&self, bytes: usize) -> bool;
}

/// Goes through anything: the root scope.
pub(crate) struct Free;

impl Walk for Free {
    #[inline(always)]
    fn words(&mut self, _: usize) -> bool {
        true
    }
    #[inline(always)]
    fn object(&mut self, _: Eterm) -> bool {
        true
    }
    #[inline(always)]
    fn room(&self, _: usize) -> bool {
        true
    }
}

/// Goes through what fits in the scope's memory.
pub(crate) struct Meter {
    /// Who pays: the scope, or whoever sends it what is made here.
    line: &'static Line,
    left: usize,
    /// Words gone through since the last [`Meter::poll`], in this walk and those before.
    unpolled: usize,
}

const POLL_WORDS: usize = 1 << 14;
/// How many times what fits in the scope's memory one call of a builtin may go through.
const TIMES_ALL: usize = 8;
/// Objects of more words, where they are gone through without a [`Walk`], are given to [`pass`].
pub(crate) const WIDE: usize = 256;
/// The same for bytes compared or hashed.
pub(crate) const WIDE_BYTES: usize = WIDE * BYTES_PER_WORD;
/// The same where a long term can name the bytes in many places: the comparison and the hash of a binary.
pub(crate) const LONG_BYTES: usize = 1024;
/// See [`is_counted`].
const FEW: usize = 8;
/// See [`crowd`]. Tables are at most half full, where not one in 2^100 places is this crowded.
pub(crate) const CROWD: usize = 1024;
/// Words that take as long as a reduction should.
const WORDS_PER_RED: usize = 64;
/// Bytes compared or hashed in the time of one word.
const BYTES_PER_WORD: usize = 64;

pub(super) fn pass_metered(words: usize) -> bool {
    Meter::new().words(words)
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

/// Whether a walk of a container of `elements` elements has to be a counted one, whatever they are: each can be
/// the same large one. The fast paths for shallow terms, which nest twice, are for others.
#[inline]
pub(crate) fn is_counted(elements: usize) -> bool {
    elements > FEW && confined().is_some()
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
    pass(bytes / BYTES_PER_WORD)
}

/// Whether the selected account has room for an allocation a builtin is about to make.
#[cold]
#[inline(never)]
pub(crate) fn has_room(bytes: usize) -> bool {
    account::has_room(bytes)
}

/// [`has_room`] for `n` of `T`.
#[cold]
#[inline(never)]
pub(crate) fn has_room_for<T>(n: usize) -> bool {
    has_room(n.saturating_mul(size_of::<T>()))
}

/// Makes `out` large enough for `more` at once; whether the scope has room for that.
#[inline]
pub(crate) fn grow<T>(out: &mut Vec<T>, more: usize) -> bool {
    more <= out.capacity().wrapping_sub(out.len()) || grow_now(out, more)
}

#[cold]
#[inline(never)]
fn grow_now<T>(out: &mut Vec<T>, more: usize) -> bool {
    let growth = crate::binary::growth(out, more);
    if growth > WIDE_BYTES && !has_room(growth) {
        return false;
    }
    out.try_reserve(more).is_ok()
}

/// Appends `item` to `out`, if the scope has room for it.
#[inline]
pub(crate) fn push<T>(out: &mut Vec<T>, item: T) -> Result<(), Refused> {
    if !grow(out, 1) {
        return Err(Refused);
    }
    out.push(item);
    Ok(())
}

/// Appends `item` to `out`, whatever room there is: who is to release it finds it there. Where the scope has none
/// for twice as many, and ends, `out` grows by a few.
#[inline]
pub(crate) fn keep<T>(out: &mut Vec<T>, item: T) {
    if !grow(out, 1) {
        out.reserve_exact(WIDE);
    }
    out.push(item);
}

/// All of `items` at once, if the scope has room for that.
pub(crate) fn gather<T>(items: impl IntoIterator<Item = T>) -> Result<Vec<T>, Refused> {
    let items = items.into_iter();
    let (least, most) = items.size_hint();
    let mut out = Vec::new();
    if !grow(&mut out, least) {
        return Err(Refused);
    }
    if most == Some(least) {
        out.extend(items);
    } else {
        for item in items {
            push(&mut out, item)?;
        }
    }
    Ok(out)
}

/// Whether one more fits in `table`, or the scope has room for it to grow: to twice its places, of which one in
/// eight stays free.
pub(crate) fn has_place<K, V, S>(table: &std::collections::HashMap<K, V, S>) -> bool {
    table.len() < table.capacity() || has_room_for::<(K, V)>(3 * table.len())
}

/// Appends `bytes` to `out`; whether the scope has room for them.
pub(crate) fn append(out: &mut Vec<u8>, bytes: &[u8]) -> bool {
    let roomy = grow(out, bytes.len());
    if roomy {
        out.extend_from_slice(bytes);
    }
    roomy
}

impl Meter {
    /// The bound on a walk that starts now in the current scope.
    pub(crate) fn new() -> Self {
        let line = account::line();
        // What is refused once is refused again.
        let left = if line.is_ending() { 0 } else { Self::all(line) };
        Self { line, left, unpolled: line.unpolled.load(Ordering::Relaxed) }
    }

    /// The words that fit in its memory. The program's constants count for no scope, and any may be compared.
    fn all(line: &Line) -> usize {
        line.limit().saturating_add(crate::heap::literal_bytes()) / size_of::<u64>()
    }

    #[cold]
    #[inline(never)]
    fn poll(&mut self) -> bool {
        let reds = std::mem::take(&mut self.unpolled) / WORDS_PER_RED;
        let most = (TIMES_ALL * (Self::all(self.line) / WORDS_PER_RED)).max(beamc_core::abi::CONTEXT_REDS as usize);
        if account::charge_running(None, reds as i64) < -(most as i64) {
            return self.refuse();
        }
        !self.line.is_ending()
    }

    #[cold]
    #[inline(never)]
    fn refuse(&mut self) -> bool {
        self.left = 0;
        self.line.pass_limit();
        false
    }

    /// Goes through all of `terms`, so that a walk of each that follows is within the bound:
    /// for work that is as much. Whether they are.
    fn admit(&mut self, terms: &mut dyn Iterator<Item = Eterm>) -> bool {
        let mut stack = InlineStack::<Eterm>::new();
        for term in terms {
            let mut pushed = stack.push(term);
            while let Some(term) = stack.pop() {
                if pushed.is_err() {
                    return false;
                }
                if term.is_immed() {
                    continue;
                }
                if !self.object(term) {
                    return false;
                }
                crate::heap::for_each_child(term, |child| {
                    if pushed.is_ok() {
                        pushed = stack.push(child);
                    }
                });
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
        self.line.unpolled.store(self.unpolled, Ordering::Relaxed);
    }
}

impl Walk for Meter {
    #[inline]
    fn words(&mut self, words: usize) -> bool {
        if words > self.left {
            return self.refuse();
        }
        self.left -= words;
        self.unpolled += words;
        self.unpolled < POLL_WORDS || self.poll()
    }

    /// (Bytes of the program's constants are in no account until they are copied.)
    #[inline]
    fn room(&self, bytes: usize) -> bool {
        bytes <= WIDE_BYTES || has_room(bytes)
    }

    fn object(&mut self, term: Eterm) -> bool {
        let words = if term.is_cons() {
            2
        } else if term.is_boxed() {
            let size = if term.is_bitstring() {
                crate::binary::parts(term).2 as usize / (8 * BYTES_PER_WORD)
            } else if term.is_map() {
                2 * crate::map::size(term)
            } else {
                0
            };
            1 + term.arity() + size
        } else {
            1
        };
        self.words(words)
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

    /// The same as text that is no Latin-1.
    fn folded_text(h: &mut Proc) -> Eterm {
        let mut t = h.list(&[Eterm::small(0x4e2d)]);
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

    /// Comparisons that give up contradict others, in the midst of a sort too.
    #[test]
    fn a_sort_in_a_scope_takes_whatever_comparisons_say() {
        let ended = outcome(|h| {
            let mut seed = 1u64;
            let mut random = move || {
                seed = seed.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(1);
                seed >> 33
            };
            for len in (0..70).chain([1000, 4097]) {
                let items: Vec<_> = (0..len).map(|i| (random() % 50, i)).collect();
                let (mut ours, mut theirs) = (items.clone(), items);
                term::merge_sort(&mut ours, |a, b| a.0.cmp(&b.0));
                theirs.sort_by_key(|item| item.0);
                assert_eq!(ours, theirs);
                let random = std::cell::RefCell::new(&mut random);
                term::merge_sort(&mut ours, |_, _| (random.borrow_mut()() % 3).cmp(&1));
                ours.sort_by_key(|item| item.1);
                assert!(ours.iter().map(|item| item.1).eq(0..len));
            }
            let mut keys: Vec<_> = (0..1000).map(|i| h.tuple(&[Eterm::small(i * 7919 % 1000); 20])).map(|key| (key, key)).collect();
            h.process().scope.stop();
            term::sort_pairs_by_key_exact(&mut keys);
            term::sort_map_entries(&mut keys);
            assert_eq!(keys.len(), 1000);
        });
        assert!(ended.starts_with("{stopped,"), "{ended}");
    }

    /// Nor does a sort whose comparisons all take long go on then.
    #[test]
    fn a_sort_ends_when_the_scope_is_stopped() {
        let ended = outcome(|h| {
            // The same but for the end, where no byte begins at a bit of its own.
            let bytes = h.binary(&[0; 300]);
            let mut key = |i: u64| (heap::make_sub_binary(h.process(), bytes, 1, 2000 - i % 7), Eterm::NIL);
            let mut keys: Vec<_> = (0..100_000).map(&mut key).collect();
            let scope = h.process().scope;
            let stop = std::thread::spawn(move || {
                std::thread::sleep(Duration::from_millis(20));
                scope.stop();
                Instant::now()
            });
            term::sort_pairs_by_key_exact(&mut keys);
            let over = Instant::now();
            let late = over.saturating_duration_since(stop.join().unwrap());
            println!("{late:?}");
            assert!(late < Duration::from_secs(1), "{late:?}");
        });
        assert!(ended.starts_with("{stopped,"), "{ended}");
    }

    /// How often a quotient is put right depends on what the comparisons say, which then have to be right.
    #[test]
    fn no_comparison_of_a_division_gives_up_when_the_scope_is_stopped() {
        let ended = outcome(|h| {
            h.process().scope.stop();
            let mut number = vec![u64::MAX; super::WIDE + 1];
            *number.last_mut().unwrap() = u64::MAX / 64;
            assert!(!super::pass(number.len()));
            let quotient = crate::bignum::div_small_quotient(&mut Vec::new(), &mut Vec::new(), &number, &number);
            assert_eq!(quotient, Some(1));
            // Nor does one of a sum.
            let less = crate::bignum::Int { neg: true, mag: vec![1; super::WIDE + 1] };
            let sum = crate::bignum::Int { neg: false, mag: number.clone() }.add(&less);
            assert!(!sum.neg && sum.mag.len() == number.len());
        });
        assert!(ended.starts_with("{stopped,"), "{ended}");
    }

    /// A match specification goes on with what is small for thousands of steps before it asks.
    #[test]
    fn nothing_is_calculated_with_a_long_number_when_the_scope_is_stopped() {
        let ended = outcome(|h| {
            use crate::bif;
            let x = heap::make_bignum(h.process(), true, &vec![u64::MAX; super::WIDE + 1]);
            let (one, many) = (Eterm::small(1), Eterm::small(64 * (super::WIDE + 1) as i64));
            let calls = |p: &mut Process| {
                [
                    ("+", bif::add(p, x, one)),
                    ("-", bif::sub(p, x, x)),
                    ("negative", bif::neg(p, x)),
                    ("*", bif::mul(p, x, one)),
                    ("div", bif::int_div(p, x, x)),
                    ("rem", bif::rem(p, x, one)),
                    ("band", bif::bitop(p, one, x, b'&')),
                    ("bor", bif::bitop(p, x, one, b'|')),
                    ("bxor", bif::bitop(p, x, x, b'^')),
                    ("bsl", bif::bsl(p, x, one)),
                    ("bsr", bif::bsr(p, x, many)),
                    ("bnot", bif::bnot(p, x)),
                    ("abs", bif::abs(p, x)),
                ]
            };
            for (name, result) in calls(h.process()) {
                assert!(result.is_ok(), "{name}");
            }
            h.process().scope.stop();
            for (name, result) in calls(h.process()) {
                assert!(result.is_err(), "{name}");
            }
        });
        assert!(ended.starts_with("{stopped,"), "{ended}");
    }

    /// Compiled code takes what is equal to a term for what that is.
    #[test]
    fn terms_differ_where_there_is_no_room_to_compare_them() {
        let ended = outcome(|h| {
            let [a, b] = [1, 2].map(|first| {
                let mut bytes = vec![0; 1 << 14];
                bytes[0] = first;
                h.binary(&bytes)
            });
            let bits = 8 * (1 << 14);
            let [short_a, short_b] = [a, b].map(|x| heap::make_sub_binary(h.process(), x, 0, bits - 1));
            let [odd_a, odd_b] = [a, b].map(|x| heap::make_sub_binary(h.process(), x, 3, bits - 3));
            let number = [3, 4].map(|last| {
                let mut limbs = vec![1; super::WIDE + 1];
                limbs[0] = last;
                heap::make_bignum(h.process(), false, &limbs)
            });
            let pairs = [[a, b], [short_a, short_b], [odd_a, odd_b], number, [folded(h), folded(h)]];
            h.process().scope.stop();
            for [x, y] in pairs {
                assert!(!term::eq_exact(x, y) && !term::eq(x, y), "{}", term::cmp(x, y) as i8);
                assert!(term::cmp(x, y).is_ne() && term::cmp_exact(x, y).is_ne());
                assert!(term::eq_exact(x, x) && term::cmp(x, x).is_eq());
            }
        });
        assert!(ended.starts_with("{stopped,"), "{ended}");
    }

    fn call(h: &mut Proc, f: fn(&mut Process, &[Eterm]) -> BifResult, args: &[Eterm]) -> Eterm {
        f(h.process(), args).unwrap_or_else(|_| panic!("refused"))
    }

    /// What becomes of a scope whose entry function is `f`.
    fn outcome(f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
        limited_outcome(16 << 20, f)
    }

    fn limited_outcome(limit: u64, f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
        let told = std::sync::Arc::new(std::sync::Mutex::new(String::new()));
        let tell = told.clone();
        let owner = move |h: &mut Proc| {
            let entry = Entry::Rust(Some(Box::new(f)));
            open_plain(h.process(), limit, entry, Eterm::NIL);
            let down = h.receive_any(Some(Duration::from_secs(30))).expect("the scope ends");
            *tell.lock().unwrap() = down.tuple_elems()[4].to_string();
        };
        assert_eq!(spawn_and_wait(owner, SpawnOpts::default()).term, Eterm::NORMAL);
        let told = told.lock().unwrap().clone();
        told
    }

    #[test]
    fn refused_hash_stack_never_returns_a_hash_or_traps() {
        for legacy in [false, true] {
            let ended = limited_outcome(4 << 20, move |h| {
                // The first child leaves its sibling pending. Force a spill
                // large enough to require an explicit space reservation.
                let mut t = Eterm::OK;
                for _ in 0..4096 {
                    t = h.tuple(&[t, Eterm::OK]);
                }
                let held = crate::account::room() as i64 - 64 * 1024;
                crate::account::other(held);
                h.process().ctx.reds_left.set(4000);
                let result = if legacy {
                    crate::otp_hash::phash(h.process(), &[t, Eterm::small(17)])
                } else {
                    crate::otp_hash::phash2(h.process(), &[t])
                };
                crate::account::other(-held);
                assert_eq!(result, Err(crate::bif::Exc::system_limit()));
                assert!(h.process().trap.is_none());
            });
            assert_eq!(ended, "memory_exceeded");
        }
    }

    #[test]
    fn ordinary_gc_debt_allows_a_metered_walk_in_a_small_scope() {
        let ended = limited_outcome(4 << 20, |h| {
            let n = 32_768;
            let list = h.list(&vec![Eterm::OK; n]);
            let slot = h.push_root(list);
            h.process().ctx.reds_left.set(beamc_core::abi::CONTEXT_REDS);
            h.gc(true);
            let debt = h.process().ctx.reds_left.get();
            assert!(debt <= beamc_core::abi::CONTEXT_REDS - (2 * n / crate::work::GC_WORDS) as i64);
            let live = h.root(slot);
            let hash = term::hash_term(live, 0);
            assert!(h.process().ctx.reds_left.get() < debt);
            assert!(!h.process().scope.is_ending());
            h.yield_now();
            assert_eq!(term::hash_term(h.root(slot), 0), hash);
            let list = h.root(slot);
            assert_eq!(crate::bif::call_by_name(h, "erlang", "length", &[list]).unwrap(), Eterm::small(n as i64));
        });
        assert_eq!(ended, "{returned,normal}");
    }

    #[test]
    fn a_term_too_large_when_unfolded_ends_the_scope() {
        let ways: [fn(&mut Proc, Eterm); 14] = [
            |h, t| h.send(h.pid(), t),
            |h, t| assert!(!term::eq_exact(t, folded(h))),
            |h, t| assert!(term::cmp(t, folded(h)).is_ne()),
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
                call(h, crate::bif_apps::term_to_string, &[t, Eterm::UNDEFINED]);
            },
            |h, _| {
                let (text, folded) = (h.binary(b"a"), folded_text(h));
                run_re(h, text, folded, Eterm::NIL);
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
                // Every name is that of many groups.
                let pattern = format!("(?J){}|a", ["(?<a>b)"; 400].join("|"));
                let (text, pattern) = (h.binary(b"a"), h.binary(pattern.as_bytes()));
                let name = h.binary(b"a");
                let names = h.list(&vec![name; 80_000]);
                let capture = h.tuple(&[crate::atom!("capture"), names]);
                run_re(h, text, pattern, capture);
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
                h.process().ctx.reds_left.set(1);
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
