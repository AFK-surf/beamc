//! The order and the equality of terms.
//!
//! [`cmp_quick`] and [`eq_quick`] settle what is small and not deep. Where they come to more they hand over
//! what is left to a [`Comparison`], which has all that it still has to look at on a stack of its own. So
//! neither deep nor wide terms use the stack of the operating system, and it can stop after any part and go
//! on from there: within a map's keys and within a long bitstring, too.

use super::*;
use crate::bif::{set_trap, take_trap, BIF_LARGE_TERMS};
use crate::map::NodeEntries;
use crate::pieces::{Row, Run, Runs};
use crate::process::{Process, Trap};

/// A quick look goes through no more than this ([`scope::WORD`]). What is left of it is no more work to look
/// at than whether each part is large.
const QUICK: u64 = scope::WIDE as u64 * scope::WORD;
/// Bitstrings of no more bits are compared at once.
const SHORT_BITS: u64 = 8 * scope::WIDE_BYTES as u64;
/// The most words of a tuple that is looked at a word at a time first.
pub(crate) const SHORT_TUPLE: usize = 16;
/// Children compared, or steps of other work done, between two looks at whether to go on.
const STEP: usize = 256;

/// What is still to be compared. Pointers are to terms that stay where they are.
#[derive(Clone, Copy)]
enum Frame {
    /// Two terms, and whether 1 differs from 1.0 in them.
    Pair(Eterm, Eterm, bool),
    Words(Words),
    /// Two bitstrings that are the same up to a bit.
    Bits { a: Eterm, b: Eterm, from: u64 },
    /// The children of two nodes of HAMT maps that have the same places, for equality alone.
    Nodes(Words),
    /// Two flat maps of one size, more than a runtime map has: the same keys up to one.
    Keys { a: Eterm, b: Eterm, from: usize, exact: bool },
    /// The order of two terms if all that comes before is equal.
    Tie(Ordering),
    /// The question of [`Comparison::maps`] is above.
    Question,
    /// [`Comparison::maps`] has more to ask.
    Maps,
}

/// So many terms from two places on.
#[derive(Clone, Copy)]
struct Words {
    a: *const u64,
    b: *const u64,
    left: usize,
    exact: bool,
}

// SAFETY: whoever goes on with the comparison has the terms kept where they are, unchanged: as those of the process
// it is, or by what it holds of the table they are in.
unsafe impl Send for Words {}

impl Words {
    #[inline]
    fn new(a: &'static [u64], b: &'static [u64], exact: bool) -> Self {
        debug_assert_eq!(a.len(), b.len());
        Self { a: a.as_ptr(), b: b.as_ptr(), left: a.len(), exact }
    }

    #[inline]
    fn next(&mut self) -> Option<(Eterm, Eterm)> {
        self.left = self.left.checked_sub(1)?;
        // SAFETY: `left` words are there.
        unsafe {
            let pair = (Eterm(*self.a), Eterm(*self.b));
            (self.a, self.b) = (self.a.add(1), self.b.add(1));
            Some(pair)
        }
    }
}

// ------------------------------------------------------------------------------------------
// The quick look
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Quick {
    /// For equality alone, anything but [`Ordering::Equal`] says that they differ.
    Settled(Ordering),
    /// So many frames of [`Look::rest`] are to be compared, the last one last.
    Rest(u8),
}

const EQUAL: Quick = Quick::Settled(Ordering::Equal);
const UNEQUAL: Quick = Quick::Settled(Ordering::Less);

struct Look {
    room: u64,
    /// Each depth leaves two at most, and the last one itself.
    rest: [MaybeUninit<Frame>; 5],
}

impl Look {
    #[inline(always)]
    fn new() -> Self {
        Self { room: QUICK, rest: [const { MaybeUninit::uninit() }; 5] }
    }

    #[inline(always)]
    fn takes(&mut self, much: u64) -> bool {
        match self.room.checked_sub(much) {
            Some(room) => {
                self.room = room;
                true
            }
            None => false,
        }
    }

    /// Whether there is room for all of a tuple or a number: in its header the arity stands as so many times
    /// what a word counts for.
    #[inline(always)]
    fn takes_boxed(&mut self, header: u64) -> bool {
        const { assert!(scope::WORD == 1 << abi::HDR_ARITY_SHIFT) };
        self.takes(header)
    }

    #[cold]
    #[inline(never)]
    fn leave(&mut self, frame: Frame) -> Quick {
        self.rest[0].write(frame);
        Quick::Rest(1)
    }

    /// `found` of a part, after which `words` are left. They were counted, and are not gone through yet.
    #[cold]
    #[inline(never)]
    fn leave_words(&mut self, found: Quick, words: Words) -> Quick {
        match found {
            Quick::Rest(n) if words.left != 0 => {
                self.room += words.left as u64 * scope::WORD;
                self.rest[n as usize].write(Frame::Words(words));
                Quick::Rest(n + 1)
            }
            found => found,
        }
    }

    #[cold]
    #[inline(never)]
    fn leave_pair(&mut self, found: Quick, a: Eterm, b: Eterm, exact: bool) -> Quick {
        match found {
            Quick::Rest(n) => {
                self.rest[n as usize].write(Frame::Pair(a, b, exact));
                Quick::Rest(n + 1)
            }
            found => found,
        }
    }

    /// The comparison of the `n` frames left.
    fn handed(&self, n: u8, order: bool) -> Comparison {
        let mut comparison = Comparison::with(order);
        self.hand_to(&mut comparison.stack, n);
        comparison
    }

    fn hand_to(&self, stack: &mut InlineStack<Frame>, n: u8) {
        for frame in self.rest[..n as usize].iter().rev() {
            // SAFETY: the first `n` were written.
            stack.push(unsafe { frame.assume_init() });
        }
    }

    fn gone(&self) -> u64 {
        QUICK - self.room
    }

    #[cold]
    #[inline(never)]
    fn finish(&self, n: u8, order: bool) -> Ordering {
        let mut comparison = self.handed(n, order);
        let found = match scope::confined() {
            None => comparison.go_on(&mut Paced::free()),
            Some(confined) => (confined.compare)(&mut comparison, self.gone()),
        };
        // (Nobody sees what a scope that ends gives up with.)
        found.unwrap_or(Ordering::Equal)
    }

    /// What was found, or what the turn of `p` comes to where that was not all.
    #[inline(always)]
    fn settled(&self, p: &mut Process, found: Quick, order: bool) -> Option<Ordering> {
        match found {
            Quick::Settled(order) => Some(order),
            Quick::Rest(n) => self.finish_in_turns(p, n, order),
        }
    }

    /// Goes on with what the turn before was over in, or begins.
    #[cold]
    #[inline(never)]
    fn finish_in_turns(&self, p: &mut Process, n: u8, order: bool) -> Option<Ordering> {
        if let Some(mut begun) = take_trap::<Comparison>(p, BIF_LARGE_TERMS) {
            let found = begun.go_on(Turn::new(p).walk());
            if found.is_none() {
                p.put_trap(Trap { bif: BIF_LARGE_TERMS, state: begun, within: None });
            }
            return found;
        }
        let mut comparison = self.handed(n, order);
        let mut turn = Turn::new(p);
        turn.walk().took(self.gone());
        let found = comparison.go_on(turn.walk());
        drop(turn);
        if found.is_none() {
            set_trap(p, BIF_LARGE_TERMS, comparison);
        }
        found
    }
}

/// [`Comparison::go_on`] in a scope with a limit, by whoever cannot stop and come back.
pub(crate) fn compare_metered(comparison: &mut Comparison, gone: u64) -> Option<Ordering> {
    comparison.go_on(Meter::having_gone(gone).paced())
}

/// [`cmp_quick`] and [`eq_quick`] for all but compiled code, which has them where it asks.
#[inline(never)]
fn cmp_look(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    cmp_quick::<2>(a, b, exact, look)
}

#[inline(never)]
fn eq_look(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    eq_quick::<2>(a, b, exact, look)
}

pub(super) fn order(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    let mut look = Look::new();
    match cmp_look(a, b, exact, &mut look) {
        Quick::Settled(order) => order,
        Quick::Rest(n) => look.finish(n, true),
    }
}

pub(super) fn equal(a: Eterm, b: Eterm, exact: bool) -> bool {
    let mut look = Look::new();
    match eq_look(a, b, exact, &mut look) {
        Quick::Settled(order) => order == Ordering::Equal,
        Quick::Rest(n) => look.finish(n, false) == Ordering::Equal,
    }
}

/// Whether two are equal of which one is a tuple, by their words. `None` if those do not tell.
#[inline(always)]
fn equal_short(a: Eterm, b: Eterm) -> Option<bool> {
    if !a.is_boxed() || !b.is_boxed() || header_subtag(a.header()) != abi::HDR_TUPLE {
        return None;
    }
    if b.header() != a.header() {
        return Some(false);
    }
    let arity = a.arity();
    match (0..arity.min(SHORT_TUPLE)).find(|&i| a.word(i) != b.word(i)) {
        None => (arity <= SHORT_TUPLE).then_some(true),
        Some(i) => (a.word_term(i).is_immed() && b.word_term(i).is_immed()).then_some(false),
    }
}

impl Process {
    /// The order of two terms. `None` if the turn is over before that is known: the builtin that asks gives it up,
    /// which leaves the comparison where it is ([`Process::put_trap`]), and asks for the same again.
    #[inline]
    pub(crate) fn compare(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<Ordering> {
        let mut look = Look::new();
        let found = cmp_look(a, b, exact, &mut look);
        look.settled(self, found, true)
    }

    /// The same for whether they are equal.
    #[inline]
    pub(crate) fn equal(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        let is_told = |t: Eterm| if exact { t.is_word_only_immed() } else { t.is_atom() };
        if is_told(a) || is_told(b) || a.is_immed() && b.is_immed() {
            return Some(false);
        }
        self.equal_open(a, b, exact)
    }

    /// The same of two that may have to be opened. (Short tuples that differ in a word are what is looked for in most
    /// lists, and take no call from here.)
    #[inline(never)]
    fn equal_open(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<bool> {
        equal_short(a, b).or_else(|| self.equal_look(a, b, exact))
    }

    #[inline(never)]
    fn equal_look(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<bool> {
        let mut look = Look::new();
        let found = eq_look(a, b, exact, &mut look);
        look.settled(self, found, false).map(Ordering::is_eq)
    }

    /// [`Process::compare`] and [`Process::equal`] for compiled code.
    #[cfg(not(target_arch = "wasm32"))]
    #[inline(always)]
    pub(crate) fn compare_here(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<Ordering> {
        let mut look = Look::new();
        let found = cmp_quick::<2>(a, b, exact, &mut look);
        look.settled(self, found, true)
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[inline(always)]
    pub(crate) fn equal_here(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<bool> {
        let mut look = Look::new();
        let found = eq_quick::<2>(a, b, exact, &mut look);
        look.settled(self, found, false).map(Ordering::is_eq)
    }
}

/// The order of two terms if a quick look settles it.
#[inline]
pub(crate) fn order_at_a_look(a: Eterm, b: Eterm, exact: bool) -> Option<Ordering> {
    match cmp_look(a, b, exact, &mut Look::new()) {
        Quick::Settled(order) => Some(order),
        Quick::Rest(_) => None,
    }
}

/// The same for whether they are equal.
#[inline]
pub(crate) fn equal_at_a_look(a: Eterm, b: Eterm, exact: bool) -> Option<bool> {
    match eq_look(a, b, exact, &mut Look::new()) {
        Quick::Settled(order) => Some(order == Ordering::Equal),
        Quick::Rest(_) => None,
    }
}

/// Quick looks that go through no more than a fixed amount together, for what has to know something of more than
/// one term. `None` where a look does not settle it, or once the amount is gone through.
pub(crate) struct Glance {
    look: Look,
}

/// A sixtieth of a turn.
const GLANCE: u64 = 16 * QUICK;

impl Glance {
    #[inline]
    pub(crate) fn new() -> Self {
        Self { look: Look { room: GLANCE, ..Look::new() } }
    }

    /// Whether so many words more may be gone through.
    #[inline]
    pub(crate) fn takes(&mut self, words: usize) -> bool {
        self.look.takes((words as u64).saturating_mul(scope::WORD))
    }

    #[inline]
    pub(crate) fn equal(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<bool> {
        match eq_look(a, b, exact, &mut self.look) {
            Quick::Settled(order) => Some(order == Ordering::Equal),
            Quick::Rest(_) => None,
        }
    }

    #[inline]
    pub(crate) fn order(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<Ordering> {
        match cmp_look(a, b, exact, &mut self.look) {
            Quick::Settled(order) => Some(order),
            Quick::Rest(_) => None,
        }
    }

    /// [`Glance::equal`] of terms of any depth.
    #[inline(always)]
    pub(crate) fn equal_deep(&mut self, a: Eterm, b: Eterm) -> Option<bool> {
        match eq_look(a, b, true, &mut self.look) {
            Quick::Settled(order) => Some(order == Ordering::Equal),
            Quick::Rest(n) => self.equal_rest(n),
        }
    }

    /// Whether the `n` frames left are equal, with a quick look at each that is the last one of the one before.
    #[inline(never)]
    fn equal_rest(&mut self, mut n: u8) -> Option<bool> {
        let mut before = None;
        while n == 1 {
            // SAFETY: the first `n` were written.
            let Frame::Pair(a, b, exact) = (unsafe { self.look.rest[0].assume_init() }) else { break };
            if before.replace((a, b)) == Some((a, b)) {
                break;
            }
            match eq_look(a, b, exact, &mut self.look) {
                Quick::Settled(order) => return Some(order == Ordering::Equal),
                Quick::Rest(left) => n = left,
            }
        }
        let mut comparison = self.look.handed(n, false);
        self.go_on(|walk| comparison.go_on(walk)).map(Ordering::is_eq)
    }

    /// What `go` comes to if there is room for it.
    #[cold]
    #[inline(never)]
    pub(super) fn go_on<T>(&mut self, go: impl FnOnce(&mut Paced) -> Option<T>) -> Option<T> {
        let mut few = Paced::new((self.look.room / scope::WORD) as usize);
        let found = go(&mut few);
        self.look.room = few.rest() as u64 * scope::WORD;
        found
    }

    /// What is left to go through ([`scope::WORD`]).
    #[inline(always)]
    pub(super) fn room(&mut self) -> &mut u64 {
        &mut self.look.room
    }

    /// So many of the words that were to be gone through were not.
    pub(crate) fn spare(&mut self, words: usize) {
        self.look.room += words as u64 * scope::WORD;
    }

    /// How much was gone through ([`scope::WORD`]).
    pub(crate) fn gone(&self) -> u64 {
        GLANCE - self.look.room
    }

    /// Charges `p` for what was gone through, unless that is as little as any call may cost.
    #[inline(always)]
    pub(crate) fn settle(&self, p: &mut Process) {
        if self.look.room <= GLANCE - scope::PER_RED {
            self.charge(p);
        }
    }

    #[cold]
    #[inline(never)]
    fn charge(&self, p: &mut Process) {
        crate::bif::charge(p, (self.gone() / scope::PER_RED) as i64);
    }
}

#[inline(always)]
fn is_bitstring(subtag: u64) -> bool {
    matches!(subtag, abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN)
}

/// The order of two terms that are small and not deep, as those that are keys in a table are.
#[inline(always)]
fn cmp_quick<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    if a.0 == b.0 {
        return EQUAL;
    }
    if a.is_small() && b.is_small() {
        return Quick::Settled(a.small_value().cmp(&b.small_value()));
    }
    if a.is_atom() && b.is_atom() {
        return Quick::Settled(cmp_atoms(a, b));
    }
    if a.is_boxed() && b.is_boxed() {
        let (ha, hb) = (a.header(), b.header());
        let (ta, tb) = (header_subtag(ha), header_subtag(hb));
        if ta == abi::HDR_TUPLE && tb == abi::HDR_TUPLE {
            let order = header_arity(ha).cmp(&header_arity(hb));
            if order != Ordering::Equal {
                return Quick::Settled(order);
            }
            if DEPTH > 0 && look.takes_boxed(ha) {
                let mut words = Words::new(a.payload(), b.payload(), exact);
                while let Some((x, y)) = words.next() {
                    let found = match DEPTH {
                        2 => cmp_nested::<1>(x, y, exact, look),
                        _ => cmp_nested::<0>(x, y, exact, look),
                    };
                    if found != EQUAL {
                        return if let Quick::Settled(_) = found { found } else { look.leave_words(found, words) };
                    }
                }
                return EQUAL;
            }
        } else if is_bitstring(ta) && is_bitstring(tb) {
            return cmp_quick_bits(a, b, exact, look);
        }
    } else if a.is_cons() && b.is_cons() {
        return match DEPTH {
            2 => cmp_quick_list::<1>(a, b, exact, look),
            1 => cmp_quick_list::<0>(a, b, exact, look),
            _ => look.leave(Frame::Pair(a, b, exact)),
        };
    }
    cmp_other(a, b, exact, look)
}

/// [`cmp_quick`] of what is within another term: it is there once for each depth.
#[inline(always)]
fn cmp_nested<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    #[inline(never)]
    fn opened<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
        cmp_quick::<DEPTH>(a, b, exact, look)
    }
    if a == b {
        return EQUAL;
    }
    if a.is_small() && b.is_small() {
        return Quick::Settled(a.small_value().cmp(&b.small_value()));
    }
    opened::<DEPTH>(a, b, exact, look)
}

#[inline(never)]
fn cmp_quick_bits(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    if let (Some(x), Some(y)) = (crate::binary::as_bytes(a), crate::binary::as_bytes(b)) {
        let common = x.len().min(y.len());
        if !look.takes(common as u64) {
            return look.leave(Frame::Pair(a, b, exact));
        }
        return Quick::Settled(x[..common].cmp(&y[..common]).then(x.len().cmp(&y.len())));
    }
    let bits = crate::binary::Pair::new(a, b);
    if look.takes(bits.time()) { Quick::Settled(bits.order()) } else { look.leave(Frame::Pair(a, b, exact)) }
}

fn cmp_quick_list<const DEPTH: usize>(mut a: Eterm, mut b: Eterm, exact: bool, look: &mut Look) -> Quick {
    while a.is_cons() && b.is_cons() {
        if a == b {
            return EQUAL;
        }
        if !look.takes(2 * scope::WORD) {
            return look.leave(Frame::Pair(a, b, exact));
        }
        let (x, y) = (a.head(), b.head());
        (a, b) = (a.tail(), b.tail());
        if x != y {
            let found = cmp_nested::<DEPTH>(x, y, exact, look);
            if found != EQUAL {
                return look.leave_pair(found, a, b, exact);
            }
        }
    }
    cmp_nested::<DEPTH>(a, b, exact, look)
}

#[inline(never)]
fn cmp_other(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    let is_large = |t: Eterm| t.is_boxed() && matches!(t.subtag(), abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG);
    if is_large(a) && is_large(b) && !look.takes(a.arity().min(b.arity()) as u64 * scope::WORD) {
        return look.leave(Frame::Pair(a, b, exact));
    }
    match cmp_leaf(a, b, exact, true, &mut Paced::free()) {
        Some(order) => Quick::Settled(order),
        None => look.leave(Frame::Pair(a, b, exact)),
    }
}

/// Whether two terms are equal that are small and not deep, without a look at what class each is of.
#[inline(always)]
fn eq_quick<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    let settled = |equal| if equal { EQUAL } else { UNEQUAL };
    if a == b {
        return EQUAL;
    }
    if (a.0 ^ b.0) & abi::TAG_PRIMARY_MASK != 0 {
        let (boxed, other) = if a.is_boxed() { (a, b) } else { (b, a) };
        if !boxed.is_boxed() {
            return UNEQUAL;
        }
        // Local and external encodings can denote the same pid or port.
        if other.is_local_pid() {
            return settled(boxed.has_subtag(abi::HDR_EXT_PID) && cmp_ident(a, b, TermClass::Pid) == Ordering::Equal);
        }
        if other.is_local_port() {
            return settled(boxed.has_subtag(abi::HDR_EXT_PORT) && cmp_ident(a, b, TermClass::Port) == Ordering::Equal);
        }
        return settled(
            !exact && other.is_small() && boxed.has_subtag(abi::HDR_FLOAT) && cmp_numbers(a, b, false) == Ordering::Equal,
        );
    }
    if a.is_immed() {
        return UNEQUAL;
    }
    if !a.is_boxed() {
        return match DEPTH {
            2 => eq_quick_list::<1>(a, b, exact, look),
            1 => eq_quick_list::<0>(a, b, exact, look),
            _ => look.leave(Frame::Pair(a, b, exact)),
        };
    }

    let (ha, hb) = (a.header(), b.header());
    let ta = header_subtag(ha);
    if ta == abi::HDR_TUPLE {
        if ha != hb {
            return UNEQUAL;
        }
        if DEPTH == 0 || !look.takes_boxed(ha) {
            return look.leave(Frame::Pair(a, b, exact));
        }
        return match DEPTH {
            2 => eq_quick_words::<1>(Words::new(a.payload(), b.payload(), exact), look),
            _ => eq_quick_words::<0>(Words::new(a.payload(), b.payload(), exact), look),
        };
    }
    let tb = header_subtag(hb);
    if is_bitstring(ta) {
        return if is_bitstring(tb) { eq_quick_bits(a, b, look) } else { UNEQUAL };
    }
    if ta != tb {
        let is_ref = |tag| matches!(tag, abi::HDR_REF | abi::HDR_EXT_REF | abi::HDR_RESOURCE_BIN);
        if is_ref(ta) && is_ref(tb) {
            return settled(cmp_ident(a, b, TermClass::Ref) == Ordering::Equal);
        }
        let is_integer = |tag| matches!(tag, abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG);
        let numeric = (ta == abi::HDR_FLOAT && is_integer(tb)) || (tb == abi::HDR_FLOAT && is_integer(ta));
        return settled(!exact && numeric && cmp_numbers(a, b, false) == Ordering::Equal);
    }
    match ta {
        abi::HDR_FLOAT => {
            let (x, y) = (a.float_value(), b.float_value());
            settled(if exact { x.to_bits() == y.to_bits() } else { x == y || (x.is_nan() && y.is_nan() && x.to_bits() == y.to_bits()) })
        }
        abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG if ha != hb => UNEQUAL,
        abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG if look.takes_boxed(ha) => settled(a.payload() == b.payload()),
        // The other payload word is alias routing state, independent of identity.
        abi::HDR_REF if header_arity(ha) == 2 && header_arity(hb) == 2 => settled(a.word(0) == b.word(0)),
        abi::HDR_REF => settled(cmp_ref_words(local_ref_words(a), local_ref_words(b)) == Ordering::Equal),
        abi::HDR_MAP if DEPTH == 2 => eq_quick_map::<1>(a, b, exact, look),
        abi::HDR_MAP if DEPTH == 1 => eq_quick_map::<0>(a, b, exact, look),
        _ => look.leave(Frame::Pair(a, b, exact)),
    }
}

/// [`eq_quick`] of what is within another term: it is there once for each depth.
#[inline(always)]
fn eq_nested<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    #[inline(never)]
    fn opened<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
        eq_quick::<DEPTH>(a, b, exact, look)
    }
    if a.is_immed() && b.is_immed() {
        return if a == b { EQUAL } else { UNEQUAL };
    }
    opened::<DEPTH>(a, b, exact, look)
}

#[inline(never)]
fn eq_quick_bits(a: Eterm, b: Eterm, look: &mut Look) -> Quick {
    let settled = |equal| if equal { EQUAL } else { UNEQUAL };
    if let (Some(x), Some(y)) = (crate::binary::as_bytes(a), crate::binary::as_bytes(b)) {
        if x.len() != y.len() {
            return UNEQUAL;
        }
        return if look.takes(x.len() as u64) { settled(x == y) } else { look.leave(Frame::Bits { a, b, from: 0 }) };
    }
    if crate::binary::bit_size(a) != crate::binary::bit_size(b) {
        return UNEQUAL;
    }
    let bits = crate::binary::Pair::new(a, b);
    if look.takes(bits.time()) { settled(bits.same()) } else { look.leave(Frame::Bits { a, b, from: 0 }) }
}

#[inline(always)]
fn eq_quick_words<const DEPTH: usize>(mut words: Words, look: &mut Look) -> Quick {
    while let Some((x, y)) = words.next() {
        if x == y {
            continue;
        }
        let found = eq_nested::<DEPTH>(x, y, words.exact, look);
        if found != EQUAL {
            return if found == UNEQUAL { found } else { look.leave_words(found, words) };
        }
    }
    EQUAL
}

fn eq_quick_list<const DEPTH: usize>(mut a: Eterm, mut b: Eterm, exact: bool, look: &mut Look) -> Quick {
    // (Apart from `look`, so that it is not written for each element.)
    let mut room = look.room;
    while a.is_cons() && b.is_cons() {
        if a == b {
            look.room = room;
            return EQUAL;
        }
        if room < 2 * scope::WORD {
            look.room = room;
            return look.leave(Frame::Pair(a, b, exact));
        }
        room -= 2 * scope::WORD;
        let (x, y) = (a.head(), b.head());
        (a, b) = (a.tail(), b.tail());
        if x != y {
            look.room = room;
            let found = eq_nested::<DEPTH>(x, y, exact, look);
            if found != EQUAL {
                return if found == UNEQUAL { found } else { look.leave_pair(found, a, b, exact) };
            }
            room = look.room;
        }
    }
    look.room = room;
    if a == b { EQUAL } else { eq_nested::<DEPTH>(a, b, exact, look) }
}

fn eq_quick_map<const DEPTH: usize>(a: Eterm, b: Eterm, exact: bool, look: &mut Look) -> Quick {
    let (Some((ka, va)), Some((kb, vb))) = (crate::map::flat_parts(a), crate::map::flat_parts(b)) else {
        return look.leave(Frame::Pair(a, b, exact));
    };
    if ka.len() != kb.len() {
        return UNEQUAL;
    }
    if ka.len() > crate::map::FLAT_MAX || !look.takes(2 * ka.len() as u64 * scope::WORD) {
        return look.leave(Frame::Pair(a, b, exact));
    }
    let room = look.room;
    let found = eq_quick_words::<DEPTH>(Words::new(ka, kb, true), look);
    if found != EQUAL {
        if found == UNEQUAL && crate::map::has_ordered_flat_parts(a) && crate::map::has_ordered_flat_parts(b) {
            return UNEQUAL;
        }
        // The keys may be the same in another order.
        look.room = room + 2 * ka.len() as u64 * scope::WORD;
        return look.leave(Frame::Pair(a, b, exact));
    }
    eq_quick_words::<DEPTH>(Words::new(va, vb, exact), look)
}

/// The order of two terms that need not be opened; `None` if both are containers of one class, or long
/// bitstrings.
#[inline]
fn cmp_leaf(a: Eterm, b: Eterm, exact: bool, order: bool, walk: &mut Paced) -> Option<Ordering> {
    if a.is_small() && b.is_small() {
        return Some(a.small_value().cmp(&b.small_value()));
    }
    let class = a.class();
    let other = b.class();
    if class != other {
        return Some(class.cmp(&other));
    }
    Some(match class {
        TermClass::Number => {
            if a.is_boxed() && b.is_boxed() {
                walk.words(a.arity().min(b.arity()));
            }
            cmp_numbers(a, b, exact)
        }
        TermClass::Atom => cmp_atoms(a, b),
        TermClass::Nil => Ordering::Equal,
        TermClass::Pid | TermClass::Port | TermClass::Ref => cmp_ident(a, b, class),
        TermClass::Bitstring => {
            let sizes = crate::binary::bit_size(a).cmp(&crate::binary::bit_size(b));
            if !order && sizes != Ordering::Equal {
                return Some(sizes);
            }
            let bits = crate::binary::Pair::new(a, b);
            if bits.common() > SHORT_BITS {
                return None;
            }
            walk.took_bits(bits.common(), bits.by_the_byte());
            bits.order()
        }
        _ => return None,
    })
}

// ------------------------------------------------------------------------------------------
// The comparison of what is large or deep
// ------------------------------------------------------------------------------------------

/// A comparison that has gone some way.
pub(crate) struct Comparison {
    stack: InlineStack<Frame>,
    /// The maps whose keys are being put in order, each within a key or a value of the one before.
    maps: Row<Maps>,
    theirs: Theirs,
    /// Which one comes first is asked for, and not only whether they are equal.
    order: bool,
}

impl Comparison {
    fn with(order: bool) -> Self {
        Self { stack: InlineStack::new(), maps: Row::new(), theirs: Theirs::new(), order }
    }

    /// Of `a` and `b`, whose order is asked for.
    pub(crate) fn of(a: Eterm, b: Eterm, exact: bool) -> Self {
        let mut comparison = Self::with(true);
        comparison.stack.push(Frame::Pair(a, b, exact));
        comparison
    }

    /// The same if only that is asked for.
    pub(crate) fn whether_equal(a: Eterm, b: Eterm, exact: bool) -> Self {
        Self { order: false, ..Self::of(a, b, exact) }
    }

    /// The order of the terms, or, if only that was asked for, something other than [`Ordering::Equal`] if they
    /// are not equal. `None` if `walk` stops before that is known: the next one goes on from there.
    pub(crate) fn go_on(&mut self, walk: &mut Paced) -> Option<Ordering> {
        while walk.more() {
            let Some(frame) = self.stack.pop() else {
                return Some(Ordering::Equal);
            };
            let mut found = self.open(frame, walk);
            while found != Ordering::Equal {
                // It answers the question of the maps, of which nothing else is left to be compared.
                let Some(maps) = self.maps.last() else { return Some(found) };
                self.stack.truncate(maps.asked_at);
                found = self.answer(found, walk);
            }
        }
        None
    }

    /// Compares what `frame` says, to its end or up to where something else comes first, or `walk` stops:
    /// the rest is then on the stack.
    fn open(&mut self, mut frame: Frame, walk: &mut Paced) -> Ordering {
        // (Within the maps each question is one of order.)
        let order = self.order || self.maps.last().is_some();
        loop {
            if !walk.more() {
                self.stack.push(frame);
                return Ordering::Equal;
            }
            // Two terms of one class, to be opened.
            let (a, b, exact) = match frame {
                Frame::Pair(a, b, exact) => {
                    if a == b {
                        return Ordering::Equal;
                    }
                    if let Some(found) = cmp_leaf(a, b, exact, order, walk) {
                        return found;
                    }
                    (a, b, exact)
                }
                Frame::Words(mut words) => {
                    let most = words.left;
                    let end = most.saturating_sub(STEP);
                    let mut child = None;
                    while words.left != end {
                        let Some((x, y)) = words.next() else { break };
                        if x == y {
                            continue;
                        }
                        match cmp_leaf(x, y, words.exact, order, walk) {
                            Some(Ordering::Equal) => {}
                            Some(found) => {
                                walk.words(most - words.left);
                                return found;
                            }
                            None => {
                                child = Some((x, y, words.exact));
                                break;
                            }
                        }
                    }
                    walk.words(most - words.left);
                    match child {
                        Some(child) => {
                            if words.left != 0 {
                                self.stack.push(Frame::Words(words));
                            }
                            child
                        }
                        None if words.left == 0 => return Ordering::Equal,
                        None => {
                            frame = Frame::Words(words);
                            continue;
                        }
                    }
                }
                Frame::Bits { a, b, from } => {
                    let bits = crate::binary::Pair::new(a, b);
                    // They begin short, for what differs early to count for little.
                    let n = (bits.common() - from).min(from.clamp(SHORT_BITS, scope::STRETCH_BITS));
                    walk.took_bits(n, bits.by_the_byte());
                    let found = bits.order_of(from, n);
                    if found != Ordering::Equal || from + n == bits.common() {
                        return found.then_with(|| bits.sizes());
                    }
                    frame = Frame::Bits { a, b, from: from + n };
                    continue;
                }
                Frame::Nodes(mut nodes) => {
                    let Some((x, y)) = nodes.next() else {
                        return Ordering::Equal;
                    };
                    walk.words(2);
                    if x == y {
                        frame = Frame::Nodes(nodes);
                        continue;
                    }
                    if nodes.left != 0 {
                        self.stack.push(Frame::Nodes(nodes));
                    }
                    if x.is_cons() && y.is_cons() {
                        self.push_pair(x.tail(), y.tail(), nodes.exact);
                        frame = Frame::Pair(x.head(), y.head(), true);
                        continue;
                    }
                    if x.is_cons() || y.is_cons() || !crate::map::is_alike(x, y) {
                        return Ordering::Less;
                    }
                    match self.open_nodes(x, y, nodes.exact) {
                        Some(next) => {
                            frame = next;
                            continue;
                        }
                        None => return self.ask(walk),
                    }
                }
                Frame::Keys { a, b, from, exact } => match self.open_keys(a, b, from, exact, walk) {
                    Some(next) => {
                        frame = next;
                        continue;
                    }
                    None => return self.ask(walk),
                },
                Frame::Tie(order) => return order,
                Frame::Question => return self.answer(Ordering::Equal, walk),
                Frame::Maps => return self.ask(walk),
            };
            walk.words(1);
            frame = match a.class() {
                TermClass::List => match self.open_list(a, b, exact, order, walk) {
                    Ok(next) => next,
                    Err(found) => return found,
                },
                TermClass::Tuple => {
                    let (ea, eb) = (a.payload(), b.payload());
                    if ea.len() != eb.len() {
                        return ea.len().cmp(&eb.len());
                    }
                    Frame::Words(Words::new(ea, eb, exact))
                }
                TermClass::Bitstring => Frame::Bits { a, b, from: 0 },
                TermClass::Map => match self.open_map(a, b, exact, order, walk) {
                    Ok(Some(next)) => next,
                    Ok(None) => return self.ask(walk),
                    Err(found) => return found,
                },
                TermClass::Record => {
                    let found = crate::record::cmp_definitions(a, b, cmp_atoms);
                    if found != Ordering::Equal {
                        return found;
                    }
                    let (va, vb) = (crate::record::values(a), crate::record::values(b));
                    walk.words(va.len());
                    Frame::Words(Words::new(va, vb, exact))
                }
                _ => match self.open_fun(a, b, exact) {
                    Ok(next) => next,
                    Err(found) => return found,
                },
            };
        }
    }

    #[inline]
    fn push_pair(&mut self, a: Eterm, b: Eterm, exact: bool) {
        if a != b {
            self.stack.push(Frame::Pair(a, b, exact));
        }
    }

    /// Goes along two lists up to elements that have to be opened.
    fn open_list(&mut self, mut a: Eterm, mut b: Eterm, exact: bool, order: bool, walk: &mut Paced) -> Result<Frame, Ordering> {
        for n in 1..=STEP {
            let (x, y) = (a.head(), b.head());
            (a, b) = (a.tail(), b.tail());
            if x != y {
                match cmp_leaf(x, y, exact, order, walk) {
                    Some(Ordering::Equal) => {}
                    Some(found) => {
                        walk.words(2 * n);
                        return Err(found);
                    }
                    None => {
                        walk.words(2 * n);
                        self.push_pair(a, b, exact);
                        return Ok(Frame::Pair(x, y, exact));
                    }
                }
            }
            if a == b || !a.is_cons() || !b.is_cons() {
                walk.words(2 * n);
                return Ok(Frame::Pair(a, b, exact));
            }
        }
        walk.words(2 * STEP);
        Ok(Frame::Pair(a, b, exact))
    }

    /// `Ok(None)` if the keys have to be put in order first.
    fn open_map(&mut self, a: Eterm, b: Eterm, exact: bool, order: bool, walk: &mut Paced) -> Result<Option<Frame>, Ordering> {
        let (na, nb) = (crate::map::size(a), crate::map::size(b));
        if na != nb {
            return Err(na.cmp(&nb));
        }
        if let (Some((ka, va)), Some((kb, vb))) = (crate::map::flat_parts(a), crate::map::flat_parts(b)) {
            if na > crate::map::FLAT_MAX {
                if !order || crate::map::is_in_order(a) && crate::map::is_in_order(b) {
                    return Ok(Some(Frame::Keys { a, b, from: 0, exact }));
                }
                self.sort(a, b, exact);
                return Ok(None);
            }
            walk.words(na);
            if !order && ka == kb {
                return Ok(Some(Frame::Words(Words::new(va, vb, exact))));
            }
            if crate::map::has_ordered_flat_parts(a) && crate::map::has_ordered_flat_parts(b) {
                self.stack.push(Frame::Words(Words::new(va, vb, exact)));
                return Ok(Some(Frame::Words(Words::new(ka, kb, true))));
            }
        } else if crate::map::is_hamt(a) && crate::map::is_hamt(b) {
            if order {
                let first = First::new(a, b, &mut self.theirs.items);
                self.within(MapsWork::First(first), exact);
                return Ok(None);
            }
            if !crate::map::is_alike(a, b) {
                return Err(Ordering::Less);
            }
            return Ok(self.open_nodes(a, b, exact));
        } else if !order && (crate::map::is_hamt(a) || crate::map::is_hamt(b)) {
            // (Which one comes first does not matter.)
            let (flat, tree) = if crate::map::is_hamt(a) { (b, a) } else { (a, b) };
            if let Some((keys, values)) = crate::map::flat_parts(flat) {
                self.within(MapsWork::Found(Found { keys, values, tree, state: Finding::Key }), exact);
                return Ok(None);
            }
        }
        self.sort(a, b, exact);
        Ok(None)
    }

    /// Looks whether two large flat maps have the same keys, one by one, as those have of which one was made of the
    /// other.
    fn open_keys(&mut self, a: Eterm, b: Eterm, from: usize, exact: bool, walk: &mut Paced) -> Option<Frame> {
        let ((ka, va), (kb, vb)) = (crate::map::flat_parts(a)?, crate::map::flat_parts(b)?);
        let to = ka.len().min(from + STEP);
        walk.words(to - from);
        if ka[from..to] == kb[from..to] {
            return Some(if to == ka.len() { Frame::Words(Words::new(va, vb, exact)) } else { Frame::Keys { a, b, from: to, exact } });
        }
        if crate::map::is_in_order(a) && crate::map::is_in_order(b) {
            self.stack.push(Frame::Words(Words::new(va, vb, exact)));
            return Some(Frame::Words(Words::new(&ka[from..], &kb[from..], true)));
        }
        self.sort(a, b, exact);
        None
    }

    /// Two nodes that have the same places. The entries of a bucket are in no order.
    fn open_nodes(&mut self, a: Eterm, b: Eterm, exact: bool) -> Option<Frame> {
        match (crate::map::node_entries(a), crate::map::node_entries(b)) {
            (NodeEntries::Children(xs), NodeEntries::Children(ys)) => Some(Frame::Nodes(Words::new(xs, ys, exact))),
            _ => {
                self.sort(a, b, exact);
                None
            }
        }
    }

    fn open_fun(&mut self, a: Eterm, b: Eterm, exact: bool) -> Result<Frame, Ordering> {
        match (a.subtag() == abi::HDR_EXPORT, b.subtag() == abi::HDR_EXPORT) {
            (true, true) => return Ok(Frame::Words(Words::new(a.payload(), b.payload(), exact))),
            // OTP `erts/emulator/beam/utils.c`: local closures precede external funs.
            (true, false) => return Err(Ordering::Greater),
            (false, true) => return Err(Ordering::Less),
            (false, false) => {}
        }
        // OTP `erts/emulator/beam/utils.c`:
        // - non-exact (`cmp` / `==`): module -> old_index -> old_uniq -> num_free -> env
        // - exact (`cmp_exact` / `=:=`, map keys): env first, then 16B `uniq` / `arity` tie-break.
        let (pa, pb) = (a.word(0) as *const FunEntry, b.word(0) as *const FunEntry);
        // SAFETY: a fun points to its entry in the program.
        let (fa, fb) = unsafe { (&*pa, &*pb) };
        let found = cmp_atoms(Eterm(fa.module), Eterm(fb.module))
            .then(fa.index.cmp(&fb.index))
            .then(fa.uniq.cmp(&fb.uniq))
            .then(a.arity().cmp(&b.arity()));
        if found != Ordering::Equal {
            return Err(found);
        }
        if exact && pa != pb {
            let tie = crate::program::fun_entry_uniq16(fa).cmp(&crate::program::fun_entry_uniq16(fb)).then(fa.arity.cmp(&fb.arity));
            if tie != Ordering::Equal {
                self.stack.push(Frame::Tie(tie));
            }
        }
        Ok(Frame::Words(Words::new(&a.payload()[1..], &b.payload()[1..], exact)))
    }

    // --- Maps whose keys are in no order ---

    fn within(&mut self, work: MapsWork, exact: bool) {
        self.maps.push(Maps { work, exact, asked_at: 0 });
    }

    fn sort(&mut self, a: Eterm, b: Eterm, exact: bool) {
        let sorted = Sorted::new(a, b, &mut self.theirs.entries);
        self.within(MapsWork::Sorted(sorted), exact);
    }

    fn answer(&mut self, found: Ordering, walk: &mut Paced) -> Ordering {
        if let Some(maps) = self.maps.last_mut() {
            maps.answer(found, &mut self.theirs);
        }
        self.ask(walk)
    }

    /// Lets the innermost maps ask until something has to be opened, or they know their order.
    fn ask(&mut self, walk: &mut Paced) -> Ordering {
        while let Some(maps) = self.maps.last_mut() {
            if !walk.more() {
                self.stack.push(Frame::Maps);
                break;
            }
            match maps.next(&mut self.theirs) {
                MapsStep::Ask(a, b, exact) => {
                    let mut look = Look::new();
                    let found = cmp_look(a, b, exact, &mut look);
                    let much = look.gone() + 2 * scope::WORD;
                    walk.took(much);
                    match found {
                        Quick::Settled(found) => maps.answer(found, &mut self.theirs),
                        Quick::Rest(n) => {
                            maps.asked_at = self.stack.len();
                            self.stack.push(Frame::Question);
                            look.hand_to(&mut self.stack, n);
                            break;
                        }
                    }
                }
                MapsStep::Took(words) => {
                    walk.words(2 + words);
                }
                // (It goes through something of the key itself, however little there is time for.)
                MapsStep::Hash => maps.hash(&mut self.theirs.hashing, walk),
                MapsStep::Done(found) => {
                    if let Some(Maps { work: MapsWork::Sorted(sorted), .. }) = self.maps.pop() {
                        sorted.done(&mut self.theirs.entries);
                    }
                    return found;
                }
            }
        }
        Ordering::Equal
    }
}

/// What all the [`Maps`] of a comparison have together, so that nothing has to be given back for each of them.
struct Theirs {
    /// The entries, and what is still to be gone through of them: of the innermost maps last.
    entries: Runs<[u64; 2]>,
    items: Row<Item>,
    /// Of the key that a [`Finding::Hash`] is about.
    hashing: Option<Box<Hashing>>,
    /// Those of a [`Side`] that are still to be taken. Before all are there it asks for nothing: so it is only one.
    to_come: crate::map::Entries,
}

impl Theirs {
    fn new() -> Self {
        Self { entries: Runs::new(), items: Row::new(), hashing: None, to_come: crate::map::Entries::Empty }
    }
}

/// Two maps of one size of which not both have their keys in order, or two nodes of theirs.
struct Maps {
    work: MapsWork,
    /// How much was on the stack before what it asked for last.
    asked_at: usize,
    /// Whether 1 differs from 1.0 in the values. In keys it does.
    exact: bool,
}

// (All are in one piece of memory.)
#[allow(clippy::large_enum_variant)]
enum MapsWork {
    Sorted(Sorted),
    First(First),
    Found(Found),
}

enum MapsStep {
    Ask(Eterm, Eterm, bool),
    /// Something else was done that took the time of so many words.
    Took(usize),
    /// A key has to be hashed ([`Maps::hash`]).
    Hash,
    Done(Ordering),
}

impl Maps {
    fn next(&mut self, theirs: &mut Theirs) -> MapsStep {
        match &mut self.work {
            MapsWork::Sorted(sorted) => sorted.next(self.exact, theirs),
            MapsWork::First(first) => first.next(self.exact, &mut theirs.items),
            MapsWork::Found(found) => found.next(self.exact, &mut theirs.hashing),
        }
    }

    fn answer(&mut self, found: Ordering, theirs: &mut Theirs) {
        match &mut self.work {
            MapsWork::Sorted(sorted) => sorted.answer(found, &mut theirs.entries),
            MapsWork::First(first) => first.answer(found, &mut theirs.items),
            MapsWork::Found(finding) => finding.answer(found),
        }
    }

    fn hash(&mut self, hashing: &mut Option<Box<Hashing>>, walk: &mut Paced) {
        if let (MapsWork::Found(Found { tree, state, .. }), Some(open)) = (&mut self.work, &mut *hashing) {
            if let Some(hash) = open.go_on(walk) {
                *state = Finding::Among(crate::map::place_of(*tree, finalize_hash(hash)));
                *hashing = None;
            }
        }
    }
}

// Nothing has to be given back for each of the maps that are within each other.
const _: () = assert!(!core::mem::needs_drop::<Maps>());

/// Whether a HAMT map has each key of a flat one, with the same value.
struct Found {
    keys: &'static [u64],
    values: &'static [u64],
    tree: Eterm,
    /// How far the first of the keys has got.
    state: Finding,
}

enum Finding {
    Key,
    Hash,
    /// The entries that can have the key: the first one is asked for.
    Among(crate::map::Place),
    Value(Eterm),
    Differs,
}

impl Found {
    fn next(&mut self, exact: bool, hashing: &mut Option<Box<Hashing>>) -> MapsStep {
        let (Some(&key), Some(&value)) = (self.keys.first(), self.values.first()) else {
            return MapsStep::Done(Ordering::Equal);
        };
        match &mut self.state {
            Finding::Key => {
                self.state = match hash::hash_quick(Eterm(key), crate::map::KEY_SEED, &mut { hash::SHORT }) {
                    Ok(hash) => Finding::Among(crate::map::place_of(self.tree, finalize_hash(hash))),
                    Err(left) => {
                        *hashing = Some(Box::new(left.hashing()));
                        Finding::Hash
                    }
                };
                MapsStep::Took(1)
            }
            Finding::Hash => MapsStep::Hash,
            Finding::Among(place) => match place.first() {
                Some((other, _)) => MapsStep::Ask(Eterm(key), other, true),
                None => MapsStep::Done(Ordering::Less),
            },
            Finding::Value(other) => MapsStep::Ask(Eterm(value), *other, exact),
            Finding::Differs => MapsStep::Done(Ordering::Less),
        }
    }

    fn answer(&mut self, found: Ordering) {
        let equal = found == Ordering::Equal;
        self.state = match std::mem::replace(&mut self.state, Finding::Differs) {
            Finding::Among(place) if equal => place.first().map_or(Finding::Differs, |(_, value)| Finding::Value(value)),
            Finding::Among(place) => Finding::Among(place.rest()),
            Finding::Value(_) if equal => {
                (self.keys, self.values) = (&self.keys[1..], &self.values[1..]);
                Finding::Key
            }
            _ => Finding::Differs,
        };
    }
}

/// All keys are put in order, and then the maps are compared in that. This does for any two maps.
struct Sorted {
    sides: [Side; 2],
    /// How many keys, and then values, are the same.
    same: usize,
    differ: Option<Ordering>,
}

/// The entries of one map: they are taken together and then sorted by merges.
struct Side {
    entries: Run,
    map: Eterm,
    /// Made when it is needed.
    merged: Option<Run>,
    /// The entries may be in order as they are, and up to this one they are.
    unsorted: Option<usize>,
    /// The entries are in order from each multiple of this to the next.
    run: usize,
    /// Two runs from `begin` on are merged into one, of which up to `left` and `right` are in `merged`.
    begin: usize,
    left: usize,
    right: usize,
}

impl Side {
    fn new(map: Eterm, all: &mut Runs<[u64; 2]>) -> Self {
        let n = crate::map::size(map);
        let run = if crate::map::is_in_order(map) { n.max(1) } else { 1 };
        // (Those of a literal mostly are.)
        let unsorted = (run < n && crate::map::flat_parts(map).is_some()).then_some(0);
        Self { entries: all.make(n), map, merged: None, unsorted, run, begin: 0, left: 0, right: run }
    }

    /// The end of the run that begins at `at`.
    fn end(&self, at: usize) -> usize {
        self.entries.len().min(at + self.run)
    }

    /// What is to be asked or was done; `None` once the entries are in order.
    fn next(&mut self, Theirs { entries: all, to_come, .. }: &mut Theirs) -> Option<MapsStep> {
        let taken = self.entries.len();
        if taken < self.entries.room() {
            if taken == 0 {
                *to_come = crate::map::Entries::new(self.map);
            }
            for (key, value) in to_come.by_ref().take(STEP) {
                all.put(&mut self.entries, [key.0, value.0]);
            }
            return Some(MapsStep::Took(2 * (self.entries.len() - taken)));
        }
        if self.run >= taken {
            return None;
        }
        let key = |at: usize| Eterm(all.of(&self.entries)[at][0]);
        if let Some(at) = self.unsorted {
            return Some(MapsStep::Ask(key(at + 1), key(at), true));
        }
        let middle = self.end(self.begin);
        let end = self.end(middle);
        if self.left < middle && self.right < end {
            return Some(MapsStep::Ask(key(self.right), key(self.left), true));
        }
        let merged = self.merged.get_or_insert_with(|| all.make(taken));
        if self.begin >= taken {
            std::mem::swap(&mut self.entries, merged);
            merged.clear();
            self.run *= 2;
            self.meet(0);
            return Some(MapsStep::Took(1));
        }
        // The rest of one of them.
        let (at, end_of_it) = if self.left < middle { (&mut self.left, middle) } else { (&mut self.right, end) };
        let from = *at;
        let to = end_of_it.min(from + STEP);
        *at = to;
        all.copy(merged, &self.entries, from..to);
        if self.left >= middle && self.right >= end {
            self.meet(end);
        }
        Some(MapsStep::Took(2 * (to - from)))
    }

    fn meet(&mut self, begin: usize) {
        (self.begin, self.left) = (begin, begin);
        self.right = self.end(begin);
    }

    /// Whether the right one goes before the left one.
    fn answer(&mut self, found: Ordering, all: &mut Runs<[u64; 2]>) {
        if let Some(at) = self.unsorted {
            self.unsorted = (found == Ordering::Greater).then_some(at + 1);
            if at + 2 == self.entries.len() && self.unsorted.take().is_some() {
                self.run = self.entries.len();
            }
            return;
        }
        let next = if found == Ordering::Less { &mut self.right } else { &mut self.left };
        let entry = all.of(&self.entries)[*next];
        let merged = self.merged.get_or_insert_with(|| all.make(self.entries.len()));
        all.put(merged, entry);
        *next += 1;
    }
}

impl Sorted {
    fn new(a: Eterm, b: Eterm, all: &mut Runs<[u64; 2]>) -> Self {
        Self { sides: [Side::new(a, all), Side::new(b, all)], same: 0, differ: None }
    }

    /// What it had for the entries goes to others.
    fn done(self, all: &mut Runs<[u64; 2]>) {
        let [first, _] = self.sides;
        // (Which one of the two was made first is not known any more.)
        let run = match first.merged {
            Some(merged) if merged.is_before(&first.entries) => merged,
            _ => first.entries,
        };
        all.give_back(run);
    }

    fn next(&mut self, exact: bool, theirs: &mut Theirs) -> MapsStep {
        if let Some(found) = self.differ {
            return MapsStep::Done(found);
        }
        for side in &mut self.sides {
            if let Some(step) = side.next(theirs) {
                return step;
            }
        }
        let [a, b] = [&self.sides[0], &self.sides[1]].map(|side| theirs.entries.of(&side.entries));
        let (key_or_value, at) = if self.same < a.len() { (0, self.same) } else { (1, self.same - a.len()) };
        match (a.get(at), b.get(at)) {
            (Some(x), Some(y)) => MapsStep::Ask(Eterm(x[key_or_value]), Eterm(y[key_or_value]), exact || key_or_value == 0),
            _ => MapsStep::Done(Ordering::Equal),
        }
    }

    fn answer(&mut self, found: Ordering, all: &mut Runs<[u64; 2]>) {
        if let Some(side) = self.sides.iter_mut().find(|side| side.run < side.entries.len()) {
            side.answer(found, all);
        } else if found == Ordering::Equal {
            self.same += 1;
        } else {
            self.differ = Some(found);
        }
    }
}

/// The order of two HAMT maps of one size, which their first key says that is not in both, or else the first
/// one whose values differ. A key is at the same place of both trees: so nothing has to be sorted.
struct First {
    a: Eterm,
    b: Eterm,
    /// What is still to be gone through is in the `items` of the [`Comparison`] from here on. Any of it may come first.
    from: usize,
    asked: Asked,
    /// The first key found so far that tells the maps apart, and the order it says.
    first: Option<(Eterm, Ordering)>,
    /// The keys are the same, and their values are compared.
    values: bool,
    /// The key that an [`Item::Alone`] is about was found in the other map.
    found: bool,
}

#[derive(Clone, Copy)]
enum Item {
    /// Two nodes or entries at the same place.
    Both(Eterm, Eterm),
    /// All keys below here, or in this part of a bucket, are in one map alone, which comes `order`; but for
    /// `except`, if that is there. Without `order` it is only looked for.
    Below { node: Eterm, except: Option<Eterm>, order: Option<Ordering> },
    Bucket { entries: &'static [[u64; 2]], except: Option<Eterm>, order: Option<Ordering> },
    /// This key is in one map alone, unless it was `found`.
    Alone(Eterm, Ordering),
    /// Each entry of a bucket is looked for in the other one.
    Buckets { entries: &'static [[u64; 2]], others: &'static [[u64; 2]], order: Ordering },
    /// The value of the first entry is compared with that of the same key among the others.
    Matches { entries: &'static [[u64; 2]], others: &'static [[u64; 2]] },
    Match { key: Eterm, value: Eterm, others: &'static [[u64; 2]] },
    Values(Eterm, Eterm, Eterm),
    /// This key tells the maps apart.
    Differs(Eterm, Ordering),
}

#[derive(Clone, Copy)]
enum Asked {
    Nothing,
    /// Whether two keys at one place are the same.
    Keys(Eterm, Eterm),
    /// Whether a key is the one that is excepted.
    Except(Eterm, Option<Ordering>),
    /// Whether a key comes before the first one.
    First(Eterm, Ordering),
    Match { key: Eterm, value: Eterm, others: &'static [[u64; 2]] },
    Values(Eterm),
}

impl First {
    fn new(a: Eterm, b: Eterm, items: &mut Row<Item>) -> Self {
        let from = items.len();
        items.push(Item::Both(a, b));
        Self { a, b, from, asked: Asked::Nothing, first: None, values: false, found: false }
    }

    fn ask(&mut self, asked: Asked, a: Eterm, b: Eterm, exact: bool) -> MapsStep {
        self.asked = asked;
        MapsStep::Ask(a, b, exact)
    }

    fn next(&mut self, exact: bool, items: &mut Row<Item>) -> MapsStep {
        let left = items.len() > self.from;
        let Some(item) = left.then(|| items.pop()).flatten() else {
            return match self.first {
                Some((_, order)) => MapsStep::Done(order),
                None if self.values => MapsStep::Done(Ordering::Equal),
                None => {
                    self.values = true;
                    items.push(Item::Both(self.a, self.b));
                    MapsStep::Took(1)
                }
            };
        };
        match item {
            Item::Both(x, y) => return self.both(x, y, items),
            Item::Below { node, except, order } if node.is_cons() => return self.below(node.head(), except, order, items),
            Item::Below { node, except, order } => match crate::map::node_entries(node) {
                NodeEntries::Children(children) => {
                    items.extend(children.iter().map(|&node| Item::Below { node: Eterm(node), except, order }));
                    return MapsStep::Took(children.len());
                }
                NodeEntries::Collision(entries) => items.push(Item::Bucket { entries, except, order }),
                NodeEntries::Flat(..) => unreachable!("no flat map is within another"),
            },
            Item::Bucket { entries, except, order } => {
                if let Some((&[key, _], entries)) = entries.split_first() {
                    items.push(Item::Bucket { entries, except, order });
                    return self.below(Eterm(key), except, order, items);
                }
            }
            Item::Alone(key, order) => {
                if !std::mem::take(&mut self.found) {
                    items.push(Item::Differs(key, order));
                }
            }
            Item::Buckets { entries, others, order } => {
                if let Some((&[key, _], entries)) = entries.split_first() {
                    items.extend([
                        Item::Buckets { entries, others, order },
                        Item::Alone(Eterm(key), order),
                        Item::Bucket { entries: others, except: Some(Eterm(key)), order: None },
                    ]);
                }
            }
            Item::Matches { entries, others } => {
                if let Some((&[key, value], entries)) = entries.split_first() {
                    items.extend([
                        Item::Matches { entries, others },
                        Item::Match { key: Eterm(key), value: Eterm(value), others },
                    ]);
                }
            }
            Item::Match { key, value, others } => {
                if let Some(&[other, _]) = others.first() {
                    return self.ask(Asked::Match { key, value, others }, key, Eterm(other), true);
                }
            }
            Item::Values(key, a, b) => {
                if a != b {
                    return self.ask(Asked::Values(key), a, b, exact);
                }
            }
            Item::Differs(key, order) => match self.first {
                Some((first, _)) => return self.ask(Asked::First(key, order), key, first, true),
                None => self.first = Some((key, order)),
            },
        }
        MapsStep::Took(1)
    }

    fn both(&mut self, x: Eterm, y: Eterm, items: &mut Row<Item>) -> MapsStep {
        if x == y {
            return MapsStep::Took(1);
        }
        match (x.is_cons(), y.is_cons()) {
            (true, true) if self.values => items.push(Item::Values(x.head(), x.tail(), y.tail())),
            (true, true) => return self.ask(Asked::Keys(x.head(), y.head()), x.head(), y.head(), true),
            (true, false) => Self::apart(x.head(), Ordering::Less, y, items),
            (false, true) => Self::apart(y.head(), Ordering::Greater, x, items),
            (false, false) => match (crate::map::node_entries(x), crate::map::node_entries(y)) {
                (NodeEntries::Children(xs), NodeEntries::Children(ys)) => {
                    let (px, py) = (crate::map::places(x), crate::map::places(y));
                    let (mut xs, mut ys) = (xs.iter(), ys.iter());
                    let mut places = px | py;
                    let took = places.count_ones();
                    while places != 0 {
                        let place = places.isolate_lowest_one();
                        places ^= place;
                        let x = if px & place != 0 { xs.next() } else { None };
                        let y = if py & place != 0 { ys.next() } else { None };
                        let below = |&node: &u64, order| Item::Below { node: Eterm(node), except: None, order: Some(order) };
                        items.push(match (x, y) {
                            (Some(&x), Some(&y)) => Item::Both(Eterm(x), Eterm(y)),
                            (Some(x), None) => below(x, Ordering::Less),
                            (None, Some(y)) => below(y, Ordering::Greater),
                            (None, None) => continue,
                        });
                    }
                    return MapsStep::Took(2 * took as usize);
                }
                (NodeEntries::Collision(entries), NodeEntries::Collision(others)) => {
                    if self.values {
                        items.push(Item::Matches { entries, others });
                    } else {
                        items.push(Item::Buckets { entries, others, order: Ordering::Less });
                        items.push(Item::Buckets { entries: others, others: entries, order: Ordering::Greater });
                    }
                }
                _ => unreachable!("buckets are all at one depth"),
            },
        }
        MapsStep::Took(1)
    }

    /// `key` of the map that comes `order` is at the place of a whole node of the other one.
    fn apart(key: Eterm, order: Ordering, node: Eterm, items: &mut Row<Item>) {
        items.push(Item::Alone(key, order));
        items.push(Item::Below { node, except: Some(key), order: Some(order.reverse()) });
    }

    fn below(&mut self, key: Eterm, except: Option<Eterm>, order: Option<Ordering>, items: &mut Row<Item>) -> MapsStep {
        match except {
            Some(except) => return self.ask(Asked::Except(key, order), key, except, true),
            None => items.extend(order.map(|order| Item::Differs(key, order))),
        }
        MapsStep::Took(1)
    }

    fn answer(&mut self, found: Ordering, items: &mut Row<Item>) {
        let equal = found == Ordering::Equal;
        match std::mem::replace(&mut self.asked, Asked::Nothing) {
            Asked::Keys(a, b) if !equal => {
                items.extend([Item::Differs(a, Ordering::Less), Item::Differs(b, Ordering::Greater)]);
            }
            Asked::Except(..) if equal => self.found = true,
            Asked::Except(key, Some(order)) => items.push(Item::Differs(key, order)),
            Asked::First(key, order) if found == Ordering::Less => self.first = Some((key, order)),
            Asked::Match { key, value, others } => items.push(if equal {
                Item::Values(key, value, Eterm(others[0][1]))
            } else {
                Item::Match { key, value, others: &others[1..] }
            }),
            Asked::Values(key) if !equal => items.push(Item::Differs(key, found)),
            _ => {}
        }
    }
}

/// The order of two terms, after it was found in every way there is and all agreed.
#[cfg(test)]
pub(crate) fn in_every_way(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    // By a comparison that stops after each `most` words.
    let stepwise = |a, b, order, most: usize| {
        let mut comparison = Comparison::with(order);
        comparison.stack.push(Frame::Pair(a, b, exact));
        let mut all = 0;
        loop {
            let mut walk = Paced::new(most);
            let found = comparison.go_on(&mut walk);
            all += walk.time();
            if let Some(found) = found {
                return (found, all);
            }
        }
    };
    let found = order(a, b, exact);
    assert_eq!(order(b, a, exact), found.reverse(), "{a} and {b}, turned round");
    assert_eq!(equal(a, b, exact), found.is_eq(), "whether {a} and {b} are equal");
    assert_eq!(equal(b, a, exact), found.is_eq(), "whether {b} and {a} are equal");
    assert!(order_at_a_look(a, b, exact).is_none_or(|order| order == found), "{a} and {b} at a look");
    assert!(equal_at_a_look(a, b, exact).is_none_or(|equal| equal == found.is_eq()), "whether {a} and {b} are equal at a look");
    assert!(equal_short(a, b).is_none_or(|equal| equal == found.is_eq()), "whether {a} and {b} are equal by their words");
    for order in [true, false] {
        // Nothing counts twice, or not at all, where it stops.
        let [one, few, all] = [1, 7, 1 << 40].map(|most| stepwise(a, b, order, most));
        assert_eq!((one, few), (all, all), "{a} and {b}, order {order}");
        let turned = stepwise(b, a, order, 1).0;
        if order {
            assert_eq!((one.0, turned), (found, found.reverse()), "{a} and {b}");
        } else {
            assert_eq!((one.0.is_eq(), turned.is_eq()), (found.is_eq(), found.is_eq()), "whether {a} and {b} are equal");
        }
    }
    if exact {
        let stepwise = |t: Eterm, most| {
            let mut hashing = Hashing::of(t, 3);
            let mut all = 0;
            loop {
                let mut walk = Paced::new(most);
                let hash = hashing.go_on(&mut walk);
                all += walk.time();
                if let Some(hash) = hash {
                    return (hash, all);
                }
            }
        };
        let hashes = [a, b].map(|t| {
            let hash = stepwise(t, 1);
            assert_eq!(hash, stepwise(t, 1 << 40), "the hash of {t}");
            hash.0
        });
        assert_eq!(hashes.map(finalize_hash), [hash_term(a, 3), hash_term(b, 3)], "the hashes of {a} and {b}");
        assert_eq!(hashes[0] == hashes[1], found.is_eq(), "the hashes of {a} and {b}");
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{binary, heap, map};

    /// What the order is by its definition. It is only for terms that are not deep.
    fn defined(a: Eterm, b: Eterm, exact: bool) -> Ordering {
        let each = |xs: &[Eterm], ys: &[Eterm], exact| {
            xs.iter().zip(ys).map(|(&x, &y)| defined(x, y, exact)).find(|found| found.is_ne()).unwrap_or(Ordering::Equal)
        };
        let class = a.class();
        class.cmp(&b.class()).then_with(|| match class {
            TermClass::Number => cmp_numbers(a, b, exact),
            TermClass::Atom => atom::name(a.atom_id()).cmp(&atom::name(b.atom_id())),
            TermClass::Tuple => {
                let (xs, ys): (Vec<_>, Vec<_>) = (a.tuple_elems().to_vec(), b.tuple_elems().to_vec());
                xs.len().cmp(&ys.len()).then_with(|| each(&xs, &ys, exact))
            }
            TermClass::List => defined(a.head(), b.head(), exact).then_with(|| defined(a.tail(), b.tail(), exact)),
            TermClass::Nil => Ordering::Equal,
            TermClass::Bitstring => {
                let bits = |t: Eterm| {
                    let (base, off, bits) = binary::parts(t);
                    (0..bits).map(|bit| binary::read_bits(base, off + bit, 1)).collect::<Vec<_>>()
                };
                bits(a).cmp(&bits(b))
            }
            TermClass::Map => {
                let entries = |t| {
                    let mut entries: Vec<_> = map::Entries::new(t).collect();
                    entries.sort_by(|x, y| defined(x.0, y.0, true));
                    entries.into_iter().unzip::<_, _, Vec<_>, Vec<_>>()
                };
                let ((ka, va), (kb, vb)) = (entries(a), entries(b));
                ka.len().cmp(&kb.len()).then_with(|| each(&ka, &kb, true)).then_with(|| each(&va, &vb, exact))
            }
            _ => unreachable!(),
        })
    }

    struct Random(u64);

    impl Random {
        fn below(&mut self, n: usize) -> usize {
            self.0 = self.0.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(11);
            ((self.0 >> 33) as usize) % n
        }

        /// A term of few, for two to be equal, or nearly so, often enough.
        fn term(&mut self, h: &mut heap::HeapFrag, depth: usize) -> Eterm {
            match self.below(if depth == 0 { 6 } else { 12 }) {
                0 => Eterm::small(self.below(3) as i64),
                1 => heap::make_float(h, self.below(3) as f64),
                2 => [Eterm::TRUE, Eterm::FALSE, Eterm::NIL][self.below(3)],
                3 => crate::bignum::Int::from_u128((1 << 70) + self.below(2) as u128, false).to_term(h),
                4 | 5 => {
                    let bytes = [[0, 7, 255][self.below(3)]; 5];
                    let whole = heap::make_binary(h, &bytes);
                    let off = self.below(9) as u64;
                    heap::make_sub_binary(h, whole, off, [0, 8, 9, 24, 31][self.below(5)])
                }
                6 | 7 => {
                    let elements: Vec<_> = (0..self.below(4)).map(|_| self.term(h, depth - 1)).collect();
                    heap::make_tuple(h, &elements)
                }
                8 | 9 => {
                    let mut list = if self.below(4) == 0 { self.term(h, 0) } else { Eterm::NIL };
                    for _ in 0..self.below(4) {
                        let head = self.term(h, depth - 1);
                        list = heap::make_cons(h, head, list);
                    }
                    list
                }
                _ => {
                    let pairs: Vec<_> = (0..self.below(4)).map(|_| (self.term(h, depth - 1), self.term(h, depth - 1))).collect();
                    map::from_pairs(h, &pairs)
                }
            }
        }

        /// The same entries with some difference in few.
        fn alike(&mut self, h: &mut heap::HeapFrag, entries: &[(Eterm, Eterm)]) -> Vec<(Eterm, Eterm)> {
            let mut entries = entries.to_vec();
            for _ in 0..self.below(3) {
                let at = self.below(entries.len());
                if self.below(2) == 0 {
                    entries[at].1 = self.term(h, 1);
                } else {
                    let number = heap::make_float(h, self.below(90) as f64);
                    entries[at].0 = heap::make_tuple(h, &[number, Eterm::NIL]);
                }
            }
            entries
        }
    }

    #[test]
    fn the_order_is_the_defined_one_wherever_a_comparison_stops() {
        let mut random = Random(5);
        let mut h = heap::HeapFrag::new();
        for _ in 0..if cfg!(miri) { 40 } else { 20_000 } {
            let (a, b) = (random.term(&mut h, 3), random.term(&mut h, 3));
            for exact in [false, true] {
                assert_eq!(in_every_way(a, b, exact), defined(a, b, exact), "{a} and {b}, exact {exact}");
            }
        }
    }

    /// What is put into a map a key at a time is what it is made of at once, with its keys in the same places.
    #[test]
    fn a_new_key_goes_where_it_belongs() {
        let mut random = Random(9);
        let mut h = heap::HeapFrag::new();
        for _ in 0..if cfg!(miri) { 20 } else { 2000 } {
            let pairs: Vec<_> = (0..random.below(12))
                .map(|i| {
                    let elements = [random.term(&mut h, 1), random.term(&mut h, 1)];
                    let key = if random.below(4) == 0 { elements[0] } else { heap::make_tuple(&mut h, &elements) };
                    (key, Eterm::small(i as i64))
                })
                .collect();
            let empty = map::empty(&mut h);
            let put = pairs.iter().fold(empty, |m, &(key, value)| map::put(&mut h, m, key, value));
            let made = map::from_pairs(&mut h, &pairs);
            let (ours, theirs) = (map::flat_parts(put).unwrap(), map::flat_parts(made).unwrap());
            assert_eq!(ours.1, theirs.1, "{put} and {made}");
            assert!(ours.0.iter().zip(theirs.0).all(|(&k, &l)| defined(Eterm(k), Eterm(l), true).is_eq()), "{put} and {made}");
        }
    }

    /// Those of a tree, and those of literals, whose keys are in any order; also as keys and values of others.
    #[test]
    fn the_order_of_large_maps_is_the_defined_one_wherever_a_comparison_stops() {
        let mut random = Random(9);
        let mut h = heap::HeapFrag::new();
        for _ in 0..3 {
            let n = map::FLAT_MAX + 1 + random.below(8);
            let mut entries: Vec<_> = (0..n as i64).map(|i| {
                let key = match i % 4 {
                    0 => Eterm::small(i),
                    1 => heap::make_float(&mut h, i as f64),
                    2 => map::from_pairs(&mut h, &[(Eterm::small(i), Eterm::small(i / 8))]),
                    _ => heap::make_tuple(&mut h, &[Eterm::small(i), Eterm::NIL]),
                };
                (key, Eterm::small(i % 5))
            }).collect();
            let alike = random.alike(&mut h, &entries);
            let mut made = Vec::new();
            for entries in [&mut entries, &mut alike.clone()] {
                made.push(map::from_pairs(&mut h, entries));
                // No key twice.
                let mut entries: Vec<_> = map::Entries::new(made[made.len() - 1]).collect();
                made.push(map::leak_literal_flat(&mut h, &entries));
                entries.sort_by(|x, y| defined(x.0, y.0, true));
                made.push(map::leak_literal_flat(&mut h, &entries));
                entries.reverse();
                made.push(map::leak_literal_flat(&mut h, &entries));
            }
            for &a in &made {
                let b = made[random.below(made.len())];
                let expected = defined(a, b, false);
                let exactly = defined(a, b, true);
                assert_eq!((in_every_way(a, b, false), in_every_way(a, b, true)), (expected, exactly));
                let within = [a, b].map(|map| {
                    let key = map::from_pairs(&mut h, &[(map, Eterm::NIL)]);
                    [map::from_pairs(&mut h, &[(Eterm::NIL, map)]), key]
                });
                assert_eq!(in_every_way(within[0][0], within[1][0], false), expected);
                // In a key 1 is not 1.0.
                assert_eq!(in_every_way(within[0][1], within[1][1], false), exactly);
            }
        }
    }

    #[test]
    fn a_deep_or_long_term_is_compared_wherever_it_differs() {
        let mut h = heap::HeapFrag::new();
        let n = if cfg!(miri) { 300 } else { 3 * scope::WIDE_BYTES / 8 };
        for differs in [0, 1, n / 2, n - 1] {
            let numbers = |differs| (0..n).map(move |i| Eterm::small((i % 7) as i64 + (i == differs) as i64)).collect::<Vec<_>>();
            let [less, more] = [numbers(n), numbers(differs)].map(|numbers| {
                let tuple = heap::make_tuple(&mut h, &numbers);
                let list = heap::make_list(&mut h, &numbers);
                let mut deep = Eterm::NIL;
                for &number in numbers.iter().rev() {
                    deep = heap::make_tuple(&mut h, &[number, deep]);
                }
                let mut heads = Eterm::NIL;
                for &number in numbers.iter().rev() {
                    let tail = heap::make_cons(&mut h, number, Eterm::NIL);
                    heads = heap::make_cons(&mut h, heads, tail);
                }
                [tuple, list, deep, heads]
            });
            for (a, b) in less.into_iter().zip(more) {
                assert_eq!(in_every_way(a, b, true), Ordering::Less);
                assert_eq!(in_every_way(a, a, true), Ordering::Equal);
            }
        }
    }

    /// Keys of one hash are in a bucket in the order they came in.
    /// What is kept of maps that are within each other is in few pieces of memory at any time.
    #[test]
    fn what_is_given_up_in_deep_maps_is_given_back_at_once() {
        let depth = if cfg!(miri) { 300 } else { 20_000 };
        let mut h = heap::HeapFrag::new();
        let mut deep = |least: i64| {
            (0..depth).fold(Eterm::small(least), |inner, _| {
                let pairs: Vec<_> = (0..40).map(|i| (Eterm::small(i), if i == 0 { inner } else { Eterm::NIL })).collect();
                map::from_pairs(&mut h, &pairs)
            })
        };
        let (a, b) = (deep(1), deep(2));
        let (mut comparison, mut most) = (Comparison::of(a, b, false), 0);
        let found = loop {
            if let Some(found) = comparison.go_on(&mut Paced::new(1000)) {
                break found;
            }
            let Comparison { stack, maps, theirs: Theirs { entries, items, .. }, .. } = &comparison;
            most = most.max(maps.len() + stack.len());
            assert!(stack.pieces() + maps.pieces() + entries.pieces() + items.pieces() < 200);
        };
        assert!(most >= depth - 100, "{most}");
        assert_eq!(found, Ordering::Less);
    }

    #[test]
    fn the_order_of_buckets_is_that_of_their_keys() {
        let mut random = Random(3);
        let mut h = heap::HeapFrag::new();
        for _ in 0..if cfg!(miri) { 10 } else { 2_000 } {
            let mut any = |h: &mut heap::HeapFrag| {
                let mut keys: Vec<_> = (0..5).map(|i| match i % 2 {
                    0 => Eterm::small(i),
                    _ => heap::make_tuple(h, &[Eterm::small(i), Eterm::NIL]),
                }).collect();
                for i in 0..5 {
                    keys.swap(i, random.below(5));
                }
                keys.truncate(4 + random.below(2));
                let bucket: Vec<_> = keys.into_iter().map(|key| (0, key, random.term(h, 1))).collect();
                let others = (10..50 - bucket.len() as i64).map(|i| (1 | (i as u64) << 5, Eterm::small(i), Eterm::small(random.below(40) as i64 / 39)));
                let mut entries: Vec<_> = bucket.into_iter().chain(others).collect();
                map::build_hamt(h, &mut entries, 0, true)
            };
            let (a, b) = (any(&mut h), any(&mut h));
            let turned: Vec<_> = map::Entries::new(a).collect::<Vec<_>>();
            let mut turned: Vec<_> = turned.into_iter().rev().map(|(key, value)| match key {
                key if key.is_tuple() || key.small_value() < 10 => (0, key, value),
                key => (1 | (key.small_value() as u64) << 5, key, value),
            }).collect();
            let turned = map::build_hamt(&mut h, &mut turned, 0, true);
            assert_eq!(in_every_way(a, turned, true), Ordering::Equal);
            for exact in [false, true] {
                assert_eq!(in_every_way(a, b, exact), defined(a, b, exact), "{a} and {b}, exact {exact}");
            }
        }
    }
}
