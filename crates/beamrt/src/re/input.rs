//! What builtins of `re` read and write besides options: text that is given as a binary or as chardata,
//! sums over it, and lists too long to move. All of it goes on from where the turn before stopped.

use crate::bif::{charge, Exc, ELEMS_PER_RED};
use crate::bulk::{self, OutBuf, COPY_BYTES_PER_RED};
use crate::process::Process;
use crate::term::Eterm;
use crate::{binary, heap};

/// Bytes gone through between two looks at what is left of the turn.
pub(super) const PART: usize = 64 * COPY_BYTES_PER_RED;

pub(super) fn is_spent(p: &Process) -> bool {
    p.ctx.reds_left <= 0
}

/// Charges for going through `bytes`.
pub(super) fn charge_bytes(p: &mut Process, bytes: usize) {
    charge(p, bytes.div_ceil(COPY_BYTES_PER_RED) as i64);
}

/// Text, a binary once it has been read: UTF-8 with `unicode`, else a character is a byte.
pub(super) struct Input {
    term: Eterm,
    unicode: bool,
    how: How,
}

enum How {
    /// The bytes of `term`. What comes before this place is known to be what it has to be.
    Checked(usize),
    /// They are put together from chardata first, and then checked.
    Chars(Box<(Pieces, OutBuf)>),
    Joined(OutBuf),
}

const ALL: usize = usize::MAX;

impl Input {
    #[inline]
    pub(super) fn new(term: Eterm, unicode: bool) -> Result<Self, Exc> {
        let how = if term.is_binary() && binary::as_bytes(term).is_some() {
            How::Checked(if unicode { 0 } else { ALL })
        } else if term.is_binary() || term.is_cons() || term.is_nil() {
            How::Chars(Box::new((Pieces { at: term, offset: 0, tails: Vec::new() }, OutBuf::default())))
        } else {
            return Err(Exc::badarg());
        };
        Ok(Self { term, unicode, how })
    }

    /// Goes on reading; false when it takes another turn. As in OTP, what is no text of its kind is a `badarg`.
    #[inline]
    pub(super) fn go_on(&mut self, p: &mut Process) -> Result<bool, Exc> {
        if matches!(self.how, How::Checked(ALL)) { Ok(true) } else { self.read(p) }
    }

    fn read(&mut self, p: &mut Process) -> Result<bool, Exc> {
        loop {
            match &mut self.how {
                How::Checked(ALL) => return Ok(true),
                How::Checked(at) => {
                    let rest = &binary::as_bytes(self.term).expect("as in the first turn")[*at..];
                    let part = &rest[..rest.len().min(PART)];
                    let good = match if part.is_ascii() { Ok("") } else { std::str::from_utf8(part) } {
                        Ok(_) => part.len(),
                        // A character that goes on after the part.
                        Err(e) if e.error_len().is_none() && part.len() < rest.len() => e.valid_up_to(),
                        Err(_) => return Err(Exc::badarg()),
                    };
                    *at = if good == rest.len() { ALL } else { *at + good };
                    charge(p, (good / COPY_BYTES_PER_RED) as i64);
                    if *at == ALL {
                        return Ok(true);
                    }
                }
                How::Chars(own) => {
                    let (pieces, out) = &mut **own;
                    let turn = p.ctx.reds_left.max(1) as usize * ELEMS_PER_RED;
                    let (steps, all) = pieces.join(out, self.unicode, turn)?;
                    charge(p, steps.div_ceil(ELEMS_PER_RED) as i64);
                    if all {
                        self.how = How::Joined(std::mem::take(out));
                    }
                }
                How::Joined(out) => {
                    if out.flatten(p)? {
                        let text = std::mem::take(out).into_vec();
                        self.term = heap::make_binary_from_vec(p, text);
                        self.how = How::Checked(if self.unicode { 0 } else { ALL });
                        continue;
                    }
                }
            }
            if is_spent(p) {
                return Ok(false);
            }
        }
    }

    /// Bytes there are so far.
    pub(super) fn len(&self) -> usize {
        match &self.how {
            How::Checked(_) => binary::byte_size(self.term) as usize,
            How::Chars(own) => own.1.len(),
            How::Joined(out) => out.len(),
        }
    }

    /// The binary, once all has been read.
    pub(super) fn text(&self) -> Eterm {
        debug_assert!(matches!(self.how, How::Checked(ALL)));
        self.term
    }
}

/// Chardata, and how far it has been gone through.
struct Pieces {
    /// A binary, of which there is what comes after `offset`, or a list.
    at: Eterm,
    offset: usize,
    /// What comes after the lists that `at` is in.
    tails: Vec<Eterm>,
}

/// Bytes of a binary that take as long as an element of a list.
const STEP: usize = COPY_BYTES_PER_RED / ELEMS_PER_RED;
/// Bytes of elements that are put together before they are appended, and room for them and one element more.
const RUN: usize = 512;
const ROOM: usize = (RUN + STEP).next_power_of_two();

impl Pieces {
    /// Appends what comes next until the end or until about `max` steps are done; how many, and whether it was
    /// the end. With `unicode` a character can go on in the next binary, and in nothing else: that is so if what
    /// is put together is UTF-8, which is for the caller to see.
    fn join(&mut self, out: &mut OutBuf, unicode: bool, max: usize) -> Result<(usize, bool), Exc> {
        // Characters below this are a byte of the same value.
        let bytes = if unicode { 0x80 } else { 0x100 };
        let mut steps = 0;
        let mut at = self.at;
        while steps < max {
            while at.is_nil() {
                match self.tails.pop() {
                    Some(tail) => at = tail,
                    None => return Ok((steps, true)),
                }
            }
            if at.is_binary() {
                let size = binary::byte_size(at) as usize;
                let mut own = [0; STEP];
                let part = match binary::as_bytes(at) {
                    Some(all) => &all[self.offset..size.min(self.offset + STEP * (max - steps))],
                    None => {
                        let part = STEP.min(size - self.offset);
                        bulk::bytes_at(at, self.offset, &mut own[..part])
                    }
                };
                out.tail(part.len())?.extend_from_slice(part);
                steps += 1 + part.len() / STEP;
                self.offset += part.len();
                if self.offset == size {
                    self.offset = 0;
                    at = Eterm::NIL;
                }
                continue;
            }
            if !at.is_cons() {
                return Err(Exc::badarg());
            }
            // Elements of lists, some at once. No more of them than there may be bytes, and room for one more.
            let mut run = [0; ROOM];
            let most = RUN.min(max - steps);
            // One less for each element that was not a byte.
            let mut limit = most;
            // Bytes there are, and how many of them were not an element each.
            let (mut n, mut more) = (0, 0);
            // The last of the tails, which most lists in lists need no other than.
            let mut outer = self.tails.pop().unwrap_or(Eterm::NIL);
            loop {
                if !at.is_cons() {
                    if !at.is_nil() || outer.is_nil() {
                        break;
                    }
                    at = outer;
                    outer = self.tails.pop().unwrap_or(Eterm::NIL);
                    continue;
                }
                if n >= limit {
                    break;
                }
                let (head, tail) = (at.head(), at.tail());
                at = tail;
                let small = head.as_small();
                if let Some(c) = small.filter(|&c| (c as u64) < bytes) {
                    run[n % ROOM] = c as u8;
                    n += 1;
                    continue;
                }
                limit -= 1;
                if let Some(c) = small {
                    let c = u32::try_from(c).ok().filter(|_| unicode).and_then(char::from_u32).ok_or_else(Exc::badarg)?;
                    let size = c.encode_utf8(&mut run[n..]).len();
                    n += size;
                    more += size;
                    continue;
                }
                if !head.is_cons() {
                    if let Some(own) = binary::as_bytes(head).filter(|own| own.len() <= STEP) {
                        run[n..][..own.len()].copy_from_slice(own);
                        n += own.len();
                        more += own.len();
                        continue;
                    }
                    if head.is_nil() {
                        continue;
                    }
                    if !head.is_binary() {
                        return Err(Exc::badarg());
                    }
                }
                if !tail.is_nil() {
                    if !outer.is_nil() {
                        self.tails.push(outer);
                    }
                    outer = tail;
                }
                at = head;
            }
            if !outer.is_nil() {
                self.tails.push(outer);
            }
            steps += n - more + (most - limit);
            let text = out.tail(n)?;
            if text.len() >= RUN && text.capacity() < PART {
                text.reserve(PART - text.len());
            }
            text.extend_from_slice(&run[..n]);
        }
        self.at = at;
        Ok((steps, false))
    }
}

/// The bytes of a text that has been read, in this turn.
#[inline]
pub(super) fn bytes_of(text: &Eterm) -> &[u8] {
    binary::as_bytes(*text).expect("aligned")
}

/// The CRC-32 of a binary.
pub(super) struct Sum {
    of: Eterm,
    at: usize,
    pub(super) crc: u32,
}

impl Sum {
    pub(super) fn new(of: Eterm) -> Self {
        Self { of, at: 0, crc: 0 }
    }

    /// False when it takes another turn.
    pub(super) fn go_on(&mut self, p: &mut Process) -> bool {
        let size = binary::byte_size(self.of) as usize;
        while self.at < size {
            if is_spent(p) {
                return false;
            }
            let mut buf = [0; 4096];
            let part = (size - self.at).min(buf.len());
            self.crc = crate::bif_apps::crc32_update(self.crc, bulk::bytes_at(self.of, self.at, &mut buf[..part]));
            self.at += part;
            charge_bytes(p, part);
        }
        true
    }
}

/// A list that grows without being moved as a whole once it is long.
pub(super) struct Long<T> {
    /// [`PIECE`] in each.
    full: Vec<Vec<T>>,
    /// Those after them, with room for as many from the start if there are any.
    last: Vec<T>,
}

const PIECE: usize = 1 << 13;

impl<T> Default for Long<T> {
    fn default() -> Self {
        Self { full: Vec::new(), last: Vec::new() }
    }
}

impl<T> Long<T> {
    pub(super) fn of(items: impl IntoIterator<Item = T>) -> Self {
        let mut own = Self::default();
        items.into_iter().for_each(|item| own.push(item));
        own
    }

    pub(super) fn len(&self) -> usize {
        self.full.len() * PIECE + self.last.len()
    }

    #[cold]
    fn next(&mut self) {
        let full = std::mem::replace(&mut self.last, Vec::with_capacity(PIECE));
        self.full.push(full);
    }

    #[inline]
    pub(super) fn push(&mut self, item: T) {
        if self.last.len() == PIECE {
            self.next();
        }
        self.last.push(item);
    }

    #[inline]
    pub(super) fn get(&self, i: usize) -> Option<&T> {
        match self.full.get(i / PIECE) {
            None => self.last.get(i - self.full.len() * PIECE),
            Some(piece) => piece.get(i % PIECE),
        }
    }
}

/// As [`Long`], of rows of one width, none of which is in two pieces.
pub(super) struct Rows<T> {
    full: Vec<Vec<T>>,
    last: Vec<T>,
    pub width: usize,
    /// There are two to the power of this in a piece.
    shift: u32,
    /// How many there is room for from the first one on.
    first: usize,
}

impl<T: Copy> Rows<T> {
    /// For `most` rows at most.
    #[inline]
    pub(super) fn new(width: usize, most: usize) -> Self {
        let shift = (PIECE / width).max(1).ilog2();
        Self { full: Vec::new(), last: Vec::new(), width, shift, first: most.min(4).min(1 << shift) }
    }

    #[inline]
    pub(super) fn push(&mut self, row: &[T]) {
        debug_assert_eq!(row.len(), self.width);
        if self.last.len() == self.width << self.shift {
            let full = std::mem::replace(&mut self.last, Vec::with_capacity(self.width << self.shift));
            self.full.push(full);
        } else if self.last.capacity() == 0 {
            self.last = Vec::with_capacity(self.width * self.first);
        }
        self.last.extend_from_slice(row);
    }

    #[inline]
    pub(super) fn get(&self, i: usize) -> &[T] {
        let piece = self.full.get(i >> self.shift).unwrap_or(&self.last);
        &piece[(i & ((1 << self.shift) - 1)) * self.width..][..self.width]
    }
}
