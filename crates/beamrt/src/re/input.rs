//! What builtins of `re` read and write besides options: text that is given as a binary or as chardata,
//! sums over it, and lists too long to move. All of it goes on from where the turn before stopped.

use crate::bif::{charge, Exc, ELEMS_PER_RED};
use crate::bif_ext::Chardata;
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
    how: How,
}

enum How {
    /// The bytes of `term`. What comes before this place is known to be what it has to be.
    Checked(usize),
    /// They are put together from chardata first.
    Chars(Box<(Chardata, OutBuf)>),
    Joined(OutBuf),
}

const ALL: usize = usize::MAX;

impl Input {
    #[inline]
    pub(super) fn new(term: Eterm, unicode: bool) -> Result<Self, Exc> {
        let how = if term.is_binary() && binary::as_bytes(term).is_some() {
            How::Checked(if unicode { 0 } else { ALL })
        } else {
            How::Chars(Box::new((Chardata::text(term, unicode)?, OutBuf::default())))
        };
        Ok(Self { term, how })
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
                    let good = match std::str::from_utf8(part) {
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
                    let (chars, out) = &mut **own;
                    let (steps, all) = chars.copy_text(out, PART / 64)?;
                    charge(p, steps.div_ceil(ELEMS_PER_RED) as i64);
                    if all {
                        self.how = How::Joined(std::mem::take(out));
                    }
                }
                How::Joined(out) => {
                    if out.flatten(p)? {
                        let text = std::mem::take(out).into_vec();
                        self.term = heap::make_binary_from_vec(p, text);
                        self.how = How::Checked(ALL);
                        return Ok(true);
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
