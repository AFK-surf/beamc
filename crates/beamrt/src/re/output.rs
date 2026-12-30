//! What becomes of matches: lists of what they are, and text with something else in their place. All of
//! it is made from the front on and goes on from where the turn before stopped.

use super::finder::Finder;
use super::input::{is_spent, Long, PART};
use super::options::CapType;
use super::pcre::Newline;
use super::program::Text;
use super::search::UNSET;
use crate::bif::{budget_chunk, charge, Exc, ELEMS_PER_RED};
use crate::bulk::{OutBuf, COPY_BYTES_PER_RED};
use crate::heap::{self, ListBuilder};
use crate::process::Process;
use crate::term::Eterm;

/// The characters of text as a list.
pub(super) struct Letters {
    out: ListBuilder,
    pub at: usize,
    to: usize,
}

impl Letters {
    pub(super) fn new((at, to): (usize, usize)) -> Self {
        Self { out: ListBuilder::new(), at, to }
    }

    /// `None` when it takes another turn.
    pub(super) fn go_on(&mut self, p: &mut Process, (bytes, unicode): (&[u8], bool)) -> Option<Eterm> {
        let text = Text::new(bytes, unicode, Newline::default());
        while self.at < self.to {
            if is_spent(p) {
                return None;
            }
            let mut some = [Eterm::NIL; 64];
            let mut count = 0;
            while count < some.len() && self.at < self.to {
                let (c, length) = text.next(self.at).expect("in the text");
                some[count] = Eterm::small(i64::from(c));
                self.at += length;
                count += 1;
            }
            self.out.extend(p, &some[..count]);
            charge(p, (count / ELEMS_PER_RED) as i64);
        }
        Some(std::mem::take(&mut self.out).finish(Eterm::NIL))
    }
}

/// Bytes `from..to` of a binary: a part of it, but if they are few.
fn part_of(p: &mut Process, whole: Eterm, bytes: &[u8], (from, to): (usize, usize)) -> Eterm {
    const ONHEAP_LIMIT: usize = 64;
    if to - from <= ONHEAP_LIMIT {
        return heap::make_binary(p, &bytes[from..to]);
    }
    let (root, bit) = crate::binary::unwrap_root(whole);
    heap::make_sub_binary(p, root, bit + from as u64 * 8, (to - from) as u64 * 8)
}

/// A list of spans of the subject, or a list of such lists, made from its end on.
pub(super) struct Telling {
    /// What there is of it, and of the list for the match that is being told.
    out: Eterm,
    own: Eterm,
    /// How many matches were told, and how many of the next are left to be, once that is known.
    at: usize,
    items: Option<usize>,
    letters: Option<Letters>,
}

impl Telling {
    pub(super) fn new() -> Self {
        Self { out: Eterm::NIL, own: Eterm::NIL, at: 0, items: None, letters: None }
    }

    /// Lists, and characters by the 64.
    #[cfg(test)]
    pub(super) fn progress(&self) -> usize {
        self.at + self.letters.as_ref().map_or(0, |own| own.at / 64)
    }

    /// Goes on for `count` lists; `None` when it takes another turn. `items` says how many there are in
    /// each, `span` where one is. They are in lists of their own, if they are `nested`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn go_on(
        &mut self,
        p: &mut Process,
        (whole, text, ty): (Eterm, (&[u8], bool), CapType),
        nested: bool,
        count: usize,
        items: impl Fn(&mut Process, usize) -> usize,
        mut span: impl FnMut(&mut Process, usize, usize) -> (usize, usize),
    ) -> Option<Eterm> {
        let mut left = self.items.take();
        let mut list = if nested { self.own } else { self.out };
        while self.at < count {
            // An item or a list without any at a time.
            if is_spent(p) {
                self.items = left;
                *if nested { &mut self.own } else { &mut self.out } = list;
                return None;
            }
            let at = count - 1 - self.at;
            let mut more = left.take().unwrap_or_else(|| items(p, at));
            if more > 0 {
                let own = if ty == CapType::List {
                    let letters = self.letters.get_or_insert_with(|| {
                        let (from, to) = span(p, at, more - 1);
                        Letters::new(if (from, to) == UNSET { (0, 0) } else { (from, to) })
                    });
                    let Some(own) = letters.go_on(p, text) else {
                        left = Some(more);
                        continue;
                    };
                    self.letters = None;
                    own
                } else {
                    match span(p, at, more - 1) {
                        UNSET if ty == CapType::Index => heap::make_tuple(p, &[Eterm::small(-1), Eterm::small(0)]),
                        UNSET => heap::make_binary(p, &[]),
                        (from, to) if ty == CapType::Index => {
                            heap::make_tuple(p, &[Eterm::small(from as i64), Eterm::small((to - from) as i64)])
                        }
                        place => part_of(p, whole, text.0, place),
                    }
                };
                list = heap::make_list_with_tail(p, &[own], list);
                more -= 1;
                if more.is_multiple_of(4) {
                    charge(p, 1);
                }
            }
            if more > 0 {
                left = Some(more);
                continue;
            }
            self.at += 1;
            if nested {
                self.out = heap::make_list_with_tail(p, &[list], self.out);
                list = Eterm::NIL;
            } else {
                self.out = list;
            }
        }
        Some(self.out)
    }
}

/// The parts of a subject that matches split, each with the groups of the match after it: so many, and so
/// many in the last.
#[derive(Clone, Copy)]
pub(super) struct Parts {
    pub count: usize,
    pub last: usize,
}

impl Parts {
    pub(super) fn new(finder: &Finder) -> Self {
        Self { count: finder.count + 1, last: 1 }
    }

    pub(super) fn items(self, finder: &Finder, i: usize) -> usize {
        if i + 1 == self.count { self.last } else { finder.width() }
    }

    pub(super) fn span(finder: &Finder, len: usize, i: usize, item: usize) -> (usize, usize) {
        if item > 0 {
            return finder.found(i, item);
        }
        let from = if i == 0 { 0 } else { finder.row(i - 1)[0].1 };
        (from, if i == finder.count { len } else { finder.row(i)[0].0.max(from) })
    }

    /// Leaves out what is empty at the end, a part with its groups if they are told as a `group`; false when
    /// it takes another turn.
    pub(super) fn trim(&mut self, p: &mut Process, finder: &Finder, len: usize, group: bool) -> bool {
        let mut steps = 0;
        while self.count > 0 {
            let (from, to) = Self::span(finder, len, self.count - 1, self.last - 1);
            if from != to {
                if group {
                    self.last = if self.count > finder.count { 1 } else { finder.width() };
                }
                return true;
            }
            self.last -= 1;
            if self.last == 0 {
                self.count -= 1;
                self.last = finder.width();
            }
            if budget_chunk(p, &mut steps) {
                return false;
            }
        }
        true
    }
}

/// Replacement template: `&` = whole match, `\N` / `\gN` / `\g{N}` = group N, `\` before anything else =
/// that itself.
enum Piece {
    /// These bytes of the template.
    Lit(usize, usize),
    Group(usize),
}

/// The number of a group that is being read.
struct Number {
    value: usize,
    digits: bool,
    braces: bool,
}

#[derive(Default)]
pub(super) struct Template {
    pieces: Long<Piece>,
    /// Where the next to be looked at is, and what is a piece up to there begins.
    at: usize,
    from: usize,
    number: Option<Number>,
    /// It is none: that matters only where there is something to replace.
    pub bad: bool,
    /// There are other groups in it than the whole match.
    pub groups: bool,
}

impl Template {
    fn literal(&mut self) {
        if self.from < self.at {
            self.pieces.push(Piece::Lit(self.from, self.at));
        }
    }

    fn group(&mut self, group: usize) {
        self.groups |= group > 0;
        self.pieces.push(Piece::Group(group));
        self.from = self.at;
    }

    /// Goes on reading it; false when it takes another turn.
    pub(super) fn go_on(&mut self, p: &mut Process, text: &[u8]) -> bool {
        let mut steps = 0;
        while let Some(&byte) = text.get(self.at) {
            if let Some(number) = &mut self.number {
                if byte.is_ascii_digit() {
                    number.value = number.value.saturating_mul(10).saturating_add(usize::from(byte - b'0'));
                    number.digits = true;
                    self.at += 1;
                } else {
                    if number.braces {
                        if byte != b'}' || !number.digits {
                            break;
                        }
                        self.at += 1;
                    }
                    let value = number.value;
                    self.number = None;
                    self.group(value);
                }
            } else if byte == b'&' {
                self.literal();
                self.at += 1;
                self.group(0);
            } else if byte == b'\\' {
                let (length, braces) = match text[self.at + 1..] {
                    [b'1'..=b'9', ..] => (1, Some(false)),
                    [b'g', b'{', ..] => (3, Some(true)),
                    [b'g', b'0'..=b'9', ..] => (2, Some(false)),
                    [b'g', _, ..] => {
                        self.bad = true;
                        return true;
                    }
                    // The next is no more than itself.
                    [_, ..] => (2, None),
                    // So is this one, as the last.
                    [] => (0, None),
                };
                if length > 0 {
                    self.literal();
                    self.from = self.at + 1;
                    self.number = braces.map(|braces| Number { value: 0, digits: false, braces });
                }
                self.at += length.max(1);
            } else {
                self.at += 1;
            }
            if budget_chunk(p, &mut steps) {
                return false;
            }
        }
        match self.number.take() {
            Some(number) if number.braces => self.bad = true,
            Some(number) => self.group(number.value),
            None => self.literal(),
        }
        true
    }
}

/// The subject with the template in place of the matches.
#[derive(Default)]
pub(super) struct Pour {
    pub out: OutBuf,
    /// The match, what of it: what is before it, then the pieces of the template, and how much of that.
    at: usize,
    piece: usize,
    done: usize,
    /// Bytes that were not charged for.
    bytes: usize,
}

impl Pour {
    #[cfg(test)]
    pub(super) fn progress(&self) -> usize {
        self.at + self.piece + self.done / PART
    }

    /// False when it takes another turn.
    pub(super) fn go_on(&mut self, p: &mut Process, finder: &Finder, subject: &[u8], template: (&Template, &[u8])) -> Result<bool, Exc> {
        /// What the look at a piece costs, in bytes.
        const LOOK: usize = COPY_BYTES_PER_RED / ELEMS_PER_RED;
        loop {
            if is_spent(p) {
                return Ok(false);
            }
            let source = match self.piece.checked_sub(1) {
                None => {
                    let (from, to) = Parts::span(finder, subject.len(), self.at, 0);
                    &subject[from..to]
                }
                Some(piece) => match template.0.pieces.get(piece) {
                    Some(&Piece::Lit(from, to)) => &template.1[from..to],
                    Some(&Piece::Group(group)) => match finder.found(self.at, group) {
                        UNSET => &[],
                        (from, to) => &subject[from..to],
                    },
                    None => {
                        (self.at, self.piece) = (self.at + 1, 0);
                        continue;
                    }
                },
            };
            let rest = &source[self.done..];
            let part = &rest[..rest.len().min(PART)];
            self.out.tail(part.len())?.extend_from_slice(part);
            self.done += part.len();
            self.bytes += part.len() + LOOK;
            charge(p, (self.bytes / COPY_BYTES_PER_RED) as i64);
            self.bytes %= COPY_BYTES_PER_RED;
            if self.done == source.len() {
                if self.at == finder.count {
                    return Ok(true);
                }
                (self.piece, self.done) = (self.piece + 1, 0);
            }
        }
    }
}
