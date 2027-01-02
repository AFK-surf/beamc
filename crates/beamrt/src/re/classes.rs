//! The characters a program tells apart, in classes: a [`dfa`](super::dfa) has one way on for each.
//! [`Making::go_on`] stops wherever it is asked to between two places where a set begins or ends.

use super::chars::{self, LAST, LAST_BYTE};
use super::pcre::{Error, Zero, TOO_LARGE};
use super::program::{One, Op, Program, Text};
use super::vec_size;
use crate::scope::{has_place, has_room_for, keep};
use std::cmp::Reverse;
use std::collections::hash_map::{HashMap, RandomState};
use std::collections::BinaryHeap;
use std::hash::BuildHasher;

/// What an assertion asks of a character next to it.
pub(super) const WORD: u8 = 1;
pub(super) const NEWLINE: u8 = 2;
/// It begins a newline that only the end of the subject follows.
pub(super) const FINAL: u8 = 4;
pub(super) const RETURN: u8 = 8;
pub(super) const FEED: u8 = 16;
/// There is none.
pub(super) const NONE: u8 = 32;

pub(super) struct Classes {
    /// The column of each byte: that of its class, or [`Classes::many`].
    pub low: Box<[u16; 256]>,
    /// The classes of the other characters where they differ, by 64: one class for all with
    /// [`SAME`], or where they are in `blocks`.
    pages: Vec<u16>,
    blocks: Vec<[u16; 64]>,
    /// A character of each class.
    pub sample: Vec<u32>,
    /// What an assertion needs to know of it.
    pub about: Vec<u8>,
    /// Classes with [`FINAL`], and those of the same characters elsewhere.
    finals: Vec<(u16, u16)>,
    /// What assertions there are, as those that ask.
    pub asked: u8,
}

const SAME: u16 = 1 << 15;

impl Classes {
    pub(super) fn size(&self) -> usize {
        size_of_val(&*self.low) + vec_size(&self.pages) + vec_size(&self.blocks) + vec_size(&self.sample) + vec_size(&self.about) + vec_size(&self.finals)
    }

    /// The column of the end of the subject.
    pub(super) fn end(&self) -> u16 {
        self.sample.len() as u16
    }

    /// The column of the bytes of longer characters, but the first where all of those are one class.
    pub(super) fn many(&self) -> u16 {
        self.end() + 1
    }

    pub(super) fn columns(&self) -> usize {
        self.sample.len() + 2
    }

    /// Whether the bytes of a longer character have to be put together.
    pub(super) fn decodes(&self) -> bool {
        !self.pages.is_empty()
    }

    /// The class of a character of more bytes than one.
    #[inline(always)]
    pub(super) fn wide(&self, c: u32) -> u16 {
        let page = self.pages[c as usize >> 6];
        if page & SAME != 0 { page & !SAME } else { self.blocks[page as usize][c as usize & 63] }
    }

    /// The class of the character at `at`, or the end, and the bytes it takes.
    pub(super) fn next(&self, text: Text, at: usize) -> (u16, usize) {
        let Some((c, length)) = text.next(at) else {
            return (self.end(), 0);
        };
        let class = self.of(text, c, at);
        if self.asked & FINAL != 0 && text.finals.contains(&at) {
            let own = self.finals.iter().find(|own| own.0 == class).expect("a newline");
            return (own.1, length);
        }
        (class, length)
    }

    /// The class of the character before `at`, or the end, and the bytes it takes.
    pub(super) fn last(&self, text: Text, at: usize) -> (u16, usize) {
        let Some((_, length)) = text.last(at) else {
            return (self.end(), 0);
        };
        self.next(text, at - length)
    }

    fn none() -> Self {
        Self {
            low: Box::new([0; 256]),
            pages: Vec::new(),
            blocks: Vec::new(),
            sample: Vec::new(),
            about: Vec::new(),
            finals: Vec::new(),
            asked: 0,
        }
    }

    fn of(&self, text: Text, c: u32, at: usize) -> u16 {
        if c >= 0x80 && self.decodes() { self.wide(c) } else { self.low[text.bytes[at] as usize] }
    }

    pub(super) fn about(&self, class: u16) -> u8 {
        self.about.get(class as usize).copied().unwrap_or(NONE)
    }
}

pub(super) struct Making {
    phase: Phase,
    last: u32,
    asked: u8,
    /// Characters and sets that were seen.
    known: HashMap<One, ()>,
    sets: Vec<(u128, Of)>,
    /// Where sets begin and end next, the first first: where, which set, and for which time.
    next: BinaryHeap<Reverse<(u32, u32, u32)>>,
    hashes: [RandomState; 2],
    /// The keys of the sets the place is in, put together, and where that began.
    key: u128,
    from: u32,
    classes: HashMap<u128, u16>,
    /// The class of the longer characters so far, if it is one.
    longer: Option<u16>,
    made: Classes,
}

/// A set, and what tells the places in it from others.
enum Of {
    Char(u32),
    Set(u32),
    Newlines,
}

enum Phase {
    /// Looks at the ops from this on.
    Ops(usize),
    Places,
}

impl Making {
    pub(super) fn new(unicode: bool) -> Self {
        Self {
            phase: Phase::Ops(0),
            last: if unicode { LAST } else { LAST_BYTE },
            asked: 0,
            known: HashMap::new(),
            sets: Vec::new(),
            next: BinaryHeap::new(),
            hashes: [RandomState::new(), RandomState::new()],
            key: 0,
            from: 0,
            classes: HashMap::new(),
            longer: None,
            made: Classes::none(),
        }
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub(super) fn go_on(&mut self, program: &Program, steps: &mut usize) -> Option<Result<Classes, Error>> {
        while let Phase::Ops(at) = self.phase {
            if *steps == 0 {
                return None;
            }
            // As much as one more boundary takes.
            let upto = (at + 8).min(program.ops.len());
            *steps -= 1;
            for op in &program.ops[at..upto] {
                self.look_at(op, program);
            }
            self.phase = Phase::Ops(upto);
            if upto == program.ops.len() {
                if self.asked & WORD != 0 {
                    self.add(One::Set(program.word.expect("there is a word boundary")), program);
                }
                for (what, about) in [(One::Char(0x0D), RETURN), (One::Char(0x0A), FEED)] {
                    if self.asked & about != 0 {
                        self.add(what, program);
                    }
                }
                if self.asked & (NEWLINE | FINAL) != 0 {
                    self.begin(Of::Newlines, program);
                }
                self.phase = Phase::Places;
            }
        }
        loop {
            if *steps == 0 {
                return None;
            }
            *steps -= 1;
            let place = self.next.peek().map_or(self.last + 1, |next| next.0 .0.min(self.last + 1));
            if place > self.from {
                if let Err(e) = self.class(place, program) {
                    return Some(Err(e));
                }
                self.from = place;
            }
            if place > self.last {
                return Some(Ok(self.finish(program)));
            }
            let Reverse((_, set, turn)) = self.next.pop().expect("looked at");
            self.key ^= self.sets[set as usize].0;
            self.push(set, turn + 1, program);
        }
    }

    fn look_at(&mut self, op: &Op, program: &Program) {
        match *op {
            Op::One(one) | Op::Run { one, .. } => self.add(one, program),
            Op::Assert(zero) => {
                self.asked |= match zero {
                    Zero::Word | Zero::NotWord => WORD,
                    Zero::LineStart { .. } | Zero::LineEnd { .. } => NEWLINE,
                    Zero::FinalEnd => FINAL,
                    Zero::Attempt => RETURN | FEED,
                    _ => 0,
                }
            }
            _ => {}
        }
    }

    fn add(&mut self, one: One, program: &Program) {
        if one == One::Any || !has_place(&self.known) || self.known.insert(one, ()).is_some() {
            return;
        }
        self.begin(
            match one {
                One::Char(c) => Of::Char(c),
                One::Set(set) => Of::Set(set),
                One::Any => unreachable!("returned"),
            },
            program,
        );
    }

    fn begin(&mut self, of: Of, program: &Program) {
        let n = self.sets.len() as u32;
        let half = |i: usize| u128::from(self.hashes[i].hash_one(n));
        keep(&mut self.sets, (half(0) << 64 | half(1), of));
        self.push(n, 0, program);
    }

    /// Where `set` begins, or ends if `turn` is odd. (Nowhere if the scope has no room for that, and ends.)
    fn push(&mut self, set: u32, turn: u32, program: &Program) {
        let ranges = match &self.sets[set as usize].1 {
            Of::Char(c) => &[(*c, *c)][..],
            Of::Set(set) => &program.sets[*set as usize].ranges,
            Of::Newlines => program.newlines,
        };
        let places = self.next.len();
        if places == self.next.capacity() && !has_room_for::<[(u32, u32, u32); 2]>(places) {
            return;
        }
        if let Some(&(from, to)) = ranges.get(turn as usize / 2) {
            self.next.push(Reverse((if turn.is_multiple_of(2) { from } else { to + 1 }, set, turn)));
        }
    }

    /// The characters from `from` up to `to` are in the same sets.
    fn class(&mut self, to: u32, program: &Program) -> Result<(), Error> {
        if !has_place(&self.classes) {
            return Err(Error { msg: TOO_LARGE.into(), offset: 0 });
        }
        let next = self.classes.len();
        let from = self.from;
        let class = *self.classes.entry(self.key).or_insert(next as u16);
        if usize::from(class) == next {
            // Two columns are for no character, and a page has a bit of its own.
            if next + 2 + 2 * program.newlines.len() >= usize::from(SAME) {
                return Err(Error { msg: TOO_LARGE.into(), offset: 0 });
            }
            keep(&mut self.made.sample, from);
            let about = self.about(from, program);
            keep(&mut self.made.about, about);
        }
        let made = &mut self.made;
        let bytes = if self.last == LAST { 0x80 } else { 0x100 };
        for c in from..to.min(bytes) {
            made.low[c as usize] = class;
        }
        let from = from.max(bytes);
        if from >= to {
            return Ok(());
        }
        let longer = *self.longer.get_or_insert(class);
        if made.pages.is_empty() {
            if longer == class {
                return Ok(());
            }
            made.pages = vec![SAME | longer; (LAST as usize + 1) >> 6];
        }
        let mut c = from;
        while c < to {
            let page = &mut made.pages[c as usize >> 6];
            let end = to.min((c | 63) + 1);
            if c & 63 == 0 && end - c == 64 {
                *page = SAME | class;
            } else {
                if *page & SAME != 0 {
                    if !crate::scope::grow(&mut made.blocks, 1) {
                        return Err(Error { msg: TOO_LARGE.into(), offset: 0 });
                    }
                    made.blocks.push([*page & !SAME; 64]);
                    *page = made.blocks.len() as u16 - 1;
                }
                made.blocks[*page as usize][c as usize & 63..][..(end - c) as usize].fill(class);
            }
            c = end;
        }
        Ok(())
    }

    fn about(&self, c: u32, program: &Program) -> u8 {
        let mut about = 0;
        for (what, holds) in [
            (WORD, self.asked & WORD != 0 && program.is_word(c)),
            (NEWLINE, self.asked & NEWLINE != 0 && chars::contains(program.newlines, c)),
            (RETURN, self.asked & RETURN != 0 && c == 0x0D),
            (FEED, self.asked & FEED != 0 && c == 0x0A),
        ] {
            if holds {
                about |= what;
            }
        }
        about
    }

    fn finish(&mut self, program: &Program) -> Classes {
        let mut made = core::mem::replace(&mut self.made, Classes::none());
        made.asked = self.asked;
        if self.asked & FINAL != 0 {
            for class in 0..made.sample.len() {
                if chars::contains(program.newlines, made.sample[class]) {
                    made.finals.push((class as u16, made.sample.len() as u16));
                    made.sample.push(made.sample[class]);
                    made.about.push(made.about[class] | FINAL);
                }
            }
        }
        if self.last == LAST {
            let many = made.many();
            made.low[0x80..].fill(many);
            if !made.decodes() {
                made.low[0xC0..].fill(self.longer.expect("there are longer characters"));
            }
        }
        made
    }
}
