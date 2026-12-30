//! What a match begins with, or has in it, so a search can pass over text without a look at each
//! character.

use super::chars::Low;
use super::pcre::{Node, Parsed, END};
use super::program::{Marked, One, Op, Program, NONE};
use memchr::memmem::Finder;
use regex_automata::util::prefilter::Prefilter;
use regex_automata::{MatchKind, Span};

#[derive(Default)]
pub(super) struct Lead {
    /// Finds where a match may begin: every one begins with one of these.
    starts: Option<Starts>,
    /// They are all the matches there are.
    pub exact: bool,
    /// The bytes a match may begin with, for one that is not found that way.
    pub first: Option<Box<[bool; 256]>>,
    /// What every match has in it.
    within: Option<Finder<'static>>,
    /// The bytes that may come before that in a match, if they tell where one may begin.
    before: Option<Box<[bool; 256]>>,
}

enum Starts {
    Any(Prefilter),
    /// More bytes than are looked for at once: a table is made faster than anything else.
    Bytes(Box<[bool; 256]>),
}

impl Starts {
    fn new(found: &[Vec<u8>]) -> Option<Self> {
        if found.len() > 3 && found.iter().all(|own| own.len() == 1) {
            let mut bytes = Box::new([false; 256]);
            found.iter().for_each(|own| bytes[usize::from(own[0])] = true);
            return Some(Self::Bytes(bytes));
        }
        Prefilter::new(MatchKind::LeftmostFirst, found).filter(Prefilter::is_fast).map(Self::Any)
    }

    fn find(&self, bytes: &[u8], part: Span) -> Option<(usize, usize)> {
        match self {
            Self::Any(own) => own.find(bytes, part).map(|own| (own.start, own.end)),
            Self::Bytes(own) => {
                let found = bytes[part.start..part.end].iter().position(|&byte| own[usize::from(byte)])?;
                Some((part.start + found, part.start + found + 1))
            }
        }
    }

    fn size(&self) -> usize {
        match self {
            Self::Any(own) => own.memory_usage(),
            Self::Bytes(_) => 256,
        }
    }
}

/// Bytes looked through between two looks at the steps that are left.
const AT_ONCE: usize = 1 << 15;
/// Literals looked for, and their bytes.
const MANY: usize = 64;
const LONG: usize = 24;
/// Ops looked at for each literal there may be.
const AT_MOST: usize = 40;

/// A [`Lead`] that is being made, for a program written from the tree of a pattern.
#[derive(Default)]
pub(super) struct Making {
    phase: Phase,
    lead: Lead,
}

#[derive(Default)]
enum Phase {
    /// Looks for literals of the kind at this place of [`KINDS`]: each looks at so many ops at most.
    #[default]
    Start,
    Literals(usize),
    Within,
    /// Looks at the ops from this on for what comes before the last of a text.
    Before(usize, Before),
    First,
}

/// How long literals are and how many. The longer they are the fewer places they are found at; but the
/// more they are, the more.
const KINDS: [(usize, usize); 6] = [(LONG, MANY), (6, 16), (4, 16), (3, 16), (2, 32), (1, 32)];

/// The bytes that a program takes before the last op that takes `last`.
struct Before {
    text: Vec<u8>,
    so_far: Low,
    before: Option<Low>,
}

impl Making {
    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub(super) fn go_on(&mut self, program: &Program, parsed: &Parsed, steps: &mut usize) -> Option<Lead> {
        let unicode = parsed.opts.unicode;
        let lead = &mut self.lead;
        loop {
            if *steps == 0 {
                return None;
            }
            *steps -= 1;
            self.phase = match &mut self.phase {
                Phase::Start if program.at_start => return Some(core::mem::take(lead)),
                Phase::Start => Phase::Literals(0),
                Phase::Literals(kind) => {
                    let (longest, most) = KINDS[*kind];
                    let mut left = AT_MOST * most;
                    let found = Literals::of(program, unicode, longest, most, &mut left);
                    *steps = steps.saturating_sub(AT_MOST * most - left);
                    match found {
                        Some(found) if longest != LONG || found.len() <= 16 || found.iter().all(|own| own.1) => {
                            if found.iter().all(|own| !own.0.is_empty()) {
                                let exact = found.iter().all(|own| own.1);
                                let found: Vec<_> = found.into_iter().map(|own| own.0).collect();
                                lead.starts = Starts::new(&found);
                                lead.exact = exact && lead.starts.is_some();
                            }
                            Phase::Within
                        }
                        _ if *kind + 1 < KINDS.len() => Phase::Literals(*kind + 1),
                        _ => Phase::Within,
                    }
                }
                Phase::Within => {
                    let sure = lead.starts.as_ref().is_some_and(|own| !matches!(own, Starts::Bytes(_)) || lead.exact);
                    let text = if sure { None } else { within(parsed) };
                    *steps = steps.saturating_sub(16);
                    match text {
                        None => Phase::First,
                        Some(text) => {
                            // What backtracks goes to other places than the next op.
                            let from = if parsed.backtracks { program.ops.len() } else { 0 };
                            Phase::Before(from, Before { text, so_far: [0; 4], before: None })
                        }
                    }
                }
                Phase::Before(from, own) => {
                    let upto = program.ops.len().min(*from + 64);
                    let last = u32::from(own.text[own.text.len() - 1]);
                    for op in &program.ops[*from..upto] {
                        if let Op::One(one) | Op::Run { one, .. } = *op {
                            if *op == Op::One(One::Char(last)) {
                                own.before = Some(own.so_far);
                            }
                            add_first(program, one, unicode, &mut own.so_far);
                        }
                    }
                    *steps = steps.saturating_sub(8);
                    if upto < program.ops.len() {
                        *from = upto;
                        continue;
                    }
                    lead.within = Some(Finder::new(&own.text).into_owned());
                    // They tell nothing if they are most.
                    let before = own.before.filter(|own| own[0] >> b' ' & 1 == 0);
                    if let Some(before) = before {
                        lead.before = Some(bytes(before));
                        // One text is found at fewer places than one of many bytes.
                        lead.starts = None;
                    }
                    Phase::First
                }
                Phase::First => {
                    if lead.starts.is_none() && parsed.backtracks {
                        let (found, looked) = first(program, unicode);
                        *steps = steps.saturating_sub(looked);
                        lead.first = found;
                    }
                    return Some(core::mem::take(lead));
                }
            };
        }
    }
}

/// The bytes in a table, which is looked up faster.
fn bytes(low: Low) -> Box<[bool; 256]> {
    Box::new(core::array::from_fn(|byte| low[byte / 64] >> (byte % 64) & 1 != 0))
}

impl Lead {
    pub(super) fn size(&self) -> usize {
        self.starts.as_ref().map_or(0, Starts::size)
            + self.within.as_ref().map_or(0, |own| own.needle().len())
            + 256 * (usize::from(self.first.is_some()) + usize::from(self.before.is_some()))
    }

    /// Whether [`Lead::next_start`] tells where a match may begin,
    pub(super) fn has_starts(&self) -> bool {
        self.starts.is_some()
    }

    /// ... or [`Lead::start_before`].
    pub(super) fn starts_before(&self) -> bool {
        self.before.is_some()
    }

    /// Where a match may begin that begins at `at` or after it, when what every match has in it is
    /// at `within` first.
    pub(super) fn start_before(&self, bytes: &[u8], at: usize, within: usize) -> usize {
        let before = self.before.as_ref().expect("asked for by one that knows");
        let from = at.max(within.saturating_sub(AT_ONCE));
        let last = bytes[from..within].iter().rposition(|&byte| !before[usize::from(byte)]);
        last.map_or(at, |last| from + last + 1)
    }

    /// Goes on from `at` to where a match may begin. `Err` has where it is when the steps, which it
    /// counts down, are not enough.
    pub(super) fn next_start(&self, bytes: &[u8], at: usize, steps: &mut usize) -> Result<Option<(usize, usize)>, usize> {
        let starts = self.starts.as_ref().expect("asked for by one that knows");
        // A literal may begin before a place to stop at and end after it.
        in_parts(bytes, at, 2 * LONG, steps, |part| starts.find(bytes, part))
    }

    /// Whether what every match has is at `at` or after it, as [`Lead::next_start`]; where it is.
    pub(super) fn next_within(&self, bytes: &[u8], at: usize, steps: &mut usize) -> Result<Option<usize>, usize> {
        let Some(within) = &self.within else {
            return Ok(Some(usize::MAX));
        };
        let found = in_parts(bytes, at, within.needle().len(), steps, |part| {
            within.find(&bytes[part.start..part.end]).map(|own| (part.start + own, part.end))
        });
        found.map(|found| found.map(|own| own.0))
    }
}

fn in_parts(
    bytes: &[u8],
    mut at: usize,
    longest: usize,
    steps: &mut usize,
    find: impl Fn(Span) -> Option<(usize, usize)>,
) -> Result<Option<(usize, usize)>, usize> {
    loop {
        if *steps == 0 {
            return Err(at);
        }
        let end = bytes.len().min(at + AT_ONCE + longest);
        let found = find(Span { start: at, end });
        *steps = steps.saturating_sub(1 + (found.map_or(end, |own| own.0) - at) / 64);
        // What begins further on may be cut off.
        if end == bytes.len() || found.is_some_and(|own| own.0 < at + AT_ONCE) {
            return Ok(found);
        }
        at += AT_ONCE;
    }
}

/// The literals a program's matches begin with, in the order it tries them.
struct Literals<'a, 'b> {
    program: &'a Program,
    unicode: bool,
    longest: usize,
    most: usize,
    /// Each, and whether it is a whole match.
    found: Vec<(Vec<u8>, bool)>,
    /// Ops to look at yet.
    left: &'b mut usize,
}

impl Literals<'_, '_> {
    fn of(program: &Program, unicode: bool, longest: usize, most: usize, left: &mut usize) -> Option<Vec<(Vec<u8>, bool)>> {
        let mut own = Literals { program, unicode, longest, most, found: Vec::new(), left };
        own.look()?;
        Some(own.found)
    }

    fn look(&mut self) -> Option<()> {
        // What to go on with: the op, what came before it, and whether that is all there was.
        let mut next = vec![(0, Vec::new(), true)];
        while let Some((pc, so_far, exact)) = next.pop() {
            *self.left = self.left.checked_sub(1)?;
            if self.found.len() + next.len() > self.most {
                return None;
            }
            match self.program.ops[pc as usize] {
                Op::Match => self.found.push((so_far, exact)),
                Op::Fail => {}
                Op::Open(_) | Op::Close(_) | Op::Here(_) => next.push((pc + 1, so_far, exact)),
                Op::Assert(_) | Op::Begin | Op::Mark(_, Marked::Atomic | Marked::Ahead) => next.push((pc + 1, so_far, false)),
                // The end of what is looked at ahead: nothing if it must not be there.
                Op::Cut(_) if self.program.ops[pc as usize + 1] == Op::Fail => {}
                Op::Cut(_) if !matches!(self.program.ops[pc as usize + 1], Op::GoTo(_)) => next.push((pc + 1, so_far, false)),
                Op::Mark(_, Marked::Behind(after)) if after != NONE => next.push((after, so_far, false)),
                Op::Jump(to) => next.push((to, so_far, exact)),
                Op::Split(first, second) => {
                    next.push((second, so_far.clone(), exact));
                    next.push((first, so_far, exact));
                }
                Op::One(one) => {
                    if so_far.len() >= self.longest || !self.chars(one, pc + 1, &so_far, exact, &mut next) {
                        self.found.push((so_far, false));
                    }
                }
                Op::Run { one, lo: 1.., .. } => {
                    let from = next.len();
                    if so_far.len() < self.longest && self.chars(one, pc, &so_far, false, &mut next) {
                        // More may follow.
                        self.found.extend(next.drain(from..).rev().map(|own| (own.1, false)));
                    } else {
                        self.found.push((so_far, false));
                    }
                }
                _ => self.found.push((so_far, false)),
            }
        }
        (self.found.len() <= self.most).then_some(())
    }

    /// Goes on at `pc` after each character `one` matches; false if those are too many.
    fn chars(&self, one: One, pc: u32, so_far: &[u8], exact: bool, next: &mut Vec<(u32, Vec<u8>, bool)>) -> bool {
        let single;
        let ranges = match one {
            One::Any | One::Dot => return false,
            One::Char(c) => {
                single = [(c, c)];
                &single[..]
            }
            One::Set(set) => &self.program.sets[set as usize].ranges,
        };
        let many: usize = ranges.iter().take(self.most + 1).map(|&(from, to)| (to - from) as usize + 1).sum();
        // A character more of so many kinds is worth less than it costs.
        if many > if so_far.is_empty() { self.most.min(32) } else { 4 } {
            return false;
        }
        for c in ranges.iter().rev().flat_map(|&(from, to)| (from..=to).rev()) {
            let mut own = so_far.to_vec();
            if self.unicode && c >= 0x80 {
                let Some(c) = char::from_u32(c) else { continue };
                own.extend(c.encode_utf8(&mut [0; 4]).bytes());
            } else {
                own.push(c as u8);
            }
            next.push((pc, own, exact));
        }
        true
    }
}

/// The bytes matches begin with, if none matches nothing and they are not most; and how many ops were
/// looked at, which are a thousand at most.
fn first(program: &Program, unicode: bool) -> (Option<Box<[bool; 256]>>, usize) {
    let mut first = [0; 4];
    let mut seen = std::collections::HashSet::new();
    let mut next = vec![0];
    while let Some(pc) = next.pop() {
        if !seen.insert(pc) {
            continue;
        }
        if seen.len() > 1000 {
            return (None, seen.len());
        }
        match program.ops[pc as usize] {
            Op::One(one) => add_first(program, one, unicode, &mut first),
            Op::Run { one, lo, .. } => {
                add_first(program, one, unicode, &mut first);
                if lo == 0 {
                    next.push(pc + 1);
                }
            }
            Op::LineBreak => {
                for &(from, to) in program.breaks {
                    for c in from..=to {
                        add_first(program, One::Char(c), unicode, &mut first);
                    }
                }
            }
            Op::Fail => {}
            Op::Cut(_) if program.ops[pc as usize + 1] == Op::Fail => {}
            Op::Cut(_) if !matches!(program.ops[pc as usize + 1], Op::GoTo(_)) => next.push(pc + 1),
            Op::Open(_) | Op::Close(_) | Op::Here(_) | Op::Assert(_) | Op::Begin | Op::Mark(_, Marked::Atomic | Marked::Ahead) => next.push(pc + 1),
            Op::Mark(_, Marked::Behind(after)) if after != NONE => next.push(after),
            Op::Jump(to) => next.push(to),
            Op::Split(a, b) => next.extend([a, b]),
            _ => return (None, seen.len()),
        }
    }
    (first.iter().any(|&own| own != u64::MAX).then(|| bytes(first)), seen.len())
}

fn add_first(program: &Program, one: One, unicode: bool, first: &mut Low) {
    let last = if unicode { 0x80 } else { 0x100 };
    let (low, longer) = match one {
        One::Any | One::Dot => ([u64::MAX; 4], true),
        One::Char(c) => {
            let mut low = [0; 4];
            if let Some(own) = low.get_mut(c as usize / 64) {
                *own = 1 << (c % 64);
            }
            (low, c >= last)
        }
        One::Set(set) => {
            let set = &program.sets[set as usize];
            (set.low, set.ranges.last().is_some_and(|own| own.1 >= last))
        }
    };
    first.iter_mut().zip(low).take(last as usize / 64).for_each(|(first, own)| *first |= own);
    if longer {
        (first[2], first[3]) = (u64::MAX, u64::MAX);
    }
}

/// The longest text that is in all that `parsed` matches; of one character, a rare one.
fn within(parsed: &Parsed) -> Option<Vec<u8>> {
    let mut best: Vec<u8> = Vec::new();
    let mut so_far = Vec::new();
    let mut take = |so_far: &mut Vec<u8>| {
        let rare = |text: &[u8]| (text.len(), text.first().is_some_and(|c| !c.is_ascii_alphanumeric() && *c != b' '));
        if rare(so_far) > rare(&best) {
            best.clone_from(so_far);
        }
        so_far.clear();
    };
    let mut next = vec![parsed.root];
    // As deep as groups nest at most, but there may be many side by side.
    let mut left = 1000;
    while let Some(id) = next.pop() {
        let (mut item, last) = match parsed.nodes[id as usize] {
            Node::Seq(first, last) => (first, last),
            _ => (id, id),
        };
        while item != END {
            let own = item;
            item = if own == last { END } else { parsed.next[own as usize] };
            left -= 1;
            if left == 0 {
                return None;
            }
            match parsed.nodes[own as usize] {
                Node::Char(c) if so_far.len() < 64 => {
                    if parsed.opts.unicode && c >= 0x80 {
                        so_far.extend(char::from_u32(c)?.encode_utf8(&mut [0; 4]).bytes());
                    } else {
                        so_far.push(c as u8);
                    }
                    continue;
                }
                // Nothing comes between what is before and after it.
                Node::Assert(_) | Node::Empty | Node::Keep => continue,
                Node::Capture(_, body) | Node::Atomic(body) | Node::Repeat { body, min: 1.., .. } => next.push(body),
                _ => {}
            }
            take(&mut so_far);
        }
        take(&mut so_far);
    }
    (!best.is_empty()).then_some(best)
}
