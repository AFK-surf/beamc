//! Searches with programs that never need to backtrack. The states of an automaton are made when a
//! search first comes to them: ahead, from where the search begins to where the match ends, and back
//! from there to where it begins. For the groups the ops are walked once more, from the beginning to
//! the end; what the way back went through tells at each choice which side leads to that end.
//!
//! So a search takes a time that grows with the text, whatever the pattern is, and
//! [`Search::go_on`] stops wherever it is asked to.

use super::classes::{Classes, FEED, FINAL, NEWLINE, NONE, RETURN, WORD};
use super::pcre::Zero;
use super::program::{How, Op, Program, Regular, Text};
use super::search::{Groups, Rules, Want, UNSET};
use super::{arc_size, vec_size};
use crate::scope::keep;
use std::collections::hash_map::RandomState;
use std::sync::Arc;

/// Goes to a state: its row, and what has to be looked at on the way.
type To = u32;

/// Nobody has gone there yet.
const UNKNOWN: To = 1 << 31;
/// The match ends before this character; on the way back: it may begin after it.
const HIT: To = 1 << 30;
/// Nothing can come of what follows.
const DEAD: To = 1 << 29;
/// Nothing has begun: a search may go on where the next match can begin.
const BARE: To = 1 << 28;
/// The character has to be put together from its bytes.
const LONGER: To = 1 << 27;
const ROW: To = LONGER - 1;

// The first number of a state's key is what the character before the place is (on the way back: after
// it), and ahead these.
/// A match may begin here.
const SEED: u32 = 1 << 8;
/// ... and after each character.
const KEEP: u32 = 1 << 9;
/// One that begins here may not be empty,
const NONEMPTY: u32 = 1 << 10;
/// ... nor any later one.
const NEVER_EMPTY: u32 = 1 << 11;
/// The search began here.
const ORIGIN: u32 = 1 << 12;

/// Bytes the states of a direction may take before they are forgotten; more if a few would not fit, and
/// less where a scope has little room. (Tests have them forgotten all the time.)
const ROOM: usize = if cfg!(test) { 1 } else { 1 << 20 };

/// Whether the scope, if `key` is long, has room for a copy of it to keep. If not it ends.
fn fits(key: &[u32]) -> bool {
    key.len() <= crate::scope::WIDE || crate::scope::has_room_for::<u32>(key.len())
}

struct Half {
    trans: Vec<To>,
    /// What each state is; its rows are as far apart as `1 << shift`.
    keys: Vec<Arc<[u32]>>,
    rows: hashbrown::HashMap<Arc<[u32]>, u32, RandomState>,
    /// Bytes of the keys, which both have.
    shared: usize,
    /// The rows searches begin in, by the first number of the key.
    begun: Vec<(u32, u32)>,
    shift: u32,
    /// Bytes the states take, whether they may take more than they should, and how often they were
    /// forgotten.
    bytes: usize,
    lenient: bool,
    forgotten: usize,
}

impl Half {
    fn new(columns: usize) -> Self {
        let shift = columns.next_power_of_two().trailing_zeros();
        Self { trans: Vec::new(), keys: Vec::new(), rows: Default::default(), shared: 0, begun: Vec::new(), shift, bytes: 0, lenient: false, forgotten: 0 }
    }

    fn size(&self) -> usize {
        vec_size(&self.trans) + vec_size(&self.keys) + self.shared + self.rows.allocation_size() + vec_size(&self.begun)
    }

    fn forget(&mut self) {
        self.trans.clear();
        self.keys.clear();
        self.rows.clear();
        self.begun.clear();
        (self.bytes, self.shared) = (0, 0);
        self.forgotten += 1;
    }

    fn key(&self, row: u32) -> &Arc<[u32]> {
        &self.keys[(row >> self.shift) as usize]
    }

    fn row(&mut self, key: &[u32], classes: &Classes, ops: usize) -> u32 {
        if let Some(&row) = self.rows.get(key) {
            return row;
        }
        let columns = 1 << self.shift;
        let bytes = columns * size_of::<To>() + size_of_val(key) + 128;
        // While the rows move to a place twice as large they take three times their size.
        let room = crate::account::room().saturating_add(self.bytes) / 4;
        let most = ROOM.max(8 * (columns + ops) * size_of::<To>()).min(ROW as usize).min(room);
        if self.bytes + bytes > most && !self.lenient {
            self.forget();
        }
        self.bytes += bytes;
        let key: Arc<[u32]> = key.into();
        self.shared += arc_size(&key);
        let row = self.trans.len() as u32;
        self.trans.resize(row as usize + columns, UNKNOWN);
        self.trans[row as usize + usize::from(classes.many())] = if classes.decodes() { LONGER } else { row };
        self.keys.push(Arc::clone(&key));
        self.rows.insert(key, row);
        row
    }

    /// The state with nothing but `head`, where searches begin.
    fn begin(&mut self, head: u32, rest: &[u32], classes: &Classes, ops: usize) -> u32 {
        if let Some(own) = self.begun.iter().find(|own| own.0 == head) {
            return own.1;
        }
        let row = match rest {
            [] => self.row(&[head], classes, ops),
            _ => self.row(&[&[head], rest].concat(), classes, ops),
        };
        self.begun.push((head, row));
        row
    }
}

/// Which ops were looked at since the last [`Seen::anew`].
///
/// A loop ends with a time that matches nothing, so where an op leads to depends on the loops around
/// it that began a time at this place, too. If one did, so did those in it: the level is how many
/// loops there are from the outermost of them on, as counted by [`up`] and [`round`], 0 if none did.
/// What is at a level leads to no more than what is below.
struct Seen {
    marks: Vec<u32>,
    now: u32,
    levels: u32,
}

impl Seen {
    fn new(ops: usize, loops: usize) -> Self {
        Self { marks: vec![0; ops], now: 1, levels: loops as u32 + 1 }
    }

    fn anew(&mut self) {
        if self.now > u32::MAX - 2 * self.levels {
            self.marks.fill(0);
            self.now = 1;
        }
        self.now += self.levels;
    }

    /// Whether this is the first time for `pc` at this level, and at those above.
    #[inline(always)]
    fn first(&mut self, pc: u32, level: u32) -> bool {
        let mark = &mut self.marks[pc as usize];
        let now = self.now + level;
        let first = *mark < now;
        *mark = (*mark).max(now);
        first
    }
}

/// The level where the loop with the register `reg` begins a time.
fn up(program: &Program, reg: u32, level: u32) -> u32 {
    level.max(program.regs as u32 - reg)
}

/// The level after the loop with the register `reg`, if this time matched nothing.
fn round(program: &Program, reg: u32, level: u32) -> Option<u32> {
    let own = program.regs as u32 - reg;
    (level >= own).then_some(if level == own { 0 } else { level })
}

/// What searches with a program keep for the next: there is one for each that runs.
pub(super) struct Cache {
    ahead: Half,
    back: Half,
    seen: Seen,
    /// Ops that the next state has.
    taken: Seen,
    key: Vec<u32>,
    /// Ops to look at, and at which level.
    work: Vec<(u32, u32)>,
    /// How far it was when the steps were not enough: at which op of the state before, and whether
    /// the match ends, or begins.
    looking: Option<(usize, bool)>,
    walk: Walk,
}

/// Where the character that is looked at stands: what is before and after the place.
#[derive(Clone, Copy)]
struct Place {
    before: u8,
    after: u8,
    origin: bool,
}

impl Place {
    fn holds(self, zero: Zero) -> bool {
        let (before, after) = (|what: u8| self.before & what != 0, |what: u8| self.after & what != 0);
        match zero {
            Zero::Start => before(NONE),
            Zero::End => after(NONE),
            Zero::FinalEnd => after(NONE | FINAL),
            Zero::LineStart { notbol } if before(NONE) => !notbol,
            Zero::LineStart { .. } => before(NEWLINE) && !after(NONE),
            Zero::LineEnd { noteol } if after(NONE) => !noteol,
            Zero::LineEnd { .. } => after(NEWLINE),
            Zero::Word => before(WORD) != after(WORD),
            Zero::NotWord => before(WORD) == after(WORD),
            Zero::Attempt => self.origin || !(before(RETURN) && after(FEED)),
            Zero::Origin | Zero::NotCrLf => unreachable!("needs to backtrack"),
        }
    }
}

/// Takes the character after all that comes first ([`How::Lazy`]).
const STAY: u32 = 1 << 31;

impl Cache {
    pub(super) fn new(program: &Program, regular: &Regular) -> Self {
        let columns = regular.classes.columns();
        Self {
            ahead: Half::new(columns),
            back: Half::new(columns),
            seen: Seen::new(program.ops.len(), program.regs),
            taken: Seen::new(program.ops.len(), 0),
            key: Vec::new(),
            work: Vec::new(),
            looking: None,
            walk: Walk::default(),
        }
    }

    /// Bytes it holds besides itself.
    pub(super) fn size(&self) -> usize {
        self.ahead.size()
            + self.back.size()
            + vec_size(&self.seen.marks)
            + vec_size(&self.taken.marks)
            + vec_size(&self.key)
            + vec_size(&self.work)
            + self.walk.size()
    }

    /// Where the state at `row` goes with a character of the class `column`; `None` when the steps are
    /// not enough, and then it goes on when it is asked for the same again.
    #[cold]
    #[inline(never)]
    fn go_ahead(&mut self, program: &Program, regular: &Regular, row: u32, column: u16, steps: &mut usize) -> Option<To> {
        let classes = &regular.classes;
        let from = Arc::clone(self.ahead.key(row));
        let head = from[0];
        let about = classes.about(column);
        let place = Place { before: head as u8, after: about, origin: head & ORIGIN != 0 };
        let c = classes.sample.get(usize::from(column)).copied();
        // Which of `from` it is at, the program itself being the last, and whether the match ends.
        let (mut at, mut hit) = self.looking.take().unwrap_or_else(|| {
            self.key.clear();
            keep(&mut self.key, 0);
            self.seen.anew();
            self.taken.anew();
            (0, false)
        });
        while !hit {
            let nonempty = at == from.len() && head & NONEMPTY != 0;
            let Some(ends) = self.look(program, place, c, nonempty, steps) else {
                self.looking = Some((at, false));
                return None;
            };
            hit = ends;
            at += 1;
            match from.get(at) {
                Some(&pc) => keep(&mut self.work, (pc, 0)),
                None if at == from.len() && head & SEED != 0 => keep(&mut self.work, (0, 0)),
                None => break,
            }
        }
        self.work.clear();
        let mut to = if hit { HIT } else { 0 };
        let mut next = u32::from(about & (WORD | NEWLINE | RETURN));
        if !hit && head & KEEP != 0 {
            next |= SEED | KEEP;
            if head & NEVER_EMPTY != 0 {
                next |= NONEMPTY | NEVER_EMPTY;
            }
        }
        *steps = steps.saturating_sub(1 + classes.columns() / 16);
        if c.is_none() || self.key.len() == 1 && next & SEED == 0 {
            to |= DEAD;
        } else {
            self.key[0] = next;
            if self.key.len() == 1 {
                to |= BARE;
            }
            if !fits(&self.key) {
                *steps = 0;
                return None;
            }
            let forgotten = self.ahead.forgotten;
            to |= self.ahead.row(&self.key, classes, program.ops.len());
            if forgotten != self.ahead.forgotten {
                return Some(to);
            }
        }
        self.ahead.trans[row as usize + usize::from(column)] = to;
        Some(to)
    }

    /// Adds the ops that those in `work` lead to and that take `c`, in the order they are tried.
    /// Whether the match ends here instead of what would be tried next.
    fn look(&mut self, program: &Program, place: Place, c: Option<u32>, nonempty: bool, steps: &mut usize) -> Option<bool> {
        let takes = |one| c.is_some_and(|c| program.matches(one, c));
        while let Some((pc, level)) = self.work.pop() {
            if *steps == 0 {
                keep(&mut self.work, (pc, level));
                return None;
            }
            *steps -= 1;
            if pc & STAY != 0 {
                self.take(pc & !STAY);
                continue;
            }
            if !self.seen.first(pc, level) {
                continue;
            }
            match program.ops[pc as usize] {
                Op::One(one) => {
                    if takes(one) {
                        self.take(program.settle(pc + 1));
                    }
                }
                Op::Run { one, how, .. } => match (takes(one), how) {
                    (true, How::Possessive) => self.take(pc),
                    (true, How::Greedy) => {
                        self.take(pc);
                        keep(&mut self.work, (pc + 1, level));
                    }
                    (true, How::Lazy) => {
                        keep(&mut self.work, (pc | STAY, level));
                        keep(&mut self.work, (pc + 1, level));
                    }
                    (false, _) => keep(&mut self.work, (pc + 1, level)),
                },
                Op::Assert(zero) => {
                    if place.holds(zero) {
                        keep(&mut self.work, (pc + 1, level));
                    }
                }
                Op::Split(first, second) => {
                    keep(&mut self.work, (second, level));
                    keep(&mut self.work, (first, level));
                }
                Op::Loop { reg, body, greedy } => match round(program, reg, level) {
                    Some(level) => keep(&mut self.work, (pc + 1, level)),
                    None if greedy => {
                        keep(&mut self.work, (pc + 1, 0));
                        keep(&mut self.work, (body, level));
                    }
                    None => {
                        keep(&mut self.work, (body, level));
                        keep(&mut self.work, (pc + 1, 0));
                    }
                },
                Op::Jump(to) => keep(&mut self.work, (to, level)),
                Op::Open(_) | Op::Close(_) => keep(&mut self.work, (pc + 1, level)),
                Op::Here(reg) => keep(&mut self.work, (pc + 1, up(program, reg, level))),
                Op::Match if !nonempty => return Some(true),
                Op::Match | Op::Fail => {}
                _ => unreachable!("needs to backtrack"),
            }
        }
        Some(false)
    }

    fn take(&mut self, pc: u32) {
        if self.taken.first(pc, 0) {
            keep(&mut self.key, pc);
        }
    }

    /// Puts into `key` the ops that take a character of the class `column` before the place and lead
    /// to those of the state at `row`; whether the program itself leads to them.
    fn look_back(&mut self, program: &Program, regular: &Regular, row: u32, column: u16, origin: bool, steps: &mut usize) -> Option<bool> {
        let classes = &regular.classes;
        let from = Arc::clone(self.back.key(row));
        let about = classes.about(column);
        let place = Place { before: about, after: from[0] as u8, origin };
        let c = classes.sample.get(usize::from(column)).copied();
        let takes = |one| c.is_some_and(|c| program.matches(one, c));
        let (_, mut hit) = self.looking.take().unwrap_or_else(|| {
            self.key.clear();
            keep(&mut self.key, u32::from(about & (WORD | NEWLINE | FINAL | FEED)));
            self.seen.anew();
            self.taken.anew();
            from[1..].iter().for_each(|&pc| keep(&mut self.work, (pc, 0)));
            (0, false)
        });
        while let Some((pc, _)) = self.work.pop() {
            if *steps == 0 {
                keep(&mut self.work, (pc, 0));
                self.looking = Some((0, hit));
                return None;
            }
            *steps -= 1;
            if !self.seen.first(pc, 0) {
                continue;
            }
            hit |= pc == 0;
            if let Op::Run { one, .. } = program.ops[pc as usize] {
                if takes(one) {
                    self.take(pc);
                }
            }
            regular.sources(pc).iter().for_each(|&pc| keep(&mut self.work, (pc, 0)));
            let Some(before) = pc.checked_sub(1) else { continue };
            let leads = match program.ops[before as usize] {
                Op::One(one) => {
                    if takes(one) {
                        self.take(before);
                    }
                    false
                }
                Op::Assert(zero) => place.holds(zero),
                Op::Run { .. } | Op::Open(_) | Op::Close(_) | Op::Here(_) | Op::Loop { .. } => true,
                _ => false,
            };
            if leads {
                keep(&mut self.work, (before, 0));
            }
        }
        self.key[1..].sort_unstable();
        Some(hit)
    }

    /// As [`Cache::go_ahead`], back.
    #[cold]
    #[inline(never)]
    fn go_back(&mut self, program: &Program, regular: &Regular, row: u32, column: u16, steps: &mut usize) -> Option<To> {
        let mut to = if self.look_back(program, regular, row, column, false, steps)? { HIT } else { 0 };
        *steps = steps.saturating_sub(1 + regular.classes.columns() / 16);
        if self.key.len() == 1 {
            to |= DEAD;
        } else {
            if !fits(&self.key) {
                *steps = 0;
                return None;
            }
            let forgotten = self.back.forgotten;
            to |= self.back.row(&self.key, &regular.classes, program.ops.len());
            if forgotten != self.back.forgotten {
                return Some(to);
            }
        }
        self.back.trans[row as usize + usize::from(column)] = to;
        Some(to)
    }
}

/// How the groups are found.
#[derive(Default)]
struct Walk {
    /// Where the way back was at `top` and each byte before it, one after the other.
    rows: Vec<u32>,
    top: usize,
    /// Where `rows` began anew on the way, and in what state: it does not keep more than a part.
    parts: Vec<(usize, Arc<[u32]>)>,
    pc: u32,
    level: u32,
    /// It stopped before it came to a character.
    midway: bool,
    /// Where the groups that are not closed yet begin.
    opened: Vec<usize>,
    /// Choices, and what to undo before the next of them.
    trail: Vec<Entry>,
}

enum Entry {
    Choice(u32, u32),
    Group(u32, (usize, usize)),
    Open(u32, usize),
}

impl Walk {
    fn size(&self) -> usize {
        let keys: usize = self.parts.iter().map(|part| arc_size(&part.1)).sum();
        vec_size(&self.rows) + vec_size(&self.opened) + vec_size(&self.trail) + vec_size(&self.parts) + keys
    }

    /// Where a repetition gets to from `at` as long as the way back stays in the state at `row`.
    fn stay(&self, text: Text, at: usize, row: u32, steps: &mut usize) -> usize {
        let rows = &self.rows[..=self.top - at];
        let same = rows.iter().rev().take(steps.saturating_mul(8).saturating_add(1)).take_while(|&&own| own == row).count();
        *steps = steps.saturating_sub(same / 8);
        let mut at = (at + same).min(self.top);
        while !text.is_boundary(at) {
            at += 1;
        }
        at
    }

    fn begin(&mut self, at: usize, row: u32, key: &Arc<[u32]>) {
        self.rows.clear();
        self.rows.push(row);
        self.top = at;
        self.parts.push((at, Arc::clone(key)));
    }
}

/// Whether the op `pc` is one of those that lead to the end, by the state of the way back.
#[inline]
fn leads(state: &[u32], pc: u32) -> bool {
    let ways = &state[1..];
    if ways.len() <= 8 { ways.contains(&pc) } else { ways.binary_search(&pc).is_ok() }
}

/// Bytes of which the way back is kept at once. (Tests have many parts.)
const PART: usize = if cfg!(test) { 4 } else { 1 << 14 };

enum Phase {
    /// Looks for where a match may begin.
    Skip,
    Ahead,
    Back,
    Walk,
    /// Goes back once more over a part of the way, down to here.
    Again(usize),
}

pub(super) struct Search {
    cache: Box<Cache>,
    phase: Phase,
    origin: usize,
    rules: Rules,
    want: Want,
    row: u32,
    at: usize,
    begin: usize,
    end: usize,
    /// What the text is to be looked at closely for, and how much looking where a match may begin has
    /// saved.
    stops: To,
    skips: usize,
    skipped: usize,
    /// How far what every match has in it was looked for in vain, or where it is and where a match
    /// that has it there may begin.
    looked: usize,
    before: (usize, usize),
    /// No match that begins before here is left.
    fresh: usize,
}

const NEVER: usize = usize::MAX;

/// Where a match begins that is the first to end, at `end`, when none is left that begins before
/// `fresh`: known when there is only one character for it.
fn only_begin(program: &Program, text: Text, mut fresh: usize, end: usize) -> usize {
    while !text.is_boundary(fresh) {
        fresh += 1;
    }
    if program.takes && text.after(fresh) == end { fresh } else { NEVER }
}

impl Search {
    pub(super) fn new(cache: Box<Cache>, program: &Program, regular: &Regular, text: Text, origin: usize, rules: Rules, want: Want) -> Self {
        let mut own = Self {
            cache,
            phase: Phase::Ahead,
            origin,
            rules,
            want,
            row: 0,
            at: origin,
            begin: NEVER,
            end: NEVER,
            stops: UNKNOWN | DEAD | BARE | LONGER,
            skips: 0,
            skipped: 0,
            looked: 0,
            before: (NEVER, 0),
            fresh: 0,
        };
        if rules.anchored {
            own.begin = origin;
        }
        if (program.lead.has_starts() || program.lead.starts_before()) && !rules.anchored {
            own.phase = Phase::Skip;
        } else {
            own.stops &= !BARE;
            own.seed(program, regular, text);
        }
        own
    }

    pub(super) fn into_cache(self) -> Box<Cache> {
        self.cache
    }

    /// Goes to the state in which nothing has begun before `at`.
    fn seed(&mut self, program: &Program, regular: &Regular, text: Text) {
        let classes = &regular.classes;
        let mut head = SEED;
        if classes.asked & (WORD | NEWLINE | RETURN) != 0 || self.at == 0 {
            head |= u32::from(classes.about(classes.last(text, self.at).0) & (WORD | NEWLINE | RETURN | NONE));
        }
        if !self.rules.anchored {
            head |= KEEP;
        }
        if self.rules.never_empty {
            head |= NONEMPTY | NEVER_EMPTY;
        }
        if self.at == self.origin {
            if self.rules.nonempty {
                head |= NONEMPTY;
            }
            if classes.asked & RETURN != 0 {
                head |= ORIGIN;
            }
        }
        self.row = self.cache.ahead.begin(head, &[], classes, program.ops.len());
        self.fresh = self.at;
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough. Whether there is a
    /// match, whose groups are in `groups` then.
    pub(super) fn go_on(&mut self, program: &Program, regular: &Regular, text: Text, within: &mut usize, groups: &mut Groups, steps: &mut usize) -> Option<bool> {
        loop {
            if *steps == 0 {
                return None;
            }
            match self.phase {
                Phase::Skip => {
                    if !self.skip(program, regular, text, within, steps)? {
                        return Some(false);
                    }
                }
                Phase::Ahead => {
                    if !self.ahead(program, regular, text, steps)? {
                        continue;
                    }
                    if self.end == NEVER {
                        return Some(false);
                    }
                }
                Phase::Back => {
                    self.back(program, regular, text, self.origin, steps)?;
                    debug_assert_ne!(self.begin, NEVER);
                    if self.want == Want::Groups {
                        groups.clear();
                        groups.resize(program.groups, UNSET);
                        self.at = self.begin;
                        let walk = &mut self.cache.walk;
                        walk.pc = 0;
                        walk.trail.clear();
                        walk.opened.resize(program.groups, 0);
                        self.phase = Phase::Walk;
                    }
                }
                Phase::Walk => {
                    if !self.walk(program, regular, text, groups, steps)? {
                        continue;
                    }
                    groups[0] = (self.begin, self.end);
                    return Some(true);
                }
                Phase::Again(until) => {
                    self.back(program, regular, text, until, steps)?;
                    self.cache.back.lenient = false;
                    self.phase = Phase::Walk;
                }
            }
            if self.end == NEVER || !matches!(self.phase, Phase::Skip | Phase::Ahead | Phase::Back) {
                continue;
            }
            if self.want == Want::Whether {
                return Some(true);
            }
            // Where the match ends is known, and where it begins, or that comes next.
            if self.begin != NEVER && self.want == Want::Whole {
                groups.clear();
                groups.push((self.begin, self.end));
                return Some(true);
            }
            let classes = &regular.classes;
            let after = classes.about(classes.next(text, self.end).0) & (WORD | NEWLINE | FINAL | FEED | NONE);
            let last = program.ops.len() as u32 - 1;
            let cache = &mut *self.cache;
            self.row = cache.back.begin(u32::from(after), &[last], classes, program.ops.len());
            self.at = self.end;
            if self.want == Want::Groups {
                cache.walk.parts.clear();
                cache.walk.begin(self.at, self.row, cache.back.key(self.row));
            }
            self.phase = Phase::Back;
        }
    }

    /// Goes to where a match may begin, or is; false if there is none.
    fn skip(&mut self, program: &Program, regular: &Regular, text: Text, within: &mut usize, steps: &mut usize) -> Option<bool> {
        let lead = &program.lead;
        let at = if lead.starts_before() {
            if *within <= self.at {
                match lead.next_within(text.bytes, self.at.max(self.looked), steps) {
                    Err(at) => {
                        self.looked = at;
                        return None;
                    }
                    Ok(None) => return Some(false),
                    Ok(Some(at)) => *within = at + 1,
                }
            }
            if self.before.0 != *within {
                let start = lead.start_before(text.bytes, self.at, *within - 1);
                *steps = steps.saturating_sub((*within - start) / 8);
                self.before = (*within, start);
            }
            self.at.max(self.before.1)
        } else {
            match lead.next_start(text.bytes, self.at, steps) {
                Err(at) => {
                    self.at = at;
                    return None;
                }
                Ok(None) => return Some(false),
                Ok(Some(found)) if lead.exact => {
                    (self.begin, self.end) = found;
                    return Some(true);
                }
                Ok(Some((at, _))) => at,
            }
        };
        self.skips += 1;
        self.skipped += at - self.at;
        if self.skips > 16 && self.skipped < 16 * self.skips {
            // Matches may begin all over the place.
            self.stops &= !BARE;
        }
        self.at = at;
        self.seed(program, regular, text);
        self.phase = Phase::Ahead;
        Some(true)
    }

    /// Goes ahead; true when the match cannot end any later.
    fn ahead(&mut self, program: &Program, regular: &Regular, text: Text, steps: &mut usize) -> Option<bool> {
        let classes = &regular.classes;
        let stop = if classes.asked & FINAL != 0 { text.finals[0].min(text.bytes.len()) } else { text.bytes.len() };
        let whether = self.want == Want::Whether;
        loop {
            if *steps == 0 {
                return None;
            }
            let from = self.at;
            let limit = stop.min(from.saturating_add(steps.saturating_mul(8)));
            if from < limit {
                let (trans, low, stops) = (&self.cache.ahead.trans[..], &classes.low, self.stops);
                let (mut row, mut end, mut fresh) = (self.row, self.end, self.fresh);
                let mut at = from;
                for &byte in &text.bytes[from..limit] {
                    let to = trans[row as usize + usize::from(low[usize::from(byte)])];
                    if to & !ROW != 0 {
                        if to & stops != 0 {
                            break;
                        }
                        if to & HIT != 0 {
                            if end == NEVER {
                                self.begin = self.begin.min(only_begin(program, text, fresh, at));
                            }
                            end = at;
                        }
                        if to & BARE != 0 {
                            fresh = at + 1;
                        }
                    }
                    row = to & ROW;
                    at += 1;
                }
                self.fresh = fresh;
                (self.row, self.end, self.at) = (row, end, at);
                *steps = steps.saturating_sub((at - from) / 8);
                if whether && end != NEVER {
                    return Some(true);
                }
                if at == limit && limit != stop {
                    *steps = 0;
                    return None;
                }
            }
            // In the midst of a longer character it cannot have stopped.
            let (column, length) = classes.next(text, self.at);
            let mut to = self.cache.ahead.trans[self.row as usize + usize::from(column)];
            if to & UNKNOWN != 0 {
                to = self.cache.go_ahead(program, regular, self.row, column, steps)?;
            }
            if to & HIT != 0 {
                if self.end == NEVER {
                    self.begin = self.begin.min(only_begin(program, text, self.fresh, self.at));
                }
                self.end = self.at;
            }
            if to & DEAD != 0 || whether && self.end != NEVER {
                return Some(true);
            }
            (self.row, self.at) = (to & ROW, self.at + length);
            *steps = steps.saturating_sub(1);
            if to & BARE != 0 {
                self.fresh = self.at;
                if self.stops & BARE != 0 {
                    self.phase = Phase::Skip;
                    return Some(false);
                }
            }
        }
    }

    /// Goes back, to `until` or as long as there is something that leads here, and keeps the way.
    fn back(&mut self, program: &Program, regular: &Regular, text: Text, until: usize, steps: &mut usize) -> Option<()> {
        let classes = &regular.classes;
        let again = matches!(self.phase, Phase::Again(_));
        let keep = self.want == Want::Groups;
        // From there on the characters have to be told apart from the final newline.
        let plain = if classes.asked & FINAL != 0 { text.finals[0] } else { usize::MAX };
        loop {
            if *steps == 0 {
                return None;
            }
            let from = self.at;
            if from > until && from <= plain {
                let limit = until.max(from.saturating_sub(steps.saturating_mul(8).min(PART)));
                let (trans, low) = (&self.cache.back.trans[..], &classes.low);
                let (mut row, mut begin) = (self.row, NEVER);
                let mut at = from;
                let rows = &mut self.cache.walk.rows;
                for &byte in text.bytes[limit..from].iter().rev() {
                    let to = trans[row as usize + usize::from(low[usize::from(byte)])];
                    if to & (UNKNOWN | DEAD | LONGER) != 0 {
                        break;
                    }
                    if to & HIT != 0 {
                        begin = at;
                    }
                    row = to & ROW;
                    at -= 1;
                    if keep {
                        rows.push(row);
                    }
                }
                *steps = steps.saturating_sub((from - at) / 8);
                // It may be within a character of which the first byte is yet to come.
                while !text.is_boundary(at) {
                    at += 1;
                    rows.truncate(rows.len() - usize::from(keep));
                }
                (self.row, self.at) = (row, at);
                if begin != NEVER {
                    self.found(text, begin);
                }
            }
            if again && self.at == until {
                return Some(());
            }
            let origin = self.at == until;
            let (column, length) = classes.last(text, self.at);
            if origin && classes.asked & RETURN != 0 {
                if self.cache.look_back(program, regular, self.row, column, true, steps)? {
                    self.found(text, self.at);
                }
                return Some(());
            }
            let mut to = self.cache.back.trans[self.row as usize + usize::from(column)];
            let forgotten = self.cache.back.forgotten;
            if to & UNKNOWN != 0 {
                to = self.cache.go_back(program, regular, self.row, column, steps)?;
            }
            if to & HIT != 0 {
                self.found(text, self.at);
            }
            if origin || to & DEAD != 0 {
                let Cache { walk, back, .. } = &mut *self.cache;
                if keep && back.forgotten != forgotten {
                    // So were the states of this part. It ends before the match begins, and is looked up again.
                    walk.begin(self.at, to & ROW, back.key(to & ROW));
                }
                return Some(());
            }
            (self.row, self.at) = (to & ROW, self.at - length);
            *steps = steps.saturating_sub(1);
            if keep {
                let Cache { walk, back, .. } = &mut *self.cache;
                if back.forgotten != forgotten || !again && walk.rows.len() > PART {
                    walk.begin(self.at, self.row, back.key(self.row));
                } else {
                    walk.rows.resize(walk.rows.len() + length, self.row);
                }
            }
        }
    }

    fn found(&mut self, text: Text, mut at: usize) {
        while !text.is_boundary(at) {
            at += 1;
        }
        self.begin = self.begin.min(at);
    }

    /// Walks the ops from the beginning of the match to its end; false where the way back has to be
    /// looked up again first.
    fn walk(&mut self, program: &Program, regular: &Regular, text: Text, groups: &mut Groups, steps: &mut usize) -> Option<bool> {
        let Cache { back, seen, walk, .. } = &mut *self.cache;
        let last = program.ops.len() as u32 - 1;
        loop {
            // The part from `top` on is another one, but for the end. (At the beginning it can be a later one:
            // the way back goes on for as long as the match could begin even earlier.)
            if self.at >= walk.top && walk.parts.len() > 1 {
                while walk.parts.len() > 1 && walk.parts.last().is_some_and(|part| part.0 <= self.at) {
                    walk.parts.pop();
                }
                let &(top, ref key) = walk.parts.last().expect("the one from the end");
                if !fits(key) {
                    *steps = 0;
                    return None;
                }
                // It is as large as what did fit once, and the state it ended before.
                back.forget();
                back.lenient = true;
                let row = back.row(key, &regular.classes, program.ops.len());
                walk.rows.clear();
                walk.rows.push(row);
                walk.top = top;
                self.phase = Phase::Again(self.at);
                (self.row, self.at) = (row, top);
                return Some(false);
            }
            if *steps == 0 {
                return None;
            }
            // Without a choice that may have to be taken back this is the way.
            let from = self.at;
            while !walk.midway {
                walk.pc = match program.ops[walk.pc as usize] {
                    Op::One(_) if self.at < walk.top => {
                        self.at = text.after(self.at);
                        walk.pc + 1
                    }
                    Op::Open(group) => {
                        walk.opened[group as usize] = self.at;
                        walk.pc + 1
                    }
                    Op::Close(group) => {
                        groups[group as usize] = (walk.opened[group as usize], self.at);
                        walk.pc + 1
                    }
                    Op::Jump(to) => to,
                    Op::Assert(_) => walk.pc + 1,
                    Op::Match => return Some(true),
                    // Where another part begins its own way back is looked up first.
                    _ if self.at == walk.top && self.at != from => break,
                    Op::Split(first, second) if *steps > 0 && matches!(program.ops[first as usize], Op::One(_)) => {
                        *steps -= 1;
                        if leads(back.key(walk.rows[walk.top - self.at]), first) { first } else { second }
                    }
                    Op::Run { how: How::Greedy | How::Possessive, .. } if *steps > 0 => {
                        *steps -= 1;
                        let row = walk.rows[walk.top - self.at];
                        if !leads(back.key(row), walk.pc) {
                            walk.pc + 1
                        } else {
                            self.at = walk.stay(text, self.at, row, steps);
                            walk.pc
                        }
                    }
                    _ => break,
                };
            }
            if self.at != from {
                *steps = steps.saturating_sub((self.at - from) / 4);
                if self.at == walk.top {
                    continue;
                }
            }
            let row = walk.rows[walk.top - self.at];
            let leads = |pc: u32| leads(back.key(row), pc);
            if !core::mem::take(&mut walk.midway) {
                seen.anew();
                walk.level = 0;
            }
            // To the op that takes the character here, or the end.
            loop {
                if *steps == 0 {
                    walk.midway = true;
                    return None;
                }
                *steps -= 1;
                let pc = walk.pc;
                let on = if pc & STAY != 0 {
                    leads(pc & !STAY)
                } else {
                    match program.ops[pc as usize] {
                        Op::One(_) => leads(pc),
                        Op::Match => pc == last && self.at == self.end,
                        // It has been here, and that did not lead to the end.
                        Op::Run { .. } | Op::Split(..) | Op::Loop { .. } if !seen.first(pc, walk.level) => false,
                        Op::Run { how: How::Lazy, .. } => {
                            walk.trail.push(Entry::Choice(pc | STAY, walk.level));
                            walk.pc = pc + 1;
                            continue;
                        }
                        Op::Run { .. } => {
                            if !leads(pc) {
                                walk.pc = pc + 1;
                                continue;
                            }
                            true
                        }
                        Op::Assert(zero) if text.holds(zero, self.at, self.origin, program) => {
                            walk.pc = pc + 1;
                            continue;
                        }
                        Op::Split(first, second) => {
                            walk.trail.push(Entry::Choice(second, walk.level));
                            walk.pc = first;
                            continue;
                        }
                        Op::Loop { reg, body, greedy } => {
                            if let Some(level) = round(program, reg, walk.level) {
                                (walk.pc, walk.level) = (pc + 1, level);
                                continue;
                            }
                            let ((first, level), (second, other)) = if greedy { ((body, walk.level), (pc + 1, 0)) } else { ((pc + 1, 0), (body, walk.level)) };
                            walk.trail.push(Entry::Choice(second, other));
                            (walk.pc, walk.level) = (first, level);
                            continue;
                        }
                        Op::Jump(to) => {
                            walk.pc = to;
                            continue;
                        }
                        Op::Open(group) => {
                            let own = &mut walk.opened[group as usize];
                            if !walk.trail.is_empty() {
                                walk.trail.push(Entry::Open(group, *own));
                            }
                            *own = self.at;
                            walk.pc = pc + 1;
                            continue;
                        }
                        Op::Close(group) => {
                            let own = &mut groups[group as usize];
                            if !walk.trail.is_empty() {
                                walk.trail.push(Entry::Group(group, *own));
                            }
                            *own = (walk.opened[group as usize], self.at);
                            walk.pc = pc + 1;
                            continue;
                        }
                        Op::Here(reg) => {
                            walk.level = up(program, reg, walk.level);
                            walk.pc = pc + 1;
                            continue;
                        }
                        _ => false,
                    }
                };
                if on {
                    break;
                }
                loop {
                    match walk.trail.pop().expect("one way leads to the end") {
                        Entry::Choice(pc, level) => {
                            (walk.pc, walk.level) = (pc, level);
                            break;
                        }
                        Entry::Group(group, old) => groups[group as usize] = old,
                        Entry::Open(group, old) => walk.opened[group as usize] = old,
                    }
                }
            }
            walk.trail.clear();
            let pc = walk.pc & !STAY;
            match program.ops[pc as usize] {
                Op::Match => return Some(true),
                Op::Run { how: How::Greedy | How::Possessive, .. } => self.at = walk.stay(text, self.at, row, steps),
                Op::One(_) => {
                    self.at = text.after(self.at);
                    walk.pc = pc + 1;
                }
                _ => {
                    self.at = text.after(self.at);
                    walk.pc = pc;
                }
            }
        }
    }
}
