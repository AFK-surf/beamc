//! The program of a pattern, which every search runs, and how it is made from the tree of
//! [`pcre`](super::pcre). An op stands for a character, not for a byte, so the largest set takes as
//! much as a letter. [`Making::go_on`] stops wherever it is asked to between two parts of the work.

use super::chars::{self, SharedRanges};
use super::classes::Classes;
use super::literals::Lead;
use super::pcre::{Cond, Error, Extent, Id, Look, Newline, Node, Parsed, RepeatKind, Zero, TOO_LARGE, UNLIMITED};
use super::{arc_size, vec_size};
use crate::scope::{gather, grow, has_place, keep};
use std::collections::HashMap;

/// Matches one character.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum One {
    Any,
    Char(u32),
    /// One of `Program::sets`.
    Set(u32),
}

/// How often a repetition tries to go on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum How {
    Greedy,
    Lazy,
    /// As often as it can, and that is final.
    Possessive,
}

/// What an [`Op::Mark`] begins.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Marked {
    Atomic,
    Ahead,
    /// What it looks at ends before the place it began at; what comes after it is at the op named.
    Behind(u32),
}

/// Goes on at the next op, unless it says otherwise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    One(One),
    /// `one` from `lo` to `hi` times, or [`MANY`]. Regular programs have it from no time to that.
    Run { one: One, lo: u16, hi: u16, how: How },
    Assert(Zero),
    /// Goes on at the first, and at the second when that fails.
    Split(u32, u32),
    Jump(u32),
    Open(u32),
    Close(u32),
    /// Keeps the place in a register.
    Here(u32),
    /// Goes back to `body`, where [`Op::Here`] is, unless this time matched nothing since that.
    Loop { reg: u32, body: u32, greedy: bool },
    Fail,
    Match,

    // What only programs that backtrack have.
    /// Has the match begin here (`\K`).
    Begin,
    /// Keeps the height of the trail in the register.
    Mark(u32, Marked),
    /// Gives up the choices made since the mark.
    Cut(u32),
    GoTo(u32),
    /// Fails unless the place is that in the register.
    AtReg(u32),
    /// Goes back `max` characters, and one less each time what follows fails, down to `min`.
    Back { min: u32, max: u32 },
    Same { group: u32, caseless: bool },
    IfSet { group: u32, no: u32 },
    Call(u32),
    /// The end of a group's body: goes back where the group was called, if it was.
    Return(u32),
}

const _: () = assert!(size_of::<Op>() == 16);

/// `hi` of an [`Op::Run`] without a limit. A pattern cannot ask for more than one less, or it means this.
pub(super) const MANY: u16 = u16::MAX;

pub(super) struct Set {
    pub ranges: SharedRanges,
    /// Those of the first 256 characters that are in it.
    low: [u64; 4],
}

impl Set {
    fn new(ranges: SharedRanges) -> Self {
        let mut low = [0; 4];
        for &(from, to) in ranges.iter().take_while(|range| range.0 < 256) {
            for c in from..=to.min(255) {
                low[c as usize / 64] |= 1 << (c % 64);
            }
        }
        Self { ranges, low }
    }

    #[inline(always)]
    pub(super) fn has(&self, c: u32) -> bool {
        match self.low.get(c as usize / 64) {
            Some(bits) => bits >> (c % 64) & 1 != 0,
            None => chars::contains(&self.ranges, c),
        }
    }
}

/// A pattern to search with.
pub(super) struct Program {
    pub ops: Vec<Op>,
    pub sets: Vec<Set>,
    /// Where the bodies of the groups begin; 0 is the pattern.
    pub bodies: Vec<u32>,
    /// Registers. Those of a regular program are for its loops, the outer before the inner.
    pub regs: usize,
    /// Groups, the whole match among them.
    pub groups: usize,
    pub word: Option<u32>,
    /// Letters other than those of ASCII have cases, too.
    pub unicode_case: bool,
    pub newlines: &'static [(u32, u32)],
    /// What lets a search go on without a look back: only a program that never needs to
    /// backtrack has it.
    pub regular: Option<Regular>,
    /// It matches only where the subject begins.
    pub at_start: bool,
    /// Every match takes a character.
    pub takes: bool,
    pub lead: Lead,
}

/// What a [`dfa`](super::dfa) needs of a program.
pub(super) struct Regular {
    pub classes: Classes,
    /// Ops that go on at another than the next, by that other: those that go on at op `n` are
    /// `sources[from[n]..from[n + 1]]`.
    from: Vec<u32>,
    sources: Vec<u32>,
}

impl Regular {
    pub(super) fn sources(&self, pc: u32) -> &[u32] {
        &self.sources[self.from[pc as usize] as usize..self.from[pc as usize + 1] as usize]
    }
}

impl Program {
    /// Bytes it holds besides itself.
    pub(super) fn size(&self) -> usize {
        let regular = self.regular.as_ref().map_or(0, |own| own.classes.size() + vec_size(&own.from) + vec_size(&own.sources));
        let sets: usize = self.sets.iter().map(|set| arc_size(&set.ranges)).sum();
        vec_size(&self.ops) + vec_size(&self.bodies) + vec_size(&self.sets) + sets + regular + self.lead.size()
    }

    #[inline(always)]
    pub(super) fn matches(&self, one: One, c: u32) -> bool {
        match one {
            One::Any => true,
            One::Char(own) => own == c,
            One::Set(set) => self.sets[set as usize].has(c),
        }
    }

    pub(super) fn is_word(&self, c: u32) -> bool {
        self.word.is_some_and(|set| self.sets[set as usize].has(c))
    }

    /// The op that `pc` leads to without a character, a choice or a test, or one on the way.
    pub(super) fn settle(&self, mut pc: u32) -> u32 {
        // Many groups may follow each other.
        for _ in 0..64 {
            pc = match self.ops[pc as usize] {
                Op::Jump(to) => to,
                Op::Open(_) | Op::Close(_) => pc + 1,
                _ => return pc,
            }
        }
        pc
    }
}

/// Ops a program may have. A repetition repeats its body, and those in it do so again: this is where
/// that stops.
const MAX_OPS: usize = (8 << 20) / size_of::<Op>();

/// What is left to be written, the next last.
enum Task {
    Node(Id),
    Repeat { body: Id, min: u32, max: Option<u32>, greedy: bool },
    Put(Op),
    /// The next alternative, after one that began with the split.
    Next { of: Id, next: usize, split: u32, ends: u32 },
    /// The jumps from the ends of alternatives, each of which names the one before.
    Ends(u32),
    /// Has the split go on here when it fails.
    Else(u32),
    /// Has the op, which goes on elsewhere, go on here.
    Land(u32),
    /// The other branch of the test or split `from`, over which the first jumps.
    Second { from: u32, id: Id },
    Copies(Copies),
    /// The next alternative that is looked at behind.
    Behind { of: Id, next: usize, split: u32, ends: u32, here: u32 },
}

/// A repetition whose body has been written.
struct Copies {
    /// Where, and how many ops it is; 0 before that is looked at.
    from: u32,
    length: u32,
    /// The split that chooses whether there is a first time, or [`NONE`].
    skip: u32,
    min: u32,
    max: Option<u32>,
    greedy: bool,
    /// Keeps where a time begins that may match nothing, or [`NONE`].
    reg: u32,
    done: u32,
    /// Where it ends, if it has a limit.
    end: u32,
}

/// No op.
pub(super) const NONE: u32 = u32::MAX;

enum Phase {
    Write,
    Lead,
    Classes(Box<super::classes::Making>),
    Sources,
}

/// A program that is being made.
pub(super) struct Making {
    parsed: Parsed,
    program: Program,
    tasks: Vec<Task>,
    phase: Phase,
    /// Loops that what is written now is in.
    loops: usize,
    /// The lengths of groups that are called.
    lengths: HashMap<Id, Option<(u32, u32)>>,
}

/// A look behind is refused for its length.
fn refused_length<T>(msg: &str) -> Result<T, Error> {
    Err(Error { msg: msg.into(), offset: 0 })
}

fn no_length<T>() -> Result<T, Error> {
    refused_length("length of lookbehind assertion is not limited")
}

fn too_large<T>() -> Result<T, Error> {
    Err(Error { msg: TOO_LARGE.into(), offset: 0 })
}

impl Making {
    /// `None` where the scope has no room for it.
    pub(super) fn new(mut parsed: Parsed) -> Option<Self> {
        let sets = gather(core::mem::take(&mut parsed.sets).into_iter().map(Set::new)).ok()?;
        let mut ops = Vec::new();
        if !grow(&mut ops, parsed.nodes.len() + 1) {
            return None;
        }
        let root = parsed.root;
        let mut program = Program {
            ops,
            sets,
            bodies: vec![0; parsed.groups + 1],
            regs: 0,
            groups: parsed.groups + 1,
            word: parsed.word,
            unicode_case: parsed.opts.unicode || parsed.opts.ucp,
            newlines: parsed.opts.newlines(),
            regular: None,
            at_start: false,
            takes: parsed.extents[root as usize].min > 0,
            lead: Lead::default(),
        };
        let mut tasks = vec![Task::Put(Op::Match)];
        if parsed.calls {
            tasks.push(Task::Put(Op::Return(0)));
        }
        tasks.push(Task::Node(root));
        let pairs = matches!(parsed.opts.newline, Newline::CrLf | Newline::AnyCrLf | Newline::Any);
        if pairs {
            program.ops.push(Op::Assert(Zero::Attempt));
            program.bodies[0] = 1;
        }
        Some(Self { parsed, program, tasks, phase: Phase::Write, loops: 0, lengths: HashMap::new() })
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub(super) fn go_on(&mut self, steps: &mut usize) -> Option<Result<Program, Error>> {
        loop {
            if *steps == 0 {
                return None;
            }
            match &mut self.phase {
                Phase::Write => {
                    let (before, known) = (self.at(), self.lengths.len());
                    if let Err(e) = self.write() {
                        return Some(Err(e));
                    }
                    *steps = steps.saturating_sub(1 + self.at().saturating_sub(before) as usize / 8 + self.lengths.len() - known);
                    if self.tasks.is_empty() {
                        self.phase = Phase::Lead;
                    }
                }
                Phase::Lead => {
                    *steps = steps.saturating_sub(self.program.ops.len() / 4);
                    self.finish();
                    if self.parsed.backtracks {
                        return Some(Ok(self.take()));
                    }
                    self.phase = Phase::Classes(Box::new(super::classes::Making::new(self.parsed.opts.unicode)));
                }
                Phase::Classes(making) => match making.go_on(&self.program, steps)? {
                    Err(e) => return Some(Err(e)),
                    Ok(classes) => {
                        self.program.regular = Some(Regular { classes, from: Vec::new(), sources: Vec::new() });
                        self.phase = Phase::Sources;
                    }
                },
                Phase::Sources => {
                    *steps = steps.saturating_sub(self.program.ops.len() / 4);
                    let ops = self.program.ops.len();
                    if ops > crate::scope::WIDE && !crate::scope::has_room_for::<[u32; 3]>(ops) {
                        return Some(too_large());
                    }
                    self.sources();
                    return Some(Ok(self.take()));
                }
            }
        }
    }

    fn take(&mut self) -> Program {
        let empty = Program { ops: Vec::new(), sets: Vec::new(), bodies: Vec::new(), lead: Lead::default(), regular: None, ..self.program };
        core::mem::replace(&mut self.program, empty)
    }

    // ---- writing ----

    fn at(&self) -> u32 {
        self.program.ops.len() as u32
    }

    fn add(&mut self, op: Op) -> u32 {
        keep(&mut self.program.ops, op);
        self.at() - 1
    }

    fn reg(&mut self) -> u32 {
        self.program.regs += 1;
        self.program.regs as u32 - 1
    }

    /// For a loop: in a regular program those side by side share one, and the outermost has the first.
    fn loop_reg(&mut self) -> u32 {
        if self.parsed.backtracks {
            return self.reg();
        }
        self.loops += 1;
        self.program.regs = self.program.regs.max(self.loops);
        self.loops as u32 - 1
    }

    fn extent(&self, id: Id) -> Extent {
        self.parsed.extents[id as usize]
    }

    fn single(&self, id: Id) -> Option<One> {
        match self.parsed.nodes[id as usize] {
            Node::Char(c) => Some(One::Char(c)),
            Node::Set(set) => Some(One::Set(set)),
            Node::Any => Some(One::Any),
            _ => None,
        }
    }

    /// Whether `more` ops may be written.
    fn room(&mut self, more: usize) -> Result<(), Error> {
        if self.program.ops.len().saturating_add(more) > MAX_OPS || !grow(&mut self.program.ops, more) {
            return too_large();
        }
        Ok(())
    }

    fn write(&mut self) -> Result<(), Error> {
        let Some(task) = self.tasks.pop() else {
            return Ok(());
        };
        // Each writes a few at most, or asks for itself.
        self.room(8)?;
        match task {
            Task::Node(id) => return self.node(id),
            Task::Repeat { body, min, max, greedy } => return self.repeat(body, min, max, greedy),
            Task::Put(op) => {
                self.add(op);
            }
            Task::Else(split) => {
                self.program.ops[split as usize] = Op::Split(split + 1, self.at());
            }
            Task::Land(from) => {
                let at = self.at();
                match &mut self.program.ops[from as usize] {
                    Op::Mark(_, marked) => *marked = Marked::Behind(at),
                    op => *op = Op::Jump(at),
                }
            }
            Task::Second { from, id } => {
                let end = self.add(Op::Jump(NONE));
                let at = self.at();
                match &mut self.program.ops[from as usize] {
                    Op::IfSet { no, .. } => *no = at,
                    op => *op = Op::Split(from + 1, at),
                }
                keep(&mut self.tasks, Task::Ends(end));
                keep(&mut self.tasks, Task::Node(id));
            }
            Task::Ends(mut last) => {
                let at = self.at();
                while last != NONE {
                    let op = &mut self.program.ops[last as usize];
                    let Op::Jump(before) = *op else { unreachable!("the end of an alternative") };
                    *op = Op::Jump(at);
                    last = before;
                }
            }
            Task::Next { of, next, split, ends } => {
                let ends = self.next_alternative(split, ends);
                let (part, last) = self.alternative(of, next);
                if last {
                    keep(&mut self.tasks, Task::Ends(ends));
                } else {
                    let split = self.add(Op::Fail);
                    keep(&mut self.tasks, Task::Next { of, next: next + 1, split, ends });
                }
                keep(&mut self.tasks, Task::Node(part));
            }
            Task::Behind { of, next, split, ends, here } => {
                let ends = self.next_alternative(split, ends);
                let (part, last) = self.alternative(of, next);
                let (min, max) = self.length(part)?;
                if last {
                    keep(&mut self.tasks, Task::Ends(ends));
                } else {
                    let split = self.add(Op::Fail);
                    keep(&mut self.tasks, Task::Behind { of, next: next + 1, split, ends, here });
                }
                if max > 0 {
                    self.add(Op::Back { min, max });
                }
                if min != max {
                    keep(&mut self.tasks, Task::Put(Op::AtReg(here)));
                }
                keep(&mut self.tasks, Task::Node(part));
            }
            Task::Copies(copies) => self.copies(copies)?,
        }
        Ok(())
    }

    /// After an alternative, if there was one: the last of the jumps from their ends.
    fn next_alternative(&mut self, split: u32, mut ends: u32) -> u32 {
        if split != NONE {
            ends = self.add(Op::Jump(ends));
            self.program.ops[split as usize] = Op::Split(split + 1, self.at());
        }
        ends
    }

    /// One of the alternatives of a node, and whether it is the last. Any other node is its only one.
    fn alternative(&self, of: Id, i: usize) -> (Id, bool) {
        match &self.parsed.nodes[of as usize] {
            Node::Alt(parts) => (parts[i], i + 1 == parts.len()),
            _ => (of, true),
        }
    }

    fn node(&mut self, id: Id) -> Result<(), Error> {
        let regular = !self.parsed.backtracks;
        match self.parsed.nodes[id as usize] {
            Node::Empty => {}
            Node::Char(_) | Node::Set(_) | Node::Any => {
                let one = self.single(id).expect("one character");
                self.add(Op::One(one));
            }
            Node::Assert(zero) => {
                self.add(Op::Assert(zero));
            }
            Node::Fail => {
                self.add(Op::Fail);
            }
            Node::Keep => {
                self.add(Op::Begin);
            }
            Node::LineBreak => {
                let mark = self.reg();
                self.add(Op::Mark(mark, Marked::Atomic));
                let split = self.add(Op::Fail);
                self.add(Op::One(One::Char(0x0D)));
                self.add(Op::One(One::Char(0x0A)));
                let end = self.next_alternative(split, NONE);
                let breaks = if self.parsed.opts.bsr_anycrlf { &[(0x0A, 0x0A), (0x0D, 0x0D)][..] } else { chars::VERTICAL };
                keep(&mut self.program.sets, Set::new(breaks.into()));
                self.add(Op::One(One::Set(self.program.sets.len() as u32 - 1)));
                self.program.ops[end as usize] = Op::Jump(self.at());
                self.add(Op::Cut(mark));
            }
            Node::Seq(ref items) => {
                if !grow(&mut self.tasks, items.len()) {
                    return too_large();
                }
                items.iter().rev().for_each(|&id| keep(&mut self.tasks, Task::Node(id)));
            }
            Node::Alt(_) => keep(&mut self.tasks, Task::Next { of: id, next: 0, split: NONE, ends: NONE }),
            Node::Capture(group, body) => {
                let group = group as u32;
                let at = self.add(Op::Open(group));
                let first = &mut self.program.bodies[group as usize];
                if *first == 0 {
                    // The pattern itself is at 0, and no other group.
                    *first = at + 1;
                }
                if self.parsed.calls {
                    keep(&mut self.tasks, Task::Put(Op::Return(group)));
                }
                keep(&mut self.tasks, Task::Put(Op::Close(group)));
                keep(&mut self.tasks, Task::Node(body));
            }
            Node::Atomic(body) => self.atomic(Task::Node(body)),
            Node::Repeat { body, min, max, kind } => {
                let greedy = kind != RepeatKind::Lazy;
                match (self.single(body), max) {
                    (Some(one), _) if !regular && min < u32::from(MANY) && max != Some(u32::from(MANY)) => {
                        let how = match kind {
                            RepeatKind::Greedy => How::Greedy,
                            RepeatKind::Lazy => How::Lazy,
                            RepeatKind::Possessive => How::Possessive,
                        };
                        self.add(Op::Run { one, lo: min as u16, hi: max.map_or(MANY, |max| max as u16), how });
                    }
                    _ if kind == RepeatKind::Possessive => self.atomic(Task::Repeat { body, min, max, greedy }),
                    _ => return self.repeat(body, min, max, greedy),
                }
            }
            Node::Look(look, body) => self.look(look, body, None)?,
            Node::Backref { ref groups, caseless } => {
                let same = |group: usize| Op::Same { group: group as u32, caseless };
                let groups = groups.clone();
                let (last, others) = groups.split_last().expect("a group");
                let mut end = NONE;
                self.room(3 * groups.len())?;
                for &group in others {
                    let test = self.add(Op::IfSet { group: group as u32, no: self.at() + 3 });
                    self.add(same(group));
                    end = self.add(Op::Jump(end));
                    debug_assert_eq!(end, test + 2);
                }
                self.add(same(*last));
                keep(&mut self.tasks, Task::Ends(end));
            }
            Node::Call(group) => {
                self.add(Op::Call(group as u32));
            }
            Node::Conditional { ref cond, yes, no } => match *cond {
                Cond::Define => {
                    // It is there for its groups to be called.
                    let skip = self.add(Op::Fail);
                    keep(&mut self.tasks, Task::Land(skip));
                    keep(&mut self.tasks, Task::Node(yes));
                }
                Cond::Group(ref groups) => {
                    let groups = groups.clone();
                    self.room(2 * groups.len())?;
                    let (&last, others) = groups.split_last().expect("a group");
                    let yes_at = self.at() + 2 * others.len() as u32 + 1;
                    for &group in others {
                        self.add(Op::IfSet { group: group as u32, no: self.at() + 2 });
                        self.add(Op::Jump(yes_at));
                    }
                    let from = self.add(Op::IfSet { group: last as u32, no: NONE });
                    keep(&mut self.tasks, Task::Second { from, id: no });
                    keep(&mut self.tasks, Task::Node(yes));
                }
                Cond::Assert(look, body) => self.look(look, body, Some((yes, no)))?,
            },
        }
        Ok(())
    }

    fn atomic(&mut self, body: Task) {
        let mark = self.reg();
        self.add(Op::Mark(mark, Marked::Atomic));
        keep(&mut self.tasks, Task::Put(Op::Cut(mark)));
        keep(&mut self.tasks, body);
    }

    /// A look around, or the condition of two branches.
    fn look(&mut self, look: Look, body: Id, branches: Option<(Id, Id)>) -> Result<(), Error> {
        let behind = matches!(look, Look::Behind | Look::NegBehind);
        if behind {
            self.may_look_behind(body)?;
        }
        let negative = matches!(look, Look::NegAhead | Look::NegBehind);
        let (mark, here) = (self.reg(), self.reg());
        let begun = self.add(Op::Mark(mark, if behind { Marked::Behind(NONE) } else { Marked::Ahead }));
        self.add(Op::Here(here));
        // What follows, from the last on.
        if let Some((yes, no)) = branches {
            let from = self.add(Op::Fail);
            let (first, second) = if negative { (no, yes) } else { (yes, no) };
            keep(&mut self.tasks, Task::Second { from, id: second });
            keep(&mut self.tasks, Task::Node(first));
            keep(&mut self.tasks, Task::Put(Op::GoTo(here)));
        } else {
            if behind {
                keep(&mut self.tasks, Task::Land(begun));
            }
            if negative {
                let split = self.add(Op::Fail);
                keep(&mut self.tasks, Task::Else(split));
                keep(&mut self.tasks, Task::Put(Op::Fail));
            } else {
                keep(&mut self.tasks, Task::Put(Op::GoTo(here)));
            }
        }
        keep(&mut self.tasks, Task::Put(Op::Cut(mark)));
        let first = if behind {
            Task::Behind { of: body, next: 0, split: NONE, ends: NONE, here }
        } else {
            Task::Node(body)
        };
        keep(&mut self.tasks, first);
        Ok(())
    }

    fn repeat(&mut self, body: Id, min: u32, max: Option<u32>, greedy: bool) -> Result<(), Error> {
        let own = self.extent(body);
        if max == Some(0) {
            if own.captures && self.parsed.calls {
                let skip = self.add(Op::Fail);
                keep(&mut self.tasks, Task::Land(skip));
                keep(&mut self.tasks, Task::Node(body));
            }
            return Ok(());
        }
        // Where it matches nothing, once does as much as often.
        let (min, max) = if own.max == 0 && !own.captures { (min.min(1), Some(1)) } else { (min, max) };
        if let (Some(one), None) = (self.single(body), max) {
            self.room(min as usize + 1)?;
            for _ in 0..min {
                self.add(Op::One(one));
            }
            self.add(Op::Run { one, lo: 0, hi: MANY, how: if greedy { How::Greedy } else { How::Lazy } });
            return Ok(());
        }
        let skip = if min == 0 { self.add(Op::Fail) } else { NONE };
        let from = self.at();
        let reg = if max.is_none() && own.min == 0 {
            let reg = self.loop_reg();
            self.add(Op::Here(reg));
            reg
        } else {
            NONE
        };
        keep(&mut self.tasks, Task::Copies(Copies { from, length: 0, skip, min, max, greedy, reg, done: 1, end: 0 }));
        keep(&mut self.tasks, Task::Node(body));
        Ok(())
    }

    /// Writes the body once more, or ends the repetition.
    fn copies(&mut self, mut own: Copies) -> Result<(), Error> {
        let order = |on: u32, out: u32| if own.greedy { Op::Split(on, out) } else { Op::Split(out, on) };
        let least = own.min.max(1);
        if own.length == 0 {
            own.length = self.at() - own.from;
            if own.length == 0 {
                // It matches as often as it likes.
                self.program.ops.truncate(own.skip.min(own.from) as usize);
                return Ok(());
            }
            let times = own.max.unwrap_or(least) as usize;
            self.room((times - 1).saturating_mul(own.length as usize + 1).saturating_add(1))?;
            own.end = self.at() + (least - 1) * own.length + (times as u32 - least) * (own.length + 1);
        }
        if own.done < least {
            self.copy(own.from, own.length);
        } else if own.max.is_some_and(|max| own.done < max) {
            self.add(order(self.at() + 1, own.end));
            self.copy(own.from, own.length);
        } else {
            if own.max.is_none() {
                let body = self.at() - own.length;
                self.add(if own.reg == NONE { order(body, self.at() + 1) } else { Op::Loop { reg: own.reg, body, greedy: own.greedy } });
            }
            if own.reg != NONE && !self.parsed.backtracks {
                self.loops -= 1;
            }
            if own.skip != NONE {
                self.program.ops[own.skip as usize] = order(own.from, self.at());
            }
            return Ok(());
        }
        own.done += 1;
        keep(&mut self.tasks, Task::Copies(own));
        Ok(())
    }

    /// Writes again what is at `from`. It goes on nowhere outside, but at its end.
    fn copy(&mut self, from: u32, length: u32) {
        let by = self.at() - from;
        let ops = &mut self.program.ops;
        ops.extend_from_within(from as usize..(from + length) as usize);
        for op in &mut ops[(from + by) as usize..] {
            match op {
                Op::Split(a, b) => (*a, *b) = (*a + by, *b + by),
                Op::Jump(to) | Op::Loop { body: to, .. } | Op::IfSet { no: to, .. } => *to += by,
                Op::Mark(_, Marked::Behind(to)) if *to != NONE => *to += by,
                _ => {}
            }
        }
    }

    /// Whether it may look behind for `of`: PCRE's limits, of which one is for what varies in length.
    fn may_look_behind(&mut self, of: Id) -> Result<(), Error> {
        let (mut most, mut varies, mut next, mut last) = (0, false, 0, false);
        while !last {
            let part;
            (part, last) = self.alternative(of, next);
            let (min, max) = self.length(part)?;
            most = most.max(max);
            varies |= min != max;
            next += 1;
        }
        if most > 65_535 {
            return refused_length("lookbehind assertion is too long");
        }
        if varies && most > 255 {
            return refused_length("branch too long in variable-length lookbehind assertion");
        }
        Ok(())
    }

    /// How many characters `of` matches, for a look behind.
    fn length(&mut self, of: Id) -> Result<(u32, u32), Error> {
        // Each is a part of the one before. With its own parts, and how many of them were looked at.
        let mut open: Vec<(Id, Vec<Id>, usize)> = Vec::new();
        let mut id = of;
        loop {
            match self.known_length(id)? {
                Some(length) if open.is_empty() => return Ok(length),
                Some(_) => {}
                None => {
                    if !has_place(&self.lengths) {
                        return too_large();
                    }
                    self.lengths.insert(id, None);
                    keep(&mut open, (id, self.parts(id)?, 0));
                }
            }
            let (last, parts, seen) = open.last_mut().expect("one that is not known yet");
            id = *last;
            if let Some(&part) = parts.get(*seen) {
                *seen += 1;
                id = part;
            } else {
                let length = self.length_by(id, parts)?;
                self.lengths.insert(id, Some(length));
                open.pop();
            }
        }
    }

    /// The length of `id`, if it is known. It has none if it is a part of itself.
    fn known_length(&self, id: Id) -> Result<Option<(u32, u32)>, Error> {
        let Extent { min, max, .. } = self.extent(id);
        let shallow = !self.parsed.calls && !self.parsed.refers;
        let whole = shallow || !matches!(self.parsed.nodes[id as usize], Node::Seq(_) | Node::Alt(_) | Node::Capture(..) | Node::Atomic(_) | Node::Repeat { .. } | Node::Conditional { .. } | Node::Call(_) | Node::Backref { .. } | Node::Look(Look::Behind | Look::NegBehind, _));
        let length = if whole {
            Some((min, max))
        } else {
            match self.lengths.get(&id) {
                Some(&length) => length,
                None => return Ok(None),
            }
        };
        match length {
            Some((_, UNLIMITED)) | None => no_length(),
            known => Ok(known),
        }
    }

    /// What the length of `id` depends on.
    fn parts(&self, id: Id) -> Result<Vec<Id>, Error> {
        let body = |group: &usize| self.parsed.bodies.get(*group).copied().flatten().unwrap_or(self.parsed.root);
        Ok(match self.parsed.nodes[id as usize] {
            Node::Seq(ref items) | Node::Alt(ref items) => gather(items.iter().copied())?,
            // To PCRE one without another branch always takes this one.
            Node::Conditional { yes, no, .. } if self.parsed.nodes[no as usize] == Node::Empty => vec![yes],
            Node::Conditional { yes, no, .. } => vec![yes, no],
            Node::Capture(_, body) | Node::Atomic(body) | Node::Repeat { body, max: Some(_), .. } | Node::Look(_, body) => vec![body],
            Node::Call(ref group) => vec![body(group)],
            Node::Backref { ref groups, .. } if groups.len() == 1 => vec![body(&groups[0])],
            _ => return no_length(),
        })
    }

    /// The length of `id` by those of its `parts`.
    fn length_by(&self, id: Id, parts: &[Id]) -> Result<(u32, u32), Error> {
        let node = &self.parsed.nodes[id as usize];
        let mut all: (u32, u32) = if matches!(node, Node::Look(..) | Node::Seq(_) | Node::Repeat { .. }) { (0, 0) } else { (UNLIMITED, 0) };
        for &part in parts {
            let Some(own) = self.known_length(part)? else { continue };
            all = match *node {
                Node::Look(..) => all,
                Node::Seq(_) => (all.0.saturating_add(own.0), all.1.saturating_add(own.1)),
                Node::Repeat { min, max: Some(max), .. } => (own.0.saturating_mul(min), own.1.saturating_mul(max)),
                _ => (all.0.min(own.0), all.1.max(own.1)),
            };
        }
        Ok(all)
    }

    // ---- when it is written ----

    fn finish(&mut self) {
        let program = &mut self.program;
        // A jump to a jump goes where that does.
        let end = |ops: &[Op], mut to: u32| {
            for _ in 0..64 {
                match ops.get(to as usize) {
                    Some(&Op::Jump(next)) => to = next,
                    _ => break,
                }
            }
            to
        };
        for pc in (0..program.ops.len()).rev() {
            let ops = &program.ops;
            program.ops[pc] = match ops[pc] {
                Op::Split(a, b) => Op::Split(end(ops, a), end(ops, b)),
                Op::Jump(to) => Op::Jump(end(ops, to)),
                Op::IfSet { group, no } => Op::IfSet { group, no: end(ops, no) },
                // What cannot follow is not worth a choice.
                Op::Run { one, lo, hi, how: How::Greedy } if program.differs(one, pc) => Op::Run { one, lo, hi, how: How::Possessive },
                op => op,
            };
        }
        if program.ops[0] == Op::Assert(Zero::Attempt) {
            let anywhere = match program.ops[1] {
                // Where a newline is written, only those that go from line to line keep out.
                _ if self.parsed.newline => !program.begins_with(true),
                Op::One(one) => !program.matches(one, 0x0A),
                _ => false,
            };
            if anywhere {
                program.ops[0] = Op::Jump(1);
            }
        }
        program.at_start = program.begins_with(false);
        program.lead = Lead::new(program, &self.parsed);
    }

    fn sources(&mut self) {
        let program = &mut self.program;
        let regular = program.regular.as_mut().expect("the last phase but one");
        let targets = |op: &Op| match *op {
            Op::Split(a, b) => [a, b],
            Op::Jump(to) | Op::Loop { body: to, .. } => [to, NONE],
            _ => [NONE, NONE],
        };
        let mut from = vec![0u32; program.ops.len() + 2];
        for to in program.ops.iter().flat_map(targets).filter(|&to| to != NONE) {
            from[to as usize + 2] += 1;
        }
        let mut sum = 0;
        for count in &mut from {
            sum += *count;
            *count = sum;
        }
        let mut sources = vec![0; sum as usize];
        for (pc, op) in program.ops.iter().enumerate() {
            for to in targets(op).into_iter().filter(|&to| to != NONE) {
                let next = &mut from[to as usize + 1];
                sources[*next as usize] = pc as u32;
                *next += 1;
            }
        }
        (regular.from, regular.sources) = (from, sources);
    }
}

impl Program {
    /// Whether what follows the run at `pc` begins with a character that is not in the run.
    fn differs(&self, one: One, pc: usize) -> bool {
        let next = match self.ops[self.settle(pc as u32 + 1) as usize] {
            Op::One(next) => next,
            Op::Run { one: next, lo: 1.., .. } => next,
            _ => return false,
        };
        match (one, next) {
            (One::Any, _) | (_, One::Any) => false,
            (one, One::Char(c)) | (One::Char(c), one) => !self.matches(one, c),
            (One::Set(a), One::Set(b)) => {
                let (a, b) = (&self.sets[a as usize].ranges, &self.sets[b as usize].ranges);
                // A look at large sets takes longer than it may save.
                a.len() + b.len() < 64 && chars::common(a, b).is_empty()
            }
        }
    }

    /// Whether every way through the program begins with a look at the start, or with one for that of
    /// a `line` or all that is left of one.
    fn begins_with(&self, line: bool) -> bool {
        let mut seen = vec![0u64; self.ops.len() / 64 + 1];
        let mut work = vec![0];
        while let Some(pc) = work.pop() {
            let pc = self.settle(pc);
            let (word, bit) = (&mut seen[pc as usize / 64], 1 << (pc % 64));
            if *word & bit != 0 {
                continue;
            }
            *word |= bit;
            match self.ops[pc as usize] {
                Op::Assert(Zero::Start) => {}
                Op::Assert(Zero::LineStart { .. }) if line => {}
                Op::Run { one: One::Any, lo: 0, hi: MANY, .. } if line => {}
                Op::Split(a, b) => {
                    keep(&mut work, a);
                    keep(&mut work, b);
                }
                Op::Assert(Zero::Attempt) => keep(&mut work, pc + 1),
                _ if line => return false,
                Op::Assert(_) | Op::Mark(_, Marked::Atomic) => keep(&mut work, pc + 1),
                _ => return false,
            }
        }
        true
    }
}

/// What is searched: text in UTF-8, or bytes that are a character each.
#[derive(Clone, Copy)]
pub(super) struct Text<'a> {
    pub bytes: &'a [u8],
    /// The bytes are UTF-8, which was checked.
    pub unicode: bool,
    /// Where newlines begin that end the text, the first first; past any place if there are none.
    pub finals: [usize; 2],
    crlf: bool,
}

impl<'a> Text<'a> {
    pub(super) fn new(bytes: &'a [u8], unicode: bool, newline: Newline) -> Self {
        let len = bytes.len();
        let mut text = Self { bytes, unicode, finals: [usize::MAX; 2], crlf: newline == Newline::CrLf };
        let pair = bytes.ends_with(b"\r\n");
        let one = |last: u8| if bytes.last() == Some(&last) { [len - 1, usize::MAX] } else { [usize::MAX; 2] };
        text.finals = match newline {
            Newline::Lf => one(b'\n'),
            Newline::Cr => one(b'\r'),
            Newline::Nul => one(0),
            Newline::CrLf if pair => [len - 2, usize::MAX],
            Newline::CrLf => [usize::MAX; 2],
            Newline::AnyCrLf | Newline::Any if pair => [len - 2, len - 1],
            Newline::AnyCrLf | Newline::Any => match text.last(len) {
                Some((c, length)) if c == 0x0A || c == 0x0D || newline == Newline::Any && chars::contains(chars::VERTICAL, c) => {
                    [len - length, usize::MAX]
                }
                _ => [usize::MAX; 2],
            },
        };
        text
    }

    /// The character at `at` and the bytes it takes.
    #[inline(always)]
    pub(super) fn next(self, at: usize) -> Option<(u32, usize)> {
        let &first = self.bytes.get(at)?;
        if !self.unicode || first < 0x80 {
            return Some((u32::from(first), 1));
        }
        Some(self.wide(at))
    }

    /// The character at `at`, where one of more bytes than one begins.
    #[inline(always)]
    pub(super) fn wide(self, at: usize) -> (u32, usize) {
        // UTF-8, and `at` is where a character begins: what it says follows is there.
        let byte = |i: usize| u32::from(self.bytes[at + i]) & 0x3F;
        match self.bytes[at] {
            first @ ..0xE0 => ((u32::from(first) & 0x1F) << 6 | byte(1), 2),
            first @ ..0xF0 => ((u32::from(first) & 0xF) << 12 | byte(1) << 6 | byte(2), 3),
            first => ((u32::from(first) & 7) << 18 | byte(1) << 12 | byte(2) << 6 | byte(3), 4),
        }
    }

    /// The character before `at` and the bytes it takes.
    #[inline(always)]
    pub(super) fn last(self, at: usize) -> Option<(u32, usize)> {
        let mut from = at.checked_sub(1)?;
        let last = self.bytes[from];
        if !self.unicode || last < 0x80 {
            return Some((u32::from(last), 1));
        }
        while self.bytes[from] & 0xC0 == 0x80 {
            from -= 1;
        }
        Some(self.wide(from))
    }

    /// Where the character at `at` ends.
    #[inline]
    pub(super) fn after(self, at: usize) -> usize {
        match self.bytes.get(at) {
            Some(0xF0..) if self.unicode => at + 4,
            Some(0xE0..) if self.unicode => at + 3,
            Some(0x80..) if self.unicode => at + 2,
            _ => at + 1,
        }
    }

    pub(super) fn is_boundary(self, at: usize) -> bool {
        !self.unicode || self.bytes.get(at).is_none_or(|byte| byte & 0xC0 != 0x80)
    }

    /// Whether `zero` holds at `at`, in a search from `origin` on.
    pub(super) fn holds(self, zero: Zero, at: usize, origin: usize, program: &Program) -> bool {
        let word = |c: Option<(u32, usize)>| c.is_some_and(|(c, _)| program.is_word(c));
        let newline = |c: Option<(u32, usize)>| c.is_some_and(|(c, _)| chars::contains(program.newlines, c));
        let end = at == self.bytes.len();
        match zero {
            Zero::Start => at == 0,
            Zero::End => end,
            Zero::FinalEnd => end || self.finals.contains(&at),
            Zero::LineStart { notbol } if at == 0 => !notbol,
            Zero::LineStart { .. } if self.crlf => !end && self.bytes[..at].ends_with(b"\r\n"),
            Zero::LineStart { .. } => !end && newline(self.last(at)),
            Zero::LineEnd { noteol } if end => !noteol,
            Zero::LineEnd { .. } if self.crlf => self.bytes[at..].starts_with(b"\r\n"),
            Zero::LineEnd { .. } => newline(self.next(at)),
            Zero::Word => word(self.last(at)) != word(self.next(at)),
            Zero::NotWord => word(self.last(at)) == word(self.next(at)),
            Zero::Origin => at == origin,
            Zero::Attempt => at == origin || end || self.bytes[at] != b'\n' || self.bytes[at - 1] != b'\r',
            Zero::NotCrLf => !self.bytes[at..].starts_with(b"\r\n"),
        }
    }
}
