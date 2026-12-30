//! The program of a pattern, which every search runs, and how it is made from the tree of
//! [`pcre`](super::pcre). An op stands for a character, not for a byte, so the largest set takes as
//! much as a letter. [`Making::go_on`] stops wherever it is asked to between two parts of the work.

use super::chars::{self, Set};
use super::classes::Classes;
use super::literals::{self, Lead};
use super::pcre::{Cond, Error, Extent, Id, Look, Named, Names, Newline, Node, Parsed, RepeatKind, Zero, END, TOO_LARGE, UNLIMITED};
use super::{arc_size, vec_size};
use std::collections::HashSet;
use std::sync::Arc;

/// Matches one character.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum One {
    Any,
    /// Any, but where `\r\n` begins.
    Dot,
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
    /// The text of the group once more; [`FOUND`] is the one that [`Op::Find`] found.
    Same { group: u32, caseless: bool },
    /// Goes on at `no` if the group is not set.
    IfSet { group: u32, no: u32 },
    /// The first group that is set of those with a name, as [`Named::Groups`] has them; goes on at `no`
    /// if none is, or fails if that is [`NONE`].
    Find { name: u32, no: u32 },
    /// `\R`.
    LineBreak,
    /// Counts from nothing in a register.
    Zero(u32),
    /// Goes on for one more time as long as the register says there were less than `lo`, and at `out`
    /// from `hi` on. Both are tried between those.
    Times { reg: u32, out: u32, lo: u16, hi: u16, greedy: bool },
    /// One more time.
    Count(u32),
    Call(u32),
    /// The end of a group's body: goes back where the group was called, if it was.
    Return(u32),
}

const _: () = assert!(size_of::<Op>() == 16);

/// See [`Op::Same`].
pub(super) const FOUND: u32 = u32::MAX;

/// `hi` of an [`Op::Run`] without a limit. A pattern cannot ask for more than one less, or it means this.
pub(super) const MANY: u16 = u16::MAX;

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
    /// What `\R` matches besides `\r\n`.
    pub breaks: &'static [(u32, u32)],
    pub names: Arc<Names>,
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
    /// Ops that go on at another than the next, by that other. An op goes on at two of those at most:
    /// what is in these is twice the op and which of them it is, and one more, or 0. Here is the last of
    /// those that go on at each op,
    last: Vec<u32>,
    /// ... and for each the one before.
    before: Vec<u32>,
}

impl Regular {
    /// What to give to [`Regular::source`] for one that goes on at `pc`, or 0.
    #[inline(always)]
    pub(super) fn sources(&self, pc: u32) -> u32 {
        self.last[pc as usize]
    }

    /// The op, and what to give for the next.
    #[inline(always)]
    pub(super) fn source(&self, at: u32) -> (u32, u32) {
        ((at - 1) / 2, self.before[at as usize - 1])
    }
}

impl Program {
    /// Bytes it holds besides itself.
    pub(super) fn size(&self) -> usize {
        let regular = self.regular.as_ref().map_or(0, |own| own.classes.size() + vec_size(&own.last) + vec_size(&own.before));
        let sets: usize = self.sets.iter().map(|set| arc_size(&set.ranges)).sum();
        vec_size(&self.ops) + vec_size(&self.bodies) + vec_size(&self.sets) + sets + regular + self.lead.size()
    }

    #[inline(always)]
    pub(super) fn matches(&self, one: One, c: u32) -> bool {
        match one {
            One::Any | One::Dot => true,
            One::Char(own) => own == c,
            One::Set(set) => self.sets[set as usize].has(c),
        }
    }

    pub(super) fn set(&self, set: u32) -> &Set {
        &self.sets[set as usize]
    }

    /// The bytes of the character at `at`, if `one` matches it.
    #[inline(always)]
    pub(super) fn takes(&self, one: One, text: Text, at: usize) -> Option<usize> {
        let (c, length) = text.next(at)?;
        (self.matches(one, c) && (one != One::Dot || c != 0x0D || text.bytes.get(at + 1) != Some(&0x0A))).then_some(length)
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
/// that stops. OTP refuses patterns that take more than 64 KB as PCRE2 writes them, and nothing takes
/// more than two ops for a byte of that (`what_otp_compiles_is_compiled`); a few that OTP refuses are
/// let through. But PCRE2 only counts how often one character is there: where such counts are too much
/// for a regular program, it is written as one that backtracks, which counts too.
const MAX_OPS: usize = 1 << 17;

/// Ops that are looked at, or written, in a step.
const PART: usize = 32;

/// What is left to be written, the next last.
enum Task {
    Node(Id),
    /// This and those after it.
    Nodes(Id),
    Repeat { body: Id, min: u32, max: Option<u32>, greedy: bool },
    Put(Op),
    /// The same so many times.
    Ones(One, u32),
    /// The next alternative, after one that began with the split.
    Next { next: Id, split: u32, ends: u32 },
    /// The jumps from the ends of alternatives, each of which names the one before.
    Ends(u32),
    /// Has the split go on here when it fails.
    Else(u32),
    /// Has the op, which goes on elsewhere, go on here.
    Land(u32),
    /// The other branch of the test or split `from`, over which the first jumps.
    Second { from: u32, id: Id },
    Copies(Copies),
    /// The next alternative that is looked at behind; it is written when its length is known.
    Behind { next: Id, more: bool, split: u32, ends: u32, here: u32 },
    Measure,
    Measured { next: Id, more: bool, ends: u32, here: u32 },
}

/// A repetition whose body has been written.
struct Copies {
    /// Where, and how many ops it is; 0 before that is looked at.
    from: u32,
    length: u32,
    /// Ops of the next one that are written.
    copied: u32,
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

/// What is left to do, one after the other.
enum Phase {
    Write,
    /// Has a jump to a jump go where that does, for the ops before this one, from the last on.
    Join(usize),
    /// Finds whether all ways begin at the start of a line, or only of the subject.
    Begin(Beginnings),
    Lead(Box<literals::Making>),
    Classes(Box<super::classes::Making>),
    Sources(usize),
}

/// The ways through a program that are gone, up to a look at where they begin.
struct Beginnings {
    line: bool,
    seen: Vec<bool>,
    work: Vec<u32>,
}

impl Beginnings {
    fn new(line: bool, ops: usize) -> Self {
        Self { line, seen: vec![false; ops], work: vec![0] }
    }
}

/// The length of something a look behind matches, as it is being found out: a part of it, or what a call
/// calls.
struct Part {
    id: Id,
    /// The next of what it consists of, and what those before match.
    next: Id,
    sum: (u32, u32),
}

/// How long what a group matches is.
#[derive(Clone, Copy, PartialEq)]
enum Length {
    Unknown,
    /// It is being found out: it calls itself if it is asked for.
    Asked,
    Known((u32, u32)),
}

/// A program that is being made.
pub(super) struct Making {
    parsed: Parsed,
    program: Program,
    tasks: Vec<Task>,
    phase: Phase,
    /// Loops that what is written now is in.
    loops: usize,
    /// It would have more ops than there may be.
    full: bool,
    /// What is measured is a part of the one before, and the length of the last that was.
    measures: Vec<Part>,
    length: (u32, u32),
    /// By group, the pattern itself being the first.
    lengths: Vec<Length>,
    /// Looks behind in what is looked at behind, which have a length of their own.
    looks: HashSet<Id>,
}

fn too_large<T>() -> Result<T, Error> {
    Err(Error { msg: TOO_LARGE.into(), offset: 0 })
}

impl Making {
    pub(super) fn new(mut parsed: Parsed) -> Self {
        let program = Program {
            ops: Vec::new(),
            sets: core::mem::take(&mut parsed.sets),
            bodies: vec![0; parsed.groups + 1],
            regs: 0,
            groups: parsed.groups + 1,
            word: parsed.word,
            unicode_case: parsed.opts.unicode || parsed.opts.ucp,
            newlines: parsed.opts.newlines(),
            breaks: if parsed.opts.bsr_anycrlf { &[(0x0A, 0x0A), (0x0D, 0x0D)] } else { chars::VERTICAL },
            names: Arc::clone(&parsed.names),
            regular: None,
            at_start: false,
            takes: parsed.extents[parsed.root as usize].min > 0,
            lead: Lead::default(),
        };
        let lengths = vec![Length::Unknown; parsed.groups + 1];
        parsed.captures.resize(parsed.groups + 1, END);
        let mut own = Self {
            parsed,
            program,
            tasks: Vec::new(),
            phase: Phase::Write,
            loops: 0,
            full: false,
            measures: Vec::new(),
            length: (0, 0),
            lengths,
            looks: HashSet::new(),
        };
        own.begin();
        own
    }

    fn begin(&mut self) {
        self.program.ops.clear();
        self.tasks.clear();
        self.tasks.push(Task::Put(Op::Match));
        if self.parsed.calls {
            self.tasks.push(Task::Put(Op::Return(0)));
        }
        self.tasks.push(Task::Node(self.parsed.root));
        if matches!(self.parsed.opts.newline, Newline::CrLf | Newline::AnyCrLf | Newline::Any) {
            self.program.ops.push(Op::Assert(Zero::Attempt));
            self.program.bodies[0] = 1;
        }
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub(super) fn go_on(&mut self, steps: &mut usize) -> Option<Result<Program, Error>> {
        loop {
            if *steps == 0 {
                return None;
            }
            let ops = self.program.ops.len();
            match &mut self.phase {
                Phase::Write => {
                    match self.write() {
                        Err(_) if self.full && !self.parsed.backtracks => {
                            // Nothing is called in it, so no group's body has a place.
                            (self.full, self.parsed.backtracks) = (false, true);
                            (self.program.regs, self.loops) = (0, 0);
                            self.begin();
                        }
                        Err(e) => return Some(Err(e)),
                        Ok(()) => {}
                    }
                    *steps = steps.saturating_sub(1 + self.program.ops.len().saturating_sub(ops) / 8);
                    if self.tasks.is_empty() {
                        self.phase = Phase::Join(self.program.ops.len());
                    }
                }
                Phase::Join(0) => {
                    // Where a newline is written, only those that go from line to line keep out.
                    let line = self.parsed.newline && self.program.ops[0] == Op::Assert(Zero::Attempt);
                    if !line {
                        self.unless_newline();
                    }
                    self.phase = Phase::Begin(Beginnings::new(line, ops));
                }
                Phase::Join(pc) => {
                    let from = pc.saturating_sub(PART);
                    *steps = steps.saturating_sub(PART / 8 + self.program.join(from..*pc) / 8);
                    *pc = from;
                }
                Phase::Begin(begin) => {
                    let line = begin.line;
                    let all = self.program.begins(begin, steps)?;
                    self.phase = if line {
                        if !all {
                            self.program.ops[0] = Op::Jump(1);
                        }
                        Phase::Begin(Beginnings::new(false, ops))
                    } else {
                        self.program.at_start = all;
                        Phase::Lead(Box::default())
                    };
                }
                Phase::Lead(making) => {
                    self.program.lead = making.go_on(&self.program, &self.parsed, steps)?;
                    if self.parsed.backtracks {
                        return Some(Ok(self.take()));
                    }
                    self.phase = Phase::Classes(Box::new(super::classes::Making::new(self.parsed.opts.unicode)));
                }
                Phase::Classes(making) => match making.go_on(&self.program, steps)? {
                    Err(e) => return Some(Err(e)),
                    Ok(classes) => {
                        self.program.regular = Some(Regular { classes, last: vec![0; ops], before: vec![0; 2 * ops] });
                        self.phase = Phase::Sources(0);
                    }
                },
                Phase::Sources(from) => {
                    let upto = ops.min(*from + PART);
                    self.program.sources(*from..upto);
                    *steps = steps.saturating_sub(PART / 8);
                    if upto == ops {
                        return Some(Ok(self.take()));
                    }
                    *from = upto;
                }
            }
        }
    }

    /// Where no newline is written, only a first op that is one keeps out.
    fn unless_newline(&mut self) {
        let ops = &mut self.program.ops;
        if ops[0] == Op::Assert(Zero::Attempt) {
            let keeps = match ops[1] {
                Op::One(One::Any | One::Dot) => true,
                Op::One(One::Char(c)) => c == 0x0A,
                Op::One(One::Set(set)) => self.program.sets[set as usize].has(0x0A),
                _ => true,
            };
            if !keeps {
                ops[0] = Op::Jump(1);
            }
        }
    }

    fn take(&mut self) -> Program {
        let empty = Program {
            ops: Vec::new(),
            sets: Vec::new(),
            bodies: Vec::new(),
            names: Arc::default(),
            lead: Lead::default(),
            regular: None,
            ..self.program
        };
        core::mem::replace(&mut self.program, empty)
    }

    // ---- writing ----

    fn at(&self) -> u32 {
        self.program.ops.len() as u32
    }

    fn add(&mut self, op: Op) -> u32 {
        self.program.ops.push(op);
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
            Node::Dot => Some(One::Dot),
            _ => None,
        }
    }

    /// Whether `more` ops may be written.
    fn room(&mut self, more: usize) -> Result<(), Error> {
        if self.program.ops.len().saturating_add(more) > MAX_OPS {
            self.full = true;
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
            Task::Nodes(id) => {
                let next = self.parsed.next[id as usize];
                if next != END {
                    self.tasks.push(Task::Nodes(next));
                }
                return self.node(id);
            }
            Task::Ones(one, left) => {
                let now = left.min(PART as u32);
                self.program.ops.extend((0..now).map(|_| Op::One(one)));
                if left > now {
                    self.tasks.push(Task::Ones(one, left - now));
                }
            }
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
                    // What goes on after the jump back when there were enough.
                    Op::Times { out, .. } => {
                        *out = at + 1;
                        self.program.ops.push(Op::Jump(from));
                    }
                    op => *op = Op::Jump(at),
                }
            }
            Task::Second { from, id } => {
                let end = self.add(Op::Jump(NONE));
                let at = self.at();
                match &mut self.program.ops[from as usize] {
                    Op::IfSet { no, .. } | Op::Find { no, .. } => *no = at,
                    op => *op = Op::Split(from + 1, at),
                }
                self.tasks.push(Task::Ends(end));
                self.tasks.push(Task::Node(id));
            }
            Task::Ends(mut last) => {
                let at = self.at();
                for _ in 0..PART {
                    if last == NONE {
                        return Ok(());
                    }
                    let op = &mut self.program.ops[last as usize];
                    let Op::Jump(before) = *op else { unreachable!("the end of an alternative") };
                    *op = Op::Jump(at);
                    last = before;
                }
                self.tasks.push(Task::Ends(last));
            }
            Task::Next { next: part, split, ends } => {
                let ends = self.next_alternative(split, ends);
                let next = self.parsed.next[part as usize];
                if next == END {
                    self.tasks.push(Task::Ends(ends));
                } else {
                    let split = self.add(Op::Fail);
                    self.tasks.push(Task::Next { next, split, ends });
                }
                self.tasks.push(Task::Node(part));
            }
            Task::Behind { next, more, split, ends, here } => {
                let ends = self.next_alternative(split, ends);
                self.tasks.push(Task::Measured { next, more, ends, here });
                self.tasks.push(Task::Measure);
                self.measure(next)?;
            }
            Task::Measure => {
                for _ in 0..PART {
                    if self.measures.is_empty() {
                        return Ok(());
                    }
                    self.measure_on()?;
                }
                self.tasks.push(Task::Measure);
            }
            Task::Measured { next: part, more, ends, here } => {
                let (min, max) = self.length;
                let next = if more { self.parsed.next[part as usize] } else { END };
                if next == END {
                    self.tasks.push(Task::Ends(ends));
                } else {
                    let split = self.add(Op::Fail);
                    self.tasks.push(Task::Behind { next, more, split, ends, here });
                }
                if max > 0 {
                    self.add(Op::Back { min, max });
                }
                if min != max {
                    self.tasks.push(Task::Put(Op::AtReg(here)));
                }
                self.tasks.push(Task::Node(part));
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

    fn node(&mut self, id: Id) -> Result<(), Error> {
        let regular = !self.parsed.backtracks;
        match self.parsed.nodes[id as usize] {
            Node::Empty => {}
            Node::Char(_) | Node::Set(_) | Node::Any | Node::Dot => {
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
                self.add(Op::LineBreak);
            }
            Node::Seq(first, _) => self.tasks.push(Task::Nodes(first)),
            Node::Alt(first) => self.tasks.push(Task::Next { next: first, split: NONE, ends: NONE }),
            Node::Capture(group, body) => {
                let group = group as u32;
                let at = self.add(Op::Open(group));
                let first = &mut self.program.bodies[group as usize];
                if *first == 0 {
                    // The pattern itself is at 0, and no other group.
                    *first = at + 1;
                }
                if self.parsed.calls {
                    self.tasks.push(Task::Put(Op::Return(group)));
                }
                self.tasks.push(Task::Put(Op::Close(group)));
                self.tasks.push(Task::Node(body));
            }
            Node::Atomic(body) => self.atomic(Task::Node(body)),
            Node::Repeat { body, min, max, kind } => {
                let greedy = kind != RepeatKind::Lazy;
                match (self.single(body), max) {
                    (Some(one), _) if !regular && max != Some(0) => {
                        let how = match kind {
                            RepeatKind::Greedy => How::Greedy,
                            RepeatKind::Lazy => How::Lazy,
                            RepeatKind::Possessive => How::Possessive,
                        };
                        // The most a pattern can ask for means no limit here: one more says the same.
                        const MOST: u32 = MANY as u32 - 1;
                        if min > MOST {
                            self.add(Op::One(one));
                        }
                        let hi = max.map_or(MANY, |max| max.min(MOST) as u16);
                        self.add(Op::Run { one, lo: min.min(MOST) as u16, hi, how });
                        if min <= MOST && max.is_some_and(|max| max > MOST) {
                            self.add(Op::Run { one, lo: 0, hi: 1, how });
                        }
                    }
                    _ if kind == RepeatKind::Possessive => self.atomic(Task::Repeat { body, min, max, greedy }),
                    _ => return self.repeat(body, min, max, greedy),
                }
            }
            Node::Look(look, body) => self.look(look, body, None),
            Node::Backref { to, caseless } => {
                let group = match to {
                    Named::Group(group) => group,
                    Named::Groups(name) => {
                        self.add(Op::Find { name, no: NONE });
                        FOUND
                    }
                };
                self.add(Op::Same { group, caseless });
            }
            Node::Call(to) => {
                self.add(Op::Call(self.called(to)));
            }
            Node::Conditional { cond, yes, no } => match cond {
                Cond::Define => {
                    // It is there for its groups to be called.
                    let skip = self.add(Op::Fail);
                    self.tasks.push(Task::Land(skip));
                    self.tasks.push(Task::Node(yes));
                }
                Cond::Group(to) => {
                    let from = self.add(match to {
                        Named::Group(group) => Op::IfSet { group, no: NONE },
                        Named::Groups(name) => Op::Find { name, no: NONE },
                    });
                    self.tasks.push(Task::Second { from, id: no });
                    self.tasks.push(Task::Node(yes));
                }
                Cond::Assert(look, body) => self.look(look, body, Some((yes, no))),
            },
        }
        Ok(())
    }

    /// The group that a call calls: the first with the name.
    fn called(&self, to: Named) -> u32 {
        match to {
            Named::Group(group) => group,
            Named::Groups(name) => self.parsed.names.groups[name as usize][0],
        }
    }

    fn atomic(&mut self, body: Task) {
        let mark = self.reg();
        self.add(Op::Mark(mark, Marked::Atomic));
        self.tasks.push(Task::Put(Op::Cut(mark)));
        self.tasks.push(body);
    }

    /// A look around, or the condition of two branches.
    fn look(&mut self, look: Look, body: Id, branches: Option<(Id, Id)>) {
        let behind = matches!(look, Look::Behind | Look::NegBehind);
        let negative = matches!(look, Look::NegAhead | Look::NegBehind);
        let (mark, here) = (self.reg(), self.reg());
        let begun = self.add(Op::Mark(mark, if behind { Marked::Behind(NONE) } else { Marked::Ahead }));
        self.add(Op::Here(here));
        // What follows, from the last on.
        if let Some((yes, no)) = branches {
            let from = self.add(Op::Fail);
            let (first, second) = if negative { (no, yes) } else { (yes, no) };
            self.tasks.push(Task::Second { from, id: second });
            self.tasks.push(Task::Node(first));
            self.tasks.push(Task::Put(Op::GoTo(here)));
        } else {
            if behind {
                self.tasks.push(Task::Land(begun));
            }
            if negative {
                let split = self.add(Op::Fail);
                self.tasks.push(Task::Else(split));
                self.tasks.push(Task::Put(Op::Fail));
            } else {
                self.tasks.push(Task::Put(Op::GoTo(here)));
            }
        }
        self.tasks.push(Task::Put(Op::Cut(mark)));
        self.tasks.push(if behind {
            let (next, more) = match self.parsed.nodes[body as usize] {
                Node::Alt(first) => (first, true),
                _ => (body, false),
            };
            Task::Behind { next, more, split: NONE, ends: NONE, here }
        } else {
            Task::Node(body)
        });
    }

    fn repeat(&mut self, body: Id, min: u32, max: Option<u32>, greedy: bool) -> Result<(), Error> {
        let own = self.extent(body);
        if max == Some(0) {
            if own.captures && self.parsed.calls {
                let skip = self.add(Op::Fail);
                self.tasks.push(Task::Land(skip));
                self.tasks.push(Task::Node(body));
            }
            return Ok(());
        }
        // Where it matches nothing, once does as much as often.
        let (min, max) = if own.max == 0 && !own.captures { (min.min(1), Some(1)) } else { (min, max) };
        if let (Some(one), None) = (self.single(body), max) {
            self.tasks.push(Task::Put(Op::Run { one, lo: 0, hi: MANY, how: if greedy { How::Greedy } else { How::Lazy } }));
            self.tasks.push(Task::Ones(one, min));
            return Ok(());
        }
        // PCRE2 counts how often these are there, too.
        if matches!(self.parsed.nodes[body as usize], Node::Backref { .. } | Node::LineBreak) && max.unwrap_or(min) > 1 {
            let reg = self.reg();
            self.add(Op::Zero(reg));
            let times = self.add(Op::Times { reg, out: NONE, lo: min as u16, hi: max.unwrap_or(min) as u16, greedy });
            self.add(Op::Count(reg));
            if max.is_none() {
                self.tasks.push(Task::Repeat { body, min: 0, max: None, greedy });
            }
            self.tasks.push(Task::Land(times));
            self.tasks.push(Task::Node(body));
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
        self.tasks.push(Task::Copies(Copies { from, length: 0, copied: 0, skip, min, max, greedy, reg, done: 1, end: 0 }));
        self.tasks.push(Task::Node(body));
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
        if own.done < least || own.max.is_some_and(|max| own.done < max) {
            if own.copied == 0 && own.done >= least {
                self.add(order(self.at() + 1, own.end));
            }
            let now = (own.length - own.copied).min(PART as u32);
            self.copy(own.from + own.copied, now);
            own.copied += now;
            if own.copied < own.length {
                self.tasks.push(Task::Copies(own));
                return Ok(());
            }
            own.copied = 0;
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
        self.tasks.push(Task::Copies(own));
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
                Op::Jump(to) | Op::Loop { body: to, .. } | Op::IfSet { no: to, .. } | Op::Times { out: to, .. } => *to += by,
                Op::Mark(_, Marked::Behind(to)) | Op::Find { no: to, .. } if *to != NONE => *to += by,
                _ => {}
            }
        }
    }

    // ---- how many characters something matches, for a look behind ----

    /// Finds out the length of `id`, at once or with [`Making::measure_on`] when there are no more of
    /// `measures` left.
    fn measure(&mut self, id: Id) -> Result<(), Error> {
        let Extent { min, max, refers, .. } = self.extent(id);
        if !refers {
            return self.measured((min, max));
        }
        let (next, sum) = match self.parsed.nodes[id as usize] {
            Node::Seq(first, _) => (first, (0, 0)),
            Node::Alt(first) => (first, (UNLIMITED, 0)),
            // To PCRE one without another branch always takes this one.
            Node::Conditional { yes, .. } => (yes, (UNLIMITED, 0)),
            Node::Capture(group, body) => {
                if self.parsed.captures[group] == id {
                    self.lengths[group] = Length::Asked;
                }
                (body, (0, 0))
            }
            Node::Look(Look::Behind | Look::NegBehind, body) if self.looks.insert(id) => (body, (0, 0)),
            Node::Look(..) => return self.measured((0, 0)),
            Node::Atomic(body) | Node::Repeat { body, max: Some(_), .. } => (body, (0, 0)),
            // To PCRE this has no length then, whatever the group is.
            Node::Backref { .. } if self.parsed.resets => return self.unlimited(),
            Node::Backref { to: to @ Named::Group(_), .. } | Node::Call(to) => {
                let group = self.called(to) as usize;
                match self.lengths[group] {
                    Length::Known(length) => return self.measured(length),
                    Length::Asked => return self.unlimited(),
                    Length::Unknown => {}
                }
                self.lengths[group] = Length::Asked;
                (if group == 0 { self.parsed.root } else { self.parsed.captures[group] }, (0, 0))
            }
            _ => return self.unlimited(),
        };
        self.measures.push(Part { id, next, sum });
        Ok(())
    }

    fn unlimited<T>(&self) -> Result<T, Error> {
        Err(Error { msg: "length of lookbehind assertion is not limited".into(), offset: 0 })
    }

    /// The next thing that the last of `measures` consists of, or its own length when there is none.
    fn measure_on(&mut self) -> Result<(), Error> {
        let part = self.measures.last_mut().expect("one that is asked for");
        if part.next != END {
            let next = core::mem::replace(&mut part.next, END);
            match self.parsed.nodes[part.id as usize] {
                Node::Seq(..) | Node::Alt(_) => part.next = self.parsed.next[next as usize],
                Node::Conditional { yes, no, .. } if next == yes && self.parsed.nodes[no as usize] != Node::Empty => part.next = no,
                _ => {}
            }
            return self.measure(next);
        }
        let Part { id, sum, .. } = self.measures.pop().expect("looked at");
        let length = match self.parsed.nodes[id as usize] {
            Node::Capture(group, _) if self.parsed.captures[group] == id => {
                self.lengths[group] = Length::Known(sum);
                sum
            }
            Node::Backref { to, .. } | Node::Call(to) => {
                let group = self.called(to) as usize;
                self.lengths[group] = Length::Known(sum);
                sum
            }
            Node::Look(..) => (0, 0),
            Node::Repeat { min, max: Some(max), .. } => (sum.0.saturating_mul(min), sum.1.saturating_mul(max)),
            _ => sum,
        };
        self.measured(length)
    }

    /// Takes the length of a part, or of all there is.
    fn measured(&mut self, (min, max): (u32, u32)) -> Result<(), Error> {
        if max == UNLIMITED {
            return self.unlimited();
        }
        let Some(part) = self.measures.last_mut() else {
            self.length = (min, max);
            return Ok(());
        };
        part.sum = match self.parsed.nodes[part.id as usize] {
            Node::Alt(_) | Node::Conditional { .. } => (part.sum.0.min(min), part.sum.1.max(max)),
            _ => (part.sum.0.saturating_add(min), part.sum.1.saturating_add(max)),
        };
        Ok(())
    }
}

impl Program {
    /// Has the ops at `pcs` go on where the jumps they go to do; how many of those there were.
    fn join(&mut self, pcs: core::ops::Range<usize>) -> usize {
        // Those after these go no further than one jump, but those before may.
        let mut hops = 0;
        let mut end = |ops: &[Op], mut to: u32| {
            for _ in 0..64 {
                match ops.get(to as usize) {
                    Some(&Op::Jump(next)) => to = next,
                    _ => break,
                }
                hops += 1;
            }
            to
        };
        for pc in pcs.rev() {
            let ops = &self.ops;
            self.ops[pc] = match ops[pc] {
                Op::Split(a, b) => Op::Split(end(ops, a), end(ops, b)),
                Op::Jump(to) => Op::Jump(end(ops, to)),
                Op::IfSet { group, no } => Op::IfSet { group, no: end(ops, no) },
                // What cannot follow is not worth a choice.
                Op::Run { one, lo, hi, how: How::Greedy } if self.differs(one, pc) => Op::Run { one, lo, hi, how: How::Possessive },
                op => op,
            };
        }
        hops
    }

    /// Adds the ops at `pcs` to the sources of those they go on at.
    fn sources(&mut self, pcs: core::ops::Range<usize>) {
        let regular = self.regular.as_mut().expect("the last phase but one");
        for pc in pcs {
            let to = match self.ops[pc] {
                Op::Split(a, b) => [a, b],
                Op::Jump(to) | Op::Loop { body: to, .. } => [to, NONE],
                _ => continue,
            };
            for (i, to) in to.into_iter().enumerate().filter(|own| own.1 != NONE) {
                let own = 2 * pc + i;
                regular.before[own] = core::mem::replace(&mut regular.last[to as usize], own as u32 + 1);
            }
        }
    }

    /// Whether what follows the run at `pc` begins with a character that is not in the run.
    fn differs(&self, one: One, pc: usize) -> bool {
        let next = match self.ops[self.settle(pc as u32 + 1) as usize] {
            Op::One(next) => next,
            Op::Run { one: next, lo: 1.., .. } => next,
            _ => return false,
        };
        match (one, next) {
            (One::Any | One::Dot, _) | (_, One::Any | One::Dot) => false,
            (one, One::Char(c)) | (One::Char(c), one) => !self.matches(one, c),
            (One::Set(a), One::Set(b)) => {
                let (a, b) = (&self.sets[a as usize].ranges, &self.sets[b as usize].ranges);
                // A look at large sets takes longer than it may save.
                a.len() + b.len() < 64 && chars::common(a, b).is_empty()
            }
        }
    }

    /// Whether every way through the program begins with a look at the start, or with one for that of
    /// a `line` or all that is left of one; `None` when the steps are not enough to tell.
    fn begins(&self, own: &mut Beginnings, steps: &mut usize) -> Option<bool> {
        let line = own.line;
        while let Some(pc) = own.work.pop() {
            if *steps == 0 {
                own.work.push(pc);
                return None;
            }
            *steps -= 1;
            let pc = self.settle(pc);
            if core::mem::replace(&mut own.seen[pc as usize], true) {
                continue;
            }
            match self.ops[pc as usize] {
                Op::Assert(Zero::Start) => {}
                Op::Assert(Zero::LineStart { .. }) if line => {}
                Op::Run { one: One::Any, lo: 0, hi: MANY, .. } if line => {}
                Op::Split(a, b) => own.work.extend([a, b]),
                Op::Assert(Zero::Attempt) => own.work.push(pc + 1),
                _ if line => return Some(false),
                Op::Assert(_) | Op::Mark(_, Marked::Atomic) => own.work.push(pc + 1),
                _ => return Some(false),
            }
        }
        Some(true)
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
        chars::wide(self.bytes, at)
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

    /// Whether a line ends at `at`, before a newline.
    pub(super) fn ends_line(self, at: usize, newlines: &[(u32, u32)]) -> bool {
        if self.crlf {
            return self.bytes[at..].starts_with(b"\r\n");
        }
        self.next(at).is_some_and(|(c, _)| chars::contains(newlines, c))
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
            Zero::LineEnd { .. } => self.ends_line(at, program.newlines),
            Zero::Word => word(self.last(at)) != word(self.next(at)),
            Zero::NotWord => word(self.last(at)) == word(self.next(at)),
            Zero::Origin => at == origin,
            Zero::Attempt => at == origin || end || self.bytes[at] != b'\n' || self.bytes[at - 1] != b'\r',
        }
    }
}
