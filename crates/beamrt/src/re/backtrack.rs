//! Backtracking over the syntax tree `fancy_regex` parses, in steps: for the scopes that may not
//! hold a thread for as long as a search takes. It finds what `fancy_regex` finds, and stops
//! whenever its caller asks it to. What it keeps is in vectors the caller can measure.

use crate::process::vec_bytes;
use fancy_regex::{Assertion, BacktrackingControlVerb, Expr, LookAround};
use regex_syntax::hir::{Class, ClassUnicode, ClassUnicodeRange, HirKind};
use std::collections::HashMap;

/// Matches one character.
#[derive(Clone, Copy)]
enum One {
    Any,
    Char(char),
    /// One of `Program::sets`.
    Set(usize),
}

enum Op {
    One(One),
    /// As many of `one` as there are, `hi` at most, and one less each time what follows fails.
    Run { one: One, lo: usize, hi: usize },
    Assert(Assertion),
    /// Goes on at the first, and at the second when that fails.
    Split(usize, usize),
    Jump(usize),
    /// Has the match begin here (`\K`).
    Begin,
    Open { reg: usize },
    Close { group: usize, reg: usize },
    Zero(usize),
    /// Before each iteration of a loop: `count` ran, the last of them from `from` on.
    Again { count: usize, from: usize, lo: usize, hi: usize, greedy: bool, end: usize },
    /// Keeps the height of the trail in the register.
    Mark(usize),
    /// Gives up the choices made since the mark.
    Cut(usize),
    Here(usize),
    GoTo(usize),
    Back(usize),
    Same { group: usize, casei: bool },
    IfSet { group: usize, no: usize },
    Call(usize),
    /// The end of a group's body: goes back where the group was called, if it was.
    Return(usize),
    /// `\G`.
    AtOrigin,
    Fail,
    Match,
}

/// A pattern to search with.
pub(super) struct Program {
    ops: Vec<Op>,
    sets: Vec<Box<[ClassUnicodeRange]>>,
    /// Where the bodies of the groups begin; 0 is the pattern.
    bodies: Vec<usize>,
    regs: usize,
}

/// Why a pattern has no program.
#[derive(Debug)]
pub(super) struct Unsupported(pub String);

impl Program {
    pub(super) fn new(pattern: &str) -> Result<Self, Unsupported> {
        let tree = Expr::parse_tree(pattern).map_err(|e| Unsupported(e.to_string()))?;
        let mut compiler = Compiler {
            program: Program { ops: Vec::new(), sets: Vec::new(), bodies: vec![0], regs: 0 },
            known: HashMap::new(),
            calls: tree.contains_subroutines,
        };
        compiler.expr(&tree.expr)?;
        if compiler.calls {
            compiler.program.ops.push(Op::Return(0));
        }
        compiler.program.ops.push(Op::Match);
        Ok(compiler.program)
    }

    /// Bytes it holds besides itself.
    pub(super) fn held(&self) -> usize {
        vec_bytes(&self.ops)
            + vec_bytes(&self.bodies)
            + vec_bytes(&self.sets)
            + self.sets.iter().map(|set| size_of_val(&**set)).sum::<usize>()
    }

    fn matches(&self, one: One, c: char) -> bool {
        match one {
            One::Any => true,
            One::Char(own) => own == c,
            One::Set(set) => {
                let set = &self.sets[set];
                let after = set.partition_point(|range| range.start() <= c);
                after > 0 && c <= set[after - 1].end()
            }
        }
    }
}

struct Compiler {
    program: Program,
    known: HashMap<(String, bool), One>,
    calls: bool,
}

/// How many characters `expr` matches, if that is always as many.
fn size(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Empty | Expr::Assertion(_) | Expr::LookAround(..) | Expr::KeepOut | Expr::ContinueFromPreviousMatchEnd => Some(0),
        Expr::Any { .. } | Expr::Delegate { .. } => Some(1),
        Expr::Literal { val, .. } => Some(val.chars().count()),
        Expr::Concat(parts) => parts.iter().map(size).try_fold(0usize, |sum, part| sum.checked_add(part?)),
        Expr::Alt(parts) => {
            let mut sizes = parts.iter().map(size);
            let first = sizes.next()??;
            sizes.all(|size| size == Some(first)).then_some(first)
        }
        Expr::Group(body) => size(body),
        Expr::AtomicGroup(body) => size(body),
        Expr::Repeat { child, lo, hi, .. } if lo == hi => size(child)?.checked_mul(*lo),
        _ => None,
    }
}

/// Whether `expr` may match without a character; so says also what is not known to need one.
fn may_be_empty(expr: &Expr) -> bool {
    match expr {
        Expr::Any { .. } | Expr::Delegate { .. } => false,
        Expr::Literal { val, .. } => val.is_empty(),
        Expr::Concat(parts) => parts.iter().all(may_be_empty),
        Expr::Alt(parts) => parts.iter().any(may_be_empty),
        Expr::Group(body) => may_be_empty(body),
        Expr::AtomicGroup(body) => may_be_empty(body),
        Expr::Repeat { child, lo, .. } => *lo == 0 || may_be_empty(child),
        _ => true,
    }
}

// The tree is as deep as the pattern's groups nest, which the parser bounds (`pcre::MAX_DEPTH`).
impl Compiler {
    fn at(&self) -> usize {
        self.program.ops.len()
    }

    fn add(&mut self, op: Op) -> usize {
        self.program.ops.push(op);
        self.at() - 1
    }

    fn reg(&mut self) -> usize {
        self.program.regs += 1;
        self.program.regs - 1
    }

    /// What matches the one character that `text` stands for.
    fn one(&mut self, text: String, casei: bool) -> Result<One, Unsupported> {
        let key = (text, casei);
        if let Some(&one) = self.known.get(&key) {
            return Ok(one);
        }
        let hir = regex_syntax::ParserBuilder::new()
            .case_insensitive(casei)
            .build()
            .parse(&key.0)
            .map_err(|_| Unsupported(format!("{} is not a class", key.0)))?;
        let ranges = match hir.kind() {
            HirKind::Literal(literal) => {
                let mut chars = std::str::from_utf8(&literal.0).unwrap_or("").chars();
                match (chars.next(), chars.next()) {
                    (Some(c), None) => return Ok(self.know(key, One::Char(c))),
                    _ => return Err(Unsupported(format!("{} is not one character", key.0))),
                }
            }
            HirKind::Class(Class::Unicode(class)) => class.ranges().into(),
            HirKind::Class(Class::Bytes(class)) if class.is_ascii() => {
                class.ranges().iter().map(|range| ClassUnicodeRange::new(range.start().into(), range.end().into())).collect()
            }
            _ => return Err(Unsupported(format!("{} is not one character", key.0))),
        };
        self.program.sets.push(ranges);
        let one = One::Set(self.program.sets.len() - 1);
        Ok(self.know(key, one))
    }

    fn know(&mut self, key: (String, bool), one: One) -> One {
        self.known.insert(key, one);
        one
    }

    fn literal(&mut self, c: char, casei: bool) -> Result<One, Unsupported> {
        if !casei || c.is_ascii() && !c.is_ascii_alphabetic() {
            return Ok(One::Char(c));
        }
        self.one(format!("\\x{{{:X}}}", c as u32), true)
    }

    /// What matches `expr`, if that is one character.
    fn single(&mut self, expr: &Expr) -> Result<Option<One>, Unsupported> {
        Ok(Some(match expr {
            Expr::Any { newline: true, .. } => One::Any,
            Expr::Any { crlf, .. } => self.one(if *crlf { r"[^\r\n]" } else { r"[^\n]" }.into(), false)?,
            Expr::Delegate { inner, casei } => self.one(inner.clone(), *casei)?,
            Expr::Literal { val, casei } => {
                let mut chars = val.chars();
                match (chars.next(), chars.next()) {
                    (Some(c), None) => self.literal(c, *casei)?,
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        }))
    }

    /// Recurses as deep as the pattern is nested, which `fancy_regex` limits to 64 when it parses.
    fn expr(&mut self, expr: &Expr) -> Result<(), Unsupported> {
        if let Some(one) = self.single(expr)? {
            self.add(Op::One(one));
            return Ok(());
        }
        match expr {
            Expr::Empty => {}
            Expr::Literal { val, casei } => {
                for c in val.chars() {
                    let one = self.literal(c, *casei)?;
                    self.add(Op::One(one));
                }
            }
            Expr::Assertion(assertion) => {
                if matches!(assertion, Assertion::EndTextIgnoreTrailingNewlines { .. } | Assertion::StartLineOniguruma { .. }) {
                    return Err(Unsupported("this assertion is not supported".into()));
                }
                self.add(Op::Assert(*assertion));
            }
            Expr::Concat(parts) => {
                for part in parts {
                    self.expr(part)?;
                }
            }
            Expr::Alt(parts) => self.either(parts, Self::expr)?,
            Expr::Group(body) => {
                let group = self.program.bodies.len();
                let reg = self.reg();
                self.add(Op::Open { reg });
                let at = self.at();
                self.program.bodies.push(at);
                self.expr(body)?;
                if self.calls {
                    self.add(Op::Return(group));
                }
                self.add(Op::Close { group, reg });
            }
            Expr::LookAround(body, look) => self.look(body, *look)?,
            Expr::Repeat { child, lo, hi, greedy } => self.repeat(child, *lo, *hi, *greedy)?,
            Expr::AtomicGroup(body) => {
                let mark = self.reg();
                self.add(Op::Mark(mark));
                self.expr(body)?;
                self.add(Op::Cut(mark));
            }
            Expr::Backref { group, casei } => {
                self.add(Op::Same { group: *group, casei: *casei });
            }
            Expr::KeepOut => {
                self.add(Op::Begin);
            }
            Expr::ContinueFromPreviousMatchEnd => {
                self.add(Op::AtOrigin);
            }
            Expr::Conditional { condition, true_branch, false_branch } => {
                let Expr::BackrefExistsCondition { group, relative_recursion_level: None } = **condition else {
                    return Err(Unsupported("this condition is not supported".into()));
                };
                let test = self.add(Op::Fail);
                self.expr(true_branch)?;
                let skip = self.add(Op::Fail);
                self.program.ops[test] = Op::IfSet { group, no: self.at() };
                self.expr(false_branch)?;
                self.program.ops[skip] = Op::Jump(self.at());
            }
            Expr::SubroutineCall(group) => {
                self.add(Op::Call(*group));
            }
            Expr::BacktrackingControlVerb(BacktrackingControlVerb::Fail) => {
                self.add(Op::Fail);
            }
            _ => return Err(Unsupported("this pattern is not supported".into())),
        }
        Ok(())
    }

    fn either(&mut self, parts: &[Expr], mut part: impl FnMut(&mut Self, &Expr) -> Result<(), Unsupported>) -> Result<(), Unsupported> {
        let mut ends = Vec::new();
        for (i, own) in parts.iter().enumerate() {
            if i + 1 == parts.len() {
                part(self, own)?;
                break;
            }
            let split = self.add(Op::Fail);
            part(self, own)?;
            ends.push(self.add(Op::Fail));
            self.program.ops[split] = Op::Split(split + 1, self.at());
        }
        for end in ends {
            self.program.ops[end] = Op::Jump(self.at());
        }
        Ok(())
    }

    fn look(&mut self, body: &Expr, look: LookAround) -> Result<(), Unsupported> {
        let behind = matches!(look, LookAround::LookBehind | LookAround::LookBehindNeg);
        let negative = matches!(look, LookAround::LookAheadNeg | LookAround::LookBehindNeg);
        // What looks behind goes back as far as its body is long; of an alternative each part does.
        if let (true, None, Expr::Alt(parts)) = (behind, size(body), body) {
            if !negative {
                return self.either(parts, |compiler, part| compiler.look(part, look));
            }
            for part in parts {
                self.look(part, look)?;
            }
            return Ok(());
        }
        let back = if behind {
            size(body).ok_or_else(|| Unsupported("lookbehind assertion is not fixed length".into()))?
        } else {
            0
        };
        let mark = self.reg();
        self.add(Op::Mark(mark));
        if negative {
            let split = self.add(Op::Fail);
            self.looked_at(body, back)?;
            self.add(Op::Cut(mark));
            self.add(Op::Fail);
            self.program.ops[split] = Op::Split(split + 1, self.at());
        } else {
            let here = self.reg();
            self.add(Op::Here(here));
            self.looked_at(body, back)?;
            self.add(Op::Cut(mark));
            self.add(Op::GoTo(here));
        }
        Ok(())
    }

    fn looked_at(&mut self, body: &Expr, back: usize) -> Result<(), Unsupported> {
        if back > 0 {
            self.add(Op::Back(back));
        }
        self.expr(body)
    }

    fn repeat(&mut self, child: &Expr, lo: usize, hi: usize, greedy: bool) -> Result<(), Unsupported> {
        if hi == 0 {
            // Its groups have numbers all the same.
            let skip = self.add(Op::Fail);
            self.expr(child)?;
            self.program.ops[skip] = Op::Jump(self.at());
            return Ok(());
        }
        let order = |on: usize, out: usize| if greedy { Op::Split(on, out) } else { Op::Split(out, on) };
        if (lo, hi) == (0, 1) {
            let split = self.add(Op::Fail);
            self.expr(child)?;
            self.program.ops[split] = order(split + 1, self.at());
            return Ok(());
        }
        if greedy {
            if let Some(one) = self.single(child)? {
                self.add(Op::Run { one, lo, hi });
                return Ok(());
            }
        }
        let empty = may_be_empty(child);
        if (lo, hi) == (0, usize::MAX) && !empty {
            let split = self.add(Op::Fail);
            self.expr(child)?;
            self.add(Op::Jump(split));
            self.program.ops[split] = order(split + 1, self.at());
            return Ok(());
        }
        let (count, from) = (self.reg(), self.reg());
        self.add(Op::Zero(count));
        let again = self.add(Op::Fail);
        self.expr(child)?;
        self.add(Op::Jump(again));
        self.program.ops[again] = Op::Again { count, from, lo, hi, greedy, end: self.at() };
        Ok(())
    }
}

/// What is searched: text in UTF-8, or bytes that are a character each.
#[derive(Clone, Copy)]
pub(super) struct Text<'a> {
    pub bytes: &'a [u8],
    /// The bytes are UTF-8, which was checked.
    pub unicode: bool,
}

impl Text<'_> {
    /// The character at `at` and the bytes it takes.
    #[inline]
    fn next(self, at: usize) -> Option<(char, usize)> {
        let &first = self.bytes.get(at)?;
        if !self.unicode || first < 0x80 {
            return Some((char::from(first), 1));
        }
        // SAFETY: UTF-8, and `at` is where a character begins.
        let c = unsafe { std::str::from_utf8_unchecked(&self.bytes[at..]) }.chars().next()?;
        Some((c, c.len_utf8()))
    }

    /// The character before `at` and the bytes it takes.
    fn last(self, at: usize) -> Option<(char, usize)> {
        let &last = self.bytes[..at].last()?;
        if !self.unicode || last < 0x80 {
            return Some((char::from(last), 1));
        }
        // SAFETY: as in `next`.
        let c = unsafe { std::str::from_utf8_unchecked(&self.bytes[..at]) }.chars().next_back()?;
        Some((c, c.len_utf8()))
    }

    fn is_boundary(self, at: usize) -> bool {
        !self.unicode || self.bytes.get(at).is_none_or(|byte| byte & 0xC0 != 0x80)
    }

    fn holds(self, assertion: Assertion, at: usize) -> bool {
        let before = || self.last(at).is_some_and(|(c, _)| is_word(c));
        let after = || self.next(at).is_some_and(|(c, _)| is_word(c));
        let last = at.checked_sub(1).map(|i| self.bytes[i]);
        let next = self.bytes.get(at).copied();
        match assertion {
            Assertion::StartText => at == 0,
            Assertion::EndText => next.is_none(),
            Assertion::StartLine { crlf: false } => last.is_none_or(|b| b == b'\n'),
            Assertion::StartLine { crlf: true } => {
                last.is_none_or(|b| b == b'\n' || b == b'\r' && next != Some(b'\n'))
            }
            Assertion::EndLine { crlf: false } => next.is_none_or(|b| b == b'\n'),
            Assertion::EndLine { crlf: true } => {
                next.is_none_or(|b| b == b'\r' || b == b'\n' && last != Some(b'\r'))
            }
            Assertion::LeftWordBoundary => !before() && after(),
            Assertion::RightWordBoundary => before() && !after(),
            Assertion::LeftWordHalfBoundary => !before(),
            Assertion::RightWordHalfBoundary => !after(),
            Assertion::WordBoundary => before() != after(),
            Assertion::NotWordBoundary => before() == after(),
            Assertion::EndTextIgnoreTrailingNewlines { .. } | Assertion::StartLineOniguruma { .. } => {
                unreachable!("not in a program")
            }
        }
    }
}

fn is_word(c: char) -> bool {
    regex_syntax::try_is_word_character(c).unwrap_or(c == '_' || c.is_ascii_alphanumeric())
}

fn same_letter(a: char, b: char) -> bool {
    if a == b || a.is_ascii() && b.is_ascii() {
        return a.eq_ignore_ascii_case(&b);
    }
    let mut class = ClassUnicode::new([ClassUnicodeRange::new(a, a)]);
    class.try_case_fold_simple().is_ok() && class.ranges().iter().any(|range| range.start() <= b && b <= range.end())
}

/// What to undo, or where to go on, when what was tried fails.
enum Entry {
    Choice { pc: usize, at: usize, frames: usize },
    /// An [`Op::Run`] that ended at `at` and may end earlier, down to `least`, past it.
    Run { pc: usize, least: usize, at: usize, frames: usize },
    Group(usize, (usize, usize)),
    Begin(usize),
    Reg(usize, usize),
    Frame(usize),
}

/// A call of a group.
struct Frame {
    group: usize,
    /// Where it was called, in the text and in the program.
    at: usize,
    back: usize,
    regs: Box<[usize]>,
    /// The call it is part of, [`NONE`] if of none.
    outer: usize,
}

const NONE: usize = usize::MAX;

/// Choices given up before a search is: OTP's default `match_limit`.
const LIMIT: usize = 10_000_000;

/// The search gave up.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Limit;

/// The offsets of the groups, 0 is the whole match.
pub(super) type Groups = Vec<Option<(usize, usize)>>;

pub(super) struct Search {
    pc: usize,
    at: usize,
    /// Where this attempt began, and where the match does.
    from: usize,
    begin: usize,
    origin: usize,
    anchored: bool,
    /// A match may not end at `origin`.
    nonempty: bool,
    done: bool,
    groups: Vec<(usize, usize)>,
    regs: Vec<usize>,
    frames: Vec<Frame>,
    frame: usize,
    trail: Vec<Entry>,
    /// Characters the [`Op::Run`] at `pc` has taken, and where it may end at the earliest.
    run: Option<(usize, usize)>,
    failures: usize,
}

impl Search {
    pub(super) fn new(program: &Program, text: Text, origin: usize, anchored: bool, nonempty: bool) -> Self {
        Self {
            pc: 0,
            at: origin,
            from: origin,
            begin: origin,
            origin,
            anchored,
            nonempty,
            done: !text.is_boundary(origin),
            groups: vec![(NONE, NONE); program.bodies.len()],
            regs: vec![0; program.regs],
            frames: Vec::new(),
            frame: NONE,
            trail: Vec::new(),
            run: None,
            failures: 0,
        }
    }

    /// Bytes it holds besides itself.
    pub(super) fn held(&self) -> usize {
        vec_bytes(&self.groups)
            + vec_bytes(&self.regs)
            + vec_bytes(&self.trail)
            + vec_bytes(&self.frames)
            + self.frames.len() * size_of_val(&*self.regs)
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub(super) fn go_on(&mut self, program: &Program, text: Text, steps: &mut usize) -> Option<Result<Option<Groups>, Limit>> {
        while !self.done {
            if *steps == 0 {
                return None;
            }
            *steps -= 1;
            match self.step(program, text, steps) {
                Next::Op => self.pc += 1,
                Next::Same => {}
                Next::At(pc) => self.pc = pc,
                Next::Fail => {
                    self.failures += 1;
                    if self.failures > LIMIT {
                        self.done = true;
                        return Some(Err(Limit));
                    }
                    if !self.back_out(text, steps) && !self.next_attempt(text) {
                        self.done = true;
                    }
                }
                Next::Found => {
                    self.done = true;
                    let mut groups: Groups = self.groups.iter().map(|&(from, to)| (to != NONE).then_some((from, to))).collect();
                    groups[0] = Some((self.begin, self.at));
                    return Some(Ok(Some(groups)));
                }
                Next::Lost => {
                    self.done = true;
                    return Some(Err(Limit));
                }
            }
        }
        Some(Ok(None))
    }

    fn set_reg(&mut self, reg: usize, value: usize) {
        self.trail.push(Entry::Reg(reg, self.regs[reg]));
        self.regs[reg] = value;
    }

    fn choose(&mut self, pc: usize) {
        self.trail.push(Entry::Choice { pc, at: self.at, frames: self.frames.len() });
    }

    /// Undoes what was done since the last choice; false when there is none.
    fn back_out(&mut self, text: Text, steps: &mut usize) -> bool {
        self.run = None;
        while let Some(entry) = self.trail.pop() {
            *steps = steps.saturating_sub(1);
            match entry {
                Entry::Choice { pc, at, frames } => {
                    (self.pc, self.at) = (pc, at);
                    self.frames.truncate(frames);
                    return true;
                }
                Entry::Run { pc, least, at, frames } => {
                    self.frames.truncate(frames);
                    (self.pc, self.at) = (pc, at - text.last(at).map_or(1, |(_, length)| length));
                    if self.at > least {
                        self.trail.push(Entry::Run { pc, least, at: self.at, frames });
                    }
                    return true;
                }
                Entry::Group(group, old) => self.groups[group] = old,
                Entry::Begin(old) => self.begin = old,
                Entry::Reg(reg, old) => self.regs[reg] = old,
                Entry::Frame(old) => self.frame = old,
            }
        }
        false
    }

    /// Tries from the next character on.
    fn next_attempt(&mut self, text: Text) -> bool {
        let Some((_, length)) = text.next(self.from).filter(|_| !self.anchored) else {
            return false;
        };
        self.from += length;
        (self.pc, self.at, self.begin) = (0, self.from, self.from);
        self.frames.clear();
        true
    }

    fn step(&mut self, program: &Program, text: Text, steps: &mut usize) -> Next {
        match program.ops[self.pc] {
            Op::One(one) => match text.next(self.at) {
                Some((c, length)) if program.matches(one, c) => {
                    self.at += length;
                    Next::Op
                }
                _ => Next::Fail,
            },
            Op::Run { one, lo, hi } => {
                let (mut count, mut least) = self.run.take().unwrap_or((0, self.at));
                loop {
                    if count == lo {
                        least = self.at;
                    }
                    if count == hi {
                        break;
                    }
                    match text.next(self.at) {
                        Some((c, length)) if program.matches(one, c) => self.at += length,
                        _ => break,
                    }
                    count += 1;
                    if *steps == 0 {
                        self.run = Some((count, least));
                        return Next::Same;
                    }
                    *steps -= 1;
                }
                if count < lo {
                    return Next::Fail;
                }
                if self.at > least {
                    self.trail.push(Entry::Run { pc: self.pc + 1, least, at: self.at, frames: self.frames.len() });
                }
                Next::Op
            }
            Op::Assert(assertion) => Next::when(text.holds(assertion, self.at)),
            Op::Split(first, second) => {
                self.choose(second);
                Next::At(first)
            }
            Op::Jump(pc) => Next::At(pc),
            Op::Begin => {
                self.trail.push(Entry::Begin(self.begin));
                self.begin = self.at;
                Next::Op
            }
            Op::Open { reg } | Op::Here(reg) => {
                self.set_reg(reg, self.at);
                Next::Op
            }
            Op::Close { group, reg } => {
                self.trail.push(Entry::Group(group, self.groups[group]));
                self.groups[group] = (self.regs[reg], self.at);
                Next::Op
            }
            Op::Zero(reg) => {
                self.set_reg(reg, 0);
                Next::Op
            }
            Op::Again { count, from, lo, hi, greedy, end } => {
                let ran = self.regs[count];
                // An empty iteration would only be followed by more of them.
                if ran == hi || ran >= lo.max(1) && self.regs[from] == self.at {
                    return Next::At(end);
                }
                self.set_reg(count, ran + 1);
                self.set_reg(from, self.at);
                if ran < lo {
                    return Next::Op;
                }
                if greedy {
                    self.choose(end);
                    return Next::Op;
                }
                self.choose(self.pc + 1);
                Next::At(end)
            }
            Op::Mark(reg) => {
                self.set_reg(reg, self.trail.len());
                Next::Op
            }
            Op::Cut(reg) => {
                let mark = self.regs[reg];
                *steps = steps.saturating_sub(self.trail.len() - mark);
                // What was changed has to be undone still when what came before is tried again.
                let mut kept = mark;
                for i in mark..self.trail.len() {
                    if !matches!(self.trail[i], Entry::Choice { .. } | Entry::Run { .. }) {
                        self.trail.swap(kept, i);
                        kept += 1;
                    }
                }
                self.trail.truncate(kept);
                Next::Op
            }
            Op::GoTo(reg) => {
                self.at = self.regs[reg];
                Next::Op
            }
            Op::Back(count) => {
                for _ in 0..count {
                    let Some((_, length)) = text.last(self.at) else {
                        return Next::Fail;
                    };
                    self.at -= length;
                    *steps = steps.saturating_sub(1);
                }
                Next::Op
            }
            Op::Same { group, casei } => {
                let (from, to) = self.groups[group];
                if to == NONE {
                    return Next::Fail;
                }
                *steps = steps.saturating_sub((to - from) / if casei { 1 } else { 16 });
                let (own, end) = (&text.bytes[from..to], self.at + (to - from));
                if text.bytes.get(self.at..end) == Some(own) {
                    self.at = end;
                    return Next::Op;
                }
                // Letters that differ in case only may take a different number of bytes; the
                // engine this one stands for wants as many.
                if !casei || end > text.bytes.len() || !text.is_boundary(end) {
                    return Next::Fail;
                }
                let (mut a, mut b) = (from, self.at);
                while a < to && b < end {
                    let (Some((x, x_length)), Some((y, y_length))) = (text.next(a), text.next(b)) else {
                        return Next::Fail;
                    };
                    if !same_letter(x, y) {
                        return Next::Fail;
                    }
                    (a, b) = (a + x_length, b + y_length);
                }
                if (a, b) != (to, end) {
                    return Next::Fail;
                }
                self.at = end;
                Next::Op
            }
            Op::IfSet { group, no } => {
                if self.groups[group].1 == NONE {
                    return Next::At(no);
                }
                Next::Op
            }
            Op::Call(group) => {
                // A group that calls itself before it takes a character does so for ever.
                let mut outer = self.frame;
                while outer != NONE && self.frames[outer].at == self.at {
                    if self.frames[outer].group == group {
                        return Next::Lost;
                    }
                    outer = self.frames[outer].outer;
                    *steps = steps.saturating_sub(1);
                }
                *steps = steps.saturating_sub(self.regs.len() / 16);
                self.frames.push(Frame {
                    group,
                    at: self.at,
                    back: self.pc + 1,
                    regs: self.regs.as_slice().into(),
                    outer: self.frame,
                });
                self.trail.push(Entry::Frame(self.frame));
                self.frame = self.frames.len() - 1;
                Next::At(program.bodies[group])
            }
            Op::Return(group) => {
                if self.frame == NONE || self.frames[self.frame].group != group {
                    return Next::Op;
                }
                let (back, outer) = (self.frames[self.frame].back, self.frames[self.frame].outer);
                *steps = steps.saturating_sub(self.regs.len() / 4);
                for reg in 0..self.regs.len() {
                    let old = self.frames[self.frame].regs[reg];
                    if old != self.regs[reg] {
                        self.set_reg(reg, old);
                    }
                }
                self.trail.push(Entry::Frame(self.frame));
                self.frame = outer;
                Next::At(back)
            }
            Op::AtOrigin => Next::when(self.at == self.origin),
            Op::Fail => Next::Fail,
            Op::Match => {
                if self.nonempty && self.at == self.origin {
                    return Next::Fail;
                }
                Next::Found
            }
        }
    }
}

enum Next {
    Op,
    /// The op needs more steps.
    Same,
    At(usize),
    Fail,
    Found,
    Lost,
}

impl Next {
    fn when(holds: bool) -> Self {
        if holds { Self::Op } else { Self::Fail }
    }
}
