//! PCRE2 front end for `re`: parses OTP/PCRE2 pattern syntax into a tree ([`Node`]), numbers
//! capture groups the way PCRE2 does (branch reset `(?|...)`, duplicate names `(?J)`/`dupnames`,
//! `no_auto_capture`/`(?n)`), and resolves what depends on options: `.`, `^`, `$`, `\Z`, `\R`, `\N`,
//! `\h`, `\v`, `\w`, `\d`, `\s` (newline convention, `dotall`, `multiline`, `dollar_endonly`, `ucp`,
//! `bsr_*`, `ungreedy`, `extended`) and the case of letters.
//!
//! What is not implemented (`\X`, callouts, `(*THEN)`, `(*MARK)`, recursion conditions, ...) is
//! rejected with a compile error: a pattern either matches like PCRE or does not compile.
//!
//! [`Parser::go_on`] stops wherever it is asked to between two items of the pattern.

use super::chars::{self, Ranges, SharedRanges, LAST, LAST_BYTE};
use crate::scope::{has_place, keep};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Compile-time options that change how the pattern is parsed or emitted.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Options {
    pub caseless: bool,
    pub multiline: bool,
    pub dotall: bool,
    pub extended: bool,
    pub ungreedy: bool,
    pub unicode: bool,
    pub no_auto_capture: bool,
    pub dupnames: bool,
    pub dollar_endonly: bool,
    pub ucp: bool,
    pub newline: Newline,
    pub bsr_anycrlf: bool,
    /// Run-time `notbol`: the subject start is not the start of a line.
    pub notbol: bool,
    /// Run-time `noteol`: the subject end is not the end of a line.
    pub noteol: bool,
}

/// PCRE's newline convention (`{newline, NL}` or a leading `(*CR)`-style verb).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum Newline {
    #[default]
    Lf,
    Cr,
    CrLf,
    AnyCrLf,
    Any,
    Nul,
}

/// A compile error: PCRE2-style message and byte offset in the source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub msg: String,
    pub offset: usize,
}

impl From<crate::term::Refused> for Error {
    fn from(_: crate::term::Refused) -> Self {
        Self { msg: TOO_LARGE.into(), offset: 0 }
    }
}

fn err<T>(msg: &str, offset: usize) -> Result<T, Error> {
    Err(Error {
        msg: msg.to_string(),
        offset,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RepeatKind {
    Greedy,
    Lazy,
    Possessive,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Look {
    Ahead,
    NegAhead,
    Behind,
    NegBehind,
}

/// What holds at a place, or does not.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Zero {
    /// The subject begins, or ends.
    Start,
    End,
    /// The subject ends, or only its last newline is left.
    FinalEnd,
    /// A line begins: after a newline, and where the subject does unless `notbol`.
    LineStart { notbol: bool },
    /// A line ends: before a newline, and where the subject does unless `noteol`.
    LineEnd { noteol: bool },
    Word,
    NotWord,
    /// The search began here.
    Origin,
    /// No newline of two characters begins here.
    NotCrLf,
    /// A search that goes on from place to place tries here: not within a newline.
    Attempt,
}

/// The place of a node among [`Parsed::nodes`].
pub type Id = u32;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cond {
    /// One of the groups has been set.
    Group(Arc<Vec<usize>>),
    /// A look-around assertion.
    Assert(Look, Id),
    /// `(?(DEFINE)...)`.
    Define,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Empty,
    /// One character: this, one of a set, or any.
    Char(u32),
    Set(u32),
    Any,
    Assert(Zero),
    /// `\K`.
    Keep,
    /// `\R`.
    LineBreak,
    Seq(Vec<Id>),
    Alt(Vec<Id>),
    /// Capturing group with its number.
    Capture(usize, Id),
    Atomic(Id),
    Look(Look, Id),
    Repeat {
        body: Id,
        min: u32,
        max: Option<u32>,
        kind: RepeatKind,
    },
    /// The first of the groups that is set.
    Backref { groups: Arc<Vec<usize>>, caseless: bool },
    /// Subroutine call / recursion (`(?R)` is group 0).
    Call(usize),
    Conditional { cond: Cond, yes: Id, no: Id },
    /// Never matches.
    Fail,
}

/// What a node matches.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Extent {
    /// How many characters at least and at most; [`UNLIMITED`] also where that is not known.
    pub min: u32,
    pub max: u32,
    /// Whether there are groups in it.
    pub captures: bool,
}

pub const UNLIMITED: u32 = u32::MAX;

/// The tree and the group numbers.
#[derive(Debug, Default)]
pub struct Parsed {
    pub nodes: Vec<Node>,
    pub extents: Vec<Extent>,
    pub sets: Vec<SharedRanges>,
    pub root: Id,
    /// Highest group number.
    pub groups: usize,
    /// `(name, number)` in definition order (duplicates allowed with `dupnames`).
    pub names: Vec<(String, usize)>,
    /// The body of each group, of the first where some share the number.
    pub bodies: Vec<Option<Id>>,
    pub opts: Options,
    /// A search has to backtrack: there is look-around, a back reference or the like.
    pub backtracks: bool,
    /// Groups are called.
    pub calls: bool,
    /// There are conditions, or back references.
    pub refers: bool,
    /// A newline character is written in it.
    pub newline: bool,
    /// Characters that [`Zero::Word`] tells from others.
    pub word: Option<u32>,
}

// ------------------------------------------------------------------------------------------
// Parser
// ------------------------------------------------------------------------------------------

/// Maximum group nesting depth (PCRE2's default `parens_nest_limit` is 250).
const MAX_DEPTH: usize = 250;

/// Longest source.
pub const MAX_SOURCE: usize = 1 << 18;
/// Ranges the sets of a pattern may have: a few letters can stand for many.
const MAX_RANGES: usize = 1 << 17;
pub const TOO_LARGE: &str = "regular expression is too large";

#[derive(Clone, Copy)]
struct Scope {
    caseless: bool,
    multiline: bool,
    dotall: bool,
    extended: bool,
    extended_more: bool,
    ungreedy: bool,
    no_auto_capture: bool,
    dupnames: bool,
}

/// A group that is open, or the whole pattern.
struct Level {
    kind: Opened,
    start: usize,
    /// The options that hold again after it.
    saved: Scope,
    alternatives: Vec<Id>,
    items: Vec<Id>,
}

enum Opened {
    Plain,
    Capture(usize),
    /// `(?|`: where the numbers of each alternative begin, and the highest after them so far.
    Reset { base: usize, high: usize },
    Atomic,
    Look(Look),
    /// The assertion of a condition.
    Condition(Look),
    Branches(Cond),
}

/// Groups by name or number, looked up when all are known.
enum Target {
    Num(usize),
    Name(String),
}

pub struct Parser {
    src: Vec<u32>,
    /// Byte offset in the original source of each code point (for error offsets).
    offsets: Vec<usize>,
    pos: usize,
    opts: Options,
    scope: Scope,
    next_group: usize,
    max_group: usize,
    /// The groups of each name, in the order of `parsed.names`.
    named: HashMap<String, Arc<Vec<usize>>>,
    levels: Vec<Level>,
    /// Within `\Q...\E`.
    quoted: bool,
    /// Relative references forward, and where they are.
    pending_forward: Vec<(usize, usize)>,
    /// The nodes that refer to groups.
    references: Vec<(Id, Target)>,
    parsed: Parsed,
    /// Sets that were made before.
    known_sets: HashMap<SharedRanges, u32>,
    /// What escapes and class names stand for.
    known: HashMap<String, SharedRanges>,
    /// Those that are a set of their own, by where they are.
    numbered: HashMap<usize, Id>,
    /// Ranges there are, and that were looked at.
    ranges: usize,
    work: usize,
}

/// What an escape is in a class and outside: one character, or some.
enum Escaped {
    Char(u32),
    Chars(SharedRanges),
}

fn starts(src: &[u32], pos: usize, lit: &str) -> bool {
    (pos..)
        .zip(lit.chars())
        .all(|(i, c)| src.get(i) == Some(&(c as u32)))
}

fn is_word(c: u32) -> bool {
    char::from_u32(c).is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_digit(c: u32) -> bool {
    char::from_u32(c).is_some_and(|c| c.is_ascii_digit())
}

fn is_pcre_space(c: u32) -> bool {
    matches!(
        c,
        0x09..=0x0d | 0x20 | 0x85 | 0x200e | 0x200f | 0x2028 | 0x2029
    )
}

/// Whether there is room for what is made of `ranges` ranges until they are one set: with their other cases,
/// and a few times over.
fn room_to_join(ranges: usize) -> Result<(), Error> {
    if ranges > crate::scope::WIDE && !crate::scope::has_room_for::<[(u32, u32); 8]>(ranges) {
        return err(TOO_LARGE, 0);
    }
    Ok(())
}

/// The characters that newlines are made of.
fn newline_chars(nl: Newline) -> &'static [(u32, u32)] {
    match nl {
        Newline::Lf => &[(0x0A, 0x0A)],
        Newline::Cr => &[(0x0D, 0x0D)],
        Newline::Nul => &[(0, 0)],
        Newline::CrLf | Newline::AnyCrLf => &[(0x0A, 0x0A), (0x0D, 0x0D)],
        Newline::Any => chars::VERTICAL,
    }
}

impl Options {
    pub fn newlines(&self) -> &'static [(u32, u32)] {
        newline_chars(self.newline)
    }

    /// The last character of the subject's alphabet.
    pub fn last(&self) -> u32 {
        if self.unicode { LAST } else { LAST_BYTE }
    }
}

impl Parser {
    /// Of `src`, UTF-8 with `unicode`, else latin-1 bytes.
    pub fn new(src: &[u8], mut opts: Options) -> Result<Self, Error> {
        if src.len() > MAX_SOURCE {
            return err(TOO_LARGE, MAX_SOURCE);
        }
        let (mut cps, mut offsets) = decode(src, opts.unicode)?;
        // Leading option-setting verbs: (*UTF), (*CR), (*LIMIT_MATCH=n), ...
        let mut pos = 0;
        while starts(&cps, pos, "(*") {
            // The longest has a number of ten digits.
            let Some(len) = cps[pos..].iter().take(40).position(|&c| c == ')' as u32) else {
                break;
            };
            let name: String = cps[pos + 2..pos + len].iter().filter_map(|&c| char::from_u32(c)).collect();
            match name.as_str() {
                "UTF" | "UTF8" => {
                    if !opts.unicode {
                        // All before are ASCII.
                        opts.unicode = true;
                        (cps, offsets) = decode(src, true)?;
                    }
                }
                "UCP" => opts.ucp = true,
                "CR" => opts.newline = Newline::Cr,
                "LF" => opts.newline = Newline::Lf,
                "CRLF" => opts.newline = Newline::CrLf,
                "ANYCRLF" => opts.newline = Newline::AnyCrLf,
                "ANY" => opts.newline = Newline::Any,
                "NUL" => opts.newline = Newline::Nul,
                "BSR_ANYCRLF" => opts.bsr_anycrlf = true,
                "BSR_UNICODE" => opts.bsr_anycrlf = false,
                "NO_START_OPT" | "NO_AUTO_POSSESS" | "NO_DOTSTAR_ANCHOR" | "NO_JIT" | "NOTEMPTY" | "NOTEMPTY_ATSTART" => {}
                n if ["LIMIT_MATCH=", "LIMIT_RECURSION=", "LIMIT_DEPTH=", "LIMIT_HEAP="].iter().any(|limit| n.starts_with(limit)) => {}
                _ => break,
            }
            pos += len + 1;
        }
        let scope = Scope {
            caseless: opts.caseless,
            multiline: opts.multiline,
            dotall: opts.dotall,
            extended: opts.extended,
            extended_more: false,
            ungreedy: opts.ungreedy,
            no_auto_capture: opts.no_auto_capture,
            dupnames: opts.dupnames,
        };
        Ok(Self {
            src: cps,
            offsets,
            pos,
            opts,
            scope,
            next_group: 1,
            max_group: 0,
            named: HashMap::new(),
            levels: vec![Level { kind: Opened::Plain, start: pos, saved: scope, alternatives: Vec::new(), items: Vec::new() }],
            quoted: false,
            pending_forward: Vec::new(),
            references: Vec::new(),
            parsed: Parsed { opts, ..Parsed::default() },
            known_sets: HashMap::new(),
            known: HashMap::new(),
            numbered: HashMap::new(),
            ranges: 0,
            work: 0,
        })
    }

    /// Goes on for `steps`, which it counts down; `None` when they are not enough.
    pub fn go_on(&mut self, steps: &mut usize) -> Option<Result<Parsed, Error>> {
        loop {
            if *steps == 0 {
                return None;
            }
            let (before, work) = (self.pos, self.work);
            let done = self.step();
            *steps = steps.saturating_sub(1 + (self.pos - before) + (self.work - work));
            match done {
                Ok(false) => {}
                Ok(true) => return Some(self.finish()),
                Err(e) => return Some(Err(e)),
            }
        }
    }

    fn finish(&mut self) -> Result<Parsed, Error> {
        if let Some(&(_, at)) = self.pending_forward.iter().find(|(num, _)| *num > self.max_group) {
            return err("reference to non-existent subpattern", at);
        }
        let missing = || err("reference to non-existent subpattern", 0);
        for (id, target) in core::mem::take(&mut self.references) {
            let found = match target {
                Target::Num(n) if n <= self.max_group => Arc::new(vec![n]),
                Target::Num(_) => return missing(),
                Target::Name(name) => match self.named.get(&name) {
                    Some(groups) => groups.clone(),
                    None => return missing(),
                },
            };
            match &mut self.parsed.nodes[id as usize] {
                Node::Call(group) => *group = found[0],
                Node::Backref { groups, .. } | Node::Conditional { cond: Cond::Group(groups), .. } => *groups = found,
                _ => unreachable!("refers to no group"),
            }
        }
        let mut parsed = core::mem::take(&mut self.parsed);
        parsed.groups = self.max_group;
        Ok(parsed)
    }

    fn off(&self, i: usize) -> usize {
        self.offsets
            .get(i)
            .copied()
            .unwrap_or_else(|| self.offsets.last().map_or(0, |o| o + 1))
    }
    fn peek(&self) -> Option<u32> {
        self.src.get(self.pos).copied()
    }
    fn at(&self, i: usize) -> Option<u32> {
        self.src.get(i).copied()
    }
    fn is(&self, c: char) -> bool {
        self.peek() == Some(c as u32)
    }
    fn starts(&self, lit: &str) -> bool {
        starts(&self.src, self.pos, lit)
    }
    fn eat(&mut self, lit: &str) -> bool {
        let there = self.starts(lit);
        if there {
            self.pos += lit.chars().count();
        }
        there
    }

    // ---- nodes ----

    fn extent(&self, id: Id) -> Extent {
        self.parsed.extents[id as usize]
    }

    fn add(&mut self, node: Node) -> Id {
        let exactly = |n| Extent { min: n, max: n, captures: false };
        let any = Extent { min: 0, max: UNLIMITED, captures: false };
        let extent = match &node {
            Node::Empty | Node::Assert(_) | Node::Keep | Node::Fail => exactly(0),
            Node::Char(_) | Node::Set(_) | Node::Any => exactly(1),
            Node::LineBreak => Extent { max: 2, ..exactly(1) },
            Node::Seq(items) => items.iter().fold(exactly(0), |sum, &id| {
                let own = self.extent(id);
                Extent { min: sum.min.saturating_add(own.min), max: sum.max.saturating_add(own.max), captures: sum.captures | own.captures }
            }),
            Node::Alt(items) => self.either(items),
            &Node::Capture(_, body) => Extent { captures: true, ..self.extent(body) },
            &Node::Atomic(body) => self.extent(body),
            &Node::Look(_, body) => Extent { captures: self.extent(body).captures, ..exactly(0) },
            &Node::Repeat { body, min, max, .. } => {
                let own = self.extent(body);
                let most = max.map_or(UNLIMITED, |max| own.max.saturating_mul(max));
                Extent { min: own.min.saturating_mul(min), max: most, captures: own.captures }
            }
            Node::Backref { .. } | Node::Call(_) => any,
            &Node::Conditional { ref cond, yes, no } => {
                let mut own = self.either(&[yes, no]);
                match cond {
                    // Its groups are there to be called.
                    Cond::Define => own = Extent { captures: own.captures, ..exactly(0) },
                    &Cond::Assert(_, body) => own.captures |= self.extent(body).captures,
                    Cond::Group(_) => {}
                }
                own
            }
        };
        self.parsed.backtracks |= matches!(
            node,
            Node::Keep | Node::LineBreak | Node::Atomic(_) | Node::Look(..) | Node::Backref { .. } | Node::Call(_)
                | Node::Conditional { .. } | Node::Repeat { kind: RepeatKind::Possessive, .. }
                | Node::Assert(Zero::Origin | Zero::NotCrLf)
        ) || self.opts.newline == Newline::CrLf && matches!(node, Node::Assert(Zero::LineStart { .. } | Zero::LineEnd { .. }));
        self.parsed.calls |= matches!(node, Node::Call(_));
        if let Node::Capture(group, body) = node {
            while self.parsed.bodies.len() <= group {
                keep(&mut self.parsed.bodies, None);
            }
            self.parsed.bodies[group].get_or_insert(body);
        }
        self.parsed.refers |= matches!(node, Node::Conditional { .. } | Node::Backref { .. });
        keep(&mut self.parsed.nodes, node);
        keep(&mut self.parsed.extents, extent);
        self.parsed.nodes.len() as Id - 1
    }

    fn either(&self, items: &[Id]) -> Extent {
        let mut own = Extent { min: UNLIMITED, max: 0, captures: false };
        for &id in items {
            let item = self.extent(id);
            own = Extent { min: own.min.min(item.min), max: own.max.max(item.max), captures: own.captures | item.captures };
        }
        own
    }

    fn refer(&mut self, node: Node, target: Target) -> Id {
        let id = self.add(node);
        keep(&mut self.references, (id, target));
        id
    }

    /// One of `ranges`, which are tidy.
    fn set(&mut self, ranges: Ranges) -> Result<Id, Error> {
        match *ranges {
            [] => return Ok(self.add(Node::Fail)),
            [(a, b)] if a == b => return Ok(self.add(Node::Char(a))),
            [(0, b)] if b >= self.opts.last() => return Ok(self.add(Node::Any)),
            _ => {}
        }
        let set = self.set_number(ranges)?;
        Ok(self.add(Node::Set(set)))
    }

    fn set_number(&mut self, ranges: Ranges) -> Result<u32, Error> {
        self.work += ranges.len();
        let ranges: Arc<[_]> = ranges.into();
        if let Some(&set) = self.known_sets.get(&ranges) {
            return Ok(set);
        }
        self.count(ranges.len())?;
        let set = self.parsed.sets.len() as u32;
        keep(&mut self.parsed.sets, Arc::clone(&ranges));
        if has_place(&self.known_sets) {
            self.known_sets.insert(ranges, set);
        }
        Ok(set)
    }

    /// The node of a set that has a name, looked at once.
    fn whole(&mut self, ranges: &SharedRanges) -> Result<Id, Error> {
        if let Some(&id) = self.numbered.get(&ranges.as_ptr().addr()) {
            return Ok(self.add(self.parsed.nodes[id as usize].clone()));
        }
        let id = self.set(ranges.to_vec())?;
        self.numbered.insert(ranges.as_ptr().addr(), id);
        Ok(id)
    }

    fn count(&mut self, ranges: usize) -> Result<(), Error> {
        self.work += ranges;
        self.ranges += ranges;
        if self.ranges > MAX_RANGES {
            return err(TOO_LARGE, 0);
        }
        Ok(())
    }

    /// What `make` makes, once for each `name`.
    fn named_set(&mut self, name: String, make: impl FnOnce() -> Option<Ranges>) -> Result<Option<SharedRanges>, Error> {
        if let Some(ranges) = self.known.get(&name) {
            return Ok(Some(Arc::clone(ranges)));
        }
        let Some(ranges) = make() else {
            return Ok(None);
        };
        self.count(ranges.len())?;
        let ranges: Arc<[_]> = chars::common(&ranges, &[(0, self.opts.last())]).into();
        self.known.insert(name, Arc::clone(&ranges));
        Ok(Some(ranges))
    }

    fn char(&mut self, c: u32) -> Result<Id, Error> {
        self.parsed.newline |= c == 0x0A || c == 0x0D;
        if self.scope.caseless {
            // Looks for it in the tables.
            self.work += 8;
            let mut ranges = vec![(c, c)];
            chars::fold(&mut ranges, self.unicode_case());
            return self.set(chars::common(&ranges, &[(0, self.opts.last())]));
        }
        Ok(self.add(Node::Char(c)))
    }

    /// Whether letters other than those of ASCII have cases.
    fn unicode_case(&self) -> bool {
        self.opts.unicode || self.opts.ucp
    }

    /// Those that come after another.
    fn sequence(&mut self, mut items: Vec<Id>) -> Id {
        match items.len() {
            0 => self.add(Node::Empty),
            1 => items.pop().expect("one"),
            _ => self.add(Node::Seq(items)),
        }
    }

    /// One or the other.
    fn alternation(&mut self, mut items: Vec<Id>) -> Result<Id, Error> {
        if items.len() == 1 {
            return Ok(items.pop().expect("one"));
        }
        // One character each: it does not matter which is tried first.
        let single = |id: &Id| matches!(self.parsed.nodes[*id as usize], Node::Char(_) | Node::Set(_));
        if items.iter().all(single) {
            let mut ranges = Ranges::new();
            for &id in &items {
                match self.parsed.nodes[id as usize] {
                    Node::Char(c) => keep(&mut ranges, (c, c)),
                    Node::Set(set) => self.parsed.sets[set as usize].iter().for_each(|&range| keep(&mut ranges, range)),
                    _ => unreachable!("one character"),
                }
                if ranges.len() > MAX_RANGES {
                    return err(TOO_LARGE, 0);
                }
            }
            self.work += ranges.len();
            room_to_join(ranges.len())?;
            chars::tidy(&mut ranges);
            return self.set(ranges);
        }
        Ok(self.add(Node::Alt(items)))
    }

    // ---- groups ----

    /// Reads an item, or opens or closes a group; whether that was the end.
    fn step(&mut self) -> Result<bool, Error> {
        if self.quoted {
            self.quoted_char()?;
            return Ok(false);
        }
        self.skip_trivia()?;
        match self.peek() {
            Some(c) if c == '|' as u32 => {
                self.pos += 1;
                self.next_alternative()?;
            }
            None => return self.close(),
            Some(c) if c == ')' as u32 => return self.close(),
            Some(_) => {
                if let Some(atom) = self.atom()? {
                    let item = self.quantifier(atom)?;
                    self.push(item);
                }
            }
        }
        Ok(false)
    }

    fn quoted_char(&mut self) -> Result<(), Error> {
        let Some(c) = self.peek() else {
            self.quoted = false;
            return Ok(());
        };
        self.pos += 1;
        let mut item = self.char(c)?;
        if self.eat("\\E") {
            self.quoted = false;
            item = self.quantifier(item)?;
        }
        self.push(item);
        Ok(())
    }

    fn level(&mut self) -> &mut Level {
        self.levels.last_mut().expect("the whole pattern")
    }

    fn push(&mut self, item: Id) {
        match &mut self.parsed.nodes[item as usize] {
            Node::Empty => {}
            Node::Seq(own) => {
                let mut own = core::mem::take(own);
                let items = &mut self.level().items;
                if items.is_empty() {
                    *items = own;
                } else {
                    own.drain(..).for_each(|id| keep(items, id));
                }
            }
            _ => keep(&mut self.level().items, item),
        }
    }

    /// Opens a group; `scope` are the options within it.
    fn open(&mut self, kind: Opened, start: usize, scope: Scope) -> Result<Option<Id>, Error> {
        if self.levels.len() > MAX_DEPTH {
            return err("parentheses are too deeply nested (stack check)", self.off(self.pos));
        }
        self.levels.push(Level { kind, start, saved: self.scope, alternatives: Vec::new(), items: Vec::new() });
        self.scope = scope;
        Ok(None)
    }

    /// Ends the alternative that is being read.
    fn end_alternative(&mut self) {
        let items = core::mem::take(&mut self.level().items);
        let whole = self.sequence(items);
        keep(&mut self.level().alternatives, whole);
    }

    fn next_alternative(&mut self) -> Result<(), Error> {
        self.end_alternative();
        let (next, pos) = (self.next_group, self.pos);
        let level = self.level();
        match &mut level.kind {
            Opened::Reset { base, high } => {
                *high = next.max(*high);
                self.next_group = *base;
            }
            Opened::Branches(Cond::Define) => {
                let start = level.start;
                return err("DEFINE subpattern contains more than one branch", self.off(start));
            }
            Opened::Branches(_) if level.alternatives.len() == 2 => {
                return err("conditional subpattern contains more than two branches", self.off(pos - 1));
            }
            _ => {}
        }
        Ok(())
    }

    /// Closes the group that is open; whether that was the whole pattern.
    fn close(&mut self) -> Result<bool, Error> {
        let whole = self.levels.len() == 1;
        if whole && self.pos < self.src.len() {
            return err("unmatched closing parenthesis", self.off(self.pos));
        }
        if !whole && !self.eat(")") {
            return err("missing closing parenthesis", self.off(self.src.len()));
        }
        self.end_alternative();
        let Level { kind, start, saved, mut alternatives, .. } = self.levels.pop().expect("the whole pattern");
        if whole {
            self.parsed.root = self.alternation(alternatives)?;
            return Ok(true);
        }
        self.scope = saved;
        let node = match kind {
            Opened::Branches(cond) => {
                let no = if alternatives.len() == 2 { alternatives.pop().expect("two") } else { self.add(Node::Empty) };
                let yes = alternatives.pop().expect("one");
                match cond {
                    Cond::Group(_) => {
                        let id = self.add(Node::Conditional { cond, yes, no });
                        let (condition, _) = self.references.iter_mut().rfind(|(id, _)| *id == Id::MAX).expect("what the condition refers to");
                        *condition = id;
                        id
                    }
                    cond => self.add(Node::Conditional { cond, yes, no }),
                }
            }
            kind => {
                let body = self.alternation(alternatives)?;
                match kind {
                    Opened::Capture(num) => self.add(Node::Capture(num, body)),
                    Opened::Atomic => self.add(Node::Atomic(body)),
                    Opened::Look(look) => self.add(Node::Look(look, body)),
                    Opened::Condition(look) => {
                        self.open(Opened::Branches(Cond::Assert(look, body)), start, self.scope)?;
                        return Ok(false);
                    }
                    Opened::Reset { high, .. } => {
                        self.next_group = self.next_group.max(high);
                        body
                    }
                    Opened::Plain | Opened::Branches(_) => body,
                }
            }
        };
        let item = self.quantifier(node)?;
        self.push(item);
        Ok(false)
    }

    /// Skips whitespace and `#` comments in extended mode, `(?#...)` comments, and quotes with nothing in them.
    fn skip_trivia(&mut self) -> Result<(), Error> {
        loop {
            if self.eat("\\E") || self.eat("\\Q\\E") {
                continue;
            }
            if self.scope.extended {
                while let Some(c) = self.peek() {
                    if is_pcre_space(c) {
                        self.pos += 1;
                    } else if c == '#' as u32 {
                        while let Some(c) = self.peek() {
                            self.pos += 1;
                            if self.is_newline_char(c) {
                                break;
                            }
                        }
                    } else {
                        break;
                    }
                }
            }
            if self.starts("(?#") {
                let start = self.pos;
                match self.src[self.pos..].iter().position(|&c| c == ')' as u32) {
                    Some(len) => self.pos += len + 1,
                    None => return err("missing ) at end of (?# comment", self.off(start)),
                }
                continue;
            }
            return Ok(());
        }
    }

    fn is_newline_char(&self, c: u32) -> bool {
        match self.opts.newline {
            Newline::Lf => c == 0x0a,
            Newline::Cr => c == 0x0d,
            Newline::CrLf | Newline::AnyCrLf => c == 0x0a || c == 0x0d,
            Newline::Any => matches!(c, 0x0a..=0x0d | 0x85 | 0x2028 | 0x2029),
            Newline::Nul => c == 0,
        }
    }

    fn quantifier(&mut self, atom: Id) -> Result<Id, Error> {
        self.skip_trivia()?;
        let at = self.pos;
        let (min, max) = match self.peek() {
            Some(c) if c == '*' as u32 => {
                self.pos += 1;
                (0, None)
            }
            Some(c) if c == '+' as u32 => {
                self.pos += 1;
                (1, None)
            }
            Some(c) if c == '?' as u32 => {
                self.pos += 1;
                (0, Some(1))
            }
            Some(c) if c == '{' as u32 => match self.braces(at) {
                Some((min, max, len)) => {
                    self.pos += len;
                    (min, max)
                }
                None => return Ok(atom),
            },
            _ => return Ok(atom),
        };
        if let Some(max) = max {
            if min > max {
                return err("numbers out of order in {} quantifier", self.off(at));
            }
        }
        if min > 65535 || max.is_some_and(|m| m > 65535) {
            return err("number too big in {} quantifier", self.off(at));
        }
        let mut kind = if self.scope.ungreedy { RepeatKind::Lazy } else { RepeatKind::Greedy };
        if self.is('?') {
            self.pos += 1;
            kind = if self.scope.ungreedy { RepeatKind::Greedy } else { RepeatKind::Lazy };
        } else if self.is('+') {
            self.pos += 1;
            kind = RepeatKind::Possessive;
        }
        // A quantifier cannot itself be quantified (`a**`).
        self.skip_trivia()?;
        let again = match self.peek() {
            Some(c) if c == '*' as u32 || c == '+' as u32 || c == '?' as u32 => true,
            Some(c) if c == '{' as u32 => self.braces(self.pos).is_some(),
            _ => false,
        };
        if again {
            return err("quantifier does not follow a repeatable item", self.off(self.pos));
        }
        if (min, max) == (1, Some(1)) {
            return Ok(if kind == RepeatKind::Possessive { self.add(Node::Atomic(atom)) } else { atom });
        }
        Ok(self.add(Node::Repeat { body: atom, min, max, kind }))
    }

    /// `{n}`, `{n,}`, `{n,m}` (and PCRE2 10.43's `{,m}`) at `at`; `None` if not a quantifier
    /// (then `{` is a literal).
    fn braces(&self, at: usize) -> Option<(u32, Option<u32>, usize)> {
        let mut i = at + 1;
        let num = |i: &mut usize| -> Option<u32> {
            let s = *i;
            let mut v: u64 = 0;
            while let Some(d) = self.at(*i).and_then(|c| char::from_u32(c)?.to_digit(10)) {
                v = (v * 10 + u64::from(d)).min(u64::from(u32::MAX));
                *i += 1;
            }
            (*i > s).then_some(v as u32)
        };
        let min = num(&mut i);
        if self.at(i) == Some('}' as u32) {
            return min.map(|m| (m, Some(m), i + 1 - at));
        }
        if self.at(i) != Some(',' as u32) {
            return None;
        }
        i += 1;
        let max = num(&mut i);
        if self.at(i) != Some('}' as u32) || (min.is_none() && max.is_none()) {
            return None;
        }
        Some((min.unwrap_or(0), max, i + 1 - at))
    }

    /// Reads what a quantifier can follow; `None` where a group opens, or options change.
    fn atom(&mut self) -> Result<Option<Id>, Error> {
        let start = self.pos;
        let c = self.peek().expect("a character");
        self.pos += 1;
        let ch = char::from_u32(c).unwrap_or('\u{fffd}');
        Ok(Some(match ch {
            '(' => return self.group(start),
            '\\' => return self.escape(start),
            '[' => self.class(start)?,
            '.' if self.scope.dotall => self.add(Node::Any),
            '.' => self.not_newline()?,
            '^' => self.add(match (self.scope.multiline, self.opts.notbol) {
                (true, notbol) => Node::Assert(Zero::LineStart { notbol }),
                (_, true) => Node::Fail,
                _ => Node::Assert(Zero::Start),
            }),
            '$' => self.add(match (self.scope.multiline, self.opts.noteol) {
                (true, noteol) => Node::Assert(Zero::LineEnd { noteol }),
                (_, true) => Node::Fail,
                _ if self.opts.dollar_endonly => Node::Assert(Zero::End),
                _ => Node::Assert(Zero::FinalEnd),
            }),
            '*' | '+' | '?' => {
                return err("quantifier does not follow a repeatable item", self.off(start))
            }
            '{' if self.braces(start).is_some() => {
                return err("quantifier does not follow a repeatable item", self.off(start))
            }
            _ => self.char(c)?,
        }))
    }

    fn not_newline(&mut self) -> Result<Id, Error> {
        if self.opts.newline == Newline::CrLf {
            let here = self.add(Node::Assert(Zero::NotCrLf));
            let one = self.add(Node::Any);
            return Ok(self.add(Node::Seq(vec![here, one])));
        }
        self.set(chars::others(self.opts.newlines(), self.opts.last()))
    }

    fn new_group(&mut self, name: Option<String>, at: usize) -> Result<usize, Error> {
        let num = self.next_group;
        if num > 65535 {
            return err("too many capturing groups (maximum 65535)", self.off(at));
        }
        self.next_group += 1;
        self.max_group = self.max_group.max(num);
        if let Some(name) = name {
            if name.len() > 32 {
                return err(
                    "subpattern name is too long (maximum 32 code units)",
                    self.off(at),
                );
            }
            let dupnames = self.scope.dupnames;
            if !has_place(&self.named) {
                return err(TOO_LARGE, 0);
            }
            let groups = self.named.entry(name.clone()).or_default();
            if !dupnames && !groups.is_empty() && !groups.contains(&num) {
                return err(
                    "two named subpatterns have the same name (PCRE2_DUPNAMES not set)",
                    self.off(at),
                );
            }
            if groups.last() != Some(&num) {
                keep(Arc::make_mut(groups), num);
                keep(&mut self.parsed.names, (name, num));
            }
        }
        Ok(num)
    }

    fn name(&mut self, close: char) -> Result<String, Error> {
        let start = self.pos;
        let mut s = String::new();
        while let Some(c) = self.peek() {
            if c == close as u32 {
                break;
            }
            if !is_word(c)
                && !(self.opts.unicode && char::from_u32(c).is_some_and(char::is_alphanumeric))
            {
                return err(
                    "syntax error in subpattern name (missing terminator?)",
                    self.off(self.pos),
                );
            }
            s.push(char::from_u32(c).unwrap_or('_'));
            self.pos += 1;
        }
        if !self.is(close) {
            return err(
                "syntax error in subpattern name (missing terminator?)",
                self.off(self.pos),
            );
        }
        self.pos += 1;
        if s.is_empty() {
            return err("subpattern name expected", self.off(start));
        }
        if s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
            return err(
                "subpattern name must start with a non-digit",
                self.off(start),
            );
        }
        Ok(s)
    }

    fn group(&mut self, start: usize) -> Result<Option<Id>, Error> {
        // PCRE2 alpha syntax for assertions and atomic groups.
        if self.is('*') {
            return self.star_group(start);
        }
        if !self.is('?') {
            let kind = if self.scope.no_auto_capture { Opened::Plain } else { Opened::Capture(self.new_group(None, start)?) };
            return self.open(kind, start, self.scope);
        }
        self.pos += 1; // '?'
        let Some(c) = self.peek() else {
            return err("missing closing parenthesis", self.off(start));
        };
        let ch = char::from_u32(c).unwrap_or('\0');
        let kind = match ch {
            ':' => Opened::Plain,
            '|' => Opened::Reset { base: self.next_group, high: self.next_group },
            '>' => Opened::Atomic,
            '=' => Opened::Look(Look::Ahead),
            '!' => Opened::Look(Look::NegAhead),
            '<' if self.starts("<=") => {
                self.pos += 1;
                Opened::Look(Look::Behind)
            }
            '<' if self.starts("<!") => {
                self.pos += 1;
                Opened::Look(Look::NegBehind)
            }
            '<' | '\'' => {
                self.pos += 1;
                let name = self.name(if ch == '<' { '>' } else { '\'' })?;
                return self.named_capture(name, start);
            }
            'P' => {
                self.pos += 1;
                return if self.eat("<") {
                    let name = self.name('>')?;
                    self.named_capture(name, start)
                } else if self.eat("=") {
                    let name = self.name(')')?;
                    Ok(Some(self.backref(Target::Name(name))))
                } else if self.eat(">") {
                    let name = self.name(')')?;
                    Ok(Some(self.refer(Node::Call(0), Target::Name(name))))
                } else {
                    err("unrecognized character after (?P", self.off(self.pos))
                };
            }
            '&' => {
                self.pos += 1;
                let name = self.name(')')?;
                return Ok(Some(self.refer(Node::Call(0), Target::Name(name))));
            }
            'R' if self.at(self.pos + 1) == Some(')' as u32) => {
                self.pos += 2;
                return Ok(Some(self.add(Node::Call(0))));
            }
            '0'..='9' | '+' | '-' if self.is_numeric_call() => {
                let at = self.pos;
                let n = self.relative_number(at)?;
                self.pos += 1;
                return Ok(Some(self.refer(Node::Call(0), Target::Num(n))));
            }
            '(' => {
                self.pos += 1;
                return self.conditional(start);
            }
            'C' => {
                return err(
                    "callouts are not supported by this regular expression engine",
                    self.off(start),
                )
            }
            _ => return self.option_group(start),
        };
        self.pos += 1;
        self.open(kind, start, self.scope)
    }

    fn backref(&mut self, target: Target) -> Id {
        let caseless = self.scope.caseless;
        self.refer(Node::Backref { groups: Arc::default(), caseless }, target)
    }

    fn is_numeric_call(&self) -> bool {
        let mut i = self.pos;
        if matches!(self.at(i), Some(c) if c == '+' as u32 || c == '-' as u32) {
            i += 1;
        }
        let s = i;
        while self
            .at(i)
            .is_some_and(|c| (('0' as u32)..=('9' as u32)).contains(&c))
        {
            i += 1;
        }
        i > s && self.at(i) == Some(')' as u32)
    }

    /// `N`, `+N` or `-N` at the cursor, resolved to an absolute group number.
    fn relative_number(&mut self, at: usize) -> Result<usize, Error> {
        let sign = match self.peek() {
            Some(c) if c == '+' as u32 => {
                self.pos += 1;
                1
            }
            Some(c) if c == '-' as u32 => {
                self.pos += 1;
                -1
            }
            _ => 0,
        };
        let s = self.pos;
        let mut v: usize = 0;
        while let Some(d) = self.peek().and_then(|c| char::from_u32(c)?.to_digit(10)) {
            v = v.saturating_mul(10).saturating_add(d as usize);
            self.pos += 1;
        }
        if self.pos == s {
            return err("a numbered reference must not be zero", self.off(at));
        }
        match sign {
            0 => Ok(v),
            1 => {
                if v == 0 {
                    return err("a numbered reference must not be zero", self.off(at));
                }
                let n = self.next_group.saturating_add(v - 1);
                let at = self.off(at);
                keep(&mut self.pending_forward, (n, at));
                Ok(n)
            }
            _ => {
                if v == 0 || v >= self.next_group {
                    return err("reference to non-existent subpattern", self.off(at));
                }
                Ok(self.next_group - v)
            }
        }
    }

    fn named_capture(&mut self, name: String, start: usize) -> Result<Option<Id>, Error> {
        let num = self.new_group(Some(name), start)?;
        self.open(Opened::Capture(num), start, self.scope)
    }

    fn star_group(&mut self, start: usize) -> Result<Option<Id>, Error> {
        self.pos += 1; // '*'
        let mut name = String::new();
        while let Some(c) = self.peek() {
            if c == ')' as u32 || c == ':' as u32 {
                break;
            }
            name.push(char::from_u32(c).unwrap_or('?'));
            self.pos += 1;
        }
        if self.is(')') {
            self.pos += 1;
            return match name.as_str() {
                "FAIL" | "F" => {
                    let fail = self.add(Node::Fail);
                    self.push(fail);
                    Ok(None)
                }
                "ACCEPT" | "COMMIT" | "SKIP" | "PRUNE" | "THEN" => err(
                    "backtracking control verbs other than (*FAIL) are not supported by this regular expression engine",
                    self.off(start),
                ),
                "" => err("quantifier does not follow a repeatable item", self.off(start + 1)),
                _ => err(
                    "(*VERB) not recognized or malformed (not supported by this regular expression engine)",
                    self.off(start),
                ),
            };
        }
        if !self.eat(":") {
            return err("(*VERB) not recognized or malformed", self.off(start));
        }
        let kind = match name.as_str() {
            "pla" | "positive_lookahead" => Opened::Look(Look::Ahead),
            "nla" | "negative_lookahead" => Opened::Look(Look::NegAhead),
            "plb" | "positive_lookbehind" => Opened::Look(Look::Behind),
            "nlb" | "negative_lookbehind" => Opened::Look(Look::NegBehind),
            "atomic" => Opened::Atomic,
            _ => {
                return err(
                    "(*VERB) not recognized or malformed (not supported by this regular expression engine)",
                    self.off(start),
                )
            }
        };
        self.open(kind, start, self.scope)
    }

    fn conditional(&mut self, start: usize) -> Result<Option<Id>, Error> {
        for (text, look) in [("?=", Look::Ahead), ("?!", Look::NegAhead), ("?<=", Look::Behind), ("?<!", Look::NegBehind)] {
            if self.eat(text) {
                return self.open(Opened::Condition(look), start, self.scope);
            }
        }
        let target = if self.eat("DEFINE)") {
            return self.open(Opened::Branches(Cond::Define), start, self.scope);
        } else if self.starts("R") {
            return err(
                "recursion conditions (?(R...) are not supported by this regular expression engine",
                self.off(start),
            );
        } else if self.is('<') || self.is('\'') {
            let close = if self.is('<') { '>' } else { '\'' };
            self.pos += 1;
            let name = self.name(close)?;
            if !self.eat(")") {
                return err("malformed number or name after (?(", self.off(self.pos));
            }
            Target::Name(name)
        } else if self.peek().is_some_and(|c| c == '+' as u32 || c == '-' as u32 || is_digit(c)) {
            let at = self.pos;
            let n = self.relative_number(at)?;
            if !self.eat(")") {
                return err("malformed number or name after (?(", self.off(self.pos));
            }
            if n == 0 {
                return err("a numbered reference must not be zero", self.off(at));
            }
            Target::Num(n)
        } else {
            // Bare name: (?(name)...)
            Target::Name(self.name(')')?)
        };
        // The node is there when the group closes.
        keep(&mut self.references, (Id::MAX, target));
        self.open(Opened::Branches(Cond::Group(Arc::default())), start, self.scope)
    }

    /// `(?flags)` and `(?flags:...)`.
    fn option_group(&mut self, start: usize) -> Result<Option<Id>, Error> {
        let mut s = self.scope;
        let mut on = true;
        if self.is('^') {
            self.pos += 1;
            s.caseless = false;
            s.multiline = false;
            s.dotall = false;
            s.extended = false;
            s.extended_more = false;
            s.ungreedy = false;
            s.no_auto_capture = false;
        }
        loop {
            let Some(c) = self.peek() else {
                return err("missing closing parenthesis", self.off(start));
            };
            self.pos += 1;
            match char::from_u32(c).unwrap_or('\0') {
                '-' if on => on = false,
                'i' => s.caseless = on,
                'm' => s.multiline = on,
                's' => s.dotall = on,
                'x' => {
                    if on && self.is('x') {
                        self.pos += 1;
                        s.extended_more = true;
                    }
                    s.extended = on;
                    if !on {
                        s.extended_more = false;
                    }
                }
                'U' => s.ungreedy = on,
                'n' => s.no_auto_capture = on,
                'J' => s.dupnames = on,
                ')' => {
                    // They hold for what follows in the enclosing group, its other alternatives too.
                    self.scope = s;
                    return Ok(None);
                }
                ':' => return self.open(Opened::Plain, start, s),
                _ => {
                    return err(
                        "unrecognized character after (? or (?-",
                        self.off(self.pos - 1),
                    );
                }
            }
        }
    }

    fn escape(&mut self, start: usize) -> Result<Option<Id>, Error> {
        let Some(c) = self.peek() else {
            return err("\\ at end of pattern", self.off(start));
        };
        self.pos += 1;
        let ch = char::from_u32(c).unwrap_or('\0');
        match self.class_escape(ch, start, false)? {
            Some(Escaped::Char(c)) => return self.char(c).map(Some),
            Some(Escaped::Chars(ranges)) => return self.whole(&ranges).map(Some),
            None => {}
        }
        let node = match ch {
            'b' | 'B' => {
                if self.parsed.word.is_none() {
                    let ucp = self.opts.ucp;
                    let word = self.named_set("w".into(), || Some(chars::word(ucp)))?.expect("there are some");
                    self.parsed.word = Some(self.set_number(word.to_vec())?);
                }
                Node::Assert(if ch == 'b' { Zero::Word } else { Zero::NotWord })
            }
            'A' => Node::Assert(Zero::Start),
            'z' => Node::Assert(Zero::End),
            'Z' => Node::Assert(Zero::FinalEnd),
            'G' => Node::Assert(Zero::Origin),
            'K' => {
                let looks = |level: &Level| matches!(level.kind, Opened::Look(_) | Opened::Condition(_));
                if self.levels.iter().any(looks) {
                    return err("\\K is not allowed in lookaround assertions", self.off(self.pos));
                }
                Node::Keep
            }
            'R' => Node::LineBreak,
            'N' if self.is('{') => {
                return err("\\N{U+dddd} is supported only in Unicode (UTF) mode", self.off(start))
            }
            'N' => return self.not_newline().map(Some),
            'X' => {
                return err(
                    "\\X (extended grapheme cluster) is not supported by this regular expression engine",
                    self.off(start),
                )
            }
            'C' => {
                if self.opts.unicode {
                    return err("\\C is not allowed in a lookbehind assertion in UTF-8 mode", self.off(start));
                }
                Node::Any
            }
            'Q' => {
                self.quoted = true;
                return Ok(None);
            }
            'g' => return self.g_escape(start).map(Some),
            'k' => {
                let close = match self.peek().and_then(char::from_u32) {
                    Some('<') => '>',
                    Some('\'') => '\'',
                    Some('{') => '}',
                    _ => return err("\\k is not followed by a braced, angle-bracketed, or quoted name", self.off(start)),
                };
                self.pos += 1;
                let name = self.name(close)?;
                return Ok(Some(self.backref(Target::Name(name))));
            }
            '1'..='9' => {
                // Back-reference, or octal for 10+ when that many groups do not exist yet
                // (and the digits are octal).
                let s = self.pos - 1;
                let mut v: usize = 0;
                let mut i = s;
                while let Some(d) = self.at(i).and_then(|c| char::from_u32(c)?.to_digit(10)) {
                    v = v.saturating_mul(10).saturating_add(d as usize);
                    i += 1;
                }
                if v < 10 || v <= self.max_group.max(self.next_group - 1) {
                    self.pos = i;
                    return Ok(Some(self.backref(Target::Num(v))));
                }
                self.pos = s;
                let c = self.octal(3, start)?;
                return self.char(c).map(Some);
            }
            _ if ch.is_ascii_alphanumeric() => {
                return err("unrecognized character follows \\", self.off(start + 1))
            }
            _ => return self.char(c).map(Some),
        };
        Ok(Some(self.add(node)))
    }

    fn g_escape(&mut self, start: usize) -> Result<Id, Error> {
        const MALFORMED: &str = "\\g is not followed by a braced, angle-bracketed, or quoted name/number or by a plain number";
        let numeric = |p: &Self| p.peek().is_some_and(|c| c == '+' as u32 || c == '-' as u32 || is_digit(c));
        // \g<..> / \g'..' are subroutine calls; \gN, \g{N}, \g{-N}, \g{name} back-references.
        if self.is('<') || self.is('\'') {
            let close = if self.is('<') { '>' } else { '\'' };
            self.pos += 1;
            let target = if numeric(self) {
                let n = self.relative_number(self.pos)?;
                if !self.is(close) {
                    return err(MALFORMED, self.off(start));
                }
                self.pos += 1;
                Target::Num(n)
            } else {
                Target::Name(self.name(close)?)
            };
            return Ok(self.refer(Node::Call(0), target));
        }
        let braced = self.eat("{");
        let at = self.pos;
        if numeric(self) {
            if self.is('+') {
                return err(MALFORMED, self.off(start));
            }
            let n = self.relative_number(at)?;
            if n == 0 {
                return err("a numbered reference must not be zero", self.off(at));
            }
            if braced && !self.eat("}") {
                return err(MALFORMED, self.off(start));
            }
            return Ok(self.backref(Target::Num(n)));
        }
        if braced {
            let name = self.name('}')?;
            return Ok(self.backref(Target::Name(name)));
        }
        err(MALFORMED, self.off(start))
    }

    /// Octal escape value from up to `max` digits at the cursor.
    fn octal(&mut self, max: usize, start: usize) -> Result<u32, Error> {
        let mut v: u32 = 0;
        let mut n = 0;
        while n < max {
            match self.peek().and_then(|c| char::from_u32(c)?.to_digit(8)) {
                Some(d) => {
                    v = v * 8 + d;
                    self.pos += 1;
                    n += 1;
                }
                None => break,
            }
        }
        self.check_cp(v, start)
    }

    fn check_cp(&self, v: u32, start: usize) -> Result<u32, Error> {
        let limit = if self.opts.unicode { 0x10ffff } else { 0xff };
        if v > limit {
            return err(
                "character code point value in \\x{} or \\o{} is too large",
                self.off(start),
            );
        }
        if self.opts.unicode && (0xd800..=0xdfff).contains(&v) {
            return err(
                "disallowed Unicode code point (>= 0xd800 && <= 0xdfff)",
                self.off(start),
            );
        }
        Ok(v)
    }

    /// Escapes valid both inside and outside classes. `None` if `ch` is not one of them.
    fn class_escape(
        &mut self,
        ch: char,
        start: usize,
        in_class: bool,
    ) -> Result<Option<Escaped>, Error> {
        Ok(Some(Escaped::Char(match ch {
            'a' => 7,
            'e' => 0x1b,
            'f' => 0x0c,
            'n' => 0x0a,
            'r' => 0x0d,
            't' => 0x09,
            'b' if in_class => 0x08,
            '0' => self.octal(2, start)?,
            'o' => {
                if !self.eat("{") {
                    return err("missing opening brace after \\o", self.off(start));
                }
                let s = self.pos;
                let mut v: u64 = 0;
                while let Some(d) = self.peek().and_then(|c| char::from_u32(c)?.to_digit(8)) {
                    v = (v * 8 + u64::from(d)).min(u64::from(u32::MAX));
                    self.pos += 1;
                }
                if self.pos == s || !self.eat("}") {
                    return err(
                        "non-octal character in \\o{} (closing brace missing?)",
                        self.off(start),
                    );
                }
                self.check_cp(v as u32, start)?
            }
            'x' => {
                let v = if self.eat("{") {
                    let s = self.pos;
                    let mut v: u64 = 0;
                    while let Some(d) = self.peek().and_then(|c| char::from_u32(c)?.to_digit(16)) {
                        v = (v * 16 + u64::from(d)).min(u64::from(u32::MAX));
                        self.pos += 1;
                    }
                    if self.pos == s || !self.eat("}") {
                        return err(
                            "non-hex character in \\x{} (closing brace missing?)",
                            self.off(start),
                        );
                    }
                    v as u32
                } else {
                    let mut v = 0;
                    for _ in 0..2 {
                        match self.peek().and_then(|c| char::from_u32(c)?.to_digit(16)) {
                            Some(d) => {
                                v = v * 16 + d;
                                self.pos += 1;
                            }
                            None => break,
                        }
                    }
                    v
                };
                self.check_cp(v, start)?
            }
            'c' => {
                let Some(c) = self.peek() else {
                    return err("\\c at end of pattern", self.off(start));
                };
                if !(0x20..0x7f).contains(&c) {
                    return err(
                        "\\c must be followed by a printable ASCII character",
                        self.off(start),
                    );
                }
                self.pos += 1;
                char::from_u32(c).unwrap_or('@').to_ascii_uppercase() as u32 ^ 0x40
            }
            'd' | 'D' | 'w' | 'W' | 's' | 'S' | 'h' | 'H' | 'v' | 'V' => {
                let ucp = self.opts.ucp;
                let ranges = self.named_set(ch.into(), || {
                    let ranges = match ch.to_ascii_lowercase() {
                        'd' => chars::digit(ucp),
                        'w' => chars::word(ucp),
                        's' => chars::space(ucp),
                        'h' => chars::HORIZONTAL.to_vec(),
                        _ => chars::VERTICAL.to_vec(),
                    };
                    Some(if ch.is_ascii_uppercase() { chars::others(&ranges, LAST) } else { ranges })
                })?;
                return Ok(ranges.map(Escaped::Chars));
            }
            'p' | 'P' => return self.property(ch == 'P', start).map(|ranges| Some(Escaped::Chars(ranges))),
            _ => return Ok(None),
        })))
    }

    fn property(&mut self, negated: bool, start: usize) -> Result<SharedRanges, Error> {
        let mut name = String::new();
        if self.eat("{") {
            while let Some(c) = self.peek().filter(|&c| c != '}' as u32) {
                name.extend(char::from_u32(c));
                self.pos += 1;
            }
            if !self.eat("}") {
                return err("malformed \\P or \\p sequence", self.off(start));
            }
        } else {
            match self.peek().and_then(char::from_u32) {
                Some(c) if c.is_ascii_alphabetic() => {
                    self.pos += 1;
                    name.push(c);
                }
                _ => return err("malformed \\P or \\p sequence", self.off(start)),
            }
        }
        let (negated, name) = match name.strip_prefix('^') {
            Some(rest) => (!negated, rest),
            None => (negated, name.as_str()),
        };
        if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '&') {
            return err("unknown property after \\P or \\p", self.off(self.pos));
        }
        // Letters of one case are those of any where case does not matter.
        let name = if self.scope.caseless && ["Lu", "Ll", "Lt"].contains(&name) { "L&" } else { name };
        let key = format!("{}{}", if negated { 'P' } else { 'p' }, name.replace('_', "").to_ascii_lowercase());
        let ranges = self.named_set(key, || {
            let ranges = chars::pcre_property(name)?;
            Some(if negated { chars::others(&ranges, LAST) } else { ranges })
        })?;
        ranges.map_or_else(|| err("unknown property after \\P or \\p", self.off(self.pos)), Ok)
    }

    fn class(&mut self, start: usize) -> Result<Id, Error> {
        let mut negated = false;
        if self.is('^') {
            negated = true;
            self.pos += 1;
        }
        // The characters whose case may not matter, and sets that were added.
        let mut ranges = Ranges::new();
        let mut added: HashSet<*const (u32, u32)> = HashSet::new();
        let mut sets = Ranges::new();
        let mut work = 0;
        let mut add = |ranges: &[(u32, u32)], work: &mut usize| {
            if added.insert(ranges.as_ptr()) {
                sets.extend(ranges);
                *work += ranges.len();
            }
        };
        let (mut first, mut quoted) = (true, false);
        loop {
            if self.scope.extended_more && !quoted {
                while self
                    .peek()
                    .is_some_and(|c| c == ' ' as u32 || c == '\t' as u32)
                {
                    self.pos += 1;
                }
            }
            if self.eat("\\E") {
                quoted = false;
                continue;
            }
            let Some(c) = self.peek() else {
                return err("missing terminating ] for character class", self.off(self.src.len()));
            };
            if !quoted && self.eat("\\Q") {
                quoted = true;
                continue;
            }
            if c == ']' as u32 && !first && !quoted {
                self.pos += 1;
                break;
            }
            first = false;
            if c == '[' as u32 && !quoted {
                if let Some(chars) = self.posix_class(start)? {
                    add(&chars, &mut work);
                    continue;
                }
            }
            let at = self.pos;
            let lo = match self.class_atom(start, &mut quoted)? {
                Escaped::Char(lo) => lo,
                Escaped::Chars(chars) => {
                    add(&chars, &mut work);
                    continue;
                }
            };
            // Range?
            while self.eat("\\E") {
                quoted = false;
            }
            let range = !quoted && self.is('-') && self.at(self.pos + 1).is_some_and(|c| c != ']' as u32);
            if !range || self.posix_at(self.pos + 1) {
                keep(&mut ranges, (lo, lo));
                continue;
            }
            self.pos += 1;
            if self.eat("\\Q") {
                quoted = true;
            }
            match self.class_atom(start, &mut quoted)? {
                Escaped::Char(hi) if lo > hi => {
                    return err("range out of order in character class", self.off(at));
                }
                Escaped::Char(hi) => keep(&mut ranges, (lo, hi)),
                Escaped::Chars(_) => return err("invalid range in character class", self.off(at)),
            }
        }
        self.work += work;
        room_to_join(ranges.len() + sets.len())?;
        chars::tidy(&mut ranges);
        if self.scope.caseless {
            chars::fold(&mut ranges, self.unicode_case());
        }
        // As PCRE has it, `[^\n]` is not one.
        let other = negated && sets.is_empty() && matches!(ranges[..], [(a, b)] if a == b);
        self.parsed.newline |= !other && ranges.iter().any(|&(a, b)| [a, b].iter().any(|&c| c == 0x0A || c == 0x0D));
        ranges.append(&mut sets);
        chars::tidy(&mut ranges);
        let last = self.opts.last();
        let ranges = if negated { chars::others(&ranges, last) } else { chars::common(&ranges, &[(0, last)]) };
        self.set(ranges)
    }

    fn posix_at(&self, i: usize) -> bool {
        ["[:", "[.", "[="].iter().any(|open| starts(&self.src, i, open))
    }

    fn posix_class(&mut self, start: usize) -> Result<Option<SharedRanges>, Error> {
        if !self.posix_at(self.pos) {
            return Ok(None);
        }
        let kind = self.src[self.pos + 1];
        let mut i = self.pos + 2;
        let neg = self.at(i) == Some('^' as u32);
        if neg {
            i += 1;
        }
        let s = i;
        while self
            .at(i)
            .is_some_and(|c| c >= 'a' as u32 && c <= 'z' as u32)
        {
            i += 1;
        }
        if self.at(i) != Some(kind) || self.at(i + 1) != Some(']' as u32) {
            return Ok(None);
        }
        if kind != ':' as u32 {
            return err(
                "POSIX collating elements are not supported",
                self.off(start),
            );
        }
        let name: String = self.src[s..i].iter().filter_map(|&c| char::from_u32(c)).collect();
        let ucp = self.opts.ucp;
        // Letters of one case are those of any where case does not matter, but not those of Unicode.
        let name = if self.scope.caseless && !ucp && ["lower", "upper"].contains(&name.as_str()) { "alpha".into() } else { name };
        let ranges = self.named_set(format!("[:{}{name}", if neg { "^" } else { "" }), || {
            let ranges = chars::posix(&name, ucp)?;
            Some(if neg { chars::others(&ranges, LAST) } else { ranges })
        })?;
        if ranges.is_none() {
            return err("unknown POSIX class name", self.off(self.pos));
        }
        self.pos = i + 2;
        Ok(ranges)
    }

    fn class_atom(&mut self, start: usize, quoted: &mut bool) -> Result<Escaped, Error> {
        let Some(c) = self.peek() else {
            return err("missing terminating ] for character class", self.off(start));
        };
        self.pos += 1;
        if c != '\\' as u32 || *quoted {
            return Ok(Escaped::Char(c));
        }
        let at = self.pos - 1;
        let Some(e) = self.peek() else {
            return err("\\ at end of pattern", self.off(at));
        };
        self.pos += 1;
        let ch = char::from_u32(e).unwrap_or('\0');
        if let Some(item) = self.class_escape(ch, at, true)? {
            return Ok(item);
        }
        match ch {
            '1'..='7' => {
                self.pos -= 1;
                Ok(Escaped::Char(self.octal(3, at)?))
            }
            // In a class `\8` and `\9` are the literal digits (PCRE2).
            '8' | '9' => Ok(Escaped::Char(e)),
            'R' | 'X' | 'B' | 'N' => err(
                "escape sequence is invalid in character class",
                self.off(at),
            ),
            _ if ch.is_ascii_alphanumeric() => {
                err("unrecognized character follows \\", self.off(at + 1))
            }
            _ => Ok(Escaped::Char(e)),
        }
    }
}

/// The characters of `src`, and where each begins.
fn decode(src: &[u8], unicode: bool) -> Result<(Vec<u32>, Vec<usize>), Error> {
    if !crate::scope::has_room_for::<(u32, usize)>(src.len()) {
        return err(TOO_LARGE, 0);
    }
    if !unicode {
        return Ok(src.iter().enumerate().map(|(i, &b)| (u32::from(b), i)).unzip());
    }
    let s = std::str::from_utf8(src).map_err(|e| Error {
        msg: "UTF-8 error: illegal byte sequence".to_string(),
        offset: e.valid_up_to(),
    })?;
    Ok(s.char_indices().map(|(i, c)| (c as u32, i)).unzip())
}
