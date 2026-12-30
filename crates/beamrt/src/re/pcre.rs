//! PCRE2 front end for `re`: parses OTP/PCRE2 pattern syntax into a tree ([`Node`]), numbers
//! capture groups the way PCRE2 does (branch reset `(?|...)`, duplicate names `(?J)`/`dupnames`,
//! `no_auto_capture`/`(?n)`), and resolves what depends on options: `.`, `^`, `$`, `\Z`, `\R`, `\N`,
//! `\h`, `\v`, `\w`, `\d`, `\s` (newline convention, `dotall`, `multiline`, `dollar_endonly`, `ucp`,
//! `bsr_*`, `ungreedy`, `extended`) and the case of letters.
//!
//! What is not implemented (`\X`, callouts, `(*THEN)`, `(*MARK)`, recursion conditions, ...) is
//! rejected with a compile error: a pattern either matches like PCRE or does not compile.
//!
//! [`Parser::go_on`] stops wherever it is asked to between two characters of the pattern, or parts of
//! a set.

use super::chars::{self, Gathered, Ranges, Set, SharedRanges, LAST, LAST_BYTE};
use std::collections::{BTreeMap, HashMap, HashSet};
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
    pub never_utf: bool,
    /// Said by the pattern itself: what the options of a search of this name say of one search.
    pub notempty: bool,
    pub notempty_atstart: bool,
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
    /// A search that goes on from place to place tries here: not within a newline.
    Attempt,
}

/// The place of a node among [`Parsed::nodes`].
pub type Id = u32;

/// No node, or no group: what comes after the last.
pub const END: u32 = u32::MAX;

/// What a pattern names: a group, or all those with a name, by the place in [`Names::groups`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Named {
    Group(u32),
    Groups(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cond {
    /// It, or one of them, has been set.
    Group(Named),
    /// A look-around assertion.
    Assert(Look, Id),
    /// `(?(DEFINE)...)`.
    Define,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Node {
    Empty,
    /// One character: this, one of a set, or any.
    Char(u32),
    Set(u32),
    Any,
    /// Any, but where a newline of two characters begins.
    Dot,
    Assert(Zero),
    /// `\K`.
    Keep,
    /// `\R`.
    LineBreak,
    /// Its first and last: each has the next in [`Parsed::next`].
    Seq(Id, Id),
    Alt(Id),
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
    Backref { to: Named, caseless: bool },
    /// Subroutine call / recursion (`(?R)` is group 0).
    Call(Named),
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
    /// Whether something in it depends on what a group is, or has matched.
    pub refers: bool,
}

pub const UNLIMITED: u32 = u32::MAX;

/// The names of groups. There is one of each list, which all that names the groups refers to.
#[derive(Default)]
pub struct Names {
    /// Where the groups of each are among `groups`.
    pub by_name: BTreeMap<Vec<u8>, u32>,
    /// In the order they were given the name: the first that is set is the one that is meant.
    pub groups: Vec<Vec<u32>>,
}

impl Names {
    pub fn is_empty(&self) -> bool {
        self.by_name.is_empty()
    }

    pub fn find(&self, name: &[u8]) -> Option<Named> {
        self.by_name.get(name).map(|&at| self.named(at))
    }

    /// Bytes they take.
    pub fn size(&self) -> usize {
        let names: usize = self.by_name.keys().map(|name| name.capacity() + size_of::<(Vec<u8>, u32)>()).sum();
        let groups: usize = self.groups.iter().map(super::vec_size).sum();
        names + groups + super::vec_size(&self.groups)
    }

    /// Those with the name at `at`.
    pub fn named(&self, at: u32) -> Named {
        match self.groups[at as usize][..] {
            [one] => Named::Group(one),
            _ => Named::Groups(at),
        }
    }
}

/// The tree and the group numbers.
#[derive(Default)]
pub struct Parsed {
    pub nodes: Vec<Node>,
    /// The one after each in what it is part of, or [`END`].
    pub next: Vec<Id>,
    pub extents: Vec<Extent>,
    pub sets: Vec<Set>,
    pub root: Id,
    /// Highest group number.
    pub groups: usize,
    /// The first group with each number, or [`END`].
    pub captures: Vec<Id>,
    pub names: Arc<Names>,
    pub src: Vec<u8>,
    pub opts: Options,
    /// A search has to backtrack: there is look-around, a back reference or the like.
    pub backtracks: bool,
    /// Groups are called.
    pub calls: bool,
    /// Groups in several branches have the same numbers, whether or not there are any: `(?|...)`.
    pub resets: bool,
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
/// Ranges of one set. PCRE2 has no room for as many that are written.
const MAX_SET: usize = 1 << 15;
/// Groups: PCRE2 needs eight bytes for one, and has 65535.
const MAX_GROUPS: usize = 8191;
/// Characters of a name.
const LONGEST_NAME: usize = 128;
/// Digits of a number, or letters of what might be the name of a class: they are looked through at once.
const LONGEST: usize = 1024;
/// Characters, or ranges, that are looked at in a step.
const PART: usize = 64;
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

/// Nodes one after the other.
#[derive(Clone, Copy)]
struct List {
    first: Id,
    last: Id,
}

impl List {
    const NONE: Self = Self { first: END, last: END };
}

/// Nothing, which every sequence begins with.
const NOTHING: Extent = Extent { min: 0, max: 0, captures: false, refers: false };

/// A group that is open, or the whole pattern.
struct Level {
    kind: Opened,
    start: usize,
    /// The options that hold again after it.
    saved: Scope,
    alternatives: List,
    /// What one or the other of them matches.
    either: Extent,
    /// Each of them is one character.
    single: bool,
    /// Of the one that is being read, and what they match.
    items: List,
    all: Extent,
}

impl Level {
    fn new(kind: Opened, start: usize, saved: Scope) -> Self {
        let either = Extent { min: UNLIMITED, ..NOTHING };
        Self { kind, start, saved, alternatives: List::NONE, either, single: true, items: List::NONE, all: NOTHING }
    }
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

impl Opened {
    fn is_behind(&self) -> bool {
        matches!(self, Self::Look(Look::Behind | Look::NegBehind) | Self::Condition(Look::Behind | Look::NegBehind))
    }
}

/// What was begun and is gone on with before anything else.
enum Doing {
    /// The options that the pattern begins with, such as `(*UTF)`.
    Verbs,
    /// The number in one of them, as far as it was read.
    Limit(Option<u32>),
    /// The next item.
    Item,
    /// What comes after an item: how often it is there,
    Repeat(Id),
    /// ... and that is said once.
    Repeated(Id),
    Class(Box<Class>),
    /// Alternatives of one character each are one: this and those after it, from a range on.
    Merge { next: Id, from: usize, all: Gathered },
    /// The pattern has been read, and the references to groups up to this one are resolved.
    Ended(usize),
}

/// A comment: to the end of the line, or `(?#` and where that is.
enum Comment {
    Line,
    Closed(usize),
}

/// A class that is being read.
struct Class {
    start: usize,
    negated: bool,
    first: bool,
    quoted: bool,
    /// The characters whose case may not matter.
    letters: Gathered,
    /// Sets that were added, and where those are.
    sets: Gathered,
    added: HashSet<usize>,
}

pub struct Parser {
    /// How much of `src` is known to be UTF-8, where it has to be.
    checked: usize,
    src: Vec<u8>,
    pos: usize,
    opts: Options,
    scope: Scope,
    next_group: usize,
    max_group: usize,
    /// The groups of each name. A name that was only referred to so far has none.
    names: Names,
    /// For each name, how many had been given when it was first; for each group, that and its first
    /// name, or [`END`].
    first_given: Vec<u32>,
    name_of: Vec<(u32, u32)>,
    /// What other names groups have, and how many names were given.
    also: HashSet<(u32, u32)>,
    given: u32,
    /// Groups opened so far, for relative references.
    opened: usize,
    levels: Vec<Level>,
    doing: Doing,
    comment: Option<Comment>,
    /// Within `\Q...\E`.
    quoted: bool,
    /// Relative references forward, and where they are.
    pending_forward: Vec<(usize, usize)>,
    /// The nodes that refer to groups.
    references: Vec<Id>,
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
    pub fn new(src: Vec<u8>, opts: Options) -> Result<Self, Error> {
        if src.len() > MAX_SOURCE {
            return err(TOO_LARGE, MAX_SOURCE);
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
            checked: src.len(),
            src,
            pos: 0,
            opts,
            scope,
            next_group: 1,
            max_group: 0,
            names: Names::default(),
            first_given: Vec::new(),
            name_of: vec![(0, END)],
            also: HashSet::new(),
            given: 0,
            opened: 0,
            levels: vec![Level::new(Opened::Plain, 0, scope)],
            doing: Doing::Verbs,
            comment: None,
            quoted: false,
            pending_forward: Vec::new(),
            references: Vec::new(),
            parsed: Parsed::default(),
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
            let done = if self.checked < self.src.len() { self.check() } else { self.step() };
            *steps = steps.saturating_sub(1 + (self.pos - before) + (self.work - work));
            match done {
                Ok(false) => {}
                Ok(true) => return Some(Ok(self.finish())),
                Err(e) => return Some(Err(e)),
            }
        }
    }

    /// Reads one of the options that come before the pattern: what is to be done next, unless there is none.
    fn verb(&mut self) -> Option<Doing> {
        let rest = self.src[self.pos..].strip_prefix(b"(*")?;
        // No name is that long.
        let len = rest.iter().take(32).position(|&c| c == b')' || c == b'=')?;
        let mut next = Doing::Verbs;
        let opts = &mut self.opts;
        match (&rest[..len], rest[len]) {
            (b"UTF" | b"UTF8", b')') => opts.unicode = true,
            (b"UCP", b')') => opts.ucp = true,
            (b"CR", b')') => opts.newline = Newline::Cr,
            (b"LF", b')') => opts.newline = Newline::Lf,
            (b"CRLF", b')') => opts.newline = Newline::CrLf,
            (b"ANYCRLF", b')') => opts.newline = Newline::AnyCrLf,
            (b"ANY", b')') => opts.newline = Newline::Any,
            (b"NUL", b')') => opts.newline = Newline::Nul,
            (b"BSR_ANYCRLF", b')') => opts.bsr_anycrlf = true,
            (b"BSR_UNICODE", b')') => opts.bsr_anycrlf = false,
            (b"NOTEMPTY", b')') => opts.notempty = true,
            (b"NOTEMPTY_ATSTART", b')') => opts.notempty_atstart = true,
            // These change how PCRE searches, not what it finds.
            (b"NO_START_OPT" | b"NO_AUTO_POSSESS" | b"NO_DOTSTAR_ANCHOR" | b"NO_JIT", b')') => {}
            // Of the work of PCRE, which there is no such thing as here: see `docs/OTP29_CONFORMANCE.md`.
            (b"LIMIT_MATCH" | b"LIMIT_RECURSION" | b"LIMIT_DEPTH" | b"LIMIT_HEAP", b'=') => next = Doing::Limit(None),
            _ => return None,
        }
        self.pos += 2 + len + 1;
        Some(next)
    }

    /// Reads the next digit of a limit, or its end.
    fn limit(&mut self, limit: Option<u32>) -> Result<Doing, Error> {
        let next = match self.src.get(self.pos) {
            // As much as PCRE takes.
            Some(&c) if c.is_ascii_digit() && limit.is_none_or(|limit| limit < u32::MAX / 10) => {
                Doing::Limit(Some(limit.unwrap_or(0) * 10 + u32::from(c - b'0')))
            }
            Some(b')') if limit.is_some() => Doing::Verbs,
            _ => return err("(*VERB) not recognized or malformed", self.pos),
        };
        self.pos += 1;
        Ok(next)
    }

    /// The options are known, and what comes next is the pattern.
    fn begin(&mut self) -> Result<(), Error> {
        if self.opts.unicode {
            if self.opts.never_utf {
                return err("using UTF is disabled by the application", self.pos);
            }
            self.checked = 0;
        }
        self.parsed.opts = self.opts;
        self.levels[0].start = self.pos;
        Ok(())
    }

    /// Whether the source is UTF-8, a part at a time.
    fn check(&mut self) -> Result<bool, Error> {
        let rest = &self.src[self.checked..];
        let part = &rest[..rest.len().min(16 * PART)];
        self.checked += match std::str::from_utf8(part) {
            Ok(_) => part.len(),
            // A character that goes on after the part.
            Err(e) if e.error_len().is_none() && part.len() < rest.len() => e.valid_up_to(),
            Err(e) => return err("UTF-8 error: illegal byte sequence", self.checked + e.valid_up_to()),
        };
        self.work += PART;
        Ok(false)
    }

    /// Resolves a reference; whether that was all.
    fn resolve(&mut self, at: usize) -> Result<bool, Error> {
        if let Some(&(num, offset)) = self.pending_forward.get(at) {
            if num > self.max_group {
                return err("reference to non-existent subpattern", offset);
            }
            return Ok(false);
        }
        let Some(&id) = self.references.get(at - self.pending_forward.len()) else {
            return Ok(true);
        };
        let (names, max) = (&self.names, self.max_group);
        let (Node::Call(to) | Node::Backref { to, .. } | Node::Conditional { cond: Cond::Group(to), .. }) = &mut self.parsed.nodes[id as usize] else {
            unreachable!("refers to no group");
        };
        match *to {
            Named::Group(group) if group as usize <= max => {}
            Named::Groups(name) if !names.groups[name as usize].is_empty() => *to = names.named(name),
            _ => return err("reference to non-existent subpattern", 0),
        }
        Ok(false)
    }

    fn finish(&mut self) -> Parsed {
        let mut parsed = core::mem::take(&mut self.parsed);
        parsed.groups = self.max_group;
        parsed.names = Arc::new(core::mem::take(&mut self.names));
        parsed.src = core::mem::take(&mut self.src);
        parsed
    }

    fn peek(&self) -> Option<u32> {
        self.at(self.pos)
    }
    /// The character at `i`, where one begins.
    fn at(&self, i: usize) -> Option<u32> {
        let &first = self.src.get(i)?;
        Some(if first < 0x80 || !self.opts.unicode { u32::from(first) } else { chars::wide(&self.src, i).0 })
    }
    /// Goes over a character, which it returns.
    fn bump(&mut self) -> Option<u32> {
        let &first = self.src.get(self.pos)?;
        if first < 0x80 || !self.opts.unicode {
            self.pos += 1;
            return Some(u32::from(first));
        }
        let (c, length) = chars::wide(&self.src, self.pos);
        self.pos += length;
        Some(c)
    }
    fn is(&self, c: char) -> bool {
        self.src.get(self.pos).is_some_and(|&own| u32::from(own) == c as u32)
    }
    fn starts(&self, lit: &str) -> bool {
        self.src[self.pos..].starts_with(lit.as_bytes())
    }
    fn eat(&mut self, lit: &str) -> bool {
        let there = self.starts(lit);
        if there {
            self.pos += lit.len();
        }
        there
    }

    /// The number that `radix` digits from `i` on are, and where they end; `None` where there are none.
    fn number(&self, mut i: usize, radix: u32) -> Result<Option<(u32, usize)>, Error> {
        let (start, mut v) = (i, 0u64);
        while let Some(d) = self.src.get(i).and_then(|&c| char::from(c).to_digit(radix)) {
            v = (v * u64::from(radix) + u64::from(d)).min(u64::from(u32::MAX));
            i += 1;
            if i - start > LONGEST {
                return err(TOO_LARGE, start);
            }
        }
        Ok((i > start).then_some((v as u32, i)))
    }

    // ---- nodes ----

    fn extent(&self, id: Id) -> Extent {
        self.parsed.extents[id as usize]
    }

    fn add(&mut self, node: Node) -> Id {
        let exactly = |n| Extent { min: n, max: n, ..NOTHING };
        let any = Extent { max: UNLIMITED, refers: true, ..NOTHING };
        let extent = match node {
            Node::Empty | Node::Assert(_) | Node::Keep | Node::Fail => NOTHING,
            Node::Char(_) | Node::Set(_) | Node::Any | Node::Dot => exactly(1),
            Node::LineBreak => Extent { max: 2, ..exactly(1) },
            Node::Seq(..) | Node::Alt(_) => unreachable!("comes with its extent"),
            Node::Capture(_, body) => Extent { captures: true, ..self.extent(body) },
            Node::Atomic(body) => self.extent(body),
            Node::Look(_, body) => Extent { min: 0, max: 0, ..self.extent(body) },
            Node::Repeat { body, min, max, .. } => {
                let own = self.extent(body);
                let most = max.map_or(UNLIMITED, |max| own.max.saturating_mul(max));
                Extent { min: own.min.saturating_mul(min), max: most, ..own }
            }
            Node::Backref { .. } | Node::Call(_) => any,
            Node::Conditional { cond, yes, no } => {
                let mut own = Extent { refers: true, ..either(self.extent(yes), self.extent(no)) };
                match cond {
                    // Its groups are there to be called.
                    Cond::Define => (own.min, own.max) = (0, 0),
                    Cond::Assert(_, body) => own.captures |= self.extent(body).captures,
                    Cond::Group(_) => {}
                }
                own
            }
        };
        self.add_with(node, extent)
    }

    fn add_with(&mut self, node: Node, extent: Extent) -> Id {
        let parsed = &mut self.parsed;
        parsed.backtracks |= matches!(
            node,
            Node::Dot | Node::Keep | Node::LineBreak | Node::Atomic(_) | Node::Look(..) | Node::Backref { .. } | Node::Call(_)
                | Node::Conditional { .. } | Node::Repeat { kind: RepeatKind::Possessive, .. }
                | Node::Assert(Zero::Origin)
        ) || self.opts.newline == Newline::CrLf && matches!(node, Node::Assert(Zero::LineStart { .. } | Zero::LineEnd { .. }));
        parsed.calls |= matches!(node, Node::Call(_));
        let id = parsed.nodes.len() as Id;
        if let Node::Capture(group, _) = node {
            if parsed.captures.len() <= group {
                parsed.captures.resize(group + 1, END);
            }
            let first = &mut parsed.captures[group];
            *first = id.min(*first);
        }
        parsed.nodes.push(node);
        parsed.next.push(END);
        parsed.extents.push(extent);
        id
    }

    /// Puts `more` after those of `list`.
    fn append(&mut self, list: List, more: List) -> List {
        if list.first == END {
            return more;
        }
        self.parsed.next[list.last as usize] = more.first;
        List { first: list.first, last: more.last }
    }

    /// One that has to be resolved when all groups are known.
    fn refer(&mut self, node: Node) -> Id {
        let id = self.add(node);
        self.references.push(id);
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
        self.parsed.sets.push(Set::new(Arc::clone(&ranges)));
        self.known_sets.insert(ranges, set);
        Ok(set)
    }

    /// The node of a set that has a name, looked at once.
    fn whole(&mut self, ranges: &SharedRanges) -> Result<Id, Error> {
        if let Some(&id) = self.numbered.get(&ranges.as_ptr().addr()) {
            return Ok(self.add(self.parsed.nodes[id as usize]));
        }
        let id = self.set(ranges.to_vec())?;
        self.numbered.insert(ranges.as_ptr().addr(), id);
        Ok(id)
    }

    fn count(&mut self, ranges: usize) -> Result<(), Error> {
        self.work += ranges;
        self.ranges += ranges;
        if self.ranges > MAX_RANGES || ranges > MAX_SET {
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

    // ---- groups ----

    /// Goes on with what it is doing; whether that was the end.
    fn step(&mut self) -> Result<bool, Error> {
        match core::mem::replace(&mut self.doing, Doing::Item) {
            Doing::Verbs => match self.verb() {
                Some(next) => self.doing = next,
                None => self.begin()?,
            },
            Doing::Limit(limit) => self.doing = self.limit(limit)?,
            Doing::Item if self.quoted => self.quoted_char()?,
            Doing::Item => {
                if !self.skip_trivia()? {
                    return Ok(false);
                }
                match self.src.get(self.pos) {
                    Some(b'|') => {
                        self.pos += 1;
                        self.next_alternative()?;
                    }
                    None | Some(b')') => self.close()?,
                    Some(_) => {
                        if let Some(atom) = self.atom()? {
                            self.doing = Doing::Repeat(atom);
                        }
                    }
                }
            }
            Doing::Repeat(atom) => {
                self.doing = if !self.skip_trivia()? {
                    Doing::Repeat(atom)
                } else if let Some(item) = self.quantifier(atom)? {
                    Doing::Repeated(item)
                } else {
                    self.push(atom);
                    Doing::Item
                };
            }
            // A quantifier cannot itself be quantified (`a**`).
            Doing::Repeated(item) => {
                if !self.skip_trivia()? {
                    self.doing = Doing::Repeated(item);
                    return Ok(false);
                }
                if self.quantified()? {
                    return err("quantifier does not follow a repeatable item", self.pos);
                }
                self.push(item);
            }
            Doing::Class(class) => {
                self.doing = match self.class(class)? {
                    Ok(set) => Doing::Repeat(set),
                    Err(class) => Doing::Class(class),
                }
            }
            Doing::Merge { next, from, all } => self.merge(next, from, all)?,
            Doing::Ended(at) => {
                self.doing = Doing::Ended(at + 1);
                return self.resolve(at);
            }
        }
        Ok(false)
    }

    fn quoted_char(&mut self) -> Result<(), Error> {
        let Some(c) = self.bump() else {
            self.quoted = false;
            return Ok(());
        };
        let item = self.char(c)?;
        if self.eat("\\E") {
            self.quoted = false;
            self.doing = Doing::Repeat(item);
        } else {
            self.push(item);
        }
        Ok(())
    }

    fn level(&mut self) -> &mut Level {
        self.levels.last_mut().expect("the whole pattern")
    }

    fn push(&mut self, item: Id) {
        let own = match self.parsed.nodes[item as usize] {
            Node::Empty => return,
            Node::Seq(first, last) => List { first, last },
            _ => List { first: item, last: item },
        };
        let extent = self.extent(item);
        let items = self.level().items;
        let items = self.append(items, own);
        let level = self.level();
        level.items = items;
        level.all = Extent {
            min: level.all.min.saturating_add(extent.min),
            max: level.all.max.saturating_add(extent.max),
            captures: level.all.captures | extent.captures,
            refers: level.all.refers | extent.refers,
        };
    }

    /// Opens a group; `scope` are the options within it.
    fn open(&mut self, kind: Opened, start: usize, scope: Scope) -> Result<Option<Id>, Error> {
        if self.levels.len() > MAX_DEPTH {
            return err("parentheses are too deeply nested (stack check)", self.pos);
        }
        self.levels.push(Level::new(kind, start, self.scope));
        self.scope = scope;
        Ok(None)
    }

    /// Ends the alternative that is being read.
    fn end_alternative(&mut self) {
        let level = self.level();
        let (items, extent) = (level.items, level.all);
        (level.items, level.all) = (List::NONE, NOTHING);
        let own = match items {
            List { first: END, .. } => self.add(Node::Empty),
            List { first, last } if first == last => first,
            List { first, last } => self.add_with(Node::Seq(first, last), extent),
        };
        let single = matches!(self.parsed.nodes[own as usize], Node::Char(_) | Node::Set(_));
        let alternatives = self.level().alternatives;
        let alternatives = self.append(alternatives, List { first: own, last: own });
        let level = self.level();
        level.alternatives = alternatives;
        level.either = either(level.either, extent);
        level.single &= single;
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
                return err("DEFINE subpattern contains more than one branch", start);
            }
            Opened::Branches(_) if level.alternatives.first != level.alternatives.last => {
                return err("conditional subpattern contains more than two branches", pos - 1);
            }
            _ => {}
        }
        Ok(())
    }

    /// Ends the group that is open, or the whole pattern.
    fn close(&mut self) -> Result<(), Error> {
        let whole = self.levels.len() == 1;
        if whole && self.pos < self.src.len() {
            return err("unmatched closing parenthesis", self.pos);
        }
        if !whole && !self.eat(")") {
            return err("missing closing parenthesis", self.src.len());
        }
        self.end_alternative();
        let level = self.level();
        let List { first, last } = level.alternatives;
        let (either, single) = (level.either, level.single);
        let (behind, one) = (level.kind.is_behind(), first == last);
        if one && behind && matches!(self.parsed.nodes[first as usize], Node::Alt(_)) {
            // The alternatives of a group in it are not its own, which are of a length each.
            let body = self.add_with(Node::Seq(first, last), either);
            return self.leave(body);
        }
        if one || matches!(self.level().kind, Opened::Branches(_)) {
            return self.leave(first);
        }
        if single {
            // It does not matter which is tried first.
            self.doing = Doing::Merge { next: first, from: 0, all: Gathered::default() };
            return Ok(());
        }
        let body = self.add_with(Node::Alt(first), either);
        self.leave(body)
    }

    /// Takes in the ranges of an alternative, a few in a step.
    fn merge(&mut self, next: Id, from: usize, mut all: Gathered) -> Result<(), Error> {
        if next == END {
            let ranges = all.finish();
            self.work += ranges.len();
            let body = self.set(ranges)?;
            return self.leave(body);
        }
        let one;
        let ranges = match self.parsed.nodes[next as usize] {
            Node::Char(c) => {
                one = [(c, c)];
                &one[..]
            }
            Node::Set(set) => &self.parsed.sets[set as usize].ranges,
            _ => unreachable!("one character"),
        };
        let upto = ranges.len().min(from + PART);
        ranges[from..upto].iter().for_each(|&range| all.add(range));
        self.work += upto - from;
        let done = upto == ranges.len();
        if all.len() > MAX_SET {
            return err(TOO_LARGE, 0);
        }
        let (next, from) = if done { (self.parsed.next[next as usize], 0) } else { (next, upto) };
        self.doing = Doing::Merge { next, from, all };
        Ok(())
    }

    /// Goes on after the group that is open, which has `body` in it: its first branch, for a condition.
    fn leave(&mut self, body: Id) -> Result<(), Error> {
        let Level { kind, start, saved, .. } = self.levels.pop().expect("the whole pattern");
        if self.levels.is_empty() {
            self.parsed.root = body;
            self.doing = Doing::Ended(0);
            return Ok(());
        }
        self.scope = saved;
        let node = match kind {
            Opened::Branches(cond) => {
                let no = match self.parsed.next[body as usize] {
                    END => self.add(Node::Empty),
                    no => no,
                };
                let node = Node::Conditional { cond, yes: body, no };
                if matches!(cond, Cond::Group(_)) { self.refer(node) } else { self.add(node) }
            }
            Opened::Capture(num) => self.add(Node::Capture(num, body)),
            Opened::Atomic => self.add(Node::Atomic(body)),
            // What is always there cannot be missing.
            Opened::Look(Look::NegAhead) if self.parsed.nodes[body as usize] == Node::Empty => self.add(Node::Fail),
            Opened::Look(look) => self.add(Node::Look(look, body)),
            Opened::Condition(look) => {
                self.open(Opened::Branches(Cond::Assert(look, body)), start, self.scope)?;
                return Ok(());
            }
            Opened::Reset { high, .. } => {
                self.next_group = self.next_group.max(high);
                body
            }
            Opened::Plain => body,
        };
        self.doing = Doing::Repeat(node);
        Ok(())
    }

    /// Skips whitespace and `#` comments in extended mode, `(?#...)` comments, and quotes with nothing in
    /// them; false when there may be more.
    fn skip_trivia(&mut self) -> Result<bool, Error> {
        let upto = self.pos + PART;
        loop {
            match self.comment {
                None => {
                    if self.eat("\\E") || self.eat("\\Q\\E") {
                    } else if self.scope.extended && self.peek().is_some_and(is_pcre_space) {
                        self.bump();
                    } else if self.scope.extended && self.eat("#") {
                        self.comment = Some(Comment::Line);
                    } else if self.starts("(?#") {
                        self.comment = Some(Comment::Closed(self.pos));
                    } else {
                        return Ok(true);
                    }
                }
                Some(Comment::Line) => match self.bump() {
                    Some(c) if !self.is_newline_char(c) => {}
                    _ => self.comment = None,
                },
                Some(Comment::Closed(start)) => match self.src[self.pos..].iter().take(PART).position(|&c| c == b')') {
                    Some(length) => {
                        self.pos += length + 1;
                        self.comment = None;
                    }
                    None if self.src.len() - self.pos <= PART => return err("missing ) at end of (?# comment", start),
                    None => self.pos += PART,
                },
            }
            if self.pos >= upto {
                return Ok(false);
            }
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

    /// Repeats `atom` as often as what follows says, if it does.
    fn quantifier(&mut self, atom: Id) -> Result<Option<Id>, Error> {
        let at = self.pos;
        let (min, max) = match self.src.get(at) {
            Some(b'*') => (0, None),
            Some(b'+') => (1, None),
            Some(b'?') => (0, Some(1)),
            Some(b'{') => match self.braces(at)? {
                Some((min, max, end)) => {
                    self.pos = end - 1;
                    (min, max)
                }
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        self.pos += 1;
        if let Some(max) = max {
            if min > max {
                return err("numbers out of order in {} quantifier", at);
            }
        }
        if min > 65535 || max.is_some_and(|m| m > 65535) {
            return err("number too big in {} quantifier", at);
        }
        let mut kind = if self.scope.ungreedy { RepeatKind::Lazy } else { RepeatKind::Greedy };
        if self.is('?') {
            self.pos += 1;
            kind = if self.scope.ungreedy { RepeatKind::Greedy } else { RepeatKind::Lazy };
        } else if self.is('+') {
            self.pos += 1;
            kind = RepeatKind::Possessive;
        }
        if (min, max) == (1, Some(1)) {
            return Ok(Some(if kind == RepeatKind::Possessive { self.add(Node::Atomic(atom)) } else { atom }));
        }
        Ok(Some(self.add(Node::Repeat { body: atom, min, max, kind })))
    }

    /// Whether a quantifier comes next.
    fn quantified(&self) -> Result<bool, Error> {
        Ok(match self.src.get(self.pos) {
            Some(b'*' | b'+' | b'?') => true,
            Some(b'{') => self.braces(self.pos)?.is_some(),
            _ => false,
        })
    }

    /// `{n}`, `{n,}`, `{n,m}` (and PCRE2 10.43's `{,m}`) at `at`, and where it ends; `None` if not a
    /// quantifier (then `{` is a literal).
    fn braces(&self, at: usize) -> Result<Option<(u32, Option<u32>, usize)>, Error> {
        let mut i = at + 1;
        let num = |i: &mut usize| -> Result<Option<u32>, Error> {
            let found = self.number(*i, 10)?;
            Ok(found.map(|(own, end)| {
                *i = end;
                own
            }))
        };
        let min = num(&mut i)?;
        if self.src.get(i) == Some(&b'}') {
            return Ok(min.map(|m| (m, Some(m), i + 1)));
        }
        if self.src.get(i) != Some(&b',') {
            return Ok(None);
        }
        i += 1;
        let max = num(&mut i)?;
        if self.src.get(i) != Some(&b'}') || (min.is_none() && max.is_none()) {
            return Ok(None);
        }
        Ok(Some((min.unwrap_or(0), max, i + 1)))
    }

    /// Reads what a quantifier can follow; `None` where a group opens, or options change.
    fn atom(&mut self) -> Result<Option<Id>, Error> {
        let start = self.pos;
        let c = self.bump().expect("a character");
        let ch = char::from_u32(c).unwrap_or('\u{fffd}');
        Ok(Some(match ch {
            '(' => return self.group(start),
            '\\' => return self.escape(start),
            '[' => {
                let negated = self.eat("^");
                let (letters, sets) = Default::default();
                let class = Class { start, negated, first: true, quoted: false, letters, sets, added: HashSet::new() };
                self.doing = Doing::Class(Box::new(class));
                return Ok(None);
            }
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
                return err("quantifier does not follow a repeatable item", start)
            }
            '{' if self.braces(start)?.is_some() => {
                return err("quantifier does not follow a repeatable item", start)
            }
            _ => self.char(c)?,
        }))
    }

    fn not_newline(&mut self) -> Result<Id, Error> {
        if self.opts.newline == Newline::CrLf {
            return Ok(self.add(Node::Dot));
        }
        self.set(chars::others(self.opts.newlines(), self.opts.last()))
    }

    fn new_group(&mut self, name: Option<Vec<u8>>) -> Result<usize, Error> {
        let num = self.next_group;
        if self.opened == MAX_GROUPS {
            return err(TOO_LARGE, self.pos);
        }
        self.next_group += 1;
        self.max_group = self.max_group.max(num);
        self.opened += 1;
        self.name_of.resize(self.max_group + 1, (0, END));
        let Some(name) = name else { return Ok(num) };
        let name = self.name_at(name);
        let groups = &mut self.names.groups[name as usize];
        let (named, own) = self.name_of[num];
        if own == name {
            // It has it from another alternative.
            return Ok(num);
        }
        // As PCRE2 looks through the names given so far: one of these ends the search.
        if own != END && (groups.is_empty() || named < self.first_given[name as usize]) {
            return err("different names for subpatterns of the same number are not allowed", self.pos);
        }
        if !groups.is_empty() && !self.scope.dupnames {
            return err("two named subpatterns have the same name (PCRE2_DUPNAMES not set)", self.pos);
        }
        if own == END {
            self.name_of[num] = (self.given, name);
        } else if !self.also.insert((num as u32, name)) {
            return Ok(num);
        }
        if groups.is_empty() {
            self.first_given[name as usize] = self.given;
        }
        groups.push(num as u32);
        self.given += 1;
        Ok(num)
    }

    /// Where the groups of a name are, or will be.
    fn name_at(&mut self, name: Vec<u8>) -> u32 {
        let next = self.names.groups.len() as u32;
        let at = *self.names.by_name.entry(name).or_insert(next);
        if at == next {
            self.names.groups.push(Vec::new());
            self.first_given.push(END);
        }
        at
    }

    fn name(&mut self, close: char) -> Result<Vec<u8>, Error> {
        let start = self.pos;
        let mut length = 0;
        while let Some(c) = self.peek() {
            if c == close as u32 {
                break;
            }
            if !is_word(c) && !(self.opts.unicode && char::from_u32(c).is_some_and(char::is_alphanumeric)) {
                return err("syntax error in subpattern name (missing terminator?)", self.pos);
            }
            self.bump();
            length += 1;
            if length > LONGEST_NAME {
                return err("subpattern name is too long (maximum 128 code units)", self.pos);
            }
        }
        let name = self.src[start..self.pos].to_vec();
        if !self.is(close) {
            return err("syntax error in subpattern name (missing terminator?)", self.pos);
        }
        self.pos += 1;
        match name.first() {
            None => err("subpattern name expected", start),
            Some(c) if c.is_ascii_digit() => err("subpattern name must start with a non-digit", start),
            _ => Ok(name),
        }
    }

    /// The groups of the name that ends with `close`.
    fn named(&mut self, close: char) -> Result<Named, Error> {
        let name = self.name(close)?;
        Ok(Named::Groups(self.name_at(name)))
    }

    fn group(&mut self, start: usize) -> Result<Option<Id>, Error> {
        // PCRE2 alpha syntax for assertions and atomic groups.
        if self.is('*') {
            return self.star_group(start);
        }
        if !self.is('?') {
            let kind = if self.scope.no_auto_capture { Opened::Plain } else { Opened::Capture(self.new_group(None)?) };
            return self.open(kind, start, self.scope);
        }
        self.pos += 1; // '?'
        let Some(c) = self.peek() else {
            return err("missing closing parenthesis", start);
        };
        let ch = char::from_u32(c).unwrap_or('\0');
        let kind = match ch {
            ':' => Opened::Plain,
            '|' => {
                self.parsed.resets = true;
                Opened::Reset { base: self.next_group, high: self.next_group }
            }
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
                return self.named_capture(if ch == '<' { '>' } else { '\'' }, start);
            }
            'P' => {
                self.pos += 1;
                return if self.eat("<") {
                    self.named_capture('>', start)
                } else if self.eat("=") {
                    let to = self.named(')')?;
                    Ok(Some(self.backref(to)))
                } else if self.eat(">") {
                    let to = self.named(')')?;
                    Ok(Some(self.refer(Node::Call(to))))
                } else {
                    err("unrecognized character after (?P", self.pos)
                };
            }
            '&' => {
                self.pos += 1;
                let to = self.named(')')?;
                return Ok(Some(self.refer(Node::Call(to))));
            }
            'R' if self.at(self.pos + 1) == Some(')' as u32) => {
                self.pos += 2;
                return Ok(Some(self.add(Node::Call(Named::Group(0)))));
            }
            '0'..='9' | '+' | '-' if self.is_numeric_call()? => {
                let at = self.pos;
                let n = self.relative_number(at)?;
                self.pos += 1;
                return Ok(Some(self.refer(Node::Call(Named::Group(n)))));
            }
            '(' => {
                self.pos += 1;
                return self.conditional(start);
            }
            'C' => {
                return err(
                    "callouts are not supported by this regular expression engine",
                    start,
                )
            }
            _ => return self.option_group(start),
        };
        self.pos += 1;
        self.open(kind, start, self.scope)
    }

    fn backref(&mut self, to: Named) -> Id {
        let caseless = self.scope.caseless;
        self.refer(Node::Backref { to, caseless })
    }

    fn is_numeric_call(&self) -> Result<bool, Error> {
        let from = self.pos + usize::from(self.is('+') || self.is('-'));
        Ok(self.number(from, 10)?.is_some_and(|(_, end)| self.src.get(end) == Some(&b')')))
    }

    /// `N`, `+N` or `-N` at the cursor, resolved to an absolute group number.
    fn relative_number(&mut self, at: usize) -> Result<u32, Error> {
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
        let Some((v, end)) = self.number(self.pos, 10)? else {
            return err("a numbered reference must not be zero", at);
        };
        self.pos = end;
        let group = |n: usize| u32::try_from(n).unwrap_or(END - 1);
        match sign {
            0 => Ok(v),
            1 => {
                if v == 0 {
                    return err("a numbered reference must not be zero", at);
                }
                let n = self.next_group.saturating_add(v as usize - 1);
                self.pending_forward.push((n, at));
                Ok(group(n))
            }
            _ => {
                if v == 0 || v as usize > self.opened {
                    return err("reference to non-existent subpattern", at);
                }
                Ok(group(self.next_group - v as usize))
            }
        }
    }

    fn named_capture(&mut self, close: char, start: usize) -> Result<Option<Id>, Error> {
        let name = self.name(close)?;
        let num = self.new_group(Some(name))?;
        self.open(Opened::Capture(num), start, self.scope)
    }

    fn star_group(&mut self, start: usize) -> Result<Option<Id>, Error> {
        self.pos += 1; // '*'
        let mut name = String::new();
        while let Some(c) = self.peek() {
            // None has more letters.
            if c == ')' as u32 || c == ':' as u32 || name.len() > 20 {
                break;
            }
            name.push(char::from_u32(c).unwrap_or('?'));
            self.bump();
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
                    start,
                ),
                "" => err("quantifier does not follow a repeatable item", start + 1),
                _ => err(
                    "(*VERB) not recognized or malformed (not supported by this regular expression engine)",
                    start,
                ),
            };
        }
        if !self.eat(":") {
            return err("(*VERB) not recognized or malformed", start);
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
                    start,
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
                start,
            );
        } else if self.is('<') || self.is('\'') {
            let close = if self.is('<') { '>' } else { '\'' };
            self.pos += 1;
            let to = self.named(close)?;
            if !self.eat(")") {
                return err("malformed number or name after (?(", self.pos);
            }
            to
        } else if self.peek().is_some_and(|c| c == '+' as u32 || c == '-' as u32 || is_digit(c)) {
            let at = self.pos;
            let n = self.relative_number(at)?;
            if !self.eat(")") {
                return err("malformed number or name after (?(", self.pos);
            }
            if n == 0 {
                return err("a numbered reference must not be zero", at);
            }
            Named::Group(n)
        } else {
            // Bare name: (?(name)...)
            self.named(')')?
        };
        self.open(Opened::Branches(Cond::Group(target)), start, self.scope)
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
        // Each may be there as often as it likes.
        for _ in 0..LONGEST {
            let Some(c) = self.bump() else {
                return err("missing closing parenthesis", start);
            };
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
                        self.pos - 1,
                    );
                }
            }
        }
        err(TOO_LARGE, start)
    }

    fn escape(&mut self, start: usize) -> Result<Option<Id>, Error> {
        let Some(c) = self.bump() else {
            return err("\\ at end of pattern", start);
        };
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
                    return err("\\K is not allowed in lookaround assertions", self.pos);
                }
                Node::Keep
            }
            'R' => Node::LineBreak,
            'N' if self.is('{') => {
                return err("\\N{U+dddd} is supported only in Unicode (UTF) mode", start)
            }
            'N' => return self.not_newline().map(Some),
            'X' => {
                return err(
                    "\\X (extended grapheme cluster) is not supported by this regular expression engine",
                    start,
                )
            }
            'C' => {
                if self.opts.unicode {
                    return err("\\C is not allowed in a lookbehind assertion in UTF-8 mode", start);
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
                    _ => return err("\\k is not followed by a braced, angle-bracketed, or quoted name", start),
                };
                self.pos += 1;
                let to = self.named(close)?;
                return Ok(Some(self.backref(to)));
            }
            '1'..='9' => {
                // Back-reference, or octal for 10+ when that many groups do not exist yet
                // (and the digits are octal).
                let s = self.pos - 1;
                let (v, end) = self.number(s, 10)?.expect("a digit");
                if v < 10 || v as usize <= self.max_group.max(self.next_group - 1) {
                    self.pos = end;
                    return Ok(Some(self.backref(Named::Group(v))));
                }
                self.pos = s;
                let c = self.octal(3, start)?;
                return self.char(c).map(Some);
            }
            _ if ch.is_ascii_alphanumeric() => {
                return err("unrecognized character follows \\", start + 1)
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
                    return err(MALFORMED, start);
                }
                self.pos += 1;
                Named::Group(n)
            } else {
                self.named(close)?
            };
            return Ok(self.refer(Node::Call(target)));
        }
        let braced = self.eat("{");
        let at = self.pos;
        if numeric(self) {
            if self.is('+') {
                return err(MALFORMED, start);
            }
            let n = self.relative_number(at)?;
            if n == 0 {
                return err("a numbered reference must not be zero", at);
            }
            if braced && !self.eat("}") {
                return err(MALFORMED, start);
            }
            return Ok(self.backref(Named::Group(n)));
        }
        if braced {
            let to = self.named('}')?;
            return Ok(self.backref(to));
        }
        err(MALFORMED, start)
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
                start,
            );
        }
        if self.opts.unicode && (0xd800..=0xdfff).contains(&v) {
            return err(
                "disallowed Unicode code point (>= 0xd800 && <= 0xdfff)",
                start,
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
                    return err("missing opening brace after \\o", start);
                }
                let digits = self.number(self.pos, 8)?;
                self.pos = digits.map_or(self.pos, |own| own.1);
                if digits.is_none() || !self.eat("}") {
                    return err("non-octal character in \\o{} (closing brace missing?)", start);
                }
                let v = digits.expect("there are some").0;
                self.check_cp(v, start)?
            }
            'x' => {
                let v = if self.eat("{") {
                    let digits = self.number(self.pos, 16)?;
                    self.pos = digits.map_or(self.pos, |own| own.1);
                    if digits.is_none() || !self.eat("}") {
                        return err("non-hex character in \\x{} (closing brace missing?)", start);
                    }
                    digits.expect("there are some").0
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
                    return err("\\c at end of pattern", start);
                };
                if !(0x20..0x7f).contains(&c) {
                    return err(
                        "\\c must be followed by a printable ASCII character",
                        start,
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
                self.bump();
                // PCRE2 reads no more.
                if name.len() > 49 {
                    return err("malformed \\P or \\p sequence", self.pos);
                }
            }
            if !self.eat("}") {
                return err("malformed \\P or \\p sequence", start);
            }
        } else {
            match self.peek().and_then(char::from_u32) {
                Some(c) if c.is_ascii_alphabetic() => {
                    self.pos += 1;
                    name.push(c);
                }
                _ => return err("malformed \\P or \\p sequence", start),
            }
        }
        let (negated, name) = match name.strip_prefix('^') {
            Some(rest) => (!negated, rest),
            None => (negated, name.as_str()),
        };
        if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '&') {
            return err("unknown property after \\P or \\p", self.pos);
        }
        // Letters of one case are those of any where case does not matter.
        let name = if self.scope.caseless && ["Lu", "Ll", "Lt"].contains(&name) { "L&" } else { name };
        let key = format!("{}{}", if negated { 'P' } else { 'p' }, name.replace('_', "").to_ascii_lowercase());
        let ranges = self.named_set(key, || {
            let ranges = chars::pcre_property(name)?;
            Some(if negated { chars::others(&ranges, LAST) } else { ranges })
        })?;
        ranges.map_or_else(|| err("unknown property after \\P or \\p", self.pos), Ok)
    }

    /// Reads on in a class; the set when it ends.
    fn class(&mut self, mut own: Box<Class>) -> Result<Result<Id, Box<Class>>, Error> {
        let upto = self.pos + PART;
        while self.pos < upto {
            if self.scope.extended_more && !own.quoted && (self.is(' ') || self.is('\t')) {
                self.pos += 1;
                continue;
            }
            if self.eat("\\E") {
                own.quoted = false;
                continue;
            }
            let Some(c) = self.peek() else {
                return err("missing terminating ] for character class", self.src.len());
            };
            if !own.quoted && self.eat("\\Q") {
                own.quoted = true;
                continue;
            }
            if c == ']' as u32 && !own.first && !own.quoted {
                self.pos += 1;
                return self.classed(*own).map(Ok);
            }
            own.first = false;
            if c == '[' as u32 && !own.quoted {
                if let Some(chars) = self.posix_class(own.start)? {
                    self.include(&mut own, &chars);
                    continue;
                }
            }
            let at = self.pos;
            let lo = match self.class_atom(own.start, &mut own.quoted)? {
                Escaped::Char(lo) => lo,
                Escaped::Chars(chars) => {
                    self.include(&mut own, &chars);
                    continue;
                }
            };
            // Range?
            for _ in 0..LONGEST {
                if !self.eat("\\E") {
                    break;
                }
                own.quoted = false;
            }
            let range = !own.quoted && self.is('-') && self.src.get(self.pos + 1).is_some_and(|&c| c != b']');
            let mut hi = lo;
            if range && !self.posix_at(self.pos + 1) {
                self.pos += 1;
                if self.eat("\\Q") {
                    own.quoted = true;
                }
                hi = match self.class_atom(own.start, &mut own.quoted)? {
                    Escaped::Char(hi) if lo > hi => return err("range out of order in character class", at),
                    Escaped::Char(hi) => hi,
                    Escaped::Chars(_) => return err("invalid range in character class", at),
                };
            }
            own.letters.add((lo, hi));
            if own.letters.len() > MAX_SET {
                return err(TOO_LARGE, 0);
            }
        }
        Ok(Err(own))
    }

    /// Adds what an escape or a name stands for to a class.
    fn include(&mut self, own: &mut Class, chars: &SharedRanges) {
        if own.added.insert(chars.as_ptr().addr()) {
            chars.iter().for_each(|&range| own.sets.add(range));
            self.work += chars.len();
        }
    }

    /// The set of a class.
    fn classed(&mut self, own: Class) -> Result<Id, Error> {
        let (mut ranges, sets) = (own.letters.finish(), own.sets.finish());
        if self.scope.caseless {
            chars::fold(&mut ranges, self.unicode_case());
        }
        // As PCRE has it, `[^\n]` is not one.
        let other = own.negated && sets.is_empty() && matches!(ranges[..], [(a, b)] if a == b);
        self.parsed.newline |= !other && ranges.iter().any(|&(a, b)| [a, b].iter().any(|&c| c == 0x0A || c == 0x0D));
        chars::add(&mut ranges, sets);
        let last = self.opts.last();
        let ranges = if own.negated { chars::others(&ranges, last) } else { chars::common(&ranges, &[(0, last)]) };
        self.set(ranges)
    }

    fn posix_at(&self, i: usize) -> bool {
        matches!(self.src.get(i..i + 2), Some(b"[:" | b"[." | b"[="))
    }

    fn posix_class(&mut self, start: usize) -> Result<Option<SharedRanges>, Error> {
        if !self.posix_at(self.pos) {
            return Ok(None);
        }
        let kind = self.src[self.pos + 1];
        let mut i = self.pos + 2;
        let neg = self.src.get(i) == Some(&b'^');
        if neg {
            i += 1;
        }
        let s = i;
        while self.src.get(i).is_some_and(u8::is_ascii_lowercase) {
            i += 1;
            if i - s > LONGEST {
                return err(TOO_LARGE, s);
            }
        }
        if self.src.get(i) != Some(&kind) || self.src.get(i + 1) != Some(&b']') {
            return Ok(None);
        }
        if kind != b':' {
            return err("POSIX collating elements are not supported", start);
        }
        let name: String = self.src[s..i].iter().copied().map(char::from).collect();
        let ucp = self.opts.ucp;
        // Letters of one case are those of any where case does not matter, but not those of Unicode.
        let name = if self.scope.caseless && !ucp && ["lower", "upper"].contains(&name.as_str()) { "alpha".into() } else { name };
        let ranges = self.named_set(format!("[:{}{name}", if neg { "^" } else { "" }), || {
            let ranges = chars::posix(&name, ucp)?;
            Some(if neg { chars::others(&ranges, LAST) } else { ranges })
        })?;
        if ranges.is_none() {
            return err("unknown POSIX class name", self.pos);
        }
        self.pos = i + 2;
        Ok(ranges)
    }

    fn class_atom(&mut self, start: usize, quoted: &mut bool) -> Result<Escaped, Error> {
        let Some(c) = self.bump() else {
            return err("missing terminating ] for character class", start);
        };
        if c != '\\' as u32 || *quoted {
            return Ok(Escaped::Char(c));
        }
        let at = self.pos - 1;
        let Some(e) = self.bump() else {
            return err("\\ at end of pattern", at);
        };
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
                at,
            ),
            _ if ch.is_ascii_alphanumeric() => {
                err("unrecognized character follows \\", at + 1)
            }
            _ => Ok(Escaped::Char(e)),
        }
    }
}

/// What one or the other matches.
fn either(a: Extent, b: Extent) -> Extent {
    Extent { min: a.min.min(b.min), max: a.max.max(b.max), captures: a.captures | b.captures, refers: a.refers | b.refers }
}
