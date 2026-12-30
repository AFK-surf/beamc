//! PCRE2 front end for `re`: parses OTP/PCRE2 pattern syntax into an AST ([`Node`]),
//! numbers capture groups the way PCRE2 does (branch reset `(?|...)`, duplicate names
//! `(?J)`/`dupnames`, `no_auto_capture`/`(?n)`), resolves the option-dependent meaning of
//! `.`, `^`, `$`, `\Z`, `\R`, `\N`, `\h`, `\v`, `\w`, `\d`, `\s` (newline convention,
//! `dotall`, `multiline`, `dollar_endonly`, `ucp`, `bsr_*`, `ungreedy`, `extended`), and
//! emits the pattern for the engines (`regex_automata::meta`, else `fancy_regex`) together with a
//! map from PCRE group numbers to engine groups.
//!
//! Constructs the engines cannot execute with PCRE semantics (`\X`, callouts, `(*THEN)`,
//! `(*MARK)`, recursion conditions, ...) are rejected with a compile error instead of
//! being passed through to a different meaning: a pattern either matches like PCRE or
//! does not compile.

use std::fmt::Write as _;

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

fn err<T>(msg: &str, offset: usize) -> Result<T, Error> {
    Err(Error {
        msg: msg.to_string(),
        offset,
    })
}

/// A reference to a group by number (absolute, already resolved) or name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Target {
    Num(usize),
    Name(String),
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cond {
    /// Group `Target` has been set.
    Group(Target),
    /// A look-around assertion.
    Assert(Look, Box<Node>),
    /// `(?(DEFINE)...)`.
    Define,
}

/// One class member.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClassItem {
    Char(u32),
    Range(u32, u32),
    /// Engine class text for a shorthand or property (`0-9`, `\p{L}`, `[:alpha:]`).
    Raw(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Node {
    Empty,
    /// A literal code point (latin-1 byte value without `unicode`).
    Char(u32),
    /// Any character except a newline (per the newline convention), or anything with
    /// `dotall` (resolved at parse time from the option in effect).
    Dot {
        dotall: bool,
    },
    /// `\N`: never a newline.
    NotNewline,
    Class {
        negated: bool,
        items: Vec<ClassItem>,
    },
    /// Engine text of a zero-width or single-character escape that needs no rewriting
    /// (`\b`, `\B`, `\A`, `\z`, `\G`, `\K`, `\p{..}`, `\P{..}`).
    Raw(String),
    /// `^` (`multiline` resolved at parse time).
    Caret {
        multiline: bool,
    },
    /// `$` (`multiline` / `dollar_endonly` resolved at parse time).
    Dollar {
        multiline: bool,
        endonly: bool,
    },
    /// `\Z`.
    EndZ,
    /// `\R`.
    LineBreak,
    Seq(Vec<Node>),
    Alt(Vec<Node>),
    /// Capturing group with its PCRE number (and name).
    Capture {
        num: usize,
        name: Option<String>,
        body: Box<Node>,
    },
    /// Non-capturing group; `caseless` is `Some` for `(?i:...)` / `(?-i:...)`.
    Group {
        caseless: Option<bool>,
        body: Box<Node>,
    },
    Atomic(Box<Node>),
    Look(Look, Box<Node>),
    /// Unscoped `(?i)` / `(?-i)` switch for the rest of the enclosing group.
    SetCaseless(bool),
    Repeat {
        body: Box<Node>,
        min: u32,
        max: Option<u32>,
        kind: RepeatKind,
    },
    Backref(Target),
    /// Subroutine call / recursion (`(?R)` is group 0).
    Call(Target),
    Conditional {
        cond: Cond,
        yes: Box<Node>,
        no: Box<Node>,
    },
    /// `(*FAIL)`, `(*ACCEPT)`, `(*COMMIT)`, `(*SKIP)`, `(*PRUNE)`.
    Verb(&'static str),
}

/// The parse result: AST plus group numbering.
#[derive(Debug, Clone)]
pub struct Parsed {
    pub ast: Node,
    pub weight: usize,
    /// Highest PCRE group number.
    pub groups: usize,
    /// `(name, number)` in definition order (duplicates allowed with `dupnames`).
    pub names: Vec<(String, usize)>,
    pub opts: Options,
}

/// Engine pattern text and how its groups map back to PCRE groups.
#[derive(Debug, Clone)]
pub struct Emitted {
    /// Pattern for the `regex` engine.
    pub text: String,
    /// The same pattern for `fancy_regex` (differs only in ASCII word boundaries).
    pub fancy_text: String,
    /// `group_map[n]` = engine groups that carry PCRE group `n` (index 0 unused).
    pub group_map: Vec<Vec<usize>>,
    /// Number of engine capture groups (without group 0).
    pub engine_groups: usize,
    /// The pattern ends with a top-level `$` / `\Z` emitted as `(NL?)\z` so the fast
    /// engine can run it; the extra last engine group holds the excluded newline.
    pub final_newline: bool,
    /// Needs `fancy_regex` (look-around, backreferences, atomic groups, ...).
    pub needs_fancy: bool,
}

// ------------------------------------------------------------------------------------------
// Parser
// ------------------------------------------------------------------------------------------

/// Maximum group nesting depth (PCRE2's default `parens_nest_limit` is 250).
const MAX_DEPTH: usize = 250;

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

struct Parser<'a> {
    src: &'a [u32],
    /// Byte offset in the original source of each code point (for error offsets).
    offsets: Vec<usize>,
    pos: usize,
    opts: Options,
    scope: Scope,
    next_group: usize,
    max_group: usize,
    names: Vec<(String, usize)>,
    /// PCRE numbers of groups opened so far, in order (for relative references).
    opened: Vec<usize>,
    depth: usize,
    /// Relative references are resolved at parse time; forward relative calls `(?+1)`
    /// need the number of groups seen.
    pending_forward: Vec<(usize, usize)>,
}

/// Bound the source, AST, and engine text separately. A short source can expand
/// substantially through repetitions, rewrites, or inlined subroutine calls.
pub const MAX_SOURCE: usize = 1 << 18;
const MAX_AST_WEIGHT: usize = 1 << 18;

/// Parses `src` (UTF-8 with `unicode`, else latin-1 bytes).
pub fn parse(src: &[u8], mut opts: Options) -> Result<Parsed, Error> {
    if src.len() > MAX_SOURCE {
        return err(TOO_LARGE, MAX_SOURCE);
    }
    let (cps, offsets): (Vec<u32>, Vec<usize>) = if opts.unicode {
        let s = std::str::from_utf8(src).map_err(|e| Error {
            msg: "UTF-8 error: illegal byte sequence".to_string(),
            offset: e.valid_up_to(),
        })?;
        s.char_indices().map(|(i, c)| (c as u32, i)).unzip()
    } else {
        src.iter()
            .enumerate()
            .map(|(i, &b)| (u32::from(b), i))
            .unzip()
    };
    // Leading option-setting verbs: (*UTF), (*CR), (*LIMIT_MATCH=n), ...
    let mut pos = 0;
    while starts(&cps, pos, "(*") {
        let Some(len) = cps[pos..].iter().position(|&c| c == ')' as u32) else {
            break;
        };
        let name: String = cps[pos + 2..pos + len]
            .iter()
            .filter_map(|&c| char::from_u32(c))
            .collect();
        let known = match name.as_str() {
            "UTF" | "UTF8" => {
                if !opts.unicode {
                    // The source was decoded as latin-1; PCRE would decode it as UTF-8.
                    return reparse_utf(src, opts);
                }
                true
            }
            "UCP" => {
                opts.ucp = true;
                true
            }
            "CR" => set_nl(&mut opts, Newline::Cr),
            "LF" => set_nl(&mut opts, Newline::Lf),
            "CRLF" => set_nl(&mut opts, Newline::CrLf),
            "ANYCRLF" => set_nl(&mut opts, Newline::AnyCrLf),
            "ANY" => set_nl(&mut opts, Newline::Any),
            "NUL" => set_nl(&mut opts, Newline::Nul),
            "BSR_ANYCRLF" => {
                opts.bsr_anycrlf = true;
                true
            }
            "BSR_UNICODE" => {
                opts.bsr_anycrlf = false;
                true
            }
            "NO_START_OPT" | "NO_AUTO_POSSESS" | "NO_DOTSTAR_ANCHOR" | "NO_JIT" | "NOTEMPTY"
            | "NOTEMPTY_ATSTART" => true,
            n if n.starts_with("LIMIT_MATCH=")
                || n.starts_with("LIMIT_RECURSION=")
                || n.starts_with("LIMIT_DEPTH=")
                || n.starts_with("LIMIT_HEAP=") =>
            {
                true
            }
            _ => false,
        };
        if !known {
            break;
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
    let mut p = Parser {
        src: &cps,
        offsets,
        pos,
        opts,
        scope,
        next_group: 1,
        max_group: 0,
        names: Vec::new(),
        opened: Vec::new(),
        depth: 0,
        pending_forward: Vec::new(),
    };
    let ast = p.alternation()?;
    if p.pos < p.src.len() {
        // Only an unmatched `)` stops the top-level alternation early.
        return err("unmatched closing parenthesis", p.off(p.pos));
    }
    for &(num, at) in &p.pending_forward {
        if num > p.max_group {
            return err("reference to non-existent subpattern", at);
        }
    }
    // Every numeric reference must name an existing group.
    check_refs(&ast, p.max_group, &p.names)?;
    let mut opts = p.opts;
    opts.dupnames = p.scope.dupnames || opts.dupnames;
    let weight = node_weight(&ast);
    if weight > MAX_AST_WEIGHT {
        return err(TOO_LARGE, src.len());
    }
    let mut budget = MAX_REWRITE_WEIGHT.min(MAX_AST_WEIGHT - weight);
    let max_rewrite = budget;
    let ast = final_empty_iteration(&ast, &mut budget)?;
    Ok(Parsed {
        ast,
        weight: weight + max_rewrite - budget,
        groups: p.max_group,
        names: p.names,
        opts,
    })
}

fn reparse_utf(src: &[u8], mut opts: Options) -> Result<Parsed, Error> {
    opts.unicode = true;
    parse(src, opts)
}

fn set_nl(opts: &mut Options, nl: Newline) -> bool {
    opts.newline = nl;
    true
}

fn starts(src: &[u32], pos: usize, lit: &str) -> bool {
    (pos..)
        .zip(lit.chars())
        .all(|(i, c)| src.get(i) == Some(&(c as u32)))
}

fn check_refs(node: &Node, max: usize, names: &[(String, usize)]) -> Result<(), Error> {
    let bad = |t: &Target, call: bool| match t {
        Target::Num(n) => *n > max || (*n == 0 && !call),
        Target::Name(n) => !names.iter().any(|(k, _)| k == n),
    };
    // Iterative walk (no recursion over arbitrary pattern depth).
    let mut stack = vec![node];
    while let Some(n) = stack.pop() {
        match n {
            Node::Backref(t) if bad(t, false) => {
                return err("reference to non-existent subpattern", 0)
            }
            Node::Call(t) if bad(t, true) => return err("reference to non-existent subpattern", 0),
            Node::Conditional { cond, yes, no } => {
                if let Cond::Group(t) = cond {
                    if bad(t, false) {
                        return err("reference to non-existent subpattern", 0);
                    }
                }
                if let Cond::Assert(_, b) = cond {
                    stack.push(b);
                }
                stack.push(yes);
                stack.push(no);
            }
            Node::Seq(v) | Node::Alt(v) => stack.extend(v.iter()),
            Node::Capture { body, .. }
            | Node::Group { body, .. }
            | Node::Atomic(body)
            | Node::Look(_, body)
            | Node::Repeat { body, .. } => stack.push(body),
            _ => {}
        }
    }
    Ok(())
}

fn is_word(c: u32) -> bool {
    char::from_u32(c).is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
}

impl Parser<'_> {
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
        starts(self.src, self.pos, lit)
    }
    fn eat(&mut self, lit: &str) -> bool {
        if self.starts(lit) {
            self.pos += lit.chars().count();
            true
        } else {
            false
        }
    }

    /// Skips whitespace and `#` comments in extended mode, and `(?#...)` comments.
    fn skip_trivia(&mut self) -> Result<(), Error> {
        loop {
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

    fn alternation(&mut self) -> Result<Node, Error> {
        let mut alts = vec![self.sequence()?];
        while self.is('|') {
            self.pos += 1;
            alts.push(self.sequence()?);
        }
        Ok(if alts.len() == 1 {
            alts.pop().unwrap_or(Node::Empty)
        } else {
            Node::Alt(alts)
        })
    }

    /// Alternation inside a branch-reset group: each alternative restarts numbering.
    fn branch_reset(&mut self) -> Result<Node, Error> {
        let base = self.next_group;
        let mut high = base;
        let mut alts = Vec::new();
        loop {
            self.next_group = base;
            alts.push(self.sequence()?);
            high = high.max(self.next_group);
            if self.is('|') {
                self.pos += 1;
            } else {
                break;
            }
        }
        self.next_group = high;
        Ok(Node::Alt(alts))
    }

    fn sequence(&mut self) -> Result<Node, Error> {
        let saved = self.scope;
        let mut items = Vec::new();
        loop {
            self.skip_trivia()?;
            match self.peek() {
                None => break,
                Some(c) if c == '|' as u32 || c == ')' as u32 => break,
                _ => {}
            }
            let start = self.pos;
            let atom = self.atom()?;
            let atom = self.quantifier(atom, start)?;
            if let Node::Seq(v) = atom {
                items.extend(v);
            } else if atom != Node::Empty {
                items.push(atom);
            }
        }
        // Unscoped option settings end with the alternative's group, but they apply to
        // the following alternatives of the same group too (PCRE semantics); the caller
        // restores the scope when the group closes.
        let _ = saved;
        Ok(match items.len() {
            0 => Node::Empty,
            1 => items.pop().unwrap_or(Node::Empty),
            _ => Node::Seq(items),
        })
    }

    fn quantifier(&mut self, atom: Node, start: usize) -> Result<Node, Error> {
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
            Some(c) if c == '{' as u32 => match self.braces() {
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
        if matches!(atom, Node::Empty)
            || matches!(atom, Node::SetCaseless(_) | Node::Verb(_))
            || self.pos == start + 1 && at == start
        {
            return err("quantifier does not follow a repeatable item", self.off(at));
        }
        let mut kind = if self.scope.ungreedy {
            RepeatKind::Lazy
        } else {
            RepeatKind::Greedy
        };
        if self.is('?') {
            self.pos += 1;
            kind = if self.scope.ungreedy {
                RepeatKind::Greedy
            } else {
                RepeatKind::Lazy
            };
        } else if self.is('+') {
            self.pos += 1;
            kind = RepeatKind::Possessive;
        }
        let atom = Node::Repeat {
            body: Box::new(atom),
            min,
            max,
            kind,
        };
        // A quantifier cannot itself be quantified (`a**`); stacking would also let
        // the AST nest without bound.
        self.skip_trivia()?;
        let again = match self.peek() {
            Some(c) if c == '*' as u32 || c == '+' as u32 || c == '?' as u32 => true,
            Some(c) if c == '{' as u32 => self.braces().is_some(),
            _ => false,
        };
        if again {
            return err(
                "quantifier does not follow a repeatable item",
                self.off(self.pos),
            );
        }
        Ok(atom)
    }

    /// `{n}`, `{n,}`, `{n,m}` (and PCRE2 10.43's `{,m}`); `None` if not a quantifier
    /// (then `{` is a literal).
    fn braces(&self) -> Option<(u32, Option<u32>, usize)> {
        let mut i = self.pos + 1;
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
            return min.map(|m| (m, Some(m), i + 1 - self.pos));
        }
        if self.at(i) != Some(',' as u32) {
            return None;
        }
        i += 1;
        let max = num(&mut i);
        if self.at(i) != Some('}' as u32) || (min.is_none() && max.is_none()) {
            return None;
        }
        Some((min.unwrap_or(0), max, i + 1 - self.pos))
    }

    fn atom(&mut self) -> Result<Node, Error> {
        let start = self.pos;
        let Some(c) = self.peek() else {
            return Ok(Node::Empty);
        };
        self.pos += 1;
        let ch = char::from_u32(c).unwrap_or('\u{fffd}');
        Ok(match ch {
            '(' => self.group(start)?,
            '[' => self.class(start)?,
            '.' => Node::Dot {
                dotall: self.scope.dotall,
            },
            '^' => Node::Caret {
                multiline: self.scope.multiline,
            },
            '$' => Node::Dollar {
                multiline: self.scope.multiline,
                endonly: self.opts.dollar_endonly,
            },
            '\\' => self.escape(start)?,
            '*' | '+' | '?' => {
                return err(
                    "quantifier does not follow a repeatable item",
                    self.off(start),
                )
            }
            '{' if self.braces_at(start).is_some() => {
                return err(
                    "quantifier does not follow a repeatable item",
                    self.off(start),
                )
            }
            _ => Node::Char(c),
        })
    }

    fn braces_at(&self, at: usize) -> Option<()> {
        let saved = Parser { ..self.shallow() };
        let mut p = saved;
        p.pos = at;
        p.braces().map(|_| ())
    }

    fn shallow(&self) -> Parser<'_> {
        Parser {
            src: self.src,
            offsets: Vec::new(),
            pos: self.pos,
            opts: self.opts,
            scope: self.scope,
            next_group: 0,
            max_group: 0,
            names: Vec::new(),
            opened: Vec::new(),
            depth: 0,
            pending_forward: Vec::new(),
        }
    }

    fn new_group(&mut self, name: Option<String>, at: usize) -> Result<usize, Error> {
        let num = self.next_group;
        if num > 65535 {
            return err("too many capturing groups (maximum 65535)", self.off(at));
        }
        self.next_group += 1;
        self.max_group = self.max_group.max(num);
        self.opened.push(num);
        if let Some(name) = name {
            if name.len() > 32 {
                return err(
                    "subpattern name is too long (maximum 32 code units)",
                    self.off(at),
                );
            }
            match self.names.iter().find(|(n, _)| *n == name) {
                Some((_, existing)) if *existing != num && !self.scope.dupnames => {
                    return err(
                        "two named subpatterns have the same name (PCRE2_DUPNAMES not set)",
                        self.off(at),
                    );
                }
                Some((_, existing)) if *existing == num => {}
                _ => self.names.push((name, num)),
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

    fn close(&mut self, open_at: usize) -> Result<(), Error> {
        self.skip_trivia()?;
        if self.is(')') {
            self.pos += 1;
            Ok(())
        } else {
            err(
                "missing closing parenthesis",
                self.off(self.src.len().max(open_at)),
            )
        }
    }

    /// Body of a group with its own option scope.
    fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return err(
                "parentheses are too deeply nested (stack check)",
                self.off(self.pos),
            );
        }
        let saved = self.scope;
        let r = f(self);
        self.scope = saved;
        self.depth -= 1;
        r
    }

    fn group(&mut self, start: usize) -> Result<Node, Error> {
        // PCRE2 alpha syntax for assertions and atomic groups.
        if self.is('*') {
            return self.star_group(start);
        }
        if !self.is('?') {
            let capture = !self.scope.no_auto_capture;
            let num = if capture {
                Some(self.new_group(None, start)?)
            } else {
                None
            };
            let body = self.scoped(|p| p.alternation())?;
            self.close(start)?;
            return Ok(match num {
                Some(num) => Node::Capture {
                    num,
                    name: None,
                    body: Box::new(body),
                },
                None => Node::Group {
                    caseless: None,
                    body: Box::new(body),
                },
            });
        }
        self.pos += 1; // '?'
        let Some(c) = self.peek() else {
            return err("missing closing parenthesis", self.off(start));
        };
        let ch = char::from_u32(c).unwrap_or('\0');
        match ch {
            ':' => {
                self.pos += 1;
                let body = self.scoped(|p| p.alternation())?;
                self.close(start)?;
                Ok(Node::Group {
                    caseless: None,
                    body: Box::new(body),
                })
            }
            '|' => {
                self.pos += 1;
                let body = self.scoped(|p| p.branch_reset())?;
                self.close(start)?;
                Ok(Node::Group {
                    caseless: None,
                    body: Box::new(body),
                })
            }
            '>' => {
                self.pos += 1;
                let body = self.scoped(|p| p.alternation())?;
                self.close(start)?;
                Ok(Node::Atomic(Box::new(body)))
            }
            '=' | '!' => {
                self.pos += 1;
                let look = if ch == '=' {
                    Look::Ahead
                } else {
                    Look::NegAhead
                };
                let body = self.scoped(|p| p.alternation())?;
                self.close(start)?;
                Ok(Node::Look(look, Box::new(body)))
            }
            '<' if matches!(self.at(self.pos + 1), Some(x) if x == '=' as u32 || x == '!' as u32) =>
            {
                let neg = self.at(self.pos + 1) == Some('!' as u32);
                self.pos += 2;
                let body = self.scoped(|p| p.alternation())?;
                self.close(start)?;
                Ok(Node::Look(
                    if neg { Look::NegBehind } else { Look::Behind },
                    Box::new(body),
                ))
            }
            '<' | '\'' => {
                self.pos += 1;
                let name = self.name(if ch == '<' { '>' } else { '\'' })?;
                self.named_capture(name, start)
            }
            'P' => {
                self.pos += 1;
                if self.eat("<") {
                    let name = self.name('>')?;
                    self.named_capture(name, start)
                } else if self.eat("=") {
                    let name = self.name(')')?;
                    Ok(Node::Backref(Target::Name(name)))
                } else if self.eat(">") {
                    let name = self.name(')')?;
                    Ok(Node::Call(Target::Name(name)))
                } else {
                    err("unrecognized character after (?P", self.off(self.pos))
                }
            }
            '&' => {
                self.pos += 1;
                let name = self.name(')')?;
                Ok(Node::Call(Target::Name(name)))
            }
            'R' if self.at(self.pos + 1) == Some(')' as u32) => {
                self.pos += 2;
                Ok(Node::Call(Target::Num(0)))
            }
            '0'..='9' | '+' | '-' if self.is_numeric_call() => {
                let at = self.pos;
                let n = self.relative_number(at)?;
                if !self.is(')') {
                    return err("closing parenthesis for (?C expected", self.off(self.pos));
                }
                self.pos += 1;
                Ok(Node::Call(Target::Num(n)))
            }
            '(' => {
                self.pos += 1;
                self.conditional(start)
            }
            'C' => err(
                "callouts are not supported by this regular expression engine",
                self.off(start),
            ),
            '#' => unreachable!("comments are skipped as trivia"),
            _ => self.option_group(start),
        }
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
                let n = self.next_group + v - 1;
                self.pending_forward.push((n, self.off(at)));
                Ok(n)
            }
            _ => {
                if v == 0 || v > self.opened.len() {
                    return err("reference to non-existent subpattern", self.off(at));
                }
                Ok(self.next_group - v)
            }
        }
    }

    fn named_capture(&mut self, name: String, start: usize) -> Result<Node, Error> {
        let num = self.new_group(Some(name.clone()), start)?;
        let body = self.scoped(|p| p.alternation())?;
        self.close(start)?;
        Ok(Node::Capture {
            num,
            name: Some(name),
            body: Box::new(body),
        })
    }

    fn star_group(&mut self, start: usize) -> Result<Node, Error> {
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
                "FAIL" | "F" => Ok(Node::Verb("FAIL")),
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
        let look = match name.as_str() {
            "pla" | "positive_lookahead" => Some(Look::Ahead),
            "nla" | "negative_lookahead" => Some(Look::NegAhead),
            "plb" | "positive_lookbehind" => Some(Look::Behind),
            "nlb" | "negative_lookbehind" => Some(Look::NegBehind),
            "atomic" => None,
            _ => {
                return err(
                    "(*VERB) not recognized or malformed (not supported by this regular expression engine)",
                    self.off(start),
                )
            }
        };
        let body = self.scoped(|p| p.alternation())?;
        self.close(start)?;
        Ok(match look {
            Some(l) => Node::Look(l, Box::new(body)),
            None => Node::Atomic(Box::new(body)),
        })
    }

    fn conditional(&mut self, start: usize) -> Result<Node, Error> {
        // Condition.
        let cond = if self.starts("?=")
            || self.starts("?!")
            || self.starts("?<=")
            || self.starts("?<!")
        {
            let look = if self.eat("?=") {
                Look::Ahead
            } else if self.eat("?!") {
                Look::NegAhead
            } else if self.eat("?<=") {
                Look::Behind
            } else {
                self.pos += 3;
                Look::NegBehind
            };
            let body = self.scoped(|p| p.alternation())?;
            self.close(start)?;
            Cond::Assert(look, Box::new(body))
        } else if self.eat("DEFINE)") {
            Cond::Define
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
            Cond::Group(Target::Name(name))
        } else if matches!(self.peek(), Some(c) if c == '+' as u32 || c == '-' as u32 || (('0' as u32)..=('9' as u32)).contains(&c))
        {
            let at = self.pos;
            let n = self.relative_number(at)?;
            if !self.eat(")") {
                return err("malformed number or name after (?(", self.off(self.pos));
            }
            if n == 0 {
                return err("a numbered reference must not be zero", self.off(at));
            }
            Cond::Group(Target::Num(n))
        } else {
            // Bare name: (?(name)...)
            let name = self.name(')')?;
            Cond::Group(Target::Name(name))
        };
        let (yes, no) = self.scoped(|p| {
            let yes = p.sequence()?;
            let no = if p.is('|') {
                p.pos += 1;
                let no = p.sequence()?;
                if p.is('|') {
                    return err(
                        "conditional subpattern contains more than two branches",
                        p.off(p.pos),
                    );
                }
                no
            } else {
                Node::Empty
            };
            Ok((yes, no))
        })?;
        if matches!(cond, Cond::Define) && no != Node::Empty {
            return err(
                "DEFINE subpattern contains more than one branch",
                self.off(start),
            );
        }
        self.close(start)?;
        Ok(Node::Conditional {
            cond,
            yes: Box::new(yes),
            no: Box::new(no),
        })
    }

    /// `(?flags)` and `(?flags:...)`.
    fn option_group(&mut self, start: usize) -> Result<Node, Error> {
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
                    let caseless_changed = s.caseless != self.scope.caseless;
                    self.scope = s;
                    return Ok(if caseless_changed {
                        Node::SetCaseless(s.caseless)
                    } else {
                        Node::Empty
                    });
                }
                ':' => {
                    let caseless = (s.caseless != self.scope.caseless).then_some(s.caseless);
                    let body = self.scoped(|p| {
                        p.scope = s;
                        p.alternation()
                    })?;
                    self.close(start)?;
                    return Ok(Node::Group {
                        caseless,
                        body: Box::new(body),
                    });
                }
                _ => {
                    return err(
                        "unrecognized character after (? or (?-",
                        self.off(self.pos - 1),
                    );
                }
            }
        }
    }

    fn escape(&mut self, start: usize) -> Result<Node, Error> {
        let Some(c) = self.peek() else {
            return err("\\ at end of pattern", self.off(start));
        };
        self.pos += 1;
        let ch = char::from_u32(c).unwrap_or('\0');
        if let Some(item) = self.class_escape(ch, start, false)? {
            return Ok(match item {
                ClassItem::Char(c) => Node::Char(c),
                other => Node::Class {
                    negated: false,
                    items: vec![other],
                },
            });
        }
        Ok(match ch {
            // Without `ucp` PCRE's word boundary is ASCII; its engine text differs per
            // engine, so a marker is replaced once the engine is known (see `emit`).
            'b' => Node::Raw(if self.opts.ucp { r"\b".to_string() } else { format!("{ASCII_WB}b") }),
            'B' => Node::Raw(if self.opts.ucp { r"\B".to_string() } else { format!("{ASCII_WB}B") }),
            'A' => Node::Raw(r"\A".to_string()),
            'z' => Node::Raw(r"\z".to_string()),
            'Z' => Node::EndZ,
            'G' => Node::Raw(r"\G".to_string()),
            'K' => Node::Raw(r"\K".to_string()),
            'R' => Node::LineBreak,
            'N' if self.is('{') => {
                return err("\\N{U+dddd} is supported only in Unicode (UTF) mode", self.off(start))
            }
            'N' => Node::NotNewline,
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
                Node::Dot { dotall: true }
            }
            'Q' => {
                let mut items = Vec::new();
                while self.pos < self.src.len() && !self.starts("\\E") {
                    items.push(Node::Char(self.src[self.pos]));
                    self.pos += 1;
                }
                self.eat("\\E");
                match items.len() {
                    0 => Node::Empty,
                    1 => items.pop().unwrap_or(Node::Empty),
                    _ => Node::Seq(items),
                }
            }
            'E' => Node::Empty,
            'g' => self.g_escape(start)?,
            'k' => {
                let close = match self.peek().and_then(char::from_u32) {
                    Some('<') => '>',
                    Some('\'') => '\'',
                    Some('{') => '}',
                    _ => return err("\\k is not followed by a braced, angle-bracketed, or quoted name", self.off(start)),
                };
                self.pos += 1;
                Node::Backref(Target::Name(self.name(close)?))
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
                    Node::Backref(Target::Num(v))
                } else {
                    self.pos = s;
                    Node::Char(self.octal(3, start)?)
                }
            }
            _ if ch.is_ascii_alphanumeric() => {
                return err("unrecognized character follows \\", self.off(start + 1))
            }
            _ => Node::Char(c),
        })
    }

    fn g_escape(&mut self, start: usize) -> Result<Node, Error> {
        // \g<..> / \g'..' are subroutine calls; \gN, \g{N}, \g{-N}, \g{name} back-references.
        if self.is('<') || self.is('\'') {
            let close = if self.is('<') { '>' } else { '\'' };
            self.pos += 1;
            let at = self.pos;
            if self.peek().is_some_and(|c| {
                c == '+' as u32 || c == '-' as u32 || (('0' as u32)..=('9' as u32)).contains(&c)
            }) {
                let n = self.relative_number(at).or_else(|e| {
                    // \g<0> is recursion.
                    if self.at(at) == Some('0' as u32) {
                        Ok(0)
                    } else {
                        Err(e)
                    }
                })?;
                if !self.eat(&close.to_string()) {
                    return err("\\g is not followed by a braced, angle-bracketed, or quoted name/number or by a plain number", self.off(start));
                }
                return Ok(Node::Call(Target::Num(n)));
            }
            return Ok(Node::Call(Target::Name(self.name(close)?)));
        }
        let braced = self.eat("{");
        let at = self.pos;
        if self.peek().is_some_and(|c| {
            c == '+' as u32 || c == '-' as u32 || (('0' as u32)..=('9' as u32)).contains(&c)
        }) {
            if self.is('+') {
                return err("\\g is not followed by a braced, angle-bracketed, or quoted name/number or by a plain number", self.off(start));
            }
            let n = self.relative_number(at)?;
            if n == 0 {
                return err("a numbered reference must not be zero", self.off(at));
            }
            if braced && !self.eat("}") {
                return err("\\g is not followed by a braced, angle-bracketed, or quoted name/number or by a plain number", self.off(start));
            }
            return Ok(Node::Backref(Target::Num(n)));
        }
        if braced {
            return Ok(Node::Backref(Target::Name(self.name('}')?)));
        }
        err("\\g is not followed by a braced, angle-bracketed, or quoted name/number or by a plain number", self.off(start))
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
    ) -> Result<Option<ClassItem>, Error> {
        let ascii = !self.opts.ucp;
        let uni = self.opts.unicode;
        let top = if uni { r"\x{10FFFF}" } else { r"\xFF" };
        let raw = |s: &str| Some(ClassItem::Raw(s.to_string()));
        Ok(match ch {
            'a' => Some(ClassItem::Char(7)),
            'e' => Some(ClassItem::Char(0x1b)),
            'f' => Some(ClassItem::Char(0x0c)),
            'n' => Some(ClassItem::Char(0x0a)),
            'r' => Some(ClassItem::Char(0x0d)),
            't' => Some(ClassItem::Char(0x09)),
            'b' if in_class => Some(ClassItem::Char(0x08)),
            '0' => {
                let v = self.octal(2, start)?;
                Some(ClassItem::Char(v))
            }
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
                Some(ClassItem::Char(self.check_cp(v as u32, start)?))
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
                Some(ClassItem::Char(self.check_cp(v, start)?))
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
                let up = char::from_u32(c).unwrap_or('@').to_ascii_uppercase() as u32;
                Some(ClassItem::Char(up ^ 0x40))
            }
            'd' => raw(if ascii { "0-9" } else { r"\d" }),
            'D' => raw(&if ascii {
                format!(r"\x00-\x2F\x3A-{top}")
            } else {
                r"\D".into()
            }),
            'w' => raw(if ascii { "0-9A-Za-z_" } else { r"\w" }),
            'W' => raw(&if ascii {
                format!(r"\x00-\x2F\x3A-\x40\x5B-\x5E\x60\x7B-{top}")
            } else {
                r"\W".into()
            }),
            's' => raw(if ascii { r"\t\n\x0B\x0C\r " } else { r"\s" }),
            'S' => raw(&if ascii {
                format!(r"\x00-\x08\x0E-\x1F\x21-{top}")
            } else {
                r"\S".into()
            }),
            // Horizontal / vertical white space (PCRE's lists; code points above 0xFF
            // only exist in UTF mode).
            'h' => raw(if uni {
                r"\t \xA0\x{1680}\x{180E}\x{2000}-\x{200A}\x{202F}\x{205F}\x{3000}"
            } else {
                r"\t \xA0"
            }),
            'H' => raw(if uni {
                r"\x00-\x08\x0A-\x1F\x21-\x9F\xA1-\x{167F}\x{1681}-\x{180D}\x{180F}-\x{1FFF}\x{200B}-\x{202E}\x{2030}-\x{205E}\x{2060}-\x{2FFF}\x{3001}-\x{10FFFF}"
            } else {
                r"\x00-\x08\x0A-\x1F\x21-\x9F\xA1-\xFF"
            }),
            'v' => raw(if uni {
                r"\n\x0B\x0C\r\x85\x{2028}\x{2029}"
            } else {
                r"\n\x0B\x0C\r\x85"
            }),
            'V' => raw(if uni {
                r"\x00-\x09\x0E-\x84\x86-\x{2027}\x{202A}-\x{10FFFF}"
            } else {
                r"\x00-\x09\x0E-\x84\x86-\xFF"
            }),
            'p' | 'P' => {
                let neg = ch == 'P';
                let body = if self.eat("{") {
                    let s = self.pos;
                    while self.peek().is_some_and(|c| c != '}' as u32) {
                        self.pos += 1;
                    }
                    let name: String = self.src[s..self.pos]
                        .iter()
                        .filter_map(|&c| char::from_u32(c))
                        .collect();
                    if !self.eat("}") {
                        return err("malformed \\P or \\p sequence", self.off(start));
                    }
                    name
                } else {
                    match self.peek().and_then(char::from_u32) {
                        Some(c) if c.is_ascii_alphabetic() => {
                            self.pos += 1;
                            c.to_string()
                        }
                        _ => return err("malformed \\P or \\p sequence", self.off(start)),
                    }
                };
                let (neg, body) = match body.strip_prefix('^') {
                    Some(rest) => (!neg, rest.to_string()),
                    None => (neg, body),
                };
                if body.is_empty()
                    || !body
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '&')
                {
                    return err("unknown property name after \\P or \\p", self.off(start));
                }
                let name = match body.as_str() {
                    "Any" => {
                        return Ok(Some(ClassItem::Raw(if neg {
                            String::new()
                        } else {
                            format!(r"\x00-{top}")
                        })))
                    }
                    "L&" => "LC".to_string(),
                    "Xan" | "Xps" | "Xsp" | "Xwd" | "Xuc" => return err(
                        "\\p{X..} properties are not supported by this regular expression engine",
                        self.off(start),
                    ),
                    other => other.to_string(),
                };
                Some(ClassItem::Raw(format!(
                    "\\{}{{{}}}",
                    if neg { 'P' } else { 'p' },
                    name
                )))
            }
            _ => None,
        })
    }

    fn class(&mut self, start: usize) -> Result<Node, Error> {
        let mut negated = false;
        if self.is('^') {
            negated = true;
            self.pos += 1;
        }
        let mut items = Vec::new();
        let mut first = true;
        loop {
            if self.scope.extended_more {
                while self
                    .peek()
                    .is_some_and(|c| c == ' ' as u32 || c == '\t' as u32)
                {
                    self.pos += 1;
                }
            }
            let Some(c) = self.peek() else {
                return err("missing terminating ] for character class", self.off(start));
            };
            if c == ']' as u32 && !first {
                self.pos += 1;
                break;
            }
            first = false;
            if c == '[' as u32 {
                if let Some(item) = self.posix_class(start)? {
                    items.push(item);
                    continue;
                }
            }
            let at = self.pos;
            let lo = self.class_atom(start)?;
            // Range?
            if self.is('-')
                && self.at(self.pos + 1).is_some_and(|c| c != ']' as u32)
                && matches!(lo, ClassItem::Char(_))
            {
                let save = self.pos;
                self.pos += 1;
                if self.is('[') && self.posix_at(self.pos) {
                    self.pos = save;
                    items.push(lo);
                    continue;
                }
                let hi = self.class_atom(start)?;
                match (lo.clone(), hi) {
                    (ClassItem::Char(a), ClassItem::Char(b)) => {
                        if a > b {
                            return err("range out of order in character class", self.off(at));
                        }
                        items.push(ClassItem::Range(a, b));
                    }
                    (_, ClassItem::Raw(_)) => {
                        return err("invalid range in character class", self.off(at));
                    }
                    _ => {
                        items.push(lo);
                        self.pos = save;
                    }
                }
                continue;
            }
            items.push(lo);
        }
        Ok(Node::Class { negated, items })
    }

    fn posix_at(&self, i: usize) -> bool {
        starts(self.src, i, "[:") || starts(self.src, i, "[.") || starts(self.src, i, "[=")
    }

    fn posix_class(&mut self, start: usize) -> Result<Option<ClassItem>, Error> {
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
        let name: String = self.src[s..i]
            .iter()
            .filter_map(|&c| char::from_u32(c))
            .collect();
        let ascii = !self.opts.ucp;
        let body = match name.as_str() {
            "alnum" => {
                if ascii {
                    "0-9A-Za-z"
                } else {
                    r"\p{L}\p{N}"
                }
            }
            "alpha" => {
                if ascii {
                    "A-Za-z"
                } else {
                    r"\p{L}"
                }
            }
            "ascii" => r"\x00-\x7F",
            "blank" => {
                if ascii {
                    r" \t"
                } else {
                    r"\p{Zs}\t"
                }
            }
            "cntrl" => r"\x00-\x1F\x7F",
            "digit" => {
                if ascii {
                    "0-9"
                } else {
                    r"\p{Nd}"
                }
            }
            "graph" => r"\x21-\x7E",
            "lower" => {
                if ascii {
                    "a-z"
                } else {
                    r"\p{Ll}"
                }
            }
            "print" => r"\x20-\x7E",
            "punct" => r"!-/:-@\[-`{-~",
            "space" => {
                if ascii {
                    r"\t\n\x0B\x0C\r "
                } else {
                    r"\s"
                }
            }
            "upper" => {
                if ascii {
                    "A-Z"
                } else {
                    r"\p{Lu}"
                }
            }
            "word" => {
                if ascii {
                    "0-9A-Za-z_"
                } else {
                    r"\w"
                }
            }
            "xdigit" => "0-9A-Fa-f",
            _ => return err("unknown POSIX class name", self.off(self.pos)),
        };
        self.pos = i + 2;
        Ok(Some(ClassItem::Raw(if neg {
            // Negated POSIX class inside a class: a nested negated class.
            format!("[^{body}]")
        } else {
            body.to_string()
        })))
    }

    fn class_atom(&mut self, start: usize) -> Result<ClassItem, Error> {
        let Some(c) = self.peek() else {
            return err("missing terminating ] for character class", self.off(start));
        };
        self.pos += 1;
        if c != '\\' as u32 {
            return Ok(ClassItem::Char(c));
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
            'Q' => {
                // \Q...\E inside a class: literal characters until \E.
                let s = self.pos;
                while self.pos < self.src.len() && !self.starts("\\E") {
                    self.pos += 1;
                }
                let lits: Vec<u32> = self.src[s..self.pos].to_vec();
                self.eat("\\E");
                Ok(ClassItem::Raw(
                    lits.iter().map(|&c| class_char(c)).collect(),
                ))
            }
            'E' => Ok(ClassItem::Raw(String::new())),
            '1'..='7' => {
                self.pos -= 1;
                Ok(ClassItem::Char(self.octal(3, at)?))
            }
            // In a class `\8` and `\9` are the literal digits (PCRE2).
            '8' | '9' => Ok(ClassItem::Char(e)),
            'R' | 'X' | 'B' | 'N' => err(
                "escape sequence is invalid in character class",
                self.off(at),
            ),
            _ if ch.is_ascii_alphanumeric() => {
                err("unrecognized character follows \\", self.off(at + 1))
            }
            _ => Ok(ClassItem::Char(e)),
        }
    }
}

fn is_pcre_space(c: u32) -> bool {
    matches!(
        c,
        0x09..=0x0d | 0x20 | 0x85 | 0x200e | 0x200f | 0x2028 | 0x2029
    )
}

// ------------------------------------------------------------------------------------------
// Emitter
// ------------------------------------------------------------------------------------------

/// One character as engine pattern text (outside a class).
/// Marks an ASCII word boundary in emitted text (followed by `b` or `B`); literal
/// private-use characters are always emitted escaped, so the marker is unambiguous.
const ASCII_WB: char = '\u{F8FF}';

fn lit_char(c: u32) -> String {
    match char::from_u32(c) {
        Some(ch) if ch.is_ascii_alphanumeric() || ch == '_' => ch.to_string(),
        Some(ch) if ch.is_ascii() || c < 0x100 || (0xE000..=0xF8FF).contains(&c) => {
            format!("\\x{{{c:X}}}")
        }
        Some(ch) => ch.to_string(),
        None => format!("\\x{{{c:X}}}"),
    }
}

/// One character as engine class text.
fn class_char(c: u32) -> String {
    lit_char(c)
}

struct Emitter<'a> {
    parsed: &'a Parsed,
    out: String,
    group_map: Vec<Vec<usize>>,
    engine_groups: usize,
    needs_fancy: bool,
    /// Engine group of each PCRE group's first occurrence (for calls/backrefs).
    first_engine: Vec<Option<usize>>,
    /// Nesting of inlined subroutine calls.
    inline_depth: usize,
    /// Bytes the enclosing emitters have produced (a condition is emitted by a child
    /// emitter): [`MAX_EMITTED`] bounds the total, not each emitter alone.
    base: usize,
}

/// Upper bound on emitted pattern text (inlined subroutine calls can multiply it).
const MAX_EMITTED: usize = 1 << 20;
const TOO_LARGE: &str = "regular expression is too large";

enum Job<'a> {
    Node(&'a Node),
    Text(&'static str),
    Owned(String),
}

/// Emits the engine pattern for `parsed`.
pub fn emit(parsed: &Parsed) -> Result<Emitted, Error> {
    let n = parsed.groups;
    let mut e = Emitter {
        parsed,
        out: String::new(),
        group_map: vec![Vec::new(); n + 1],
        engine_groups: 0,
        needs_fancy: false,
        first_engine: vec![None; n + 1],
        inline_depth: 0,
        base: 0,
    };
    if parsed.opts.caseless {
        e.out.push_str("(?i)");
    }
    // Pre-assign engine group numbers in source order (engine numbers groups by their
    // opening parenthesis, which is the emission order).
    assign_engine_groups(&parsed.ast, &mut e);
    // A trailing top-level `$`/`\Z` can stay on the fast engine as `(NL?)\z`.
    let (body, tail) = if parsed.opts.noteol {
        (vec![&parsed.ast], None)
    } else {
        split_final_dollar(&parsed.ast)
    };
    for item in body {
        e.node(item)?;
    }
    let mut final_newline = false;
    if let Some(endonly) = tail {
        if endonly {
            e.out.push_str(r"\z");
        } else if let Some(nl) = simple_newline(parsed.opts.newline) {
            write!(e.out, "({nl}?)\\z").ok();
            final_newline = true;
        } else {
            e.end_before_newline();
        }
    }
    const W: &str = "[0-9A-Za-z_]";
    let fancy_text = e
        .out
        .replace(
            &format!("{ASCII_WB}b"),
            &format!("(?:(?<={W})(?!{W})|(?<!{W})(?={W}))"),
        )
        .replace(
            &format!("{ASCII_WB}B"),
            &format!("(?:(?<={W})(?={W})|(?<!{W})(?!{W}))"),
        );
    let text = e
        .out
        .replace(&format!("{ASCII_WB}b"), r"(?-u:\b)")
        .replace(&format!("{ASCII_WB}B"), r"(?-u:\B)");
    // Without UTF the fast engine matches bytes: there `\x{93}` is the code point U+0093
    // (two UTF-8 bytes) while `\x93` is the byte, which is what PCRE matches.
    let text = if parsed.opts.unicode {
        text
    } else {
        latin1_bytes(&text)
    };
    Ok(Emitted {
        text,
        fancy_text,
        group_map: e.group_map,
        engine_groups: e.engine_groups,
        final_newline,
        needs_fancy: e.needs_fancy,
    })
}

/// Rewrites the emitter's `\x{HH}` escapes for bytes 0x80..=0xFF to the byte form `\xHH`.
/// Every `\x{` in emitted text comes from the emitter (a literal `\` is itself emitted
/// as `\x{5C}`), so the rewrite cannot touch pattern text.
fn latin1_bytes(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(i) = rest.find("\\x{") {
        out.push_str(&rest[..i]);
        let tail = &rest[i + 3..];
        let hex = tail.split('}').next().unwrap_or("");
        match u32::from_str_radix(hex, 16) {
            Ok(v @ 0x80..=0xFF) if hex.len() == 2 && tail.len() > 2 => {
                out.push_str(&format!("\\x{v:02X}"));
                rest = &tail[3..];
            }
            _ => {
                out.push_str("\\x{");
                rest = tail;
            }
        }
    }
    out.push_str(rest);
    out
}

/// The newline sequence as a single-character engine atom, if it is one.
fn simple_newline(nl: Newline) -> Option<&'static str> {
    match nl {
        Newline::Lf => Some(r"\n"),
        Newline::Cr => Some(r"\r"),
        Newline::Nul => Some(r"\x00"),
        _ => None,
    }
}

fn newline_alt(nl: Newline) -> &'static str {
    match nl {
        Newline::Lf => r"\n",
        Newline::Cr => r"\r",
        Newline::Nul => r"\x00",
        Newline::CrLf => r"\r\n",
        Newline::AnyCrLf => r"(?:\r\n|\r|\n)",
        Newline::Any => r"(?:\r\n|[\n\x0B\x0C\r\x{85}\x{2028}\x{2029}])",
    }
}

/// The top-level items before a final `$` / `\Z`, and that anchor's `endonly`.
fn split_final_dollar(ast: &Node) -> (Vec<&Node>, Option<bool>) {
    let items: Vec<&Node> = match ast {
        Node::Seq(v) => v.iter().collect(),
        other => vec![other],
    };
    let tail = match items.last() {
        Some(Node::Dollar {
            multiline: false,
            endonly,
        }) => Some(*endonly),
        Some(Node::EndZ) => Some(false),
        _ => None,
    };
    match tail {
        Some(_) => (items[..items.len() - 1].to_vec(), tail),
        None => (items, None),
    }
}

fn assign_engine_groups(ast: &Node, e: &mut Emitter<'_>) {
    // Pre-order, left to right, iteratively.
    let mut stack = vec![ast];
    while let Some(n) = stack.pop() {
        let children: Vec<&Node> = match n {
            Node::Capture { num, body, .. } => {
                e.engine_groups += 1;
                e.group_map[*num].push(e.engine_groups);
                if e.first_engine[*num].is_none() {
                    e.first_engine[*num] = Some(e.engine_groups);
                }
                vec![body]
            }
            Node::Seq(v) | Node::Alt(v) => v.iter().collect(),
            Node::Group { body, .. }
            | Node::Atomic(body)
            | Node::Look(_, body)
            | Node::Repeat { body, .. } => {
                vec![body]
            }
            Node::Conditional { cond, yes, no } => {
                let mut c = Vec::new();
                if let Cond::Assert(_, b) = cond {
                    c.push(&**b);
                }
                c.push(&**yes);
                c.push(&**no);
                c
            }
            _ => Vec::new(),
        };
        stack.extend(children.into_iter().rev());
    }
}

impl Emitter<'_> {
    fn engine_of(&self, t: &Target) -> Vec<usize> {
        match t {
            Target::Num(0) => vec![0],
            Target::Num(n) => self.group_map.get(*n).cloned().unwrap_or_default(),
            Target::Name(name) => self
                .parsed
                .names
                .iter()
                .filter(|(k, _)| k == name)
                .flat_map(|(_, n)| self.group_map.get(*n).cloned().unwrap_or_default())
                .collect(),
        }
    }

    fn end_before_newline(&mut self) {
        self.needs_fancy = true;
        write!(
            self.out,
            "(?=(?:{})?\\z)",
            newline_alt(self.parsed.opts.newline)
        )
        .ok();
    }

    fn node(&mut self, root: &Node) -> Result<(), Error> {
        let opts = self.parsed.opts;
        let mut stack = vec![Job::Node(root)];
        // Engine group counter during emission (must follow `assign_engine_groups`).
        let mut next_engine = 0usize;
        while let Some(job) = stack.pop() {
            if self.base + self.out.len() > MAX_EMITTED {
                return err(TOO_LARGE, 0);
            }
            let n = match job {
                Job::Text(t) => {
                    self.out.push_str(t);
                    continue;
                }
                Job::Owned(t) => {
                    self.out.push_str(&t);
                    continue;
                }
                Job::Node(n) => n,
            };
            match n {
                Node::Empty => {}
                Node::Char(c) => self.out.push_str(&lit_char(*c)),
                Node::Dot { dotall } => {
                    if *dotall {
                        self.out.push_str(self.any_char());
                    } else {
                        self.not_newline();
                    }
                }
                Node::NotNewline => self.not_newline(),
                Node::Class { negated, items } => {
                    self.out.push('[');
                    if *negated {
                        self.out.push('^');
                    }
                    if items.is_empty()
                        || items
                            .iter()
                            .all(|i| matches!(i, ClassItem::Raw(s) if s.is_empty()))
                    {
                        // `[^]`-style empty sets: never / always match one character.
                        self.out
                            .truncate(self.out.len() - 1 - usize::from(*negated));
                        self.out
                            .push_str(if *negated { self.any_char() } else { "(?!)" });
                        continue;
                    }
                    for it in items {
                        match it {
                            ClassItem::Char(c) => self.out.push_str(&class_char(*c)),
                            ClassItem::Range(a, b) => {
                                write!(self.out, "{}-{}", class_char(*a), class_char(*b)).ok();
                            }
                            ClassItem::Raw(s) => self.out.push_str(s),
                        }
                    }
                    self.out.push(']');
                }
                Node::Raw(s) => {
                    if s == r"\G" || s == r"\K" {
                        self.needs_fancy = true;
                    }
                    self.out.push_str(s);
                }
                Node::Caret { multiline } => {
                    // PCRE: in multiline mode also after an internal newline (not one
                    // that ends the subject); `notbol` removes the subject start.
                    let start = if opts.notbol { "" } else { r"\A|" };
                    if !multiline {
                        self.out.push_str(if opts.notbol { "(?!)" } else { r"\A" });
                        self.needs_fancy |= opts.notbol;
                    } else {
                        self.needs_fancy = true;
                        write!(
                            self.out,
                            r"(?:{start}(?<={})(?!\z))",
                            lookbehind_newline(opts.newline)
                        )
                        .ok();
                    }
                }
                Node::Dollar { multiline, endonly } => {
                    // `noteol`: the subject end is not a line end (nor, outside
                    // multiline mode, a newline just before it).
                    if *multiline {
                        if opts.newline == Newline::Lf && !opts.noteol {
                            self.out.push_str(r"(?m:$)");
                        } else {
                            self.needs_fancy = true;
                            let end = if opts.noteol { "" } else { r"|\z" };
                            write!(self.out, r"(?=(?:{}){end})", newline_alt(opts.newline)).ok();
                        }
                    } else if opts.noteol {
                        self.needs_fancy = true;
                        self.out.push_str("(?!)");
                    } else if *endonly {
                        self.out.push_str(r"\z");
                    } else {
                        self.end_before_newline();
                    }
                }
                Node::EndZ => self.end_before_newline(),
                Node::LineBreak => {
                    self.needs_fancy = true;
                    self.out.push_str(if opts.bsr_anycrlf {
                        r"(?>\r\n|[\n\r])"
                    } else {
                        r"(?>\r\n|[\n\x0B\x0C\r\x{85}\x{2028}\x{2029}])"
                    });
                }
                Node::Seq(v) => {
                    for x in v.iter().rev() {
                        stack.push(Job::Node(x));
                    }
                }
                Node::Alt(v) => {
                    // Alternation needs grouping by the caller; Seq items are wrapped.
                    stack.push(Job::Text(")"));
                    for (i, x) in v.iter().enumerate().rev() {
                        stack.push(Job::Node(x));
                        if i > 0 {
                            stack.push(Job::Text("|"));
                        }
                    }
                    stack.push(Job::Text("(?:"));
                }
                Node::Capture { body, .. } => {
                    next_engine += 1;
                    self.out.push('(');
                    stack.push(Job::Text(")"));
                    stack.push(Job::Node(body));
                }
                Node::Group { caseless, body } => {
                    match caseless {
                        Some(true) => self.out.push_str("(?i:"),
                        Some(false) => self.out.push_str("(?-i:"),
                        None => self.out.push_str("(?:"),
                    }
                    stack.push(Job::Text(")"));
                    stack.push(Job::Node(body));
                }
                Node::Atomic(body) => {
                    self.needs_fancy = true;
                    self.out.push_str("(?>");
                    stack.push(Job::Text(")"));
                    stack.push(Job::Node(body));
                }
                Node::Look(l, body) => {
                    self.needs_fancy = true;
                    self.out.push_str(match l {
                        Look::Ahead => "(?=",
                        Look::NegAhead => "(?!",
                        Look::Behind => "(?<=",
                        Look::NegBehind => "(?<!",
                    });
                    stack.push(Job::Text(")"));
                    stack.push(Job::Node(body));
                }
                Node::SetCaseless(on) => self.out.push_str(if *on { "(?i)" } else { "(?-i)" }),
                Node::Repeat {
                    body,
                    min,
                    max,
                    kind,
                } => {
                    if *kind == RepeatKind::Possessive {
                        self.needs_fancy = true;
                    }
                    let q = match (min, max) {
                        (0, None) => "*".to_string(),
                        (1, None) => "+".to_string(),
                        (0, Some(1)) => "?".to_string(),
                        (a, Some(b)) if a == b => format!("{{{a}}}"),
                        (a, None) => format!("{{{a},}}"),
                        (a, Some(b)) => format!("{{{a},{b}}}"),
                    };
                    let suffix = match kind {
                        RepeatKind::Greedy => "",
                        RepeatKind::Lazy => "?",
                        RepeatKind::Possessive => "+",
                    };
                    self.out.push_str("(?:");
                    stack.push(Job::Owned(format!("){q}{suffix}")));
                    stack.push(Job::Node(body));
                }
                Node::Backref(t) => {
                    self.needs_fancy = true;
                    let groups = self.engine_of(t);
                    match groups.as_slice() {
                        [] => return err("reference to non-existent subpattern", 0),
                        [g] => {
                            write!(self.out, "(?:\\{g})").ok();
                        }
                        gs => {
                            // Branch reset / duplicate names: whichever copy is set.
                            self.out.push_str("(?:");
                            for (i, g) in gs.iter().enumerate() {
                                if i > 0 {
                                    self.out.push('|');
                                }
                                write!(self.out, "\\{g}").ok();
                            }
                            self.out.push(')');
                        }
                    }
                }
                Node::Call(t) => {
                    self.needs_fancy = true;
                    self.call(t)?;
                }
                Node::Conditional { cond, yes, no } => {
                    self.needs_fancy = true;
                    match cond {
                        Cond::Define => {
                            // Never matches; holds groups for subroutine calls.
                            self.out.push_str("(?:(?!)");
                            stack.push(Job::Text(")"));
                            stack.push(Job::Node(yes));
                        }
                        Cond::Group(t) => {
                            let groups = self.engine_of(t);
                            let Some(g) = groups.first() else {
                                return err("reference to non-existent subpattern", 0);
                            };
                            if groups.len() > 1 {
                                return err(
                                    "conditions on duplicated group numbers are not supported by this regular expression engine",
                                    0,
                                );
                            }
                            write!(self.out, "(?({g})").ok();
                            stack.push(Job::Text(")"));
                            stack.push(Job::Node(no));
                            stack.push(Job::Text("|"));
                            stack.push(Job::Node(yes));
                        }
                        Cond::Assert(look, body) => {
                            // (?(?=c)yes|no) == (?:(?=c)yes|(?!c)no) for the match result.
                            let (pos, neg) = match look {
                                Look::Ahead => ("(?=", "(?!"),
                                Look::NegAhead => ("(?!", "(?="),
                                Look::Behind => ("(?<=", "(?<!"),
                                Look::NegBehind => ("(?<!", "(?<="),
                            };
                            if contains_capture(body) {
                                return err(
                                    "captures inside assertion conditions are not supported by this regular expression engine",
                                    0,
                                );
                            }
                            let mut cond_text = Emitter {
                                parsed: self.parsed,
                                out: String::new(),
                                group_map: self.group_map.clone(),
                                engine_groups: self.engine_groups,
                                needs_fancy: false,
                                first_engine: self.first_engine.clone(),
                                inline_depth: self.inline_depth,
                                base: self.base + self.out.len(),
                            };
                            cond_text.node(body)?;
                            let c = cond_text.out;
                            // The condition is emitted twice (`(?=c)` and `(?!c)`).
                            if self.base + self.out.len() + 2 * c.len() > MAX_EMITTED {
                                return err(TOO_LARGE, 0);
                            }
                            self.out.push_str("(?:");
                            self.out.push_str(pos);
                            self.out.push_str(&c);
                            self.out.push(')');
                            stack.push(Job::Text(")"));
                            stack.push(Job::Node(no));
                            stack.push(Job::Owned(format!("|{neg}{c})")));
                            stack.push(Job::Node(yes));
                        }
                    }
                }
                // (*FAIL) is the only verb the parser accepts: an assertion that never holds.
                Node::Verb(_) => {
                    self.needs_fancy = true;
                    self.out.push_str("(?!)");
                }
            }
        }
        let _ = next_engine;
        Ok(())
    }

    /// Subroutine call. PCRE runs the called group with its own captures restored
    /// afterwards, so a non-recursive call is emitted as the group's body with its
    /// captures turned into plain groups. A recursive call goes to the engine's
    /// `\g<N>`, which keeps the captures set inside the recursion: allowed only when the
    /// recursed pattern has no capture other than the called group itself (whose value
    /// the enclosing level sets again when it closes).
    fn call(&mut self, t: &Target) -> Result<(), Error> {
        let num = match t {
            Target::Num(n) => *n,
            Target::Name(name) => self
                .parsed
                .names
                .iter()
                .find(|(k, _)| k == name)
                .map(|(_, n)| *n)
                .ok_or(Error {
                    msg: "reference to non-existent subpattern".to_string(),
                    offset: 0,
                })?,
        };
        let body = if num == 0 {
            &self.parsed.ast
        } else {
            capture_body(&self.parsed.ast, num).ok_or(Error {
                msg: "reference to non-existent subpattern".to_string(),
                offset: 0,
            })?
        };
        if num == 0 || calls_reach(&self.parsed.ast, body, num) {
            if captures_other_than(body, num) {
                return err(
                    "recursion into a pattern with capture groups is not supported by this regular expression engine",
                    0,
                );
            }
            let engine = if num == 0 {
                0
            } else {
                self.first_engine.get(num).copied().flatten().ok_or(Error {
                    msg: "reference to non-existent subpattern".to_string(),
                    offset: 0,
                })?
            };
            write!(self.out, "\\g<{engine}>").ok();
            return Ok(());
        }
        self.inline_depth += 1;
        if self.inline_depth > 64 || self.base + self.out.len() > MAX_EMITTED {
            return err("subroutine calls expand the pattern too much", 0);
        }
        let stripped = strip_captures(body);
        self.out.push_str("(?:");
        self.node(&stripped)?;
        self.out.push(')');
        self.inline_depth -= 1;
        if self.base + self.out.len() > MAX_EMITTED {
            return err("subroutine calls expand the pattern too much", 0);
        }
        Ok(())
    }

    /// One character of any value (dotall `.`).
    fn any_char(&self) -> &'static str {
        if self.parsed.opts.unicode {
            r"[\x00-\x{10FFFF}]"
        } else {
            r"[\x00-\xFF]"
        }
    }

    fn not_newline(&mut self) {
        match self.parsed.opts.newline {
            Newline::Lf => self.out.push_str(r"[^\n]"),
            Newline::Cr => self.out.push_str(r"[^\r]"),
            Newline::Nul => self.out.push_str(r"[^\x00]"),
            Newline::AnyCrLf => self.out.push_str(r"[^\r\n]"),
            Newline::Any => self.out.push_str(r"[^\n\x0B\x0C\r\x{85}\x{2028}\x{2029}]"),
            Newline::CrLf => {
                self.needs_fancy = true;
                let any = self.any_char();
                write!(self.out, r"(?:(?!\r\n){any})").ok();
            }
        }
    }
}

fn lookbehind_newline(nl: Newline) -> &'static str {
    match nl {
        Newline::Lf => r"\n",
        Newline::Cr => r"\r",
        Newline::Nul => r"\x00",
        Newline::CrLf => r"\r\n",
        Newline::AnyCrLf => r"\r\n|\r|\n",
        Newline::Any => r"\r\n|[\n\x0B\x0C\r\x{85}\x{2028}\x{2029}]",
    }
}

fn contains_capture(n: &Node) -> bool {
    let mut stack = vec![n];
    while let Some(n) = stack.pop() {
        match n {
            Node::Capture { .. } => return true,
            Node::Seq(v) | Node::Alt(v) => stack.extend(v.iter()),
            Node::Group { body, .. }
            | Node::Atomic(body)
            | Node::Look(_, body)
            | Node::Repeat { body, .. } => stack.push(body),
            Node::Conditional { yes, no, .. } => {
                stack.push(yes);
                stack.push(no);
            }
            _ => {}
        }
    }
    false
}

/// Body of the first capture group numbered `num`.
fn capture_body(ast: &Node, num: usize) -> Option<&Node> {
    let mut stack = vec![ast];
    while let Some(n) = stack.pop() {
        if let Node::Capture { num: k, body, .. } = n {
            if *k == num {
                return Some(body);
            }
        }
        push_children(n, &mut stack);
    }
    None
}

fn push_children<'a>(n: &'a Node, stack: &mut Vec<&'a Node>) {
    match n {
        Node::Seq(v) | Node::Alt(v) => stack.extend(v.iter().rev()),
        Node::Capture { body, .. }
        | Node::Group { body, .. }
        | Node::Atomic(body)
        | Node::Look(_, body)
        | Node::Repeat { body, .. } => stack.push(body),
        Node::Conditional { cond, yes, no } => {
            stack.push(no);
            stack.push(yes);
            if let Cond::Assert(_, b) = cond {
                stack.push(b);
            }
        }
        _ => {}
    }
}

/// Group numbers called (directly) from `n`; named calls are resolved by `ast`'s names.
fn direct_calls(n: &Node, names: &[(String, usize)]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut stack = vec![n];
    while let Some(x) = stack.pop() {
        if let Node::Call(t) = x {
            match t {
                Target::Num(k) => out.push(*k),
                Target::Name(name) => {
                    out.extend(names.iter().filter(|(k, _)| k == name).map(|(_, v)| *v))
                }
            }
        }
        push_children(x, &mut stack);
    }
    out
}

/// Whether running `body` can call group `target` again (directly or through other calls).
fn calls_reach(ast: &Node, body: &Node, target: usize) -> bool {
    let names = collect_names(ast);
    let mut seen = Vec::new();
    let mut work = direct_calls(body, &names);
    while let Some(g) = work.pop() {
        if g == target || g == 0 {
            return true;
        }
        if seen.contains(&g) {
            continue;
        }
        seen.push(g);
        if let Some(b) = capture_body(ast, g) {
            work.extend(direct_calls(b, &names));
        }
    }
    false
}

fn collect_names(ast: &Node) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    let mut stack = vec![ast];
    while let Some(n) = stack.pop() {
        if let Node::Capture {
            num,
            name: Some(name),
            ..
        } = n
        {
            out.push((name.clone(), *num));
        }
        push_children(n, &mut stack);
    }
    out
}

fn captures_other_than(body: &Node, num: usize) -> bool {
    let mut stack = vec![body];
    while let Some(n) = stack.pop() {
        if let Node::Capture { num: k, .. } = n {
            if *k != num {
                return true;
            }
        }
        push_children(n, &mut stack);
    }
    false
}

/// Whether `n` can match the empty string (conservative: `false` when unsure).
fn nullable(n: &Node) -> bool {
    match n {
        Node::Empty
        | Node::SetCaseless(_)
        | Node::Caret { .. }
        | Node::Dollar { .. }
        | Node::EndZ
        | Node::Look(..) => true,
        Node::Seq(v) => v.iter().all(nullable),
        Node::Alt(v) => v.iter().any(nullable),
        Node::Capture { body, .. } | Node::Group { body, .. } | Node::Atomic(body) => {
            nullable(body)
        }
        Node::Repeat { body, min, .. } => *min == 0 || nullable(body),
        Node::Conditional { yes, no, .. } => nullable(yes) || nullable(no),
        _ => false,
    }
}

/// Upper bound on what [`final_empty_iteration`] adds, weighed by [`node_weight`] (each
/// rewrite adds a copy of a loop body without captures); charged before each copy is
/// made.
const MAX_REWRITE_WEIGHT: usize = 1 << 18;

/// What copying `n` allocates, in units of one node or one byte/item of a variable-length
/// payload (class items, raw class text, group and reference names).
fn node_weight(n: &Node) -> usize {
    let name = |t: &Target| match t {
        Target::Name(s) => s.len(),
        Target::Num(_) => 0,
    };
    let mut stack = vec![n];
    let mut weight = 0usize;
    while let Some(n) = stack.pop() {
        weight = weight.saturating_add(1).saturating_add(match n {
            Node::Class { items, .. } => items
                .iter()
                .map(|i| match i {
                    ClassItem::Raw(s) => 1 + s.len(),
                    _ => 1,
                })
                .fold(0usize, usize::saturating_add),
            Node::Raw(s) => s.len(),
            Node::Capture { name: Some(s), .. } => s.len(),
            Node::Backref(t) | Node::Call(t) => name(t),
            Node::Conditional {
                cond: Cond::Group(t),
                ..
            } => name(t),
            _ => 0,
        });
        push_children(n, &mut stack);
    }
    weight
}

fn has_capture(n: &Node) -> bool {
    let mut stack = vec![n];
    while let Some(n) = stack.pop() {
        if matches!(n, Node::Capture { .. }) {
            return true;
        }
        push_children(n, &mut stack);
    }
    false
}

/// PCRE runs one more iteration of an unbounded greedy loop whose body can match empty
/// and keeps the captures of that empty iteration (`(abc|)+` on `abcabc` leaves group 1
/// `""`); the Rust engines stop before it. For such a loop over a body with captures,
/// `(G)+` / `(G)*` becomes `(?:G')*(G)` (`G'` = `G` without captures): the trailing `G`
/// is that last iteration, and it always matches since `G` is nullable. Recursion depth
/// is bounded by the parser's nesting limit ([`MAX_DEPTH`]).
fn final_empty_iteration(n: &Node, budget: &mut usize) -> Result<Node, Error> {
    Ok(match n {
        Node::Repeat {
            body,
            min,
            max: None,
            kind: RepeatKind::Greedy,
        } if *min <= 1 && has_capture(body) && nullable(body) => {
            // The loop copy is the original body without captures: loops without
            // captures are not rewritten, so nested rewrites do not compound. Its size is
            // charged to the budget before it is allocated.
            let cost = node_weight(body);
            if cost > *budget {
                return err("regular expression is too large", 0);
            }
            *budget -= cost;
            let stripped = strip_captures(body);
            let body = final_empty_iteration(body, budget)?;
            Node::Seq(vec![
                Node::Repeat {
                    body: Box::new(stripped),
                    min: 0,
                    max: None,
                    kind: RepeatKind::Greedy,
                },
                body,
            ])
        }
        Node::Repeat {
            body,
            min,
            max,
            kind,
        } => Node::Repeat {
            body: Box::new(final_empty_iteration(body, budget)?),
            min: *min,
            max: *max,
            kind: *kind,
        },
        Node::Seq(v) => Node::Seq(
            v.iter()
                .map(|c| final_empty_iteration(c, budget))
                .collect::<Result<_, _>>()?,
        ),
        Node::Alt(v) => Node::Alt(
            v.iter()
                .map(|c| final_empty_iteration(c, budget))
                .collect::<Result<_, _>>()?,
        ),
        Node::Capture { num, name, body } => Node::Capture {
            num: *num,
            name: name.clone(),
            body: Box::new(final_empty_iteration(body, budget)?),
        },
        Node::Group { caseless, body } => Node::Group {
            caseless: *caseless,
            body: Box::new(final_empty_iteration(body, budget)?),
        },
        Node::Atomic(b) => Node::Atomic(Box::new(final_empty_iteration(b, budget)?)),
        Node::Look(l, b) => Node::Look(*l, Box::new(final_empty_iteration(b, budget)?)),
        Node::Conditional { cond, yes, no } => Node::Conditional {
            cond: cond.clone(),
            yes: Box::new(final_empty_iteration(yes, budget)?),
            no: Box::new(final_empty_iteration(no, budget)?),
        },
        other => other.clone(),
    })
}

/// `n` with every capture group turned into a plain group. Recursion depth is bounded
/// by the parser's nesting limit ([`MAX_DEPTH`]); sequences are iterated.
fn strip_captures(n: &Node) -> Node {
    match n {
        Node::Capture { body, .. } => Node::Group {
            caseless: None,
            body: Box::new(strip_captures(body)),
        },
        Node::Seq(v) => Node::Seq(v.iter().map(strip_captures).collect()),
        Node::Alt(v) => Node::Alt(v.iter().map(strip_captures).collect()),
        Node::Group { caseless, body } => Node::Group {
            caseless: *caseless,
            body: Box::new(strip_captures(body)),
        },
        Node::Atomic(b) => Node::Atomic(Box::new(strip_captures(b))),
        Node::Look(l, b) => Node::Look(*l, Box::new(strip_captures(b))),
        Node::Repeat {
            body,
            min,
            max,
            kind,
        } => Node::Repeat {
            body: Box::new(strip_captures(body)),
            min: *min,
            max: *max,
            kind: *kind,
        },
        Node::Conditional { cond, yes, no } => Node::Conditional {
            cond: match cond {
                Cond::Assert(l, b) => Cond::Assert(*l, Box::new(strip_captures(b))),
                other => other.clone(),
            },
            yes: Box::new(strip_captures(yes)),
            no: Box::new(strip_captures(no)),
        },
        other => other.clone(),
    }
}
