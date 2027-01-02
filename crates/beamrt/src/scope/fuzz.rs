//! Input that is nearly what a builtin reads: patterns, match specifications, external terms, packets,
//! iterators, continuations, sizes of bits. [`super::hostile`] calls every builtin with anything; that
//! comes to no pattern and no specification, and most of what can go wrong in one is behind its parser.
//!
//! Beyond what holds there, an answer is a term that is whole ([`broken`]): what it refers to is there.

use super::hostile::{alone, atom, builtin, tried, widened, Calls, Room, Tried};
use super::promises::Promise;
use super::runner::tests::owner;
use crate::bif;
use crate::heap;
use crate::process::Proc;
use crate::term::{boxed_view, BoxedView, Eterm};
use std::collections::HashSet;
use std::future::{poll_fn, Future};
use std::task::{Context, Poll, Waker};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// So many calls of each kind: `FUZZ_CALLS=1000000`, from `FUZZ_FROM`.
fn setting(name: &str, otherwise: usize) -> usize {
    std::env::var(name).ok().and_then(|n| n.parse().ok()).unwrap_or(otherwise)
}

/// What chance says, the same for the same number.
struct Dice(u64);

impl Dice {
    fn seed(kind: usize, n: usize) -> u64 {
        (n as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (kind as u64) << 56
    }
    fn new(kind: usize, n: usize) -> Self {
        let mut dice = Self(Self::seed(kind, n));
        dice.next();
        dice
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
    fn of<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())]
    }
    /// Once in `n` times.
    fn once(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
    /// A number where something changes, or near it.
    fn edge(&mut self) -> i64 {
        let n = match self.below(6) {
            0 => self.below(10) as i64,
            1 => 1i64.wrapping_shl(self.below(64) as u32),
            2 => self.next() as i64 >> self.below(64),
            3 => self.of(&[255, 256, 65535, 65536, 0x10ffff, 0xd800, i32::MAX as i64, u32::MAX as i64, crate::term::MAX_SMALL, i64::MAX]),
            _ => self.below(200) as i64,
        };
        let n = n.wrapping_add(self.below(5) as i64 - 2);
        if self.once(4) { n.wrapping_neg() } else { n }
    }
    fn bytes(&mut self, most: usize, of: &[u8]) -> Vec<u8> {
        let len = self.below(most + 1);
        (0..len).map(|_| if of.is_empty() { self.next() as u8 } else { self.of(of) }).collect()
    }
    /// Changes some of `bytes`.
    fn spoil(&mut self, bytes: &mut Vec<u8>) {
        for _ in 0..1 + self.below(3) {
            let at = self.below(bytes.len());
            match self.below(6) {
                _ if bytes.is_empty() => bytes.push(self.next() as u8),
                0 => bytes[at] = self.next() as u8,
                1 => bytes[at] ^= 1 << self.below(8),
                2 => bytes.truncate(at),
                3 => bytes.insert(at, self.of(&[0, 1, 127, 128, 255])),
                4 => {
                    bytes.remove(at);
                }
                _ => {
                    // A length.
                    let to = (at + self.of(&[1, 2, 4, 8])).min(bytes.len());
                    bytes[at..to].fill(self.of(&[0, 255, 127]));
                }
            }
        }
    }
}

// ------------------------------------------------------------------------------------------
// Terms
// ------------------------------------------------------------------------------------------

/// `bytes` as a binary, as one that begins within a byte, or as a part of one.
fn bytes_term(h: &mut Proc, d: &mut Dice, bytes: &[u8]) -> Eterm {
    let bits = 8 * bytes.len() as u64;
    match d.below(6) {
        0 => {
            let shift = 1 + d.below(7);
            let mut writer = crate::binary::BitWriter::default();
            writer.put_bits(d.next() & ((1 << shift) - 1), shift as u32);
            bytes.iter().for_each(|&b| writer.put_bits(b.into(), 8));
            let whole = writer.finish(h.process());
            heap::make_sub_binary(h.process(), root_of(whole), shift as u64, bits)
        }
        1 => {
            let (before, after) = (d.bytes(9, &[]), d.bytes(9, &[]));
            let whole = h.binary(&[&before, bytes, &after].concat());
            heap::make_sub_binary(h.process(), whole, 8 * before.len() as u64, bits)
        }
        _ => h.binary(bytes),
    }
}

fn root_of(t: Eterm) -> Eterm {
    crate::binary::unwrap_root(t).0
}

/// `bytes` as a binary, a list, or lists of both.
fn iodata(h: &mut Proc, d: &mut Dice, bytes: &[u8]) -> Eterm {
    if !d.once(3) {
        return bytes_term(h, d, bytes);
    }
    let mut list = if d.once(4) { let at = d.below(bytes.len() + 1); return pieces(h, d, &bytes[..at], &bytes[at..]) } else { Eterm::NIL };
    for &b in bytes.iter().rev() {
        list = h.cons(Eterm::small(b.into()), list);
    }
    list
}

fn pieces(h: &mut Proc, d: &mut Dice, first: &[u8], rest: &[u8]) -> Eterm {
    let (first, rest) = (bytes_term(h, d, first), bytes_term(h, d, rest));
    if d.once(2) { h.cons(first, rest) } else { h.list(&[first, rest]) }
}

fn number(h: &mut Proc, d: &mut Dice) -> Eterm {
    if d.once(6) {
        let limbs: Vec<u64> = (0..1 + d.below(4)).map(|_| d.of(&[0, 1, u64::MAX, 1 << 63]) ^ if d.once(2) { d.next() } else { 0 }).collect();
        let neg = d.once(2);
        return heap::make_bignum(h.process(), neg, &limbs);
    }
    let n = d.edge();
    h.int(n)
}

/// Any term, `depth` levels of it.
fn term(h: &mut Proc, d: &mut Dice, depth: usize) -> Eterm {
    match d.below(if depth == 0 { 8 } else { 14 }) {
        0..=2 => number(h, d),
        3 => h.float(d.edge() as f64 / 8.0),
        4 | 5 => {
            let name = d.of(&["true", "false", "undefined", "a", "error", "$1", "_", "ok"]);
            atom(name)
        }
        6 => {
            let most = if d.once(8) { 300 } else { 12 };
            let bytes = d.bytes(most, b"");
            let bytes = bytes_term(h, d, &bytes);
            let (root, off) = crate::binary::unwrap_root(bytes);
            let bits = crate::binary::bit_size(bytes);
            let cut = if d.once(3) { d.below(8) as u64 } else { 0 };
            if cut == 0 || cut > bits { bytes } else { heap::make_sub_binary(h.process(), root, off, bits - cut) }
        }
        7 => Eterm::NIL,
        8 | 9 => {
            let elems: Vec<_> = (0..d.below(5)).map(|_| term(h, d, depth - 1)).collect();
            h.tuple(&elems)
        }
        10 | 11 => {
            let mut list = if d.once(8) { term(h, d, 0) } else { Eterm::NIL };
            for _ in 0..d.below(5) {
                let head = term(h, d, depth - 1);
                list = h.cons(head, list);
            }
            list
        }
        _ => {
            let len = if d.once(5) { 33 + d.below(100) } else { d.below(6) };
            let pairs: Vec<_> = (0..len).map(|i| (if len > 6 { Eterm::small(i as i64) } else { term(h, d, depth - 1) }, term(h, d, if len > 6 { 0 } else { depth - 1 }))).collect();
            crate::map::from_pairs(h.process(), &pairs)
        }
    }
}

/// What is not whole about `term`.
fn broken(term: Eterm) -> Option<String> {
    // What is looked at with is not the scope's.
    let _root = crate::account::switch(None);
    let (mut stack, mut seen) = (vec![term], HashSet::new());
    while let Some(t) = stack.pop() {
        if t.is_immed() || seen.len() > 20_000 || !seen.insert(t.0) {
            continue;
        }
        if t.is_bitstring() {
            let (root, off) = crate::binary::unwrap_root(t);
            let (has, size) = (crate::binary::bit_size(root), crate::binary::bit_size(t));
            if off.checked_add(size).is_none_or(|end| end > has) {
                return Some(format!("{size} bits from {off} on of {has}"));
            }
            // And they can be read.
            let (base, off, _) = crate::binary::parts(t);
            if size > 0 {
                std::hint::black_box(crate::binary::read_bits(base, off + size - 1, 1));
            }
            continue;
        }
        if let Some(BoxedView::Bignum { neg, limbs }) = t.is_bignum().then(|| boxed_view(t)) {
            let small = limbs.len() == 1 && (limbs[0] <= crate::term::MAX_SMALL as u64 || neg && limbs[0] == crate::term::MIN_SMALL.unsigned_abs());
            if limbs.last().is_none_or(|&l| l == 0) || small || limbs.len() > crate::bignum::BIG_ARITY_MAX {
                return Some(format!("an integer of {limbs:x?}"));
            }
            continue;
        }
        if t.is_float() && !t.float_value().is_finite() {
            return Some(format!("the float {}", t.float_value()));
        }
        if t.is_map() {
            let entries = crate::map::entries(t);
            if entries.len() != crate::map::size(t) {
                return Some(format!("a map of {} with {}", crate::map::size(t), entries.len()));
            }
            if let Some((k, _)) = entries.iter().find(|(k, v)| crate::map::get(t, *k).is_none_or(|own| own.0 != v.0)) {
                return Some(format!("a map that does not find its key {k}"));
            }
            stack.extend(entries.iter().flat_map(|&(k, v)| [k, v]));
            continue;
        }
        heap::for_each_child(t, |child| stack.push(child));
    }
    None
}

// ------------------------------------------------------------------------------------------
// The kinds
// ------------------------------------------------------------------------------------------

/// What is called.
enum Act {
    /// This, by name, with these.
    Call(String, Vec<Eterm>),
    /// Something that is no builtin, which has been called and answered this, or that this is wrong.
    Did(Option<Eterm>, Option<String>),
}

fn act(name: &str, args: &[Eterm]) -> Act {
    Act::Call(format!("{name}/{}", args.len()), args.to_vec())
}

// A generator can itself call a trapping builtin. Its continuation
// belongs to the same pinned state as the rest of the case.
macro_rules! kinds {
    ($(($name:literal, $root:literal, $generate:ident)),+ $(,)?) => {
        const KINDS: &[(&str, bool)] = &[$(($name, $root)),+];

        async fn generate(name: &str, h: &mut Proc, d: &mut Dice) -> Act {
            match name {
                $($name => $generate(h, d).await,)+
                _ => unreachable!(),
            }
        }
    };
}

kinds! {
    ("patterns", false, patterns),
    ("match specifications", false, specifications),
    ("continuations", false, continuations),
    ("external terms", false, external),
    ("packets", true, packets),
    ("bytes", false, bytes),
    ("numbers", false, numbers),
    ("text", false, text),
    ("iterators", false, iterators),
    ("times", false, times),
    ("bits", false, bits),
    ("tables", false, tables),
    ("options", false, options),
    ("checksums", false, checksums),
    ("digests", false, digests),
    ("specifications of events", true, events),
    ("external terms of the program", true, external),
}

fn pattern_text(d: &mut Dice, depth: usize, out: &mut String) {
    for _ in 0..1 + d.below(4) {
        match d.below(if depth == 0 { 6 } else { 16 }) {
            0..=2 => out.push(d.of(&['a', 'b', 'c', 'A', '1', ' ', '\n', '\r', '\u{e9}', '\u{4e2d}', '_', '.', '^', '$', '|'])),
            3 | 4 => out.push_str(d.of(&[
                "\\w", "\\W", "\\d", "\\b", "\\B", "\\A", "\\z", "\\Z", "\\G", "\\K", "\\R", "\\X", "\\h", "\\H", "\\N", "\\C", "\\v", "\\s", "\\S", "\\p{L}",
                "\\P{Lu}", "\\x{4e2d}", "\\x{}", "\\xe9", "\\Qa.b\\E", "\\Q", "\\E", "\\1", "\\2", "\\9", "\\10", "\\g{-1}", "\\g1", "\\k<n>", "\\k{x}", "\\0", "\\012", "\\cA",
                "\\", "\\o{101}", "\\N{U+41}", "\\a", "\\e",
            ])),
            5 => out.push_str(d.of(&[
                "[a-c]", "[^a]", "[]a]", "[^]a]", "[\\d-z]", "[[:alpha:]_]", "[[:^digit:]]", "[\\x{4e00}-\\x{9fff}]", "[a-\\x{10ffff}]", "[^\\W\\d]", "[\\Qa-c\\E]", "[z-a]", "[", "[\\b]", "[\\R]",
                "[\u{e9}-\u{ff}b]", "(*ACCEPT)", "(*FAIL)", "(*COMMIT)", "(*PRUNE)", "(*SKIP)", "(*THEN)", "(*MARK:m)", "(*SKIP:m)", "(*UTF)", "(*UCP)", "(*ANYCRLF)", "(*NOTEMPTY)",
                "(*LIMIT_MATCH=5)", "(?i)", "(?s-i)", "(?x)", "(?#c)", "(?J)", "(?U)", "(?^)", "(?C1)",
            ])),
            6 => out.push_str(d.of(&["(?R)", "(?1)", "(?2)", "(?-1)", "(?+1)", "(?&n)", "(?P>n)", "(?P=n)", "(?0)", "(?99)"])),
            _ => {
                out.push_str(d.of(&[
                    "(", "(", "(", "(?:", "(?<n>", "(?<x>", "(?P<n>", "(?'x'", "(?|", "(?=", "(?!", "(?<=", "(?<!", "(?>", "(?i:", "(?(1)", "(?(<n>)", "(?(R)", "(?(R1)", "(?(?=a)", "(?(?<!a)", "(?(DEFINE)",
                ]));
                pattern_text(d, depth - 1, out);
                if d.once(3) {
                    out.push('|');
                    pattern_text(d, depth - 1, out);
                }
                if !d.once(50) {
                    out.push(')');
                }
            }
        }
        if d.once(3) {
            out.push_str(d.of(&["*", "+", "?", "*?", "+?", "??", "*+", "++", "?+", "{2}", "{0}", "{1,3}", "{2,}", "{,2}", "{0,1}?", "{3,1}", "{65535}", "{65536}", "{1,2}+", "{"]));
        }
    }
}

fn pair(h: &mut Proc, key: &str, value: Eterm) -> Eterm {
    h.tuple(&[atom(key), value])
}

async fn patterns(h: &mut Proc, d: &mut Dice) -> Act {
    let mut source = String::new();
    pattern_text(d, 3, &mut source);
    let mut source = source.into_bytes();
    if d.once(10) {
        d.spoil(&mut source);
    }
    let mut subject = Vec::new();
    for _ in 0..d.below(30) {
        subject.extend_from_slice(d.of(&["a", "b", "c", "aa", "ab", "A", "1", " ", "\n", "\r\n", "\r", "\u{e9}", "\u{4e2d}", "\u{1f600}", "e\u{301}", "_", "\0"]).as_bytes());
    }
    if d.once(10) {
        d.spoil(&mut subject);
    }
    let longer = d.once(40);
    if longer {
        subject = subject.repeat(200);
    }
    let bytes = subject.len();
    let (own, subject) = (iodata(h, d, &source), iodata(h, d, &subject));
    let mut options = Vec::new();
    for _ in 0..d.below(4) {
        let option = d.of(&[
            "unicode", "unicode", "anchored", "caseless", "dollar_endonly", "dotall", "extended", "firstline", "multiline", "no_auto_capture", "dupnames", "ungreedy", "bsr_anycrlf", "bsr_unicode",
            "no_start_optimize", "ucp", "never_utf",
        ]);
        options.push(atom(option));
    }
    if d.once(5) {
        let newline = atom(d.of(&["cr", "lf", "crlf", "anycrlf", "any", "nul"]));
        options.push(pair(h, "newline", newline));
    }
    let what = d.below(12);
    if what == 0 || what == 1 {
        if d.once(3) {
            options.push(atom("export"));
        }
        let options = h.list(&options);
        let compiled = call(h, builtin("re:compile/2"), &[own, options]).await;
        let Ok(compiled) = compiled else { return Act::Did(None, None) };
        let compiled = compiled.tuple_elems()[1];
        if compiled.is_tuple() && compiled.arity() == 5 {
            let mut elems = compiled.tuple_elems().to_vec();
            let name = if elems[0] == atom("re_pattern") { "re:inspect" } else { "re:import" };
            if d.once(2) {
                elems[1 + d.below(4)] = term(h, d, 1);
            }
            // As an earlier release had it: a source, which need not be one.
            if name == "re:inspect" && d.once(2) {
                elems[4] = h.binary(&[b"beamrtRE", &[d.next() as u8][..], &source].concat());
            }
            let compiled = h.tuple(&elems);
            return if name == "re:import" { act(name, &[compiled]) } else if d.once(3) { act(name, &[compiled, atom("namelist")]) } else { act("re:run", &[subject, compiled]) };
        }
        return Act::Did(Some(compiled), None);
    }
    for _ in 0..d.below(3) {
        let option = atom(d.of(&["global", "global", "notbol", "noteol", "notempty", "notempty_atstart", "report_errors"]));
        options.push(option);
    }
    if d.once(4) {
        let n = if d.once(4) { d.edge() } else { d.below(bytes + 2) as i64 };
        let n = h.int(n);
        options.push(pair(h, "offset", n));
    }
    match what {
        2..=7 => {
            if d.once(3) {
                let which = if d.once(2) {
                    atom(d.of(&["all", "all_but_first", "all_names", "first", "none"]))
                } else {
                    let asked: Vec<_> = (0..d.below(5)).map(|_| match d.below(5) {
                        0 => atom(d.of(&["n", "x"])),
                        1 => h.binary(b"n"),
                        2 => number(h, d),
                        _ => Eterm::small(d.below(5) as i64),
                    }).collect();
                    h.list(&asked)
                };
                let way = atom(d.of(&["index", "list", "binary", "binary"]));
                options.push(h.tuple(&[atom("capture"), which, way]));
            }
            let options = h.list(&options);
            act("re:run", &[subject, own, options])
        }
        8 | 9 => {
            let by = d.bytes(8, b"\\&12g{}a0-<>");
            let by = iodata(h, d, &by);
            let way = atom(d.of(&["iodata", "list", "binary", "binary"]));
            options.push(pair(h, "return", way));
            let options = h.list(&options);
            act("re:replace", &[subject, own, by, options])
        }
        _ => {
            options.retain(|o| *o != atom("global"));
            let way = atom(d.of(&["iodata", "list", "binary", "binary"]));
            options.push(pair(h, "return", way));
            if d.once(2) {
                let parts = if d.once(2) { atom("infinity") } else { number(h, d) };
                options.push(pair(h, "parts", parts));
            }
            options.extend(d.once(3).then(|| atom("group")));
            options.extend(d.once(3).then(|| atom("trim")));
            let options = h.list(&options);
            act("re:split", &[subject, own, options])
        }
    }
}

/// What a clause asks for, `depth` levels of it.
fn expression(h: &mut Proc, d: &mut Dice, depth: usize) -> Eterm {
    if depth == 0 || d.once(3) {
        return match d.below(6) {
            0..=2 => atom(d.of(&["$1", "$2", "$3", "$_", "$$"])),
            3 => {
                let own = term(h, d, 1);
                pair(h, "const", own)
            }
            4 => number(h, d),
            _ => term(h, d, 1),
        };
    }
    let (name, arity) = d.of(&[
        ("is_atom", 1), ("is_list", 1), ("not", 1), ("+", 1), ("-", 1), ("bnot", 1), ("abs", 1), ("hd", 1), ("tl", 1), ("length", 1), ("tuple_size", 1), ("size", 1), ("byte_size", 1), ("bit_size", 1),
        ("map_size", 1), ("float", 1), ("trunc", 1), ("round", 1), ("ceil", 1), ("floor", 1), ("node", 1), ("self", 0), ("node", 0), ("<", 2), ("=:=", 2), ("==", 2), ("and", 2), ("or", 2), ("xor", 2),
        ("+", 2), ("-", 2), ("*", 2), ("/", 2), ("div", 2), ("rem", 2), ("band", 2), ("bor", 2), ("bxor", 2), ("bsl", 2), ("bsr", 2), ("element", 2), ("map_get", 2), ("is_map_key", 2), ("is_function", 2),
        ("min", 2), ("max", 2), ("binary_part", 2), ("binary_part", 3), ("is_record", 3), ("is_record", 2), ("is_integer", 3), ("andalso", 2), ("andalso", 3), ("orelse", 2), ("orelse", 1), ("return_trace", 0), ("message", 1),
        ("element", 2), ("element", 2), ("{}", 2), ("{}", 1), ("[]", 2), ("{}", 3),
    ]);
    let mut own: Vec<_> = (0..arity).map(|_| expression(h, d, depth - 1)).collect();
    match name {
        "{}" => {
            let inner = h.tuple(&own);
            h.tuple(&[inner])
        }
        "[]" => h.list(&own),
        _ => {
            own.insert(0, atom(name));
            h.tuple(&own)
        }
    }
}

fn clause(h: &mut Proc, d: &mut Dice) -> [Eterm; 3] {
    let head = match d.below(6) {
        0 => atom("_"),
        1 => atom("$1"),
        2 => {
            let own = [term(h, d, 1), atom("$1"), atom("$2")];
            h.tuple(&own[d.below(3)..])
        }
        _ => {
            let own = [atom(d.of(&["$1", "$2", "_"])), atom(d.of(&["$1", "$2", "_"])), if d.once(3) { term(h, d, 1) } else { atom("$3") }];
            h.tuple(&own[..1 + d.below(3)])
        }
    };
    let guards: Vec<_> = (0..d.below(3)).map(|_| expression(h, d, 2)).collect();
    let body: Vec<_> = (0..1 + d.below(2)).map(|_| expression(h, d, 2)).collect();
    [head, h.list(&guards), h.list(&body)]
}

fn specification(h: &mut Proc, d: &mut Dice) -> Eterm {
    let clauses: Vec<_> = (0..1 + d.below(2)).map(|_| clause(h, d)).collect();
    let mut clauses: Vec<_> = clauses.iter().map(|own| h.tuple(own)).collect();
    if d.once(30) {
        clauses.push(term(h, d, 2));
    }
    h.list(&clauses)
}

/// Where the tables that [`play`] makes are on the roots.
const TABLES: [usize; 4] = [0, 1, 2, 3];

/// An object, mostly with a key that others have.
fn object(h: &mut Proc, d: &mut Dice) -> Eterm {
    let key = match d.below(4) {
        0 => term(h, d, 1),
        1 => h.float(d.below(20) as f64),
        _ => Eterm::small(d.below(20) as i64),
    };
    let own = [key, term(h, d, 2), number(h, d)];
    h.tuple(&own[..1 + d.below(3)])
}

async fn table(h: &mut Proc, d: &mut Dice) -> Eterm {
    let table = h.root(d.of(&TABLES));
    for _ in 0..d.below(4) {
        let own = object(h, d);
        let _ = call(h, builtin("ets:insert/2"), &[table, own]).await;
    }
    table
}

async fn specifications(h: &mut Proc, d: &mut Dice) -> Act {
    let table = table(h, d).await;
    let spec = specification(h, d);
    match d.below(12) {
        0 => act("ets:select", &[table, spec]),
        1 => act("ets:select", &[table, spec, Eterm::small(1 + d.below(4) as i64)]),
        2 => act("ets:select_reverse", &[table, spec]),
        3 => act("ets:select_count", &[table, spec]),
        4 => act("ets:select_delete", &[table, spec]),
        5 | 6 => {
            // What replaces an object has its key.
            let own = object(h, d);
            let mut own = own.tuple_elems().to_vec();
            own[0] = atom("$1");
            let (head, same) = (h.tuple(&[atom("$1"), atom("$2")]), h.tuple(&own));
            let body = h.tuple(&[same]);
            let body = h.list(&[body]);
            let clause = h.tuple(&[head, Eterm::NIL, body]);
            let spec = if d.once(2) { h.list(&[clause]) } else { spec };
            act("ets:select_replace", &[table, spec])
        }
        7 => {
            let [head, ..] = clause(h, d);
            let name = d.of(&["ets:match", "ets:match_object"]);
            act(name, &[table, head])
        }
        8 => {
            let [head, ..] = clause(h, d);
            let name = d.of(&["ets:match", "ets:match_object"]);
            act(name, &[table, head, Eterm::small(d.below(4) as i64)])
        }
        9 | 10 => {
            let Ok(compiled) = call(h, builtin("ets:match_spec_compile/1"), &[spec]).await else { return Act::Did(None, None) };
            let objects: Vec<_> = (0..d.below(5)).map(|_| object(h, d)).collect();
            let (objects, tail) = (h.list(&objects), if d.once(10) { term(h, d, 1) } else { Eterm::NIL });
            act("ets:match_spec_run_r", &[objects, compiled, tail])
        }
        _ => act("ets:is_compiled_ms", &[spec]),
    }
}

async fn events(h: &mut Proc, d: &mut Dice) -> Act {
    let (own, spec) = (object(h, d), specification(h, d));
    if d.once(2) {
        return act("erlang:match_spec_test", &[own, spec, atom("table")]);
    }
    let own = own.tuple_elems().to_vec();
    let own = h.list(&own);
    act("erlang:match_spec_test", &[own, spec, atom("trace")])
}

/// `t` with something else in it.
fn changed(h: &mut Proc, d: &mut Dice, t: Eterm) -> Eterm {
    if t.is_tuple() && t.arity() > 0 {
        let mut elems = t.tuple_elems().to_vec();
        let at = d.below(elems.len());
        elems[at] = match d.below(4) {
            0 => elems[d.below(elems.len())],
            _ => changed(h, d, elems[at]),
        };
        return h.tuple(&elems);
    }
    if t.is_cons() && d.once(2) {
        let (head, tail) = (t.head(), t.tail());
        return if d.once(2) { let head = changed(h, d, head); h.cons(head, tail) } else { let tail = changed(h, d, tail); h.cons(head, tail) };
    }
    if let Some(n) = t.as_small().filter(|_| d.once(2)) {
        return h.int(n.wrapping_add(d.edge()));
    }
    term(h, d, 1)
}

async fn continuations(h: &mut Proc, d: &mut Dice) -> Act {
    let table = table(h, d).await;
    let name = d.of(&["select", "select_reverse", "match", "match_object"]);
    let [head, guards, body] = clause(h, d);
    let what = if name.starts_with("select") {
        let (head, guards, body) = if d.once(2) { (atom("$1"), Eterm::NIL, h.list(&[atom("$_")])) } else { (head, guards, body) };
        let clause = h.tuple(&[head, guards, body]);
        h.list(&[clause])
    } else {
        head
    };
    let limit = Eterm::small(1 + d.below(3) as i64);
    let Ok(part) = call(h, builtin(&format!("ets:{name}/3")), &[table, what, limit]).await else { return Act::Did(None, None) };
    if !part.is_tuple() {
        return Act::Did(Some(part), None);
    }
    let mut next = part.tuple_elems()[1];
    for _ in 0..d.below(3) {
        next = changed(h, d, next);
    }
    if d.once(4) {
        // What it says of the table need no longer be so.
        let _ = call(h, builtin("ets:delete_all_objects/1"), &[table]).await;
    }
    let name = if d.once(8) { d.of(&["select", "select_reverse", "match", "match_object"]) } else { name };
    act(&format!("ets:{name}"), &[next])
}

async fn external(h: &mut Proc, d: &mut Dice) -> Act {
    let own = term(h, d, 3);
    let mut written = if d.once(6) {
        written_by_hand(d, 3)
    } else {
        let compressed = pair(h, "compressed", Eterm::small(d.below(10) as i64));
        let version = pair(h, "minor_version", Eterm::small(d.below(3) as i64));
        let options = [compressed, version, atom("deterministic")];
        let options = h.list(&options[d.below(4).min(3)..]);
        let Ok(bytes) = call(h, builtin("erlang:term_to_binary/2"), &[own, options]).await else { return Act::Did(None, None) };
        crate::binary::to_bytes(bytes)
    };
    if d.once(8) {
        // As it was, it is what it was.
        let bytes = bytes_term(h, d, &written);
        let same = call(h, builtin("erlang:binary_to_term/1"), &[bytes]).await.is_ok_and(|read| crate::term::eq_exact(read, own));
        if written.len() > 1 && same {
            return Act::Did(None, None);
        }
    }
    d.spoil(&mut written);
    let bytes = bytes_term(h, d, &written);
    match d.below(5) {
        0 => {
            let options = [atom("used"), atom("safe")];
            let options = h.list(&options[..1 + d.below(2)]);
            act("erlang:binary_to_term", &[bytes, options])
        }
        1 => act("erlang:external_size", &[own]),
        _ => act("erlang:binary_to_term", &[bytes]),
    }
}

/// An external term of any tags with any lengths.
fn written_by_hand(d: &mut Dice, depth: usize) -> Vec<u8> {
    fn one(d: &mut Dice, depth: usize, out: &mut Vec<u8>) {
        let tag = d.of(&[97u8, 98, 70, 99, 100, 115, 118, 119, 104, 105, 106, 107, 108, 109, 77, 110, 111, 116, 112, 113, 88, 90, 89, 120, 103, 114, 101, 102, 82, 78, 68, 121, 117]);
        out.push(tag);
        let n = d.below(5) as u32;
        let of: usize = match tag {
            97 => 1,
            98 => 4,
            70 => 8,
            99 => 31,
            100 | 107 | 118 => {
                out.extend_from_slice(&(n as u16).to_be_bytes());
                n as usize
            }
            115 | 119 | 110 => {
                out.push(n as u8);
                n as usize + usize::from(tag == 110)
            }
            109 | 111 => {
                out.extend_from_slice(&n.to_be_bytes());
                n as usize + usize::from(tag == 111)
            }
            77 => {
                out.extend_from_slice(&n.to_be_bytes());
                out.push(d.below(10) as u8);
                n as usize
            }
            104 | 105 | 108 | 116 => {
                if tag == 104 { out.push(n as u8) } else { out.extend_from_slice(&n.to_be_bytes()) }
                let of = if tag == 116 { 2 * n } else { n + u32::from(tag == 108) };
                if depth > 0 {
                    (0..of).for_each(|_| one(d, depth - 1, out));
                }
                0
            }
            113 => {
                (0..2).for_each(|_| out.extend_from_slice(&[119, 1, b'a']));
                out.extend_from_slice(&[97, n as u8]);
                0
            }
            _ => d.below(30),
        };
        let bytes = d.bytes(0, &[]);
        out.extend_from_slice(&bytes);
        (0..of).for_each(|_| out.push(d.of(&[0, 1, 97, 255])));
    }
    let mut out = vec![131];
    if d.once(4) {
        out.push(80);
        out.extend_from_slice(&d.of(&[0u32, 5, 100, 1 << 20, u32::MAX]).to_be_bytes());
    }
    one(d, depth, &mut out);
    out
}

async fn packets(h: &mut Proc, d: &mut Dice) -> Act {
    let way = d.of(&["raw", "0", "1", "2", "4", "asn1", "cdr", "sunrm", "fcgi", "tpkt", "line", "http", "httph", "http_bin", "httph_bin", "ssl_tls"]);
    let mut bytes = match d.below(4) {
        0 => d.bytes(40, &[]),
        1 => d.bytes(20, &[0, 1, 2, 3, 0x30, 0x80, 0x84, 0xff, 22]),
        2 => d.of(&[&b"GET /a?b=c HTTP/1.1\r\nHost: x\r\n\r\n"[..], b"HTTP/1.1 200 OK\r\nA:\tb\r\n c\r\n\r\n", b"CONNECT a:443 HTTP/1.0\r\n", b"GET http://a:99999999999/b HTTP/1.1\r\n", b"OPTIONS * HTTP/9.9\r\n"]).to_vec(),
        _ => d.bytes(60, b"GETHTP/1. \r\n:aA\t*\\\0"),
    };
    if d.once(2) {
        d.spoil(&mut bytes);
    }
    let bytes = bytes_term(h, d, &bytes);
    let mut options = Vec::new();
    for name in ["packet_size", "line_length", "line_delimiter"] {
        if d.once(3) {
            let n = number(h, d);
            options.push(pair(h, name, n));
        }
    }
    let options = h.list(&options);
    let way = way.parse().map_or_else(|_| atom(way), Eterm::small);
    act("erlang:decode_packet", &[way, bytes, options])
}

async fn bytes(h: &mut Proc, d: &mut Dice) -> Act {
    let alphabet = d.of(&[&b"ab"[..], b"abc\0\xff", b""]);
    let most = if d.once(10) { 2000 } else { 40 };
    let own = d.bytes(most, alphabet);
    let size = own.len() as i64;
    let subject = bytes_term(h, d, &own);
    let place = |h: &mut Proc, d: &mut Dice| {
        let n = if d.once(5) { d.edge() } else { d.below(size as usize + 3) as i64 };
        h.int(n)
    };
    let span = |h: &mut Proc, d: &mut Dice| {
        let from = d.below(size as usize + 1) as i64;
        let len = if d.once(2) { -(d.below(from as usize + 2) as i64) } else { d.below((size - from) as usize + 2) as i64 };
        let (from, len) = if d.once(8) { (d.edge(), d.edge()) } else { (from, len) };
        [h.int(from), h.int(len)]
    };
    let one = |h: &mut Proc, d: &mut Dice| {
        let own = d.bytes(4, alphabet);
        bytes_term(h, d, &own)
    };
    let pattern = async |h: &mut Proc, d: &mut Dice| {
        if d.once(2) {
            return one(h, d);
        }
        let own: Vec<_> = (0..1 + d.below(5)).map(|_| one(h, d)).collect();
        let own = h.list(&own);
        if d.once(3) { call(h, builtin("binary:compile_pattern/1"), &[own]).await.unwrap_or(own) } else { own }
    };
    match d.below(20) {
        0..=3 => {
            let pattern = pattern(h, d).await;
            let span = span(h, d);
            let span = h.tuple(&span);
            let scope = pair(h, "scope", span);
            let options = h.list(&[scope][d.below(2)..]);
            let name = d.of(&["binary:match", "binary:matches"]);
            act(name, &[subject, pattern, options])
        }
        4 | 5 => {
            let pattern = pattern(h, d).await;
            let [from, len] = span(h, d);
            let span = h.tuple(&[from, len]);
            let all = [pair(h, "scope", span), atom("global"), atom("trim"), atom("trim_all")];
            let options: Vec<_> = all.into_iter().filter(|_| d.once(2)).collect();
            let options = h.list(&options);
            act("binary:split", &[subject, pattern, options])
        }
        6 | 7 => {
            let (pattern, by) = (pattern(h, d).await, one(h, d));
            let [from, len] = span(h, d);
            let span = h.tuple(&[from, len]);
            let at = place(h, d);
            let places = [at, place(h, d)];
            let at = if d.once(2) { at } else { h.list(&places) };
            let all = [pair(h, "scope", span), atom("global"), pair(h, "insert_replaced", at)];
            let options: Vec<_> = all.into_iter().filter(|_| d.once(2)).collect();
            let options = h.list(&options);
            act("binary:replace", &[subject, pattern, by, options])
        }
        8 => {
            let [from, len] = span(h, d);
            let name = d.of(&["binary:part", "erlang:binary_part", "binary:bin_to_list"]);
            act(name, &[subject, from, len])
        }
        9 => {
            let span = span(h, d);
            let span = h.tuple(&span);
            let name = d.of(&["binary:part", "erlang:binary_part", "binary:bin_to_list"]);
            act(name, &[subject, span])
        }
        10 => {
            let at = place(h, d);
            act("erlang:split_binary", &[subject, at])
        }
        11 => {
            let at = [place(h, d), place(h, d)];
            act("erlang:binary_to_list", &[subject, at[0], at[1]])
        }
        12 => {
            let at = place(h, d);
            act("binary:at", &[subject, at])
        }
        13 => {
            let way = atom(d.of(&["big", "little"]));
            let name = d.of(&["binary:encode_unsigned", "binary:decode_unsigned"]);
            let n = number(h, d);
            act(name, &[if name.contains("encode") { n } else { subject }, way])
        }
        14 => {
            let own: Vec<_> = (0..1 + d.below(3)).map(|_| one(h, d)).collect();
            let own = h.list(&own);
            act(d.of(&["binary:longest_common_prefix", "binary:longest_common_suffix"]), &[own])
        }
        15 => {
            let times = if d.once(8) { d.edge() } else { d.below(5) as i64 };
            let times = h.int(times);
            act("binary:copy", &[subject, times])
        }
        16 => {
            let (a, b) = (term(h, d, 2), term(h, d, 2));
            let list = h.list(&[a, subject, b]);
            let name = d.of(&["erlang:list_to_bitstring", "erlang:list_to_binary", "erlang:iolist_to_binary", "erlang:iolist_size", "erlang:iolist_to_iovec"]);
            act(name, &[list])
        }
        17 => act(d.of(&["binary:first", "binary:last", "binary:referenced_byte_size", "erlang:bitstring_to_list", "erlang:byte_size", "erlang:bit_size", "binary:copy"]), &[subject]),
        18 => {
            let list = h.list(&[subject]);
            let pattern = pattern(h, d).await;
            act("binary:match", &[if d.once(4) { list } else { subject }, pattern])
        }
        _ => {
            let own = term(h, d, 0);
            act("erlang:bitstring_to_list", &[own])
        }
    }
}

async fn numbers(h: &mut Proc, d: &mut Dice) -> Act {
    let (a, b) = (number(h, d), number(h, d));
    if d.once(4) && b != Eterm::small(0) {
        // The quotient times the divisor and the rest is the number.
        let parts: Result<_, bif::Exc> = async {
            let q = call(h, builtin("erlang:div/2"), &[a, b]).await?;
            let product = call(h, builtin("erlang:*/2"), &[q, b]).await?;
            let rest = call(h, builtin("erlang:rem/2"), &[a, b]).await?;
            Ok((product, rest))
        }.await;
        let Ok((product, rest)) = parts else { return Act::Did(None, Some(format!("{a} div {b} fails"))) };
        let whole = call(h, builtin("erlang:+/2"), &[product, rest]).await;
        let same = whole.is_ok_and(|whole| crate::term::eq_exact(whole, a));
        return Act::Did(whole.ok(), (!same).then(|| format!("{a} div {b}")));
    }
    if d.once(4) {
        let n = Eterm::small(d.below(200) as i64);
        let there = call(h, builtin("erlang:bsl/2"), &[a, n]).await;
        let back = match there { Ok(there) => call(h, builtin("erlang:bsr/2"), &[there, n]).await, Err(e) => Err(e) };
        let same = back.is_ok_and(|back| crate::term::eq_exact(back, a));
        return Act::Did(back.ok(), (!same).then(|| format!("{a} bsl {n}")));
    }
    if d.once(4) {
        let base = Eterm::small(2 + d.below(35) as i64);
        let (write, read) = d.of(&[("erlang:integer_to_binary/2", "erlang:binary_to_integer/2"), ("erlang:integer_to_list/2", "erlang:list_to_integer/2")]);
        let text = call(h, builtin(write), &[a, base]).await;
        let back = match text { Ok(text) => call(h, builtin(read), &[text, base]).await, Err(e) => Err(e) };
        let same = back.is_ok_and(|back| crate::term::eq_exact(back, a));
        return Act::Did(back.ok(), (!same).then(|| format!("{a} in base {base}")));
    }
    let name = d.of(&[
        "+", "-", "*", "/", "div", "rem", "band", "bor", "bxor", "bsl", "bsr", "max", "min", "==", "/=", "=:=", "<", ">", "=<", ">=", "abs", "bnot", "float", "trunc", "round", "ceil", "floor",
    ]);
    let x = if d.once(5) { h.float(f64::from_bits(d.next() & !(0x400 << 52))) } else { a };
    if matches!(name, "abs" | "bnot" | "float" | "trunc" | "round" | "ceil" | "floor") { act(&format!("erlang:{name}"), &[x]) } else { act(&format!("erlang:{name}"), &[x, b]) }
}

async fn text(h: &mut Proc, d: &mut Dice) -> Act {
    let digits = if d.once(20) { 3000 } else { 40 };
    let own = match d.below(4) {
        0 => d.bytes(digits, b"0123456789"),
        1 => d.bytes(digits, b"0123456789abzAZ+-.eE"),
        2 => {
            let (whole, rest, power) = (d.bytes(25, b"0123456789"), d.bytes(25, b"0123456789"), d.bytes(4, b"0123456789"));
            [&whole[..], b".", &rest, d.of(&[&b"e"[..], b"E-", b"e+", b""]), &power].concat()
        }
        _ => {
            let mut own = Vec::new();
            for _ in 0..d.below(12) {
                own.extend_from_slice(d.of(&["a", "\u{e9}", "\u{4e2d}", "\u{1f600}", "\0", "\u{d7ff}"]).as_bytes());
            }
            if d.once(2) {
                d.spoil(&mut own);
            }
            own
        }
    };
    let own = [d.of(&[&b""[..], b"-", b"+", b"00000"]), &own].concat();
    let base = if d.once(10) { number(h, d) } else { Eterm::small(2 + d.below(35) as i64) };
    let list: Vec<_> = own.iter().map(|&b| Eterm::small(b.into())).collect();
    let (list, bytes) = (h.list(&list), bytes_term(h, d, &own));
    let encoding = |d: &mut Dice| atom(d.of(&["latin1", "unicode", "utf8", "utf16", "utf32"]));
    let ordered = |h: &mut Proc, d: &mut Dice| {
        let order = atom(d.of(&["big", "little"]));
        let name = d.of(&["utf16", "utf32"]);
        if d.once(2) { pair(h, name, order) } else { encoding(d) }
    };
    let chardata = |h: &mut Proc, d: &mut Dice| {
        let mut parts = vec![bytes];
        for _ in 0..d.below(4) {
            parts.push(if d.once(2) { let n = d.edge(); h.int(n) } else { term(h, d, 1) });
        }
        let end = if d.once(3) { bytes } else { Eterm::NIL };
        if d.once(3) { return bytes }
        heap::make_list_with_tail(h.process(), &parts, end)
    };
    match d.below(16) {
        0 => act("erlang:binary_to_integer", &[bytes, base]),
        1 => act("erlang:list_to_integer", &[list, base]),
        2 => act("erlang:binary_to_float", &[bytes]),
        3 => act("erlang:list_to_float", &[list]),
        4 => act("string:list_to_float", &[list]),
        5 => act("erts_internal:list_to_integer", &[list, base]),
        6 | 7 => {
            let x = h.float(f64::from_bits(d.next() & !(0x400 << 52)) * d.of(&[1.0, 1e300, 1e-300]));
            let n = if d.once(3) { d.edge() } else { d.below(20) as i64 };
            let n = h.int(n);
            let options = [pair(h, d.of(&["decimals", "scientific"]), n), atom(d.of(&["compact", "short"]))];
            let options = h.list(&options[..1 + d.below(2)]);
            act(d.of(&["erlang:float_to_binary", "erlang:float_to_list"]), &[x, options])
        }
        8..=10 => {
            let (data, from, to) = (chardata(h, d), ordered(h, d), ordered(h, d));
            act("unicode:characters_to_binary", &[data, from, to])
        }
        11 => {
            let (data, from) = (chardata(h, d), ordered(h, d));
            act("unicode:characters_to_list", &[data, from])
        }
        12 => {
            let way = encoding(d);
            act(d.of(&["erlang:binary_to_atom", "erlang:binary_to_existing_atom"]), &[if d.once(9) { bytes } else { h.binary(b"ab") }, way])
        }
        13 => act(d.of(&["erlang:list_to_existing_atom", "erlang:list_to_ref", "erlang:list_to_pid"]), &[list]),
        14 => act("erts_internal:binary_to_integer", &[bytes, base]),
        _ => {
            let own = term(h, d, 2);
            let limit = if d.once(3) { number(h, d) } else { Eterm::small(d.below(40) as i64) };
            act("erts_internal:term_to_string", &[own, limit])
        }
    }
}

async fn iterators(h: &mut Proc, d: &mut Dice) -> Act {
    let len = d.of(&[0, 3, 32, 33, 200, 1500]);
    let pairs: Vec<_> = (0..len).map(|i| (Eterm::small(i * 7), Eterm::small(i))).collect();
    let map = crate::map::from_pairs(h.process(), &pairs);
    let path = match d.below(4) {
        0 => {
            let limbs = [d.next() >> d.below(64), d.next() >> d.below(64)];
            heap::make_bignum(h.process(), false, &limbs)
        }
        1 => number(h, d),
        2 => term(h, d, 1),
        _ => Eterm::small(d.below(40) as i64),
    };
    let way = match d.below(3) {
        0 => Eterm::NIL,
        1 => term(h, d, 1),
        _ => atom("iterator"),
    };
    match d.below(5) {
        0 | 1 => {
            // One that is good, and then not.
            let mut next = map;
            for _ in 0..d.below(4) {
                let Ok(got) = call(h, builtin("erts_internal:mc_iterator/1"), &[next]).await else { return Act::Did(None, None) };
                let mut end = got;
                while end.is_tuple() && end.arity() == 3 {
                    end = end.tuple_elems()[2];
                }
                if !end.is_cons() {
                    break;
                }
                next = end;
            }
            let next = if d.once(2) { changed(h, d, next) } else { next };
            act(d.of(&["erts_internal:mc_iterator", "erts_internal:mc_refill"]), &[next])
        }
        2 => {
            let next = h.cons(path, map);
            act(d.of(&["erts_internal:mc_iterator", "erts_internal:mc_refill"]), &[next])
        }
        _ => {
            let map = if d.once(20) { term(h, d, 1) } else { map };
            act("erts_internal:map_next", &[path, map, way])
        }
    }
}

async fn times(h: &mut Proc, d: &mut Dice) -> Act {
    let unit = |h: &mut Proc, d: &mut Dice| match d.below(3) {
        0 => number(h, d),
        _ => atom(d.of(&["native", "nanosecond", "microsecond", "millisecond", "second", "perf_counter", "seconds"])),
    };
    let date = |h: &mut Proc, d: &mut Dice| {
        let mut part = |most: usize| if d.once(12) { d.edge() } else { 1 + d.below(most) as i64 };
        let day = [if part(3) == 1 { part(1 << 31) } else { part(200).saturating_add(1900) }, part(13), part(31)];
        let time = [part(23), part(59), part(60)];
        let (day, time) = (day.map(|n| h.int(n)), time.map(|n| h.int(n)));
        let both = [h.tuple(&day), h.tuple(&time)];
        h.tuple(&both)
    };
    match d.below(9) {
        0 | 1 => {
            let (n, from, to) = (number(h, d), unit(h, d), unit(h, d));
            act("erlang:convert_time_unit", &[n, from, to])
        }
        2 => {
            let unit = unit(h, d);
            act(d.of(&["erlang:monotonic_time", "erlang:system_time", "erlang:time_offset", "os:system_time"]), &[unit])
        }
        3 => {
            let n = number(h, d);
            act("erlang:posixtime_to_universaltime", &[n])
        }
        4 | 5 => {
            let date = date(h, d);
            act(d.of(&["erlang:universaltime_to_posixtime", "erlang:universaltime_to_localtime", "erlang:localtime_to_universaltime"]), &[date])
        }
        6 => {
            let date = date(h, d);
            act("erlang:localtime_to_universaltime", &[date, atom(d.of(&["true", "false", "undefined"]))])
        }
        _ => {
            let after = if d.once(2) { number(h, d) } else { Eterm::small(d.below(3) as i64) };
            let absolute = pair(h, "abs", atom(d.of(&["true", "false"])));
            let options = h.list(&[absolute]);
            let timer = call(h, builtin(d.of(&["erlang:start_timer/4", "erlang:send_after/4"])), &[after, h.pid(), Eterm::OK, options]).await;
            let Ok(timer) = timer else { return Act::Did(None, None) };
            let asynchronous = pair(h, "async", atom("false"));
            let options = h.list(&[asynchronous]);
            act(d.of(&["erlang:cancel_timer", "erlang:read_timer"]), &[timer, options])
        }
    }
}

/// What compiled code builds and matches bits with.
async fn bits(h: &mut Proc, d: &mut Dice) -> Act {
    use crate::binary::*;
    let mut segments = Vec::new();
    for _ in 0..1 + d.below(4) {
        let kind = d.of(&[BS_INTEGER, BS_INTEGER, BS_FLOAT, BS_BINARY, BS_BINARY, BS_UTF8, BS_UTF16, BS_UTF32]);
        let value = match kind {
            BS_BINARY => term(h, d, 0),
            BS_FLOAT => h.float(d.edge() as f64),
            _ => number(h, d),
        };
        let whole = d.once(2);
        let size = match d.below(8) {
            0 => number(h, d),
            1 => term(h, d, 0),
            2 => Eterm::small(d.of(&[16, 32, 64])),
            _ => Eterm::small(d.below(70) as i64),
        };
        let utf = matches!(kind, BS_UTF8 | BS_UTF16 | BS_UTF32);
        let whole = whole && kind == BS_BINARY || utf;
        let size = if whole { atom(if utf { "undefined" } else { "all" }) } else { size };
        segments.push(BsSegment { kind, flags: d.below(8) as u32 | if whole { BS_FLAG_DEFAULT_SIZE } else { 0 }, value: value.0, size: size.0, unit: d.of(&[1, 8, 8, 1, 3, 16, 256]), _pad: 0 });
    }
    let built = bs_create(h.process(), &segments).ok();
    if let Some(wrong) = built.and_then(broken) {
        return Act::Did(None, Some(wrong));
    }
    let own = match built {
        Some(own) if d.once(2) => own,
        _ => loop {
            let own = term(h, d, 0);
            if own.is_bitstring() {
                break own;
            }
        },
    };
    let Some(mut state) = BsMatchState::start(own) else { return Act::Did(None, Some("no match begins".into())) };
    let mut got = vec![own];
    for _ in 0..1 + d.below(6) {
        let op = d.of(&[BSM_GET_INTEGER, BSM_GET_INTEGER, BSM_GET_FLOAT, BSM_GET_BINARY, BSM_GET_UTF8, BSM_GET_UTF16, BSM_GET_UTF32, BSM_SKIP, BSM_TEST_TAIL, BSM_GET_TAIL, BSM_ENSURE_AT_LEAST]);
        let size = match d.below(4) {
            0 => d.edge() as u64,
            1 => state.remaining(),
            2 => d.of(&[16, 32, 64, BSM_SIZE_ALL]),
            _ => d.below(40) as u64,
        };
        if op == BSM_GET_INTEGER && size == BSM_SIZE_ALL {
            continue;
        }
        let (before, end) = (state.offset, state.end);
        let answer = bs_match(h.process(), &mut state, op, size, d.below(8) as u32);
        if state.offset > end || state.offset < before || state.end != end || answer.is_none() && state.offset != before {
            return Act::Did(None, Some(format!("op {op} of {size} goes from {before} to {} of {end}", state.offset)));
        }
        got.extend(answer);
    }
    Act::Did(Some(h.list(&got)), None)
}

async fn tables(h: &mut Proc, d: &mut Dice) -> Act {
    let table = table(h, d).await;
    let own = object(h, d);
    let key = own.tuple_elems()[0];
    let n = number(h, d);
    match d.below(14) {
        0 | 1 => {
            let change = |h: &mut Proc, d: &mut Dice| {
                let mut own = vec![Eterm::small(d.below(5) as i64), number(h, d), number(h, d), number(h, d)];
                own.truncate(d.of(&[2, 2, 4]));
                h.tuple(&own)
            };
            let changes = [change(h, d), change(h, d)];
            let change = match d.below(3) {
                0 => n,
                1 => changes[0],
                _ => h.list(&changes),
            };
            if d.once(2) { act("ets:update_counter", &[table, key, change]) } else { act("ets:update_counter", &[table, key, change, own]) }
        }
        2 => {
            let value = term(h, d, 1);
            let changes = [h.tuple(&[Eterm::small(d.below(4) as i64), value]), h.tuple(&[n, value])];
            let changes = h.list(&changes[..1 + d.below(2)]);
            act("ets:update_element", &[table, key, changes, own])
        }
        3 => act("ets:slot", &[table, if d.once(2) { n } else { Eterm::small(d.below(300) as i64) }]),
        4 | 5 => act(d.of(&["ets:next", "ets:prev", "ets:next_lookup", "ets:prev_lookup", "ets:take", "ets:lookup", "ets:delete", "ets:member"]), &[table, key]),
        6 => act(d.of(&["ets:first", "ets:last", "ets:first_lookup", "ets:last_lookup", "ets:tab2list", "ets:info", "ets:delete_all_objects"]), &[table]),
        7 => {
            let at = if d.once(2) { n } else { Eterm::small(d.below(5) as i64) };
            act("ets:lookup_element", &[table, key, at, Eterm::OK])
        }
        8 => act("ets:delete_object", &[table, own]),
        9 => {
            let objects: Vec<_> = (0..d.below(5)).map(|_| object(h, d)).collect();
            let objects = h.list(&objects);
            act(d.of(&["ets:insert", "ets:insert_new"]), &[table, objects])
        }
        10 => act("ets:safe_fixtable", &[table, atom(d.of(&["true", "false"]))]),
        _ => {
            // Numbers that wrap.
            let array = h.root(TABLES[3] + 1 + d.below(2));
            let at = Eterm::small(d.below(6) as i64);
            let at = if d.once(6) { n } else { at };
            let by = number(h, d);
            match d.below(4) {
                0 => act("atomics:add_get", &[array, at, by]),
                1 => act("atomics:compare_exchange", &[array, at, by, n]),
                2 => act("atomics:put", &[array, at, by]),
                _ => act("atomics:exchange", &[array, at, by]),
            }
        }
    }
}

async fn options(h: &mut Proc, d: &mut Dice) -> Act {
    let on = |h: &mut Proc, d: &mut Dice, names: &[&str]| {
        let own: Vec<_> = (0..d.below(4))
            .map(|_| {
                let name = d.of(names);
                match d.below(4) {
                    0 => atom(name),
                    1 => {
                        let own = number(h, d);
                        pair(h, name, own)
                    }
                    2 => pair(h, name, atom(d.of(&["true", "false", "auto", "low", "max", "flush", "info", "kill"]))),
                    _ => {
                        let own = term(h, d, 2);
                        pair(h, name, own)
                    }
                }
            })
            .collect();
        h.list(&own)
    };
    let node = heap::make_export(h.process(), atom("erlang"), atom("node"), 0);
    let me = h.pid();
    match d.below(10) {
        0 => {
            let options = on(h, d, &["set", "ordered_set", "bag", "duplicate_bag", "public", "private", "named_table", "keypos", "heir", "write_concurrency", "read_concurrency", "decentralized_counters", "compressed"]);
            act("ets:new", &[atom("a"), options])
        }
        1 => {
            let options = on(h, d, &["link", "monitor", "priority", "fullsweep_after", "min_heap_size", "min_bin_vheap_size", "max_heap_size", "message_queue_data", "async_dist", "scheduler"]);
            act("erlang:spawn_opt", &[node, options])
        }
        2 => {
            let options = on(h, d, &["link", "monitor", "priority", "fullsweep_after", "min_heap_size", "max_heap_size", "reply", "reply_tag"]);
            act("erlang:spawn_request", &[node, options])
        }
        3 => {
            let options = on(h, d, &["alias", "tag", "monitor"]);
            act("erlang:monitor", &[atom("process"), me, options])
        }
        4 => {
            let flag = atom(d.of(&["trap_exit", "min_heap_size", "min_bin_vheap_size", "max_heap_size", "message_queue_data", "priority", "save_calls", "sensitive", "fullsweep_after", "error_handler", "async_dist"]));
            let value = if d.once(2) { number(h, d) } else { let own = number(h, d); crate::map::from_pairs(h.process(), &[(atom("size"), own), (atom("kill"), atom("false"))]) };
            act("erlang:process_flag", &[flag, value])
        }
        5 => {
            let items = [
                "links", "monitors", "monitored_by", "dictionary", "messages", "message_queue_len", "current_stacktrace", "current_function", "current_location", "heap_size", "total_heap_size", "memory", "garbage_collection",
                "garbage_collection_info", "binary", "backtrace", "label", "parent", "group_leader", "registered_name", "reductions", "status", "suspending", "priority", "initial_call", "error_handler", "trap_exit",
            ];
            let own: Vec<_> = (0..d.below(4)).map(|_| atom(d.of(&items))).collect();
            let own = if d.once(4) { let own = term(h, d, 1); h.tuple(&[atom("dictionary"), own]) } else { h.list(&own) };
            act("erlang:process_info", &[me, own])
        }
        6 => {
            let options = on(h, d, &["async", "info", "flush", "major", "minor", "type"]);
            let own = h.make_ref();
            act(d.of(&["erlang:cancel_timer", "erlang:demonitor"]), &[own, options])
        }
        7 => {
            let what = atom(d.of(&[
                "allocator", "process_limit", "schedulers", "version", "otp_release", "machine", "wordsize", "info", "c_compiler_used", "logical_processors", "cpu_topology", "heap_sizes", "atom_count", "ets_count", "max_heap_size", "min_heap_size",
                "garbage_collection", "system_version", "threads", "thread_pool_size", "compat_rel", "dist_ctrl", "modified_timing_level", "os_type",
            ]));
            let own = term(h, d, 1);
            let what = if d.once(3) { h.tuple(&[what, own]) } else { what };
            act("erlang:system_info", &[what])
        }
        8 => {
            let options = on(h, d, &["priority", "link", "monitor"]);
            act("erlang:send", &[me, node, options])
        }
        _ => {
            let (own, more) = (term(h, d, 1), on(h, d, &["args", "error_info", "a"]));
            let place = h.tuple(&[atom("a"), atom("b"), if d.once(2) { own } else { Eterm::small(d.edge().clamp(-9, 999)) }, more]);
            let places = h.list(&[place, place][..1 + d.below(2)]);
            act("erlang:raise", &[atom(d.of(&["error", "exit", "throw"])), own, places])
        }
    }
}

async fn checksums(h: &mut Proc, d: &mut Dice) -> Act {
    let own = d.bytes(300, b"");
    let data = iodata(h, d, &own);
    let any = |h: &mut Proc, d: &mut Dice| if d.once(4) { number(h, d) } else { Eterm::small((d.next() >> 32) as i64) };
    let (first, second, third) = (any(h, d), any(h, d), any(h, d));
    match d.below(9) {
        0 => act(d.of(&["erlang:crc32", "erlang:adler32"]), &[first, data]),
        1 | 2 => act(d.of(&["erlang:crc32_combine", "erlang:adler32_combine"]), &[first, second, third]),
        3 => {
            let begun = call(h, builtin("erlang:md5_init/0"), &[]).await.expect("a state");
            let state = call(h, builtin("erlang:md5_update/2"), &[begun, data]).await.unwrap_or(begun);
            let mut state = crate::binary::to_bytes(state);
            if d.once(2) {
                d.spoil(&mut state);
            }
            let state = bytes_term(h, d, &state);
            if d.once(2) { act("erlang:md5_final", &[state]) } else { act("erlang:md5_update", &[state, data]) }
        }
        4 => {
            let own = term(h, d, 3);
            act("erlang:phash2", &[own, first])
        }
        5 => {
            let own = term(h, d, 3);
            act("erlang:phash", &[own, first])
        }
        6 => {
            let (place, own) = (if d.once(3) { first } else { Eterm::small(d.below(6) as i64) }, term(h, d, 2));
            act(d.of(&["erlang:element", "erlang:delete_element"]), &[place, own])
        }
        7 => {
            let (place, own) = (if d.once(3) { first } else { Eterm::small(d.below(6) as i64) }, term(h, d, 2));
            act(d.of(&["erlang:setelement", "erlang:insert_element"]), &[place, own, data])
        }
        _ => {
            let size = if d.once(3) { first } else { Eterm::small(d.below(6) as i64) };
            let pairs: Vec<_> = (0..d.below(4)).map(|_| { let n = d.below(8) as i64; h.tuple(&[Eterm::small(n), Eterm::OK]) }).collect();
            let pairs = h.list(&pairs);
            act("erlang:make_tuple", &[size, Eterm::NIL, pairs])
        }
    }
}

/// `crypto` as Wasm has it, whose states and keys are binaries that anybody can write.
async fn digests(h: &mut Proc, d: &mut Dice) -> Act {
    let [mut own, other] = [(); 2].map(|()| d.bytes(300, b""));
    let way = atom(d.of(&["sha", "sha224", "sha256", "sha384", "sha512", "md5", "blake2b"]));
    let data = iodata(h, d, &own);
    let key = iodata(h, d, &other);
    match d.below(40) {
        0..=3 => act("crypto:hash", &[way, data]),
        4..=15 => {
            let begun = call(h, builtin("crypto:hash_init/1"), &[way]).await.unwrap_or(Eterm::NIL);
            let state = call(h, builtin("crypto:hash_update/2"), &[begun, data]).await.unwrap_or(data);
            let mut state = crate::binary::borrow_binary(state).map_or(own, |state| state.into_owned());
            if !d.once(3) {
                d.spoil(&mut state);
            }
            let state = bytes_term(h, d, &state);
            if d.once(2) { act("crypto:hash_final", &[state]) } else { act("crypto:hash_update", &[state, data]) }
        }
        16..=23 => act("crypto:mac", &[atom(d.of(&["hmac", "hmac", "hmac", "cmac"])), way, key, data]),
        24..=27 => {
            d.spoil(&mut own);
            let second = iodata(h, d, &own);
            act(d.of(&["crypto:exor", "crypto:hash_equals"]), &[data, second])
        }
        28..=35 => {
            let size = number(h, d);
            act("crypto:strong_rand_bytes", &[size])
        }
        n => {
            let sizes = [32, 2592, 4627, 4896];
            let [mut key, signature] = [if n == 39 { 4896 } else { d.of(&sizes) }, d.of(&sizes)].map(|size| (0..size).map(|_| d.next() as u8).collect::<Vec<_>>());
            if n < 38 {
                let signature = bytes_term(h, d, &signature);
                let key = bytes_term(h, d, &key);
                return act("crypto:verify", &[atom("mldsa87"), atom("none"), data, signature, key]);
            }
            if d.once(2) {
                key.truncate(32);
            }
            let kind = atom(if key.len() == 32 { "seed" } else { "expandedkey" });
            let key = bytes_term(h, d, &key);
            let key = h.tuple(&[kind, key]);
            act("crypto:sign", &[atom("mldsa87"), atom("none"), data, key])
        }
    }
}

// ------------------------------------------------------------------------------------------
// Calls
// ------------------------------------------------------------------------------------------

// Keep the last case of each concurrent generator even if the child dies
// without unwinding. One fixed-size slot per kind avoids an unbounded log.
const PROGRESS: &str = "BEAMRT_FUZZ_PROGRESS";
static CASES: std::sync::OnceLock<std::fs::File> = std::sync::OnceLock::new();

pub(super) fn record_cases(command: &mut std::process::Command) -> std::process::Output {
    let path = std::env::temp_dir().join(format!("beamrt-fuzz-{}", std::process::id()));
    let file = std::fs::File::create_new(&path).unwrap();
    let result = command.env(PROGRESS, &path).output();
    let cases = std::fs::read(&path).unwrap();
    drop(file);
    std::fs::remove_file(path).unwrap();
    let out = result.unwrap();
    if !out.status.success() {
        for (kind, slot) in cases.as_chunks::<8>().0.iter().enumerate() {
            if let Some(n) = u64::from_ne_bytes(*slot).checked_sub(1) {
                let name = KINDS[kind].0;
                let seed = Dice::seed(kind, n as usize);
                eprintln!("last started FUZZ_ONLY={name:?} FUZZ_FROM={n} seed={seed:#018x}");
            }
        }
    }
    out
}

// No executor: Pending means the process has set its yield reason.
// Only the scheduler resumes it. No Rust poll frame survives suspension.
async fn suspend(h: &mut Proc, reason: u64) {
    h.process().yield_reason = reason;
    let mut first = true;
    poll_fn(|_| if std::mem::take(&mut first) { Poll::Pending } else { Poll::Ready(()) }).await;
    h.check_kill();
}

async fn call(h: &mut Proc, entry: &bif::BifEntry, args: &[Eterm]) -> bif::BifResult {
    attempt(h, |p| bif::call_entry(p, entry, args)).await
}

async fn attempt(h: &mut Proc, mut f: impl FnMut(&mut crate::process::Process) -> bif::BifResult) -> bif::BifResult {
    loop {
        crate::account::unasked::anew();
        match f(h.process()) {
            Err(e) if e.is_trap() => suspend(h, crate::process::Y_YIELD).await,
            Err(e) if e.class == bif::EXC_WAIT => suspend(h, crate::process::Y_WAIT).await,
            answer => return answer,
        }
    }
}

fn play(h: &mut Proc, calls: &Calls, total: usize) {
    use crate::asm_ctx::{drive, Step};
    let ctx = h.process().ctx_ptr();
    // Even allocation and destruction of the future happen inside a step.
    let mut start = Some(h);
    let mut state = None;
    let step = |_| {
        let task = state.get_or_insert_with(|| Box::pin(cases(start.take().unwrap(), calls, total)));
        match task.as_mut().poll(&mut Context::from_waker(Waker::noop())) {
            Poll::Ready(()) => {
                drop(state.take());
                Step::Done(())
            }
            Poll::Pending => Step::Suspend,
        }
    };
    unsafe { drive(ctx, None, step) }
}

/// Makes calls of one kind until all are made or the scope or the process ends.
async fn cases(h: &mut Proc, calls: &Calls, total: usize) {
    let kind = KINDS.iter().position(|kind| kind.0 == calls.name).expect("a kind");
    use std::os::unix::fs::FileExt;
    let progress = CASES.get();
    let loud = std::env::var_os("FUZZ_TELL").is_some();
    for way in ["set", "ordered_set", "bag", "duplicate_bag"] {
        let options = h.list(&[atom(way), atom("public")]);
        let table = call(h, builtin("ets:new/2"), &[atom("a"), options]).await.expect("a table");
        h.push_root(table);
    }
    for signed in ["true", "false"] {
        let signed = pair(h, "signed", atom(signed));
        let options = h.list(&[signed]);
        let array = call(h, builtin("atomics:new/2"), &[Eterm::small(4), options]).await.expect("an array");
        h.push_root(array);
    }
    let known = h.process().roots.len();
    let scope = h.process().scope;
    let from = setting("FUZZ_FROM", 0);
    loop {
        let n = calls.begun.fetch_add(1, Ordering::Relaxed);
        if n >= total {
            calls.over.store(true, Ordering::Relaxed);
            return;
        }
        let n = from + n;
        *calls.last.lock().unwrap() = vec![n];
        if let Some(file) = progress {
            file.write_all_at(&(n as u64 + 1).to_ne_bytes(), kind as u64 * 8).unwrap();
        }
        if loud {
            eprintln!("{} {n}", calls.name);
        }
        let mut dice = Dice::new(kind, n);
        // Calls take turns wherever they can.
        let brief = dice.once(2);
        if brief {
            h.process().ctx.reds_left = 1 + dice.below(200) as i64;
        }
        let tell = |what: String| {
            if !scope.is_ending() {
                calls.wrong.lock().unwrap().push(format!("{} (FUZZ_FROM={n}): {what}", calls.name));
            }
        };
        let slow = |begun: std::time::Instant| {
            if begun.elapsed().as_millis() > 300 {
                eprintln!("{} (FUZZ_FROM={n}) keeps its thread for {:?}", calls.name, begun.elapsed());
            }
        };
        let begun = std::time::Instant::now();
        let act = generate(KINDS[kind].0, h, &mut dice).await;
        slow(begun);
        match act {
            Act::Did(answer, wrong) => {
                calls.answered.fetch_add(1, Ordering::Relaxed);
                wrong.into_iter().for_each(tell);
                answer.and_then(broken).into_iter().for_each(tell);
            }
            Act::Call(name, mut args) => {
                let entry = builtin(&name);
                if !args.is_empty() && dice.once(16) {
                    let k = dice.below(args.len());
                    args[k] = widened(h, args[k], &mut |n| dice.below(n));
                }
                for (k, &arg) in args.iter().enumerate() {
                    // (A mistake here, not there.)
                    broken(arg).into_iter().for_each(|what| tell(format!("argument {k} has {what}")));
                }
                let before = hash(&args);
                let mut promise = Promise::of(entry.module, entry.name, entry.arity);
                let given = promise.as_mut().map(|promise| promise.given(&args));
                let answer = attempt(h, |p| {
                    if brief {
                        p.ctx.reds_left = 1 + dice.below(200) as i64;
                    }
                    let begun = std::time::Instant::now();
                    let answer = bif::call_entry(p, entry, &args);
                    slow(begun);
                    answer
                }).await;
                if h.process().trap.is_some() {
                    tell(format!("{name} leaves a turn behind"));
                }
                if hash(&args) != before {
                    tell(format!("{name} changes what it was given"));
                }
                match answer {
                    Ok(term) => {
                        calls.answered.fetch_add(1, Ordering::Relaxed);
                        broken(term).into_iter().for_each(|what| tell(format!("{name} answers {what}")));
                        let broken = promise.as_mut().zip(given.as_ref()).and_then(|(promise, given)| promise.broken(given, term));
                        broken.into_iter().for_each(|what| tell(format!("{name} {what}")));
                        beyond(&name, &args, term).into_iter().for_each(|what| tell(format!("{name} {what}")));
                    }
                    Err(e) => {
                        broken(e.reason).into_iter().for_each(|what| tell(format!("{name} fails with {what}")));
                        let reason = e.reason;
                        if reason == atom("internal_error") || reason == atom("notsup") {
                            calls.refused.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
            }
        }
        h.process().roots.truncate(known);
        while h.receive_any(Some(std::time::Duration::ZERO)).is_some() {}
        if dice.once(50) { h.gc(dice.once(5)) } else { h.gc_if_needed() }
        h.process().ctx.reds_left -= 1;
        if h.process().ctx.reds_left <= 0 {
            suspend(h, crate::process::Y_YIELD).await;
        }
    }
}

fn hash(args: &[Eterm]) -> Vec<u64> {
    args.iter().map(|&arg| crate::map::key_hash(arg)).collect()
}

/// What places an answer names that are not in what was searched.
fn beyond(name: &str, args: &[Eterm], answer: Eterm) -> Option<String> {
    let searched = match name {
        "binary:match/2" | "binary:match/3" | "binary:matches/3" => args[0],
        "re:run/2" => args[0],
        "re:run/3" if !args[2].list_iter().any(|o| o.is_tuple() && o.arity() == 3) => args[0],
        _ => return None,
    };
    let size = searched.is_bitstring().then(|| crate::binary::byte_size(searched) as i64)?;
    let _root = crate::account::switch(None);
    let mut stack = vec![answer];
    while let Some(t) = stack.pop() {
        if let Some(&[from, len]) = t.is_tuple().then(|| t.tuple_elems()) {
            if let (Some(from), Some(len)) = (from.as_small(), len.as_small()) {
                if (from, len) != (-1, 0) && (from < 0 || len < 0 || from.saturating_add(len) > size) {
                    return Some(format!("finds {len} bytes at {from} of {size}"));
                }
                continue;
            }
        }
        heap::for_each_child(t, |child| stack.push(child));
    }
    None
}

#[test]
fn nothing_that_is_nearly_right_does_harm() {
    if !alone("fuzz::nothing_that_is_nearly_right_does_harm") {
        return;
    }
    crate::account::unasked::WATCHES.store(true, Ordering::Relaxed);
    if let Some(path) = std::env::var_os(PROGRESS) {
        CASES.set(std::fs::OpenOptions::new().write(true).open(path).unwrap()).unwrap();
    }
    let total = setting("FUZZ_CALLS", 3000);
    let only = std::env::var("FUZZ_ONLY").ok();
    let next = Arc::new(AtomicUsize::new(0));
    let all: Arc<Mutex<Vec<Tried>>> = Default::default();
    let threads: Vec<_> = (0..4)
        .map(|_| {
            let (next, all, only) = (next.clone(), all.clone(), only.clone());
            std::thread::spawn(move || {
                owner(move |h| {
                    while let Some(&(name, root)) = KINDS.get(next.fetch_add(1, Ordering::Relaxed)) {
                        if only.as_ref().is_some_and(|only| !name.contains(only.as_str())) {
                            continue;
                        }
                        let calls = Calls::new(builtin("erlang:node/0"), name, Room::Much);
                        let tried = if root {
                            play(h, &calls, total);
                            h.process().roots.clear();
                            (calls, false)
                        } else {
                            tried(h, calls, 1 + total / 10, move |h, calls| play(h, calls, total))
                        };
                        all.lock().unwrap().push(tried);
                    }
                })
            })
        })
        .collect();
    threads.into_iter().for_each(|thread| thread.join().unwrap());
    let all = std::mem::take(&mut *all.lock().unwrap());
    let mut wrong = crate::account::unasked::found();
    for (calls, waits) in &all {
        let count = |own: &AtomicUsize| own.load(Ordering::Relaxed);
        println!("{}: {} calls, {} answered, {} internal errors or refused, slowest {:?}, waits {waits}", calls.name, count(&calls.begun), count(&calls.answered), count(&calls.refused), calls.slowest.lock().unwrap());
        wrong.append(&mut calls.wrong.lock().unwrap());
    }
    println!("{} wrong", wrong.len());
    wrong.truncate(60);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
