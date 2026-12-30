use super::{compiled_pattern_source, scope_of};
use crate::bif::{charge, set_trap, take_trap, BifResult, Exc, BIF_BINARY_SEARCH};
use crate::binary;
use crate::heap::{self, ListBuilder};
use crate::process::Process;
use crate::term::{Eterm, HEAP_BIN_LIMIT};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

const WINDOW: usize = 1024;
const ALIGNED_WINDOW: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Match,
    Matches,
    Split,
    Replace,
}

impl Kind {
    /// Whether the function has the option `opt`, one [`search_opts`] knows.
    fn takes(self, opt: Eterm) -> bool {
        let insert = || opt.is_tuple() && opt.tuple_elems().first() == Some(&crate::atom!("insert_replaced"));
        let trim = || opt == crate::atom!("trim") || opt == crate::atom!("trim_all");
        match self {
            Kind::Match | Kind::Matches => opt.is_tuple() && !insert(),
            Kind::Split => !insert(),
            Kind::Replace => !trim(),
        }
    }
}

struct SearchOpts {
    global: bool,
    trim: bool,
    trim_all: bool,
    /// The part to search, as it was given; `[]` for all.
    scope: Eterm,
    /// Where the replacement takes in what it replaces: one place, or a list of them.
    insert: Eterm,
}

impl crate::bif::Fold for SearchOpts {
    const ID: usize = crate::bif::BIF_SEARCH_OPTIONS;
}

/// The options `t` of a search in `n` bytes; and how the list ends. For `replace` it is the last scope and
/// the last places that have to be right, as in OTP: the caller sees to that.
fn search_opts(p: &mut Process, t: Eterm, n: usize, kind: Kind) -> Result<(SearchOpts, Eterm), Exc> {
    let first = SearchOpts { global: false, trim: false, trim_all: false, scope: Eterm::NIL, insert: Eterm::NIL };
    crate::bif::fold_list(p, t, first, |o, opt, _| {
        if !kind.takes(opt) {
            return Err(Exc::badarg());
        }
        if opt == crate::atom!("global") {
            o.global = true;
        } else if opt == crate::atom!("trim") {
            o.trim = true;
        } else if opt == crate::atom!("trim_all") {
            o.trim_all = true;
        } else if opt.is_tuple() && opt.tuple_elems().len() == 2 {
            let [k, v] = [opt.tuple_elems()[0], opt.tuple_elems()[1]];
            if k == crate::atom!("scope") {
                if kind != Kind::Replace {
                    scope_of(v, n)?;
                } else if !v.is_tuple() || v.tuple_elems().len() != 2 {
                    return Err(Exc::badarg());
                }
                o.scope = v;
            } else if k == crate::atom!("insert_replaced") {
                o.insert = v;
            } else {
                return Err(Exc::badarg());
            }
        } else {
            return Err(Exc::badarg());
        }
        Ok(())
    })
}

#[derive(Clone, Copy)]
struct Bytes {
    term: Eterm,
    len: usize,
}

impl Bytes {
    fn new(term: Eterm) -> Result<Self, Exc> {
        Ok(Self {
            term,
            len: binary::exact_byte_len(term).ok_or_else(Exc::badarg)?,
        })
    }

    fn with_range<const N: usize, T>(
        self,
        from: usize,
        to: usize,
        apply: impl FnOnce(&[u8]) -> T,
    ) -> T {
        if let Some(bytes) = binary::as_bytes(self.term) {
            return apply(&bytes[from..to]);
        }
        let mut scratch = [0; N];
        let scratch = &mut scratch[..to - from];
        binary::read_bytes_range_into(self.term, from, scratch);
        apply(scratch)
    }

    fn part(self, p: &mut Process, from: usize, to: usize) -> Eterm {
        if to - from <= HEAP_BIN_LIMIT {
            return self
                .with_range::<HEAP_BIN_LIMIT, _>(from, to, |bytes| heap::make_binary(p, bytes));
        }
        let (root, offset) = binary::unwrap_root(self.term);
        heap::make_sub_binary(p, root, offset + from as u64 * 8, (to - from) as u64 * 8)
    }
}

struct Cursor {
    hay: Bytes,
    pending: Eterm,
    patterns: Vec<Bytes>,
    finder: Option<memchr::memmem::Finder<'static>>,
    pos: usize,
    end: usize,
    pattern: usize,
    compared: usize,
    longest: usize,
}

enum SearchStep {
    Pending,
    Found(usize, usize),
    Done,
}

impl Cursor {
    fn step(&mut self) -> Result<SearchStep, Exc> {
        if !self.pending.is_nil() {
            let term = if self.pending.is_cons() {
                let head = self.pending.head();
                self.pending = self.pending.tail();
                if !(self.pending.is_nil() || self.pending.is_cons()) {
                    return Err(Exc::badarg());
                }
                head
            } else {
                core::mem::replace(&mut self.pending, Eterm::NIL)
            };
            let bytes = Bytes::new(term)?;
            if bytes.len == 0 {
                return Err(Exc::badarg());
            }
            if self.pending.is_nil() && self.patterns.is_empty() && bytes.len <= WINDOW {
                // Copy a bounded needle. Heap storage may move between reductions.
                let finder = bytes.with_range::<WINDOW, _>(0, bytes.len, |needle| {
                    memchr::memmem::Finder::new(needle).into_owned()
                });
                self.finder = Some(finder);
            }
            self.patterns.push(bytes);
            return Ok(SearchStep::Pending);
        }
        if self.patterns.is_empty() {
            return Err(Exc::badarg());
        }
        if self.pos >= self.end {
            return Ok(SearchStep::Done);
        }
        if let Some(finder) = &self.finder {
            let width = finder.needle().len();
            // Overlap by the needle width to cover matches across window boundaries.
            let (stop, found) = if let Some(bytes) = binary::as_bytes(self.hay.term) {
                let stop = self.end.min(self.pos + ALIGNED_WINDOW);
                let to = self.end.min(stop + width - 1);
                (stop, finder.find(&bytes[self.pos..to]))
            } else {
                let stop = self.end.min(self.pos + WINDOW);
                let to = self.end.min(stop + width - 1);
                let found = self
                    .hay
                    .with_range::<{ 2 * WINDOW }, _>(self.pos, to, |bytes| finder.find(bytes));
                (stop, found)
            };
            if let Some(found) = found.filter(|&i| self.pos + i < stop) {
                let start = self.pos + found;
                self.pos = start + width;
                return Ok(SearchStep::Found(start, width));
            }
            self.pos = stop;
            return Ok(SearchStep::Pending);
        }
        let Some(&pat) = self.patterns.get(self.pattern) else {
            let start = self.pos;
            let len = core::mem::take(&mut self.longest);
            self.pos += len.max(1);
            self.pattern = 0;
            return Ok(if len == 0 {
                SearchStep::Pending
            } else {
                SearchStep::Found(start, len)
            });
        };
        if pat.len <= self.longest || pat.len > self.end - self.pos {
            self.pattern += 1;
            return Ok(SearchStep::Pending);
        }
        let from = self.compared;
        let to = pat.len.min(from + WINDOW);
        let equal = pat.with_range::<WINDOW, _>(from, to, |needle| {
            self.hay
                .with_range::<WINDOW, _>(self.pos + from, self.pos + to, |hay| needle == hay)
        });
        if !equal {
            self.compared = 0;
            self.pattern += 1;
        } else if to == pat.len {
            self.longest = pat.len;
            self.compared = 0;
            self.pattern += 1;
        } else {
            self.compared = to;
        }
        Ok(SearchStep::Pending)
    }
}

struct Split {
    list: ListBuilder,
    empty: Eterm,
    held: usize,
    piece: Option<(usize, usize)>,
}

impl Split {
    fn next_piece(&mut self, from: usize, to: usize, opts: &SearchOpts) {
        if from == to {
            self.held += usize::from(!opts.trim_all);
        } else {
            self.piece = Some((from, to));
        }
    }

    fn emit_empty(&mut self, p: &mut Process) {
        if self.empty.is_nil() {
            self.empty = heap::make_binary(p, &[]);
        }
        self.list.push(p, self.empty);
        self.held -= 1;
    }

    fn push_borrowed(
        &mut self,
        p: &mut Process,
        hay: Eterm,
        bytes: &[u8],
        from: usize,
        to: usize,
        opts: &SearchOpts,
    ) -> usize {
        if from == to {
            self.held += usize::from(!opts.trim_all);
            return 0;
        }
        let emitted = self.held + 1;
        while self.held != 0 {
            self.emit_empty(p);
        }
        let slice = &bytes[from..to];
        let part = if slice.len() <= HEAP_BIN_LIMIT {
            heap::make_binary(p, slice)
        } else {
            let (root, offset) = binary::unwrap_root(hay);
            heap::make_sub_binary(p, root, offset + from as u64 * 8, slice.len() as u64 * 8)
        };
        self.list.push(p, part);
        emitted
    }

    /// Emits at most one part per transition, including a run of empty parts.
    fn emit(&mut self, p: &mut Process, hay: Bytes, finish: bool) -> bool {
        if self.held != 0 && (self.piece.is_some() || finish) {
            self.emit_empty(p);
            return true;
        }
        if let Some((from, to)) = self.piece.take() {
            let bin = hay.part(p, from, to);
            self.list.push(p, bin);
            return true;
        }
        false
    }
}

/// Where the replacement takes in what it replaces, read from a list of any length and sorted, a
/// position at a time.
struct Positions {
    rest: Eterm,
    read: BinaryHeap<Reverse<usize>>,
    sorted: Vec<usize>,
}

impl Positions {
    /// `insert` is one position or a list of them.
    fn new(insert: Eterm, len: usize) -> Result<Self, Exc> {
        let mut positions = Self { rest: insert, read: BinaryHeap::new(), sorted: Vec::new() };
        if !insert.is_list() {
            positions.rest = Eterm::NIL;
            positions.read(insert, len)?;
        }
        Ok(positions)
    }

    fn read(&mut self, position: Eterm, len: usize) -> Result<(), Exc> {
        let at = super::small_usize(position)?;
        if at > len {
            return Err(Exc::badarg());
        }
        self.read.push(Reverse(at));
        Ok(())
    }

    /// One more for a replacement of `len` bytes; all of them when there are no more.
    fn step(&mut self, len: usize) -> Result<Option<Vec<usize>>, Exc> {
        if self.rest.is_cons() {
            self.read(self.rest.head(), len)?;
            self.rest = self.rest.tail();
        } else if !self.rest.is_nil() {
            return Err(Exc::badarg());
        } else if let Some(Reverse(at)) = self.read.pop() {
            self.sorted.push(at);
        } else {
            return Ok(Some(std::mem::take(&mut self.sorted)));
        }
        Ok(None)
    }
}

struct Replace {
    bytes: crate::bulk::OutBuf,
    replacement: Bytes,
    pending: Option<(Bytes, usize, usize)>,
    matched: Option<(usize, usize)>,
    /// What is still to be read of `positions`.
    reading: Option<Positions>,
    positions: Vec<usize>,
    insert: usize,
    replaced: usize,
    insert_pending: bool,
}

impl Replace {
    fn match_at(&mut self, hay: Bytes, last: usize, pos: usize, len: usize) {
        self.pending = Some((hay, last, pos));
        self.matched = Some((pos, len));
        self.insert = 0;
        self.replaced = 0;
        self.insert_pending = false;
    }

    /// `system_limit` as soon as an output chunk's size is beyond what a `Vec` can hold.
    fn emit(&mut self, hay: Bytes) -> Result<bool, Exc> {
        if let Some(reading) = &mut self.reading {
            if let Some(positions) = reading.step(self.replacement.len)? {
                self.positions = positions;
                self.reading = None;
            }
            return Ok(true);
        }
        if let Some((source, from, to)) = self.pending.take() {
            let end = to.min(from + WINDOW);
            let out = self.bytes.tail(end - from)?;
            source.with_range::<WINDOW, _>(from, end, |bytes| out.extend_from_slice(bytes));
            if end < to {
                self.pending = Some((source, end, to));
            }
            return Ok(true);
        }
        if let Some((pos, len)) = self.matched {
            if self.insert_pending {
                self.pending = Some((hay, pos, pos + len));
                self.insert_pending = false;
                self.insert += 1;
            } else if let Some(&next) = self.positions.get(self.insert) {
                self.pending = Some((self.replacement, self.replaced, next));
                self.replaced = next;
                self.insert_pending = true;
            } else {
                self.pending = Some((self.replacement, self.replaced, self.replacement.len));
                self.matched = None;
            }
            return Ok(true);
        }
        Ok(false)
    }
}

enum Output {
    Match,
    Matches(ListBuilder),
    Split(Split),
    Replace(Replace),
}

struct Search {
    cursor: Cursor,
    opts: SearchOpts,
    output: Output,
    last: usize,
    no_more_matches: bool,
    tail_prepared: bool,
}

impl Search {
    fn new(p: &mut Process, args: &[Eterm], kind: Kind) -> Result<Self, Exc> {
        let hay = Bytes::new(args[0])?;
        let pending = compiled_pattern_source(args[1]).unwrap_or(args[1]);
        let opts = args.get(if kind == Kind::Replace { 3 } else { 2 }).copied().unwrap_or(Eterm::NIL);
        if !opts.is_list() {
            return Err(Exc::badarg());
        }
        let (mut opts, end) = search_opts(p, opts, hay.len, kind)?;
        // Only `replace` minds the tail of an improper list, as in OTP.
        if kind == Kind::Replace && !end.is_nil() {
            return Err(Exc::badarg());
        }
        let scope = if opts.scope.is_nil() { (0, hay.len) } else { scope_of(opts.scope, hay.len)? };
        let output = match kind {
            Kind::Match => Output::Match,
            Kind::Matches => {
                opts.global = true;
                Output::Matches(ListBuilder::new())
            }
            Kind::Split => Output::Split(Split {
                list: ListBuilder::new(),
                empty: Eterm::NIL,
                held: 0,
                piece: None,
            }),
            Kind::Replace => {
                let replacement = Bytes::new(args[2])?;
                Output::Replace(Replace {
                    bytes: crate::bulk::OutBuf::default(),
                    replacement,
                    pending: None,
                    matched: None,
                    reading: if opts.insert.is_nil() { None } else { Some(Positions::new(opts.insert, replacement.len)?) },
                    positions: Vec::new(),
                    insert: 0,
                    replaced: 0,
                    insert_pending: false,
                })
            }
        };
        Ok(Self {
            cursor: Cursor {
                hay,
                pending,
                patterns: Vec::new(),
                finder: None,
                pos: scope.0,
                end: scope.1,
                pattern: 0,
                compared: 0,
                longest: 0,
            },
            opts,
            output,
            last: 0,
            no_more_matches: false,
            tail_prepared: false,
        })
    }

    fn step(&mut self, p: &mut Process) -> Result<Option<Eterm>, Exc> {
        let hay = self.cursor.hay;
        let emitted = match &mut self.output {
            Output::Split(split) => split.emit(p, hay, self.tail_prepared && !self.opts.trim),
            Output::Replace(replace) => replace.emit(hay)?,
            _ => false,
        };
        if emitted {
            return Ok(None);
        }
        match if self.no_more_matches {
            SearchStep::Done
        } else {
            self.cursor.step()?
        } {
            SearchStep::Pending => Ok(None),
            SearchStep::Found(pos, len) => {
                self.no_more_matches = !self.opts.global;
                match &mut self.output {
                    Output::Match => return Ok(Some(make_match(p, pos, len))),
                    Output::Matches(list) => {
                        let term = make_match(p, pos, len);
                        list.push(p, term);
                    }
                    Output::Split(split) => split.next_piece(self.last, pos, &self.opts),
                    Output::Replace(replace) => replace.match_at(hay, self.last, pos, len),
                }
                self.last = pos + len;
                Ok(None)
            }
            SearchStep::Done => match &mut self.output {
                Output::Match => Ok(Some(crate::atom!("nomatch"))),
                Output::Matches(list) => Ok(Some(core::mem::take(list).finish(Eterm::NIL))),
                Output::Split(split) if self.tail_prepared => {
                    Ok(Some(core::mem::take(&mut split.list).finish(Eterm::NIL)))
                }
                Output::Replace(replace) if self.tail_prepared => {
                    if !replace.bytes.flatten(p)? {
                        return Ok(None);
                    }
                    let bytes = core::mem::take(&mut replace.bytes).into_vec();
                    Ok(Some(heap::make_binary_from_vec(p, bytes)))
                }
                Output::Split(split) => {
                    self.no_more_matches = true;
                    self.tail_prepared = true;
                    split.next_piece(self.last, hay.len, &self.opts);
                    Ok(None)
                }
                Output::Replace(replace) => {
                    self.no_more_matches = true;
                    self.tail_prepared = true;
                    replace.pending = Some((hay, self.last, hay.len));
                    Ok(None)
                }
            },
        }
    }
}

fn make_match(p: &mut Process, pos: usize, len: usize) -> Eterm {
    heap::make_tuple(p, &[Eterm::small(pos as i64), Eterm::small(len as i64)])
}

struct ShortOpts {
    global: bool,
    trim: bool,
    trim_all: bool,
    scope: (usize, usize),
}

/// Decodes and validates options for `short_search` in a single pass with zero heap allocation.
#[inline]
fn short_options(kind: Kind, term: Option<Eterm>, len: usize) -> Option<ShortOpts> {
    let mut o = ShortOpts {
        global: false,
        trim: false,
        trim_all: false,
        scope: (0, len),
    };
    let Some(mut rest) = term else {
        return Some(o);
    };
    for _ in 0..4 {
        if !rest.is_cons() {
            break;
        }
        let option = rest.head();
        if option == crate::atom!("global") {
            if kind != Kind::Split {
                return None;
            }
            o.global = true;
        } else if option == crate::atom!("trim") {
            if kind != Kind::Split {
                return None;
            }
            o.trim = true;
        } else if option == crate::atom!("trim_all") {
            if kind != Kind::Split {
                return None;
            }
            o.trim_all = true;
        } else if option.is_tuple() {
            let elems = option.tuple_elems();
            if elems.len() == 2 && elems[0] == crate::atom!("scope") {
                o.scope = scope_of(elems[1], len).ok()?;
            } else {
                return None;
            }
        } else {
            return None;
        }
        rest = rest.tail();
    }
    if !rest.is_nil() {
        return None;
    }
    Some(o)
}

#[inline]
fn find_two(hay: &[u8], b0: u8, b1: u8) -> Option<usize> {
    let mut off = 0;
    while off + 1 < hay.len() {
        let rel = memchr::memchr(b0, &hay[off..hay.len() - 1])?;
        let pos = off + rel;
        if hay[pos + 1] == b1 {
            return Some(pos);
        }
        off = pos + 1;
    }
    None
}

#[inline]
fn find_three(hay: &[u8], b0: u8, b1: u8, b2: u8) -> Option<usize> {
    let mut off = 0;
    while off + 2 < hay.len() {
        let rel = memchr::memchr(b0, &hay[off..hay.len() - 2])?;
        let pos = off + rel;
        if hay[pos + 1] == b1 && hay[pos + 2] == b2 {
            return Some(pos);
        }
        off = pos + 1;
    }
    None
}

#[inline]
fn find_four(hay: &[u8], needle: &[u8]) -> Option<usize> {
    let b0 = needle[0];
    let target = u32::from_ne_bytes([needle[0], needle[1], needle[2], needle[3]]);
    let mut off = 0;
    while off + 3 < hay.len() {
        let rel = memchr::memchr(b0, &hay[off..hay.len() - 3])?;
        let pos = off + rel;
        let cand = u32::from_ne_bytes([hay[pos], hay[pos + 1], hay[pos + 2], hay[pos + 3]]);
        if cand == target {
            return Some(pos);
        }
        off = pos + 1;
    }
    None
}

/// Scans a short haystack for `needle` (length >= 5) using `memchr` on the first byte and a
/// fast last-byte check before comparing the middle, avoiding `memmem::Finder::new` setup cost.
#[inline]
fn find_short_memchr(hay: &[u8], needle: &[u8]) -> Option<usize> {
    let nlen = needle.len();
    if hay.len() < nlen {
        return None;
    }
    let b0 = needle[0];
    let blast = needle[nlen - 1];
    let last_start = hay.len() - nlen + 1;
    let mut off = 0;
    while off < last_start {
        let rel = memchr::memchr(b0, &hay[off..last_start])?;
        let pos = off + rel;
        if hay[pos + nlen - 1] == blast && hay[pos + 1..pos + nlen - 1] == needle[1..nlen - 1] {
            return Some(pos);
        }
        off = pos + 1;
    }
    None
}

#[inline]
fn slice_part(p: &mut Process, hay: Eterm, bytes: &[u8], from: usize, to: usize) -> Eterm {
    let slice = &bytes[from..to];
    if slice.len() <= HEAP_BIN_LIMIT {
        heap::make_binary(p, slice)
    } else {
        let (root, offset) = binary::unwrap_root(hay);
        heap::make_sub_binary(p, root, offset + from as u64 * 8, slice.len() as u64 * 8)
    }
}

struct ShortMatches<'a> {
    hay: &'a [u8],
    needle: &'a [u8],
    finder: Option<memchr::memmem::Finder<'a>>,
    pos: usize,
    end: usize,
    scans: usize,
}

impl Iterator for ShortMatches<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.pos == self.end {
            return None;
        }
        self.scans += 1;
        let span = &self.hay[self.pos..self.end];
        let found = match self.needle.len() {
            1 => memchr::memchr(self.needle[0], span),
            2 => find_two(span, self.needle[0], self.needle[1]),
            3 => find_three(span, self.needle[0], self.needle[1], self.needle[2]),
            4 => find_four(span, self.needle),
            _ => match self.finder.as_ref() {
                Some(finder) => finder.find(span),
                None => find_short_memchr(span, self.needle),
            },
        };
        if let Some(offset) = found {
            let start = self.pos + offset;
            self.pos = start + self.needle.len();
            Some(start)
        } else {
            self.pos = self.end;
            None
        }
    }
}

fn short_split(
    p: &mut Process,
    term: Eterm,
    hits: &mut ShortMatches<'_>,
    opts: &ShortOpts,
) -> (Eterm, usize) {
    if !opts.global && !opts.trim && !opts.trim_all {
        let bytes = hits.hay;
        let width = hits.needle.len();
        return match hits.next() {
            Some(end) => {
                let left = slice_part(p, term, bytes, 0, end);
                let right = slice_part(p, term, bytes, end + width, bytes.len());
                let tail = heap::make_cons(p, right, Eterm::NIL);
                (heap::make_cons(p, left, tail), 2)
            }
            None => {
                let whole = slice_part(p, term, bytes, 0, bytes.len());
                (heap::make_cons(p, whole, Eterm::NIL), 1)
            }
        };
    }
    let search_opts = SearchOpts {
        global: opts.global,
        trim: opts.trim,
        trim_all: opts.trim_all,
        scope: Eterm::NIL,
        insert: Eterm::NIL,
    };
    let mut split = Split {
        list: ListBuilder::new(),
        empty: Eterm::NIL,
        held: 0,
        piece: None,
    };
    let bytes = hits.hay;
    let width = hits.needle.len();
    let mut last = 0;
    let mut emitted = 0;
    for end in hits {
        emitted += split.push_borrowed(p, term, bytes, last, end, &search_opts);
        last = end + width;
        if !opts.global {
            break;
        }
    }
    emitted += split.push_borrowed(p, term, bytes, last, bytes.len(), &search_opts);
    if !opts.trim {
        while split.held != 0 {
            split.emit_empty(p);
            emitted += 1;
        }
    }
    (split.list.finish(Eterm::NIL), emitted)
}

fn short_search(p: &mut Process, args: &[Eterm], kind: Kind) -> Option<BifResult> {
    if kind == Kind::Replace || p.ctx.reds_left < 3 {
        return None;
    }
    let bytes = binary::as_bytes(args[0])?;
    if bytes.len() > ALIGNED_WINDOW {
        return None;
    }
    let mut pattern = compiled_pattern_source(args[1]).unwrap_or(args[1]);
    if pattern.is_cons() && pattern.tail().is_nil() {
        pattern = pattern.head();
    }
    let needle = binary::as_bytes(pattern)?;
    if needle.is_empty() || needle.len() > WINDOW {
        return None;
    }
    let opts = short_options(kind, args.get(2).copied(), bytes.len())?;
    let (pos, end) = opts.scope;
    let max_matches = (end - pos) / needle.len();
    let split_matches = if opts.global {
        max_matches
    } else {
        max_matches.min(1)
    };
    // One needle setup, at most one extra scan step, and one completion.
    // Split also prepares the tail and can emit a part per hit plus the tail.
    let max_reductions = match kind {
        Kind::Match => 3,
        Kind::Matches => max_matches + 3,
        Kind::Split => 2 * split_matches + 5,
        Kind::Replace => unreachable!(),
    };
    if p.ctx.reds_left < max_reductions as i64 {
        return None;
    }

    let span_len = end - pos;
    let use_finder = needle.len() >= 5
        && if kind == Kind::Match {
            span_len > 512
        } else {
            span_len > 256
        };
    let mut hits = ShortMatches {
        hay: bytes,
        needle,
        finder: use_finder.then(|| memchr::memmem::Finder::new(needle)),
        pos,
        end,
        scans: 0,
    };
    let (result, fixed_steps) = match kind {
        Kind::Match => match hits.next() {
            Some(start) => (make_match(p, start, needle.len()), 1),
            None => (crate::atom!("nomatch"), 2),
        },
        Kind::Matches => {
            let mut list = ListBuilder::new();
            for start in &mut hits {
                let term = make_match(p, start, needle.len());
                list.push(p, term);
            }
            (list.finish(Eterm::NIL), 2)
        }
        Kind::Split => {
            let (result, emitted) = short_split(p, args[0], &mut hits, &opts);
            (result, 3 + emitted)
        }
        Kind::Replace => unreachable!(),
    };
    // Charge the same steps as the resumable path in one update. The bound
    // established above guarantees there would be no suspension between them.
    charge(p, (hits.scans + fixed_steps) as i64);
    Some(Ok(result))
}

fn search(p: &mut Process, args: &[Eterm], kind: Kind) -> BifResult {
    let mut state = if let Some(state) = take_trap::<Search>(p, BIF_BINARY_SEARCH) {
        *state
    } else {
        // One that goes on with its options has too many for this.
        if let Some(result) = short_search(p, args, kind) {
            return result;
        }
        Search::new(p, args, kind)?
    };
    loop {
        let result = state.step(p)?;
        charge(p, 1);
        if let Some(result) = result {
            return Ok(result);
        }
        if p.ctx.reds_left <= 0 {
            return Err(set_trap(p, BIF_BINARY_SEARCH, state));
        }
    }
}

pub fn binary_match(p: &mut Process, args: &[Eterm]) -> BifResult {
    search(p, args, Kind::Match)
}

pub fn binary_matches(p: &mut Process, args: &[Eterm]) -> BifResult {
    search(p, args, Kind::Matches)
}

pub fn binary_split(p: &mut Process, args: &[Eterm]) -> BifResult {
    search(p, args, Kind::Split)
}

pub fn binary_replace(p: &mut Process, args: &[Eterm]) -> BifResult {
    search(p, args, Kind::Replace)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn process() -> Process {
        Process::new(
            990_341,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    fn slow_result(p: &mut Process, args: &[Eterm], kind: Kind) -> Eterm {
        let mut state = Search::new(p, args, kind).unwrap();
        loop {
            let result = state.step(p).unwrap();
            charge(p, 1);
            if let Some(result) = result {
                return result;
            }
        }
    }

    #[test]
    fn short_single_pattern_matches_reference_and_reductions() {
        let mut p = process();
        let one = heap::make_binary(&mut p, b"a");
        let two = heap::make_binary(&mut p, b"aa");
        let list = heap::make_list(&mut p, &[two]);
        let compiled = super::super::binary_compile_pattern(&mut p, &[list]).unwrap();
        let range = heap::make_tuple(&mut p, &[Eterm::small(4), Eterm::small(-3)]);
        let scope = heap::make_tuple(&mut p, &[crate::atom!("scope"), range]);
        let global = crate::atom!("global");
        let trim = crate::atom!("trim");
        let trim_all = crate::atom!("trim_all");
        let options = [
            Eterm::NIL,
            heap::make_list(&mut p, &[global]),
            heap::make_list(&mut p, &[global, trim]),
            heap::make_list(&mut p, &[global, trim_all]),
            heap::make_list(&mut p, &[scope]),
            heap::make_list(&mut p, &[global, trim, scope]),
        ];
        for input in [b"".as_slice(), b"aa", b"aaabaa", b"babaab", b"bbbbbb"] {
            let hay = heap::make_binary(&mut p, input);
            for pattern in [one, two, list, compiled] {
                for &opts in if input.len() < 4 {
                    &options[..4]
                } else {
                    &options[..]
                } {
                    for kind in [Kind::Match, Kind::Matches, Kind::Split] {
                        let args = [hay, pattern, opts];
                        if !opts.list_iter().all(|opt| kind.takes(opt)) {
                            assert!(short_search(&mut p, &args, kind).is_none());
                            assert!(Search::new(&mut p, &args, kind).is_err());
                            continue;
                        }
                        p.ctx.reds_left = 100;
                        let reference = slow_result(&mut p, &args, kind);
                        let remaining = p.ctx.reds_left;
                        p.ctx.reds_left = 100;
                        let fast = short_search(&mut p, &args, kind).unwrap().unwrap();
                        assert!(crate::term::eq_exact(fast, reference));
                        assert_eq!(p.ctx.reds_left, remaining);
                    }
                }
            }
        }
    }

    #[test]
    fn short_single_pattern_bounds_and_resumes_existing_trap() {
        let mut p = process();
        let pattern = heap::make_binary(&mut p, b"a");
        let hay = heap::make_binary(&mut p, &[b'b'; ALIGNED_WINDOW]);
        let long = heap::make_binary(&mut p, &[b'b'; ALIGNED_WINDOW + 1]);
        let other = heap::make_binary(&mut p, b"x");
        let multi = heap::make_list(&mut p, &[pattern, other]);
        let unaligned = heap::make_sub_binary(&mut p, hay, 1, 8);
        let out_of_bounds = heap::make_tuple(&mut p, &[Eterm::small(4096), Eterm::small(1)]);
        let scope = heap::make_tuple(&mut p, &[crate::atom!("scope"), out_of_bounds]);
        let opts = heap::make_list(&mut p, &[scope]);

        p.ctx.reds_left = 3;
        assert_eq!(
            short_search(&mut p, &[hay, pattern], Kind::Match),
            Some(Ok(crate::atom!("nomatch")))
        );
        assert_eq!(p.ctx.reds_left, 0);
        p.ctx.reds_left = 10;
        assert!(short_search(&mut p, &[long, pattern], Kind::Match).is_none());
        assert!(short_search(&mut p, &[hay, multi], Kind::Match).is_none());
        assert!(short_search(&mut p, &[unaligned, pattern], Kind::Match).is_none());
        assert!(short_search(&mut p, &[hay, unaligned], Kind::Match).is_none());
        assert!(short_search(&mut p, &[hay, pattern, opts], Kind::Match).is_none());
        assert_eq!(p.ctx.reds_left, 10);
        assert_eq!(
            binary_match(&mut p, &[hay, pattern, opts]),
            Err(Exc::badarg())
        );

        p.ctx.reds_left = 1;
        assert_eq!(binary_match(&mut p, &[hay, pattern]), Err(Exc::trap()));
        assert!(p.trap.is_some());
        p.ctx.reds_left = 10;
        assert_eq!(
            binary_match(&mut p, &[hay, pattern]),
            Ok(crate::atom!("nomatch"))
        );
        assert_eq!(p.ctx.reds_left, 8);
        assert!(p.trap.is_none());
    }
}
