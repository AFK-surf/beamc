use super::{compiled_pattern_source, search_opts, SearchOpts};
use crate::bif::{charge, set_trap, take_trap, BifResult, Exc, BIF_BINARY_SEARCH};
use crate::binary;
use crate::heap::{self, ListBuilder};
use crate::process::Process;
use crate::term::{Eterm, HEAP_BIN_LIMIT};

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
        let insert = opt.is_tuple() && opt.tuple_elems().first() == Some(&crate::atom!("insert_replaced"));
        let trim = opt == crate::atom!("trim") || opt == crate::atom!("trim_all");
        match self {
            Kind::Match | Kind::Matches => opt.is_tuple() && !insert,
            Kind::Split => !insert,
            Kind::Replace => !trim,
        }
    }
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

struct Replace {
    bytes: crate::bulk::OutBuf,
    replacement: Bytes,
    pending: Option<(Bytes, usize, usize)>,
    matched: Option<(usize, usize)>,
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
    fn emit(&mut self, hay: Bytes, positions: &[usize]) -> Result<bool, Exc> {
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
            } else if let Some(&next) = positions.get(self.insert) {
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
    fn new(args: &[Eterm], kind: Kind) -> Result<Self, Exc> {
        let hay = Bytes::new(args[0])?;
        let pending = compiled_pattern_source(args[1]).unwrap_or(args[1]);
        let opts_arg = args.get(if kind == Kind::Replace { 3 } else { 2 }).copied();
        if let Some(opts) = opts_arg {
            // Only `replace` minds the tail of an improper list, as in OTP.
            let list = if kind == Kind::Replace { opts.proper_list_len().is_some() } else { opts.is_list() };
            if !list || !opts.list_iter().all(|opt| kind.takes(opt)) {
                return Err(Exc::badarg());
            }
        }
        let mut opts = search_opts(opts_arg, hay.len)?;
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
                if opts.insert_at.iter().any(|&at| at > replacement.len) {
                    return Err(Exc::badarg());
                }
                opts.insert_at.sort_unstable();
                Output::Replace(Replace {
                    bytes: crate::bulk::OutBuf::default(),
                    replacement,
                    pending: None,
                    matched: None,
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
                pos: opts.scope.0,
                end: opts.scope.1,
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
            Output::Replace(replace) => replace.emit(hay, &self.opts.insert_at)?,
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

fn short_options(term: Option<Eterm>, len: usize) -> Option<SearchOpts> {
    let mut rest = term.unwrap_or(Eterm::NIL);
    // Bound option decoding too, and leave options that may allocate to the slow path.
    for _ in 0..4 {
        if !rest.is_cons() {
            break;
        }
        let option = rest.head();
        let flag = option == crate::atom!("global")
            || option == crate::atom!("trim")
            || option == crate::atom!("trim_all");
        let scope = option.is_tuple()
            && option.tuple_elems().len() == 2
            && option.tuple_elems()[0] == crate::atom!("scope");
        if !flag && !scope {
            return None;
        }
        rest = rest.tail();
    }
    if !rest.is_nil() {
        return None;
    }
    search_opts(term, len).ok()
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
            _ => self
                .finder
                .as_ref()
                .expect("finder built for needles of length >= 3")
                .find(span),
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
    opts: &SearchOpts,
) -> (Eterm, usize) {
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
        emitted += split.push_borrowed(p, term, bytes, last, end, opts);
        last = end + width;
        if !opts.global {
            break;
        }
    }
    emitted += split.push_borrowed(p, term, bytes, last, bytes.len(), opts);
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
    if !args.get(2).is_none_or(|opts| opts.list_iter().all(|opt| kind.takes(opt))) {
        return None;
    }
    let opts = short_options(args.get(2).copied(), bytes.len())?;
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

    let mut hits = ShortMatches {
        hay: bytes,
        needle,
        finder: (needle.len() >= 3).then(|| memchr::memmem::Finder::new(needle)),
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
        if let Some(result) = short_search(p, args, kind) {
            return result;
        }
        Search::new(args, kind)?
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
        let mut state = Search::new(args, kind).unwrap();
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
                            assert!(Search::new(&args, kind).is_err());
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
