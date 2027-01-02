use super::{compiled_pattern, scope_of, search_opts, CompiledPattern, SearchOpts};
use std::sync::Arc;
use crate::bif::{charge, set_trap, take_trap, BifResult, Exc, BIF_BINARY_SEARCH, BIF_BINARY_COMPILE};
use crate::binary;
use crate::heap::{self, ListBuilder};
use crate::process::Process;
use crate::scope;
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

// Reserve room for one complete transition even on a full byte fanout.
// Nothing has to remember a half-consumed sibling chain across a trap.
#[derive(Default)]
struct Work {
    steps: usize,
    probes: usize,
}

impl Work {
    #[inline]
    fn available(&self) -> bool {
        self.steps + self.probes < WINDOW - 256
    }

    fn reds(&self, building: bool) -> i64 {
        // Linux x86_64: ~2 ns per root transition, ~10 ns per construction
        // step. Charge dependent sibling loads separately.
        let ns = self.steps * if building { 10 } else { 2 } + self.probes * 5;
        crate::work::reds_for_ns(ns as u64).max(1)
    }
}

/// Flat Aho-Corasick trie. State 0 is the root and also the missing
/// edge sentinel. No recursive drop or per-prefix allocation. Non-root
/// edges are sparse and bounded by the byte alphabet.
#[derive(Default)]
struct State {
    byte: u8,
    sibling: u32,
    child: u32,
    fail: u32,
    depth: u32,
    longest: u32,
}

pub(super) struct Automaton {
    root: [u32; 256],
    states: Vec<State>,
    longest: u32,
}

struct Builder {
    table: Automaton,
    queue: Vec<u32>,
    head: usize,
    fallback: u32,
    current: u32,
}

#[derive(Default)]
struct Scanner {
    current: u32,
    limit: usize,
    next: usize,
    lengths: Vec<u32>,
    #[cfg(test)]
    scanned: usize,
}

impl Automaton {
    #[inline]
    fn edge(&self, from: u32, byte: u8, work: &mut Work) -> u32 {
        if from == 0 {
            return self.root[byte as usize];
        }
        let mut i = self.states[from as usize].child;
        while i != 0 {
            work.probes += 1;
            if self.states[i as usize].byte == byte {
                break;
            }
            i = self.states[i as usize].sibling;
        }
        i
    }
}

impl Builder {
    fn new() -> Self {
        Self {
            table: Automaton { root: [0; 256], states: vec![State::default()], longest: 0 },
            queue: Vec::new(),
            head: 0,
            fallback: 0,
            current: 0,
        }
    }

    fn insert(&mut self, bytes: &[u8], last: bool, work: &mut Work) -> Result<usize, Exc> {
        for (offset, &byte) in bytes.iter().rev().enumerate() {
            if !work.available() {
                return Ok(offset);
            }
            work.steps += 1;
            let parent = self.current;
            let mut next = self.table.edge(parent, byte, work);
            if next == 0 {
                next = u32::try_from(self.table.states.len()).map_err(|_| Exc::system_limit())?;
                let state = State {
                    byte,
                    sibling: self.table.states[parent as usize].child,
                    depth: self.table.states[parent as usize].depth + 1,
                    ..State::default()
                };
                scope::push(&mut self.table.states, state)?;
                self.table.states[parent as usize].child = next;
                if parent == 0 {
                    self.table.root[byte as usize] = next;
                }
            }
            self.current = next;
        }
        if last {
            let depth = self.table.states[self.current as usize].depth;
            self.table.states[self.current as usize].longest = depth;
            self.table.longest = self.table.longest.max(depth);
            self.current = 0;
        }
        Ok(bytes.len())
    }

    // Breadth first: a parent's failure link and its inherited longest
    // suffix are final before we visit the children. A long failure chain
    // itself can span several calls.
    fn build(&mut self, work: &mut Work) -> Result<bool, Exc> {
        if self.queue.is_empty() {
            scope::push(&mut self.queue, 0)?;
            self.current = self.table.states[0].child;
        }
        while work.available() {
            work.steps += 1;
            let child = self.current;
            if child == 0 {
                self.head += 1;
                let Some(&parent) = self.queue.get(self.head) else {
                    self.queue = Vec::new();
                    return Ok(true);
                };
                self.current = self.table.states[parent as usize].child;
                self.fallback = self.table.states[parent as usize].fail;
                continue;
            }
            let parent = self.queue[self.head];
            let fail = if parent == 0 { 0 } else {
                self.table.edge(self.fallback, self.table.states[child as usize].byte, work)
            };
            if fail == 0 && self.fallback != 0 {
                self.fallback = self.table.states[self.fallback as usize].fail;
                continue;
            }
            self.table.states[child as usize].fail = fail;
            self.table.states[child as usize].longest = self.table.states[child as usize].longest.max(self.table.states[fail as usize].longest);
            scope::push(&mut self.queue, child)?;
            self.current = self.table.states[child as usize].sibling;
            self.fallback = self.table.states[parent as usize].fail;
        }
        Ok(false)
    }
}

impl Scanner {
    // Reversed patterns make the longest output at i the longest match
    // *starting* at i. Overlap by L bytes so every start is decidable.
    // Only starts inside the window are committed in the forward pass.
    fn scan(&mut self, table: &Automaton, hay: Bytes, pos: &mut usize, end: usize, work: &mut Work)
        -> Result<SearchStep, Exc>
    {
        if *pos >= end {
            return Ok(SearchStep::Done);
        }
        if *pos >= self.limit {
            let longest = table.longest as usize;
            // Start small for line-oriented searches. At the next boundary
            // lengths still contains one entry per start in the last window.
            // Once at the cap, right context costs at most 25% extra.
            let cap = ALIGNED_WINDOW.max(longest.saturating_mul(4));
            let width = self.lengths.len().saturating_mul(2)
                .clamp(64.max(longest), cap).min(end - *pos);
            self.limit = *pos + width;
            self.next = end.min(self.limit.saturating_add(longest));
            self.current = 0;
            self.lengths.clear();
            if self.lengths.capacity() < width {
                if !crate::scope::has_room_for::<u32>(width) {
                    return Err(Exc::system_limit());
                }
                self.lengths.try_reserve_exact(width).map_err(|_| Exc::system_limit())?;
            }
        }
        // pos stays at the left boundary until the reverse pass is done.
        if self.next > *pos {
            let from = (*pos).max(self.next.saturating_sub(WINDOW));
            hay.with_range::<WINDOW, _>(from, self.next, |bytes| {
                for &byte in bytes.iter().rev() {
                    loop {
                        if !work.available() {
                            return;
                        }
                        work.steps += 1;
                        let dest = table.edge(self.current, byte, work);
                        if dest != 0 || self.current == 0 {
                            self.current = dest;
                            break;
                        }
                        self.current = table.states[self.current as usize].fail;
                    }
                    self.next -= 1;
                    #[cfg(test)]
                    { self.scanned += 1; }
                    if self.next < self.limit {
                        self.lengths.push(table.states[self.current as usize].longest);
                    }
                }
            });
            if self.next > *pos {
                return Ok(SearchStep::Pending);
            }
        }
        while *pos < self.limit && work.available() {
            work.steps += 1;
            let at = *pos;
            let len = self.lengths[self.limit - 1 - at] as usize;
            *pos += len.max(1);
            if len != 0 {
                return Ok(SearchStep::Found(at, len));
            }
        }
        Ok(SearchStep::Pending)
    }
}

fn next_pattern(pending: &mut Eterm) -> Result<Bytes, Exc> {
    let term = if pending.is_cons() {
        let head = pending.head();
        *pending = pending.tail();
        if !pending.is_nil() && !pending.is_cons() {
            return Err(Exc::badarg());
        }
        head
    } else {
        core::mem::replace(pending, Eterm::NIL)
    };
    let bytes = Bytes::new(term)?;
    if bytes.len == 0 {
        return Err(Exc::badarg());
    }
    Ok(bytes)
}

impl Builder {
    fn feed(&mut self, pat: Bytes, offset: &mut usize, work: &mut Work) -> Result<bool, Exc> {
        let to = pat.len - *offset;
        let from = to.saturating_sub(WINDOW);
        *offset += pat.with_range::<WINDOW, _>(from, to, |part| {
            self.insert(part, from == 0, work)
        })?;
        if *offset == pat.len {
            *offset = 0;
            return Ok(true);
        }
        Ok(false)
    }
}

struct Compile {
    pending: Eterm,
    current: Option<Bytes>,
    offset: usize,
    single: bool,
    builder: Box<Builder>,
}

fn compiled_ref(p: &mut Process, cp: CompiledPattern, size: usize) -> BifResult {
    let kind = if cp.single { crate::atom!("bm") } else { crate::atom!("ac") };
    let r = super::compiled_pattern_type().make_owning(p, Arc::new(cp), size)?;
    Ok(heap::make_tuple(p, &[kind, r]))
}

/// Compile without retaining input terms. A short single needle continues
/// to use memmem. Long single needles keep the bm tag but use the trie.
pub fn binary_compile_pattern(p: &mut Process, args: &[Eterm]) -> BifResult {
    let mut state = if let Some(state) = take_trap::<Compile>(p, BIF_BINARY_COMPILE) {
        *state
    } else {
        let mut pending = args[0];
        let first = next_pattern(&mut pending)?;
        let single = pending.is_nil();
        if single && first.len <= WINDOW {
            if !crate::scope::has_room(first.len) {
                return Err(Exc::system_limit());
            }
            let needle = first.with_range::<WINDOW, _>(0, first.len, |bytes| Box::<[u8]>::from(bytes));
            let cp = CompiledPattern { single, needle: Some(needle), table: None };
            charge(p, 1);
            return compiled_ref(p, cp, first.len);
        }
        Compile {
            pending, current: Some(first), offset: 0, single,
            builder: Box::new(Builder::new()),
        }
    };
    loop {
        let mut work = Work::default();
        if let Some(pat) = state.current {
            if state.builder.feed(pat, &mut state.offset, &mut work)? {
                state.current = if state.pending.is_nil() {
                    None
                } else {
                    Some(next_pattern(&mut state.pending)?)
                };
            }
        } else if state.builder.build(&mut work)? {
            charge(p, work.reds(true));
            let table = state.builder.table;
            let size = size_of::<Automaton>() + table.states.capacity() * size_of::<State>();
            let cp = CompiledPattern { single: state.single, needle: None, table: Some(Box::new(table)) };
            return compiled_ref(p, cp, size);
        }
        charge(p, work.reds(true));
        if p.ctx.reds_left <= 0 {
            return Err(set_trap(p, BIF_BINARY_COMPILE, state));
        }
    }
}

struct Cursor {
    hay: Bytes,
    pending: Eterm,
    compiled: Option<Arc<CompiledPattern>>,
    patterns: Vec<Bytes>,
    finder: Option<memchr::memmem::Finder<'static>>,
    pos: usize,
    end: usize,
    pattern: usize,
    offset: usize,
    machine: Option<Box<Builder>>,
    ready: bool,
    scanner: Scanner,
    work: Work,
}

enum SearchStep {
    Pending,
    Found(usize, usize),
    Done,
}

impl Cursor {
    fn step(&mut self) -> Result<SearchStep, Exc> {
        if self.finder.is_none() {
            if let Some(needle) = self.compiled.as_ref().and_then(|cp| cp.single()) {
                self.finder = Some(memchr::memmem::Finder::new(needle).into_owned());
                return Ok(SearchStep::Pending);
            }
        }
        if !self.pending.is_nil() {
            let bytes = next_pattern(&mut self.pending)?;
            if self.pending.is_nil() && self.patterns.is_empty() && bytes.len <= WINDOW {
                // Copy a bounded needle. Heap storage may move between reductions.
                self.finder = Some(bytes.with_range::<WINDOW, _>(0, bytes.len, |needle| {
                    memchr::memmem::Finder::new(needle).into_owned()
                }));
            }
            scope::push(&mut self.patterns, bytes)?;
            return Ok(SearchStep::Pending);
        }
        if self.patterns.is_empty() && self.compiled.is_none() {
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
        let table = if let Some(cp) = &self.compiled {
            cp.table.as_deref().unwrap()
        } else {
            // Up to 64 position/pattern pairs cost less than allocating
            // a root table. Never switch algorithms mid-candidate.
            if self.machine.is_none() && (self.end - self.pos).saturating_mul(self.patterns.len()) <= 64 {
                return Ok(self.direct());
            }
            let machine = self.machine.get_or_insert_with(|| Box::new(Builder::new()));
            if let Some(&pat) = self.patterns.get(self.pattern) {
                if pat.len > self.end - self.pos || machine.feed(pat, &mut self.offset, &mut self.work)? {
                    self.pattern += 1;
                }
                return Ok(SearchStep::Pending);
            }
            if !self.ready {
                if machine.table.states.len() == 1 {
                    return Ok(SearchStep::Done);
                }
                self.ready = machine.build(&mut self.work)?;
                return Ok(SearchStep::Pending);
            }
            &machine.table
        };
        self.scanner.scan(table, self.hay, &mut self.pos, self.end, &mut self.work)
    }

    fn direct(&mut self) -> SearchStep {
        self.hay.with_range::<64, _>(self.pos, self.end, |bytes| {
            for i in 0..bytes.len() {
                let mut longest = 0;
                for pat in &self.patterns {
                    self.work.steps += 1;
                    if pat.len > longest && pat.len <= bytes.len() - i
                        && pat.with_range::<64, _>(0, pat.len, |p| bytes[i..].starts_with(p))
                    {
                        longest = pat.len;
                    }
                }
                self.pos += 1;
                if longest != 0 {
                    let start = self.pos - 1;
                    self.pos = start + longest;
                    return SearchStep::Found(start, longest);
                }
            }
            SearchStep::Done
        })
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
        let compiled = compiled_pattern(args[1]);
        let pending = if compiled.is_some() { Eterm::NIL } else { args[1] };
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
                finder: None,
                ready: compiled.is_some(),
                compiled,
                patterns: Vec::new(),
                pos: opts.scope.0,
                end: opts.scope.1,
                pattern: 0,
                offset: 0,
                machine: None,
                scanner: Scanner::default(),
                work: Work::default(),
            },
            opts,
            output,
            last: 0,
            no_more_matches: false,
            tail_prepared: false,
        })
    }

    fn step(&mut self, p: &mut Process) -> Result<Option<Eterm>, Exc> {
        self.cursor.work = Work::default();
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
                    let bytes = core::mem::take(&mut replace.bytes).into_vec()?;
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
        scope: opts.scope,
        insert_at: Vec::new(),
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
    let compiled_cp = compiled_pattern(args[1]);
    let needle = if let Some(cp) = compiled_cp.as_deref() {
        cp.single()?
    } else {
        let mut pattern = args[1];
        if pattern.is_cons() && pattern.tail().is_nil() {
            pattern = pattern.head();
        }
        binary::as_bytes(pattern)?
    };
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
        if let Some(result) = short_search(p, args, kind) {
            return result;
        }
        Search::new(args, kind)?
    };
    loop {
        let building = !state.cursor.ready;
        let result = state.step(p)?;
        charge(p, state.cursor.work.reds(building));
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
    fn early_match_reads_only_the_first_window() {
        let mut p = process();
        let hay = heap::make_binary(&mut p, &vec![b'a'; 1_000_000]);
        let first = heap::make_binary(&mut p, b"a");
        let longer = heap::make_binary(&mut p, b"aa");
        let unrelated = heap::make_binary(&mut p, b"bb");
        let patterns = heap::make_list(&mut p, &[first, unrelated, longer]);
        let mut search = Search::new(&[hay, patterns], Kind::Match).unwrap();
        let found = loop {
            if let Some(result) = search.step(&mut p).unwrap() { break result; }
        };
        assert_eq!(found.tuple_elems(), &[Eterm::small(0), Eterm::small(2)]);
        assert_eq!(search.cursor.scanner.scanned, 64 + 2);
    }

    #[test]
    fn full_fanout_bounds_every_step_and_reuses_compiled_table() {
        let mut p = process();
        let needles: Vec<_> = (0..=255).map(|b| heap::make_binary(&mut p, &[b'a', b, b'z'])).collect();
        let pats = heap::make_list(&mut p, &needles);
        let hay = heap::make_binary(&mut p, &[b'y', 0, b'z'].repeat(1024));
        p.ctx.reds_left = 1;
        assert!(binary_compile_pattern(&mut p, &[pats]).is_err());
        p.ctx.reds_left = 100_000;
        let cp = binary_compile_pattern(&mut p, &[pats]).unwrap();
        for pat in [pats, cp] {
            let mut search = Search::new(&[hay, pat], Kind::Match).unwrap();
            let mut probes = 0;
            loop {
                let scanning = search.cursor.ready;
                let result = search.step(&mut p).unwrap();
                let work = &search.cursor.work;
                assert!(work.steps + work.probes <= WINDOW);
                if scanning {
                    probes += work.probes;
                }
                if let Some(value) = result {
                    assert_eq!(value, crate::atom!("nomatch"));
                    break;
                }
            }
            assert!(probes >= 256 * 1024);
            assert_eq!(search.cursor.machine.is_none(), pat == cp);
        }
    }

    // Tight for a full scan without boundary-crossing matches. A match
    // skipping a boundary can only reduce the remaining input and overlap.
    fn scan_bound(n: usize, longest: usize) -> usize {
        let mut width = longest.max(64);
        let mut end = width;
        let mut bound = n;
        while end < n {
            bound += longest.min(n - end);
            width = (width * 2).min(ALIGNED_WINDOW.max(4 * longest));
            end += width;
        }
        bound
    }

    #[test]
    fn global_matches_bound_rescans_across_repeated_prefixes() {
        let run = |patterns: &[&[u8]], hay: &[u8]| {
            let mut ac = Builder::new();
            for pat in patterns {
                let mut offset = 0;
                while offset < pat.len() {
                    offset += ac.insert(&pat[..pat.len() - offset], true, &mut Work::default()).unwrap();
                }
            }
            while !ac.build(&mut Work::default()).unwrap() {}
            let mut scanner = Scanner::default();
            let mut pos = 0;
            let mut hits = Vec::new();
            let mut p = process();
            let input = Bytes::new(heap::make_binary(&mut p, hay)).unwrap();
            loop {
                let mut work = Work::default();
                let step = scanner.scan(&ac.table, input, &mut pos, hay.len(), &mut work).unwrap();
                assert!(work.steps + work.probes <= WINDOW);
                match step {
                    SearchStep::Found(at, len) => hits.push((at, len)),
                    SearchStep::Done => break,
                    SearchStep::Pending => {}
                }
            }
            let longest = ac.table.longest as usize;
            assert!(scanner.scanned <= scan_bound(hay.len(), longest));
            hits
        };
        let mut long = vec![b'a'; 1000];
        long.push(b'b');
        assert_eq!(run(&[b"a", &long], &[b'a'; 100_000]).len(), 100_000);
        let mut alternating = b"ab".repeat(500);
        alternating.push(b'x');
        assert_eq!(run(&[b"a", &alternating], &b"ab".repeat(50_000)).len(), 50_000);
        // The cde suffix overlaps abc, de does not.
        let hits = run(&[b"abc", b"abcdef", b"cde", b"de"], b"abcde");
        assert_eq!(hits, [(0, 3), (3, 2)]);
    }

    #[test]
    fn window_search_matches_leftmost_longest_reference() {
        let mut seed = 29u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            (seed >> 32) as usize % n
        };
        let mut p = process();
        for round in 0..1000 {
            let mut patterns = vec![b"aba".to_vec(), b"ab".to_vec(), b"ba".to_vec()];
            for _ in 0..next(12) {
                patterns.push((0..1 + next(12)).map(|_| b'a' + next(3) as u8).collect());
            }
            let hay: Vec<_> = (0..1 + next(if round < 32 { 24_000 } else { 128 })).map(|_| b'a' + next(3) as u8).collect();
            let mut ac = Builder::new();
            let mut scanner = Scanner::default();
            for pattern in &patterns {
                ac.insert(pattern, true, &mut Work::default()).unwrap();
            }
            while !ac.build(&mut Work::default()).unwrap() {}
            let mut pos = 0;
            let mut got = Vec::new();
            let input = if round % 2 == 0 {
                // Leave one bit before the payload, including for inputs
                // that cross several windows and resume partway through.
                let mut shifted = vec![0; hay.len() + 1];
                for (i, &b) in hay.iter().enumerate() {
                    shifted[i] |= b >> 1;
                    shifted[i + 1] = b << 7;
                }
                let root = heap::make_binary(&mut p, &shifted);
                heap::make_sub_binary(&mut p, root, 1, hay.len() as u64 * 8)
            } else {
                heap::make_binary(&mut p, &hay)
            };
            let input = Bytes::new(input).unwrap();
            while pos < hay.len() {
                let mut work = Work { steps: WINDOW - 257 - next(8), probes: 0 };
                match scanner.scan(&ac.table, input, &mut pos, hay.len(), &mut work).unwrap() {
                    SearchStep::Done => break,
                    SearchStep::Pending => {}
                    SearchStep::Found(at, len) => got.push((at, len)),
                }
            }
            assert!(scanner.scanned <= scan_bound(hay.len(), ac.table.longest as usize));
            let mut expected = Vec::new();
            let mut i = 0;
            while i < hay.len() {
                if let Some(len) = patterns.iter().filter(|pat| hay[i..].starts_with(pat))
                    .map(Vec::len).max() {
                    expected.push((i, len));
                    i += len;
                } else {
                    i += 1;
                }
            }
            assert_eq!(got, expected, "{patterns:?} in {hay:?}");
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
