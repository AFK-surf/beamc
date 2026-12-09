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

    /// Emits at most one part per transition, including a run of empty parts.
    fn emit(&mut self, p: &mut Process, hay: Bytes, finish: bool) -> bool {
        if self.held != 0 && (self.piece.is_some() || finish) {
            if self.empty.is_nil() {
                self.empty = heap::make_binary(p, &[]);
            }
            self.list.push(p, self.empty);
            self.held -= 1;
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
    bytes: Vec<u8>,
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

    fn emit(&mut self, hay: Bytes, positions: &[usize]) -> bool {
        if let Some((source, from, to)) = self.pending.take() {
            let end = to.min(from + WINDOW);
            source.with_range::<WINDOW, _>(from, end, |bytes| self.bytes.extend_from_slice(bytes));
            if end < to {
                self.pending = Some((source, end, to));
            }
            return true;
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
            return true;
        }
        false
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
                    bytes: Vec::new(),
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
            Output::Replace(replace) => replace.emit(hay, &self.opts.insert_at),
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
                Output::Replace(replace) if self.tail_prepared => Ok(Some(
                    heap::make_binary_from_vec(p, core::mem::take(&mut replace.bytes)),
                )),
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

fn search(p: &mut Process, args: &[Eterm], kind: Kind) -> BifResult {
    let mut state = if let Some(state) = take_trap::<Search>(p, BIF_BINARY_SEARCH) {
        *state
    } else {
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
