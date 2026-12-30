//! Compiled patterns: the terms that stand for them, those a scope finds again, and how one is made of its
//! source.

use super::input::{bytes_of, charge_bytes, is_spent, Input, PART};
use super::options::Flags;
use super::pcre;
use super::search::{Compiling, Engine, Pattern};
use super::{a, charge_steps, steps_left, vec_size};
use crate::bif::{charge, BifResult, Exc};
use crate::nif::builtin::MagicRef;
use crate::process::Process;
use crate::term::Eterm;
use crate::{binary, heap, scope};
use std::collections::{btree_map, BTreeMap};
use std::hash::{BuildHasher, DefaultHasher, Hasher, RandomState};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

pub(super) struct Compiled {
    pub engine: Engine,
    pub flags: Flags,
    /// The newline convention, which the pattern may say itself.
    pub newline: pcre::Newline,
    pub bsr_anycrlf: bool,
    /// The characters newlines are made of.
    pub newlines: &'static [(u32, u32)],
    /// What it says itself of the matches it has.
    pub notempty: bool,
    pub notempty_atstart: bool,
    /// Capture groups (without group 0).
    pub groups: usize,
    pub names: Arc<pcre::Names>,
    /// Pattern source (to compile `anchored` / `notbol` / `noteol` run-time variants).
    pub src: Vec<u8>,
}

impl Compiled {
    pub(super) fn new(mut flags: Flags, engine: Engine, pattern: Pattern) -> Arc<Self> {
        // `(*UTF)` switches the pattern (and its subjects) to UTF-8.
        flags.unicode = pattern.opts.unicode;
        Arc::new(Self {
            engine,
            flags,
            newline: pattern.opts.newline,
            bsr_anycrlf: pattern.opts.bsr_anycrlf,
            newlines: pattern.opts.newlines(),
            notempty: pattern.opts.notempty,
            notempty_atstart: pattern.opts.notempty_atstart,
            groups: pattern.groups,
            names: pattern.names,
            src: pattern.src,
        })
    }

    /// Bytes it takes, but for what searches leave.
    fn size(&self) -> usize {
        size_of::<Self>() + self.engine.size() + self.names.size() + vec_size(&self.src)
    }

    /// `\r\n` is one newline.
    pub(super) fn pairs(&self) -> bool {
        matches!(self.newline, pcre::Newline::CrLf | pcre::Newline::AnyCrLf | pcre::Newline::Any)
    }
}

/// Those with one key, each with what it was compiled with: its source and these.
type Found = Vec<(Flags, Arc<Compiled>)>;

#[derive(Default)]
struct PatternCache {
    found: BTreeMap<u64, Found>,
    len: usize,
}

/// The compiled patterns of a scope.
#[derive(Default)]
pub(crate) struct Patterns {
    cache: OnceLock<Box<Mutex<PatternCache>>>,
    keys: OnceLock<RandomState>,
    /// Bytes they and what searches leave with them take: when to forget them.
    weight: AtomicUsize,
}

impl Patterns {
    fn lock(&self) -> std::sync::MutexGuard<'_, PatternCache> {
        self.cache.get_or_init(Box::default).lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Searches keep `bytes` more.
    pub(super) fn grow(&self, bytes: usize) {
        self.weight.fetch_add(bytes, Ordering::Relaxed);
    }

    /// Forgets them all.
    pub(crate) fn clear(&self) {
        if self.cache.get().is_some() {
            *self.lock() = PatternCache::default();
            self.weight.store(0, Ordering::Relaxed);
        }
    }

    fn hasher(&self, flags: Flags) -> DefaultHasher {
        let mut hasher = self.keys.get_or_init(RandomState::new).build_hasher();
        hasher.write_u32(flags.bits());
        hasher
    }

    fn find(&self, key: u64, src: &[u8], flags: Flags) -> Option<Arc<Compiled>> {
        self.lock().find(key, src, flags)
    }

    /// Has `c`, which was compiled with `flags`, found again; the one that is, if there was one. If
    /// there is no room for more, all there were are given back, to be dropped.
    fn keep(&self, key: u64, flags: Flags, c: Arc<Compiled>, limit: usize) -> (Arc<Compiled>, BTreeMap<u64, Found>) {
        let mut cache = self.lock();
        // Another scheduler may have compiled the same pattern while we built it.
        if let Some(own) = cache.find(key, &c.src, flags) {
            return (own, BTreeMap::new());
        }
        let mut old = BTreeMap::new();
        // What is only there to be found again takes little of what a scope may hold.
        if cache.len > 4096 || self.weight.load(Ordering::Relaxed) > limit / 8 {
            old = std::mem::take(&mut *cache).found;
            self.weight.store(0, Ordering::Relaxed);
        }
        cache.found.entry(key).or_default().push((flags, Arc::clone(&c)));
        cache.len += 1;
        self.grow(c.size());
        (c, old)
    }
}

impl PatternCache {
    fn find(&self, key: u64, src: &[u8], flags: Flags) -> Option<Arc<Compiled>> {
        let own = self.found.get(&key)?.iter().find(|(own, c)| *own == flags && c.src == src)?;
        Some(Arc::clone(&own.1))
    }
}

pub(super) type CompileError = (String, usize);

pub(super) fn begin(src: &[u8], flags: Flags) -> Result<Compiling, CompileError> {
    Compiling::new(src.to_vec(), flags.pcre_options()).map_err(|e| (e.msg, e.offset))
}

/// Finds or makes the compiled pattern of a source.
pub(super) struct Fetch {
    flags: Flags,
    source: Source,
    /// Of the options and what was looked at of the source.
    hasher: DefaultHasher,
    hashed: usize,
    stage: Stage,
}

enum Source {
    Given(Input),
    /// That of a pattern compiled with other options.
    Of(Arc<Compiled>),
}

enum Stage {
    Read,
    Find,
    Compile(Box<Compiling>),
    /// What there is no more room for goes, some in a turn.
    Drop(Arc<Compiled>, btree_map::IntoIter<u64, Found>),
}

impl Fetch {
    fn over(source: Source, flags: Flags) -> Self {
        Self { flags, source, hasher: scope::current().patterns.hasher(flags), hashed: 0, stage: Stage::Read }
    }

    pub(super) fn text(t: Eterm, flags: Flags) -> Result<Self, Exc> {
        Ok(Self::over(Source::Given(Input::new(t, flags.unicode)?), flags))
    }

    pub(super) fn like(c: Arc<Compiled>, flags: Flags) -> Self {
        Self::over(Source::Of(c), flags)
    }

    /// Goes on; `None` when it takes another turn. The inner error is that of the source.
    pub(super) fn go_on(&mut self, p: &mut Process) -> Result<Option<Result<Arc<Compiled>, CompileError>>, Exc> {
        loop {
            let text;
            let src = match (&self.source, &self.stage) {
                (Source::Of(c), _) => &c.src[..],
                (_, Stage::Read) => &[],
                (Source::Given(input), _) => {
                    text = input.text();
                    bytes_of(&text)
                }
            };
            match &mut self.stage {
                Stage::Read => {
                    if let Source::Given(input) = &mut self.source {
                        // No pattern that compiles is longer. What it is a part of is not read then.
                        let read = input.len() <= pcre::MAX_SOURCE && input.go_on(p)?;
                        if input.len() > pcre::MAX_SOURCE {
                            return Ok(Some(Err((pcre::TOO_LARGE.to_string(), pcre::MAX_SOURCE))));
                        }
                        if !read {
                            return Ok(None);
                        }
                    }
                    self.stage = Stage::Find;
                    continue;
                }
                Stage::Find => {
                    let part = &src[self.hashed..][..PART.min(src.len() - self.hashed)];
                    self.hasher.write(part);
                    self.hashed += part.len();
                    charge(p, (part.len() / 1024) as i64);
                    if self.hashed == src.len() {
                        if let Some(c) = scope::current().patterns.find(self.hasher.finish(), src, self.flags) {
                            return Ok(Some(Ok(c)));
                        }
                        charge_bytes(p, src.len());
                        match begin(src, self.flags) {
                            Ok(compiling) => self.stage = Stage::Compile(Box::new(compiling)),
                            Err(e) => return Ok(Some(Err(e))),
                        }
                    }
                }
                Stage::Compile(compiling) => {
                    let had = steps_left(p);
                    let mut left = had;
                    let made = compiling.go_on(&mut left);
                    charge_steps(p, had, left);
                    match made {
                        Some(Ok((engine, pattern))) => {
                            let scope = scope::current();
                            let made = Compiled::new(self.flags, engine, pattern);
                            let (c, old) = scope.patterns.keep(self.hasher.finish(), self.flags, made, scope.limit());
                            if old.is_empty() {
                                return Ok(Some(Ok(c)));
                            }
                            self.stage = Stage::Drop(c, old.into_iter());
                        }
                        Some(Err(e)) => return Ok(Some(Err((e.msg, e.offset)))),
                        None => {}
                    }
                }
                Stage::Drop(c, old) => {
                    if old.next().is_none() {
                        return Ok(Some(Ok(Arc::clone(c))));
                    }
                    charge(p, 4);
                }
            }
            if is_spent(p) {
                return Ok(None);
            }
        }
    }
}

const MAGIC: &[u8; 8] = b"beamrtRE";

fn pattern_type() -> &'static MagicRef<Arc<Compiled>> {
    static TYPE: OnceLock<MagicRef<Arc<Compiled>>> = OnceLock::new();
    TYPE.get_or_init(|| MagicRef::new("re_pattern"))
}

/// What a pattern term stands for.
pub(super) enum Given {
    Compiled(Arc<Compiled>),
    /// Of an earlier beamrt release, which stored the source in a binary.
    Source(Eterm, Flags),
}

/// Bytes `from..` of the binary `t`.
pub(super) fn rest_of(p: &mut Process, t: Eterm, from: usize) -> Eterm {
    let (root, bit) = binary::unwrap_root(t);
    heap::make_sub_binary(p, root, bit + from as u64 * 8, (binary::byte_size(t) - from as u64) * 8)
}

/// `{re_pattern, NumGroups, Unicode, UseCRLF, Ref}` -> the pattern.
pub(super) fn from_mp(p: &mut Process, t: Eterm) -> Option<Given> {
    if !t.is_tuple() {
        return None;
    }
    let e = t.tuple_elems();
    if e.len() != 5 || e[0] != crate::atom!("re_pattern") || !e[1..4].iter().all(|t| t.is_small()) {
        return None;
    }
    if let Some(pattern) = pattern_type().get(&e[4]) {
        return Some(Given::Compiled(Arc::clone(pattern)));
    }
    if !e[4].is_binary() {
        return None;
    }
    let b = binary::as_bytes(e[4])?;
    if b.len() < 9 || &b[..8] != MAGIC || b.len() - 9 > pcre::MAX_SOURCE {
        return None;
    }
    let flags = Flags::from_bits(b[8]);
    Some(Given::Source(rest_of(p, e[4], 9), flags))
}

pub(super) fn make_mp(p: &mut Process, c: Arc<Compiled>) -> BifResult {
    let numbers = [c.groups, c.flags.unicode.into(), c.pairs().into()].map(|n| Eterm::small(n as i64));
    let reference = pattern_type().make(p, c)?;
    Ok(heap::make_tuple(p, &[a("re_pattern"), numbers[0], numbers[1], numbers[2], reference]))
}
