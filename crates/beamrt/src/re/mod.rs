//! `re`: OTP's regular expression BIFs (`re:compile/1,2`, `re:run/2,3`, `re:replace/3,4`,
//! `re:split/2,3`, `re:version/0`) with an engine of their own, so every target builds without a
//! PCRE C library.
//!
//! A compiled pattern is OTP's shape `{re_pattern, NumGroups, Unicode, UseCRLF, Ref}`; the program it
//! was compiled to is cached by its source and options. Uncompiled patterns given to
//! `run`/`replace`/`split` go through the same cache.
//!
//! Semantics follow PCRE (leftmost-first alternation, greedy and lazy quantifiers, classes,
//! anchors, `caseless`/`multiline`/`dotall`/`extended`/`ungreedy`, look-around, and
//! backreferences); without `unicode` the subject is matched byte-wise (latin-1), as PCRE
//! does without UTF.
//!
//! Soft real time: [`pcre`] reads a pattern, [`program`] and [`classes`] make a program of it, and
//! [`dfa`] or [`backtrack`] searches with that. Each of them counts what it does in steps and stops
//! when there are no more: then the BIF traps (yields and is re-entered with the same arguments), and
//! what was made so far is what the process, and so its scope, is charged for. It is the same
//! whatever the scope is, and however large the pattern and the subject are.

mod backtrack;
mod chars;
mod classes;
mod dfa;
mod literals;
mod pcre;
mod program;
mod search;

use crate::bif::{BifResult, Exc, BIF_RE_COMPILE, BIF_RE_REPLACE, BIF_RE_RUN, BIF_RE_SPLIT, ELEMS_PER_RED};
use crate::heap::{self, TermAlloc};
use crate::nif::builtin::MagicRef;
use crate::process::Process;
use crate::scope;
use crate::term::Eterm;
use program::Text;
use search::{Compiling, Engine, Groups, Limit, Pattern, Rules, Search, Want, UNSET};
use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

fn a(s: &str) -> Eterm {
    crate::atom::atom(s)
}

/// The name of an atom term ("" for anything else).
fn atom_name(t: Eterm) -> &'static str {
    if t.is_atom() {
        crate::atom::name(t.atom_id()).unwrap_or("")
    } else {
        ""
    }
}

/// Steps for as long as the process has reductions: a step is a look at an op, a character or a few.
fn steps_left(p: &Process) -> usize {
    p.ctx.reds_left.clamp(1, beamc_core::abi::CONTEXT_REDS) as usize * ELEMS_PER_RED
}

/// Charges for the steps of [`steps_left`] that were taken.
fn charge_steps(p: &mut Process, had: usize, left: usize) {
    crate::bif::charge(p, 1 + ((had - left) / ELEMS_PER_RED) as i64);
}

// ------------------------------------------------------------------------------------------
// Compile options and the pattern cache
// ------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
struct Flags {
    caseless: bool,
    multiline: bool,
    dotall: bool,
    extended: bool,
    ungreedy: bool,
    unicode: bool,
    anchored: bool,
    no_auto_capture: bool,
    dupnames: bool,
    dollar_endonly: bool,
    ucp: bool,
    firstline: bool,
    never_utf: bool,
    bsr_anycrlf: bool,
    newline: pcre::Newline,
    /// Run options that change what `^` / `$` may match (a pattern variant is compiled).
    notbol: bool,
    noteol: bool,
}

impl Flags {
    fn bits(&self) -> u8 {
        (self.caseless as u8)
            | (self.multiline as u8) << 1
            | (self.dotall as u8) << 2
            | (self.extended as u8) << 3
            | (self.ungreedy as u8) << 4
            | (self.unicode as u8) << 5
            | (self.anchored as u8) << 6
            | (self.no_auto_capture as u8) << 7
    }
    /// Flags of a pattern term written by an earlier beamrt (first eight options only).
    fn from_bits(b: u8) -> Flags {
        Flags {
            caseless: b & 1 != 0,
            multiline: b & 2 != 0,
            dotall: b & 4 != 0,
            extended: b & 8 != 0,
            ungreedy: b & 16 != 0,
            unicode: b & 32 != 0,
            anchored: b & 64 != 0,
            no_auto_capture: b & 128 != 0,
            ..Flags::default()
        }
    }
    /// Applies one compile option; `Ok(false)` if `o` is not a compile option.
    fn apply(&mut self, o: Eterm) -> Result<bool, Exc> {
        if o.is_atom() {
            match atom_name(o) {
                "caseless" => self.caseless = true,
                "multiline" => self.multiline = true,
                "dotall" => self.dotall = true,
                "extended" => self.extended = true,
                "ungreedy" => self.ungreedy = true,
                "unicode" => self.unicode = true,
                "anchored" => self.anchored = true,
                "no_auto_capture" => self.no_auto_capture = true,
                "dupnames" => self.dupnames = true,
                "dollar_endonly" => self.dollar_endonly = true,
                "ucp" => self.ucp = true,
                "firstline" => self.firstline = true,
                "never_utf" => self.never_utf = true,
                "bsr_anycrlf" => self.bsr_anycrlf = true,
                "bsr_unicode" => self.bsr_anycrlf = false,
                // Optimisation hints with no effect on the result.
                "no_start_optimize" | "optimize" => {}
                _ => return Ok(false),
            }
            return Ok(true);
        }
        if o.is_tuple() && o.tuple_elems().len() == 2 && o.tuple_elems()[0] == a("newline") {
            self.newline = match atom_name(o.tuple_elems()[1]) {
                "lf" => pcre::Newline::Lf,
                "cr" => pcre::Newline::Cr,
                "crlf" => pcre::Newline::CrLf,
                "anycrlf" => pcre::Newline::AnyCrLf,
                "any" => pcre::Newline::Any,
                "nul" => pcre::Newline::Nul,
                _ => return Err(Exc::badarg()),
            };
            return Ok(true);
        }
        Ok(false)
    }
    fn pcre_options(&self) -> pcre::Options {
        pcre::Options {
            caseless: self.caseless,
            multiline: self.multiline,
            dotall: self.dotall,
            extended: self.extended,
            ungreedy: self.ungreedy,
            unicode: self.unicode,
            no_auto_capture: self.no_auto_capture,
            dupnames: self.dupnames,
            dollar_endonly: self.dollar_endonly,
            ucp: self.ucp,
            newline: self.newline,
            bsr_anycrlf: self.bsr_anycrlf,
            notbol: self.notbol,
            noteol: self.noteol,
        }
    }
}

struct Compiled {
    engine: Engine,
    flags: Flags,
    /// The newline convention, which the pattern may say itself.
    newline: pcre::Newline,
    /// Capture groups (without group 0).
    groups: usize,
    /// `(name, group)` sorted by name (a name repeats with `dupnames`).
    names: Vec<(Vec<u8>, usize)>,
    /// Pattern source (to compile `anchored` / `notbol` / `noteol` run-time variants).
    src: Vec<u8>,
}

impl Compiled {
    /// Bytes it takes, but for what searches leave.
    fn size(&self) -> usize {
        let names: usize = self.names.iter().map(|own| own.0.capacity()).sum();
        size_of::<Self>() + self.engine.size() + vec_size(&self.names) + names + vec_size(&self.src)
    }

    /// The groups of a name, in order.
    fn groups_named(&self, name: &[u8]) -> &[(Vec<u8>, usize)] {
        let from = self.names.partition_point(|(n, _)| n.as_slice() < name);
        let same = &self.names[from..];
        &same[..same.partition_point(|(n, _)| n == name)]
    }

    /// Group names in sorted order, each once (names repeat under `dupnames`).
    fn distinct_names(&self) -> impl Iterator<Item = &[u8]> {
        self.names
            .iter()
            .enumerate()
            .filter(|(i, (n, _))| *i == 0 || self.names[i - 1].0 != *n)
            .map(|(_, (n, _))| n.as_slice())
    }
}

/// Compiled patterns by source; one source may be compiled under several flag sets.
type PatternBucket = HashMap<Vec<u8>, Vec<(Flags, Arc<Compiled>)>>;

struct PatternCache {
    buckets: [Option<PatternBucket>; 256],
    len: usize,
}

impl PatternCache {
    fn clear(&mut self) {
        self.buckets.fill_with(|| None);
        self.len = 0;
    }
}

/// Bytes of a list's items.
fn vec_size<T>(list: &Vec<T>) -> usize {
    list.capacity() * size_of::<T>()
}

/// Bytes of what is counted, with the counters.
fn arc_size<T: ?Sized>(own: &Arc<T>) -> usize {
    size_of_val(&**own) + 2 * size_of::<usize>()
}

/// The compiled patterns of a scope.
#[derive(Default)]
pub(crate) struct Patterns {
    cache: OnceLock<Box<Mutex<PatternCache>>>,
    /// Bytes they and what searches leave with them take: when to forget them.
    weight: AtomicUsize,
}

impl Patterns {
    fn lock(&self) -> std::sync::MutexGuard<'_, PatternCache> {
        let cache = self.cache.get_or_init(|| {
            Box::new(Mutex::new(PatternCache {
                buckets: std::array::from_fn(|_| None),
                len: 0,
            }))
        });
        cache.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Forgets them all.
    pub(crate) fn clear(&self) {
        if self.cache.get().is_some() {
            self.lock().clear();
            self.weight.store(0, Ordering::Relaxed);
        }
    }
}

type CompileError = (String, usize);

fn cached_pattern(src: &[u8], flags: Flags) -> Option<Arc<Compiled>> {
    scope::current().patterns.lock().buckets[usize::from(flags.bits())]
        .as_ref()
        .and_then(|patterns| patterns.get(src))
        .and_then(|v| v.iter().find(|(f, _)| *f == flags))
        .map(|(_, compiled)| Arc::clone(compiled))
}

/// Reads the options of pattern text, for as long as nothing has been compiled.
fn begin(src: &[u8], flags: Flags) -> Result<Compiling, CompileError> {
    if flags.never_utf
        && (flags.unicode || src.starts_with(b"(*UTF)") || src.starts_with(b"(*UTF8)"))
    {
        return Err(("using UTF is disabled by the application".to_string(), 0));
    }
    Compiling::new(src, flags.pcre_options()).map_err(|e| (e.msg, e.offset))
}

impl Compiled {
    fn new(src: &[u8], mut flags: Flags, engine: Engine, pattern: Pattern) -> Arc<Self> {
        // `(*UTF)` switches the pattern (and its subjects) to UTF-8.
        flags.unicode = pattern.opts.unicode;
        let mut names: Vec<_> = pattern.names.into_iter().map(|(name, group)| (name.into_bytes(), group)).collect();
        names.sort();
        Arc::new(Self {
            engine,
            flags,
            newline: pattern.opts.newline,
            groups: pattern.groups,
            names,
            src: src.to_vec(),
        })
    }
}

/// Has `c`, which was compiled from `src` with `flags`, found again; the one that is, if there was one.
fn keep_pattern(src: &[u8], flags: Flags, c: Arc<Compiled>) -> Arc<Compiled> {
    let bucket = usize::from(flags.bits());
    let scope = scope::current();
    let mut g = scope.patterns.lock();
    // Another scheduler may have compiled the same pattern while we built it.
    if let Some(existing) = g.buckets[bucket]
        .as_ref()
        .and_then(|patterns| patterns.get(src))
        .and_then(|v| v.iter().find(|(f, _)| *f == flags))
    {
        return Arc::clone(&existing.1);
    }
    // What is only there to be found again takes little of what a scope may hold.
    if g.len > 4096 || scope.patterns.weight.load(Ordering::Relaxed) > scope.limit() / 8 {
        g.clear();
        scope.patterns.weight.store(0, Ordering::Relaxed);
    }
    g.buckets[bucket]
        .get_or_insert_with(HashMap::new)
        .entry(src.to_vec())
        .or_default()
        .push((flags, Arc::clone(&c)));
    g.len += 1;
    scope.patterns.weight.fetch_add(c.size() + src.len(), Ordering::Relaxed);
    c
}

const MAGIC: &[u8; 8] = b"beamrtRE";

fn pattern_type() -> &'static MagicRef<Arc<Compiled>> {
    static TYPE: OnceLock<MagicRef<Arc<Compiled>>> = OnceLock::new();
    TYPE.get_or_init(|| MagicRef::new("re_pattern"))
}

/// What a pattern term stands for.
enum Given {
    Compiled(Arc<Compiled>),
    /// Of an earlier beamrt release, which stored the source in a binary.
    Source(Vec<u8>, Flags),
}

/// `{re_pattern, NumGroups, Unicode, UseCRLF, Ref}` -> the pattern.
fn from_mp(t: Eterm) -> Option<Given> {
    if !t.is_tuple() {
        return None;
    }
    let e = t.tuple_elems();
    if e.len() != 5 || e[0] != a("re_pattern") || !e[1..4].iter().all(|t| t.is_small()) {
        return None;
    }
    if let Some(pattern) = pattern_type().get(&e[4]) {
        return Some(Given::Compiled(Arc::clone(pattern)));
    }
    if !e[4].is_binary() {
        return None;
    }
    let b = crate::binary::as_bytes(e[4])?;
    if b.len() < 9 || &b[..8] != MAGIC || b.len() - 9 > pcre::MAX_SOURCE {
        return None;
    }
    Some(Given::Source(b[9..].to_vec(), Flags::from_bits(b[8])))
}

fn make_mp(p: &mut Process, c: Arc<Compiled>) -> BifResult {
    let groups = Eterm::small(c.groups as i64);
    let unicode = Eterm::small(c.flags.unicode as i64);
    let pairs = matches!(c.newline, pcre::Newline::CrLf | pcre::Newline::AnyCrLf | pcre::Newline::Any);
    let reference = pattern_type().make(p, c)?;
    Ok(heap::make_tuple(
        p,
        &[a("re_pattern"), groups, unicode, Eterm::small(pairs as i64), reference],
    ))
}

/// Pattern / subject text: a binary, or chardata (UTF-8 encoded with `unicode`, else
/// latin-1 bytes).
fn text_bytes(t: Eterm, unicode: bool) -> Result<Cow<'static, [u8]>, Exc> {
    if let Some(b) = t.is_binary().then(|| crate::binary::as_bytes(t)).flatten() {
        // Like PCRE's UTF check in OTP: invalid UTF-8 with `unicode` is badarg.
        if unicode && std::str::from_utf8(b).is_err() {
            return Err(Exc::badarg());
        }
        return Ok(Cow::Borrowed(b));
    }
    let mut v = Vec::new();
    if crate::binary::flatten_iolist(t, &mut v).is_ok() && (!unicode || v.is_ascii()) {
        return Ok(Cow::Owned(v));
    }
    if !unicode {
        return Err(Exc::badarg());
    }
    let mut out = Vec::new();
    chardata_utf8(t, &mut out)?;
    Ok(Cow::Owned(out))
}

pub(crate) fn chardata_utf8(t: Eterm, out: &mut Vec<u8>) -> Result<(), Exc> {
    crate::bif_ext::chardata_to_utf8(t, out)
}

/// The compiled pattern of `re` (a compiled pattern or pattern text) with extra compile
/// options from `opts` (`run`/`replace`/`split` accept compile options too). Compiling it may take
/// several turns, as in `re:compile`. The inner error is that of pattern text.
fn pattern(p: &mut Process, re: Eterm, ro: &RunOpts) -> Result<Result<Arc<Compiled>, CompileError>, Exc> {
    let extra = ro.flags;
    // `^` and `$` may match elsewhere than they do in the compiled pattern.
    let own_flags = |own: Flags| Flags { anchored: own.anchored || extra.anchored, notbol: extra.notbol, noteol: extra.noteol, ..own };
    let run = match crate::bif::take_trap::<CompileRun>(p, BIF_RE_COMPILE) {
        Some(run) => Err(*run),
        None => match from_mp(re) {
            Some(Given::Compiled(c)) => {
                let flags = own_flags(c.flags);
                if flags == c.flags { Ok(c) } else { find_or_compile(&c.src, flags) }
            }
            Some(Given::Source(src, flags)) => find_or_compile(&src, own_flags(flags)),
            None => find_or_compile(&text_bytes(re, extra.unicode)?, extra),
        },
    };
    let c = match run {
        Ok(c) => c,
        Err(run) => match run.resume(p)? {
            Ok(c) => c,
            Err(_) if from_mp(re).is_some() => return Err(Exc::badarg()),
            Err(e) => return Ok(Err(e)),
        },
    };
    // A precompiled pattern's mode cannot be switched to Unicode at run time, nor can its newline
    // convention and \R meaning be changed.
    if extra.unicode && !c.flags.unicode
        || ro.newline.is_some_and(|nl| nl != c.flags.newline)
        || ro.bsr_anycrlf.is_some_and(|b| b != c.flags.bsr_anycrlf)
    {
        return Err(Exc::badarg());
    }
    Ok(Ok(c))
}

fn find_or_compile(src: &[u8], flags: Flags) -> Result<Arc<Compiled>, CompileRun> {
    cached_pattern(src, flags).ok_or_else(|| CompileRun { src: src.to_vec(), flags, phase: CompilePhase::Begin })
}

// ------------------------------------------------------------------------------------------
// re:compile/1,2
// ------------------------------------------------------------------------------------------

const EXPORT_HEADER: &[u8; 8] = b"re-PCRE2";
const PCRE2_EXPORT_VERSION: u8 = 1;
/// Encoding version of beamrt's own encoded section (OTP falls back to the source for any
/// version it does not know, and so does beamrt).
const BEAMRT_EXPORT_VERSION: u8 = 0xBE;
/// Encoded section: magic (big-endian), major (big-endian), minor (little-endian), a
/// reserved byte, then the pattern source. The layout of the first 8 bytes follows the
/// PCRE2 serialization header, so tools that patch those fields work on both.
const ENC_MAGIC: u32 = 0x4245_5245; // "BERE"
const ENC_MAJOR: u16 = 1;
const ENC_MINOR: u16 = 0;

fn encode_section(src: &[u8]) -> Vec<u8> {
    let mut v = Vec::with_capacity(9 + src.len());
    v.extend_from_slice(&ENC_MAGIC.to_be_bytes());
    v.extend_from_slice(&ENC_MAJOR.to_be_bytes());
    v.extend_from_slice(&ENC_MINOR.to_le_bytes());
    v.push(0);
    v.extend_from_slice(src);
    v
}

/// The source in a section [`encode_section`] wrote with this build's versions.
fn decode_section(enc: &[u8]) -> Option<&[u8]> {
    let mut want = Vec::with_capacity(9);
    want.extend_from_slice(&ENC_MAGIC.to_be_bytes());
    want.extend_from_slice(&ENC_MAJOR.to_be_bytes());
    want.extend_from_slice(&ENC_MINOR.to_le_bytes());
    want.push(0);
    enc.strip_prefix(want.as_slice())
}

/// `cause` of a failed `re` BIF call's `error_info` (`erl_stdlib_errors` explains bad
/// options only when told `badopt`, as ERTS does).
pub fn error_cause(name: &str, argv: &[Eterm]) -> Option<&'static str> {
    let bad = match (name, argv) {
        ("compile", [_, opts]) => compile_flags(*opts).is_err(),
        ("run", [_, _, opts]) => parse_run_opts(*opts, false).is_err(),
        _ => false,
    };
    bad.then_some("badopt")
}

fn compile_flags(opts: Eterm) -> Result<(Flags, bool), Exc> {
    let mut flags = Flags::default();
    let mut export = false;
    if opts.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    for option in opts.list_iter() {
        if option == a("export") {
            export = true;
        } else if !flags.apply(option)? {
            return Err(Exc::badarg());
        }
    }
    Ok((flags, export))
}

fn export_pattern(p: &mut Process, src: &[u8], opts: Eterm, flags: Flags) -> Eterm {
    // The encoded section is beamrt's own (an encoding version OTP does not know, so OTP
    // compiles the source fallback); beamrt uses it when the versions match.
    let enc = encode_section(src);
    let mut header = [0; 14];
    header[..8].copy_from_slice(EXPORT_HEADER);
    header[8..12].copy_from_slice(&crate::bif_apps::crc32_update(0, &enc).to_be_bytes());
    header[12] = BEAMRT_EXPORT_VERSION;
    header[13] = u8::from(flags.unicode);
    let header = heap::make_binary(p, &header);
    let source = heap::make_binary(p, src);
    let encoded = heap::make_binary_from_vec(p, enc);
    heap::make_tuple(
        p,
        &[a("re_exported_pattern"), header, source, opts, encoded],
    )
}

/// Imports OTP's portable regex representation through its source fallback.
pub fn import(p: &mut Process, x: &[Eterm]) -> BifResult {
    let state = match crate::bif::take_trap::<CompileRun>(p, BIF_RE_COMPILE) {
        Some(state) => *state,
        None => {
            let (src, flags) = imported_source(x)?;
            CompileRun { src, flags, phase: CompilePhase::Begin }
        }
    };
    let compiled = state.resume(p)?.map_err(|_| Exc::badarg())?;
    make_mp(p, compiled)
}

fn imported_source(x: &[Eterm]) -> Result<(Vec<u8>, Flags), Exc> {
    if !x[0].is_tuple() {
        return Err(Exc::badarg());
    }
    let [tag, header, source, opts, encoded] = x[0].tuple_elems() else {
        return Err(Exc::badarg());
    };
    // No pattern that compiles has a longer source: it is not worth a copy.
    let too_long = |bytes: usize| bytes > pcre::MAX_SOURCE;
    if *tag != a("re_exported_pattern")
        || !header.is_binary()
        || !source.is_binary()
        || too_long(crate::binary::byte_size(*source) as usize)
    {
        return Err(Exc::badarg());
    }
    let header = crate::binary::borrow_or_pack(*header);
    if header.len() < 14 || !header.starts_with(EXPORT_HEADER) {
        return Err(Exc::badarg());
    }
    let (flags, _) = compile_flags(*opts)?;
    if header[12] == PCRE2_EXPORT_VERSION || header[12] == BEAMRT_EXPORT_VERSION {
        if !encoded.is_binary() {
            return Err(Exc::badarg());
        }
        let encoded = crate::binary::borrow_or_pack(*encoded);
        let checksum = u32::from_be_bytes([header[8], header[9], header[10], header[11]]);
        let mut crc = 0;
        for part in encoded.chunks(1 << 16) {
            if !crate::scope::pass_bytes(part.len()) {
                return Err(Exc::badarg());
            }
            crc = crate::bif_apps::crc32_update(crc, part);
        }
        if crc != checksum {
            return Err(Exc::badarg());
        }
        if header[12] == BEAMRT_EXPORT_VERSION {
            if let Some(src) = decode_section(&encoded) {
                if too_long(src.len()) {
                    return Err(Exc::badarg());
                }
                return Ok((src.to_vec(), flags));
            }
        }
    }
    Ok((text_bytes(*source, flags.unicode)?.into_owned(), flags))
}

enum CompilePhase {
    Read(crate::bif_ext::Chardata),
    /// All of the source has been read.
    Begin,
    Compile(Compiling),
}

struct CompileRun {
    src: Vec<u8>,
    flags: Flags,
    phase: CompilePhase,
}

impl CompileRun {
    fn resume(mut self, p: &mut Process) -> Result<Result<Arc<Compiled>, CompileError>, Exc> {
        loop {
            match &mut self.phase {
                CompilePhase::Read(input) => {
                    let mut steps = 0;
                    while !input.copy_text_step(&mut self.src)? {
                        if self.src.len() > pcre::MAX_SOURCE {
                            return Ok(Err((pcre::TOO_LARGE.to_string(), pcre::MAX_SOURCE)));
                        }
                        if crate::bif::budget_chunk(p, &mut steps) {
                            return Err(crate::bif::set_trap(p, BIF_RE_COMPILE, self));
                        }
                    }
                    if let Some(compiled) = cached_pattern(&self.src, self.flags) {
                        return Ok(Ok(compiled));
                    }
                    self.phase = CompilePhase::Begin;
                }
                CompilePhase::Begin => {
                    crate::bif::charge(p, (self.src.len() / ELEMS_PER_RED) as i64);
                    match begin(&self.src, self.flags) {
                        Ok(compiling) => self.phase = CompilePhase::Compile(compiling),
                        Err(e) => return Ok(Err(e)),
                    }
                }
                CompilePhase::Compile(compiling) => {
                    let had = steps_left(p);
                    let mut left = had;
                    let made = compiling.go_on(&mut left);
                    charge_steps(p, had, left);
                    match made {
                        Some(Ok((engine, pattern))) => {
                            let made = Compiled::new(&self.src, self.flags, engine, pattern);
                            return Ok(Ok(keep_pattern(&self.src, self.flags, made)));
                        }
                        Some(Err(e)) => return Ok(Err((e.msg, e.offset))),
                        None => {}
                    }
                }
            }
            if p.ctx.reds_left <= 0 {
                return Err(crate::bif::set_trap(p, BIF_RE_COMPILE, self));
            }
        }
    }
}

pub fn compile(p: &mut Process, x: &[Eterm]) -> BifResult {
    let opts = x.get(1).copied().unwrap_or(Eterm::NIL);
    let (flags, export) = compile_flags(opts)?;
    let state = if let Some(state) = crate::bif::take_trap::<CompileRun>(p, BIF_RE_COMPILE) {
        *state
    } else {
        CompileRun {
            src: Vec::new(),
            flags,
            phase: CompilePhase::Read(crate::bif_ext::Chardata::text(x[0], flags.unicode)?),
        }
    };
    match state.resume(p)? {
        Ok(c) => {
            let mp = if export {
                export_pattern(p, &c.src, opts, flags)
            } else {
                make_mp(p, c)?
            };
            Ok(heap::make_tuple(p, &[a("ok"), mp]))
        }
        Err((msg, offset)) => {
            let m = heap::make_charlist(p, &msg);
            let err = heap::make_tuple(p, &[m, Eterm::small(offset as i64)]);
            Ok(heap::make_tuple(p, &[a("error"), err]))
        }
    }
}

pub fn inspect(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[1] != a("namelist") {
        return Err(Exc::badarg());
    }
    let run = match crate::bif::take_trap::<CompileRun>(p, BIF_RE_COMPILE) {
        Some(run) => Err(*run),
        None => match from_mp(x[0]).ok_or_else(Exc::badarg)? {
            Given::Compiled(compiled) => Ok(compiled),
            Given::Source(src, flags) => find_or_compile(&src, flags),
        },
    };
    let compiled = match run {
        Ok(compiled) => compiled,
        Err(run) => run.resume(p)?.map_err(|_| Exc::badarg())?,
    };
    let distinct: Vec<Vec<u8>> = compiled.distinct_names().map(<[u8]>::to_vec).collect();
    let names: Vec<_> = distinct
        .iter()
        .map(|name| heap::make_binary(p, name))
        .collect();
    let list = heap::make_list(p, &names);
    Ok(heap::make_tuple(p, &[x[1], list]))
}

// ------------------------------------------------------------------------------------------
// re:run/2,3
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum CapType {
    Index,
    List,
    Binary,
}

enum CapSpec {
    All,
    AllButFirst,
    First,
    None,
    AllNames,
    List(Vec<Asks>),
}

/// What an item of a `{capture, [...]}` names a group by.
enum Asks {
    Number(usize),
    /// Text, which [`groups_of`] looks up in the pattern.
    Name(Eterm),
}

struct RunOpts {
    flags: Flags,
    global: bool,
    offset: usize,
    notempty: bool,
    notempty_atstart: bool,
    spec: CapSpec,
    ty: CapType,
    /// `{newline, NL}` / `bsr_*` given to run: must match the compiled pattern.
    newline: Option<pcre::Newline>,
    bsr_anycrlf: Option<bool>,
    /// `report_errors`: a compile error is returned as `{error, {compile, Err}}`.
    report_errors: bool,
}

fn parse_run_opts(opts: Eterm, allow_replace: bool) -> Result<(RunOpts, Vec<Eterm>), Exc> {
    let mut r = RunOpts {
        flags: Flags::default(),
        global: false,
        offset: 0,
        notempty: false,
        notempty_atstart: false,
        spec: CapSpec::All,
        ty: CapType::Index,
        newline: None,
        bsr_anycrlf: None,
        report_errors: false,
    };
    let mut rest = Vec::new();
    let mut capture = None;
    if opts.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    for o in opts.list_iter() {
        if r.flags.apply(o)? {
            if o.is_tuple() {
                r.newline = Some(r.flags.newline);
            } else if matches!(atom_name(o), "bsr_anycrlf" | "bsr_unicode") {
                r.bsr_anycrlf = Some(r.flags.bsr_anycrlf);
            }
            continue;
        }
        if o.is_atom() {
            match atom_name(o) {
                "global" => r.global = true,
                "notempty" => r.notempty = true,
                "notempty_atstart" => r.notempty_atstart = true,
                "notbol" => r.flags.notbol = true,
                "noteol" => r.flags.noteol = true,
                "report_errors" => r.report_errors = true,
                _ => return Err(Exc::badarg()),
            }
            continue;
        }
        if !o.is_tuple() {
            return Err(Exc::badarg());
        }
        let e = o.tuple_elems();
        match (e.len(), e[0]) {
            (2, k) if k == a("offset") => {
                r.offset = e[1]
                    .as_small()
                    .filter(|n| *n >= 0)
                    .ok_or_else(Exc::badarg)? as usize
            }
            (2 | 3, k) if k == a("capture") => {
                // The last one counts, and is looked at alone, as in OTP: each can name the same long list.
                capture = Some(e);
            }
            (2, k) if k == a("match_limit") || k == a("match_limit_recursion") => {}
            (2, k) if allow_replace && (k == a("return") || k == a("parts")) => rest.push(o),
            _ => return Err(Exc::badarg()),
        }
    }
    if !allow_replace && !rest.is_empty() {
        return Err(Exc::badarg());
    }
    if let Some(e) = capture {
        r.spec = cap_spec(e[1])?;
        r.ty = match e.get(2).map(|&ty| atom_name(ty)) {
            None | Some("index") => CapType::Index,
            Some("list") => CapType::List,
            Some("binary") => CapType::Binary,
            _ => return Err(Exc::badarg()),
        };
    }
    Ok((r, rest))
}

fn cap_spec(t: Eterm) -> Result<CapSpec, Exc> {
    if t.is_atom() {
        return Ok(match atom_name(t) {
            "all" => CapSpec::All,
            "all_but_first" => CapSpec::AllButFirst,
            "first" => CapSpec::First,
            "none" => CapSpec::None,
            "all_names" => CapSpec::AllNames,
            _ => return Err(Exc::badarg()),
        });
    }
    if t.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    let item = |x: Eterm| match x.as_small() {
        Some(n) => usize::try_from(n).map(Asks::Number).map_err(|_| Exc::badarg()),
        None => Ok(Asks::Name(x)),
    };
    Ok(CapSpec::List(t.list_iter().map(item).collect::<Result<_, _>>()?))
}

/// The groups that are told.
enum Chosen {
    /// These, but for those after the last that is set, as OTP does with `all` and `all_but_first`.
    From(usize),
    /// For each item the candidate group numbers (several for a name shared by groups under
    /// `dupnames`: the first one that is set is reported, as PCRE does; empty = never set).
    List(Vec<Vec<usize>>),
    None,
}

impl Chosen {
    fn want(&self, c: &Compiled) -> Want {
        match self {
            // Where the match begins has to be known.
            Self::None if c.flags.firstline => Want::Whole,
            Self::None => Want::Whether,
            Self::List(groups) if groups.iter().flatten().all(|&group| group == 0) => Want::Whole,
            _ => Want::Groups,
        }
    }
}

fn groups_of(spec: &CapSpec, c: &Compiled) -> Result<Chosen, Exc> {
    let v = match spec {
        CapSpec::All => return Ok(Chosen::From(0)),
        CapSpec::AllButFirst => return Ok(Chosen::From(1)),
        CapSpec::First => return Ok(Chosen::List(vec![vec![0]])),
        // Without named groups `all_names` captures nothing.
        CapSpec::None => return Ok(Chosen::None),
        CapSpec::AllNames if c.names.is_empty() => return Ok(Chosen::None),
        CapSpec::AllNames => {
            let names = c.names.chunk_by(|a, b| a.0 == b.0);
            return Ok(Chosen::List(names.map(|same| same.iter().map(|&(_, i)| i).collect()).collect()));
        }
        CapSpec::List(v) => v,
    };
    let mut groups = Vec::with_capacity(v.len());
    let mut total = 0;
    for item in v {
        let candidates = match item {
            Asks::Number(i) if *i <= c.groups => vec![*i],
            Asks::Number(_) => Vec::new(),
            Asks::Name(name) => {
                let same = if name.is_atom() {
                    c.groups_named(atom_name(*name).as_bytes())
                } else if let Some(name) = name.is_binary().then(|| crate::binary::as_bytes(*name)).flatten() {
                    // (Not checked to be UTF-8, which would take long for one that is there many times.)
                    c.groups_named(name)
                } else {
                    // What is no text names none.
                    c.groups_named(&text_bytes(*name, true).unwrap_or_default())
                };
                // The groups of one name may be asked for as often as there is room for the names.
                total += same.len();
                if total > scope::WIDE && !scope::has_room(total * size_of::<usize>()) {
                    return Err(Exc::system_limit());
                }
                same.iter().map(|&(_, i)| i).collect()
            }
        };
        groups.push(candidates);
    }
    Ok(Chosen::List(groups))
}

fn next_char(s: &[u8], i: usize, unicode: bool) -> usize {
    let mut j = i + 1;
    if unicode {
        while j < s.len() && (s[j] & 0xC0) == 0x80 {
            j += 1;
        }
    }
    j
}

/// What is searched.
struct Subject {
    /// The text, unless it is that of the binary that was given: then that is there in every turn.
    own: Option<Vec<u8>>,
    /// What comes before this is UTF-8, if it has to be.
    checked: usize,
}

impl Subject {
    fn new(t: Eterm, unicode: bool) -> Result<Self, Exc> {
        if t.is_binary() && crate::binary::as_bytes(t).is_some() {
            return Ok(Self { own: None, checked: if unicode { 0 } else { usize::MAX } });
        }
        Ok(Self { own: Some(text_bytes(t, unicode)?.into_owned()), checked: usize::MAX })
    }

    fn bytes(&self, t: Eterm) -> &[u8] {
        match &self.own {
            Some(own) => own,
            None => crate::binary::as_bytes(t).expect("as in the first turn"),
        }
    }

    /// Like PCRE's UTF check in OTP, invalid UTF-8 is a badarg. False when it takes another turn.
    fn check(&mut self, p: &mut Process, t: Eterm) -> Result<bool, Exc> {
        const PART: usize = 1 << 16;
        while self.checked != usize::MAX {
            let rest = &self.bytes(t)[self.checked..];
            let part = &rest[..rest.len().min(PART)];
            let good = match std::str::from_utf8(part) {
                Ok(_) => part.len(),
                // A character that goes on after the part.
                Err(e) if e.error_len().is_none() && part.len() < rest.len() => e.valid_up_to(),
                Err(_) => return Err(Exc::badarg()),
            };
            crate::bif::charge(p, (good / 1024) as i64);
            self.checked = if good == rest.len() { usize::MAX } else { self.checked + good };
            if p.ctx.reds_left <= 0 && self.checked != usize::MAX {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Which matches are looked for.
#[derive(Clone, Copy)]
struct Asked {
    offset: usize,
    notempty: bool,
    notempty_atstart: bool,
    want: Want,
    /// So many at most.
    most: usize,
    /// None that is empty where the subject begins or ends.
    splits: bool,
}

impl Asked {
    fn new(ro: &RunOpts, want: Want) -> Self {
        let most = if ro.global { usize::MAX } else { 1 };
        Self { offset: ro.offset, notempty: ro.notempty, notempty_atstart: ro.notempty_atstart, want, most, splits: false }
    }
}

/// Looks for one match after the other, PCRE-style around empty matches.
struct Finder {
    compiled: Arc<Compiled>,
    subject: Subject,
    asked: Asked,
    pos: usize,
    /// The match before was empty and at `pos`: the next is a longer one there, or begins further on.
    after_empty: bool,
    search: Option<Search>,
    /// See [`Engine::go_on`].
    within: usize,
    /// The match that was found last.
    groups: Groups,
    /// The groups of all of them, one after the other, and how many of each.
    found: Groups,
    width: usize,
    count: usize,
    done: bool,
    gave_up: bool,
}

impl Finder {
    fn new(compiled: Arc<Compiled>, t: Eterm, asked: Asked) -> Result<Self, Exc> {
        let subject = Subject::new(t, compiled.flags.unicode)?;
        if asked.offset > subject.bytes(t).len() {
            return Err(Exc::badarg());
        }
        Ok(Self::over(compiled, subject, asked))
    }

    fn over(compiled: Arc<Compiled>, subject: Subject, asked: Asked) -> Self {
        Self {
            compiled,
            subject,
            pos: asked.offset,
            asked,
            after_empty: false,
            search: None,
            within: 0,
            groups: Groups::new(),
            found: Groups::new(),
            width: 1,
            count: 0,
            done: false,
            gave_up: false,
        }
    }

    fn found(&self, i: usize) -> &[(usize, usize)] {
        &self.found[i * self.width..][..self.width]
    }

    /// Goes on until all matches are found, or the process is out of reductions: false then.
    fn go_on(&mut self, p: &mut Process, t: Eterm) -> Result<bool, Exc> {
        if !self.subject.check(p, t)? {
            return Ok(false);
        }
        let had = steps_left(p);
        let mut left = had;
        while !self.done && left > 0 {
            self.step(t, &mut left);
        }
        charge_steps(p, had, left);
        Ok(self.done)
    }

    /// Looks for the next match for `steps`, which it counts down.
    fn step(&mut self, t: Eterm, steps: &mut usize) {
        let c = &*self.compiled;
        let bytes = self.subject.bytes(t);
        let text = Text::new(bytes, c.flags.unicode, c.newline);
        let retry = self.after_empty;
        let mut search = self.search.take().unwrap_or_else(|| {
            let rules = Rules {
                anchored: retry || c.flags.anchored,
                nonempty: retry || self.asked.notempty_atstart,
                never_empty: self.asked.notempty,
            };
            c.engine.search(text, self.pos, rules, self.asked.want)
        });
        let Some(found) = c.engine.go_on(&mut search, text, &mut self.within, &mut self.groups, steps) else {
            self.search = Some(search);
            return;
        };
        let more = c.engine.done(search);
        if more > 0 {
            scope::current().patterns.weight.fetch_add(more, Ordering::Relaxed);
        }
        *steps = steps.saturating_sub(4 + self.groups.len() / 4);
        // PCRE2_FIRSTLINE: the match must start at or before the first newline at or after the
        // start offset.
        let in_line = |begin: usize| !c.flags.firstline || !bytes[self.pos..begin].contains(&b'\n');
        match found {
            Ok(true) if self.asked.want == Want::Whether => {
                self.count += 1;
                self.done = true;
            }
            Ok(true) if in_line(self.groups[0].0) => {
                let (begin, end) = self.groups[0];
                self.after_empty = begin == end;
                self.pos = end;
                if !(self.asked.splits && begin == end && (begin == 0 || begin == bytes.len())) {
                    self.width = self.groups.len();
                    self.found.extend_from_slice(&self.groups);
                    self.count += 1;
                    self.done = self.count == self.asked.most;
                }
            }
            Ok(false) if retry && self.pos < bytes.len() => {
                // Not into the midst of a newline.
                let pairs = matches!(c.newline, pcre::Newline::CrLf | pcre::Newline::AnyCrLf | pcre::Newline::Any);
                let pair = pairs && bytes[self.pos..].starts_with(b"\r\n");
                self.pos = if pair { self.pos + 2 } else { next_char(bytes, self.pos, c.flags.unicode) };
                self.after_empty = false;
            }
            Ok(_) => self.done = true,
            Err(Limit) => (self.done, self.gave_up) = (true, true),
        }
    }
}

/// Captured bytes `subj[s..e]` as a binary: a sub-binary of `whole` when the subject was a
/// binary and the part is not small (OTP returns sub-binaries; the GC may still copy tiny
/// ones to heap binaries, so those are copied here).
fn capture_binary(p: &mut Process, whole: Eterm, subj: &[u8], s: usize, e: usize) -> Eterm {
    const ONHEAP_LIMIT: usize = 64;
    if e - s > ONHEAP_LIMIT
        && whole.is_binary()
        && crate::binary::byte_size(whole) as usize == subj.len()
    {
        let (orig, off) = crate::binary::unwrap_root(whole);
        return heap::make_sub_binary(p, orig, off + s as u64 * 8, (e - s) as u64 * 8);
    }
    if e - s > scope::WIDE_BYTES && !scope::has_room(e - s) {
        return Eterm::NIL;
    }
    heap::make_binary(p, &subj[s..e])
}

fn capture_term(p: &mut Process, whole: Eterm, subj: &[u8], found: &[(usize, usize)], groups: &Chosen, ty: CapType, unicode: bool) -> Eterm {
    let term = |p: &mut Process, span: (usize, usize)| {
        let part = if span == UNSET { (0, 0) } else { span };
        match ty {
            CapType::Index if span == UNSET => heap::make_tuple(p, &[Eterm::small(-1), Eterm::small(0)]),
            CapType::Index => heap::make_tuple(p, &[Eterm::small(part.0 as i64), Eterm::small((part.1 - part.0) as i64)]),
            CapType::Binary => capture_binary(p, whole, subj, part.0, part.1),
            CapType::List => list_of(p, &subj[part.0..part.1], unicode),
        }
    };
    let mut list = Eterm::NIL;
    match groups {
        Chosen::None => {}
        Chosen::From(first) => {
            let last = found.iter().rposition(|&span| span != UNSET).unwrap_or(0);
            if !scope::pass_wide(last) {
                return list;
            }
            for &span in found[*first..].iter().take(last + 1 - first.min(&(last + 1))).rev() {
                let item = term(p, span);
                list = heap::make_cons(p, item, list);
            }
        }
        Chosen::List(groups) => {
            if !scope::pass_wide(groups.len()) {
                return list;
            }
            for groups in groups.rchunks(scope::WIDE) {
                // The same can be asked for many times.
                if !list.is_nil() && scope::current().is_ending() {
                    break;
                }
                for same in groups.iter().rev() {
                    let span = same.iter().map(|&group| found[group]).find(|&span| span != UNSET);
                    let item = term(p, span.unwrap_or(UNSET));
                    list = heap::make_cons(p, item, list);
                }
            }
        }
    }
    list
}

fn list_of(p: &mut Process, b: &[u8], unicode: bool) -> Eterm {
    let text = if unicode { std::str::from_utf8(b).ok() } else { None };
    let len = text.map_or(b.len(), |text| text.chars().count());
    if len > scope::WIDE && 2 * len > p.free_words() && !scope::has_room(16 * len) {
        return Eterm::NIL;
    }
    match text {
        Some(text) => heap::make_small_list(p, len, text.chars().map(|c| c as i64)),
        None => heap::make_bytelist(p, b),
    }
}

/// What becomes of the matches: a list made from its end on, some items in a turn.
struct Items {
    list: Eterm,
    left: usize,
}

impl Items {
    /// Goes on with `item`, which has the number of the item; false when it takes another turn.
    fn go_on(&mut self, p: &mut Process, mut item: impl FnMut(&mut Process, usize) -> Eterm) -> bool {
        while self.left > 0 && !scope::current().is_ending() {
            if p.ctx.reds_left <= 0 {
                return false;
            }
            crate::bif::charge(p, 1);
            // As many as a reduction is for.
            for _ in 0..self.left.min(4) {
                self.left -= 1;
                let own = item(p, self.left);
                self.list = heap::make_cons(p, own, self.list);
            }
        }
        true
    }
}

struct RunState {
    finder: Finder,
    groups: Chosen,
    global: bool,
    ty: CapType,
    report_errors: bool,
    items: Option<Items>,
}

impl RunState {
    fn resume(mut self, p: &mut Process, whole: Eterm) -> BifResult {
        if !self.finder.done && !self.finder.go_on(p, whole)? {
            return Err(crate::bif::set_trap(p, BIF_RE_RUN, self));
        }
        let finder = &self.finder;
        if finder.count == 0 {
            if finder.gave_up && self.report_errors {
                return Ok(heap::make_tuple(p, &[a("error"), a("match_limit")]));
            }
            return Ok(a("nomatch"));
        }
        if matches!(self.groups, Chosen::None) {
            return Ok(a("match"));
        }
        let (bytes, unicode) = (finder.subject.bytes(whole), finder.compiled.flags.unicode);
        let term = |p: &mut Process, i| capture_term(p, whole, bytes, finder.found(i), &self.groups, self.ty, unicode);
        let told = if self.global {
            let items = self.items.get_or_insert(Items { list: Eterm::NIL, left: finder.count });
            if !items.go_on(p, term) {
                return Err(crate::bif::set_trap(p, BIF_RE_RUN, self));
            }
            items.list
        } else {
            term(p, 0)
        };
        Ok(heap::make_tuple(p, &[a("match"), told]))
    }
}

pub fn run(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(state) = crate::bif::take_trap::<RunState>(p, BIF_RE_RUN) {
        return state.resume(p, x[0]);
    }
    let opts = x.get(2).copied().unwrap_or(Eterm::NIL);
    let (ro, _) = parse_run_opts(opts, false)?;
    let c = match pattern(p, x[1], &ro)? {
        Ok(c) => c,
        Err(_) if !ro.report_errors => return Err(Exc::badarg()),
        Err((msg, offset)) => {
            let m = heap::make_charlist(p, &msg);
            let e = heap::make_tuple(p, &[m, Eterm::small(offset as i64)]);
            let e = heap::make_tuple(p, &[a("compile"), e]);
            return Ok(heap::make_tuple(p, &[a("error"), e]));
        }
    };
    let groups = groups_of(&ro.spec, &c)?;
    crate::bif::charge(p, 10);
    let asked = Asked::new(&ro, groups.want(&c));
    RunState {
        finder: Finder::new(c, x[0], asked)?,
        groups,
        global: ro.global,
        ty: ro.ty,
        report_errors: ro.report_errors,
        items: None,
    }
    .resume(p, x[0])
}

pub fn internal_run(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[3] != Eterm::TRUE && x[3] != Eterm::FALSE {
        return Err(Exc::badarg());
    }
    // OTP's FirstCall flag lets PCRE skip repeated UTF-8 validation. The Rust
    // matcher validates its input regardless.
    run(p, &x[..3])
}

// ------------------------------------------------------------------------------------------
// re:replace/3,4 and re:split/2,3
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq)]
enum Ret {
    Iodata,
    List,
    Binary,
}

fn ret_of(rest: &[Eterm]) -> Result<Ret, Exc> {
    let mut r = Ret::Iodata;
    for o in rest {
        let e = o.tuple_elems();
        if e[0] == a("return") {
            r = match atom_name(e[1]) {
                "iodata" => Ret::Iodata,
                "list" => Ret::List,
                "binary" => Ret::Binary,
                _ => return Err(Exc::badarg()),
            };
        }
    }
    Ok(r)
}

/// Replacement template: `&` = whole match, `\N` / `\gN` / `\g{N}` = group N, `\\` and
/// `\&` = literal characters.
enum Piece {
    Lit(Vec<u8>),
    Group(usize),
}

fn parse_template(r: &[u8]) -> Vec<Piece> {
    let mut out: Vec<Piece> = Vec::new();
    let mut lit = Vec::new();
    let mut i = 0;
    let digits = |s: &[u8], i: usize| {
        let n = s[i..].iter().take_while(|c| c.is_ascii_digit()).count();
        (
            n,
            std::str::from_utf8(&s[i..i + n])
                .ok()
                .and_then(|d| d.parse().ok()),
        )
    };
    while i < r.len() {
        match r[i] {
            b'&' => {
                out.push(Piece::Lit(std::mem::take(&mut lit)));
                out.push(Piece::Group(0));
                i += 1;
            }
            b'\\' if i + 1 < r.len() => {
                let n = r[i + 1];
                if n.is_ascii_digit() {
                    let (len, g) = digits(r, i + 1);
                    out.push(Piece::Lit(std::mem::take(&mut lit)));
                    out.push(Piece::Group(g.unwrap_or(usize::MAX)));
                    i += 1 + len;
                } else if n == b'g' && i + 2 < r.len() && r[i + 2] == b'{' {
                    let (len, g) = digits(r, i + 3);
                    if g.is_some() && r.get(i + 3 + len) == Some(&b'}') {
                        out.push(Piece::Lit(std::mem::take(&mut lit)));
                        out.push(Piece::Group(g.unwrap_or(usize::MAX)));
                        i += 4 + len;
                    } else {
                        lit.push(b'g');
                        i += 2;
                    }
                } else if n == b'g' && i + 2 < r.len() && r[i + 2].is_ascii_digit() {
                    let (len, g) = digits(r, i + 2);
                    out.push(Piece::Lit(std::mem::take(&mut lit)));
                    out.push(Piece::Group(g.unwrap_or(usize::MAX)));
                    i += 2 + len;
                } else {
                    lit.push(n);
                    i += 2;
                }
            }
            c => {
                lit.push(c);
                i += 1;
            }
        }
    }
    out.push(Piece::Lit(lit));
    out
}

struct ReplaceState {
    finder: Finder,
    template: Vec<Piece>,
    ret: Ret,
    out: Vec<u8>,
    /// Matches that were replaced, and where the last of them ends.
    replaced: usize,
    last: usize,
}

/// Makes `out` large enough for `more` bytes at once; whether the scope has room for that.
pub(crate) fn grow(out: &mut Vec<u8>, more: usize) -> bool {
    let growth = crate::binary::growth(out, more);
    if growth > scope::WIDE_BYTES && !scope::has_room(growth) {
        return false;
    }
    out.reserve(more);
    true
}

impl ReplaceState {
    fn resume(mut self, p: &mut Process, whole: Eterm) -> BifResult {
        if !self.finder.done && !self.finder.go_on(p, whole)? {
            return Err(crate::bif::set_trap(p, BIF_RE_REPLACE, self));
        }
        let finder = &self.finder;
        let subj = finder.subject.bytes(whole);
        while self.replaced < finder.count {
            if p.ctx.reds_left <= 0 {
                return Err(crate::bif::set_trap(p, BIF_RE_REPLACE, self));
            }
            let found = finder.found(self.replaced);
            let (begin, end) = found[0];
            let group = |group: usize| match found.get(group) {
                Some(&(from, to)) if (from, to) != UNSET => &subj[from..to],
                _ => &[],
            };
            let bytes = |piece: &Piece| match piece {
                Piece::Lit(own) => own.len(),
                Piece::Group(own) => group(*own).len(),
            };
            // A template repeats what it names as often as it likes, for every match.
            let added = self.template.iter().map(bytes).fold(begin - self.last, usize::saturating_add);
            if !scope::pass_wide(self.template.len()) || !grow(&mut self.out, added) {
                return Err(Exc::system_limit());
            }
            crate::bif::charge(p, 1 + (added / 1024 + self.template.len() / ELEMS_PER_RED) as i64);
            self.out.extend_from_slice(&subj[self.last..begin]);
            for piece in &self.template {
                match piece {
                    Piece::Lit(own) => self.out.extend_from_slice(own),
                    Piece::Group(own) => self.out.extend_from_slice(group(*own)),
                }
            }
            self.last = end;
            self.replaced += 1;
        }
        let rest = &subj[self.last..];
        if !grow(&mut self.out, rest.len()) {
            return Err(Exc::system_limit());
        }
        self.out.extend_from_slice(rest);
        if self.ret == Ret::List {
            return Ok(list_of(p, &self.out, finder.compiled.flags.unicode));
        }
        Ok(heap::make_binary_from_vec(p, self.out))
    }
}

pub fn replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(state) = crate::bif::take_trap::<ReplaceState>(p, BIF_RE_REPLACE) {
        return state.resume(p, x[0]);
    }
    let opts = x.get(3).copied().unwrap_or(Eterm::NIL);
    let (ro, rest) = parse_run_opts(opts, true)?;
    if !matches!(ro.spec, CapSpec::All) {
        return Err(Exc::badarg());
    }
    let ret = ret_of(&rest)?;
    let c = pattern(p, x[1], &ro)?.map_err(|_| Exc::badarg())?;
    let template = parse_template(&text_bytes(x[2], c.flags.unicode)?);
    crate::bif::charge(p, 10);
    let whole = template.iter().all(|piece| matches!(piece, Piece::Lit(_) | Piece::Group(0)));
    let asked = Asked::new(&ro, if whole { Want::Whole } else { Want::Groups });
    let finder = Finder::new(c, x[0], asked)?;
    let len = finder.subject.bytes(x[0]).len();
    if !crate::scope::has_room(len) {
        return Err(Exc::system_limit());
    }
    let out = Vec::with_capacity(len);
    ReplaceState { finder, template, ret, out, replaced: 0, last: 0 }.resume(p, x[0])
}

struct SplitState {
    finder: Finder,
    ret: Ret,
    /// Leaves out what is empty at the end.
    trim: bool,
    items: Option<Items>,
}

impl SplitState {
    fn resume(mut self, p: &mut Process, whole: Eterm) -> BifResult {
        if !self.finder.done && !self.finder.go_on(p, whole)? {
            return Err(crate::bif::set_trap(p, BIF_RE_SPLIT, self));
        }
        let finder = &self.finder;
        let subj = finder.subject.bytes(whole);
        // What is between two matches, before the first and after the last.
        let piece = |i: usize| {
            let from = if i == 0 { 0 } else { finder.found(i - 1)[0].1 };
            (from, if i == finder.count { subj.len() } else { finder.found(i)[0].0 })
        };
        let (ret, unicode) = (self.ret, finder.compiled.flags.unicode);
        let items = self.items.get_or_insert(Items { list: Eterm::NIL, left: finder.count + 1 });
        while self.trim && items.left > 0 && piece(items.left - 1).0 == piece(items.left - 1).1 {
            items.left -= 1;
        }
        self.trim = false;
        let split = items.go_on(p, |p, i| {
            let (from, to) = piece(i);
            match ret {
                Ret::List => list_of(p, &subj[from..to], unicode),
                Ret::Iodata | Ret::Binary => heap::make_binary(p, &subj[from..to]),
            }
        });
        if !split {
            return Err(crate::bif::set_trap(p, BIF_RE_SPLIT, self));
        }
        Ok(items.list)
    }
}

pub fn split(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(state) = crate::bif::take_trap::<SplitState>(p, BIF_RE_SPLIT) {
        return state.resume(p, x[0]);
    }
    let opts = x.get(2).copied().unwrap_or(Eterm::NIL);
    // `trim` and `group` are split-only options.
    let mut trim = false;
    let mut parts: Option<usize> = None;
    let mut keep: Vec<Eterm> = Vec::new();
    if opts.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    for o in opts.list_iter() {
        if o == a("trim") {
            trim = true;
        } else if o.is_tuple() && o.tuple_elems().len() == 2 && o.tuple_elems()[0] == a("parts") {
            let v = o.tuple_elems()[1];
            if v == a("infinity") {
                parts = None;
            } else {
                let n = v.as_small().filter(|n| *n >= 0).ok_or_else(Exc::badarg)?;
                if n == 0 {
                    trim = true;
                    parts = None;
                } else {
                    parts = Some(n as usize);
                }
            }
        } else {
            keep.push(o);
        }
    }
    let mut kept = Eterm::NIL;
    for o in keep.iter().rev() {
        kept = heap::make_cons(p, *o, kept);
    }
    let (ro, rest) = parse_run_opts(kept, true)?;
    let ret = ret_of(&rest)?;
    let c = pattern(p, x[1], &ro)?.map_err(|_| Exc::badarg())?;
    let most = parts.map_or(usize::MAX, |parts| parts - 1);
    let asked = Asked { most, splits: true, ..Asked::new(&ro, Want::Whole) };
    let mut finder = Finder::new(c, x[0], asked)?;
    finder.done = most == 0;
    SplitState { finder, ret, trim, items: None }.resume(p, x[0])
}

/// `re:version/0`.
pub fn version(p: &mut Process, _: &[Eterm]) -> BifResult {
    // The PCRE2 release whose syntax and semantics the front end follows, in
    // `re:version/0`'s "MAJ.MIN YYYY-MM-DD" form.
    Ok(heap::make_binary(p, b"10.45 2025-02-05"))
}

#[cfg(test)]
mod tests;
