//! `re`: OTP's regular expression BIFs (`re:compile/1,2`, `re:run/2,3`, `re:replace/3,4`,
//! `re:split/2,3`, `re:version/0`) on pure-Rust regex engines (`regex_automata::meta` fast path with
//! `fancy_regex` fallback for look-around, backreferences, and possessive quantifiers), so
//! every target builds without a PCRE C library.
//!
//! A compiled pattern is OTP's shape `{re_pattern, NumGroups, Unicode, UseCRLF, Bin}`; `Bin`
//! encodes the source and the compile flags, and the compiled automaton is cached
//! process-wide by `Bin` (patterns survive `term_to_binary`, message passing and ETS like
//! in OTP). Uncompiled patterns given to `run`/`replace`/`split` go through the same cache.
//!
//! Semantics follow PCRE (leftmost-first alternation, greedy and lazy quantifiers, classes,
//! anchors, `caseless`/`multiline`/`dotall`/`extended`/`ungreedy`, look-around, and
//! backreferences); without `unicode` the subject is matched byte-wise (latin-1), as PCRE
//! does without UTF.
//!
//! Soft real time: global matches are collected in slices of [`MATCHES_PER_SLICE`]; between
//! slices the BIF traps (yields and is re-entered with the same arguments), so a long match
//! list never holds a scheduler for more than one slice.
//!
//! In a scope with a limit nothing may take longer than a slice, whatever the pattern and the
//! subject are, nor memory that is not counted. The engines above do not promise that, so there
//! every search goes on in steps ([`Stepped`]).

mod backtrack;
mod pcre;
mod pike;

use crate::account::Held;
use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::nif::builtin::MagicRef;
use crate::scope;
use crate::process::{vec_bytes, Process, Suspended, Trap};
use crate::term::Eterm;
use regex_automata::meta::Regex;
use regex_automata::nfa::thompson::NFA;
use regex_syntax::hir::Hir;
use std::borrow::Cow;
use std::collections::HashMap;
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

/// Global matches collected per time slice before the BIF yields.
pub const MATCHES_PER_SLICE: usize = 2000;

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

enum Engine {
    Fast(Regex, NFA),
    Fancy(fancy_regex::Regex),
    Steps(Box<dyn Stepped>),
}

/// The engines of a scope with a limit: a search stops wherever it is asked to. A program that
/// cannot start such a scope does not carry them ([`BuildStepped`]).
trait Stepped: Send + Sync {
    /// Bytes it holds besides itself.
    fn held(&self) -> usize;

    /// A search from `from` on.
    fn hunt(&self, c: &Compiled, subj: &[u8], from: usize, notempty: bool, retry: bool) -> Hunt;

    /// Goes on with `hunt` for `budget` steps, which it counts down; `None` when they are not enough.
    fn go_on(&self, hunt: &mut Hunt, c: &Compiled, subj: &[u8], budget: &mut usize) -> Option<Result<Option<Match>, backtrack::Limit>>;
}

/// Makes them (`scope::Confined`).
pub(crate) struct BuildStepped(fn(&pcre::Parsed, &pcre::Emitted) -> Stepping);

pub(crate) const STEPPED: BuildStepped = BuildStepped(build_stepped);

type Stepping = Result<Box<dyn Stepped>, CompileError>;

fn build_stepped(parsed: &pcre::Parsed, emitted: &pcre::Emitted) -> Stepping {
    Ok(Box::new(Steps::new(parsed, emitted)?))
}

enum Steps {
    /// What the fast engine takes, and the program that looks for a non-empty match where an
    /// empty one was found (none for the few patterns that only the fast engine takes).
    Threads(NFA, Option<backtrack::Program>),
    Tree(backtrack::Program),
}

impl Steps {
    fn new(parsed: &pcre::Parsed, emitted: &pcre::Emitted) -> Result<Self, CompileError> {
        let tree = backtrack::Program::new(&emitted.fancy_text).map_err(|e| (e.0, 0));
        if !emitted.needs_fancy {
            let syntax = engine_syntax(parsed.opts.unicode);
            if let Ok(hir) = regex_automata::util::syntax::parse_with(&emitted.text, &syntax) {
                return Ok(Self::Threads(build_nfa(&hir)?, tree.ok()));
            }
        }
        Ok(Self::Tree(tree?))
    }
}

fn build_nfa(hir: &Hir) -> Result<NFA, CompileError> {
    NFA::compiler()
        .configure(NFA::config().utf8(false).nfa_size_limit(Some(ENGINE_SIZE_LIMIT)))
        .build_from_hir(hir)
        .map_err(|e| (e.to_string(), 0))
}

struct Compiled {
    engine: Engine,
    flags: Flags,
    /// PCRE capture groups (without group 0).
    groups: usize,
    /// `(name, PCRE group)` sorted by name (a name repeats with `dupnames`).
    names: Vec<(Vec<u8>, usize)>,
    /// `group_map[n]` = engine groups carrying PCRE group `n` (several after a branch
    /// reset or with duplicate names; the one that participated wins).
    group_map: Vec<Vec<usize>>,
    /// Engine capture groups (without group 0 and the final-newline group).
    engine_groups: usize,
    final_newline: bool,
    /// Pattern source (to compile `anchored` / `notbol` / `noteol` run-time variants).
    src: Vec<u8>,
    /// Backtracking-engine text of the pattern.
    fancy_text: String,
    /// PCRE's NOTEMPTY_ATSTART|ANCHORED retry after an empty global match, built on first use.
    retry: OnceLock<Retry>,
    held: Held,
}

impl Compiled {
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
    /// Bytes the patterns hold, where they are charged for.
    held: usize,
}

impl PatternCache {
    fn clear(&mut self) {
        self.buckets.fill_with(|| None);
        (self.len, self.held) = (0, 0);
    }
}

/// The compiled patterns of a scope.
#[derive(Default)]
pub(crate) struct Patterns(OnceLock<Box<Mutex<PatternCache>>>);

impl Patterns {
    fn lock(&self) -> std::sync::MutexGuard<'_, PatternCache> {
        let cache = self.0.get_or_init(|| {
            Box::new(Mutex::new(PatternCache {
                buckets: std::array::from_fn(|_| None),
                len: 0,
                held: 0,
            }))
        });
        cache.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Forgets them all.
    pub(crate) fn clear(&self) {
        if self.0.get().is_some() {
            self.lock().clear();
        }
    }
}

const ENGINE_SIZE_LIMIT: usize = 8 << 20;
const DELEGATE_DFA_LIMIT: usize = 1 << 20;
const BACKTRACK_LIMIT: usize = 50_000;

type CompileError = (String, usize);

fn cached_pattern(src: &[u8], flags: Flags) -> Option<Arc<Compiled>> {
    scope::current().patterns.lock().buckets[usize::from(flags.bits())]
        .as_ref()
        .and_then(|patterns| patterns.get(src))
        .and_then(|v| v.iter().find(|(f, _)| *f == flags))
        .map(|(_, compiled)| Arc::clone(compiled))
}

fn fancy_builder(pattern: &str) -> fancy_regex::RegexBuilder {
    let mut builder = fancy_regex::RegexBuilder::new(pattern);
    builder
        .backtrack_limit(BACKTRACK_LIMIT)
        .delegate_size_limit(ENGINE_SIZE_LIMIT)
        .delegate_dfa_size_limit(DELEGATE_DFA_LIMIT)
        .allow_input_assertion_overrides(true);
    builder
}

/// Compiles PCRE syntax onto the available Rust engines, with OTP error offsets.
fn compile_src(src: &[u8], flags: Flags) -> Result<Arc<Compiled>, CompileError> {
    if let Some(compiled) = cached_pattern(src, flags) {
        return Ok(compiled);
    }
    let parsed = parse_pattern(src, flags)?;
    let emitted = emit_pattern(&parsed)?;
    build_pattern(src, flags, parsed, emitted)
}

fn parse_pattern(src: &[u8], flags: Flags) -> Result<pcre::Parsed, CompileError> {
    if flags.never_utf
        && (flags.unicode || src.starts_with(b"(*UTF)") || src.starts_with(b"(*UTF8)"))
    {
        return Err(("using UTF is disabled by the application".to_string(), 0));
    }
    if src.len() > STEPS_SOURCE && !scope::current().is_root() {
        return Err(too_large());
    }
    pcre::parse(src, flags.pcre_options()).map_err(|e| (e.msg, e.offset))
}

fn emit_pattern(parsed: &pcre::Parsed) -> Result<pcre::Emitted, CompileError> {
    let emitted = pcre::emit(parsed).map_err(|e| (e.msg, e.offset))?;
    if emitted.fancy_text.len() > 4 * STEPS_SOURCE && !scope::current().is_root() {
        return Err(too_large());
    }
    Ok(emitted)
}

/// Bytes a pattern may have in a scope with a limit. Compiling takes time and memory that grow with
/// it, some thousand times as much with character classes, and does not stop in between.
const STEPS_SOURCE: usize = 1 << 13;

fn too_large() -> CompileError {
    ("regular expression is too large".to_string(), 0)
}

/// What `build_pattern` does next. The fast engines share one parsed `Hir`, and
/// parsing and each build are separate steps, so a long pattern can spread them
/// over several time slices.
enum BuildStage {
    /// Parse the engine text, or build the backtracking engine when it needs one.
    Parse,
    Meta(Box<Hir>),
    Nfa(Box<Hir>, Box<Regex>),
}

/// The fast engine's syntax: byte-oriented, Unicode as the pattern selects.
fn engine_syntax(unicode: bool) -> regex_automata::util::syntax::Config {
    regex_automata::util::syntax::Config::new()
        .utf8(false)
        .unicode(unicode)
}

/// Advances `stage` by one engine build. `Ok(None)` means `stage` holds the next step.
fn build_step(
    parsed: &pcre::Parsed,
    emitted: &pcre::Emitted,
    stage: &mut BuildStage,
) -> Result<Option<Engine>, CompileError> {
    use regex_automata::{meta, util::syntax, MatchKind};
    // `(*UTF)` switches the pattern (and its subjects) to UTF-8.
    let unicode = parsed.opts.unicode;
    let fancy = || {
        fancy_builder(&emitted.fancy_text)
            .build()
            .map(Engine::Fancy)
            .map_err(|e| (format!("{e}"), 0))
    };
    let engine = match core::mem::replace(stage, BuildStage::Parse) {
        BuildStage::Parse => {
            if let Some(confined) = scope::confined() {
                Engine::Steps((confined.stepped_pattern.0)(parsed, emitted)?)
            } else if emitted.needs_fancy {
                fancy()?
            } else {
                match syntax::parse_with(&emitted.text, &engine_syntax(unicode)) {
                    Ok(hir) => {
                        *stage = BuildStage::Meta(Box::new(hir));
                        return Ok(None);
                    }
                    Err(_) => fancy()?,
                }
            }
        }
        BuildStage::Meta(hir) => {
            // `regex::bytes::RegexBuilder`'s configuration with our limits.
            let config = meta::Config::new()
                .match_kind(MatchKind::LeftmostFirst)
                .utf8_empty(false)
                .nfa_size_limit(Some(ENGINE_SIZE_LIMIT))
                .hybrid_cache_capacity(DELEGATE_DFA_LIMIT);
            match meta::Builder::new().configure(config).build_from_hir(&hir) {
                Ok(re) => {
                    *stage = BuildStage::Nfa(hir, Box::new(re));
                    return Ok(None);
                }
                Err(e) if e.size_limit().is_some() => {
                    return Err(("regular expression is too large".to_string(), 0));
                }
                Err(_) => fancy()?,
            }
        }
        BuildStage::Nfa(hir, re) => {
            Engine::Fast(*re, build_nfa(&hir)?)
        }
    };
    Ok(Some(engine))
}

/// Builds every engine of `emitted` at once.
fn build_pattern(
    src: &[u8],
    flags: Flags,
    parsed: pcre::Parsed,
    emitted: pcre::Emitted,
) -> Result<Arc<Compiled>, CompileError> {
    let mut stage = BuildStage::Parse;
    loop {
        if let Some(engine) = build_step(&parsed, &emitted, &mut stage)? {
            return finish_pattern(src, flags, parsed, emitted, engine);
        }
    }
}

fn finish_pattern(
    src: &[u8],
    flags: Flags,
    parsed: pcre::Parsed,
    emitted: pcre::Emitted,
    engine: Engine,
) -> Result<Arc<Compiled>, CompileError> {
    let bucket = usize::from(flags.bits());
    let key = flags;
    let mut flags = flags;
    // `(*UTF)` switches the pattern (and its subjects) to UTF-8.
    flags.unicode = parsed.opts.unicode;
    let mut names: Vec<_> = parsed
        .names
        .iter()
        .map(|(n, i)| (n.as_bytes().to_vec(), *i))
        .collect();
    names.sort();
    // The rest is about as large as the texts.
    let held = match &engine {
        Engine::Steps(steps) => steps.held() + 8 * (src.len() + emitted.fancy_text.len()),
        _ => 0,
    };
    let c = Arc::new(Compiled {
        engine,
        flags,
        groups: parsed.groups,
        names,
        group_map: emitted.group_map,
        engine_groups: emitted.engine_groups,
        final_newline: emitted.final_newline,
        src: src.to_vec(),
        fancy_text: emitted.fancy_text.clone(),
        retry: OnceLock::new(),
        held: Held::new(held),
    });
    let scope = scope::current();
    let mut g = scope.patterns.lock();
    // Another scheduler may have compiled the same pattern while we built it.
    if let Some(existing) = g.buckets[bucket]
        .as_ref()
        .and_then(|patterns| patterns.get(src))
        .and_then(|v| v.iter().find(|(f, _)| *f == key))
    {
        return Ok(Arc::clone(&existing.1));
    }
    // What is only there to be found again takes little of what a scope may hold.
    if g.len > 4096 || g.held > scope.limit() / 8 {
        g.clear();
    }
    g.buckets[bucket]
        .get_or_insert_with(HashMap::new)
        .entry(src.to_vec())
        .or_default()
        .push((key, Arc::clone(&c)));
    g.len += 1;
    g.held += c.held.bytes();
    Ok(c)
}

const MAGIC: &[u8; 8] = b"beamrtRE";

fn pattern_type() -> &'static MagicRef<Arc<Compiled>> {
    static TYPE: OnceLock<MagicRef<Arc<Compiled>>> = OnceLock::new();
    TYPE.get_or_init(|| MagicRef::new("re_pattern"))
}

/// `{re_pattern, NumGroups, Unicode, UseCRLF, Ref}` -> the compiled pattern.
fn from_mp(t: Eterm) -> Option<Arc<Compiled>> {
    if !t.is_tuple() {
        return None;
    }
    let e = t.tuple_elems();
    if e.len() != 5 || e[0] != a("re_pattern") || !e[1..4].iter().all(|t| t.is_small()) {
        return None;
    }
    if let Some(pattern) = pattern_type().get(&e[4]) {
        return Some(Arc::clone(pattern));
    }
    // Patterns created by earlier beamrt releases stored their original source
    // in a binary. Continue to accept those terms.
    if !e[4].is_binary() {
        return None;
    }
    let b = crate::binary::as_bytes(e[4])?;
    if b.len() < 9 || &b[..8] != MAGIC {
        return None;
    }
    compile_src(&b[9..], Flags::from_bits(b[8])).ok()
}

fn make_mp(p: &mut Process, c: Arc<Compiled>) -> BifResult {
    let groups = Eterm::small(c.groups as i64);
    let unicode = Eterm::small(c.flags.unicode as i64);
    let reference = pattern_type().make(p, c)?;
    Ok(heap::make_tuple(
        p,
        &[a("re_pattern"), groups, unicode, Eterm::small(0), reference],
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
/// options from `opts` (`run`/`replace`/`split` accept compile options too).
fn pattern(re: Eterm, ro: &RunOpts) -> Result<Arc<Compiled>, Exc> {
    let extra = ro.flags;
    let c = match from_mp(re) {
        // A precompiled pattern's mode cannot be switched to Unicode at run time.
        Some(c) if extra.unicode && !c.flags.unicode => return Err(Exc::badarg()),
        Some(c) => c,
        None => {
            let src = text_bytes(re, extra.unicode)?;
            compile_src(&src, extra).map_err(|_| Exc::badarg())?
        }
    };
    // A compiled pattern's newline convention and \R meaning cannot be changed at run time.
    if ro.newline.is_some_and(|nl| nl != c.flags.newline)
        || ro.bsr_anycrlf.is_some_and(|b| b != c.flags.bsr_anycrlf)
    {
        return Err(Exc::badarg());
    }
    if (extra.anchored && !c.flags.anchored) || extra.notbol || extra.noteol {
        let flags = Flags {
            anchored: c.flags.anchored || extra.anchored,
            notbol: extra.notbol,
            noteol: extra.noteol,
            ..c.flags
        };
        return compile_src(&c.src, flags).map_err(|_| Exc::badarg());
    }
    Ok(c)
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
        ("run", [_, _, opts]) => {
            let bad = parse_run_opts(*opts, false).is_err();
            NAMED.with(|c| c.borrow_mut().clear());
            bad
        }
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
    let state = match crate::bif::take_trap::<CompileRun>(p, TRAP_RE_COMPILE) {
        Some(state) => *state,
        None => {
            let (src, flags) = imported_source(x)?;
            // All of the source has been read.
            CompileRun { src, flags, phase: CompilePhase::Read(crate::bif_ext::Chardata::text(Eterm::NIL, flags.unicode)?) }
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
    Emit(pcre::Parsed),
    Build(pcre::Parsed, Box<pcre::Emitted>, BuildStage),
}

struct CompileRun {
    src: Vec<u8>,
    flags: Flags,
    phase: CompilePhase,
}

impl Suspended for CompileRun {
    fn held(&self) -> usize {
        // A pattern is short, and so is all that is made of it.
        self.src.capacity() + if let CompilePhase::Read(input) = &self.phase { input.held() } else { 0 }
    }
}

/// Patterns at least this long compile one phase per time slice: parsing and each
/// engine build of such a pattern take far longer than their reductions show, so
/// two of them must not share one slice.
const LONG_PATTERN: usize = 1024;

/// Ends the current time slice after an expensive compile phase.
fn end_slice(p: &mut Process) {
    p.ctx.reds_left = p.ctx.reds_left.min(0);
}

impl CompileRun {
    fn resume(mut self, p: &mut Process) -> Result<Result<Arc<Compiled>, CompileError>, Exc> {
        loop {
            self.phase = match self.phase {
                CompilePhase::Read(mut input) => {
                    let mut steps = 0;
                    while !input.copy_text_step(&mut self.src)? {
                        if self.src.len() > pcre::MAX_SOURCE {
                            return Ok(Err((
                                "regular expression is too large".to_string(),
                                pcre::MAX_SOURCE,
                            )));
                        }
                        if crate::bif::budget_chunk(p, &mut steps) {
                            self.phase = CompilePhase::Read(input);
                            return Err(crate::bif::set_trap(p, TRAP_RE_COMPILE, self));
                        }
                    }
                    if let Some(compiled) = cached_pattern(&self.src, self.flags) {
                        return Ok(Ok(compiled));
                    }
                    crate::bif::charge(p, 1 + (self.src.len().min(pcre::MAX_SOURCE) / 16) as i64);
                    let parsed = parse_pattern(&self.src, self.flags);
                    if self.src.len() >= LONG_PATTERN {
                        end_slice(p);
                    }
                    match parsed {
                        Ok(parsed) => CompilePhase::Emit(parsed),
                        Err(e) => return Ok(Err(e)),
                    }
                }
                CompilePhase::Emit(parsed) => {
                    crate::bif::charge(p, 1 + (parsed.weight / 16) as i64);
                    let emitted = emit_pattern(&parsed);
                    if self.src.len() >= LONG_PATTERN {
                        end_slice(p);
                    }
                    match emitted {
                        Ok(emitted) => {
                            CompilePhase::Build(parsed, Box::new(emitted), BuildStage::Parse)
                        }
                        Err(e) => return Ok(Err(e)),
                    }
                }
                CompilePhase::Build(parsed, emitted, mut stage) => {
                    // The three builds together keep the former charge of the whole.
                    crate::bif::charge(p, 1 + (emitted.text.len() / 24) as i64);
                    let long = emitted.text.len() >= LONG_PATTERN;
                    let built = build_step(&parsed, &emitted, &mut stage);
                    if long {
                        end_slice(p);
                    }
                    match built {
                        Ok(Some(engine)) => {
                            return Ok(finish_pattern(
                                &self.src, self.flags, parsed, *emitted, engine,
                            ));
                        }
                        Ok(None) => CompilePhase::Build(parsed, emitted, stage),
                        Err(e) => return Ok(Err(e)),
                    }
                }
            };
            if p.ctx.reds_left <= 0 {
                return Err(crate::bif::set_trap(p, TRAP_RE_COMPILE, self));
            }
        }
    }
}

pub fn compile(p: &mut Process, x: &[Eterm]) -> BifResult {
    let opts = x.get(1).copied().unwrap_or(Eterm::NIL);
    let (flags, export) = compile_flags(opts)?;
    let state = if let Some(state) = crate::bif::take_trap::<CompileRun>(p, TRAP_RE_COMPILE) {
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
    let compiled = from_mp(x[0]).ok_or_else(Exc::badarg)?;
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

#[derive(Clone, PartialEq)]
enum CapSpec {
    All,
    AllButFirst,
    First,
    None,
    AllNames,
    /// Group numbers (`None` = a name that does not exist: always unset).
    List(Vec<Option<usize>>),
}

struct RunOpts {
    flags: Flags,
    global: bool,
    offset: usize,
    notempty: bool,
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
        spec: CapSpec::All,
        ty: CapType::Index,
        newline: None,
        bsr_anycrlf: None,
        report_errors: false,
    };
    let mut rest = Vec::new();
    if opts.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    for o in opts.list_iter() {
        let before = r.flags;
        if r.flags.apply(o)? {
            if o.is_tuple() {
                r.newline = Some(r.flags.newline);
            } else if matches!(atom_name(o), "bsr_anycrlf" | "bsr_unicode") {
                r.bsr_anycrlf = Some(r.flags.bsr_anycrlf);
            }
            let _ = before;
            continue;
        }
        if o.is_atom() {
            match atom_name(o) {
                "global" => r.global = true,
                "notempty" | "notempty_atstart" => r.notempty = true,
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
                r.spec = cap_spec(e[1])?;
                if e.len() == 3 {
                    r.ty = match atom_name(e[2]) {
                        "index" => CapType::Index,
                        "list" => CapType::List,
                        "binary" => CapType::Binary,
                        _ => return Err(Exc::badarg()),
                    };
                }
            }
            (2, k) if k == a("match_limit") || k == a("match_limit_recursion") => {}
            (2, k) if allow_replace && (k == a("return") || k == a("parts")) => rest.push(o),
            _ => return Err(Exc::badarg()),
        }
    }
    if !allow_replace && !rest.is_empty() {
        return Err(Exc::badarg());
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
    // Names are resolved against the pattern later; keep them as text for now.
    let mut v = Vec::new();
    for x in t.list_iter() {
        if let Some(n) = x.as_small() {
            v.push(Some(usize::try_from(n).map_err(|_| Exc::badarg())?));
        } else {
            v.push(None);
            NAMED.with(|c| c.borrow_mut().push(x));
        }
    }
    Ok(CapSpec::List(v))
}

thread_local! {
    /// Names of a `{capture, [Name...]}` spec in order (resolved by [`groups_of`]).
    static NAMED: std::cell::RefCell<Vec<Eterm>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Groups selected by the capture spec: for each item, the candidate group numbers
/// (several for a name shared by groups under `dupnames`: the first one that is set
/// is reported, as PCRE does; empty = never set).
fn groups_of(spec: &CapSpec, c: &Compiled, named: &[Eterm]) -> Result<Vec<Vec<usize>>, Exc> {
    let v = match spec {
        CapSpec::All => return Ok((0..=c.groups).map(|i| vec![i]).collect()),
        CapSpec::AllButFirst => return Ok((1..=c.groups).map(|i| vec![i]).collect()),
        CapSpec::First => return Ok(vec![vec![0]]),
        CapSpec::None => return Ok(Vec::new()),
        CapSpec::AllNames => {
            let names = c.names.chunk_by(|a, b| a.0 == b.0);
            return Ok(names.map(|same| same.iter().map(|&(_, i)| i).collect()).collect());
        }
        CapSpec::List(v) => v,
    };
    let mut names = named.iter();
    let mut groups = Vec::with_capacity(v.len());
    let mut total = 0;
    for item in v {
        let candidates = match item {
            Some(i) if *i <= c.groups => vec![*i],
            Some(_) => Vec::new(),
            None => {
                let name = names.next().expect("one for each that is no number");
                let same = if name.is_atom() {
                    c.groups_named(atom_name(*name).as_bytes())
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
    Ok(groups)
}

/// One match: `(start, end)` of each group (`None` = unset).
type Match = Vec<Option<(usize, usize)>>;

/// Finds the next match at or after `pos`; `notempty` forbids an empty match there
/// (PCRE's retry after an empty global match).
fn next_match(c: &Compiled, subj: &[u8], pos: usize, notempty: bool) -> Option<Match> {
    let m = match &c.engine {
        Engine::Fast(re, _) => next_match_fast(c, re, subj, pos, notempty),
        Engine::Fancy(re) => next_match_fancy(c, re, subj, pos, notempty, false),
        Engine::Steps(_) => unreachable!("searched by a Hunt"),
    }?;
    if c.flags.firstline {
        // PCRE2_FIRSTLINE: the match must start at or before the first newline at or
        // after the start offset.
        let limit = subj[pos.min(subj.len())..]
            .iter()
            .position(|&b| b == b'\n')
            .map_or(subj.len(), |i| pos + i);
        if m[0].is_some_and(|(s, _)| s > limit) {
            return None;
        }
    }
    Some(pcre_groups(c, m))
}

/// Engine groups (`0..=engine_groups`) -> PCRE groups (`0..=groups`).
fn pcre_groups(c: &Compiled, engine: Match) -> Match {
    let mut out = Vec::with_capacity(c.groups + 1);
    out.push(engine[0]);
    for copies in c.group_map.iter().skip(1) {
        out.push(
            copies
                .iter()
                .find_map(|&g| engine.get(g).copied().flatten()),
        );
    }
    out
}

fn next_match_fast(
    c: &Compiled,
    re: &Regex,
    subj: &[u8],
    pos: usize,
    notempty: bool,
) -> Option<Match> {
    let mut at = pos;
    let mut caps = re.create_captures();
    let group = |caps: &regex_automata::util::captures::Captures, i: usize| {
        caps.get_group(i).map(|span| (span.start, span.end))
    };
    while at <= subj.len() {
        re.search_captures(&regex_automata::Input::new(subj).span(at..subj.len()), &mut caps);
        let m = caps.get_match()?;
        if c.flags.anchored && m.start() != pos {
            return None;
        }
        let end = if c.final_newline {
            group(&caps, c.engine_groups + 1).map_or(m.end(), |(start, _)| start)
        } else {
            m.end()
        };
        if notempty && m.start() == end {
            // Try further along (PCRE NOTEMPTY: an empty match is not a match).
            if m.start() >= subj.len() {
                return None;
            }
            at = next_char(subj, m.start(), c.flags.unicode);
            if c.flags.anchored {
                return None;
            }
            continue;
        }
        return Some(
            std::iter::once(Some((m.start(), end)))
                .chain((1..=c.engine_groups).map(|i| group(&caps, i)))
                .collect(),
        );
    }
    None
}

enum Retry {
    /// The pattern, of whose matches the empty ones do not count.
    Engine(fancy_regex::Regex),
    /// Every match of the pattern is empty.
    Never,
    /// It does not compile.
    Unavailable,
}

impl Retry {
    fn new(fancy_text: &str) -> Self {
        use fancy_regex::{CompileError, Error};
        match fancy_builder(fancy_text).find_not_empty(true).build() {
            Ok(re) => Self::Engine(re),
            Err(Error::CompileError(e)) if matches!(*e, CompileError::PatternCanNeverMatch) => Self::Never,
            Err(_) => Self::Unavailable,
        }
    }
}

/// The match PCRE finds at `pos` with NOTEMPTY_ATSTART|ANCHORED: the most preferred
/// non-empty match starting there, found by backtracking past the empty one.
fn retry_nonempty(c: &Compiled, subj: &[u8], pos: usize) -> Option<Match> {
    let m = match c.retry.get_or_init(|| Retry::new(&c.fancy_text)) {
        Retry::Engine(re) => next_match_fancy(c, re, subj, pos, false, true).map(|m| pcre_groups(c, m)),
        Retry::Never => None,
        Retry::Unavailable => next_match(c, subj, pos, true),
    }?;
    // The empty match at `pos` already met `firstline`, so a match there does too.
    (m[0].map(|g| g.0) == Some(pos)).then_some(m)
}

fn next_match_fancy(
    c: &Compiled,
    re: &fancy_regex::Regex,
    subj: &[u8],
    pos: usize,
    notempty: bool,
    anchored: bool,
) -> Option<Match> {
    let input = |text, at| fancy_regex::RegexInput::new(text).from_pos(at).anchored(anchored);
    if c.flags.unicode || subj.is_ascii() {
        let text = std::str::from_utf8(subj).ok()?;
        let mut at = pos;
        while at <= text.len() {
            if !text.is_char_boundary(at) {
                return None;
            }
            let caps = re.captures_input(input(text, at)).ok()??;
            let m = caps.get(0)?;
            if c.flags.anchored && m.start() != pos {
                return None;
            }
            let end = if c.final_newline {
                caps.get(c.engine_groups + 1).map_or(m.end(), |g| g.start())
            } else {
                m.end()
            };
            if notempty && m.start() == end {
                if m.start() >= subj.len() {
                    return None;
                }
                at = next_char(subj, m.start(), c.flags.unicode);
                if c.flags.anchored {
                    return None;
                }
                continue;
            }
            return Some(
                std::iter::once(Some((m.start(), end)))
                    .chain((1..=c.engine_groups).map(|i| caps.get(i).map(|g| (g.start(), g.end()))))
                    .collect(),
            );
        }
        return None;
    }

    // Latin-1 subject with non-ASCII bytes: map each byte 0..=255 to char U+0000..=U+00FF.
    if subj.len() > scope::WIDE_BYTES && !(scope::has_room(10 * subj.len()) && scope::pass_bytes(subj.len())) {
        return None;
    }
    let mut text = String::with_capacity(subj.len() * 2);
    let mut byte_to_utf8 = Vec::with_capacity(subj.len() + 1);
    for &b in subj {
        byte_to_utf8.push(text.len());
        text.push(b as char);
    }
    byte_to_utf8.push(text.len());
    let to_byte = |u: usize| byte_to_utf8.binary_search(&u).ok();

    let mut at = pos;
    while at <= subj.len() {
        let caps = re.captures_input(input(&text, byte_to_utf8[at])).ok()??;
        let m = caps.get(0)?;
        let start = to_byte(m.start())?;
        if c.flags.anchored && start != pos {
            return None;
        }
        let end_u = if c.final_newline {
            caps.get(c.engine_groups + 1).map_or(m.end(), |g| g.start())
        } else {
            m.end()
        };
        let end = to_byte(end_u)?;
        if notempty && start == end {
            if start >= subj.len() {
                return None;
            }
            at = start + 1;
            if c.flags.anchored {
                return None;
            }
            continue;
        }
        let mut groups = Vec::with_capacity(c.engine_groups + 1);
        groups.push(Some((start, end)));
        for i in 1..=c.engine_groups {
            groups.push(match caps.get(i) {
                Some(g) => Some((to_byte(g.start())?, to_byte(g.end())?)),
                None => None,
            });
        }
        return Some(groups);
    }
    None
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

/// All matches from `pos` (global), PCRE-style around empty matches.
struct GlobalState {
    subj: Arc<Vec<u8>>,
    pos: usize,
    /// Previous match was empty at `pos`: retry there with NOTEMPTY first.
    after_empty: bool,
    found: Vec<Match>,
    done: bool,
    /// The search for the next match, where it goes on in steps.
    hunt: Option<Hunt>,
}

impl Suspended for GlobalState {
    fn held(&self) -> usize {
        self.subj.capacity() + found_bytes(&self.found) + self.hunt.as_ref().map_or(0, Hunt::held)
    }
}

fn found_bytes(found: &Vec<Match>) -> usize {
    // Every match of a pattern has as many groups.
    vec_bytes(found) + found.len() * found.first().map_or(0, vec_bytes)
}

/// Advances a global search by at most [`MATCHES_PER_SLICE`] matches.
fn global_step(c: &Compiled, st: &mut GlobalState, notempty: bool) {
    let subj = Arc::clone(&st.subj);
    let mut n = 0;
    while n < MATCHES_PER_SLICE {
        if st.pos > subj.len() {
            st.done = true;
            return;
        }
        let m = if st.after_empty {
            // PCRE: after an empty match, try NOTEMPTY_ATSTART|ANCHORED at the same
            // position, else advance one character.
            match retry_nonempty(c, &subj, st.pos) {
                // The retry asks for a non-empty match; one the engine found non-empty
                // but that is empty for PCRE (the final newline `$`/`\Z` leave out of
                // the match) does not count, or the search would stay at `pos` forever.
                Some(m) if m[0].is_some_and(|(s, e)| s == st.pos && e > s) => Some(m),
                _ => {
                    if st.pos >= subj.len() {
                        st.done = true;
                        return;
                    }
                    st.pos = next_char(&subj, st.pos, c.flags.unicode);
                    st.after_empty = false;
                    continue;
                }
            }
        } else {
            next_match(c, &subj, st.pos, notempty)
        };
        let Some(m) = m else {
            st.done = true;
            return;
        };
        let (s, e) = m[0].unwrap_or((st.pos, st.pos));
        st.after_empty = s == e;
        st.pos = e;
        st.found.push(m);
        n += 1;
    }
}

/// A search for one match, in steps: what [`next_match`] and [`retry_nonempty`] find.
struct Hunt {
    walker: Walker,
    /// Where the search began, and where it did after the last empty match it passed.
    from: usize,
    at: usize,
    notempty: bool,
    /// Only a match that is not empty and begins at `from` will do.
    retry: bool,
}

enum Walker {
    Threads(pike::Search),
    Tree(backtrack::Search),
}

impl Hunt {
    fn held(&self) -> usize {
        match &self.walker {
            Walker::Threads(search) => search.held(),
            Walker::Tree(search) => search.held(),
        }
    }
}

impl Steps {
    fn walker(&self, c: &Compiled, subj: &[u8], at: usize, retry: bool) -> Walker {
        match self {
            Steps::Threads(nfa, tree) if !retry || tree.is_none() => {
                Walker::Threads(pike::Search::new(nfa, at, retry || c.flags.anchored))
            }
            Steps::Threads(_, None) => unreachable!("the arm above"),
            Steps::Threads(_, Some(tree)) | Steps::Tree(tree) => {
                let text = backtrack::Text { bytes: subj, unicode: c.flags.unicode };
                Walker::Tree(backtrack::Search::new(tree, text, at, retry || c.flags.anchored, retry))
            }
        }
    }
}

impl Stepped for Steps {
    fn held(&self) -> usize {
        match self {
            Self::Threads(nfa, tree) => nfa.memory_usage() + tree.as_ref().map_or(0, backtrack::Program::held),
            Self::Tree(tree) => tree.held(),
        }
    }

    fn hunt(&self, c: &Compiled, subj: &[u8], from: usize, notempty: bool, retry: bool) -> Hunt {
        Hunt { walker: self.walker(c, subj, from, retry), from, at: from, notempty, retry }
    }

    fn go_on(&self, hunt: &mut Hunt, c: &Compiled, subj: &[u8], budget: &mut usize) -> Option<Result<Option<Match>, backtrack::Limit>> {
        loop {
            let found = match (&mut hunt.walker, self) {
                (Walker::Threads(search), Steps::Threads(nfa, _)) => {
                    // A step may copy the offsets of a thread.
                    let cost = 1 + nfa.group_info().slot_len() / 16;
                    loop {
                        if *budget == 0 {
                            return None;
                        }
                        *budget = budget.saturating_sub(cost);
                        if let pike::Progress::Done(found) = search.step(nfa, subj, subj.len()) {
                            break found;
                        }
                    }
                }
                (Walker::Tree(search), Steps::Threads(_, Some(tree)) | Steps::Tree(tree)) => {
                    let text = backtrack::Text { bytes: subj, unicode: c.flags.unicode };
                    match search.go_on(tree, text, budget)? {
                        Ok(found) => found,
                        Err(limit) => return Some(Err(limit)),
                    }
                }
                _ => unreachable!("a walker of another pattern"),
            };
            let Some(mut m) = found else {
                return Some(Ok(None));
            };
            let (start, mut end) = m[0].expect("group zero is the match");
            if c.final_newline {
                end = m.get(c.engine_groups + 1).copied().flatten().map_or(end, |(start, _)| start);
            }
            let newline_before = || subj.get(hunt.from..start).is_some_and(|passed| passed.contains(&b'\n'));
            if c.flags.firstline && newline_before() {
                return Some(Ok(None));
            }
            if (hunt.notempty || hunt.retry) && start == end {
                if hunt.retry || c.flags.anchored || start >= subj.len() {
                    return Some(Ok(None));
                }
                hunt.at = next_char(subj, start, c.flags.unicode);
                hunt.walker = self.walker(c, subj, hunt.at, false);
                continue;
            }
            m[0] = Some((start, end));
            return Some(Ok(Some(pcre_groups(c, m))));
        }
    }
}

/// Steps a search takes between two looks at the reductions that are left.
const STEPS_AT_ONCE: usize = 64 * crate::bif::ELEMS_PER_RED;

/// Has `hunt` go on until the process is out of reductions: `None` then.
fn hunt_on(p: &mut Process, c: &Compiled, steps: &dyn Stepped, subj: &[u8], hunt: &mut Hunt) -> Option<Result<Option<Match>, backtrack::Limit>> {
    loop {
        let mut budget = STEPS_AT_ONCE;
        let found = steps.go_on(hunt, c, subj, &mut budget);
        crate::bif::charge(p, 1 + ((STEPS_AT_ONCE - budget) / crate::bif::ELEMS_PER_RED) as i64);
        if found.is_some() {
            return found;
        }
        if p.ctx.reds_left <= 0 {
            return None;
        }
    }
}

/// [`global_step`] in steps: goes on until all matches are found, the first only with `once`, or
/// the process is out of reductions.
fn hunt_all(p: &mut Process, c: &Compiled, steps: &dyn Stepped, st: &mut GlobalState, notempty: bool, once: bool) {
    let subj = Arc::clone(&st.subj);
    while !st.done && p.ctx.reds_left > 0 {
        if st.pos > subj.len() {
            st.done = true;
            return;
        }
        let retry = st.after_empty;
        let mut hunt = st.hunt.take().unwrap_or_else(|| steps.hunt(c, &subj, st.pos, notempty, retry));
        let Some(found) = hunt_on(p, c, steps, &subj, &mut hunt) else {
            st.hunt = Some(hunt);
            return;
        };
        match found.ok().flatten().map(|m| (m[0].expect("group zero is the match"), m)) {
            Some(((s, e), m)) if !retry || s == st.pos && e > s => {
                crate::bif::charge(p, (m.len() / crate::bif::ELEMS_PER_RED) as i64);
                st.after_empty = s == e;
                st.pos = e;
                st.found.push(m);
                st.done = once;
            }
            _ if retry && st.pos < subj.len() => {
                st.pos = next_char(&subj, st.pos, c.flags.unicode);
                st.after_empty = false;
            }
            _ => st.done = true,
        }
    }
}

/// One match, in steps.
struct StepsRun {
    compiled: Arc<Compiled>,
    subject: Vec<u8>,
    opts: RunOpts,
    groups: Vec<Vec<usize>>,
    hunt: Hunt,
}

impl Suspended for StepsRun {
    fn held(&self) -> usize {
        self.subject.capacity() + self.hunt.held() + vec_bytes(&self.groups) * 2
    }
}

impl StepsRun {
    fn resume(mut self, p: &mut Process, whole: Eterm) -> BifResult {
        let c = &self.compiled;
        let Engine::Steps(steps) = &c.engine else {
            unreachable!()
        };
        match hunt_on(p, c, &**steps, &self.subject, &mut self.hunt) {
            None => Err(crate::bif::set_trap(p, BIF_RE_STEPS, self)),
            Some(Err(backtrack::Limit)) if self.opts.report_errors => {
                Ok(heap::make_tuple(p, &[a("error"), a("match_limit")]))
            }
            Some(Err(_) | Ok(None)) => Ok(a("nomatch")),
            Some(Ok(Some(_))) if matches!(self.opts.spec, CapSpec::None) => Ok(a("match")),
            Some(Ok(Some(m))) => {
                let (spec, ty) = (&self.opts.spec, self.opts.ty);
                let term = capture_term(p, whole, &self.subject, &m, &self.groups, spec, ty, c.flags.unicode);
                Ok(heap::make_tuple(p, &[a("match"), term]))
            }
        }
    }
}

use crate::bif::{
    BIF_RE_STEPS,
    BIF_RE_COMPILE as TRAP_RE_COMPILE, BIF_RE_FANCY as TRAP_RE_FANCY,
    BIF_RE_REPLACE as TRAP_RE_REPLACE, BIF_RE_RUN as TRAP_RE_RUN,
    BIF_RE_SINGLE as TRAP_RE_SINGLE, BIF_RE_SPLIT as TRAP_RE_SPLIT,
};

fn take_state(p: &mut Process, id: usize) -> Option<Box<GlobalState>> {
    p.take_trap_state(id)
}

/// Runs a global search with traps: `Ok(None)` means "yielded, call again".
fn global_all(
    p: &mut Process,
    id: usize,
    c: &Compiled,
    subj: impl FnOnce() -> Result<Cow<'static, [u8]>, Exc>,
    offset: usize,
    notempty: bool,
    once: bool,
) -> Result<Option<GlobalState>, Exc> {
    let mut st = match take_state(p, id) {
        Some(s) => *s,
        None => {
            let subj = subj()?;
            if offset > subj.len() {
                return Err(Exc::badarg());
            }
            GlobalState {
                // A global search can trap. The subject must survive heap moves.
                subj: Arc::new(subj.into_owned()),
                pos: offset,
                after_empty: false,
                found: Vec::new(),
                done: false,
                hunt: None,
            }
        }
    };
    match &c.engine {
        Engine::Steps(steps) => hunt_all(p, c, &**steps, &mut st, notempty, once),
        _ => global_step(c, &mut st, notempty),
    }
    if !st.done {
        p.put_trap(Trap {
            bif: id,
            state: Box::new(st),
        });
        return Err(Exc::trap());
    }
    Ok(Some(st))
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
    heap::make_binary(p, &subj[s..e])
}

#[allow(clippy::too_many_arguments)]
fn capture_term(
    p: &mut Process,
    whole: Eterm,
    subj: &[u8],
    m: &Match,
    groups: &[Vec<usize>],
    spec: &CapSpec,
    ty: CapType,
    unicode: bool,
) -> Eterm {
    // PCRE reports groups up to the highest one that matched: with `all` and
    // `all_but_first`, OTP leaves out the unset groups after it (explicit lists keep them).
    let groups = if matches!(spec, CapSpec::All | CapSpec::AllButFirst) {
        let last_set = m.iter().rposition(|g| g.is_some()).unwrap_or(0);
        let keep = groups
            .iter()
            .position(|g| g.first().is_some_and(|&i| i > last_set))
            .unwrap_or(groups.len());
        &groups[..keep]
    } else {
        groups
    };
    if !scope::pass_wide(groups.len()) {
        return Eterm::NIL;
    }
    let items: Vec<Eterm> = groups
        .iter()
        .map(|g| {
            let span = g.iter().find_map(|&i| m.get(i).copied().flatten());
            match (ty, span) {
                (CapType::Index, Some((s, e))) => {
                    heap::make_tuple(p, &[Eterm::small(s as i64), Eterm::small((e - s) as i64)])
                }
                (CapType::Index, None) => heap::make_tuple(p, &[Eterm::small(-1), Eterm::small(0)]),
                (CapType::Binary, s) => {
                    let (s, e) = s.unwrap_or((0, 0));
                    capture_binary(p, whole, subj, s, e)
                }
                (CapType::List, s) => {
                    let (s, e) = s.unwrap_or((0, 0));
                    list_of(p, &subj[s..e], unicode)
                }
            }
        })
        .collect();
    heap::make_list(p, &items)
}

fn list_of(p: &mut Process, b: &[u8], unicode: bool) -> Eterm {
    if b.len() > scope::WIDE && !scope::has_room(16 * b.len()) {
        return Eterm::NIL;
    }
    if unicode {
        match std::str::from_utf8(b) {
            Ok(s) => heap::make_charlist(p, s),
            Err(_) => heap::make_bytelist(p, b),
        }
    } else {
        heap::make_bytelist(p, b)
    }
}

struct SingleRun {
    compiled: Arc<Compiled>,
    subject: Vec<u8>,
    opts: RunOpts,
    groups: Vec<Vec<usize>>,
    cursor: pike::Search,
    firstline: Option<usize>,
}

impl Suspended for SingleRun {
    fn held(&self) -> usize {
        self.subject.capacity() + self.cursor.held()
    }
}

impl SingleRun {
    fn resume(mut self, p: &mut Process, whole: Eterm) -> BifResult {
        let Engine::Fast(_, nfa) = &self.compiled.engine else {
            unreachable!()
        };
        let c = &self.compiled;
        let mut steps = 0;
        loop {
            match self.cursor.step(nfa, &self.subject, self.subject.len()) {
                pike::Progress::Pending => {
                    self.firstline = self.firstline.or(self.cursor.first_newline());
                }
                pike::Progress::Done(None) => return Ok(a("nomatch")),
                pike::Progress::Done(Some(mut engine_match)) => {
                    let (start, end) = engine_match[0].expect("regex reports group zero");
                    if c.flags.firstline && self.firstline.is_some_and(|line| start > line) {
                        return Ok(a("nomatch"));
                    }
                    let end = if c.final_newline {
                        engine_match
                            .get(c.engine_groups + 1)
                            .and_then(|group| *group)
                            .map_or(end, |(start, _)| start)
                    } else {
                        end
                    };
                    if self.opts.notempty && start == end {
                        if c.flags.anchored || start >= self.subject.len() {
                            return Ok(a("nomatch"));
                        }
                        let pos = next_char(&self.subject, start, c.flags.unicode);
                        self.cursor = pike::Search::new(nfa, pos, false);
                    } else if matches!(self.opts.spec, CapSpec::None) {
                        return Ok(a("match"));
                    } else {
                        engine_match[0] = Some((start, end));
                        let captures = pcre_groups(c, engine_match);
                        let term = capture_term(
                            p,
                            whole,
                            &self.subject,
                            &captures,
                            &self.groups,
                            &self.opts.spec,
                            self.opts.ty,
                            c.flags.unicode,
                        );
                        return Ok(heap::make_tuple(p, &[a("match"), term]));
                    }
                }
            }
            if crate::bif::budget_chunk(p, &mut steps) {
                return Err(crate::bif::set_trap(p, TRAP_RE_SINGLE, self));
            }
        }
    }
}

/// The public fallback engine can anchor a search at a candidate in the full
/// subject. Advance candidates cooperatively without hiding look-around context
/// or inventing new end-of-subject positions at a slice boundary.
struct FancyRun {
    compiled: Arc<Compiled>,
    subject: Vec<u8>,
    opts: RunOpts,
    groups: Vec<Vec<usize>>,
    pos: usize,
    previous_end: usize,
    latin1: String,
    byte_offsets: Vec<usize>,
}

impl Suspended for FancyRun {
    fn held(&self) -> usize {
        self.subject.capacity() + self.latin1.capacity() + vec_bytes(&self.byte_offsets)
    }
}

impl FancyRun {
    fn resume(mut self, p: &mut Process, whole: Eterm) -> BifResult {
        let c = &self.compiled;
        let Engine::Fancy(re) = &c.engine else {
            unreachable!()
        };
        if !c.flags.unicode {
            while self.byte_offsets.len() < self.subject.len() {
                let at = self.byte_offsets.len();
                let end = (at + 1024).min(self.subject.len());
                for &byte in &self.subject[at..end] {
                    self.byte_offsets.push(self.latin1.len());
                    self.latin1.push(char::from(byte));
                }
                crate::bif::charge(p, 1 + ((end - at) / 16) as i64);
                if p.ctx.reds_left <= 0 {
                    return Err(crate::bif::set_trap(p, TRAP_RE_FANCY, self));
                }
            }
            if self.byte_offsets.len() == self.subject.len() {
                self.byte_offsets.push(self.latin1.len());
            }
        }
        let text = if c.flags.unicode {
            // text_bytes validated the UTF-8 before this state was created.
            unsafe { std::str::from_utf8_unchecked(&self.subject) }
        } else {
            &self.latin1
        };
        let to_byte = |offset: usize| {
            if c.flags.unicode {
                Some(offset)
            } else {
                self.byte_offsets.binary_search(&offset).ok()
            }
        };
        loop {
            let at = if c.flags.unicode {
                self.pos
            } else {
                self.byte_offsets[self.pos]
            };
            if !text.is_char_boundary(at) {
                return Ok(a("nomatch"));
            }
            let input = fancy_regex::RegexInput::new(text)
                .from_pos(at)
                .anchored(true)
                .continue_from_previous_match_end(self.pos == self.previous_end);
            // Charge for the attempt, including delegated instructions that
            // can advance over the remaining subject in one engine call.
            crate::bif::charge(p, 1 + ((text.len() - at) / 4096) as i64);
            match re.captures_input(input) {
                Ok(Some(caps)) => {
                    let m = caps.get(0).expect("regex reports group zero");
                    let start = to_byte(m.start()).ok_or_else(Exc::badarg)?;
                    let end = if c.final_newline {
                        caps.get(c.engine_groups + 1).map_or(m.end(), |g| g.start())
                    } else {
                        m.end()
                    };
                    let end = to_byte(end).ok_or_else(Exc::badarg)?;
                    if c.flags.anchored && start != self.opts.offset {
                        return Ok(a("nomatch"));
                    }
                    if c.flags.firstline
                        && self
                            .subject
                            .get(self.pos..start)
                            .is_some_and(|s| s.contains(&b'\n'))
                    {
                        return Ok(a("nomatch"));
                    }
                    if !self.opts.notempty || start != end {
                        if matches!(self.opts.spec, CapSpec::None) {
                            return Ok(a("match"));
                        }
                        let captures = std::iter::once(Some((start, end)))
                            .chain((1..=c.engine_groups).map(|i| {
                                let group = caps.get(i)?;
                                Some((to_byte(group.start())?, to_byte(group.end())?))
                            }))
                            .collect();
                        let captures = pcre_groups(c, captures);
                        let term = capture_term(
                            p,
                            whole,
                            &self.subject,
                            &captures,
                            &self.groups,
                            &self.opts.spec,
                            self.opts.ty,
                            c.flags.unicode,
                        );
                        return Ok(heap::make_tuple(p, &[a("match"), term]));
                    }
                    self.pos = start;
                    self.previous_end = next_char(&self.subject, start, c.flags.unicode);
                }
                Ok(None) => {}
                Err(fancy_regex::Error::RuntimeError(
                    fancy_regex::RuntimeError::BacktrackLimitExceeded,
                )) if self.opts.report_errors => {
                    return Ok(heap::make_tuple(p, &[a("error"), a("match_limit")]));
                }
                Err(_) => return Ok(a("nomatch")),
            }
            if c.flags.anchored
                || self.pos == self.subject.len()
                || (c.flags.firstline && self.subject[self.pos] == b'\n')
            {
                return Ok(a("nomatch"));
            }
            self.pos = next_char(&self.subject, self.pos, c.flags.unicode);
            if p.ctx.reds_left <= 0 {
                return Err(crate::bif::set_trap(p, TRAP_RE_FANCY, self));
            }
        }
    }
}

pub fn run(p: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(state) = crate::bif::take_trap::<SingleRun>(p, TRAP_RE_SINGLE) {
        return state.resume(p, x[0]);
    }
    if let Some(state) = crate::bif::take_trap::<FancyRun>(p, TRAP_RE_FANCY) {
        return state.resume(p, x[0]);
    }
    if let Some(state) = crate::bif::take_trap::<StepsRun>(p, BIF_RE_STEPS) {
        return state.resume(p, x[0]);
    }
    let opts = x.get(2).copied().unwrap_or(Eterm::NIL);
    NAMED.with(|c| c.borrow_mut().clear());
    let (ro, _) = parse_run_opts(opts, false)?;
    let named: Vec<Eterm> = NAMED.with(|c| std::mem::take(&mut *c.borrow_mut()));
    if ro.report_errors && from_mp(x[1]).is_none() {
        let src = text_bytes(x[1], ro.flags.unicode)?;
        if let Err((msg, offset)) = compile_src(&src, ro.flags) {
            let m = heap::make_charlist(p, &msg);
            let e = heap::make_tuple(p, &[m, Eterm::small(offset as i64)]);
            let e = heap::make_tuple(p, &[a("compile"), e]);
            return Ok(heap::make_tuple(p, &[a("error"), e]));
        }
    }
    let c = pattern(x[1], &ro)?;
    let unicode = c.flags.unicode;
    let groups = groups_of(&ro.spec, &c, &named)?;
    // `all_names` without named groups captures nothing: like `none`.
    let ro = if matches!(ro.spec, CapSpec::AllNames) && c.names.is_empty() {
        RunOpts {
            spec: CapSpec::None,
            ..ro
        }
    } else {
        ro
    };
    crate::bif::charge(p, 10);
    if ro.global {
        let subj_t = x[0];
        let Some(st) = global_all(
            p,
            TRAP_RE_RUN,
            &c,
            || text_bytes(subj_t, unicode),
            ro.offset,
            ro.notempty,
            false,
        )?
        else {
            return Err(Exc::trap());
        };
        if st.found.is_empty() {
            return Ok(a("nomatch"));
        }
        if matches!(ro.spec, CapSpec::None) {
            return Ok(a("match"));
        }
        let all: Vec<Eterm> = st
            .found
            .iter()
            .take_while(|_| !scope::current().is_ending())
            .map(|m| capture_term(p, x[0], &st.subj, m, &groups, &ro.spec, ro.ty, unicode))
            .collect();
        let l = heap::make_list(p, &all);
        return Ok(heap::make_tuple(p, &[a("match"), l]));
    }
    let subj = text_bytes(x[0], unicode)?;
    if ro.offset > subj.len() {
        return Err(Exc::badarg());
    }
    if let Engine::Steps(steps) = &c.engine {
        return StepsRun {
            hunt: steps.hunt(&c, &subj, ro.offset, ro.notempty, false),
            subject: subj.into_owned(),
            opts: ro,
            groups,
            compiled: c,
        }
        .resume(p, x[0]);
    }
    if let Engine::Fast(_, nfa) = &c.engine {
        let cursor = pike::Search::new(nfa, ro.offset, c.flags.anchored);
        return SingleRun {
            compiled: c,
            subject: subj.into_owned(),
            opts: ro,
            groups,
            cursor,
            firstline: None,
        }
        .resume(p, x[0]);
    }
    FancyRun {
        compiled: c,
        subject: subj.into_owned(),
        pos: ro.offset,
        previous_end: ro.offset,
        opts: ro,
        groups,
        latin1: String::new(),
        byte_offsets: Vec::new(),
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

fn output(p: &mut Process, bytes: &[u8], ret: Ret, unicode: bool) -> Eterm {
    match ret {
        Ret::List => list_of(p, bytes, unicode),
        Ret::Iodata | Ret::Binary => heap::make_binary(p, bytes),
    }
}

pub fn replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    let opts = x.get(3).copied().unwrap_or(Eterm::NIL);
    let (ro, rest) = parse_run_opts(opts, true)?;
    if !matches!(ro.spec, CapSpec::All) {
        return Err(Exc::badarg());
    }
    let ret = ret_of(&rest)?;
    let c = pattern(x[1], &ro)?;
    let unicode = c.flags.unicode;
    let tmpl = parse_template(&text_bytes(x[2], unicode)?);
    crate::bif::charge(p, 10);
    let subj_t = x[0];
    let global_subject;
    let local_subject;
    let in_steps = matches!(c.engine, Engine::Steps(_));
    let (subj, found): (&[u8], Vec<Match>) = if ro.global || in_steps {
        let Some(st) = global_all(
            p,
            TRAP_RE_REPLACE,
            &c,
            || text_bytes(subj_t, unicode),
            ro.offset,
            ro.notempty,
            !ro.global,
        )?
        else {
            return Err(Exc::trap());
        };
        global_subject = st.subj;
        (&global_subject, st.found)
    } else {
        local_subject = text_bytes(subj_t, unicode)?;
        if ro.offset > local_subject.len() {
            return Err(Exc::badarg());
        }
        let m = next_match(&c, &local_subject, ro.offset, ro.notempty);
        (&local_subject, m.into_iter().collect())
    };
    let mut out = Vec::with_capacity(subj.len());
    let mut last = 0;
    for m in &found {
        let Some((s, e)) = m[0] else { continue };
        out.extend_from_slice(&subj[last..s]);
        // A template repeats what it names as often as it likes, for every match.
        let added = || {
            tmpl.iter().map(|piece| match piece {
                Piece::Lit(l) => l.len(),
                Piece::Group(g) => m.get(*g).copied().flatten().map_or(0, |(from, to)| to - from),
            })
        };
        if !scope::pass_wide(tmpl.len()) || in_steps && !scope::has_room(out.len() + added().sum::<usize>()) {
            break;
        }
        for piece in &tmpl {
            match piece {
                Piece::Lit(l) => out.extend_from_slice(l),
                Piece::Group(g) => {
                    if let Some(Some((gs, ge))) = m.get(*g) {
                        out.extend_from_slice(&subj[*gs..*ge]);
                    }
                }
            }
        }
        last = e;
    }
    out.extend_from_slice(&subj[last..]);
    if ret == Ret::Binary || ret == Ret::Iodata {
        return Ok(heap::make_binary_from_vec(p, out));
    }
    Ok(output(p, &out, ret, unicode))
}

pub fn split(p: &mut Process, x: &[Eterm]) -> BifResult {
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
    let c = pattern(x[1], &ro)?;
    let unicode = c.flags.unicode;
    let subj_t = x[0];
    let Some(st) = global_all(
        p,
        TRAP_RE_SPLIT,
        &c,
        || text_bytes(subj_t, unicode),
        ro.offset,
        ro.notempty,
        false,
    )?
    else {
        return Err(Exc::trap());
    };
    let subj = st.subj;
    let mut pieces: Vec<(usize, usize)> = Vec::new();
    let mut last = 0;
    for m in &st.found {
        if parts.is_some_and(|n| pieces.len() + 1 >= n) {
            break;
        }
        let Some((s, e)) = m[0] else { continue };
        if s == e && (s == 0 || s >= subj.len()) {
            continue; // empty matches at the ends do not split
        }
        pieces.push((last, s));
        last = e;
    }
    pieces.push((last, subj.len()));
    if trim {
        while pieces.last().is_some_and(|(s, e)| s == e) {
            pieces.pop();
        }
    }
    let items: Vec<Eterm> = pieces
        .iter()
        .take_while(|_| !scope::current().is_ending())
        .map(|(s, e)| output(p, &subj[*s..*e], ret, unicode))
        .collect();
    Ok(heap::make_list(p, &items))
}

/// `re:version/0`.
pub fn version(p: &mut Process, _: &[Eterm]) -> BifResult {
    // The PCRE2 release whose syntax and semantics the front end follows, in
    // `re:version/0`'s "MAJ.MIN YYYY-MM-DD" form.
    Ok(heap::make_binary(p, b"10.45 2025-02-05"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The match of `src` from each place of `subj` on, by the engines of the root scope and by
    /// those that stop.
    /// With `retry`, the match that is not empty and begins right there, where an empty one does.
    fn both_ways(src: &[u8], flags: Flags, subj: &[u8], notempty: bool, retry: bool) -> Option<[Vec<Option<Match>>; 2]> {
        let own = compile_src(src, flags).ok()?;
        let parsed = parse_pattern(src, flags).unwrap();
        let emitted = emit_pattern(&parsed).unwrap();
        let steps = Steps::new(&parsed, &emitted).unwrap_or_else(|e| panic!("{}: {}", String::from_utf8_lossy(src), e.0));
        let places = || {
            (0..=subj.len())
                .filter(|&at| !own.flags.unicode || at == subj.len() || subj[at] & 0xC0 != 0x80)
                .filter(|&at| !retry || next_match(&own, subj, at, false).is_some_and(|m| m[0] == Some((at, at))))
        };
        let found = |at| {
            let mut hunt = steps.hunt(&own, subj, at, notempty, retry);
            loop {
                if let Some(found) = steps.go_on(&mut hunt, &own, subj, &mut 3) {
                    let found = found.expect("not that many choices");
                    return found.filter(|m| !retry || m[0].is_some_and(|(s, _)| s == at));
                }
            }
        };
        let from = |at| match retry {
            true => retry_nonempty(&own, subj, at).filter(|m| m[0].is_some_and(|(s, e)| e > s)),
            false => next_match(&own, subj, at, notempty),
        };
        Some([places().map(from).collect(), places().map(found).collect()])
    }

    fn whole(found: Vec<Option<Match>>) -> Vec<Option<Match>> {
        found.into_iter().map(|m| m.map(|m| vec![m[0]])).collect()
    }

    fn assert_both_ways(src: &[u8], flags: Flags, subj: &[u8], groups: bool) -> bool {
        let mut compiled = false;
        for (notempty, retry) in [(false, false), (true, false), (false, true)] {
            if let Some(mut found) = both_ways(src, flags, subj, notempty, retry) {
                compiled = true;
                if !groups {
                    found = found.map(whole);
                }
                let [own, steps] = found;
                assert_eq!(steps, own, "{:?} on {:?}, notempty: {notempty}, retry: {retry}, {flags:?}", String::from_utf8_lossy(src), String::from_utf8_lossy(subj));
            }
        }
        compiled
    }

    #[test]
    fn a_global_search_finds_what_otp_finds_after_an_empty_match() {
        for (src, subj, expected) in [
            ("|a", "aab", &[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 3)][..]),
            ("a??", "xab", &[(0, 0), (1, 1), (1, 2), (2, 2), (3, 3)]),
            ("|ab", "aab", &[(0, 0), (1, 1), (1, 3), (3, 3)]),
            ("a??b?", "aab", &[(0, 0), (0, 1), (1, 1), (1, 3), (3, 3)]),
            (r"\b|a", "aab", &[(0, 0), (0, 1), (1, 2), (3, 3)]),
            ("(?=a)|a", "aab", &[(0, 0), (0, 1), (1, 1), (1, 2)]),
            (r"$|\n", "a\n", &[(1, 1), (1, 2), (2, 2)]),
            ("(?:|a)(?:|b)", "ab", &[(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)]),
        ] {
            let c = compile_src(src.as_bytes(), Flags::default()).unwrap();
            let subj = Arc::new(subj.as_bytes().to_vec());
            let mut st = GlobalState { subj, pos: 0, after_empty: false, found: Vec::new(), done: false, hunt: None };
            while !st.done {
                global_step(&c, &mut st, false);
            }
            let found: Vec<_> = st.found.iter().map(|m| m[0].unwrap()).collect();
            assert_eq!(found, expected, "{src}");
        }
    }

    #[test]
    fn searching_in_steps_finds_what_the_other_engines_find() {
        let patterns: &[&str] = &[
            "", "a", "abc", "a*", "a*?", "a+b", "a{2,3}", "a{2,3}?", "a{2}", "(a)|b", "(a|ab)(c|bcd)(d*)", "[a-c]+x", "[^a]", ".", ".*",
            "^a", "a$", r"\Aa|b\z", r"\bfoo\b", r"\Boo", r"\w+", r"\s+", r"\d{1,3}", r"(\w+)=\1", r"(?i)AbC", r"(?i:a)b", "(?=a)", "(?!a).",
            "a(?=b)", "a(?!b)", "(?<=a)b", "(?<!a)b", "(?<=a|bc)d", "(?<!a|bc)d", "(?>a+)b", "a++b", "a*+a", "(?>a|ab)c", "(a|b)*c", "(a*)*", "(a*)+",
            "(?:a*)*b", "(a|b)*?c", "(abc|)+", "(a)?b", "((a)|b)+", r"a\Kb", r"\Ga", "(?(1)a|b)", "(a)?(?(1)b|c)", r"\((?:[^()]++|(?R))*\)", "(a(?1)?b)",
            "(?|(a)|(b))c", r"x\Rz", "(?m)^b$", "(?s)a.b", "a.b", "(?x) a b # c", r"\Z", r"foo\Z", r"(a|b)(?1)", r"(?:a?){3}a{3}", "(?:a|b|c|d)+?d", "(a+|b+)+c",
            r"(?i)(ab)\1", "[[:alpha:]]+", r"[\w-]+@\w+", r"(?=(\w+))\1:", r"(?<n>a)\k<n>", "(?:(a)|b)(?(1)c|d)", "(a?)*?b", "(?:){3}a", "(a|b|){2,4}c", "a|", "|a",
            "(?:a{0,2}){2}b", "(?=a*b)a", r"(?<=\ba)b", "[a-z]{2,}?b", r"\x{e9}", "(?!)", "(*FAIL)|a", "x*(?!y)",
        ];
        let subjects: &[&str] = &[
            "", "a", "ab", "abc", "aaab", "aaaa", "abcabcabc", "foo bar foo", "ab=ab a=b", "abcd bcd", "((a)(b(c)))x", "aabb", "x\r\nz x\nz", "a\nb\n", "b\na",
            "ABab abAB", "foo\n", "a@b.c me-x@host", "word: word", "caab dcd", "  12 345", "bcbcbc",
        ];
        let mut compiled = 0;
        for src in patterns {
            for subj in subjects {
                for bits in [0, 2, 32, 32 | 1, 16] {
                    compiled += usize::from(assert_both_ways(src.as_bytes(), Flags::from_bits(bits), subj.as_bytes(), true));
                }
            }
        }
        assert!(compiled > 9_000, "{compiled}");
        for (src, unicode) in [(r"\w+", true), (r"(?i)\x{e9}+", true), ("é", true), ("[^é]+", true), (r"(?i)(é)\1", true), (r"(?<=é)x", true), (r"\x{e9}", false), (r"(?i)\x{e9}(?=x)", false)] {
            for ucp in [false, true] {
                let flags = Flags { unicode, ucp, ..Flags::default() };
                for subj in ["éÉx été", "Éé", "日本 x", "σς Σ"] {
                    assert_both_ways(src.as_bytes(), flags, subj.as_bytes(), true);
                }
                if !unicode {
                    assert_both_ways(src.as_bytes(), flags, b"a\xe9x\xc9x\xff", true);
                }
            }
        }
        for newline in [pcre::Newline::Cr, pcre::Newline::CrLf, pcre::Newline::AnyCrLf, pcre::Newline::Any, pcre::Newline::Nul] {
            for src in ["^.*$", "a$", "(?m)^b", "(?m)a$", r"a\Z"] {
                for subj in ["a\r\nb\r\n", "a\rb\r", "a\nb\n", "a\0b\0"] {
                    assert_both_ways(src.as_bytes(), Flags { newline, ..Flags::default() }, subj.as_bytes(), true);
                    assert_both_ways(src.as_bytes(), Flags { newline, firstline: true, ..Flags::default() }, subj.as_bytes(), true);
                }
            }
        }
    }

    #[test]
    fn searching_in_steps_finds_what_the_other_engines_find_for_any_pattern() {
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut random = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        fn pattern(random: &mut impl FnMut(usize) -> usize, depth: usize, out: &mut String) {
            let kinds = if depth == 0 { 6 } else { 16 };
            match random(kinds) {
                0..=2 => out.push(['a', 'b', 'c'][random(3)]),
                3 => out.push('.'),
                4 => out.push_str(["[ab]", "[^a]", r"\w", "b?", "^", "$"][random(6)]),
                5 => out.push_str([r"\b", "a*", "", "c+?", r"\G", "ab"][random(6)]),
                6..=8 => {
                    pattern(random, depth - 1, out);
                    pattern(random, depth - 1, out);
                }
                9 | 10 => {
                    out.push('(');
                    pattern(random, depth - 1, out);
                    out.push('|');
                    pattern(random, depth - 1, out);
                    out.push(')');
                }
                11..=13 => {
                    out.push_str(["(", "(?:"][random(2)]);
                    pattern(random, depth - 1, out);
                    out.push(')');
                    out.push_str(["*", "+", "?", "{2}", "{1,2}", "*?", "+?", "??", "{0,2}?"][random(9)]);
                }
                _ => {
                    out.push_str(["(?=", "(?!", "(?>", "(?<=", "(?<!"][random(5)]);
                    pattern(random, depth - 1, out);
                    out.push(')');
                }
            }
        }
        let mut compiled = 0;
        for _ in 0..3_000 {
            let mut src = String::new();
            pattern(&mut random, 3, &mut src);
            let subj: String = (0..random(9)).map(|_| ['a', 'b', 'c', '\n'][random(4)]).collect();
            compiled += usize::from(assert_both_ways(src.as_bytes(), Flags::default(), subj.as_bytes(), false));
        }
        assert!(compiled > 2_000, "{compiled}");
    }

    #[test]
    fn pattern_cache_reuses_byte_keys_within_each_flag_set() {
        let source = b"^beamrt_cache_test$";
        let exact = compile_src(source, Flags::default()).expect("valid pattern");
        let flags = Flags {
            caseless: true,
            ..Flags::default()
        };
        let insensitive = compile_src(source, flags).expect("valid pattern");
        let owned_source = source.to_vec();
        let cached = compile_src(&owned_source, flags).expect("cached pattern");
        assert!(Arc::ptr_eq(&insensitive, &cached));
        assert!(next_match(&exact, b"BEAMRT_CACHE_TEST", 0, false).is_none());
        assert!(next_match(&insensitive, b"BEAMRT_CACHE_TEST", 0, false).is_some());
    }

    #[test]
    fn perl_quoted_named_groups_and_k_backreferences_compile_like_pcre() {
        // earmark_parser's trailing-IAL regex (Elixir `~r<...>x`).
        let flags = Flags {
            extended: true,
            unicode: true,
            ..Flags::default()
        };
        let src = br" (?<!^)(?'ial'{: \s* [^}]+ \s* }) \s* \z ";
        let c = compile_src(src, flags).expect("(?'name'...) is valid PCRE");
        assert_eq!(c.names, vec![(b"ial".to_vec(), 1)]);
        let subj = b"# A classy headline{:.classy}";
        let m = next_match(&c, subj, 0, false).expect("trailing IAL match");
        assert_eq!(m[1].map(|(s, e)| &subj[s..e]), Some(&b"{:.classy}"[..]));
        // `\k'name'` and `\k{name}` back-references.
        for src in [&br"(?'w'\w+)=\k'w'"[..], &br"(?<w>\w+)=\k{w}"[..]] {
            let c = compile_src(src, Flags::default()).expect("named backref");
            assert_eq!(next_match(&c, b"ab=ab", 0, false).unwrap()[0], Some((0, 5)));
            assert!(next_match(&c, b"ab=cd", 0, false).is_none());
        }
        // Not a named group: `(?'` with an invalid name is left to the engine to reject.
        assert!(compile_src(br"(?'1x'a)", Flags::default()).is_err());
    }

    #[test]
    fn fancy_fallback_supports_lookaround_and_backreferences() {
        let flags = Flags {
            unicode: true,
            ..Flags::default()
        };
        let compiled = compile_src(br#"<a href="(?!#)([^"]*)""#, flags).expect("lookahead");
        let subj = br##"<a href="#toc">toc</a> <a href="https://example.com">ext</a>"##;
        let m = next_match(&compiled, subj, 0, false).expect("external link match");
        assert_eq!(
            m[0].map(|(s, e)| &subj[s..e]),
            Some(&br#"<a href="https://example.com""#[..])
        );
        assert_eq!(
            m[1].map(|(s, e)| &subj[s..e]),
            Some(&b"https://example.com"[..])
        );

        let backref = compile_src(br"(\w+)=\1", Flags::default()).expect("backref");
        let latin1 = b"\xff foo=foo bar=baz";
        let m2 = next_match(&backref, latin1, 0, false).expect("latin1 backref match");
        assert_eq!(m2[0].map(|(s, e)| &latin1[s..e]), Some(&b"foo=foo"[..]));
        // Without `unicode`, `\w`, `\s`, and `[\w]` stay strictly ASCII on latin-1 bytes.
        assert!(next_match(&backref, b"\xe9=\xe9", 0, false).is_none());
        let ws = compile_src(br"\s(?=a)", Flags::default()).expect("latin1 ws");
        assert!(next_match(&ws, b"\xa0a", 0, false).is_none());
        assert_eq!(next_match(&ws, b" a", 0, false).unwrap()[0], Some((0, 1)));
        let cls = compile_src(br"[\w]+(?==)", Flags::default()).expect("latin1 class");
        assert!(next_match(&cls, b"\xe9=", 0, false).is_none());
        assert_eq!(next_match(&cls, b"ab=", 0, false).unwrap()[0], Some((0, 2)));
        // As in PCRE, `\w` is ASCII-only even with `unicode` unless `ucp` is given.
        let uni_backref = compile_src(br"(\w+)=\1", flags).expect("unicode backref");
        let uni_subj = "é=é".as_bytes();
        assert!(next_match(&uni_backref, uni_subj, 0, false).is_none());
        let ucp = Flags { ucp: true, ..flags };
        let ucp_backref = compile_src(br"(\w+)=\1", ucp).expect("ucp backref");
        assert_eq!(
            next_match(&ucp_backref, uni_subj, 0, false).unwrap()[0],
            Some((0, uni_subj.len()))
        );

        assert!(compile_src(b"(unclosed", Flags::default()).is_err());
    }

    /// PCRE semantics through the front end; expectations are OTP 29's results.
    /// A long pattern is imported as it is compiled, one phase in a turn; what comes of it matches.
    #[test]
    #[cfg(not(target_arch = "wasm32"))]
    fn a_long_pattern_is_imported_in_slices() {
        crate::scope::testing::owner(|h| {
            let wait = |h: &mut crate::process::Proc, f: fn(&mut Process, &[Eterm]) -> BifResult, args: &[Eterm]| {
                let mut turns = 1;
                loop {
                    match f(h.process(), args) {
                        Err(e) if e.is_trap() => h.yield_now(),
                        answer => return (turns, answer.ok()),
                    }
                    turns += 1;
                }
            };
            let text = h.binary(&[&b"a|".repeat(1000)[..], b"(b+)c"].concat());
            let options = h.list(&[a("export")]);
            let exported = wait(h, compile, &[text, options]).1.unwrap().tuple_elems()[1];
            let own = exported.tuple_elems();
            // As OTP reads it: an encoding it does not know is passed over for the source.
            let mut header = crate::binary::to_bytes(own[1]);
            header[12] = 0;
            let header = h.binary(&header);
            let source = h.binary(&[&b"d|".repeat(1000)[..], b"(b+)c"].concat());
            let other = h.tuple(&[own[0], header, source, own[3], Eterm::NIL]);
            let subject = h.binary(b"xbbc");
            for exported in [exported, other] {
                let (turns, imported) = wait(h, import, &[exported]);
                // One that was compiled before is found.
                assert!(turns > 1 || exported != other);
                let found = wait(h, run, &[subject, imported.unwrap()]).1.unwrap();
                assert_eq!(found.to_string(), "{match,[{1,3},{1,2}]}");
            }
            let bad = h.binary(&[&b"a|".repeat(1000)[..], b"("].concat());
            let bad = h.tuple(&[own[0], header, bad, own[3], Eterm::NIL]);
            assert!(wait(h, import, &[bad]).1.is_none());
            let long = h.binary(&vec![b'a'; pcre::MAX_SOURCE + 1]);
            let long = h.tuple(&[own[0], header, long, own[3], Eterm::NIL]);
            assert_eq!(wait(h, import, &[long]), (1, None));
        });
    }

    #[test]
    fn pcre_front_end_matches_otp() {
        let nl = |n| Flags {
            newline: n,
            ..Flags::default()
        };
        let uni = Flags {
            unicode: true,
            ..Flags::default()
        };
        // (pattern, flags, subject, whole-match span or None for nomatch)
        type Case<'a> = (&'a [u8], Flags, &'a [u8], Option<(usize, usize)>);
        let cases: Vec<Case<'_>> = vec![
            (
                b"abcd$",
                nl(pcre::Newline::CrLf),
                b"abcdABCabcd\r\n",
                Some((7, 11)),
            ),
            (b"abcd$", nl(pcre::Newline::CrLf), b"abcdABCabcd\r", None),
            (b"abcd$", nl(pcre::Newline::CrLf), b"abcdABCabcd\n", None),
            (
                b"abcd$",
                nl(pcre::Newline::AnyCrLf),
                b"abcdABCabcd\r",
                Some((7, 11)),
            ),
            (b"abcd$", nl(pcre::Newline::Cr), b"abcdABCabcd\r\n", None),
            (
                b"abcd.*D",
                nl(pcre::Newline::Cr),
                b"abcdABCabcABC\nD",
                Some((0, 15)),
            ),
            (
                b"abcd.*D",
                Flags::default(),
                b"abcdABCabcABC\rD",
                Some((0, 15)),
            ),
            (b"(abc)\\223", Flags::default(), b"abc\x93", Some((0, 4))),
            (b"(abc)\\123", Flags::default(), b"abcS", Some((0, 4))),
            (b"^[A\\8B\\9C]+$", Flags::default(), b"A8B9C", Some((0, 5))),
            (
                b"\\((?:[^()]|(?R))*\\)",
                Flags::default(),
                b"(a(b)c)",
                Some((0, 7)),
            ),
            (b"(?|(a)|(b))c", Flags::default(), b"bc", Some((0, 2))),
            (b"\\h\\v", Flags::default(), b" \n", Some((0, 2))),
            (b"a\\Rb", Flags::default(), b"a\r\nb", Some((0, 4))),
            (b"\\Ga", Flags::default(), b"a", Some((0, 1))),
            (
                b"\\bfoo\\b(?!x)",
                Flags::default(),
                b"a foo b",
                Some((2, 5)),
            ),
            (b"\\bfoo\\b(?!x)", uni, b"a foo b", Some((2, 5))),
            (
                br"\A\b_((?:__|[\s\S])+?)_\b|^\*((?:\*\*|[\s\S])+?)\*(?!\*)",
                Flags::default(),
                b"*em*",
                Some((0, 4)),
            ),
            (b"\\w", uni, "\u{e5}".as_bytes(), None),
        ];
        for (pat, flags, subj, want) in cases {
            let c = compile_src(pat, flags).unwrap_or_else(|e| {
                panic!("{} failed to compile: {e:?}", String::from_utf8_lossy(pat))
            });
            let got = next_match(&c, subj, 0, false).and_then(|m| m[0]);
            assert_eq!(got, want, "pattern {}", String::from_utf8_lossy(pat));
        }
        // After an empty global match PCRE retries non-empty at the same position.
        let lazy = compile_src(b".*?", Flags::default()).expect("lazy");
        let mut st = GlobalState {
            subj: Arc::new(b"abc".to_vec()),
            pos: 0,
            after_empty: false,
            found: Vec::new(),
            done: false,
            hunt: None,
        };
        global_step(&lazy, &mut st, false);
        let spans: Vec<_> = st.found.iter().map(|m| m[0]).collect();
        assert_eq!(
            spans,
            [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)].map(Some)
        );
        // PCRE keeps the captures of the final empty loop iteration.
        let c = compile_src(b"(abc|)+", Flags::default()).expect("empty iteration");
        let m = next_match(&c, b"abcabcabc", 0, false).expect("match");
        assert_eq!((m[0], m[1]), (Some((0, 9)), Some((9, 9))));
        let c = compile_src(b"(a|b)+c", Flags::default()).expect("plain loop");
        let m = next_match(&c, b"abc", 0, false).expect("match");
        assert_eq!(m[1], Some((1, 2)));
        // Nested rewrites and nested assertion conditions stay bounded (< 200-byte
        // patterns that used to expand exponentially).
        let started = std::time::Instant::now();
        let loops = format!("{}{}", "(".repeat(40), ")*".repeat(40));
        assert!(compile_src(loops.as_bytes(), Flags::default()).is_ok());
        let mut cond = String::from("a");
        for _ in 0..40 {
            cond = format!("(?(?={cond})b|c)");
        }
        let e = compile_src(cond.as_bytes(), Flags::default())
            .err()
            .expect("too large");
        assert!(e.0.contains("too large"), "{e:?}");
        // 120 nested capturing nullable loops around a ~4 KB nullable body: the copies
        // are charged before they are made, class items by their count.
        let class = format!(
            "{}[{}]?{}",
            "(".repeat(120),
            "a".repeat(4000),
            ")*".repeat(120)
        );
        let e =
            pcre::parse(class.as_bytes(), Flags::default().pcre_options()).expect_err("too large");
        assert!(e.msg.contains("too large"), "{e:?}");
        let deep = format!(
            "{}(?:{})?{}",
            "(".repeat(120),
            "a".repeat(4000),
            ")*".repeat(120)
        );
        let e = compile_src(deep.as_bytes(), Flags::default())
            .err()
            .expect("too large");
        assert!(e.0.contains("too large"), "{e:?}");
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
        // A retry whose engine match is non-empty but whose PCRE match is empty (the
        // final newline `$`/`\Z` leave out) must not count as the non-empty retry.
        let z = compile_src(b"\\Z", Flags::default()).expect("\\Z");
        let mut st = GlobalState {
            subj: Arc::new(b"\n".to_vec()),
            pos: 0,
            after_empty: false,
            found: Vec::new(),
            done: false,
            hunt: None,
        };
        for _ in 0..4 {
            if st.done {
                break;
            }
            global_step(&z, &mut st, false);
        }
        assert!(st.done);
        let spans: Vec<_> = st.found.iter().map(|m| m[0]).collect();
        assert_eq!(spans, [Some((0, 0)), Some((1, 1))]);
        // Subroutine calls restore the caller's captures (PCRE), recursion works.
        let c = compile_src(b"(a|b)(?1)", Flags::default()).expect("call");
        let m = next_match(&c, b"ab", 0, false).expect("match");
        assert_eq!(m[1], Some((0, 1)));
        // Constructs the engines cannot run like PCRE do not compile.
        for pat in [
            &b"\\X"[..],
            b"a(*SKIP)(*FAIL)|b",
            b"a(*ACCEPT)b",
            b"a(?C1)b",
            b"(?(R)a|b)",
        ] {
            assert!(
                compile_src(pat, Flags::default()).is_err(),
                "{}",
                String::from_utf8_lossy(pat)
            );
        }
        // Error offsets point into the pattern.
        assert_eq!(
            compile_src(b"ab(c", Flags::default()).err().map(|e| e.0),
            Some("missing closing parenthesis".to_string())
        );
    }
}
