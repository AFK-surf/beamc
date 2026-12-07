//! `re`: OTP's regular expression BIFs (`re:compile/1,2`, `re:run/2,3`, `re:replace/3,4`,
//! `re:split/2,3`, `re:version/0`) on pure-Rust regex engines (`regex::bytes` fast path with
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

use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::nif::builtin::MagicRef;
use crate::process::{Process, Trap};
use crate::term::Eterm;
use regex::bytes::{Regex, RegexBuilder};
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
                // Accepted, no effect on this engine (or PCRE defaults it already has).
                "never_utf" | "ucp" | "dollar_endonly" | "firstline" | "dupnames"
                | "no_start_optimize" | "bsr_anycrlf" | "bsr_unicode" | "optimize" => {}
                _ => return Ok(false),
            }
            return Ok(true);
        }
        Ok(o.is_tuple() && o.tuple_elems().len() == 2 && o.tuple_elems()[0] == a("newline"))
    }
}

enum Engine {
    Fast(Regex),
    Fancy(fancy_regex::Regex),
}

struct Compiled {
    engine: Engine,
    flags: Flags,
    /// Capture groups (without group 0).
    groups: usize,
    names: Vec<(Vec<u8>, usize)>,
    final_newline: bool,
}

type PatternBucket = HashMap<Vec<u8>, Arc<Compiled>>;

struct PatternCache {
    buckets: [Option<PatternBucket>; 256],
    len: usize,
}

fn cache() -> &'static Mutex<PatternCache> {
    static C: OnceLock<Mutex<PatternCache>> = OnceLock::new();
    C.get_or_init(|| {
        Mutex::new(PatternCache {
            buckets: std::array::from_fn(|_| None),
            len: 0,
        })
    })
}

/// Pattern text for the `regex` crate: the compile flags as inline flags, PCRE's `\Q...\E`
/// quoting and `\h`/`\H` rewritten; without `unicode` every non-ASCII pattern byte becomes
/// `\xNN` (one latin-1 subject byte), with `unicode` the source must be UTF-8.
fn translate(src: &[u8], f: &Flags) -> Result<(String, bool), String> {
    let mut out = String::with_capacity(src.len() + 16);
    for (on, flag) in [
        (f.caseless, "(?i)"),
        (f.multiline, "(?m)"),
        (f.dotall, "(?s)"),
        (f.extended, "(?x)"),
        (f.ungreedy, "(?U)"),
    ] {
        if on {
            out.push_str(flag);
        }
    }
    let chars: Vec<char> = if f.unicode {
        std::str::from_utf8(src)
            .map_err(|_| "invalid UTF-8 string".to_string())?
            .chars()
            .collect()
    } else {
        src.iter().map(|&b| b as char).collect()
    };
    let push = |out: &mut String, c: char, literal: bool| {
        let escape_byte = !f.unicode && !c.is_ascii();
        let quoted_meta = literal && c.is_ascii() && !c.is_ascii_alphanumeric() && c != '_';
        if escape_byte || quoted_meta {
            out.push_str(&format!("\\x{:02X}", c as u32));
        } else {
            out.push(c);
        }
    };
    let mut i = 0;
    let mut class_start = None;
    let mut extended = f.extended;
    let mut groups = Vec::new();
    let mut final_newline = false;
    while i < chars.len() {
        let c = chars[i];
        if c == '\\' && i + 1 < chars.len() {
            match chars[i + 1] {
                'Q' => {
                    let mut j = i + 2;
                    while j < chars.len() && !(chars[j] == '\\' && chars.get(j + 1) == Some(&'E')) {
                        push(&mut out, chars[j], true);
                        j += 1;
                    }
                    i = (j + 2).min(chars.len().max(j));
                    continue;
                }
                'E' => {}
                // `\k'name'` / `\k{name}` back-references: `\k<name>` for the engine.
                'k' if matches!(chars.get(i + 2), Some('\'') | Some('{')) => {
                    let close = if chars[i + 2] == '\'' { '\'' } else { '}' };
                    if let Some(len) = chars[i + 3..].iter().position(|&ch| ch == close) {
                        out.push_str("\\k<");
                        out.extend(&chars[i + 3..i + 3 + len]);
                        out.push('>');
                        i += 3 + len + 1;
                        continue;
                    }
                    out.push_str("\\k");
                }
                'h' => out.push_str("[ \\t]"),
                'H' => out.push_str("[^ \\t]"),
                'Z' if class_start.is_none() && groups.is_empty() && i + 2 == chars.len() => {
                    // A terminal PCRE assertion also matches before the final LF.
                    // Record that LF separately so its bytes stay outside the match.
                    out.push_str("(\\n?)\\z");
                    final_newline = true;
                }
                n => {
                    out.push('\\');
                    push(&mut out, n, false);
                }
            }
            i += 2;
            continue;
        }
        if let Some(start) = class_start {
            if c == '[' {
                if let Some(len) = posix_class_len(&chars[i..]) {
                    out.extend(&chars[i..i + len]);
                    i += len;
                    continue;
                }
                // PCRE treats an opening bracket inside a class as a literal.
                out.push('\\');
            } else if c == ']' {
                if i == start {
                    out.push('\\');
                } else {
                    class_start = None;
                }
            }
        } else if c == '[' {
            class_start = Some(i + 1 + usize::from(chars.get(i + 1) == Some(&'^')));
        } else if c == '#' && extended {
            while i < chars.len() && chars[i] != '\n' {
                push(&mut out, chars[i], false);
                i += 1;
            }
            continue;
        } else if c == '(' {
            // PCRE's Perl-style `(?'name'...)` named group: the regex engine only knows
            // `(?<name>...)`.
            if let Some(name_len) = quoted_group_name(&chars[i..]) {
                groups.push(extended);
                out.push_str("(?<");
                out.extend(&chars[i + 3..i + 3 + name_len]);
                out.push('>');
                i += 3 + name_len + 1;
                continue;
            }
            if let Some((len, scoped, mode)) = inline_extended(&chars[i..], extended) {
                if scoped {
                    groups.push(extended);
                }
                extended = mode;
                out.extend(&chars[i..i + len]);
                i += len;
                continue;
            }
            groups.push(extended);
        } else if c == ')' {
            extended = groups.pop().unwrap_or(extended);
        }
        push(&mut out, c, false);
        i += 1;
    }
    Ok((out, final_newline))
}

/// Length of `name` when `chars` starts with a PCRE `(?'name'` group opener.
fn quoted_group_name(chars: &[char]) -> Option<usize> {
    if chars.len() < 4 || chars[..3] != ['(', '?', '\''] {
        return None;
    }
    let len = chars[3..].iter().position(|&c| c == '\'')?;
    let name = &chars[3..3 + len];
    let valid = !name.is_empty()
        && !name[0].is_ascii_digit()
        && name.iter().all(|c| c.is_ascii_alphanumeric() || *c == '_');
    valid.then_some(len)
}

// An inline flag group can change extended mode for its own subexpression or
// for the rest of the enclosing group. Brackets inside its comments are text.
fn inline_extended(chars: &[char], mut extended: bool) -> Option<(usize, bool, bool)> {
    if !chars.starts_with(&['(', '?']) {
        return None;
    }
    let mut enable = true;
    for (i, flag) in chars.iter().enumerate().skip(2) {
        match flag {
            'x' => extended = enable,
            '-' => enable = false,
            'i' | 'm' | 's' | 'U' | 'u' | 'R' => {}
            ':' | ')' if i > 2 => return Some((i + 1, *flag == ':', extended)),
            _ => return None,
        }
    }
    None
}

fn posix_class_len(chars: &[char]) -> Option<usize> {
    if !chars.starts_with(&['[', ':']) {
        return None;
    }
    let start = 2 + usize::from(chars.get(2) == Some(&'^'));
    let len = chars[start..]
        .iter()
        .position(|c| !c.is_ascii_alphabetic())?;
    let end = start + len;
    (len > 0 && chars.get(end..end + 2) == Some(&[':', ']'])).then_some(end + 2)
}

/// `fancy-regex` does not support `(?-u)` on UTF-8 strings; in latin-1 mode
/// (`!flags.unicode`), rewrite PCRE ASCII character-class shorthands so non-ASCII
/// bytes mapped to U+0080..=U+00FF do not match Unicode `\w`, `\d`, or `\s`.
fn ascii_classes_for_fancy(pat: &str, init_extended: bool) -> String {
    let chars: Vec<char> = pat.chars().collect();
    let mut out = String::with_capacity(pat.len() + 32);
    let mut i = 0;
    let mut class_start: Option<usize> = None;
    let mut extended = init_extended;
    let mut groups: Vec<bool> = Vec::new();
    while i < chars.len() {
        let c = chars[i];
        if c == '\\' && i + 1 < chars.len() {
            let next = chars[i + 1];
            let repl = if class_start.is_some() {
                match next {
                    'w' => Some("0-9A-Za-z_"),
                    'W' => Some(r"\x00-\x2F\x3A-\x40\x5B-\x5E\x60\x7B-\xFF"),
                    'd' => Some("0-9"),
                    'D' => Some(r"\x00-\x2F\x3A-\xFF"),
                    's' => Some(r" \t\n\x0C\r"),
                    'S' => Some(r"\x00-\x08\x0E-\x1F\x21-\xFF"),
                    _ => None,
                }
            } else {
                match next {
                    'w' => Some("[0-9A-Za-z_]"),
                    'W' => Some("[^0-9A-Za-z_]"),
                    'd' => Some("[0-9]"),
                    'D' => Some("[^0-9]"),
                    's' => Some(r"[ \t\n\x0C\r]"),
                    'S' => Some(r"[^ \t\n\x0C\r]"),
                    _ => None,
                }
            };
            if let Some(r) = repl {
                out.push_str(r);
            } else {
                out.push('\\');
                out.push(next);
            }
            i += 2;
            continue;
        }
        if let Some(start) = class_start {
            if c == '[' {
                if let Some(len) = posix_class_len(&chars[i..]) {
                    out.extend(&chars[i..i + len]);
                    i += len;
                    continue;
                }
            } else if c == ']' && i != start {
                class_start = None;
            }
        } else if c == '[' {
            class_start = Some(i + 1 + usize::from(chars.get(i + 1) == Some(&'^')));
        } else if c == '#' && extended {
            while i < chars.len() && chars[i] != '\n' {
                out.push(chars[i]);
                i += 1;
            }
            continue;
        } else if c == '(' {
            if let Some((len, scoped, mode)) = inline_extended(&chars[i..], extended) {
                if scoped {
                    groups.push(extended);
                }
                extended = mode;
                out.extend(&chars[i..i + len]);
                i += len;
                continue;
            }
            groups.push(extended);
        } else if c == ')' {
            extended = groups.pop().unwrap_or(extended);
        }
        out.push(c);
        i += 1;
    }
    out
}

fn compile_src(src: &[u8], flags: Flags) -> Result<Arc<Compiled>, String> {
    let bucket = usize::from(flags.bits());
    if let Some(c) = cache().lock().unwrap_or_else(|e| e.into_inner()).buckets[bucket]
        .as_ref()
        .and_then(|patterns| patterns.get(src))
    {
        return Ok(Arc::clone(c));
    }
    let (text, final_newline) = translate(src, &flags)?;
    let (engine, groups, mut names) = match RegexBuilder::new(&text)
        .unicode(flags.unicode)
        .size_limit(64 << 20)
        .build()
    {
        Ok(re) => {
            let groups = re.captures_len() - 1 - usize::from(final_newline);
            let names: Vec<_> = re
                .capture_names()
                .enumerate()
                .filter_map(|(i, n)| n.map(|n| (n.as_bytes().to_vec(), i)))
                .collect();
            (Engine::Fast(re), groups, names)
        }
        Err(regex::Error::Syntax(_)) => {
            let fancy_text = if flags.unicode {
                Cow::Borrowed(text.as_str())
            } else {
                Cow::Owned(ascii_classes_for_fancy(&text, flags.extended))
            };
            let re = fancy_regex::RegexBuilder::new(&fancy_text)
                .delegate_size_limit(64 << 20)
                .build()
                .map_err(|e| format!("{e}"))?;
            let groups = re.captures_len() - 1 - usize::from(final_newline);
            let names: Vec<_> = re
                .capture_names()
                .enumerate()
                .filter_map(|(i, n)| n.map(|n| (n.as_bytes().to_vec(), i)))
                .collect();
            (Engine::Fancy(re), groups, names)
        }
        Err(regex::Error::CompiledTooBig(_)) => {
            return Err("regular expression is too large".to_string());
        }
        Err(_) => return Err("invalid regular expression".to_string()),
    };
    names.sort();
    let c = Arc::new(Compiled {
        engine,
        flags,
        groups,
        names,
        final_newline,
    });
    let mut g = cache().lock().unwrap_or_else(|e| e.into_inner());
    // Another scheduler may have compiled the same pattern while we built it.
    if let Some(existing) = g.buckets[bucket]
        .as_ref()
        .and_then(|patterns| patterns.get(src))
    {
        return Ok(Arc::clone(existing));
    }
    if g.len > 4096 {
        g.buckets.fill_with(|| None);
        g.len = 0;
    }
    g.buckets[bucket]
        .get_or_insert_with(HashMap::new)
        .insert(src.to_vec(), Arc::clone(&c));
    g.len += 1;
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
fn pattern(re: Eterm, extra: Flags) -> Result<Arc<Compiled>, Exc> {
    if let Some(c) = from_mp(re) {
        return Ok(c);
    }
    let src = text_bytes(re, extra.unicode)?;
    compile_src(&src, extra).map_err(|_| Exc::badarg())
}

// ------------------------------------------------------------------------------------------
// re:compile/1,2
// ------------------------------------------------------------------------------------------

const EXPORT_HEADER: &[u8; 8] = b"re-PCRE2";
const PCRE2_EXPORT_VERSION: u8 = 1;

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
    // Version 0 asks OTP to compile the original source. The serialized PCRE
    // section is only used when importer and exporter support the same format.
    let mut header = [0; 14];
    header[..8].copy_from_slice(EXPORT_HEADER);
    header[13] = u8::from(flags.unicode);
    let header = heap::make_binary(p, &header);
    let source = heap::make_binary(p, src);
    let encoded = heap::make_binary(p, &[]);
    heap::make_tuple(
        p,
        &[a("re_exported_pattern"), header, source, opts, encoded],
    )
}

/// Imports OTP's portable regex representation through its source fallback.
pub fn import(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_tuple() {
        return Err(Exc::badarg());
    }
    let [tag, header, source, opts, encoded] = x[0].tuple_elems() else {
        return Err(Exc::badarg());
    };
    if *tag != a("re_exported_pattern") || !header.is_binary() || !source.is_binary() {
        return Err(Exc::badarg());
    }
    let header = crate::binary::borrow_or_pack(*header);
    if header.len() < 14 || !header.starts_with(EXPORT_HEADER) {
        return Err(Exc::badarg());
    }
    if header[12] == PCRE2_EXPORT_VERSION {
        if !encoded.is_binary() {
            return Err(Exc::badarg());
        }
        let encoded = crate::binary::borrow_or_pack(*encoded);
        let checksum = u32::from_be_bytes([header[8], header[9], header[10], header[11]]);
        if crate::bif_apps::crc32_update(0, &encoded) != checksum {
            return Err(Exc::badarg());
        }
    }
    let (flags, _) = compile_flags(*opts)?;
    let source = text_bytes(*source, flags.unicode)?;
    let compiled = compile_src(&source, flags).map_err(|_| Exc::badarg())?;
    make_mp(p, compiled)
}

pub fn compile(p: &mut Process, x: &[Eterm]) -> BifResult {
    let opts = x.get(1).copied().unwrap_or(Eterm::NIL);
    let (flags, export) = compile_flags(opts)?;
    let src = text_bytes(x[0], flags.unicode)?;
    match compile_src(&src, flags) {
        Ok(c) => {
            let mp = if export {
                export_pattern(p, &src, opts, flags)
            } else {
                make_mp(p, c)?
            };
            Ok(heap::make_tuple(p, &[a("ok"), mp]))
        }
        Err(msg) => {
            let m = heap::make_charlist(p, &msg);
            let err = heap::make_tuple(p, &[m, Eterm::small(0)]);
            Ok(heap::make_tuple(p, &[a("error"), err]))
        }
    }
}

pub fn inspect(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[1] != a("namelist") {
        return Err(Exc::badarg());
    }
    let compiled = from_mp(x[0]).ok_or_else(Exc::badarg)?;
    let names: Vec<_> = compiled
        .names
        .iter()
        .map(|(name, _)| heap::make_binary(p, name))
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
}

fn parse_run_opts(opts: Eterm, allow_replace: bool) -> Result<(RunOpts, Vec<Eterm>), Exc> {
    let mut r = RunOpts {
        flags: Flags::default(),
        global: false,
        offset: 0,
        notempty: false,
        spec: CapSpec::All,
        ty: CapType::Index,
    };
    let mut rest = Vec::new();
    if opts.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    for o in opts.list_iter() {
        if r.flags.apply(o)? {
            continue;
        }
        if o.is_atom() {
            match atom_name(o) {
                "global" => r.global = true,
                "notempty" | "notempty_atstart" => r.notempty = true,
                "notbol" | "noteol" | "report_errors" => {}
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

/// Group numbers selected by the capture spec (`None` = never set).
fn groups_of(spec: &CapSpec, c: &Compiled, named: &[Eterm]) -> Vec<Option<usize>> {
    match spec {
        CapSpec::All => (0..=c.groups).map(Some).collect(),
        CapSpec::AllButFirst => (1..=c.groups).map(Some).collect(),
        CapSpec::First => vec![Some(0)],
        CapSpec::None => Vec::new(),
        CapSpec::AllNames => c.names.iter().map(|(_, i)| Some(*i)).collect(),
        CapSpec::List(v) => {
            let mut names = named.iter();
            v.iter()
                .map(|g| match g {
                    Some(i) => Some(*i).filter(|i| *i <= c.groups),
                    None => {
                        let n = names.next()?;
                        let name = if n.is_atom() {
                            Cow::Borrowed(atom_name(*n).as_bytes())
                        } else {
                            text_bytes(*n, true).ok()?
                        };
                        c.names
                            .iter()
                            .find(|(k, _)| k.as_slice() == name.as_ref())
                            .map(|(_, i)| *i)
                    }
                })
                .collect()
        }
    }
}

/// One match: `(start, end)` of each group (`None` = unset).
type Match = Vec<Option<(usize, usize)>>;

/// Finds the next match at or after `pos`; `notempty` forbids an empty match there
/// (PCRE's retry after an empty global match).
fn next_match(c: &Compiled, subj: &[u8], pos: usize, notempty: bool) -> Option<Match> {
    match &c.engine {
        Engine::Fast(re) => next_match_fast(c, re, subj, pos, notempty),
        Engine::Fancy(re) => next_match_fancy(c, re, subj, pos, notempty),
    }
}

fn next_match_fast(
    c: &Compiled,
    re: &Regex,
    subj: &[u8],
    pos: usize,
    notempty: bool,
) -> Option<Match> {
    let mut at = pos;
    let mut locs = re.capture_locations();
    while at <= subj.len() {
        let m = re.captures_read_at(&mut locs, subj, at)?;
        if c.flags.anchored && m.start() != pos {
            return None;
        }
        let end = if c.final_newline {
            locs.get(c.groups + 1).map_or(m.end(), |(start, _)| start)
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
                .chain((1..=c.groups).map(|i| locs.get(i)))
                .collect(),
        );
    }
    None
}

fn next_match_fancy(
    c: &Compiled,
    re: &fancy_regex::Regex,
    subj: &[u8],
    pos: usize,
    notempty: bool,
) -> Option<Match> {
    if c.flags.unicode || subj.is_ascii() {
        let text = std::str::from_utf8(subj).ok()?;
        let mut at = pos;
        while at <= text.len() {
            if !text.is_char_boundary(at) {
                return None;
            }
            let caps = re.captures_from_pos(text, at).ok()??;
            let m = caps.get(0)?;
            if c.flags.anchored && m.start() != pos {
                return None;
            }
            let end = if c.final_newline {
                caps.get(c.groups + 1).map_or(m.end(), |g| g.start())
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
                    .chain((1..=c.groups).map(|i| caps.get(i).map(|g| (g.start(), g.end()))))
                    .collect(),
            );
        }
        return None;
    }

    // Latin-1 subject with non-ASCII bytes: map each byte 0..=255 to char U+0000..=U+00FF.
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
        let caps = re.captures_from_pos(&text, byte_to_utf8[at]).ok()??;
        let m = caps.get(0)?;
        let start = to_byte(m.start())?;
        if c.flags.anchored && start != pos {
            return None;
        }
        let end_u = if c.final_newline {
            caps.get(c.groups + 1).map_or(m.end(), |g| g.start())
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
        let mut groups = Vec::with_capacity(c.groups + 1);
        groups.push(Some((start, end)));
        for i in 1..=c.groups {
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
            match next_match(c, &subj, st.pos, true) {
                Some(m) if m[0].map(|g| g.0) == Some(st.pos) => Some(m),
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

const TRAP_RE_RUN: usize = 0x7e_0001;
const TRAP_RE_REPLACE: usize = 0x7e_0002;
const TRAP_RE_SPLIT: usize = 0x7e_0003;

fn take_state(p: &mut Process, id: usize) -> Option<Box<GlobalState>> {
    match p.trap.take() {
        Some(t) if t.bif == id => t.state.downcast::<GlobalState>().ok(),
        other => {
            p.trap = other;
            None
        }
    }
}

/// Runs a global search with traps: `Ok(None)` means "yielded, call again".
fn global_all(
    p: &mut Process,
    id: usize,
    c: &Compiled,
    subj: impl FnOnce() -> Result<Cow<'static, [u8]>, Exc>,
    offset: usize,
    notempty: bool,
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
            }
        }
    };
    global_step(c, &mut st, notempty);
    if !st.done {
        p.trap = Some(Trap {
            bif: id,
            state: Box::new(st),
        });
        return Err(Exc::trap());
    }
    Ok(Some(st))
}

fn capture_term(
    p: &mut Process,
    subj: &[u8],
    m: &Match,
    groups: &[Option<usize>],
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
            .position(|g| g.is_some_and(|i| i > last_set))
            .unwrap_or(groups.len());
        &groups[..keep]
    } else {
        groups
    };
    let items: Vec<Eterm> = groups
        .iter()
        .map(|g| {
            let span = g.and_then(|i| m.get(i).copied().flatten());
            match (ty, span) {
                (CapType::Index, Some((s, e))) => {
                    heap::make_tuple(p, &[Eterm::small(s as i64), Eterm::small((e - s) as i64)])
                }
                (CapType::Index, None) => heap::make_tuple(p, &[Eterm::small(-1), Eterm::small(0)]),
                (CapType::Binary, s) => {
                    let (s, e) = s.unwrap_or((0, 0));
                    heap::make_binary(p, &subj[s..e])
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
    if unicode {
        match std::str::from_utf8(b) {
            Ok(s) => heap::make_charlist(p, s),
            Err(_) => heap::make_bytelist(p, b),
        }
    } else {
        heap::make_bytelist(p, b)
    }
}

pub fn run(p: &mut Process, x: &[Eterm]) -> BifResult {
    let opts = x.get(2).copied().unwrap_or(Eterm::NIL);
    NAMED.with(|c| c.borrow_mut().clear());
    let (ro, _) = parse_run_opts(opts, false)?;
    let named: Vec<Eterm> = NAMED.with(|c| std::mem::take(&mut *c.borrow_mut()));
    let c = pattern(x[1], ro.flags)?;
    let unicode = c.flags.unicode;
    let groups = groups_of(&ro.spec, &c, &named);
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
        )?
        else {
            return Err(Exc::trap());
        };
        if st.found.is_empty() {
            return Ok(a("nomatch"));
        }
        if ro.spec == CapSpec::None {
            return Ok(a("match"));
        }
        let all: Vec<Eterm> = st
            .found
            .iter()
            .map(|m| capture_term(p, &st.subj, m, &groups, &ro.spec, ro.ty, unicode))
            .collect();
        let l = heap::make_list(p, &all);
        return Ok(heap::make_tuple(p, &[a("match"), l]));
    }
    let subj = text_bytes(x[0], unicode)?;
    if ro.offset > subj.len() {
        return Err(Exc::badarg());
    }
    match next_match(&c, &subj, ro.offset, ro.notempty) {
        None => Ok(a("nomatch")),
        Some(_) if ro.spec == CapSpec::None => Ok(a("match")),
        Some(m) => {
            let t = capture_term(p, &subj, &m, &groups, &ro.spec, ro.ty, unicode);
            Ok(heap::make_tuple(p, &[a("match"), t]))
        }
    }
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
    let c = pattern(x[1], ro.flags)?;
    let unicode = c.flags.unicode;
    let tmpl = parse_template(&text_bytes(x[2], unicode)?);
    crate::bif::charge(p, 10);
    let subj_t = x[0];
    let global_subject;
    let local_subject;
    let (subj, found): (&[u8], Vec<Match>) = if ro.global {
        let Some(st) = global_all(
            p,
            TRAP_RE_REPLACE,
            &c,
            || text_bytes(subj_t, unicode),
            ro.offset,
            ro.notempty,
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
    let c = pattern(x[1], ro.flags)?;
    let unicode = c.flags.unicode;
    let subj_t = x[0];
    let Some(st) = global_all(
        p,
        TRAP_RE_SPLIT,
        &c,
        || text_bytes(subj_t, unicode),
        ro.offset,
        ro.notempty,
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
        .map(|(s, e)| output(p, &subj[*s..*e], ret, unicode))
        .collect();
    Ok(heap::make_list(p, &items))
}

/// The `re` BIF family (`beamc_core::abi_names::bif_family`): the regex engines are linked
/// into an executable only when its program can call `re`.
#[export_name = "beamrt_bif_family_re"]
pub static BIF_FAMILY: crate::bif::BifFamily = crate::bif::BifFamily {
    module: "re",
    preloaded_nif: None,
    entries: &[
        entry("compile", 1, compile),
        entry("compile", 2, compile),
        entry("import", 1, import),
        entry("inspect", 2, inspect),
        entry("internal_run", 4, internal_run),
        entry("run", 2, run),
        entry("run", 3, run),
        entry("replace", 3, replace),
        entry("replace", 4, replace),
        entry("split", 2, split),
        entry("split", 3, split),
        entry("version", 0, version),
    ],
};

const _: () = assert!(matches!(
    beamc_core::abi_names::bif_family::FAMILIES[0]
        .symbol
        .as_bytes(),
    b"beamrt_bif_family_re"
));

const fn entry(name: &'static str, arity: u8, f: crate::bif::BifFn) -> crate::bif::BifEntry {
    crate::bif::BifEntry {
        module: "re",
        name,
        arity,
        family: false,
        f,
    }
}

/// `re:version/0`.
pub fn version(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(heap::make_binary(p, b"10.45 beamrt-regex"))
}

#[cfg(test)]
mod tests {
    use super::*;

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
        // With `unicode`, `\w` still matches Unicode word characters via fancy-regex.
        let uni_backref = compile_src(br"(\w+)=\1", flags).expect("unicode backref");
        let uni_subj = "é=é".as_bytes();
        assert_eq!(
            next_match(&uni_backref, uni_subj, 0, false).unwrap()[0],
            Some((0, uni_subj.len()))
        );

        assert!(compile_src(b"(unclosed", Flags::default()).is_err());
    }
}
