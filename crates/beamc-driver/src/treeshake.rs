//! Closed-world module-level reachability pruning (tree-shaking).
//!
//! Given a closed-world set of `.beam` inputs and a root specification (`--entry`,
//! `--keep-module`, `--keep-boot`, plus implicit `beamrt` runtime hooks), this pass
//! computes the conservative transitive closure of reachable modules before SSA lifting
//! and compilation.
//!
//! # Soundness Model
//!
//! Erlang/Elixir programs can invoke functions dynamically via `apply/3`, `spawn/3`,
//! `gen_server` / `supervisor` callback modules, `-behaviour(...)` attributes, or literal
//! `{M, F, A}` terms. To guarantee zero false prunes (`undef` at runtime) without needing
//! fragile call-graph heuristics, a module `A` is treated as referencing every input module
//! whose name appears as an atom anywhere in:
//! 1. `A`'s BEAM atom table (`AtU8` / `Atom` — covers `ImpT`, `ExpT`, `Code`, `FunT`, `Recs`),
//! 2. `A`'s literal table (`LitT` ETF terms), and
//! 3. `A`'s module attributes (`Attr` ETF chunk).
//!
//! Because `beamc_core::beam::etf::EtfTerm` stores decoded terms in a flat `Vec<EtfNode>`
//! arena, atom extraction over arbitrarily nested literals/attributes is a single linear
//! scan with zero OS-stack recursion.

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::Read;
use std::path::{Path, PathBuf};

use beamc_core::beam::etf::{decode_etf, EtfNode};
use beamc_core::CompileError;

use crate::decode_beam;
use crate::pipeline::par_map;

/// Core runtime hook modules that `beamrt` may invoke directly in any executable
/// (error handling, BIF fallbacks, internal ERTS signal/GC/purge helpers).
const CORE_RUNTIME_HOOKS: &[&str] = &[
    "atomics",
    "counters",
    "erlang",
    "error_handler",
    "erts_code_purger",
    "erts_dirty_process_signal_handler",
    "erts_internal",
    "erts_literal_area_collector",
    "erts_trace_cleaner",
    "persistent_term",
    "prim_eval",
];

/// Additional OTP preload modules kept automatically when booting via `init` / `erl_init`
/// or when a `.boot` script is supplied (`--keep-boot`).
const OTP_BOOT_HOOKS: &[&str] = &[
    "erl_init",
    "erl_prim_loader",
    "erl_tracer",
    "init",
    "prim_buffer",
    "prim_file",
    "prim_inet",
    "prim_net",
    "prim_socket",
    "prim_tty",
    "prim_zip",
    "socket_registry",
    "zlib",
];

/// Configuration for closed-world module reachability pruning.
#[derive(Debug, Clone, Default)]
pub struct TreeShakeConfig {
    /// Explicit root module names (e.g. from `--entry` or standalone default `main`).
    pub roots: Vec<String>,
    /// Module patterns to force-keep (exact name or trailing `*` prefix wildcard,
    /// e.g. `rabbit_*`).
    pub keep_patterns: Vec<String>,
    /// Raw OTP `.boot` file payloads (ETF `{script, ...}`, uncompressed or tag-80
    /// zlib-compressed). Every atom matching an input module is added to the root set.
    pub boot_etf: Vec<Vec<u8>>,
    /// Keep `beamrt` runtime hook modules present in the input.
    pub include_runtime_hooks: bool,
}

/// Summary and index mask produced by [`tree_shake_beams`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TreeShakeReport {
    /// Total number of input `.beam` modules before pruning.
    pub total_modules: usize,
    /// Number of reachable modules kept.
    pub kept_modules: usize,
    /// Number of unreachable modules pruned.
    pub pruned_modules: usize,
    /// Indices into the original input slice to keep, strictly in original input order.
    pub kept_indices: Vec<usize>,
    /// Names of pruned modules, in original input order.
    pub pruned_names: Vec<String>,
}

struct ModuleAtoms {
    name: String,
    atoms: HashSet<String>,
}

/// Extract a module's name and the complete conservative set of atom strings referenced
/// in its `AtU8`/`Atom` table, `LitT` literals, and `Attr` attributes.
fn extract_module_atoms(raw: &[u8]) -> Result<ModuleAtoms, CompileError> {
    let m = decode_beam(raw)?;
    let mut atoms = HashSet::with_capacity(m.atoms.len());
    for a in &m.atoms {
        if !a.is_empty() {
            atoms.insert(a.clone());
        }
    }
    for lit in &m.literals {
        if let Ok(term) = decode_etf(lit) {
            collect_etf_atoms(&term.nodes, &mut atoms);
        }
    }
    if !m.attr_chunk.is_empty() {
        if let Ok(term) = decode_etf(&m.attr_chunk) {
            collect_etf_atoms(&term.nodes, &mut atoms);
        }
    }
    Ok(ModuleAtoms {
        name: m.name,
        atoms,
    })
}

fn collect_etf_atoms(nodes: &[EtfNode], out: &mut HashSet<String>) {
    for node in nodes {
        if let EtfNode::Atom(s) = node {
            if !s.is_empty() {
                out.insert(s.clone());
            }
        }
    }
}

/// Decode an OTP `.boot` ETF binary (supporting both uncompressed `131 <tag>...` and
/// zlib-compressed `131 80 <u32_be size> <zlib>` formats) and collect all atom strings.
pub fn extract_boot_atoms(raw: &[u8]) -> Result<HashSet<String>, CompileError> {
    let err = |msg: String| CompileError::new("treeshake", msg);
    if raw.len() < 2 || raw[0] != 131 {
        return Err(err(
            "invalid .boot file: missing ETF version byte 131".into(),
        ));
    }
    let decoded = if raw[1] == 80 {
        if raw.len() < 6 {
            return Err(err(
                "invalid .boot file: truncated compressed ETF header".into(),
            ));
        }
        let expected_len = u32::from_be_bytes([raw[2], raw[3], raw[4], raw[5]]) as usize;
        let mut inflated = Vec::with_capacity(expected_len.saturating_add(1));
        inflated.push(131);
        let mut z = flate2::read::ZlibDecoder::new(&raw[6..]);
        z.read_to_end(&mut inflated)
            .map_err(|e| err(format!("invalid compressed .boot file: {e}")))?;
        if inflated.len() != expected_len + 1 {
            return Err(err(format!(
                "invalid compressed .boot file: inflated {} bytes, expected {}",
                inflated.len().saturating_sub(1),
                expected_len
            )));
        }
        decode_etf(&inflated)?
    } else {
        decode_etf(raw)?
    };
    let mut atoms = HashSet::new();
    collect_etf_atoms(&decoded.nodes, &mut atoms);
    Ok(atoms)
}

/// Match a module name against a `--keep-module` pattern (exact name or trailing `*` prefix).
pub fn matches_keep_pattern(name: &str, pattern: &str) -> bool {
    if let Some(prefix) = pattern.strip_suffix('*') {
        name.starts_with(prefix)
    } else {
        name == pattern
    }
}

/// Parsed metadata from an OTP `.app` resource file (`{application, Name, Props}.`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AppSpec {
    /// Application name atom from `{application, Name, _}`.
    pub name: String,
    /// Callback module from `{mod, {AppMod, StartArgs}}`, if present.
    pub mod_module: Option<String>,
    /// Required runtime dependency apps from `{applications, [...]}`.
    pub applications: Vec<String>,
    /// Required included apps from `{included_applications, [...]}`.
    pub included_applications: Vec<String>,
    /// Optional dependency apps from `{optional_applications, [...]}`.
    pub optional_applications: Vec<String>,
}

/// Maximum container nesting depth accepted by the iterative `.app` term parser.
const APP_PARSE_MAX_DEPTH: usize = 64;

#[derive(Debug, PartialEq, Eq)]
enum AppTok {
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    HashLBrace,
    LBin,
    RBin,
    Comma,
    Pipe,
    FatArrow,
    ColonEq,
    Dot,
    Atom(String),
    Other,
}

fn lex_app_terms(src: &str, origin: &str) -> Result<Vec<AppTok>, CompileError> {
    let err = |msg: String| CompileError::new("treeshake", format!("{origin}: {msg}"));
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut toks = Vec::new();

    while i < len {
        let b = bytes[i];
        // Whitespace
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // `%` line comment
        if b == b'%' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Multi-byte punctuation
        if b == b'#' && i + 1 < len && bytes[i + 1] == b'{' {
            toks.push(AppTok::HashLBrace);
            i += 2;
            continue;
        }
        if b == b'<' && i + 1 < len && bytes[i + 1] == b'<' {
            toks.push(AppTok::LBin);
            i += 2;
            continue;
        }
        if b == b'>' && i + 1 < len && bytes[i + 1] == b'>' {
            toks.push(AppTok::RBin);
            i += 2;
            continue;
        }
        if b == b'=' && i + 1 < len && bytes[i + 1] == b'>' {
            toks.push(AppTok::FatArrow);
            i += 2;
            continue;
        }
        if b == b':' && i + 1 < len && bytes[i + 1] == b'=' {
            toks.push(AppTok::ColonEq);
            i += 2;
            continue;
        }
        // Single-byte punctuation
        match b {
            b'{' => {
                toks.push(AppTok::LBrace);
                i += 1;
                continue;
            }
            b'}' => {
                toks.push(AppTok::RBrace);
                i += 1;
                continue;
            }
            b'[' => {
                toks.push(AppTok::LBracket);
                i += 1;
                continue;
            }
            b']' => {
                toks.push(AppTok::RBracket);
                i += 1;
                continue;
            }
            b',' => {
                toks.push(AppTok::Comma);
                i += 1;
                continue;
            }
            b'|' => {
                toks.push(AppTok::Pipe);
                i += 1;
                continue;
            }
            b'.' => {
                toks.push(AppTok::Dot);
                i += 1;
                continue;
            }
            _ => {}
        }
        // Quoted atom `'...'`
        if b == b'\'' {
            i += 1;
            let mut atom = String::new();
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'\'' {
                    i += 1;
                    closed = true;
                    break;
                }
                if c == b'\\' {
                    i += 1;
                    if i >= len {
                        return Err(err("unterminated escape in quoted atom".into()));
                    }
                    let (ch, next_i) = decode_erlang_escape(src, i)?;
                    atom.push(ch);
                    i = next_i;
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    atom.push(ch);
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(err("unterminated quoted atom".into()));
            }
            toks.push(AppTok::Atom(atom));
            continue;
        }
        // String literal `"..."`
        if b == b'"' {
            i += 1;
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if c == b'\\' {
                    i += 1;
                    if i >= len {
                        return Err(err("unterminated escape in string literal".into()));
                    }
                    let (_, next_i) = decode_erlang_escape(src, i)?;
                    i = next_i;
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    i += ch.len_utf8();
                }
            }
            if !closed {
                return Err(err("unterminated string literal".into()));
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Character literal `$c` or `$\escape`
        if b == b'$' {
            i += 1;
            if i >= len {
                return Err(err("unterminated character literal".into()));
            }
            if bytes[i] == b'\\' {
                i += 1;
                if i >= len {
                    return Err(err("unterminated character escape".into()));
                }
                let (_, next_i) = decode_erlang_escape(src, i)?;
                i = next_i;
            } else {
                let ch = src[i..].chars().next().unwrap();
                i += ch.len_utf8();
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Unquoted atom `[a-z][a-zA-Z0-9_@]*`
        if b.is_ascii_lowercase() {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'@')
            {
                i += 1;
            }
            toks.push(AppTok::Atom(src[start..i].to_string()));
            continue;
        }
        // Number (integer, signed integer, float, or `base#digits`)
        if b.is_ascii_digit()
            || ((b == b'-' || b == b'+') && i + 1 < len && bytes[i + 1].is_ascii_digit())
        {
            if b == b'-' || b == b'+' {
                i += 1;
            }
            while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                i += 1;
            }
            if i < len && bytes[i] == b'#' {
                i += 1;
                while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                if i + 1 < len && bytes[i] == b'.' && bytes[i + 1].is_ascii_digit() {
                    i += 1;
                    while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i += 1;
                    }
                }
                if i < len && (bytes[i] == b'e' || bytes[i] == b'E') {
                    i += 1;
                    if i < len && (bytes[i] == b'+' || bytes[i] == b'-') {
                        i += 1;
                    }
                    while i < len && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                        i += 1;
                    }
                }
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Other tokens that may appear inside `{env, ...}` (e.g. `:`, `/`, `-`, `+`, `*`,
        // variables/identifiers starting with uppercase or `_`, `=`, etc.)
        if b.is_ascii_uppercase() || b == b'_' {
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'@')
            {
                i += 1;
            }
            toks.push(AppTok::Other);
            continue;
        }
        // Fallback single punctuation inside env expressions (e.g. `:` or `/` in bitstring
        // specifiers like `<<"abc"/utf8>>`, `-`, `+`, etc.)
        i += 1;
        toks.push(AppTok::Other);
    }

    Ok(toks)
}

fn decode_erlang_escape(src: &str, i: usize) -> Result<(char, usize), CompileError> {
    let bytes = src.as_bytes();
    let b = bytes[i];
    match b {
        b'b' => Ok(('\u{0008}', i + 1)),
        b'd' => Ok(('\u{007f}', i + 1)),
        b'e' => Ok(('\u{001b}', i + 1)),
        b'f' => Ok(('\u{000c}', i + 1)),
        b'n' => Ok(('\n', i + 1)),
        b'r' => Ok(('\r', i + 1)),
        b's' => Ok((' ', i + 1)),
        b't' => Ok(('\t', i + 1)),
        b'v' => Ok(('\u{000b}', i + 1)),
        b'^' => match src.get(i + 1..).and_then(|s| s.chars().next()) {
            Some(ch) if ch.is_ascii() => Ok((((ch as u8) & 0x1f) as char, i + 2)),
            Some(_) => Err(CompileError::new(
                "treeshake",
                "invalid non-ASCII \\^ escape in .app file".into(),
            )),
            None => Err(CompileError::new(
                "treeshake",
                "truncated \\^ escape in .app file".into(),
            )),
        },
        b'x' => {
            if i + 1 < bytes.len() && bytes[i + 1] == b'{' {
                let start = i + 2;
                let mut end = start;
                while end < bytes.len() && bytes[end] != b'}' {
                    end += 1;
                }
                if end >= bytes.len() {
                    return Err(CompileError::new(
                        "treeshake",
                        "unterminated \\x{...} escape in .app file".into(),
                    ));
                }
                let hex = src.get(start..end).ok_or_else(|| {
                    CompileError::new("treeshake", "invalid \\x{...} escape in .app file".into())
                })?;
                let val = u32::from_str_radix(hex, 16).map_err(|_| {
                    CompileError::new("treeshake", "invalid hex escape in .app file".into())
                })?;
                let ch = char::from_u32(val).ok_or_else(|| {
                    CompileError::new("treeshake", "invalid Unicode scalar in .app file".into())
                })?;
                Ok((ch, end + 1))
            } else if let Some(hex) = src.get(i + 1..i + 3) {
                let val = u32::from_str_radix(hex, 16).map_err(|_| {
                    CompileError::new("treeshake", "invalid \\xHH escape in .app file".into())
                })?;
                Ok((char::from_u32(val).unwrap_or('\u{fffd}'), i + 3))
            } else {
                Err(CompileError::new(
                    "treeshake",
                    "truncated or invalid \\x escape in .app file".into(),
                ))
            }
        }
        b'0'..=b'7' => {
            let mut val = (b - b'0') as u32;
            let mut j = i + 1;
            let mut digits = 1;
            while digits < 3 && j < bytes.len() && (b'0'..=b'7').contains(&bytes[j]) {
                val = val * 8 + (bytes[j] - b'0') as u32;
                j += 1;
                digits += 1;
            }
            Ok((char::from_u32(val).unwrap_or('\u{fffd}'), j))
        }
        _ => {
            let ch = src[i..].chars().next().unwrap();
            Ok((ch, i + ch.len_utf8()))
        }
    }
}

enum AppNode {
    Atom(String),
    Tuple(Vec<usize>),
    List(Vec<usize>),
    Other,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ContainerKind {
    Tuple,
    List,
    Map,
    Bitstring,
}

struct ContainerFrame {
    kind: ContainerKind,
    items: Vec<usize>,
}

/// Parse an OTP `.app` resource file (`{application, AppName, Props}.`) into an [`AppSpec`].
///
/// Uses an explicit stack and flat node arena (no recursion) with bounded nesting depth.
/// Only extracts `{mod, {AppMod, _}}`, `applications`, `included_applications`, and
/// `optional_applications`; `{modules, [...]}` is intentionally ignored so unreachable
/// internal modules can still be pruned by tree-shaking.
pub fn parse_app_file(src: &str, origin: &str) -> Result<AppSpec, CompileError> {
    let err = |msg: String| CompileError::new("treeshake", format!("{origin}: {msg}"));
    let toks = lex_app_terms(src, origin)?;
    let mut nodes: Vec<AppNode> = Vec::new();
    let mut stack: Vec<ContainerFrame> = Vec::new();
    let mut root: Option<usize> = None;

    let push_node = |node: AppNode,
                     nodes: &mut Vec<AppNode>,
                     stack: &mut [ContainerFrame],
                     root: &mut Option<usize>|
     -> Result<(), CompileError> {
        let id = nodes.len();
        nodes.push(node);
        if let Some(top) = stack.last_mut() {
            top.items.push(id);
        } else if root.is_none() {
            *root = Some(id);
        } else {
            return Err(err("unexpected extra term at top level".into()));
        }
        Ok(())
    };

    for tok in toks {
        match tok {
            AppTok::LBrace => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::Tuple,
                    items: Vec::new(),
                });
            }
            AppTok::LBracket => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::List,
                    items: Vec::new(),
                });
            }
            AppTok::HashLBrace => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::Map,
                    items: Vec::new(),
                });
            }
            AppTok::LBin => {
                if stack.len() >= APP_PARSE_MAX_DEPTH {
                    return Err(err(format!(
                        "term nesting exceeds maximum depth ({APP_PARSE_MAX_DEPTH})"
                    )));
                }
                stack.push(ContainerFrame {
                    kind: ContainerKind::Bitstring,
                    items: Vec::new(),
                });
            }
            AppTok::RBrace => {
                let frame = stack
                    .pop()
                    .ok_or_else(|| err("unexpected '}'".into()))?;
                let node = match frame.kind {
                    ContainerKind::Tuple => AppNode::Tuple(frame.items),
                    ContainerKind::Map => AppNode::Other,
                    _ => return Err(err("mismatched '}'".into())),
                };
                push_node(node, &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::RBracket => {
                let frame = stack
                    .pop()
                    .ok_or_else(|| err("unexpected ']'".into()))?;
                if frame.kind != ContainerKind::List {
                    return Err(err("mismatched ']'".into()));
                }
                push_node(AppNode::List(frame.items), &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::RBin => {
                let frame = stack
                    .pop()
                    .ok_or_else(|| err("unexpected '>>'".into()))?;
                if frame.kind != ContainerKind::Bitstring {
                    return Err(err("mismatched '>>'".into()));
                }
                push_node(AppNode::Other, &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::Atom(s) => {
                push_node(AppNode::Atom(s), &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::Other => {
                push_node(AppNode::Other, &mut nodes, &mut stack, &mut root)?;
            }
            AppTok::Comma | AppTok::Pipe | AppTok::FatArrow | AppTok::ColonEq => {}
            AppTok::Dot => {
                if stack.is_empty() && root.is_some() {
                    break;
                }
            }
        }
    }

    if !stack.is_empty() {
        return Err(err("unclosed container in .app file".into()));
    }
    let root_id = root.ok_or_else(|| err("empty .app file".into()))?;
    let AppNode::Tuple(ref top) = nodes[root_id] else {
        return Err(err("expected {application, Name, Props} tuple".into()));
    };
    if top.len() != 3 {
        return Err(err("expected 3-tuple {application, Name, Props}".into()));
    }
    match &nodes[top[0]] {
        AppNode::Atom(tag) if tag == "application" => {}
        _ => return Err(err("expected 'application' tag in root tuple".into())),
    }
    let AppNode::Atom(ref app_name) = nodes[top[1]] else {
        return Err(err("expected application name atom".into()));
    };
    let AppNode::List(ref props) = nodes[top[2]] else {
        return Err(err("expected proplist as 3rd element of {application, Name, Props}".into()));
    };

    let mut spec = AppSpec {
        name: app_name.clone(),
        ..Default::default()
    };

    let collect_atom_list = |node_id: usize, out: &mut Vec<String>| {
        if let AppNode::List(ref items) = nodes[node_id] {
            for &item_id in items {
                if let AppNode::Atom(ref a) = nodes[item_id] {
                    if !a.is_empty() {
                        out.push(a.clone());
                    }
                }
            }
        }
    };

    for &prop_id in props {
        let AppNode::Tuple(ref pair) = nodes[prop_id] else {
            continue;
        };
        if pair.len() != 2 {
            continue;
        }
        let AppNode::Atom(ref key) = nodes[pair[0]] else {
            continue;
        };
        match key.as_str() {
            "mod" => {
                if let AppNode::Tuple(ref mod_tuple) = nodes[pair[1]] {
                    if mod_tuple.len() == 2 {
                        if let AppNode::Atom(ref app_mod) = nodes[mod_tuple[0]] {
                            if !app_mod.is_empty() {
                                spec.mod_module = Some(app_mod.clone());
                            }
                        }
                    }
                }
            }
            "applications" => collect_atom_list(pair[1], &mut spec.applications),
            "included_applications" => collect_atom_list(pair[1], &mut spec.included_applications),
            "optional_applications" => collect_atom_list(pair[1], &mut spec.optional_applications),
            _ => {}
        }
    }

    Ok(spec)
}

fn ebin_lib_root_with_cwd(parent: &Path, cwd: Option<&Path>) -> Option<PathBuf> {
    if parent.file_name().and_then(|n| n.to_str()) != Some("ebin") {
        return None;
    }
    if let Some(app_dir) = parent.parent().filter(|p| p.file_name().is_some()) {
        let lib_root = app_dir
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        return Some(lib_root.to_path_buf());
    }
    let resolved = std::fs::canonicalize(parent).ok().or_else(|| {
        let mut rel = parent;
        while let Ok(stripped) = rel.strip_prefix(".") {
            rel = stripped;
        }
        cwd.map(|c| c.join(rel))
    })?;
    let app_dir = resolved.parent().filter(|p| p.file_name().is_some())?;
    let lib_root = app_dir.parent().filter(|p| !p.as_os_str().is_empty())?;
    Some(lib_root.to_path_buf())
}

fn scan_lib_root_ebins(
    lib_root: &Path,
    seen_roots: &mut HashSet<PathBuf>,
    seen: &mut HashSet<PathBuf>,
    dirs: &mut Vec<PathBuf>,
) {
    if !seen_roots.insert(lib_root.to_path_buf()) {
        return;
    }
    let Ok(rd) = std::fs::read_dir(lib_root) else {
        return;
    };
    let mut children: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).collect();
    children.sort();
    for child in children {
        let ebin = child.join("ebin");
        if ebin.is_dir() && seen.insert(ebin.clone()) {
            dirs.push(ebin);
        }
    }
}

/// Collect unique directories to search for `<app>.app` files from the input `.beam` paths.
///
/// Equivalent to [`collect_app_search_dirs_with_extra`] with no explicit `--app-dir` entries.
pub fn collect_app_search_dirs(beam_inputs: &[PathBuf]) -> Vec<PathBuf> {
    collect_app_search_dirs_with_extra(beam_inputs, &[])
}

/// Collect unique directories to search for `<app>.app` files from explicit `--app-dir` roots
/// and input `.beam` paths.
///
/// Search priority is two-pass so explicit inputs always win over auto-discovered siblings:
/// 1. Explicit `app_dir` directories (plus `<app_dir>/ebin` and sorted `<app_dir>/*/ebin`
///    when not itself named `ebin`), followed by every input `.beam` file's direct parent
///    directory (plus `<parent>/ebin` for non-`ebin` parents).
/// 2. Sibling `.../<sibling>/ebin` directories for every `.../<app>/ebin` input layout, so
///    0-`.beam` applications (e.g. pure C-library apps whose `ebin/` contains only `<app>.app`)
///    are discovered without extra flags while never shadowing explicit input `.beam` parents.
///    Non-`ebin` input directories do not scan unrelated siblings.
pub fn collect_app_search_dirs_with_extra(
    beam_inputs: &[PathBuf],
    app_dirs: &[PathBuf],
) -> Vec<PathBuf> {
    let cwd = std::env::current_dir().ok();
    collect_app_search_dirs_inner(beam_inputs, app_dirs, cwd.as_deref())
}

fn collect_app_search_dirs_inner(
    beam_inputs: &[PathBuf],
    app_dirs: &[PathBuf],
    cwd: Option<&Path>,
) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    let mut seen_lib_roots = HashSet::new();
    let mut dirs = Vec::new();
    let mut sibling_lib_roots = Vec::new();

    // Pass 1a: explicit `--app-dir` directories.
    for app_dir in app_dirs {
        if seen.insert(app_dir.clone()) {
            dirs.push(app_dir.clone());
        }
        if app_dir.file_name().and_then(|n| n.to_str()) != Some("ebin") {
            let ebin = app_dir.join("ebin");
            if ebin.is_dir() && seen.insert(ebin.clone()) {
                dirs.push(ebin);
            }
            scan_lib_root_ebins(app_dir, &mut seen_lib_roots, &mut seen, &mut dirs);
        }
    }

    // Pass 1b: direct parent directories of all input `.beam` files.
    for input in beam_inputs {
        let parent = input
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        if seen.insert(parent.to_path_buf()) {
            dirs.push(parent.to_path_buf());
        }
        if parent.file_name().and_then(|n| n.to_str()) == Some("ebin") {
            if let Some(lib_root) = ebin_lib_root_with_cwd(parent, cwd) {
                sibling_lib_roots.push(lib_root);
            }
        } else {
            let ebin = parent.join("ebin");
            if ebin.is_dir() && seen.insert(ebin.clone()) {
                dirs.push(ebin);
            }
        }
    }

    // Pass 2: auto-discovered sibling `ebin/` directories (lower priority than explicit inputs).
    for lib_root in sibling_lib_roots {
        scan_lib_root_ebins(&lib_root, &mut seen_lib_roots, &mut seen, &mut dirs);
    }

    dirs
}

fn find_app_file(app: &str, search_dirs: &[PathBuf], allow_direct_path: bool) -> Option<PathBuf> {
    if allow_direct_path {
        let as_path = Path::new(app);
        if (app.ends_with(".app") || app.contains(std::path::MAIN_SEPARATOR)) && as_path.is_file() {
            return Some(as_path.to_path_buf());
        }
    }
    let filename = format!("{app}.app");
    for dir in search_dirs {
        let cand = dir.join(&filename);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Resolve `--keep-app` names transitively across `applications`, `included_applications`,
/// and `optional_applications`, returning the deduplicated `{mod, {AppMod, _}}` root modules.
///
/// - Missing `.app` files for explicitly requested apps, non-optional `applications`, or
///   `included_applications` return an error.
/// - Per OTP `app(4)` / Mix `optional: true`, optional dependencies listed in
///   `optional_applications` (even when also listed in `applications`) are skipped tolerantly
///   when their `.app` file is absent.
/// - `{modules, [...]}` entries are intentionally NOT added as roots so unreachable internal
///   modules of an application remain eligible for tree-shaking.
pub fn resolve_keep_apps(
    app_names: &[String],
    search_dirs: &[PathBuf],
) -> Result<Vec<String>, CompileError> {
    let mut extra_dirs: Vec<PathBuf> = search_dirs.to_vec();
    let mut queue: VecDeque<(String, bool, bool)> = VecDeque::new();
    for raw in app_names {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let path = Path::new(trimmed);
        if (trimmed.ends_with(".app") || trimmed.contains(std::path::MAIN_SEPARATOR))
            && path.is_file()
        {
            if let Some(parent) = path.parent() {
                if !parent.as_os_str().is_empty() && !extra_dirs.iter().any(|d| d == parent) {
                    extra_dirs.push(parent.to_path_buf());
                }
            }
        }
        queue.push_back((trimmed.to_string(), true, true));
    }

    let mut loaded: HashSet<String> = HashSet::new();
    let mut seen_root_mods: HashSet<String> = HashSet::new();
    let mut root_mods: Vec<String> = Vec::new();

    while let Some((app, required, allow_direct_path)) = queue.pop_front() {
        // Normalize key for cycle detection (strip `.app` path suffix if a direct path was given).
        let app_key = if allow_direct_path
            && (app.ends_with(".app") || app.contains(std::path::MAIN_SEPARATOR))
        {
            Path::new(&app)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or(&app)
                .to_string()
        } else {
            app.clone()
        };
        if loaded.contains(&app_key) {
            continue;
        }
        let Some(app_path) = find_app_file(&app, &extra_dirs, allow_direct_path) else {
            if required {
                return Err(CompileError::new(
                    "treeshake",
                    format!(
                        "--keep-app: could not find '{app}.app' in {} search dir(s) (pass --app-dir DIR to add search directories)",
                        extra_dirs.len()
                    ),
                ));
            }
            continue;
        };
        loaded.insert(app_key);

        let raw_bytes = std::fs::read(&app_path).map_err(|e| {
            CompileError::new(
                "treeshake",
                format!("failed to read {}: {e}", app_path.display()),
            )
        })?;
        // Older Erlang/OTP `.app` files may contain Latin-1 bytes in description/comments.
        let content = String::from_utf8_lossy(&raw_bytes);
        let spec = parse_app_file(&content, &app_path.display().to_string())?;
        if !spec.name.is_empty() {
            loaded.insert(spec.name.clone());
        }
        if let Some(mod_name) = spec.mod_module {
            if seen_root_mods.insert(mod_name.clone()) {
                root_mods.push(mod_name);
            }
        }
        for dep in &spec.applications {
            let dep_required = !spec.optional_applications.contains(dep);
            if !loaded.contains(dep) {
                queue.push_back((dep.clone(), dep_required, false));
            }
        }
        for dep in &spec.included_applications {
            if !loaded.contains(dep) {
                queue.push_back((dep.clone(), true, false));
            }
        }
        for opt_dep in &spec.optional_applications {
            if !loaded.contains(opt_dep) {
                queue.push_back((opt_dep.clone(), false, false));
            }
        }
    }

    Ok(root_mods)
}

/// Compute the conservative closed-world reachable subset of `raw_beams`.
///
/// The returned [`TreeShakeReport::kept_indices`] preserves the exact original input order
/// so downstream compilation and `--cache-dir` CAS keys remain deterministic.
pub fn tree_shake_beams(
    raw_beams: &[&[u8]],
    config: &TreeShakeConfig,
) -> Result<TreeShakeReport, CompileError> {
    let total = raw_beams.len();
    if total == 0 {
        return Ok(TreeShakeReport {
            total_modules: 0,
            kept_modules: 0,
            pruned_modules: 0,
            kept_indices: Vec::new(),
            pruned_names: Vec::new(),
        });
    }

    // Decode all input BEAMs in parallel to collect module names and conservative atom sets.
    let decoded_results = par_map(raw_beams, |_, raw| extract_module_atoms(raw));
    let mut modules = Vec::with_capacity(total);
    for res in decoded_results {
        modules.push(res?);
    }

    // Map module name -> input indices (supports duplicate module entries deterministically).
    let mut name_to_indices: HashMap<&str, Vec<usize>> = HashMap::with_capacity(total);
    for (idx, m) in modules.iter().enumerate() {
        name_to_indices.entry(m.name.as_str()).or_default().push(idx);
    }

    let mut visited = vec![false; total];
    let mut worklist = VecDeque::new();
    let enqueue = |name: &str,
                   name_to_indices: &HashMap<&str, Vec<usize>>,
                   visited: &mut [bool],
                   worklist: &mut VecDeque<usize>| {
        if let Some(indices) = name_to_indices.get(name) {
            for &idx in indices {
                if !visited[idx] {
                    visited[idx] = true;
                    worklist.push_back(idx);
                }
            }
        }
    };

    // 1. Explicit roots (`--entry` / default main).
    for root in &config.roots {
        enqueue(root.as_str(), &name_to_indices, &mut visited, &mut worklist);
    }

    // 2. Explicit `--keep-module` patterns (exact or trailing `*` wildcard).
    if !config.keep_patterns.is_empty() {
        for (idx, m) in modules.iter().enumerate() {
            if !visited[idx]
                && config
                    .keep_patterns
                    .iter()
                    .any(|pat| matches_keep_pattern(&m.name, pat))
            {
                visited[idx] = true;
                worklist.push_back(idx);
            }
        }
    }

    // 3. OTP `.boot` script ETF atoms (`--keep-boot`).
    for boot_raw in &config.boot_etf {
        let boot_atoms = extract_boot_atoms(boot_raw)?;
        for atom in &boot_atoms {
            enqueue(atom.as_str(), &name_to_indices, &mut visited, &mut worklist);
        }
    }

    // 4. Implicit `beamrt` runtime hooks present in the input.
    if config.include_runtime_hooks {
        for &hook in CORE_RUNTIME_HOOKS {
            enqueue(hook, &name_to_indices, &mut visited, &mut worklist);
        }
        let otp_boot = !config.boot_etf.is_empty()
            || config
                .roots
                .iter()
                .any(|r| r == "init" || r == "erl_init");
        if otp_boot {
            for &hook in OTP_BOOT_HOOKS {
                enqueue(hook, &name_to_indices, &mut visited, &mut worklist);
            }
        }
    }

    // 5. BFS transitive closure over all atoms in each reachable module.
    while let Some(idx) = worklist.pop_front() {
        for atom in &modules[idx].atoms {
            enqueue(atom.as_str(), &name_to_indices, &mut visited, &mut worklist);
        }
    }

    // 6. Collect kept indices and pruned names in original input order.
    let mut kept_indices = Vec::with_capacity(total);
    let mut pruned_names = Vec::new();
    for (idx, m) in modules.iter().enumerate() {
        if visited[idx] {
            kept_indices.push(idx);
        } else {
            pruned_names.push(m.name.clone());
        }
    }

    Ok(TreeShakeReport {
        total_modules: total,
        kept_modules: kept_indices.len(),
        pruned_modules: pruned_names.len(),
        kept_indices,
        pruned_names,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::write::ZlibEncoder;
    use flate2::Compression;
    use std::io::Write;

    /// Build a minimal valid IFF BEAM binary containing `AtU8`, `Code`, `StrT`, `ImpT`,
    /// `ExpT`, and optional `LitT` / `Attr` chunks.
    fn make_beam(
        name: &str,
        extra_atoms: &[&str],
        literals_etf: &[Vec<u8>],
        attr_etf: Option<&[u8]>,
    ) -> Vec<u8> {
        let mut chunks: Vec<(&[u8; 4], Vec<u8>)> = Vec::new();

        // AtU8: count (u32 be) + [len (u8), utf8 bytes]...
        let mut atoms = Vec::with_capacity(1 + extra_atoms.len());
        atoms.push(name);
        for &a in extra_atoms {
            if a != name {
                atoms.push(a);
            }
        }
        let mut atu8 = Vec::new();
        atu8.extend_from_slice(&(atoms.len() as u32).to_be_bytes());
        for a in &atoms {
            atu8.push(a.len() as u8);
            atu8.extend_from_slice(a.as_bytes());
        }
        chunks.push((b"AtU8", atu8));

        // Minimal Code chunk: sub_size=16, version=0, max_op=1, label_count=1, fun_count=0,
        // code=[int_code_end(3)]
        let mut code = Vec::new();
        code.extend_from_slice(&16u32.to_be_bytes());
        code.extend_from_slice(&0u32.to_be_bytes());
        code.extend_from_slice(&3u32.to_be_bytes());
        code.extend_from_slice(&1u32.to_be_bytes());
        code.extend_from_slice(&0u32.to_be_bytes());
        code.push(3u8); // int_code_end
        chunks.push((b"Code", code));

        // Empty StrT, ImpT, ExpT
        chunks.push((b"StrT", Vec::new()));
        chunks.push((b"ImpT", 0u32.to_be_bytes().to_vec()));
        chunks.push((b"ExpT", 0u32.to_be_bytes().to_vec()));

        // Optional LitT: u32_be uncompressed_len + zlib(count: u32_be, [len: u32_be, etf]...)
        if !literals_etf.is_empty() {
            let mut plain = Vec::new();
            plain.extend_from_slice(&(literals_etf.len() as u32).to_be_bytes());
            for lit in literals_etf {
                plain.extend_from_slice(&(lit.len() as u32).to_be_bytes());
                plain.extend_from_slice(lit);
            }
            let mut enc = ZlibEncoder::new(Vec::new(), Compression::default());
            enc.write_all(&plain).unwrap();
            let compressed = enc.finish().unwrap();
            let mut litt = Vec::new();
            litt.extend_from_slice(&(plain.len() as u32).to_be_bytes());
            litt.extend_from_slice(&compressed);
            chunks.push((b"LitT", litt));
        }

        // Optional Attr chunk
        if let Some(attr) = attr_etf {
            chunks.push((b"Attr", attr.to_vec()));
        }

        // Assemble FOR1 <len> BEAM <chunks...>
        let mut body = b"BEAM".to_vec();
        for (tag, data) in chunks {
            body.extend_from_slice(tag);
            body.extend_from_slice(&(data.len() as u32).to_be_bytes());
            body.extend_from_slice(&data);
            while !body.len().is_multiple_of(4) {
                body.push(0);
            }
        }
        let mut out = b"FOR1".to_vec();
        out.extend_from_slice(&(body.len() as u32).to_be_bytes());
        out.extend_from_slice(&body);
        out
    }

    /// Encode a small UTF-8 atom term in ETF: `131, 119, len, bytes...`
    fn etf_atom(s: &str) -> Vec<u8> {
        let mut v = vec![131, 119, s.len() as u8];
        v.extend_from_slice(s.as_bytes());
        v
    }

    /// Encode a small tuple of UTF-8 atoms in ETF: `131, 104, arity, [119, len, bytes]...`
    fn etf_atom_tuple(atoms: &[&str]) -> Vec<u8> {
        let mut v = vec![131, 104, atoms.len() as u8];
        for a in atoms {
            v.push(119);
            v.push(a.len() as u8);
            v.extend_from_slice(a.as_bytes());
        }
        v
    }

    /// Encode a minimal OTP `Attr` proplist `[{Key, [Val]}]` in ETF.
    fn etf_attr_entry(key: &str, val: &str) -> Vec<u8> {
        let mut v = vec![131, 108, 0, 0, 0, 1]; // list of 1 element
        v.extend_from_slice(&[104, 2]); // 2-tuple {Key, [Val]}
        v.push(119);
        v.push(key.len() as u8);
        v.extend_from_slice(key.as_bytes());
        v.extend_from_slice(&[108, 0, 0, 0, 1]); // list of 1 element [Val]
        v.push(119);
        v.push(val.len() as u8);
        v.extend_from_slice(val.as_bytes());
        v.push(106); // nil tail of [Val]
        v.push(106); // nil tail of proplist
        v
    }

    #[test]
    fn transitive_reachability_via_atoms_literals_and_attrs() {
        // entry -> dep_a (via AtU8) -> dep_b (via LitT tuple) -> dep_c (via Attr)
        // dead_1 -> dead_2 (unreachable island)
        let b_entry = make_beam("entry", &["dep_a"], &[], None);
        let b_dep_a = make_beam("dep_a", &[], &[etf_atom_tuple(&["mfa", "dep_b", "run"])], None);
        let b_dep_b = make_beam("dep_b", &[], &[], Some(&etf_attr_entry("behaviour", "dep_c")));
        let b_dep_c = make_beam("dep_c", &[], &[], None);
        let b_dead1 = make_beam("dead_1", &["dead_2"], &[], None);
        let b_dead2 = make_beam("dead_2", &["dead_1"], &[], None);

        let inputs: Vec<&[u8]> = vec![
            &b_dead1, &b_entry, &b_dep_c, &b_dead2, &b_dep_a, &b_dep_b,
        ];
        let cfg = TreeShakeConfig {
            roots: vec!["entry".into()],
            include_runtime_hooks: false,
            ..Default::default()
        };
        let rep = tree_shake_beams(&inputs, &cfg).unwrap();
        assert_eq!(rep.total_modules, 6);
        assert_eq!(rep.kept_modules, 4);
        assert_eq!(rep.pruned_modules, 2);
        // Preserves original input order!
        assert_eq!(rep.kept_indices, vec![1, 2, 4, 5]);
        assert_eq!(rep.pruned_names, vec!["dead_1", "dead_2"]);
    }

    #[test]
    fn keep_module_wildcards_and_boot_etf() {
        let b_main = make_beam("app_main", &[], &[], None);
        let b_p1 = make_beam("rabbit_auth", &["rabbit_util"], &[], None);
        let b_p2 = make_beam("rabbit_util", &[], &[], None);
        let b_booted = make_beam("booted_mod", &["booted_dep"], &[], None);
        let b_booted_dep = make_beam("booted_dep", &[], &[], None);
        let b_unused = make_beam("wx_gui", &[], &[], None);

        // Build a compressed (tag 80) .boot ETF referencing `booted_mod`.
        let boot_plain = etf_atom_tuple(&["script", "booted_mod"]);
        let mut enc = ZlibEncoder::new(Vec::new(), Compression::default());
        enc.write_all(&boot_plain[1..]).unwrap();
        let comp = enc.finish().unwrap();
        let mut boot_comp = vec![131, 80];
        boot_comp.extend_from_slice(&((boot_plain.len() - 1) as u32).to_be_bytes());
        boot_comp.extend_from_slice(&comp);

        let inputs: Vec<&[u8]> = vec![
            &b_main,
            &b_p1,
            &b_p2,
            &b_booted,
            &b_booted_dep,
            &b_unused,
        ];
        let cfg = TreeShakeConfig {
            roots: vec!["app_main".into()],
            keep_patterns: vec!["rabbit_a*".into()],
            boot_etf: vec![boot_comp],
            include_runtime_hooks: false,
        };
        let rep = tree_shake_beams(&inputs, &cfg).unwrap();
        assert_eq!(rep.kept_indices, vec![0, 1, 2, 3, 4]);
        assert_eq!(rep.pruned_names, vec!["wx_gui"]);
    }

    #[test]
    fn runtime_hooks_kept_selectively() {
        let b_app = make_beam("my_app", &[], &[], None);
        let b_erlang = make_beam("erlang", &[], &[], None);
        let b_err = make_beam("error_handler", &[], &[], None);
        let b_init = make_beam("init", &[], &[], None);
        let b_prim_inet = make_beam("prim_inet", &[], &[], None);
        let b_dead = make_beam("unused_mod", &[], &[], None);

        let inputs: Vec<&[u8]> = vec![&b_app, &b_erlang, &b_err, &b_init, &b_prim_inet, &b_dead];

        // Non-OTP standalone entry: keeps core hooks (`erlang`, `error_handler`),
        // does NOT pull in `init` or `prim_inet`.
        let cfg = TreeShakeConfig {
            roots: vec!["my_app".into()],
            include_runtime_hooks: true,
            ..Default::default()
        };
        let rep = tree_shake_beams(&inputs, &cfg).unwrap();
        assert_eq!(rep.kept_indices, vec![0, 1, 2]);
        assert_eq!(rep.pruned_names, vec!["init", "prim_inet", "unused_mod"]);

        // OTP boot entry (`init`): keeps OTP boot hooks (`prim_inet`, etc.) too.
        let cfg_boot = TreeShakeConfig {
            roots: vec!["init".into()],
            include_runtime_hooks: true,
            ..Default::default()
        };
        let rep_boot = tree_shake_beams(&inputs, &cfg_boot).unwrap();
        assert_eq!(rep_boot.kept_indices, vec![1, 2, 3, 4]);
        assert_eq!(rep_boot.pruned_names, vec!["my_app", "unused_mod"]);
    }

    #[test]
    fn invalid_boot_etf_returns_error() {
        assert!(extract_boot_atoms(b"not etf").is_err());
        assert!(extract_boot_atoms(&[131, 80, 0, 0]).is_err());
        let ok = extract_boot_atoms(&etf_atom("kernel")).unwrap();
        assert!(ok.contains("kernel"));
    }

    #[test]
    fn parse_app_file_handles_comments_quoted_atoms_maps_bitstrings_and_ignores_modules_list() {
        let src = r#"
%% Leading comment with {fake, tuple} and 'unclosed quote
{application, 'my-app',
  [{description, "App with \"escaped\" quotes and % not a comment"},
   {vsn, "1.2.3"},
   % Quoted Elixir-style module atom + char literals + maps + bitstrings in env
   {mod, {'Elixir.MyApp.Application', [{flag, $'}, {bin, <<"hi"/utf8>>}, {cfg, #{k => 16#FF}}]}},
   {modules, ['Elixir.MyApp.Application', unused_internal_1, unused_internal_2]},
   {registered, [my_sup]},
   {applications, [kernel, stdlib, 'dep-a']},
   {included_applications, [inc_app]},
   {optional_applications, [opt_missing, opt_present]},
   {env, [{timeout, 5_000}, {neg, -42}, {pi, 3.14e-1}]}]}.
"#;
        let spec = parse_app_file(src, "my-app.app").unwrap();
        assert_eq!(spec.name, "my-app");
        assert_eq!(
            spec.mod_module.as_deref(),
            Some("Elixir.MyApp.Application")
        );
        assert_eq!(spec.applications, vec!["kernel", "stdlib", "dep-a"]);
        assert_eq!(spec.included_applications, vec!["inc_app"]);
        assert_eq!(spec.optional_applications, vec!["opt_missing", "opt_present"]);
    }

    #[test]
    fn parse_app_file_rejects_excessive_nesting_without_stack_overflow() {
        let depth = APP_PARSE_MAX_DEPTH + 4;
        let mut src = String::new();
        for _ in 0..depth {
            src.push('[');
        }
        src.push_str("ok");
        for _ in 0..depth {
            src.push(']');
        }
        src.push('.');
        let err = parse_app_file(&src, "deep.app").unwrap_err();
        assert!(err.message.contains("maximum depth"), "unexpected: {}", err.message);
    }

    #[test]
    fn resolve_keep_apps_transitive_cycles_optional_and_missing_required() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_treeshake_keep_app_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let ebin_a = dir.join("app_a/ebin");
        let ebin_b = dir.join("app_b/ebin");
        std::fs::create_dir_all(&ebin_a).unwrap();
        std::fs::create_dir_all(&ebin_b).unwrap();

        // app_a -> app_b (required), inc_c (included), opt_d (present optional), opt_missing (absent optional)
        // app_b -> app_a (cycle!), lib_only (no {mod, ...})
        std::fs::write(
            ebin_a.join("app_a.app"),
            r#"{application, app_a, [
                {mod, {app_a_mod, []}},
                {modules, [app_a_mod, app_a_dead]},
                {applications, [app_b]},
                {included_applications, [inc_c]},
                {optional_applications, [opt_d, opt_missing]}
            ]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("app_b.app"),
            r#"{application, app_b, [
                {mod, {app_b_mod, []}},
                {applications, [app_a, lib_only]}
            ]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("inc_c.app"),
            r#"{application, inc_c, [{mod, {inc_c_mod, []}}]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("opt_d.app"),
            r#"{application, opt_d, [{mod, {opt_d_mod, []}}]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_b.join("lib_only.app"),
            r#"{application, lib_only, [{modules, [lib_helper]}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs(&[
            ebin_a.join("app_a_mod.beam"),
            ebin_b.join("app_b_mod.beam"),
        ]);
        let mods = resolve_keep_apps(&["app_a".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["app_a_mod", "app_b_mod", "inc_c_mod", "opt_d_mod"]);

        // Verify `{modules, [app_a_mod, app_a_dead]}` does NOT keep `app_a_dead`!
        let b_a = make_beam("app_a_mod", &["app_a_live"], &[], None);
        let b_a_live = make_beam("app_a_live", &[], &[], None);
        let b_a_dead = make_beam("app_a_dead", &[], &[], None);
        let b_b = make_beam("app_b_mod", &[], &[], None);
        let b_c = make_beam("inc_c_mod", &[], &[], None);
        let b_d = make_beam("opt_d_mod", &[], &[], None);
        let b_lib = make_beam("lib_helper", &[], &[], None);
        let inputs: Vec<&[u8]> = vec![&b_a, &b_a_live, &b_a_dead, &b_b, &b_c, &b_d, &b_lib];
        let rep = tree_shake_beams(
            &inputs,
            &TreeShakeConfig {
                roots: mods,
                include_runtime_hooks: false,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(rep.kept_modules, 5);
        assert_eq!(rep.pruned_names, vec!["app_a_dead", "lib_helper"]);

        // Missing required app must return a clear error.
        let err = resolve_keep_apps(&["no_such_app".into()], &search_dirs).unwrap_err();
        assert!(
            err.message.contains("no_such_app.app"),
            "unexpected error: {}",
            err.message
        );

        // OTP app(4) / Mix `optional: true`: an optional dep listed in BOTH `applications`
        // and `optional_applications` whose `.app` is absent must be skipped without error,
        // and Latin-1 bytes in description/comments must not fail `.app` loading.
        let mut latin1_app =
            b"{application, mix_opt_app, [{description, \"Caf\xe9\"}, {mod, {mix_opt_mod, []}}, {applications, [app_b, castore]}, {optional_applications, [castore]}]}."
                .to_vec();
        latin1_app.push(b'\n');
        std::fs::write(ebin_a.join("mix_opt_app.app"), &latin1_app).unwrap();
        let mix_mods = resolve_keep_apps(&["mix_opt_app".into()], &search_dirs).unwrap();
        assert_eq!(mix_mods, vec!["mix_opt_mod", "app_b_mod", "app_a_mod", "inc_c_mod", "opt_d_mod"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn parse_app_file_malformed_utf8_escapes_return_error_without_panic() {
        for bad in [
            "{application, a, [{description, \"\\^é\"}]}.",
            "{application, a, [{description, \"\\xé\"}]}.",
            "{application, a, [{description, \"\\x1é\"}]}.",
        ] {
            assert!(parse_app_file(bad, "bad.app").is_err(), "expected error for {bad}");
        }
    }

    #[test]
    fn keep_app_discovers_zero_beam_sibling_ebin() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_sibling_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let lib_root = dir.join("lib");
        let ebin_web = lib_root.join("web_app-0.1.0/ebin");
        let ebin_native = lib_root.join("native_dep-0.5.2/ebin");
        std::fs::create_dir_all(&ebin_web).unwrap();
        std::fs::create_dir_all(&ebin_native).unwrap();

        std::fs::write(
            ebin_web.join("web_app.app"),
            r#"{application, web_app, [
                {mod, {'Elixir.WebApp.Application', []}},
                {applications, [native_dep]}
            ]}."#,
        )
        .unwrap();
        // Zero-`.beam` pure C-library app: only `native_dep.app` exists in its `ebin/`.
        std::fs::write(
            ebin_native.join("native_dep.app"),
            r#"{application, native_dep, [{modules, []}, {applications, []}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs(&[ebin_web.join("Elixir.WebApp.beam")]);
        assert!(
            search_dirs.contains(&ebin_native),
            "expected sibling 0-.beam ebin {} in {:?}",
            ebin_native.display(),
            search_dirs
        );
        let mods = resolve_keep_apps(&["web_app".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["Elixir.WebApp.Application"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_prefers_explicit_input_parent_over_sibling_ebin() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_priority_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let lib_root = dir.join("lib");
        let ebin_bar = lib_root.join("bar-1.0/ebin");
        let ebin_foo_v1 = lib_root.join("foo-1.0/ebin");
        let ebin_foo_v2 = lib_root.join("foo-2.0/ebin");
        std::fs::create_dir_all(&ebin_bar).unwrap();
        std::fs::create_dir_all(&ebin_foo_v1).unwrap();
        std::fs::create_dir_all(&ebin_foo_v2).unwrap();

        // Stale older version on disk sorts before foo-2.0 alphabetically.
        std::fs::write(
            ebin_foo_v1.join("foo.app"),
            r#"{application, foo, [{mod, {foo_v1_mod, []}}]}."#,
        )
        .unwrap();
        std::fs::write(
            ebin_foo_v2.join("foo.app"),
            r#"{application, foo, [{mod, {foo_v2_mod, []}}]}."#,
        )
        .unwrap();

        // bar-1.0 comes first, triggering lib_root discovery; explicit foo-2.0 must still win.
        let search_dirs = collect_app_search_dirs(&[
            ebin_bar.join("bar.beam"),
            ebin_foo_v2.join("foo_v2_mod.beam"),
        ]);
        let mods = resolve_keep_apps(&["foo".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["foo_v2_mod"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_relative_ebin_discovers_sibling_with_cwd() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_rel_ebin_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let lib_root = dir.join("lib");
        let app_dir = lib_root.join("web_app-0.1.0");
        let ebin_native = lib_root.join("native_dep-0.5.2/ebin");
        std::fs::create_dir_all(app_dir.join("ebin")).unwrap();
        std::fs::create_dir_all(&ebin_native).unwrap();
        std::fs::write(
            ebin_native.join("native_dep.app"),
            r#"{application, native_dep, [{modules, []}, {applications, []}]}."#,
        )
        .unwrap();

        for rel in [PathBuf::from("ebin/x.beam"), PathBuf::from("./ebin/x.beam")] {
            let search_dirs = collect_app_search_dirs_inner(&[rel], &[], Some(&app_dir));
            assert!(
                search_dirs.contains(&ebin_native),
                "relative ebin input failed to discover sibling {} in {:?}",
                ebin_native.display(),
                search_dirs
            );
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_explicit_app_dir_ebin_and_lib_root() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_explicit_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let direct_ebin = dir.join("direct/ebin");
        let extra_lib = dir.join("extra_lib");
        let nested_ebin = extra_lib.join("nested_dep-1.0.0/ebin");
        std::fs::create_dir_all(&direct_ebin).unwrap();
        std::fs::create_dir_all(&nested_ebin).unwrap();

        std::fs::write(
            direct_ebin.join("top_app.app"),
            r#"{application, top_app, [{mod, {top_mod, []}}, {applications, [nested_dep]}]}."#,
        )
        .unwrap();
        std::fs::write(
            nested_ebin.join("nested_dep.app"),
            r#"{application, nested_dep, [{mod, {nested_mod, []}}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs_with_extra(&[], &[direct_ebin, extra_lib]);
        let mods = resolve_keep_apps(&["top_app".into()], &search_dirs).unwrap();
        assert_eq!(mods, vec!["top_mod", "nested_mod"]);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn keep_app_non_ebin_layout_does_not_scan_siblings() {
        let dir = std::env::temp_dir().join(format!(
            "beamc_keep_app_non_ebin_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let flat_a = dir.join("dir_a");
        let unrelated_sibling_ebin = dir.join("dir_b/ebin");
        std::fs::create_dir_all(&flat_a).unwrap();
        std::fs::create_dir_all(&unrelated_sibling_ebin).unwrap();

        std::fs::write(
            unrelated_sibling_ebin.join("unrelated.app"),
            r#"{application, unrelated, [{mod, {unrelated_mod, []}}]}."#,
        )
        .unwrap();

        let search_dirs = collect_app_search_dirs(&[flat_a.join("foo.beam")]);
        assert!(
            !search_dirs.contains(&unrelated_sibling_ebin),
            "non-ebin input layout must not scan sibling dirs: {:?}",
            search_dirs
        );
        assert!(resolve_keep_apps(&["unrelated".into()], &search_dirs).is_err());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
