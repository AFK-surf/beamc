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
}
