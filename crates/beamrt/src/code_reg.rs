//! Code and application metadata for a closed-world executable. Release
//! directories are discovered before the scheduler starts. Lookup is read-only.

use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::process::Process;
use crate::{atom, program, Eterm};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;

static RELEASE: OnceLock<Release> = OnceLock::new();

const OTP_PRELOADS: &[&str] = &[
    "persistent_term",
    "counters",
    "atomics",
    "erts_dirty_process_signal_handler",
    "erts_trace_cleaner",
    "erts_literal_area_collector",
    "erl_tracer",
    "erts_internal",
    "erlang",
    "erl_prim_loader",
    "prim_zip",
    "prim_net",
    "prim_socket",
    "socket_registry",
    "zlib",
    "prim_file",
    "prim_inet",
    "prim_eval",
    "prim_buffer",
    "init",
    "erl_init",
    "erts_code_purger",
];

const NATIVE_PRELOADS: &[&str] = &[
    "persistent_term",
    "counters",
    "atomics",
    "erts_internal",
    "erlang",
    "init",
];

struct Release {
    executable: Option<PathBuf>,
    root: Option<PathBuf>,
    bindir: Option<PathBuf>,
    erts_major: Option<u32>,
    apps: BTreeMap<String, PathBuf>,
    initial_modules_fetched: AtomicBool,
    path: Vec<PathBuf>,
}

pub(crate) fn init() {
    RELEASE.get_or_init(|| {
        let executable = std::env::current_exe().ok();
        let configured = std::env::var_os("BEAMRT_RELEASE_ROOT").map(PathBuf::from);
        let inferred = executable.as_deref().and_then(|exe| {
            let dir = exe.parent()?;
            if dir.file_name().is_some_and(|name| name == "bin") {
                dir.parent()
            } else {
                Some(dir)
            }
        });
        let root = configured.or_else(|| inferred.map(Path::to_path_buf));
        let (bindir, erts_major) = root
            .as_deref()
            .and_then(release_info)
            .unwrap_or_default();
        let apps = root
            .as_deref()
            .map_or_else(BTreeMap::new, |root| discover_apps(&root.join("lib")));
        let path = std::env::var_os("BEAMRT_CODE_PATH")
            .into_iter()
            .flat_map(|value| std::env::split_paths(&value).collect::<Vec<_>>())
            .chain(std::iter::once(PathBuf::from(".")))
            .chain(
                std::env::var_os("ERL_LIBS")
                    .into_iter()
                    .flat_map(|value| std::env::split_paths(&value).collect::<Vec<_>>())
                    .flat_map(|lib| discover_apps(&lib).into_values())
                    .chain(apps.values().cloned())
                    .map(|app| app.join("ebin"))
                    .filter(|dir| dir.is_dir()),
            )
            .collect();
        Release {
            executable,
            root,
            bindir,
            erts_major,
            apps,
            initial_modules_fetched: AtomicBool::new(false),
            path,
        }
    });
}

pub(crate) fn root_dir() -> Option<&'static Path> {
    RELEASE.get()?.root.as_deref()
}

pub(crate) fn bindir() -> Option<&'static Path> {
    RELEASE.get()?.bindir.as_deref()
}

pub(crate) fn erts_major() -> Option<u32> {
    RELEASE.get()?.erts_major
}

fn release_info(root: &Path) -> Option<(Option<PathBuf>, Option<u32>)> {
    let data = std::fs::read_to_string(root.join("releases/start_erl.data")).ok()?;
    let mut fields = data.split_whitespace();
    let version = fields.next()?;
    if version.contains(['/', '\\']) || matches!(version, "." | "..") {
        return None;
    }
    let bin = root.join(format!("erts-{version}")).join("bin");
    let erts_major = version.split('.').next().and_then(|major| major.parse().ok());
    Some((bin.is_dir().then_some(bin), erts_major))
}

/// OTP's code server takes the initial module locations once at startup.
pub(crate) fn fetch_loaded(p: &mut Process, _: &[Eterm]) -> BifResult {
    let Some(release) = RELEASE.get() else {
        return Ok(Eterm::NIL);
    };
    if release.initial_modules_fetched.swap(true, Ordering::AcqRel) {
        return Ok(Eterm::NIL);
    }
    let modules = program::modules();
    let dirs: Vec<_> = release
        .path
        .iter()
        .map(|dir| (dir, boot_dir_index(dir)))
        .collect();
    let mut entries = Vec::with_capacity(modules.len());
    for module in modules {
        if !crate::on_load::is_available(Eterm::from_atom(module)) {
            continue;
        }
        if let Some(name) = atom::name(module).filter(|name| !OTP_PRELOADS.contains(name)) {
            let path = beam_filename(name).and_then(|file| {
                let folded = file.to_ascii_lowercase();
                dirs.iter()
                    .filter(|(_, index)| {
                        !file.is_ascii()
                            || index
                                .as_ref()
                                .is_none_or(|files| files.contains(folded.as_bytes()))
                    })
                    .map(|(dir, _)| dir.join(&file))
                    .find(|path| path.is_file())
            });
            let location = location_term(p, path);
            if location.is_list() {
                let entry = heap::make_tuple(p, &[Eterm::from_atom(module), location]);
                entries.push(entry);
            }
        }
    }
    Ok(heap::make_list(p, &entries))
}

// Bootstrap is a one-time snapshot. Inventory names once so every missing .beam
// need not issue a stat in each directory. Fold ASCII case to keep possible hits
// on case-insensitive volumes, and use ordinary lookup for non-ASCII or incomplete
// inventories. The final stat still checks permissions, symlinks and file types.
fn boot_dir_index(dir: &Path) -> Option<HashSet<Vec<u8>>> {
    let mut files = HashSet::new();
    for item in std::fs::read_dir(dir).ok()? {
        let file = item.ok()?.file_name();
        let bytes = file.as_encoded_bytes();
        if !bytes.is_ascii() || bytes.ends_with(b".") || bytes.ends_with(b" ") {
            return None;
        }
        let folded = bytes.to_ascii_lowercase();
        if folded.ends_with(b".beam") {
            files.insert(folded);
        }
    }
    Some(files)
}

fn discover_apps(lib: &Path) -> BTreeMap<String, PathBuf> {
    let Ok(read) = std::fs::read_dir(lib) else {
        return BTreeMap::new();
    };
    let mut candidates = BTreeMap::new();
    for entry in read.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let filename = entry.file_name();
        let Some(directory) = filename.to_str() else {
            continue;
        };
        // Release versions begin with a digit. An unversioned path or a
        // hyphen in the application name is also valid.
        let (name, version) = directory
            .rsplit_once('-')
            .filter(|(name, version)| {
                !name.is_empty() && version.as_bytes().first().is_some_and(u8::is_ascii_digit)
            })
            .unwrap_or((directory, ""));
        let app_file = path.join("ebin").join(format!("{name}.app"));
        if !app_file.is_file() && !path.join("priv").is_dir() {
            continue;
        }
        let rank = (version_key(version), version.to_owned());
        let slot = candidates
            .entry(name.to_owned())
            .or_insert_with(|| (rank.clone(), path.clone()));
        if rank > slot.0 {
            *slot = (rank, path);
        }
    }
    candidates
        .into_iter()
        .map(|(name, (_, path))| (name, path))
        .collect()
}

fn version_key(version: &str) -> Vec<u64> {
    version
        .split('.')
        .map_while(|part| part.parse().ok())
        .collect()
}

fn name(term: Eterm) -> Result<&'static str, Exc> {
    if !term.is_atom() {
        return Err(Exc::badarg());
    }
    atom::name(term.atom_id()).ok_or_else(Exc::badarg)
}

fn is_available(module: Eterm) -> bool {
    name(module).is_ok_and(|s| {
        NATIVE_PRELOADS.contains(&s)
            || (program::has_module(module.atom_id()) && crate::on_load::is_available(module))
    })
}

pub(crate) fn loaded(p: &mut Process, _: &[Eterm]) -> BifResult {
    let mut modules = program::modules();
    modules.extend(NATIVE_PRELOADS.iter().map(|module| atom::intern(module)));
    modules.sort_unstable();
    modules.dedup();
    let terms: Vec<_> = modules
        .into_iter()
        .map(Eterm::from_atom)
        .filter(|&module| crate::on_load::is_available(module))
        .collect();
    Ok(heap::make_list(p, &terms))
}

pub(crate) fn pre_loaded(p: &mut Process, _: &[Eterm]) -> BifResult {
    let modules: Vec<_> = OTP_PRELOADS
        .iter()
        .filter_map(|s| {
            if NATIVE_PRELOADS.contains(s) {
                Some(atom::atom(s))
            } else {
                atom::lookup(s)
                    .filter(|module| program::has_module(*module))
                    .map(Eterm::from_atom)
            }
        })
        .collect();
    Ok(heap::make_list(p, &modules))
}

pub(crate) fn module_loaded(_: &mut Process, args: &[Eterm]) -> BifResult {
    name(args[0])?;
    Ok(Eterm::from_bool(is_available(args[0])))
}

pub(crate) fn get_path(p: &mut Process, _: &[Eterm]) -> BifResult {
    let path = RELEASE
        .get()
        .map_or(&[][..], |release| release.path.as_slice());
    let dirs: Vec<_> = path
        .iter()
        .map(|dir| heap::make_charlist(p, &dir.to_string_lossy()))
        .collect();
    Ok(heap::make_list(p, &dirs))
}

pub(crate) fn which(p: &mut Process, args: &[Eterm]) -> BifResult {
    let module = name(args[0]).map_err(|_| Exc::error(atom::atom("function_clause")))?;
    let loaded = is_loaded(p, args)?;
    if loaded != Eterm::FALSE {
        return Ok(loaded.tuple_elems()[1]);
    }
    // An OTP release can contain object files for modules excluded from the
    // executable. Report their location without adding them to the registry.
    Ok(beam_path(module).map_or_else(
        || atom::atom("non_existing"),
        |path| heap::make_charlist(p, &path.to_string_lossy()),
    ))
}

fn beam_filename(module: &str) -> Option<String> {
    let file = format!("{module}.beam");
    if Path::new(&file).file_name().and_then(|name| name.to_str()) != Some(file.as_str()) {
        return None;
    }
    Some(file)
}

fn beam_path(module: &str) -> Option<PathBuf> {
    let file = beam_filename(module)?;
    RELEASE
        .get()?
        .path
        .iter()
        .map(|dir| dir.join(&file))
        .find(|path| path.is_file())
}

pub(crate) fn is_loaded(p: &mut Process, args: &[Eterm]) -> BifResult {
    let module = name(args[0])?;
    if !is_available(args[0]) {
        return Ok(Eterm::FALSE);
    }
    let location = module_location(p, module);
    Ok(heap::make_tuple(p, &[atom::atom("file"), location]))
}

fn module_location(p: &mut Process, module: &str) -> Eterm {
    if OTP_PRELOADS.contains(&module) {
        return atom::atom("preloaded");
    }
    location_term(p, beam_path(module))
}

fn location_term(p: &mut Process, path: Option<PathBuf>) -> Eterm {
    match path.or_else(|| RELEASE.get()?.executable.clone()) {
        Some(path) => heap::make_charlist(p, &path.to_string_lossy()),
        None => atom::atom("embedded"),
    }
}

pub(crate) fn ensure_loaded(p: &mut Process, args: &[Eterm]) -> BifResult {
    name(args[0])?;
    if is_available(args[0]) {
        Ok(heap::make_tuple(p, &[atom::atom("module"), args[0]]))
    } else {
        Ok(heap::make_tuple(p, &[Eterm::ERROR, atom::atom("nofile")]))
    }
}

pub(crate) fn get_mode(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(atom::atom("embedded"))
}

pub(crate) fn lib_dir(p: &mut Process, args: &[Eterm]) -> BifResult {
    dir(p, args[0], None)
}

pub(crate) fn priv_dir(p: &mut Process, args: &[Eterm]) -> BifResult {
    dir(p, args[0], Some("priv"))
}

fn dir(p: &mut Process, app: Eterm, suffix: Option<&str>) -> BifResult {
    if !app.is_atom() && !app.is_list() {
        return Err(Exc::error(atom::atom("function_clause")));
    }
    let Some(text) = crate::bif::text_of(app) else {
        return Ok(heap::make_tuple(p, &[Eterm::ERROR, atom::atom("bad_name")]));
    };
    let found = RELEASE.get().and_then(|release| release.apps.get(&text));
    let Some(path) = found else {
        return Ok(heap::make_tuple(p, &[Eterm::ERROR, atom::atom("bad_name")]));
    };
    let path = suffix.map_or_else(|| path.clone(), |suffix| path.join(suffix));
    Ok(heap::make_charlist(p, &path.to_string_lossy()))
}

pub(crate) fn coverage_support(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::FALSE)
}

pub(crate) fn coverage_mode(_: &mut Process, args: &[Eterm]) -> BifResult {
    if args.first().is_some_and(|m| !is_available(*m)) {
        return Err(Exc::badarg());
    }
    Ok(atom::atom("none"))
}

pub(crate) fn set_coverage_mode(_: &mut Process, args: &[Eterm]) -> BifResult {
    let none = atom::atom("none");
    if args[0] != none {
        return Err(Exc::badarg());
    }
    Ok(none)
}

pub(crate) fn coverage_unavailable(_: &mut Process, _: &[Eterm]) -> BifResult {
    Err(Exc::badarg())
}

fn chunks(binary: &[u8]) -> Option<BTreeMap<[u8; 4], &[u8]>> {
    if binary.get(..4)? != b"FOR1" {
        return None;
    }
    let bytes = u32::from_be_bytes(binary.get(4..8)?.try_into().ok()?) as usize;
    let mut rest = binary
        .get(8..8usize.checked_add(bytes)?)?
        .strip_prefix(b"BEAM")?;
    let mut result = BTreeMap::new();
    while !rest.is_empty() {
        let id = rest.get(..4)?.try_into().ok()?;
        let size = u32::from_be_bytes(rest.get(4..8)?.try_into().ok()?) as usize;
        result.insert(id, rest.get(8..8usize.checked_add(size)?)?);
        let aligned = size.checked_add(3)? & !3;
        rest = rest.get(8usize.checked_add(aligned)?..)?;
    }
    Some(result)
}

pub(crate) fn beamfile_chunk(p: &mut Process, args: &[Eterm]) -> BifResult {
    let bytes = crate::binary::as_bytes(args[0]).ok_or_else(Exc::badarg)?;
    if args[1].proper_list_len() != Some(4) {
        return Err(Exc::badarg());
    }
    let mut id = [0u8; 4];
    for (slot, value) in id.iter_mut().zip(args[1].list_iter()) {
        *slot = value
            .as_small()
            .and_then(|n| u8::try_from(n).ok())
            .ok_or_else(Exc::badarg)?;
    }
    let chunk = chunks(bytes).and_then(|parts| parts.get(&id).copied());
    Ok(chunk.map_or(Eterm::UNDEFINED, |chunk| heap::make_binary(p, chunk)))
}

fn module_digest(bytes: &[u8]) -> Option<[u8; 16]> {
    let parts = chunks(bytes)?;
    let atoms = parts.get(b"AtU8").or_else(|| parts.get(b"Atom"))?;
    let mut material = atoms.to_vec();
    for tag in [b"Code", b"StrT", b"ImpT", b"ExpT"] {
        material.extend_from_slice(parts.get(tag)?);
    }
    if let Some(funs) = parts.get(b"FunT").filter(|funs| !funs.is_empty()) {
        let (count, records) = funs.split_at_checked(4)?;
        let (entries, remainder) = records.as_chunks::<24>();
        if !remainder.is_empty()
            || u32::from_be_bytes(count.try_into().ok()?) as usize != entries.len()
        {
            return None;
        }
        material.extend_from_slice(count);
        for entry in entries {
            material.extend_from_slice(&entry[..20]);
            // OTP ignores the legacy endian-dependent OldUniq field.
            material.extend_from_slice(&[0; 4]);
        }
    }
    for tag in [b"LitT", b"Meta", b"Recs", b"DbgB"] {
        if let Some(extra) = parts.get(tag) {
            material.extend_from_slice(extra);
        }
    }
    Some(crate::dist::md5::md5(&material))
}

pub(crate) fn beamfile_module_md5(p: &mut Process, args: &[Eterm]) -> BifResult {
    let bytes = crate::binary::as_bytes(args[0]).ok_or_else(Exc::badarg)?;
    Ok(module_digest(bytes).map_or(Eterm::UNDEFINED, |digest| heap::make_binary(p, &digest)))
}
