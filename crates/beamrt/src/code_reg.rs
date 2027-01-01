//! Code and application metadata for a closed-world executable. Release
//! directories are discovered before the scheduler starts. Lookup is read-only.

use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::process::Process;
use crate::{atom, program, Eterm};
use beamc_core::abi_names::tables::BUNDLE_ROOT;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;

static RELEASE: OnceLock<Release> = OnceLock::new();

/// The applications compiled into the executable (its bundle), sorted.
static EMBEDDED_APPS: OnceLock<Vec<&'static str>> = OnceLock::new();

pub(crate) fn set_embedded_apps(apps: impl IntoIterator<Item = &'static str>) {
    let mut apps: Vec<_> = apps.into_iter().collect();
    apps.sort_unstable();
    let _ = EMBEDDED_APPS.set(apps);
}

/// The executable's read-only file tree: `(path relative to the bundle root, bytes)`,
/// sorted by path. A directory is where a path has it as a prefix.
static EMBEDDED_FILES: OnceLock<Vec<(&'static str, &'static [u8])>> = OnceLock::new();

pub(crate) fn set_embedded_files(files: impl IntoIterator<Item = (&'static str, &'static [u8])>) {
    let mut files: Vec<_> = files.into_iter().collect();
    files.sort_unstable_by_key(|(path, _)| *path);
    let _ = EMBEDDED_FILES.set(files);
}

fn embedded_files() -> &'static [(&'static str, &'static [u8])] {
    EMBEDDED_FILES.get().map_or(&[], Vec::as_slice)
}

/// What a path inside the executable's file tree names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Embedded {
    File(&'static [u8]),
    Directory,
}

/// `path` relative to the bundle root, when the executable has a file tree and the
/// absolute `path` lies in it after `.`, `..` and repeated `/` are resolved by name
/// (the tree has no links). `Some("")` is the root itself.
pub(crate) fn embedded_path(path: &[u8]) -> Option<String> {
    if embedded_files().is_empty() {
        return None;
    }
    relative_to_root(path)
}

fn relative_to_root(path: &[u8]) -> Option<String> {
    let path = std::str::from_utf8(path).ok()?;
    if !path.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            part => parts.push(part),
        }
    }
    let (root, rest) = parts.split_first()?;
    (*root == &BUNDLE_ROOT[1..]).then(|| rest.join("/"))
}

/// The entries of `files` under the directory `dir` (`""`: all of them).
fn under<'a>(
    files: &'a [(&'static str, &'static [u8])],
    dir: &str,
) -> impl Iterator<Item = &'static str> + 'a {
    let prefix = if dir.is_empty() {
        String::new()
    } else {
        format!("{dir}/")
    };
    let start = files.partition_point(|(path, _)| *path < prefix.as_str());
    files[start..]
        .iter()
        .map_while(move |(path, _)| path.strip_prefix(prefix.as_str()))
}

fn lookup_in(files: &[(&'static str, &'static [u8])], relative: &str) -> Option<Embedded> {
    if let Ok(index) = files.binary_search_by_key(&relative, |(path, _)| *path) {
        return Some(Embedded::File(files[index].1));
    }
    under(files, relative).next().map(|_| Embedded::Directory)
}

fn list_in(files: &[(&'static str, &'static [u8])], dir: &str) -> Vec<&'static str> {
    let mut names: Vec<&'static str> = under(files, dir)
        .map(|rest| rest.split('/').next().unwrap_or(rest))
        .collect();
    // Sorted paths keep one directory's entries together.
    names.dedup();
    names
}

/// The file or directory at `relative` (from [`embedded_path`]) in the executable's tree.
pub(crate) fn embedded_lookup(relative: &str) -> Option<Embedded> {
    lookup_in(embedded_files(), relative)
}

/// The number of the tree's file whose bytes are `bytes` (its place in the file table,
/// from 1), as its inode number. No two files share their bytes' address and length: each
/// file's path lies before its bytes.
pub(crate) fn embedded_file_number(bytes: &'static [u8]) -> u32 {
    embedded_files()
        .iter()
        .position(|(_, data)| core::ptr::eq(*data, bytes))
        .map_or(0, |index| index as u32 + 1)
}

/// The names in the directory `relative` of the executable's tree.
pub(crate) fn embedded_list(relative: &str) -> Vec<&'static str> {
    list_in(embedded_files(), relative)
}

/// `<app>` of a release's `lib/<app>[-<vsn>]` directory name (a version begins with a
/// digit; a hyphen may also be part of the application's name).
fn app_of_lib_dir(directory: &str) -> &str {
    directory
        .rsplit_once('-')
        .filter(|(name, version)| {
            !name.is_empty() && version.as_bytes().first().is_some_and(u8::is_ascii_digit)
        })
        .map_or(directory, |(name, _)| name)
}

/// The name of `app`'s directory under `lib/` of the tree `files`, if it has files there.
fn tree_lib_dir(files: &[(&'static str, &'static [u8])], app: &str) -> Option<&'static str> {
    list_in(files, "lib")
        .into_iter()
        .find(|directory| app_of_lib_dir(directory) == app)
}

/// Where an application the executable carries is, under the bundle's one virtual root
/// and laid out as in an OTP release (`/__beamrt__/lib/<app>[-<vsn>][/<suffix>]`), and
/// whether that place comes before a release on disk.
///
/// An application with a priv directory in the tree lives in the tree, whatever is on
/// disk: its directory is never the union of the two. One that is only named in the
/// bundle, or has only its `.app` file there, is found on disk first, so that a program
/// run from a real release keeps reading that release's priv directories.
fn embedded_dir(
    files: &[(&'static str, &'static [u8])],
    apps: &[&str],
    app: &str,
    suffix: Option<&str>,
) -> Option<(String, bool)> {
    let lib_dir = tree_lib_dir(files, app);
    if lib_dir.is_none() {
        apps.binary_search(&app).ok()?;
    }
    let lib_dir = lib_dir.unwrap_or(app);
    let first = lookup_in(files, &format!("lib/{lib_dir}/priv")) == Some(Embedded::Directory);
    let mut dir = format!("{BUNDLE_ROOT}/lib/{lib_dir}");
    if let Some(suffix) = suffix {
        dir.push('/');
        dir.push_str(suffix);
    }
    Some((dir, first))
}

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
    /// `BEAMRT_RELEASE_ROOT` names the root (it is not inferred).
    root_configured: bool,
    bindir: Option<PathBuf>,
    erts_major: Option<u32>,
    apps: BTreeMap<String, PathBuf>,
    initial_modules_fetched: AtomicBool,
    path: Vec<PathBuf>,
}

#[cfg(target_os = "openbsd")]
fn executable_from_argv0(arg: &std::ffi::CStr) -> Option<PathBuf> {
    use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt};

    let name = std::ffi::OsStr::from_bytes(arg.to_bytes());
    let path = if arg.to_bytes().contains(&b'/') {
        PathBuf::from(name)
    } else {
        std::env::split_paths(&std::env::var_os("PATH")?)
            .map(|dir| dir.join(name))
            .find(|path| {
                path.metadata()
                    .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
            })?
    };
    std::fs::canonicalize(&path)
        .or_else(|_| std::path::absolute(&path))
        .ok()
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn init(#[cfg(target_os = "openbsd")] argv0: Option<&std::ffi::CStr>) {
    RELEASE.get_or_init(|| {
        #[cfg(not(target_os = "openbsd"))]
        let executable = std::env::current_exe().ok();
        // The standalone C main already has argv. Avoid the Rust std
        // current_exe implementation that interprets KERN_PROC_ARGV as pointers only.
        #[cfg(target_os = "openbsd")]
        let executable = argv0.and_then(executable_from_argv0);
        let configured = std::env::var_os("BEAMRT_RELEASE_ROOT").map(PathBuf::from);
        let inferred = executable.as_deref().and_then(|exe| {
            let dir = exe.parent()?;
            if dir.file_name().is_some_and(|name| name == "bin") {
                dir.parent()
            } else {
                Some(dir)
            }
        });
        let root_configured = configured.is_some();
        let root = configured.or_else(|| inferred.map(Path::to_path_buf));
        let (bindir, erts_major) = root
            .as_deref()
            .and_then(release_info)
            .unwrap_or_default();
        let release_apps = root
            .as_deref()
            .map_or_else(BTreeMap::new, |root| discover_apps(&root.join("lib")));
        // The applications of each `ERL_LIBS` directory, in the order given.
        let library_apps: Vec<BTreeMap<String, PathBuf>> = std::env::var_os("ERL_LIBS")
            .into_iter()
            .flat_map(|value| std::env::split_paths(&value).collect::<Vec<_>>())
            .map(|lib| discover_apps(&lib))
            .collect();
        let path = std::env::var_os("BEAMRT_CODE_PATH")
            .into_iter()
            .flat_map(|value| std::env::split_paths(&value).collect::<Vec<_>>())
            .chain(std::iter::once(PathBuf::from(".")))
            .chain(
                library_apps
                    .iter()
                    .flat_map(|apps| apps.values().cloned())
                    .chain(release_apps.values().cloned())
                    .map(|app| app.join("ebin"))
                    .filter(|dir| dir.is_dir()),
            )
            .collect();
        let apps = applications(release_apps, library_apps);
        Release {
            executable,
            root,
            root_configured,
            bindir,
            erts_major,
            apps,
            initial_modules_fetched: AtomicBool::new(false),
            path,
        }
    });
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn init() {
    RELEASE.get_or_init(|| Release {
        executable: None,
        root: None,
        root_configured: false,
        bindir: None,
        erts_major: None,
        apps: BTreeMap::new(),
        initial_modules_fetched: AtomicBool::new(false),
        path: code_dirs_in(embedded_files()).into_iter().map(PathBuf::from).collect(),
    });
}

/// Where each application on disk is, as OTP's code server answers `code:lib_dir/1`: from
/// the first directory of its code path that is the application's. The `ERL_LIBS`
/// directories come before the release's own `lib`, the first of them first.
#[cfg(any(not(target_arch = "wasm32"), test))]
fn applications(
    release: BTreeMap<String, PathBuf>,
    libraries: Vec<BTreeMap<String, PathBuf>>,
) -> BTreeMap<String, PathBuf> {
    let mut apps = release;
    for library in libraries.into_iter().rev() {
        apps.extend(library);
    }
    apps
}

/// The `ebin` directories of the applications in the executable's tree, when the release
/// root is one on disk (`BEAMRT_RELEASE_ROOT`). OTP's code server then lists only that
/// release's `lib` and `ERL_LIBS`, so an application the executable carries would not be
/// on the code path: once unloaded, `application:load/1` could not read its `.app` again.
/// With the tree as the root they are under `$ROOT/lib` already.
pub(crate) fn embedded_code_dirs() -> Vec<String> {
    let configured = RELEASE.get().is_some_and(|release| release.root_configured);
    if configured {
        code_dirs_in(embedded_files())
    } else {
        Vec::new()
    }
}

fn code_dirs_in(files: &[(&'static str, &'static [u8])]) -> Vec<String> {
    list_in(files, "lib")
        .into_iter()
        .map(|directory| format!("lib/{directory}/ebin"))
        .filter(|ebin| lookup_in(files, ebin) == Some(Embedded::Directory))
        .map(|ebin| format!("{BUNDLE_ROOT}/{ebin}"))
        .collect()
}

/// `code:root_dir/0`: the release on disk when `BEAMRT_RELEASE_ROOT` names one, else the
/// executable's own file tree when it has one, else the directory inferred from the
/// executable's place.
pub(crate) fn root_dir() -> Option<&'static Path> {
    let release = RELEASE.get()?;
    if !release.root_configured && !embedded_files().is_empty() {
        return Some(Path::new(BUNDLE_ROOT));
    }
    release.root.as_deref()
}

pub(crate) fn bindir() -> Option<&'static Path> {
    RELEASE.get()?.bindir.as_deref()
}

pub(crate) fn erts_major() -> Option<u32> {
    RELEASE.get()?.erts_major
}

#[cfg(not(target_arch = "wasm32"))]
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
/// Closed-world modules are already linked into the executable; report
/// `embedded` instead of issuing per-module `stat` calls and allocating a
/// full `.beam` charlist path for every module. `code:which/1` and
/// `code:is_loaded/1` still resolve on-disk `.beam` paths on demand.
pub(crate) fn fetch_loaded(p: &mut Process, _: &[Eterm]) -> BifResult {
    let Some(release) = RELEASE.get() else {
        return Ok(Eterm::NIL);
    };
    if release.initial_modules_fetched.swap(true, Ordering::AcqRel) {
        return Ok(Eterm::NIL);
    }
    let modules = program::modules();
    let embedded = atom::atom("embedded");
    let mut entries = Vec::with_capacity(modules.len());
    for module in modules {
        if !crate::on_load::is_available(Eterm::from_atom(module)) {
            continue;
        }
        if atom::name(module).is_some_and(|name| !OTP_PRELOADS.contains(&name)) {
            let entry = heap::make_tuple(p, &[Eterm::from_atom(module), embedded]);
            entries.push(entry);
        }
    }
    Ok(heap::make_list(p, &entries))
}

#[cfg(not(target_arch = "wasm32"))]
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

#[cfg(not(target_arch = "wasm32"))]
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

/// Whether the processes of the current scope have `module`.
pub(crate) fn is_available(module: Eterm) -> bool {
    name(module).is_ok_and(|s| {
        NATIVE_PRELOADS.contains(&s)
            || (program::has_module(module.atom_id()) && crate::on_load::is_available(module) && program::is_callable(module.atom_id()))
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
        .find(|path| {
            #[cfg(not(target_arch = "wasm32"))]
            {
                path.is_file()
            }
            #[cfg(target_arch = "wasm32")]
            {
                path.to_str()
                    .and_then(|path| embedded_path(path.as_bytes()))
                    .and_then(|relative| embedded_lookup(&relative))
                    .is_some_and(|entry| matches!(entry, Embedded::File(_)))
            }
        })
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
    // Where the files are is for the root scope to know.
    if !p.scope.is_root() {
        return atom::atom("embedded");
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
    let apps = EMBEDDED_APPS.get().map_or(&[][..], Vec::as_slice);
    let embedded = embedded_dir(embedded_files(), apps, &text, suffix);
    if let Some((dir, true)) = &embedded {
        return Ok(heap::make_charlist(p, dir));
    }
    let found = RELEASE.get().and_then(|release| release.apps.get(&text));
    let Some(path) = found else {
        // No release on disk has it: an application compiled into the executable is in
        // its bundle. (A static NIF library is not read from that directory:
        // `erlang:load_nif/2` finds it by module name.)
        return Ok(match embedded {
            Some((dir, _)) => heap::make_charlist(p, &dir),
            None => heap::make_tuple(p, &[Eterm::ERROR, atom::atom("bad_name")]),
        });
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

pub(crate) fn beamfile_module_md5(p: &mut Process, args: &[Eterm]) -> BifResult {
    let bytes = crate::binary::as_bytes(args[0]).ok_or_else(Exc::badarg)?;
    Ok(beamc_core::beam_md5::module_digest(bytes)
        .map_or(Eterm::UNDEFINED, |digest| heap::make_binary(p, &digest)))
}

#[cfg(test)]
mod tests {
    use super::{
        applications, code_dirs_in, embedded_dir, list_in, lookup_in, relative_to_root, Embedded,
    };
    use std::collections::BTreeMap;
    use std::path::PathBuf;

    #[test]
    fn code_dirs_are_the_ebin_directories_of_the_trees_applications() {
        let files: &[(&'static str, &'static [u8])] = &[
            ("bin/start.boot", b""),
            ("lib/a/ebin/a.app", b""),
            ("lib/b-1.2/ebin/b.app", b""),
            ("lib/b-1.2/ebin/b.beam", b""),
            ("lib/c/priv/x.so", b""),
            ("lib/ebin-less/ebinx", b""),
        ];
        assert_eq!(
            code_dirs_in(files),
            ["/__beamrt__/lib/a/ebin", "/__beamrt__/lib/b-1.2/ebin"]
        );
        assert!(code_dirs_in(&[]).is_empty());
    }

    #[test]
    fn erl_libs_applications_come_before_the_release_s_and_the_first_directory_wins() {
        let apps = |list: &[(&str, &str)]| -> BTreeMap<String, PathBuf> {
            list.iter()
                .map(|(app, dir)| (app.to_string(), PathBuf::from(dir)))
                .collect()
        };
        let release = apps(&[("kernel", "/otp/lib/kernel-11"), ("plug", "/otp/lib/plug-1")]);
        let first = apps(&[("plug", "/build/lib/plug"), ("mime", "/build/lib/mime")]);
        let second = apps(&[("mime", "/deps/lib/mime"), ("jason", "/deps/lib/jason")]);
        assert_eq!(
            applications(release.clone(), vec![first, second]),
            apps(&[
                ("jason", "/deps/lib/jason"),
                ("kernel", "/otp/lib/kernel-11"),
                ("mime", "/build/lib/mime"),
                ("plug", "/build/lib/plug"),
            ])
        );
        assert_eq!(applications(release.clone(), Vec::new()), release);
    }

    #[test]
    fn embedded_tree_resolves_files_and_implicit_directories() {
        let files: [(&'static str, &'static [u8]); 5] = [
            ("lib/web/priv/index.html", b"<html>"),
            ("lib/web/priv/static/a.js", b"a"),
            ("lib/web/priv/static/b.js", b""),
            ("lib/web/priv/static.txt", b"t"),
            ("lib/zoneinfo/priv/UTC", b"TZif"),
        ];
        let mut files = files.to_vec();
        files.sort_unstable_by_key(|(path, _)| *path);
        assert_eq!(lookup_in(&files, "lib/web/priv/index.html"), Some(Embedded::File(b"<html>")));
        assert_eq!(lookup_in(&files, "lib/web/priv/static/b.js"), Some(Embedded::File(b"")));
        for dir in ["", "lib", "lib/web", "lib/web/priv/static"] {
            assert_eq!(lookup_in(&files, dir), Some(Embedded::Directory), "{dir}");
        }
        // A name that is only the beginning of another is nothing.
        for missing in ["lib/we", "lib/web/priv/stat", "lib/web/priv/index.html/x", "etc"] {
            assert_eq!(lookup_in(&files, missing), None, "{missing}");
        }
        assert_eq!(list_in(&files, ""), ["lib"]);
        assert_eq!(list_in(&files, "lib"), ["web", "zoneinfo"]);
        assert_eq!(list_in(&files, "lib/web/priv"), ["index.html", "static.txt", "static"]);
        assert_eq!(list_in(&files, "lib/web/priv/static"), ["a.js", "b.js"]);
        assert!(list_in(&files, "lib/web/priv/index.html").is_empty());
    }

    #[test]
    fn only_absolute_paths_that_stay_under_the_bundle_root_are_embedded() {
        let rel = |path: &str| relative_to_root(path.as_bytes());
        assert_eq!(rel("/__beamrt__").as_deref(), Some(""));
        assert_eq!(rel("/__beamrt__/").as_deref(), Some(""));
        assert_eq!(rel("/__beamrt__/lib/web/priv").as_deref(), Some("lib/web/priv"));
        assert_eq!(rel("//__beamrt__/lib/./web//priv/").as_deref(), Some("lib/web/priv"));
        assert_eq!(rel("/__beamrt__/lib/web/../zoneinfo").as_deref(), Some("lib/zoneinfo"));
        assert_eq!(rel("/tmp/../__beamrt__/lib").as_deref(), Some("lib"));
        // Leaving the root is the host's file system.
        assert_eq!(rel("/__beamrt__/../etc/passwd"), None);
        assert_eq!(rel("/__beamrt__/lib/../../.."), None);
        assert_eq!(rel("/__beamrt__x/lib"), None);
        assert_eq!(rel("__beamrt__/lib"), None);
        assert_eq!(rel("/"), None);
        assert_eq!(relative_to_root(b"/__beamrt__/\xff"), None);
    }

    #[test]
    fn embedded_application_directories_follow_the_release_layout() {
        let apps = ["asn1", "crypto"];
        let named = |app, suffix| embedded_dir(&[], &apps, app, suffix);
        // Only named in the bundle: a release on disk comes first.
        assert_eq!(named("crypto", None), Some(("/__beamrt__/lib/crypto".into(), false)));
        assert_eq!(
            named("asn1", Some("priv")),
            Some(("/__beamrt__/lib/asn1/priv".into(), false))
        );
        // A module of an application is not an application.
        assert_eq!(named("asn1rt_nif", Some("priv")), None);
        assert_eq!(embedded_dir(&[], &[], "crypto", Some("priv")), None);

        // In the tree, an application's directory is named as in the release it came from.
        let mut files: Vec<(&'static str, &'static [u8])> = vec![
            ("bin/start.boot", b""),
            ("lib/kernel-11.0.4/ebin/kernel.app", b""),
            ("lib/my-app-2.0/ebin/my-app.app", b""),
            ("lib/web/ebin/web.app", b""),
            ("lib/web/priv/index.html", b""),
        ];
        files.sort_unstable_by_key(|(path, _)| *path);
        let in_tree = |app, suffix| embedded_dir(&files, &[], app, suffix);
        assert_eq!(
            in_tree("kernel", Some("priv")),
            Some(("/__beamrt__/lib/kernel-11.0.4/priv".into(), false))
        );
        assert_eq!(in_tree("my-app", None), Some(("/__beamrt__/lib/my-app-2.0".into(), false)));
        // With a priv directory there, the tree comes before the disk.
        assert_eq!(in_tree("web", None), Some(("/__beamrt__/lib/web".into(), true)));
        assert_eq!(in_tree("web", Some("priv")), Some(("/__beamrt__/lib/web/priv".into(), true)));
        assert_eq!(in_tree("my", None), None);
        assert_eq!(in_tree("bin", None), None);
    }
}
