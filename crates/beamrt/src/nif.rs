//! OTP 29 `erl_nif` C ABI (NIF API 2.18): dynamic `dlopen` `.so` NIFs and
//! statically linked `.a` NIFs (Track 5: opus-nif-dist-ets).
//!
//! * [`load_nif_dynamic`] — `dlopen(RTLD_NOW | RTLD_LOCAL)`, `nif_init` lookup,
//!   version / VM-variant / function-table validation, `load` callback, export
//!   registration (including `ERL_NIF_DIRTY_JOB_{CPU,IO}_BOUND`).
//! * [`link_static_nifs`] / [`register_static_nif`] / [`load_nif`] — statically linked
//!   NIFs whose `<lib>_nif_init` was linked into the executable (listed in the program's
//!   bundle by `beamc`, or registered by hand); `erlang:load_nif/2` resolves them by
//!   module name before trying the filesystem.
//! * [`call_nif`] — runs a NIF with a process-bound env, executes
//!   `enif_schedule_nif` continuations and dispatches dirty NIFs onto the dirty
//!   CPU / IO scheduler pools.
//! * [`api`] — every `enif_*` symbol of `erl_nif_api_funcs.h` exported with
//!   `#[no_mangle] extern "C"`, resolvable by `dlopen`ed libraries.
//!
//! Executables that load NIFs must export the `enif_*` symbols dynamically
//! (`-Wl,--export-dynamic-symbol=enif_*` on ELF, `-Wl,-exported_symbol,_enif_*`
//! on Apple ld). The standalone driver sets these flags for NIF-capable programs.

pub mod api;
pub mod atom;
pub(crate) mod builtin;
pub mod env;
pub mod exports;
pub mod ffi;
pub mod heap;
pub mod ioq;
pub mod printf;
pub mod resource;
pub mod select;
pub mod sync;
pub use crate::sys::nif as sys;

use crate::process::Process;
use core::ffi::{c_char, c_int, c_void, CStr};
use env::{EnvKind, ErlNifEnv, Scheduled};
use ffi::*;
use heap::{OwnedTerm, Term, NON_VALUE};
use std::cell::Cell;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicPtr, AtomicU64, Ordering};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::mpsc;
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};

pub use exports::ENIF_EXPORTS;

// ---------------------------------------------------------------------------
// Runtime hooks (installed by the scheduler / process subsystem — Track 4)
// ---------------------------------------------------------------------------

/// Services the NIF layer needs from the scheduler, mailboxes and registry.
/// Every method has a conservative default so NIFs work before Track 4 lands.
pub trait RuntimeHooks: Send + Sync {
    /// Delivers `msg` to the mailbox of `to` (local or external pid). Returns
    /// `false` when the receiver does not exist.
    fn send(&self, _to: Term, _msg: OwnedTerm) -> bool {
        false
    }
    /// `erlang:whereis/1` for registered process names.
    fn whereis(&self, _name: Term) -> Option<Term> {
        None
    }
    fn is_process_alive(&self, _pid: Term) -> bool {
        true
    }
    /// Starts monitoring `pid` on behalf of resource `res`. Returns `false` if
    /// the process is not alive. On exit call [`resource::deliver_down`].
    fn monitor_process(
        &self,
        _res: *mut resource::ResourceHdr,
        _pid: Term,
        _mon: &ErlNifMonitor,
    ) -> bool {
        false
    }
    fn demonitor_process(&self, _res: *mut resource::ResourceHdr, _mon: &ErlNifMonitor) -> bool {
        false
    }
    fn port_command(&self, _port: Term, _msg: OwnedTerm) -> bool {
        false
    }
    fn is_port_alive(&self, _port: Term) -> bool {
        false
    }
    fn whereis_port(&self, _name: Term) -> Option<Term> {
        None
    }
}

struct NoHooks;
impl RuntimeHooks for NoHooks {}

fn hooks_cell() -> &'static RwLock<Arc<dyn RuntimeHooks>> {
    static H: OnceLock<RwLock<Arc<dyn RuntimeHooks>>> = OnceLock::new();
    H.get_or_init(|| RwLock::new(Arc::new(NoHooks)))
}

/// Installs the runtime hooks (scheduler integration point).
pub fn set_runtime_hooks(h: Arc<dyn RuntimeHooks>) {
    *hooks_cell().write().unwrap_or_else(|e| e.into_inner()) = h;
}

pub fn hooks() -> Arc<dyn RuntimeHooks> {
    hooks_cell()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
}

// ---------------------------------------------------------------------------
// Scheduler thread types
// ---------------------------------------------------------------------------

thread_local! {
    static THREAD_TYPE: Cell<c_int> = const { Cell::new(ERL_NIF_THR_UNDEFINED) };
}

/// Marks the current OS thread as a scheduler of the given `ERL_NIF_THR_*` type.
pub fn set_thread_type(t: c_int) {
    THREAD_TYPE.with(|c| c.set(t));
}

pub fn thread_type() -> c_int {
    THREAD_TYPE.with(|c| c.get())
}

struct ThreadTypeGuard(c_int);
impl ThreadTypeGuard {
    fn enter(t: c_int) -> Self {
        let prev = thread_type();
        set_thread_type(t);
        ThreadTypeGuard(prev)
    }
}
impl Drop for ThreadTypeGuard {
    fn drop(&mut self) {
        set_thread_type(self.0);
    }
}

// ---------------------------------------------------------------------------
// Dirty schedulers
// ---------------------------------------------------------------------------

/// Which dirty pool a job runs on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirtyKind {
    Cpu,
    Io,
}

#[cfg(not(target_arch = "wasm32"))]
type Job = Box<dyn FnOnce() + Send>;

#[cfg(not(target_arch = "wasm32"))]
struct DirtyPool {
    tx: Mutex<mpsc::Sender<Job>>,
    threads: usize,
}

#[cfg(not(target_arch = "wasm32"))]
impl DirtyPool {
    fn start(kind: DirtyKind, threads: usize) -> Self {
        let (tx, rx) = mpsc::channel::<Job>();
        let rx = Arc::new(Mutex::new(rx));
        for i in 0..threads {
            let rx = Arc::clone(&rx);
            let name = match kind {
                DirtyKind::Cpu => format!("dirty_cpu_{}", i + 1),
                DirtyKind::Io => format!("dirty_io_{}", i + 1),
            };
            crate::sys::thread::Builder::new()
                .name(name)
                .spawn(move || {
                    set_thread_type(match kind {
                        DirtyKind::Cpu => ERL_NIF_THR_DIRTY_CPU_SCHEDULER,
                        DirtyKind::Io => ERL_NIF_THR_DIRTY_IO_SCHEDULER,
                    });
                    loop {
                        let job = rx.lock().unwrap_or_else(|e| e.into_inner()).recv();
                        match job {
                            Ok(j) => j(),
                            Err(_) => break,
                        }
                    }
                })
                .expect("spawn dirty scheduler");
        }
        DirtyPool {
            tx: Mutex::new(tx),
            threads,
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn dirty_pool(kind: DirtyKind) -> &'static DirtyPool {
    static CPU: OnceLock<DirtyPool> = OnceLock::new();
    static IO: OnceLock<DirtyPool> = OnceLock::new();
    match kind {
        DirtyKind::Cpu => CPU.get_or_init(|| {
            let n = crate::bif::logical_cpus();
            DirtyPool::start(DirtyKind::Cpu, n)
        }),
        DirtyKind::Io => IO.get_or_init(|| DirtyPool::start(DirtyKind::Io, 10)),
    }
}

/// Number of dirty scheduler threads of `kind`.
#[cfg(not(target_arch = "wasm32"))]
pub fn dirty_scheduler_count(kind: DirtyKind) -> usize {
    dirty_pool(kind).threads
}

/// Submits `job` to a dirty pool (asynchronous; the scheduler suspends the
/// calling process and resumes it from the job's completion).
#[cfg(not(target_arch = "wasm32"))]
pub fn submit_dirty(kind: DirtyKind, job: impl FnOnce() + Send + 'static) {
    let tx = dirty_pool(kind)
        .tx
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    tx.send(Box::new(job)).expect("dirty pool alive");
}

#[cfg(target_arch = "wasm32")]
pub fn dirty_scheduler_count(_: DirtyKind) -> usize {
    0
}

#[cfg(target_arch = "wasm32")]
pub fn submit_dirty(kind: DirtyKind, job: impl FnOnce() + Send + 'static) {
    let _guard = ThreadTypeGuard::enter(match kind {
        DirtyKind::Cpu => ERL_NIF_THR_DIRTY_CPU_SCHEDULER,
        DirtyKind::Io => ERL_NIF_THR_DIRTY_IO_SCHEDULER,
    });
    job();
}

fn dirty_kind(flags: u32) -> Option<DirtyKind> {
    if flags & ERL_NIF_DIRTY_JOB_CPU_BOUND != 0 {
        Some(DirtyKind::Cpu)
    } else if flags & ERL_NIF_DIRTY_JOB_IO_BOUND != 0 {
        Some(DirtyKind::Io)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Modules and exports
// ---------------------------------------------------------------------------

/// One exported NIF function.
pub struct NifExport {
    pub module: u32,
    pub name: u32,
    pub arity: u32,
    pub fptr: NifFptr,
    pub flags: u32,
    pub(crate) module_ptr: *const NifModule,
}

// SAFETY: function pointers and the leaked module pointer are immutable.
unsafe impl Send for NifExport {}
unsafe impl Sync for NifExport {}

impl NifExport {
    pub fn module(&self) -> &NifModule {
        // SAFETY: modules are registered for the process lifetime.
        unsafe { &*self.module_ptr }
    }
    pub fn dirty(&self) -> Option<DirtyKind> {
        dirty_kind(self.flags)
    }
}

/// A loaded NIF library bound to an Erlang module.
pub struct NifModule {
    pub name: String,
    pub atom: u32,
    pub path: Option<PathBuf>,
    pub entry: *const ErlNifEntry,
    pub(crate) priv_data: AtomicPtr<c_void>,
    handle: *mut c_void,
    pub(crate) on_halt: Mutex<Option<unsafe extern "C" fn(*mut c_void)>>,
    pub(crate) on_unload_thread: Mutex<Option<unsafe extern "C" fn(*mut c_void)>>,
    pub(crate) delay_halt: std::sync::atomic::AtomicBool,
    exports: OnceLock<ModuleExports>,
    next_in_bucket: AtomicPtr<NifModule>,
}

// SAFETY: the entry table and dl handle are immutable after load.
unsafe impl Send for NifModule {}
unsafe impl Sync for NifModule {}

impl NifModule {
    pub fn priv_data(&self) -> *mut c_void {
        self.priv_data.load(Ordering::Acquire)
    }
    pub fn exports(&self) -> &[Arc<NifExport>] {
        self.exports.get().map_or(&[], |exports| &exports.entries)
    }
    pub fn is_dynamic(&self) -> bool {
        !self.handle.is_null()
    }
}

struct ModuleExports {
    entries: Vec<Arc<NifExport>>,
    // Keep the library's declaration order for NifModule::exports().
    by_mfa: Box<[u32]>,
}

impl ModuleExports {
    fn new(entries: Vec<Arc<NifExport>>) -> Self {
        let by_mfa = if entries.len() <= 1 {
            Box::default()
        } else {
            // The validated function table length is a nonnegative c_int.
            let mut indices: Box<[_]> = (0..entries.len() as u32).collect();
            indices.sort_unstable_by_key(|&index| {
                let entry = &entries[index as usize];
                (entry.name, entry.arity, index)
            });
            indices
        };
        Self { entries, by_mfa }
    }

    fn lookup(&self, function: u32, arity: u32) -> Option<&Arc<NifExport>> {
        let wanted = (function, arity);
        if let [only] = self.entries.as_slice() {
            return ((only.name, only.arity) == wanted).then_some(only);
        }
        // Repeated exports have always used the last declaration.
        let end = self.by_mfa.partition_point(|&index| {
            let entry = &self.entries[index as usize];
            (entry.name, entry.arity) <= wanted
        });
        let &index = self.by_mfa.get(end.checked_sub(1)?)?;
        let entry = &self.entries[index as usize];
        ((entry.name, entry.arity) == wanted).then_some(entry)
    }
}

/// `erlang:load_nif/2` error reasons (`{error, {Reason, Text}}`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NifLoadError {
    /// `load_failed`: dlopen / nif_init lookup failed.
    LoadFailed(String),
    /// `bad_lib`: version, VM variant, name or function table mismatch.
    BadLib(String),
    /// `load`: the library's `load` callback returned non-zero.
    Load(c_int),
    /// `reload`: a NIF library is already loaded for this module.
    Reload,
    /// `upgrade`: hot upgrade is disabled in closed-world beamc.
    Upgrade,
}

impl NifLoadError {
    /// The `Reason` atom of `{error, {Reason, Text}}`.
    pub fn reason(&self) -> &'static str {
        match self {
            NifLoadError::LoadFailed(_) => "load_failed",
            NifLoadError::BadLib(_) => "bad_lib",
            NifLoadError::Load(_) => "load",
            NifLoadError::Reload => "reload",
            NifLoadError::Upgrade => "upgrade",
        }
    }
    pub fn text(&self) -> String {
        match self {
            NifLoadError::LoadFailed(s) => format!("Failed to load NIF library: '{s}'"),
            NifLoadError::BadLib(s) => format!("Library {s}"),
            NifLoadError::Load(rc) => format!("Library load-call unsuccessful ({rc})."),
            NifLoadError::Reload => {
                "NIF library already loaded (reload disallowed since OTP 20).".into()
            }
            NifLoadError::Upgrade => "Upgrade not supported by closed-world beamc.".into(),
        }
    }
}

impl core::fmt::Display for NifLoadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}: {}", self.reason(), self.text())
    }
}

impl std::error::Error for NifLoadError {}

#[derive(Default)]
struct Registry {
    modules: HashMap<String, Arc<NifModule>>,
    statics: HashMap<String, usize>,
    /// Static libraries the executable's bundle lists, by library name (`<name>_nif_init`),
    /// until `erlang:load_nif/2` first needs one: then it moves to `statics` under the
    /// name its `ErlNifEntry` gives.
    linked: HashMap<&'static str, NifInitFn>,
}

fn registry() -> &'static RwLock<Registry> {
    static R: OnceLock<RwLock<Registry>> = OnceLock::new();
    R.get_or_init(|| RwLock::new(Registry::default()))
}

/// The `nif_init` entry point of a NIF library.
pub type NifInitFn = unsafe extern "C" fn() -> *const ErlNifEntry;

/// Registers a statically linked NIF library (`<lib>_nif_init` from a `.a`).
/// The library becomes loadable via [`load_nif`] under its `ErlNifEntry::name`.
pub fn register_static_nif(entry: &'static ErlNifEntry) -> Result<String, NifLoadError> {
    // SAFETY: `entry.name` is a NUL-terminated static string.
    let name =
        unsafe { cstr(entry.name) }.ok_or_else(|| NifLoadError::BadLib("has no name".into()))?;
    registry()
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .statics
        .insert(name.clone(), entry as *const ErlNifEntry as usize);
    Ok(name)
}

/// Registers a static NIF by its init function.
///
/// # Safety
/// `init` must return a pointer to a static, valid `ErlNifEntry`.
pub unsafe fn register_static_nif_init(init: NifInitFn) -> Result<String, NifLoadError> {
    let e = init();
    if e.is_null() {
        return Err(NifLoadError::BadLib("init returned NULL".into()));
    }
    register_static_nif(&*e)
}

/// Makes the static NIF libraries linked into the executable (`(library name, its
/// `<name>_nif_init`)`, from the program's bundle) loadable by [`load_nif`]. No init
/// function runs before a module loads its library.
///
/// An init function must do nothing but return its library's `ErlNifEntry`, as
/// `ERL_NIF_INIT` defines it: it runs with the registry locked, and a module whose library
/// has another name makes the init functions of the libraries not yet asked run too.
pub fn link_static_nifs(libraries: impl IntoIterator<Item = (&'static str, NifInitFn)>) {
    registry()
        .write()
        .unwrap_or_else(|e| e.into_inner())
        .linked
        .extend(libraries);
}

/// The static library registered for `module`, if any. A library is normally named after
/// its module, and then only its own init function runs. With `any_library`, when none of
/// that name is linked, the remaining linked ones are asked for their names
/// (`STATIC_ERLANG_NIF_LIBNAME` lets the two differ).
fn static_entry(module: &str, any_library: bool) -> Option<usize> {
    let registered = |reg: &Registry| reg.statics.get(module).copied();
    {
        let reg = registry().read().unwrap_or_else(|e| e.into_inner());
        if let Some(entry) = registered(&reg) {
            return Some(entry);
        }
        if reg.linked.is_empty() {
            return None;
        }
    }
    let mut reg = registry().write().unwrap_or_else(|e| e.into_inner());
    let named: Vec<&'static str> = match reg.linked.get_key_value(module) {
        Some((&library, _)) => vec![library],
        None if any_library => reg.linked.keys().copied().collect(),
        None => return None,
    };
    for library in named {
        let Some(init) = reg.linked.remove(library) else {
            continue;
        };
        // SAFETY: the bundle lists `<library>_nif_init` functions of the linked libraries.
        let entry = unsafe { init() };
        // SAFETY: a non-null entry is the library's static `ErlNifEntry`.
        let Some(name) = (unsafe { entry.as_ref().and_then(|e| cstr(e.name)) }) else {
            continue;
        };
        // A library registered by hand under the same name keeps its place.
        reg.statics.entry(name).or_insert(entry as usize);
    }
    registered(&reg)
}

/// `erlang:load_nif(Path, LoadInfo)` for `module`: statically registered
/// libraries win; otherwise `Path` (with `.so` appended when missing) is
/// `dlopen`ed.
pub fn load_nif(module: &str, path: &str, load_info: Term) -> Result<Arc<NifModule>, NifLoadError> {
    if crate::certified::enabled() {
        return load_certified(module, load_info);
    }
    let stat = static_entry(module, false);
    if let Some(entry) = stat {
        return load_static(module, entry as *const ErlNifEntry, load_info);
    }
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(entry) = crate::net::builtin(module) {
        return load_static(module, entry, load_info);
    }
    if let Some(entry) = builtin_library(module) {
        return load_static(module, entry, load_info);
    }
    // Not a library's name and not built in: a linked library of another name may be for it.
    if let Some(entry) = static_entry(module, true) {
        return load_static(module, entry as *const ErlNifEntry, load_info);
    }
    #[cfg(target_arch = "wasm32")]
    {
        load_nif_dynamic(module, Path::new(path), load_info)
    }

    #[cfg(not(target_arch = "wasm32"))]
    {
        let mut p = PathBuf::from(path);
        if p.extension().is_none() || !p.exists() {
            let mut s = p.into_os_string();
            s.push(if cfg!(target_os = "windows") {
                ".dll"
            } else {
                ".so"
            });
            p = PathBuf::from(s);
        }
        load_nif_dynamic(module, &p, load_info)
    }
}

/// `erlang:load_nif/2` in a certified image: only a library beamrt carries loads (N-CLOSED);
/// any other (a `dlopen`ed or statically linked library) ends the instance.
fn load_certified(module: &str, load_info: Term) -> Result<Arc<NifModule>, NifLoadError> {
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(entry) = crate::net::builtin(module) {
        return load_static(module, entry, load_info);
    }
    if let Some(entry) = builtin_library(module) {
        return load_static(module, entry, load_info);
    }
    crate::fatal::gated("NIF library for", module, "", None)
}

/// The stand-in of a NIF function a certified image does not admit. Its callers end the
/// instance on it first, naming the function ([`check_gated`]: `nif_bridge::call_nif_xregs_ref`
/// and [`call_nif`]); should anything else call it, it ends the instance itself.
pub(crate) unsafe extern "C" fn gated_nif(
    _: *mut ErlNifEnv,
    _: core::ffi::c_int,
    _: *const ErlNifTerm,
) -> ErlNifTerm {
    crate::fatal::gated("NIF", "", "", None)
}

/// Ends the instance if `nif` is a function a certified image does not admit.
#[inline]
pub(crate) fn check_gated(nif: &NifExport) {
    if nif.fptr as usize == gated_nif as *const () as usize {
        gated_nif_call(nif);
    }
}

#[cold]
#[inline(never)]
fn gated_nif_call(nif: &NifExport) -> ! {
    let module = crate::atom::name(nif.module).unwrap_or("");
    let name = crate::atom::name(nif.name).unwrap_or("");
    crate::fatal::gated("NIF", module, name, Some(nif.arity))
}

/// Loads a statically registered NIF for `module`.
pub fn load_static_nif(module: &str, load_info: Term) -> Result<Arc<NifModule>, NifLoadError> {
    match static_entry(module, true) {
        Some(entry) => load_static(module, entry as *const ErlNifEntry, load_info),
        None => Err(NifLoadError::LoadFailed(format!(
            "no static NIF library registered for {module}"
        ))),
    }
}

/// The modules whose libraries are being loaded.
static LOADING: (Mutex<Vec<String>>, Condvar) = (Mutex::new(Vec::new()), Condvar::new());

/// The right to load the library of one module, until dropped.
///
/// OTP's `load_nif/2` runs under the code modification permission (`beam_jit_load_nif`), so
/// the `load` callback of a library never runs twice at once, and who comes second finds the
/// library loaded (`reload`) or, if the first load failed, loads it. Here only the loads of
/// one module wait for each other, on their threads: `load_nif/2` does not suspend its process.
struct Loading<'a>(&'a str);

impl<'a> Loading<'a> {
    fn begin(module: &'a str) -> Result<Self, NifLoadError> {
        let (modules, ended) = &LOADING;
        let mut modules = modules.lock().unwrap_or_else(|e| e.into_inner());
        while modules.iter().any(|m| m == module) {
            modules = ended.wait(modules).unwrap_or_else(|e| e.into_inner());
        }
        if loaded_module(module).is_some() {
            return Err(NifLoadError::Reload);
        }
        modules.push(module.to_owned());
        Ok(Loading(module))
    }
}

impl Drop for Loading<'_> {
    fn drop(&mut self) {
        let (modules, ended) = &LOADING;
        modules.lock().unwrap_or_else(|e| e.into_inner()).retain(|m| m != self.0);
        ended.notify_all();
    }
}

fn load_static(
    module: &str,
    entry: *const ErlNifEntry,
    load_info: Term,
) -> Result<Arc<NifModule>, NifLoadError> {
    let _loading = Loading::begin(module)?;
    install(module, None, entry, core::ptr::null_mut(), load_info)
}

/// The NIF library beamrt carries for `module`, as ERTS links some statically: `prim_file`,
/// `prim_buffer` and `zlib` (their BIF families, when the program links them), `prim_tty`
/// and `erl_tracer`. Their `on_load/0` functions load them with `erlang:load_nif/2`
/// (`erl_init:start/2` in OTP's boot, `prim_tty:load/0`).
fn builtin_library(module: &str) -> Option<&'static ErlNifEntry> {
    match module {
        beamc_core::abi_names::PRIM_TTY_NIF_MODULE => return Some(crate::prim_tty::entry()),
        "erl_tracer" => return Some(crate::erl_tracer::entry()),
        _ => {}
    }
    crate::bif::linked_bif_families()
        .into_iter()
        .find(|family| family.module == module)
        .and_then(|family| family.preloaded_nif)
        .map(|entry| entry())
}

/// `dlopen`s a NIF shared library and binds it to `module`.
#[cfg(not(target_arch = "wasm32"))]
pub fn load_nif_dynamic(
    module: &str,
    so_path: &Path,
    load_info: Term,
) -> Result<Arc<NifModule>, NifLoadError> {
    // Keep every `enif_*` symbol linked so the library's undefined references resolve.
    core::hint::black_box(&ENIF_EXPORTS);
    let _loading = Loading::begin(module)?;
    let cpath = resource::cstring(&so_path.to_string_lossy());
    // SAFETY: plain dlopen of a caller-chosen library.
    let handle = unsafe { sys::dlopen(cpath.as_ptr(), sys::RTLD_NOW | sys::RTLD_LOCAL) };
    if handle.is_null() {
        return Err(NifLoadError::LoadFailed(sys::last_dl_error()));
    }
    let mut init = unsafe { sys::dlsym(handle, c"nif_init".as_ptr()) };
    if init.is_null() {
        let alt = resource::cstring(&format!("{module}_nif_init"));
        init = unsafe { sys::dlsym(handle, alt.as_ptr()) };
    }
    if init.is_null() {
        unsafe { sys::dlclose(handle) };
        return Err(NifLoadError::LoadFailed(format!(
            "{}: undefined symbol: nif_init",
            so_path.display()
        )));
    }
    // SAFETY: `nif_init` has signature `ErlNifEntry* nif_init(void)`.
    let init: NifInitFn = unsafe { core::mem::transmute::<*mut c_void, NifInitFn>(init) };
    let entry = unsafe { init() };
    match install(
        module,
        Some(so_path.to_path_buf()),
        entry,
        handle,
        load_info,
    ) {
        Ok(m) => Ok(m),
        Err(e) => {
            unsafe { sys::dlclose(handle) };
            Err(e)
        }
    }
}

#[cfg(target_arch = "wasm32")]
pub fn load_nif_dynamic(
    _module: &str,
    _path: &Path,
    _load_info: Term,
) -> Result<Arc<NifModule>, NifLoadError> {
    Err(NifLoadError::LoadFailed(
        "dynamic NIF loading is unavailable on Wasm; link the NIF statically".to_owned(),
    ))
}

/// # Safety
/// `p` must be null or NUL-terminated.
unsafe fn cstr(p: *const c_char) -> Option<String> {
    if p.is_null() {
        None
    } else {
        Some(CStr::from_ptr(p).to_string_lossy().into_owned())
    }
}

fn validate_entry(
    module: &str,
    entry: *const ErlNifEntry,
) -> Result<Vec<(String, u32, NifFptr, u32)>, NifLoadError> {
    if entry.is_null() {
        return Err(NifLoadError::BadLib("nif_init returned NULL".into()));
    }
    // SAFETY: entry points at a static `ErlNifEntry` provided by the library.
    let e = unsafe { &*entry };
    if e.major < ERL_NIF_MIN_REQUIRED_MAJOR_VERSION_ON_LOAD
        || e.major > ERL_NIF_MAJOR_VERSION
        || (e.major == ERL_NIF_MAJOR_VERSION && e.minor > ERL_NIF_MINOR_VERSION)
    {
        return Err(NifLoadError::BadLib(format!(
            "version ({}.{}) does not match (or is not compatible with) the runtime ({}.{})",
            e.major, e.minor, ERL_NIF_MAJOR_VERSION, ERL_NIF_MINOR_VERSION
        )));
    }
    if e.minor >= 1 {
        let variant = unsafe { cstr(e.vm_variant) }.unwrap_or_default();
        if variant != ERL_NIF_VM_VARIANT {
            return Err(NifLoadError::BadLib(format!(
                "Library (vm variant {variant}) not compiled for this vm variant ({ERL_NIF_VM_VARIANT})."
            )));
        }
    }
    let lib_name = unsafe { cstr(e.name) }.unwrap_or_default();
    if lib_name != module {
        return Err(NifLoadError::BadLib(format!(
            "module name '{lib_name}' does not match calling module '{module}'"
        )));
    }
    if e.num_of_funcs < 0 || (e.num_of_funcs > 0 && e.funcs.is_null()) {
        return Err(NifLoadError::BadLib("Function table is corrupt".into()));
    }
    let mut out = Vec::with_capacity(e.num_of_funcs as usize);
    for i in 0..e.num_of_funcs as usize {
        // SAFETY: `funcs` has `num_of_funcs` entries.
        let f = unsafe { *e.funcs.add(i) };
        let name = unsafe { cstr(f.name) }
            .ok_or_else(|| NifLoadError::BadLib("Function name missing".into()))?;
        let fptr = f
            .fptr
            .ok_or_else(|| NifLoadError::BadLib(format!("Function {name} has NULL fptr")))?;
        if f.arity > 255 {
            return Err(NifLoadError::BadLib(format!(
                "Function {name}/{} has too large arity",
                f.arity
            )));
        }
        let flags = if e.minor >= 7 { f.flags } else { 0 };
        if flags & !(ERL_NIF_DIRTY_JOB_CPU_BOUND | ERL_NIF_DIRTY_JOB_IO_BOUND) != 0
            || flags == (ERL_NIF_DIRTY_JOB_CPU_BOUND | ERL_NIF_DIRTY_JOB_IO_BOUND)
        {
            return Err(NifLoadError::BadLib(format!(
                "Illegal flags field value {flags} for NIF {name}"
            )));
        }
        if name.is_empty() || name.chars().count() > atom::MAX_ATOM_CHARACTERS {
            return Err(NifLoadError::BadLib(format!(
                "Function name '{name}' is not a valid atom"
            )));
        }
        out.push((name, f.arity, fptr, flags));
    }
    Ok(out)
}

/// Loads the library of `module`, which the caller holds [`Loading`] for.
fn install(
    module: &str,
    path: Option<PathBuf>,
    entry: *const ErlNifEntry,
    handle: *mut c_void,
    load_info: Term,
) -> Result<Arc<NifModule>, NifLoadError> {
    let funcs = validate_entry(module, entry)?;
    let mod_atom = atom::intern(module)
        .map_err(|_| NifLoadError::BadLib("module name is not an atom".into()))?;
    let m = Arc::new(NifModule {
        name: module.to_owned(),
        atom: mod_atom,
        path,
        entry,
        priv_data: AtomicPtr::new(core::ptr::null_mut()),
        handle,
        on_halt: Mutex::new(None),
        on_unload_thread: Mutex::new(None),
        delay_halt: std::sync::atomic::AtomicBool::new(false),
        exports: OnceLock::new(),
        next_in_bucket: AtomicPtr::new(core::ptr::null_mut()),
    });
    // SAFETY: entry validated above.
    let e = unsafe { &*entry };
    if let Some(load) = e.load {
        let mut priv_data: *mut c_void = core::ptr::null_mut();
        let mut env = ErlNifEnv::new(EnvKind::Load);
        env.module = Arc::as_ptr(&m);
        env.load_priv = &mut priv_data;
        // SAFETY: calling the library's load callback per the erl_nif contract.
        let rc = unsafe { load(&mut env, &mut priv_data, load_info) };
        if rc != 0 {
            return Err(NifLoadError::Load(rc));
        }
        m.priv_data.store(priv_data, Ordering::Release);
    }
    let gated = crate::certified::enabled();
    let exports: Vec<Arc<NifExport>> = funcs
        .into_iter()
        .map(|(name, arity, fptr, flags)| {
            // A certified image runs no NIF function its admitted list does not hold: the
            // call ends the instance instead (`call_nif_xregs_ref`, R-RT-BIF-GATE).
            let fptr = if gated && !crate::certified::admitted(module, &name, arity as usize) {
                gated_nif as NifFptr
            } else {
                fptr
            };
            Arc::new(NifExport {
                module: mod_atom,
                name: atom::atom(&name),
                arity,
                fptr,
                flags,
                module_ptr: Arc::as_ptr(&m),
            })
        })
        .collect();
    let has_exports = !exports.is_empty();
    let _ = m.exports.set(ModuleExports::new(exports));
    let mut reg = registry().write().unwrap_or_else(|e| e.into_inner());
    reg.modules.insert(module.to_owned(), Arc::clone(&m));
    if has_exports {
        // Writers hold the registry lock. The registry keeps every published module
        // alive, and each link is immutable after its module is published.
        let bucket = export_bucket(mod_atom);
        m.next_in_bucket
            .store(bucket.load(Ordering::Relaxed), Ordering::Relaxed);
        bucket.store(Arc::as_ptr(&m).cast_mut(), Ordering::Release);
        let (word, mask) = module_bit(mod_atom);
        NIF_MODULES[word].fetch_or(mask, Ordering::Release);
        NIF_GEN.fetch_add(1, Ordering::Release);
        crate::exports::invalidate_call_cache();
    }
    Ok(m)
}

// A loaded module and its exports stay registered for the lifetime of the runtime.
const NIF_EXPORT_BUCKETS: usize = 1024;
static NIF_EXPORTS_BY_MODULE: [AtomicPtr<NifModule>; NIF_EXPORT_BUCKETS] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; NIF_EXPORT_BUCKETS];

#[inline]
fn export_bucket(module: u32) -> &'static AtomicPtr<NifModule> {
    &NIF_EXPORTS_BY_MODULE[module as usize % NIF_EXPORT_BUCKETS]
}

pub(crate) const NIF_MODULE_WORDS: usize = crate::atom::MAX_ATOMS.div_ceil(u64::BITS as usize);
/// A bit for each module a library with NIFs is loaded for, as far as a scope is concerned.
pub(crate) type NifModules = [AtomicU64; NIF_MODULE_WORDS];
pub(crate) static NIF_MODULES: crate::pad::CachePadded<NifModules> =
    crate::pad::CachePadded::new([const { AtomicU64::new(0) }; NIF_MODULE_WORDS]);
/// What a scope sees that may not call NIFs: no module has any, so its processes run the Erlang
/// functions they stand in for.
pub(crate) static NO_NIF_MODULES: NifModules = [const { AtomicU64::new(0) }; NIF_MODULE_WORDS];
// A release increment follows publication of each module's export table. A cached miss
// is valid only as long as no later publication can have satisfied it.
pub(crate) static NIF_GEN: AtomicU64 = AtomicU64::new(0);

#[inline]
fn module_bit(module: u32) -> (usize, u64) {
    let (word, bit) = beamc_core::abi_names::nif::module_bit(module);
    (word as usize, 1 << bit)
}

/// Looks up the NIF implementing `module:function/arity`.
#[inline]
pub fn lookup(module: u32, function: u32, arity: u32) -> Option<Arc<NifExport>> {
    lookup_export(module, function, arity).cloned()
}

type ExportKey = (u32, u32, u32);
const EXPORT_CACHE_SLOTS: usize = 64;

#[derive(Clone, Copy)]
struct CachedExport {
    key: ExportKey,
    export: Option<&'static Arc<NifExport>>,
    generation: u64,
}

thread_local! {
    static EXPORT_CACHE: [Cell<Option<CachedExport>>; EXPORT_CACHE_SLOTS] =
        const { [const { Cell::new(None) }; EXPORT_CACHE_SLOTS] };
}

#[inline]
fn export_cache_slot((module, function, arity): ExportKey) -> usize {
    // Keep the three fields distinct before mixing. Adding adjacent function ids and
    // adjacent arities directly makes alternating adjacent exports evict one another.
    let key = (u64::from(module) << 42) ^ (u64::from(function) << 21) ^ u64::from(arity);
    let hash = key.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (hash >> (u64::BITS - EXPORT_CACHE_SLOTS.trailing_zeros())) as usize
}

/// Borrows a NIF export from a permanently registered module.
#[inline]
pub(crate) fn lookup_export(
    module: u32,
    function: u32,
    arity: u32,
) -> Option<&'static Arc<NifExport>> {
    lookup_export_in(&NIF_MODULES, module, function, arity)
}

/// The NIF a process calls whose scope sees `modules` (`Process::nif_modules`).
#[inline]
pub(crate) fn lookup_export_in(
    modules: &NifModules,
    module: u32,
    function: u32,
    arity: u32,
) -> Option<&'static Arc<NifExport>> {
    if !module_may_override(modules, module) {
        return None;
    }
    let key = (module, function, arity);
    EXPORT_CACHE.with(|cache| {
        let slot = &cache[export_cache_slot(key)];
        if let Some(entry) = slot.get() {
            // Published exports are immutable, so a positive hit needs no generation load.
            if entry.key == key
                && (entry.export.is_some() || entry.generation == NIF_GEN.load(Ordering::Acquire))
            {
                return entry.export;
            }
        }
        // Snapshot before looking up the key: a racing publish may invalidate a miss,
        // but an old miss can never be recorded with the new generation.
        let generation = NIF_GEN.load(Ordering::Acquire);
        let export = lookup_slow(module, function, arity);
        slot.set(Some(CachedExport {
            key,
            export,
            generation,
        }));
        export
    })
}

#[inline]
pub(crate) fn module_may_override(modules: &NifModules, module: u32) -> bool {
    let (word, mask) = module_bit(module);
    modules
        .get(word)
        .is_some_and(|bits| bits.load(Ordering::Acquire) & mask != 0)
}

#[inline(never)]
fn lookup_slow(module: u32, function: u32, arity: u32) -> Option<&'static Arc<NifExport>> {
    let mut next = export_bucket(module).load(Ordering::Acquire);
    // SAFETY: published pointers are owned by the permanent registry. The acquire
    // reads the fully initialized head and the immutable links to older entries.
    while let Some(entry) = unsafe { next.as_ref() } {
        if entry.atom == module {
            return entry.exports.get()?.lookup(function, arity);
        }
        next = entry.next_in_bucket.load(Ordering::Relaxed);
    }
    None
}

/// Looks up by names.
pub fn lookup_by_name(module: &str, function: &str, arity: u32) -> Option<Arc<NifExport>> {
    lookup(atom::lookup(module)?, atom::lookup(function)?, arity)
}

pub fn loaded_module(module: &str) -> Option<Arc<NifModule>> {
    registry()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .modules
        .get(module)
        .cloned()
}

/// Runs `on_halt` callbacks of every loaded NIF library (called at `erlang:halt/1`).
pub fn run_on_halt() {
    let mods: Vec<Arc<NifModule>> = registry()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .modules
        .values()
        .cloned()
        .collect();
    for m in mods {
        let cb = *m.on_halt.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(cb) = cb {
            // SAFETY: callback registered by the library via enif_set_option.
            unsafe { cb(m.priv_data()) };
        }
    }
}

// ---------------------------------------------------------------------------
// Calling NIFs
// ---------------------------------------------------------------------------

/// How a NIF call finished.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NifOutcome {
    /// Normal return value.
    Return(Term),
    /// `error` exception with this reason (`enif_raise_exception` / `enif_make_badarg`).
    Error(Term),
}

/// Result of [`call_nif`]: the outcome's terms live in `env.heap` until the
/// caller copies them onto the process heap and drops the env.
pub struct NifCallResult {
    pub env: Box<ErlNifEnv<'static>>,
    pub outcome: NifOutcome,
    /// Dirty pool the final step ran on, if any.
    pub ran_dirty: Option<DirtyKind>,
    /// Number of `enif_schedule_nif` continuations executed.
    pub continuations: usize,
}

/// Calling-process information for a NIF call.
#[derive(Clone, Copy)]
pub struct Caller {
    pub pid: Option<Term>,
    pub ctx: *mut crate::process::ProcessCtx,
}

impl Default for Caller {
    fn default() -> Self {
        Caller {
            pid: None,
            ctx: core::ptr::null_mut(),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct SendPtr<T>(*mut T);
// SAFETY: the caller blocks until the dirty job finishes, so the pointee is never shared concurrently.
#[cfg(not(target_arch = "wasm32"))]
unsafe impl<T> Send for SendPtr<T> {}

/// Calls a dirty NIF job synchronously from a caller outside the process
/// migration path. Platform dispatch owns the wait for completion.
#[cfg(not(target_arch = "wasm32"))]
fn call_on_dirty(kind: DirtyKind, job: impl FnOnce() -> Term + Send + 'static) -> Term {
    let (send, receive) = mpsc::channel();
    submit_dirty(kind, move || {
        let _ = send.send(job());
    });
    receive.recv().expect("dirty scheduler returned")
}

fn invoke(env: &mut ErlNifEnv<'static>, fptr: NifFptr, args: &[Term], dirty: Option<DirtyKind>) -> Term {
    let argc = args.len() as c_int;
    let argv = args.as_ptr();
    #[cfg(not(target_arch = "wasm32"))]
    if let Some(kind) = dirty {
        let envp = SendPtr(env as *mut ErlNifEnv);
        let argvp = SendPtr(argv.cast_mut());
        return call_on_dirty(kind, move || {
            let envp = envp;
            let argvp = argvp;
            // SAFETY: the call completes before the submitting thread
            // accesses either borrowed pointer again.
            unsafe { fptr(envp.0, argc, argvp.0) }
        });
    }
    #[cfg(target_arch = "wasm32")]
    if let Some(kind) = dirty {
        let _guard = ThreadTypeGuard::enter(match kind {
            DirtyKind::Cpu => ERL_NIF_THR_DIRTY_CPU_SCHEDULER,
            DirtyKind::Io => ERL_NIF_THR_DIRTY_IO_SCHEDULER,
        });
        // The single scheduler keeps ownership of the process and env.
        return unsafe { fptr(env, argc, argv) };
    }
    let _guard = if thread_type() == ERL_NIF_THR_UNDEFINED {
        Some(ThreadTypeGuard::enter(ERL_NIF_THR_NORMAL_SCHEDULER))
    } else {
        None
    };
    // SAFETY: erl_nif calling convention.
    unsafe { fptr(env, argc, argv) }
}

/// Calls `nif` with `args` (which must stay valid for the call) on behalf of `caller`.
pub fn call_nif(nif: &NifExport, args: &[Term], caller: Caller) -> NifCallResult {
    check_gated(nif);
    let mut env = ErlNifEnv::boxed_for_process(nif.module_ptr, caller.pid, caller.ctx);
    let mut fptr = nif.fptr;
    let mut flags = nif.flags;
    let mut owned_args: Vec<Term>;
    let mut cur_args: &[Term] = args;
    let mut continuations = 0;
    loop {
        let dirty = dirty_kind(flags);
        let r = invoke(&mut env, fptr, cur_args, dirty);
        if env.has_exception() {
            let reason = env.exception;
            return NifCallResult {
                env,
                outcome: NifOutcome::Error(reason),
                ran_dirty: dirty,
                continuations,
            };
        }
        match env.scheduled.take() {
            Some(Scheduled {
                fptr: f,
                flags: fl,
                args: a,
                ..
            }) => {
                continuations += 1;
                fptr = f;
                flags = fl;
                owned_args = a;
                cur_args = &owned_args;
            }
            None => {
                return NifCallResult {
                    env,
                    outcome: NifOutcome::Return(r),
                    ran_dirty: dirty,
                    continuations,
                };
            }
        }
    }
}

/// Where an in-flight NIF is in the scheduler migration protocol.
#[derive(Debug, Clone, Copy)]
pub enum NifPhase {
    Normal,
    ToDirty(DirtyKind),
    Back(NifOutcome),
}

enum NifArgs {
    Inline { words: [Term; 16], len: usize },
    Owned(Vec<Term>),
}

impl NifArgs {
    fn from_xregs(process: &Process, arity: usize) -> Self {
        let mut words = [0; 16];
        if let Some(dst) = words.get_mut(..arity) {
            for (index, word) in dst.iter_mut().enumerate() {
                *word = process.x(index).0;
            }
            Self::Inline { words, len: arity }
        } else {
            Self::Owned((0..arity).map(|index| process.x(index).0).collect())
        }
    }

    fn as_slice(&self) -> &[Term] {
        match self {
            Self::Inline { words, len } => &words[..*len],
            Self::Owned(words) => words,
        }
    }
}

/// A NIF call that can migrate with its process. It carries only term words and
/// continuation state. Each scheduler constructs a fresh, scoped env while it owns
/// the process. Moving GC is deferred while the call is parked in Process::nif_call.
pub struct NifCall {
    module: *const NifModule,
    fptr: NifFptr,
    flags: u32,
    args: NifArgs,
    timeslice_pct: i32,
    pub phase: NifPhase,
}

// SAFETY: module metadata is immutable and permanent. The call and its term words
// move with the exclusively owned process. No environment or allocator loan is stored.
unsafe impl Send for NifCall {}

impl NifCall {
    /// Fast path for normal (non-dirty) NIFs with `arity <= 16`: avoids zeroing a 128-byte
    /// argument buffer and skips constructing `NifCall` unless `enif_schedule_nif` is invoked.
    #[inline]
    pub(crate) fn run_normal_inline(
        nif: &NifExport,
        process: &mut Process,
        arity: usize,
    ) -> Result<NifOutcome, Box<Self>> {
        debug_assert!(dirty_kind(nif.flags).is_none() && arity <= 16);
        let mut words = [core::mem::MaybeUninit::<Term>::uninit(); 16];
        for (index, slot) in words[..arity].iter_mut().enumerate() {
            slot.write(process.x(index).0);
        }
        let _g = if thread_type() == ERL_NIF_THR_UNDEFINED {
            Some(ThreadTypeGuard::enter(ERL_NIF_THR_NORMAL_SCHEDULER))
        } else {
            None
        };
        let mut env = ErlNifEnv::on_process(nif.module_ptr, process);
        // SAFETY: `words[..arity]` was initialized above and `env` stays live for the call.
        let result = unsafe {
            (nif.fptr)(&mut env, arity as c_int, words.as_ptr().cast())
        };
        if env.has_exception() {
            return Ok(NifOutcome::Error(env.exception));
        }
        match env.scheduled.take() {
            None => Ok(NifOutcome::Return(result)),
            Some(Scheduled {
                fptr, flags, args, ..
            }) => {
                let mut call = Box::new(Self {
                    module: nif.module_ptr,
                    fptr,
                    flags,
                    args: NifArgs::Owned(args),
                    timeslice_pct: env.timeslice_pct,
                    phase: NifPhase::Normal,
                });
                if process.ctx.reds_left.get() <= 0 {
                    call.timeslice_pct = 0;
                    return Err(call);
                }
                match call.run_here(process, None) {
                    Some(out) => Ok(out),
                    None => Err(call),
                }
            }
        }
    }

    pub(crate) fn prepare(nif: &NifExport, process: &Process, arity: usize) -> Self {
        Self {
            module: nif.module_ptr,
            fptr: nif.fptr,
            flags: nif.flags,
            args: NifArgs::from_xregs(process, arity),
            timeslice_pct: 0,
            phase: NifPhase::Normal,
        }
    }

    pub fn next_kind(&self) -> Option<DirtyKind> {
        dirty_kind(self.flags)
    }

    /// Executes continuations on the current owner until a step needs another scheduler.
    pub(crate) fn run_here(
        &mut self,
        process: &mut Process,
        here: Option<DirtyKind>,
    ) -> Option<NifOutcome> {
        if self.next_kind() != here {
            return None;
        }
        let _g = match here {
            None if thread_type() == ERL_NIF_THR_UNDEFINED => {
                Some(ThreadTypeGuard::enter(ERL_NIF_THR_NORMAL_SCHEDULER))
            }
            None => None,
            Some(DirtyKind::Cpu) => Some(ThreadTypeGuard::enter(ERL_NIF_THR_DIRTY_CPU_SCHEDULER)),
            Some(DirtyKind::Io) => Some(ThreadTypeGuard::enter(ERL_NIF_THR_DIRTY_IO_SCHEDULER)),
        };
        let mut env = ErlNifEnv::on_process(self.module, process);
        env.timeslice_pct = self.timeslice_pct;
        loop {
            let args = self.args.as_slice();
            // SAFETY: args and the process-bound env stay live on this thread
            // for the duration of this invocation.
            let result = unsafe {
                (self.fptr)(&mut env, args.len() as c_int, args.as_ptr().cast())
            };
            if env.has_exception() {
                return Some(NifOutcome::Error(env.exception));
            }
            let Some(Scheduled { fptr, flags, args, .. }) = env.scheduled.take() else {
                return Some(NifOutcome::Return(result));
            };
            self.fptr = fptr;
            self.flags = flags;
            self.args = NifArgs::Owned(args);
            // SAFETY: a process-bound env borrows the process for this loop.
            if unsafe { env.context() }.is_some_and(|ctx| ctx.reds_left.get() <= 0) {
                self.timeslice_pct = 0;
                return None;
            }
            if self.next_kind() != here {
                self.timeslice_pct = env.timeslice_pct;
                return None;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// C entry points for compiled code / generated startup code
// ---------------------------------------------------------------------------

/// Registers a statically linked NIF library by hand, for a host program that is not a
/// `beamc` executable (whose bundle lists the libraries among its link inputs: see
/// [`link_static_nifs`]). Returns 0 on success.
///
/// # Safety
/// `init` must be a valid `nif_init`-style function.
#[no_mangle]
pub unsafe extern "C" fn beamrt_register_static_nif(init: Option<NifInitFn>) -> c_int {
    match init {
        Some(f) => match register_static_nif_init(f) {
            Ok(_) => 0,
            Err(_) => -1,
        },
        None => -1,
    }
}

/// `erlang:load_nif/2` runtime helper (`abi::SYM_LOAD_NIF`). `path` is a
/// NUL-terminated file path, `module_atom` the calling module. Returns 0 on
/// success, otherwise a positive code (1 load_failed, 2 bad_lib, 3 load, 4 reload, 5 upgrade).
///
/// # Safety
/// `path` must be NUL-terminated.
#[no_mangle]
pub unsafe extern "C" fn beamrt_load_nif(
    module_atom: u64,
    path: *const c_char,
    load_info: u64,
) -> c_int {
    let Some(module) = heap::atom_text(module_atom) else {
        return 2;
    };
    let path = cstr(path).unwrap_or_default();
    match load_nif(module, &path, load_info) {
        Ok(_) => 0,
        Err(NifLoadError::LoadFailed(_)) => 1,
        Err(NifLoadError::BadLib(_)) => 2,
        Err(NifLoadError::Load(_)) => 3,
        Err(NifLoadError::Reload) => 4,
        Err(NifLoadError::Upgrade) => 5,
    }
}

/// Returns the NIF implementing `module:function/arity` (or null).
#[no_mangle]
pub extern "C" fn beamrt_nif_lookup(
    module_atom: u64,
    function_atom: u64,
    arity: u32,
) -> *const NifExport {
    if !heap::is_atom(module_atom) || !heap::is_atom(function_atom) {
        return core::ptr::null();
    }
    match lookup_export(
        heap::atom_id(module_atom),
        heap::atom_id(function_atom),
        arity,
    ) {
        Some(e) => Arc::as_ptr(e),
        None => core::ptr::null(),
    }
}

// Keeps owned terms alive for `beamrt_nif_call` results until the next call on this thread.
thread_local! {
    static LAST_RESULT: core::cell::RefCell<Option<Box<ErlNifEnv<'static>>>> = const { core::cell::RefCell::new(None) };
}

/// Calls a NIF from compiled code. The returned term stays valid until the next
/// `beamrt_nif_call` on the same scheduler thread (the scheduler copies it onto
/// the process heap). On exception, `ctx.exc_class`/`exc_reason` are set and
/// `THE_NON_VALUE` is returned.
///
/// # Safety
/// `nif` from `beamrt_nif_lookup`, `argv` with `argc` live terms, `ctx` null or live.
#[no_mangle]
pub unsafe extern "C" fn beamrt_nif_call(
    ctx: *mut crate::process::ProcessCtx,
    nif: *const NifExport,
    argc: u32,
    argv: *const u64,
) -> u64 {
    let nif = &*nif;
    let args = if argc == 0 {
        &[][..]
    } else {
        core::slice::from_raw_parts(argv, argc as usize)
    };
    let pid = ctx.as_ref().map(|c| c.pid);
    let r = call_nif(nif, args, Caller { pid, ctx });
    let out = match r.outcome {
        NifOutcome::Return(t) => t,
        NifOutcome::Error(reason) => {
            if let Some(c) = ctx.as_mut() {
                c.exc_class = beamc_core::abi::EXC_ERROR;
                c.exc_reason = reason;
            }
            NON_VALUE
        }
    };
    LAST_RESULT.with(|slot| *slot.borrow_mut() = Some(r.env));
    out
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut r = registry().write().unwrap_or_else(|e| e.into_inner());
    if change {
        r.statics.insert("rt_calls_control".into(), 0);
    }
    let mut all: Vec<String> = r.modules.keys().chain(r.statics.keys()).cloned().collect();
    all.sort();
    format!("{all:?} {}", r.linked.len())
}

#[cfg(test)]
mod registry_tests {
    use super::*;

    fn return_nil(_env: &mut ErlNifEnv, _args: &[Term]) -> Result<Term, &'static str> {
        Ok(heap::NIL)
    }

    unsafe extern "C" fn load_if_requested(
        _env: *mut ErlNifEnv,
        _priv_data: *mut *mut c_void,
        info: ErlNifTerm,
    ) -> c_int {
        if info == heap::NIL {
            1
        } else {
            0
        }
    }

    #[test]
    fn exports_stay_invisible_after_failed_load_and_remain_readable_during_writes() {
        const NAME: &str = "beamrt_test_export_publication";
        let entry = builtin::entry!(c"beamrt_test_export_publication", Some(load_if_requested);
            c"ready"/0 => return_nil, 0;
            c"ready"/1 => return_nil, ERL_NIF_DIRTY_JOB_IO_BOUND;
            c"ready"/0 => return_nil, ERL_NIF_DIRTY_JOB_CPU_BOUND;
        );
        let module = atom::atom(NAME);
        let function = atom::atom("ready");
        assert!(matches!(
            load_static(NAME, entry, heap::NIL),
            Err(NifLoadError::Load(1))
        ));
        assert!(lookup_export(module, function, 0).is_none());

        let stale_generation = NIF_GEN.load(Ordering::Acquire);
        let loaded = load_static(NAME, entry, heap::small(1)).expect("load succeeds on retry");
        // Model a miss obtained before this publication and still in the reader's cache.
        let published = (module, function, 0);
        EXPORT_CACHE.with(|cache| {
            cache[export_cache_slot(published)].set(Some(CachedExport {
                key: published,
                export: None,
                generation: stale_generation,
            }));
        });
        assert_eq!(
            loaded
                .exports()
                .iter()
                .map(|entry| entry.arity)
                .collect::<Vec<_>>(),
            [0, 1, 0]
        );
        assert!(Arc::ptr_eq(
            lookup_export(module, function, 0).expect("ready/0"),
            &loaded.exports()[2],
        ));
        assert!(Arc::ptr_eq(
            lookup_export(module, function, 1).expect("ready/1"),
            &loaded.exports()[1],
        ));
        assert!(lookup_export(module, function, 2).is_none());
        let missing = (module, function, 2);
        EXPORT_CACHE.with(|cache| {
            let entry = cache[export_cache_slot(missing)].get().unwrap();
            assert_eq!(entry.key, missing);
            assert!(entry.export.is_none());
        });
        assert!(lookup_export(module, function, 2).is_none());
        assert!(lookup_export(atom::atom("beamrt_test_other_module"), function, 0).is_none());
        assert!(matches!(
            load_static(NAME, entry, heap::small(1)),
            Err(NifLoadError::Reload)
        ));

        #[cfg(not(target_arch = "wasm32"))]
        std::thread::scope(|scope| {
            let registry_writer = registry()
                .write()
                .unwrap_or_else(|error| error.into_inner());
            let (sender, receiver) = mpsc::channel();
            scope.spawn(move || {
                let export = lookup_export(module, function, 0).map(|entry| entry.dirty());
                let _ = sender.send(export);
            });
            let result = receiver.recv_timeout(std::time::Duration::from_secs(5));
            drop(registry_writer);
            assert_eq!(result, Ok(Some(Some(DirtyKind::Cpu))));
        });
    }

    /// Two processes load the library of one module at once, as `standard_error` and `user_drv` do with `prim_tty`
    /// in OTP's boot. The second waits, and finds the library loaded or, if the first load failed, loads it.
    /// Meanwhile the library of another module loads.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn loads_of_one_module_wait_for_each_other() {
        use std::sync::atomic::{AtomicBool, AtomicUsize};
        use std::time::{Duration, Instant};
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        static FIRST_ENDS: AtomicBool = AtomicBool::new(false);
        static SECOND_ENDED: AtomicBool = AtomicBool::new(false);
        static OTHER_ENDED: AtomicBool = AtomicBool::new(false);

        fn wait(longest: Duration, done: impl Fn() -> bool) -> bool {
            let start = Instant::now();
            while !done() && start.elapsed() < longest {
                std::thread::yield_now();
            }
            done()
        }
        /// The first call takes its time (and waits for the load of the other module), so that a load that does not wait for it is over before it, and fails
        /// if `info` is `[]`. A second call fails if the first is not over: the resource type is there already.
        unsafe extern "C" fn load(_: *mut ErlNifEnv, _: *mut *mut c_void, info: ErlNifTerm) -> c_int {
            if CALLS.fetch_add(1, Ordering::SeqCst) > 0 {
                return if FIRST_ENDS.load(Ordering::SeqCst) { 0 } else { -1 };
            }
            if !wait(Duration::from_secs(60), || OTHER_ENDED.load(Ordering::SeqCst)) {
                return -2;
            }
            wait(Duration::from_secs(1), || SECOND_ENDED.load(Ordering::SeqCst));
            FIRST_ENDS.store(true, Ordering::SeqCst);
            c_int::from(info == heap::NIL)
        }
        let loads = builtin::entry!(c"beamrt_test_load_succeeds", Some(load); c"f"/0 => return_nil, 0;);
        let fails = builtin::entry!(c"beamrt_test_load_fails", Some(load); c"f"/0 => return_nil, 0;);
        let other = builtin::entry!(c"beamrt_test_load_other", None; c"f"/0 => return_nil, 0;);
        let load = |name: &str, entry: &'static ErlNifEntry, info| load_static(name, entry, info).map(|m| m.name.clone());
        let both = |name: &str, entry: &'static ErlNifEntry, info| {
            CALLS.store(0, Ordering::SeqCst);
            FIRST_ENDS.store(false, Ordering::SeqCst);
            SECOND_ENDED.store(false, Ordering::SeqCst);
            OTHER_ENDED.store(false, Ordering::SeqCst);
            let results = std::thread::scope(|threads| {
                let first = threads.spawn(|| load(name, entry, info));
                assert!(wait(Duration::from_secs(60), || CALLS.load(Ordering::SeqCst) == 1));
                let another = load("beamrt_test_load_other", other, heap::NIL);
                OTHER_ENDED.store(true, Ordering::SeqCst);
                let second = load(name, entry, info);
                SECOND_ENDED.store(true, Ordering::SeqCst);
                [first.join().unwrap(), second, another]
            });
            (results, CALLS.load(Ordering::SeqCst))
        };
        let loaded = |name: &str| Ok(name.to_owned());
        let name = "beamrt_test_load_succeeds";
        let expected = [loaded(name), Err(NifLoadError::Reload), loaded("beamrt_test_load_other")];
        assert_eq!(both(name, loads, heap::small(1)), (expected, 1));
        let name = "beamrt_test_load_fails";
        let expected = [Err(NifLoadError::Load(1)), loaded(name), Err(NifLoadError::Reload)];
        assert_eq!(both(name, fails, heap::NIL), (expected, 2));
    }
}
