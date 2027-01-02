//! Track 5 end-to-end tests: real C NIF `.so`/`.a` libraries through the
//! `erl_nif` ABI, concurrent ETS / persistent_term / atomics / counters, and
//! ETF + Erlang distribution against a real `beam.smp` when `erl` is available.
//!
//! Fast loop: `cargo test -p beamrt --test nif_ets_dist_tests`

#[path = "../../beamc-driver/tests/common/otp29.rs"]
mod otp29;

use beamrt::dist::{self, etf, Control, Node, PgScope, Publish};
use beamrt::ets::{self, Access, Atomics, Counters, MatchSpec, TableOpts, TableType};
use beamrt::nif::heap::{self, Heap, OwnedTerm, Term, NIL};
use beamrt::nif::{self, Caller, DirtyKind, NifLoadError, NifOutcome, RuntimeHooks};
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Barrier, Mutex, OnceLock};
use std::time::{Duration, Instant};

// ---------------------------------------------------------------------------
// Shared helpers
// ---------------------------------------------------------------------------

fn fmt(t: Term) -> String {
    heap::format_term(t)
}

fn a(s: &str) -> Term {
    heap::mk_atom(s)
}

/// Test mailboxes behind the runtime `send` hook.
struct TestHooks {
    boxes: Mutex<HashMap<u64, Vec<OwnedTerm>>>,
}

impl RuntimeHooks for TestHooks {
    fn send(&self, to: Term, msg: OwnedTerm) -> bool {
        self.boxes
            .lock()
            .unwrap()
            .entry(heap::hash_exact(to, 0))
            .or_default()
            .push(msg);
        true
    }
    fn is_process_alive(&self, _pid: Term) -> bool {
        true
    }
}

fn hooks() -> &'static Arc<TestHooks> {
    static H: OnceLock<Arc<TestHooks>> = OnceLock::new();
    H.get_or_init(|| {
        let h = Arc::new(TestHooks {
            boxes: Mutex::new(HashMap::new()),
        });
        nif::set_runtime_hooks(h.clone());
        h
    })
}

/// Waits for `n` messages delivered to `pid`.
fn receive(pid: Term, n: usize, timeout: Duration) -> Vec<OwnedTerm> {
    let deadline = Instant::now() + timeout;
    loop {
        {
            let mut b = hooks().boxes.lock().unwrap();
            let v = b.entry(heap::hash_exact(pid, 0)).or_default();
            if v.len() >= n {
                return v.drain(..n).collect();
            }
        }
        assert!(
            Instant::now() < deadline,
            "timed out waiting for {n} message(s) to {}",
            fmt(pid)
        );
        std::thread::sleep(Duration::from_millis(5));
    }
}

static NEXT_PID: AtomicU64 = AtomicU64::new(500);
fn fresh_pid() -> Term {
    heap::local_pid(NEXT_PID.fetch_add(1, Ordering::Relaxed))
}

fn tmp_dir() -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("t5_nif");
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn cc() -> String {
    std::env::var("CC").unwrap_or_else(|_| "cc".into())
}

fn our_include() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("include")
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/nif_fixtures")
        .join(name)
}

fn run(cmd: &mut Command) -> String {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("failed to run {cmd:?}: {e}"));
    assert!(
        out.status.success(),
        "{cmd:?} failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Compiles the C fixture NIF into a shared object.
fn build_so(module: &str, include: &Path) -> PathBuf {
    let so = tmp_dir().join(format!("{module}.so"));
    let mut cmd = Command::new(cc());
    cmd.args([
        "-shared",
        "-fPIC",
        "-O2",
        "-Wall",
        "-Werror",
        "-Wno-unused-function",
    ])
    .arg(format!("-DNIF_MOD={module}"))
    .arg("-I")
    .arg(include)
    .arg(fixture("beamc_test_nif.c"))
    .arg("-o")
    .arg(&so);
    if cfg!(target_os = "macos") {
        cmd.args(["-undefined", "dynamic_lookup"]);
    }
    run(&mut cmd);
    so
}

/// The fixture NIF built against `include/erl_nif.h` and loaded once.
fn test_nif() -> Arc<nif::NifModule> {
    static M: OnceLock<Arc<nif::NifModule>> = OnceLock::new();
    M.get_or_init(|| {
        hooks();
        let so = build_so("beamc_test_nif", &our_include());
        let mut h = Heap::new();
        let info = h.tuple(&[a("beamc"), heap::small(29)]);
        nif::load_nif_dynamic("beamc_test_nif", &so, info).expect("load test NIF")
    })
    .clone()
}

fn call_full(module: &str, f: &str, args: &[Term], pid: Option<Term>) -> nif::NifCallResult {
    let e = nif::lookup_by_name(module, f, args.len() as u32)
        .unwrap_or_else(|| panic!("{module}:{f} missing"));
    nif::call_nif(
        &e,
        args,
        Caller {
            pid,
            ctx: core::ptr::null_mut(),
        },
    )
}

fn call(f: &str, args: &[Term]) -> String {
    test_nif();
    let r = call_full("beamc_test_nif", f, args, Some(heap::local_pid(1)));
    match r.outcome {
        NifOutcome::Return(t) => fmt(t),
        NifOutcome::Error(e) => format!("error:{}", fmt(e)),
    }
}

// ---------------------------------------------------------------------------
// 1. erl_nif: dynamic `.so`
// ---------------------------------------------------------------------------

#[test]
fn dynamic_so_nif_e2e_scalars_tuples_lists_binaries_maps_atoms() {
    let mut h = Heap::new();
    assert_eq!(
        call("add", &[h.int(40_000_000_000), heap::small(2)]),
        "40000000002"
    );
    assert_eq!(
        call("add", &[h.int(heap::MAX_SMALL), heap::small(1)]),
        "576460752303423488"
    );
    assert_eq!(call("add", &[a("x"), heap::small(1)]), "error:badarg");
    assert_eq!(call("mul_double", &[h.float(1.5), heap::small(4)]), "6.0");
    let t = h.tuple(&[a("a"), a("b")]);
    assert_eq!(call("swap", &[t]), "{ok,b,a}");
    let l = h.list(&[
        heap::small(1),
        heap::small(2),
        heap::small(3),
        heap::small(4),
    ]);
    assert_eq!(call("list_sum", &[l]), "{10,4}");
    let bin = h.binary(b"hello");
    assert_eq!(call("reverse_bin", &[bin]), "<<\"olleh\">>");
    let big = call("big_bin", &[heap::small(200), heap::small(120)]);
    assert!(
        big.starts_with("<<\"xabcxxx") || big.starts_with("{<<\"xabc"),
        "{big}"
    );
    assert!(big.ends_with(",<<\"abc\">>}"), "{big}");
    let inner = h.list(&[heap::small(100)]);
    let mid = h.list(&[heap::small(99), inner]);
    let b1 = h.binary(b"ab");
    let b2 = h.binary(b"e");
    let io = h.list(&[b1, mid, b2]);
    assert_eq!(call("iolist_bin", &[io]), "<<\"abcde\">>");
    let m = h.map(&[(a("x"), heap::small(1))], true).unwrap();
    assert_eq!(call("map_ops", &[m]), "{#{beamc => 1,x => 1},2,[beamc,x]}");
    assert_eq!(call("atom_info", &[a("hello")]), "{5,\"hello\",1}");
}

/// Serializes tests that read or mutate the process-global `{destroyed, stopped}` counters
/// inside `beamc_test_nif.so` as defense-in-depth so parallel `cargo test` threads cannot
/// interfere with each other's `select_stop` or destructor increments. Each test also projects
/// and compares only its own counter field (`destroyed` vs `stopped`) rather than the whole tuple.
static NIF_COUNTER_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[test]
fn dynamic_so_nif_resources_and_destructors() {
    let _counter_guard = NIF_COUNTER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    test_nif();
    let n = |s: &str| {
        s.trim_matches(|c| c == '{' || c == '}')
            .split(',')
            .next()
            .unwrap()
            .parse::<i64>()
            .unwrap()
    };
    let before = call("destroyed", &[]);
    let r = call_full("beamc_test_nif", "new_counter", &[heap::small(10)], None);
    let NifOutcome::Return(res) = r.outcome else {
        panic!("new_counter failed")
    };
    assert!(beamrt::term::Eterm(res).is_ref());
    assert!(fmt(res).starts_with("#Ref<0."));
    // Keep the resource alive in an owned (off-heap) copy, drop the NIF env.
    let owned = OwnedTerm::new(res);
    drop(r);
    assert_eq!(call("counter_inc", &[owned.term(), heap::small(5)]), "15");
    assert_eq!(call("counter_inc", &[owned.term(), heap::small(-20)]), "-5");
    let bin = call_full("beamc_test_nif", "counter_bin", &[owned.term()], None);
    let NifOutcome::Return(bt) = bin.outcome else {
        panic!()
    };
    assert_eq!(fmt(bt), "<<\"beamc\">>");
    assert_eq!(
        n(&call("destroyed", &[])),
        n(&before),
        "resource must stay alive while referenced"
    );
    drop(owned);
    assert_eq!(
        n(&call("destroyed", &[])),
        n(&before),
        "resource binary still holds the object"
    );
    drop(bin);
    let after = call("destroyed", &[]);
    assert_eq!(
        n(&after),
        n(&before) + 1,
        "destructor must fire exactly once: {before} -> {after}"
    );
    // Wrong resource type / non-resource → badarg.
    assert_eq!(
        call("counter_inc", &[a("nope"), heap::small(1)]),
        "error:badarg"
    );
}

#[test]
fn dynamic_so_nif_dirty_schedulers_and_yielding() {
    test_nif();
    let r = call_full(
        "beamc_test_nif",
        "dirty_cpu_sum",
        &[heap::small(1000)],
        None,
    );
    assert_eq!(r.ran_dirty, Some(DirtyKind::Cpu));
    let NifOutcome::Return(t) = r.outcome else {
        panic!()
    };
    assert_eq!(
        fmt(t),
        "{2,500500}",
        "runs on ERL_NIF_THR_DIRTY_CPU_SCHEDULER"
    );
    let r = call_full("beamc_test_nif", "dirty_io_sum", &[heap::small(10)], None);
    assert_eq!(r.ran_dirty, Some(DirtyKind::Io));
    let NifOutcome::Return(t) = r.outcome else {
        panic!()
    };
    assert_eq!(fmt(t), "{3,55}", "runs on ERL_NIF_THR_DIRTY_IO_SCHEDULER");
    // enif_schedule_nif chain: 5 normal-scheduler steps, then a dirty-CPU finisher.
    let r = call_full("beamc_test_nif", "yielding_sum", &[heap::small(5000)], None);
    let NifOutcome::Return(t) = r.outcome else {
        panic!()
    };
    assert_eq!(fmt(t), "{ok,12502500,2}");
    assert_eq!(r.continuations, 5);
    assert_eq!(r.env.timeslice_pct, 40);
    let me = nif::lookup_by_name("beamc_test_nif", "dirty_cpu_sum", 1).unwrap();
    assert_eq!(me.dirty(), Some(DirtyKind::Cpu));
    assert!(nif::dirty_scheduler_count(DirtyKind::Io) >= 1);
}

#[test]
fn dynamic_so_nif_exceptions_send_self_etf_printf_threads_misc() {
    test_nif();
    let mut h = Heap::new();
    let reason = h.tuple(&[a("my_error"), heap::small(7)]);
    assert_eq!(call("raise", &[reason]), "error:{my_error,7}");

    let me = fresh_pid();
    let target = fresh_pid();
    let msg = h.tuple(&[a("hello"), heap::small(1)]);
    let r = call_full("beamc_test_nif", "send_copy", &[target, msg], Some(me));
    assert!(matches!(r.outcome, NifOutcome::Return(t) if fmt(t) == "ok"));
    let got = receive(target, 1, Duration::from_secs(5));
    assert_eq!(
        fmt(got[0].term()),
        format!("{{nif_says,{{hello,1}},{}}}", fmt(me))
    );

    // ETF through enif_term_to_binary must be byte-identical to OTP 29's term_to_binary/1.
    let l = h.list(&[heap::small(1), heap::small(2), heap::small(3)]);
    let x = h.binary(b"x");
    let f = h.float(1.5);
    let t = h.tuple(&[a("ok"), l, x, f]);
    let r = call_full("beamc_test_nif", "etf", &[t], None);
    let NifOutcome::Return(pair) = r.outcome else {
        panic!()
    };
    let [bin, back] = heap::tuple_elems(pair).unwrap() else {
        panic!()
    };
    assert_eq!(
        heap::binary_bytes(*bin).unwrap(),
        &[
            131, 104, 4, 119, 2, 111, 107, 107, 0, 3, 1, 2, 3, 109, 0, 0, 0, 1, 120, 70, 63, 248,
            0, 0, 0, 0, 0, 0
        ]
    );
    assert!(heap::eq_exact(*back, t));

    let s = h.string(b"str");
    let ft = h.tuple(&[a("ok"), s, heap::small(7)]);
    assert_eq!(
        call("fmt", &[ft]),
        "<<\"{ok,\\\"str\\\",7}|-42|str| 3.14|ff\">>"
    );
    assert_eq!(
        call("thread_sum", &[heap::small(100_000)]),
        "{5000050000,1}"
    );
    assert_eq!(call("misc", &[]), "[{beamc,29},1,1,1,18,{16,1}]");
}

#[test]
fn dynamic_so_nif_enif_select_netpoll() {
    test_nif();
    let me = fresh_pid();
    let mut h = Heap::new();
    let reference = h.local_ref(&[9, 8, 7]);
    let r = call_full("beamc_test_nif", "select_pipe", &[reference], Some(me));
    let NifOutcome::Return(t) = r.outcome else {
        panic!()
    };
    let [res, wfd] = heap::tuple_elems(t).unwrap() else {
        panic!("{}", fmt(t))
    };
    let res = OwnedTerm::new(*res);
    let wfd = heap::small_value(*wfd) as i32;
    {
        use std::os::fd::FromRawFd;
        let mut f = unsafe { std::fs::File::from_raw_fd(wfd) };
        f.write_all(b"!").unwrap();
        std::mem::forget(f); // the resource owns the fd
    }
    let got = receive(me, 1, Duration::from_secs(5));
    assert_eq!(
        fmt(got[0].term()),
        format!("{{select,{},#Ref<0.7.8.9>,ready_input}}", fmt(res.term()))
    );
    let _counter_guard = NIF_COUNTER_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let before = call("destroyed", &[]);
    assert_eq!(
        call("select_stop", &[res.term()]),
        "1",
        "ERL_NIF_SELECT_STOP_CALLED"
    );
    let after = call("destroyed", &[]);
    let stopped = |s: &str| {
        s.trim_matches(|c| c == '{' || c == '}')
            .split(',')
            .nth(1)
            .unwrap()
            .parse::<i64>()
            .unwrap()
    };
    assert_eq!(
        stopped(&after),
        stopped(&before) + 1,
        "stop callback invoked"
    );
}

#[test]
fn dynamic_so_nif_load_errors() {
    test_nif();
    let so = tmp_dir().join("beamc_test_nif.so");
    assert_eq!(
        nif::load_nif_dynamic("beamc_test_nif", &so, NIL).err(),
        Some(NifLoadError::Reload)
    );
    let e = nif::load_nif_dynamic("no_such_lib", Path::new("/nonexistent/x.so"), NIL)
        .err()
        .unwrap();
    assert_eq!(e.reason(), "load_failed");
    // Library whose ERL_NIF_INIT name does not match the calling module.
    let wrong = build_so("beamc_wrong_name", &our_include());
    let e = nif::load_nif_dynamic("expected_name", &wrong, NIL)
        .err()
        .unwrap();
    assert_eq!(e.reason(), "bad_lib");
    assert!(e.text().contains("does not match calling module"), "{e}");
}

fn otp_include() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("BEAMC_OTP_INCLUDE") {
        return Some(PathBuf::from(p));
    }
    let erl = find_erl()?;
    let out = Command::new(erl)
        .args([
            "-noshell",
            "-eval",
            "io:format(\"~s\", [code:root_dir()]), halt().",
        ])
        .stderr(Stdio::null())
        .output()
        .ok()?;
    // OTP may print boot warnings first; the root dir is the last line.
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    let root = text
        .lines()
        .map(str::trim)
        .rfind(|l| !l.is_empty())?
        .to_owned();
    let inc = PathBuf::from(root).join("usr/include");
    inc.join("erl_nif.h").exists().then_some(inc)
}

#[test]
fn nif_built_against_stock_otp29_header_loads() {
    let Some(inc) = otp_include() else {
        otp29::missing("erl_nif.h (BEAMC_OTP_INCLUDE, or erl on PATH)");
        return;
    };
    hooks();
    let so = build_so("beamc_test_nif_otp", &inc);
    nif::load_nif_dynamic("beamc_test_nif_otp", &so, heap::small(1)).expect("OTP-header NIF loads");
    let mut h = Heap::new();
    let run = |f: &str, args: &[Term]| match call_full("beamc_test_nif_otp", f, args, None).outcome
    {
        NifOutcome::Return(t) => fmt(t),
        NifOutcome::Error(e) => format!("error:{}", fmt(e)),
    };
    assert_eq!(
        run("add", &[h.int(1 << 40), heap::small(1)]),
        "1099511627777"
    );
    let t = h.tuple(&[a("x"), a("y")]);
    assert_eq!(run("swap", &[t]), "{ok,y,x}");
    assert_eq!(run("dirty_cpu_sum", &[heap::small(4)]), "{2,10}");
    assert_eq!(run("thread_sum", &[heap::small(10)]), "{55,1}");
}

// ---------------------------------------------------------------------------
// 1b. erl_nif: static NIFs
// ---------------------------------------------------------------------------

mod rust_static_nif {
    use beamrt::nif::api::{enif_get_int, enif_make_badarg, enif_make_int, enif_priv_data};
    use beamrt::nif::ffi::*;
    use core::ffi::{c_char, c_int, c_void};

    unsafe extern "C" fn double(
        env: *mut ErlNifEnv,
        _argc: c_int,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        let mut i = 0;
        if enif_get_int(env, *argv, &mut i) == 0 {
            return enif_make_badarg(env);
        }
        let k = *(enif_priv_data(env) as *const c_int);
        enif_make_int(env, i * k)
    }

    static FACTOR: c_int = 2;

    unsafe extern "C" fn load(
        _env: *mut ErlNifEnv,
        priv_data: *mut *mut c_void,
        _info: ErlNifTerm,
    ) -> c_int {
        *priv_data = &FACTOR as *const c_int as *mut c_void;
        0
    }

    struct Funcs([ErlNifFunc; 1]);
    unsafe impl Sync for Funcs {}
    static FUNCS: Funcs = Funcs([ErlNifFunc {
        name: c"double".as_ptr() as *const c_char,
        arity: 1,
        fptr: Some(double),
        flags: 0,
    }]);

    const fn entry(name: &'static core::ffi::CStr) -> ErlNifEntry {
        ErlNifEntry {
            major: 2,
            minor: 18,
            name: name.as_ptr(),
            num_of_funcs: 1,
            funcs: &FUNCS.0 as *const [ErlNifFunc; 1] as *mut ErlNifFunc,
            load: Some(load),
            reload: None,
            upgrade: None,
            unload: None,
            vm_variant: c"beam.vanilla".as_ptr(),
            options: 1,
            sizeof_erl_nif_resource_type_init: 40,
            min_erts: c"erts-14.0".as_ptr(),
        }
    }

    pub static ENTRY: ErlNifEntry = entry(c"beamc_rust_static");

    // Two libraries as an executable's bundle lists them: by `<library>_nif_init`.
    pub static INIT_CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    static LINKED: ErlNifEntry = entry(c"beamc_rust_linked");
    static RENAMED: ErlNifEntry = entry(c"beamc_rust_renamed");

    pub unsafe extern "C" fn linked_nif_init() -> *const ErlNifEntry {
        INIT_CALLS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        &LINKED
    }

    pub unsafe extern "C" fn renamed_nif_init() -> *const ErlNifEntry {
        INIT_CALLS.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        &RENAMED
    }
}

#[test]
fn linked_static_nifs_are_initialized_by_the_first_load_that_needs_them() {
    use std::sync::atomic::Ordering::SeqCst;
    hooks();
    nif::link_static_nifs([
        ("beamc_rust_linked", rust_static_nif::linked_nif_init as nif::NifInitFn),
        // A library whose name is not its module's (`STATIC_ERLANG_NIF_LIBNAME`).
        ("beamc_other_library", rust_static_nif::renamed_nif_init as nif::NifInitFn),
    ]);
    // Listing the libraries calls nothing.
    assert_eq!(rust_static_nif::INIT_CALLS.load(SeqCst), 0);

    // A library named after the module: only its init function runs.
    let m = nif::load_nif("beamc_rust_linked", "/__beamrt__/lib/app/priv/any", NIL).unwrap();
    assert!(!m.is_dynamic());
    assert_eq!(rust_static_nif::INIT_CALLS.load(SeqCst), 1);
    let r = call_full("beamc_rust_linked", "double", &[heap::small(21)], None);
    assert!(matches!(r.outcome, NifOutcome::Return(t) if fmt(t) == "42"));

    // No library of the module's name: the remaining ones say which module they are for.
    let m = nif::load_static_nif("beamc_rust_renamed", NIL).unwrap();
    assert!(!m.is_dynamic());
    assert_eq!(rust_static_nif::INIT_CALLS.load(SeqCst), 2);

    // Nothing is left to ask: a module without a library gets the usual error.
    assert!(nif::load_static_nif("beamc_rust_missing", NIL).is_err());
    assert_eq!(rust_static_nif::INIT_CALLS.load(SeqCst), 2);
}

#[test]
fn static_nif_registered_entry_is_resolved_by_load_nif() {
    hooks();
    assert_eq!(
        nif::register_static_nif(&rust_static_nif::ENTRY).unwrap(),
        "beamc_rust_static"
    );
    let m = nif::load_nif("beamc_rust_static", "/path/is/ignored/for/static/nifs", NIL).unwrap();
    assert!(!m.is_dynamic());
    let r = call_full("beamc_rust_static", "double", &[heap::small(21)], None);
    assert!(matches!(r.outcome, NifOutcome::Return(t) if fmt(t) == "42"));
}

/// Locates the `libbeamrt.a` produced alongside this test binary (cargo builds
/// the `staticlib` crate type of `beamrt` for every test run).
fn find_libbeamrt_a() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let mut cands: Vec<PathBuf> = Vec::new();
    let mut scan = |dir: &Path, prefix: &str| {
        if let Ok(rd) = std::fs::read_dir(dir) {
            for e in rd.flatten() {
                let n = e.file_name().to_string_lossy().into_owned();
                if n.starts_with(prefix) && n.ends_with(".a") {
                    cands.push(e.path());
                }
            }
        }
    };
    for dir in exe.ancestors() {
        scan(dir, "libbeamrt");
        if matches!(
            dir.file_name().and_then(|n| n.to_str()),
            Some("debug" | "release")
        ) {
            scan(&dir.join("deps"), "libbeamrt-");
            if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt-static")) {
                for e in rd.flatten() {
                    scan(&e.path().join("out"), "libbeamrt-");
                }
            }
            break;
        }
    }
    cands
        .into_iter()
        .max_by_key(|p| p.metadata().and_then(|m| m.modified()).ok())
}

#[test]
fn static_archive_nif_linked_into_c_host_with_libbeamrt_a() {
    let Some(lib) = find_libbeamrt_a() else {
        eprintln!("SKIP: libbeamrt.a not found next to the test binary (build with `cargo build -p beamrt-static`)");
        return;
    };
    let d = tmp_dir();
    let obj = d.join("beamc_static_nif.o");
    run(Command::new(cc())
        .args([
            "-c",
            "-O2",
            "-Wall",
            "-Werror",
            "-DSTATIC_ERLANG_NIF",
            "-DNIF_MOD=beamc_static_nif",
        ])
        .arg("-I")
        .arg(our_include())
        .arg(fixture("beamc_test_nif.c"))
        .arg("-o")
        .arg(&obj));
    let ar = d.join("libbeamc_static_nif.a");
    let _ = std::fs::remove_file(&ar);
    run(Command::new("ar").arg("rcs").arg(&ar).arg(&obj));
    let host = d.join("static_host");
    let mut link = Command::new(cc());
    link.args(["-O2", "-Wall", "-Werror", "-I"])
        .arg(our_include())
        .arg(fixture("static_host.c"))
        .arg(&ar)
        .arg(&lib)
        .arg("-o")
        .arg(&host)
        .args(["-lpthread", "-ldl", "-lm"]);
    run(&mut link);
    let out = run(&mut Command::new(&host));
    assert_eq!(out, "add=40000000002\nreverse_bin=<<\"olleh\">>\n");
}

// ---------------------------------------------------------------------------
// 2. ETS / persistent_term / atomics / counters
// ---------------------------------------------------------------------------

fn obj(h: &mut Heap, k: Term, v: Term) -> Term {
    h.tuple(&[k, v])
}

#[test]
fn ets_set_concurrent_writers_and_update_counter() {
    let owner = fresh_pid();
    let opts = TableOpts {
        ty: TableType::Set,
        access: Access::Public,
        named_table: true,
        write_concurrency: ets::WriteConcurrency::On,
        read_concurrency: true,
        ..Default::default()
    };
    let tab = ets::new_table(a("t5_set"), opts, owner).unwrap();
    let threads = 8;
    let per = 2_000;
    let barrier = Arc::new(Barrier::new(threads));
    let mut hs = Vec::new();
    for t in 0..threads {
        let tab = tab.clone();
        let barrier = barrier.clone();
        hs.push(std::thread::spawn(move || {
            let me = heap::local_pid(10_000 + t as u64);
            let mut h = Heap::new();
            barrier.wait();
            for i in 0..per {
                let k = heap::small((t * per + i) as i64);
                let o = obj(&mut h, k, heap::small(i as i64));
                tab.insert(me, &[o]).unwrap();
                // Shared counter object hammered by everyone.
                let ctr = h.tuple(&[a("hits"), heap::small(0)]);
                tab.update_counter(me, a("hits"), heap::small(1), Some(ctr), &mut h)
                    .unwrap();
                if i % 64 == 0 {
                    h.clear();
                }
            }
        }));
    }
    for h in hs {
        h.join().unwrap();
    }
    let mut h = Heap::new();
    assert_eq!(tab.size(), threads * per + 1);
    let hits = tab.lookup(owner, a("hits"), &mut h).unwrap();
    assert_eq!(fmt(hits[0]), format!("{{hits,{}}}", threads * per));
    let got = tab.lookup(owner, heap::small(4321), &mut h).unwrap();
    assert_eq!(fmt(got[0]), format!("{{4321,{}}}", 4321 % per));
    // Threshold form + list of ops.
    let t3 = h.tuple(&[a("c"), heap::small(5), heap::small(100)]);
    tab.insert(owner, &[t3]).unwrap();
    let op1 = h.tuple(&[
        heap::small(2),
        heap::small(10),
        heap::small(12),
        heap::small(0),
    ]);
    let op2 = h.tuple(&[heap::small(3), heap::small(-1)]);
    let ops = h.list(&[op1, op2]);
    assert_eq!(
        fmt(tab
            .update_counter(owner, a("c"), ops, None, &mut h)
            .unwrap()),
        "[0,99]"
    );
    let bad = h.tuple(&[heap::small(1), heap::small(1)]);
    assert!(
        tab.update_counter(owner, a("c"), bad, None, &mut h)
            .is_err(),
        "key position is not updatable"
    );
    // insert_new is atomic for a list.
    let n1 = obj(&mut h, a("n1"), heap::small(1));
    let dup = obj(&mut h, a("c"), heap::small(1));
    assert!(!tab.insert_new(owner, &[n1, dup]).unwrap());
    assert!(tab.lookup(owner, a("n1"), &mut h).unwrap().is_empty());
    assert!(tab.insert_new(owner, &[n1]).unwrap());
    // Full first/next traversal visits every key exactly once.
    let mut seen = 0;
    let mut k = tab.first(owner, &mut h).unwrap();
    while let Some(key) = k {
        seen += 1;
        k = tab.next(owner, key, &mut h).unwrap();
    }
    assert_eq!(seen, tab.size());
    assert_eq!(tab.tab2list(owner, &mut h).unwrap().len(), tab.size());
    assert!(ets::whereis(a("t5_set")).is_some());
    ets::delete_table(&tab, owner).unwrap();
    assert!(ets::whereis(a("t5_set")).is_none());
}

#[test]
fn ets_ordered_set_bag_duplicate_bag_semantics() {
    let owner = fresh_pid();
    let mut h = Heap::new();
    let os = ets::new_table(
        a("t5_os"),
        TableOpts {
            ty: TableType::OrderedSet,
            named_table: false,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    for k in [5i64, 1, 3, 2, 4] {
        let o = obj(&mut h, heap::small(k), heap::small(k * 10));
        os.insert(owner, &[o]).unwrap();
    }
    let fk = h.float(3.0);
    let o = obj(&mut h, fk, a("float_key_replaces_3"));
    os.insert(owner, &[o]).unwrap();
    assert_eq!(os.size(), 5, "ordered_set compares keys with ==");
    let keys: Vec<String> = os
        .tab2list(owner, &mut h)
        .unwrap()
        .iter()
        .map(|t| fmt(*t))
        .collect();
    assert_eq!(
        keys,
        [
            "{1,10}",
            "{2,20}",
            "{3.0,float_key_replaces_3}",
            "{4,40}",
            "{5,50}"
        ]
    );
    assert_eq!(
        os.first(owner, &mut h).unwrap().map(fmt).as_deref(),
        Some("1")
    );
    assert_eq!(
        os.last(owner, &mut h).unwrap().map(fmt).as_deref(),
        Some("5")
    );
    assert_eq!(
        os.next(owner, heap::small(2), &mut h)
            .unwrap()
            .map(fmt)
            .as_deref(),
        Some("3.0")
    );
    assert_eq!(
        os.prev(owner, heap::small(2), &mut h)
            .unwrap()
            .map(fmt)
            .as_deref(),
        Some("1")
    );
    assert_eq!(os.next(owner, heap::small(5), &mut h).unwrap(), None);

    let set = ets::new_table(a("t5_set2"), TableOpts::default(), owner).unwrap();
    let o1 = obj(&mut h, heap::small(1), a("int"));
    let fk1 = h.float(1.0);
    let o2 = obj(&mut h, fk1, a("float"));
    set.insert(owner, &[o1, o2]).unwrap();
    assert_eq!(set.size(), 2, "set compares keys with =:=");

    let bag = ets::new_table(
        a("t5_bag"),
        TableOpts {
            ty: TableType::Bag,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    let dbag = ets::new_table(
        a("t5_dbag"),
        TableOpts {
            ty: TableType::DuplicateBag,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    for _ in 0..2 {
        let x = obj(&mut h, a("k"), heap::small(1));
        let y = obj(&mut h, a("k"), heap::small(2));
        bag.insert(owner, &[x, y]).unwrap();
        dbag.insert(owner, &[x, y]).unwrap();
    }
    assert_eq!(bag.lookup(owner, a("k"), &mut h).unwrap().len(), 2);
    assert_eq!(dbag.lookup(owner, a("k"), &mut h).unwrap().len(), 4);
    assert_eq!(
        fmt(bag.lookup_element(owner, a("k"), 2, &mut h).unwrap()),
        "[1,2]"
    );
    let y = obj(&mut h, a("k"), heap::small(2));
    dbag.delete_object(owner, y).unwrap();
    assert_eq!(dbag.size(), 2);
    let taken = bag.take(owner, a("k"), &mut h).unwrap();
    assert_eq!(taken.len(), 2);
    assert_eq!(bag.size(), 0);
    // Protected: other processes may read but not write.
    let stranger = fresh_pid();
    let z = obj(&mut h, a("z"), heap::small(0));
    assert_eq!(set.insert(stranger, &[z]), Err(ets::EtsError::Access));
    assert!(set.lookup(stranger, heap::small(1), &mut h).is_ok());
    // Heir transfer on owner exit.
    let heir = fresh_pid();
    let ho = ets::new_table(
        a("t5_heir"),
        TableOpts {
            heir: Some((heir, Some(a("gift")))),
            named_table: true,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    let notes = ets::on_process_exit(owner);
    let note = notes
        .iter()
        .find(|(p, _)| *p == heir)
        .expect("ETS-TRANSFER");
    assert_eq!(
        fmt(note.1.term()),
        format!("{{'ETS-TRANSFER',t5_heir,{},gift}}", fmt(owner))
    );
    assert_eq!(ho.owner(), heir);
    assert!(
        ets::whereis(ets::tid_term(&set, &mut Heap::new()).0).is_none(),
        "owned tables without heir are deleted"
    );
}

/// The heir of an unnamed table is told its reference, which is made for the message.
#[test]
fn the_heir_of_an_unnamed_table_can_use_what_it_is_told() {
    let (owner, heir) = (fresh_pid(), fresh_pid());
    let mut h = Heap::new();
    let list = h.list(&[heap::small(1), heap::small(2)]);
    let gift = h.tuple(&[a("gift"), list]);
    let opts = TableOpts { heir: Some((heir, Some(gift))), ..Default::default() };
    let table = ets::new_table(a("no_name"), opts, owner).unwrap();
    let row = h.tuple(&[a("k"), heap::small(7)]);
    table.insert(owner, &[row]).unwrap();
    let mut notes = ets::on_process_exit(owner);
    assert_eq!(notes.len(), 1);
    let (to, note) = notes.pop().unwrap();
    assert_eq!(to, heir);
    let id = ets::tid_term(&table, &mut h).0;
    assert_eq!(fmt(note.term()), format!("{{'ETS-TRANSFER',{},{},{{gift,[1,2]}}}}", fmt(id), fmt(owner)));
    let told = heap::tuple_elems(note.term()).unwrap()[1];
    let found = ets::whereis(told).expect("the table");
    assert_eq!(found.owner(), heir);
    assert_eq!(found.lookup(heir, a("k"), &mut h).unwrap().len(), 1);
}

#[test]
fn ets_match_specs_select_match_count_delete() {
    let owner = fresh_pid();
    let mut h = Heap::new();
    let tab = ets::new_table(
        a("t5_ms"),
        TableOpts {
            access: Access::Public,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    for i in 1..=20i64 {
        let name = h.binary(format!("user{i}").as_bytes());
        let o = h.tuple(&[heap::small(i), name, heap::small(i * 3)]);
        tab.insert(owner, &[o]).unwrap();
    }
    // [{{'$1','$2','$3'}, [{'>','$3',30}, {'=:=', {'rem','$1',2}, 0}], [{{'$1','$3'}}]}]
    let head = h.tuple(&[a("$1"), a("$2"), a("$3")]);
    let g1 = h.tuple(&[a(">"), a("$3"), heap::small(30)]);
    let rem = h.tuple(&[a("rem"), a("$1"), heap::small(2)]);
    let g2 = h.tuple(&[a("=:="), rem, heap::small(0)]);
    let guards = h.list(&[g1, g2]);
    let inner = h.tuple(&[a("$1"), a("$3")]);
    let ctor = h.tuple(&[inner]);
    let body = h.list(&[ctor]);
    let clause = h.tuple(&[head, guards, body]);
    let spec_t = h.list(&[clause]);
    let spec = MatchSpec::compile(spec_t).unwrap();
    let mut res: Vec<String> = tab
        .select(owner, &spec, &mut h)
        .unwrap()
        .iter()
        .map(|t| fmt(*t))
        .collect();
    res.sort();
    assert_eq!(res, ["{12,36}", "{14,42}", "{16,48}", "{18,54}", "{20,60}"]);
    // ets:match/2 with '$$' order and '_' wildcards.
    let pat = h.tuple(&[a("$2"), a("_"), a("$1")]);
    let m: Vec<String> = tab
        .match_pattern(owner, pat, &mut h)
        .unwrap()
        .iter()
        .map(|t| fmt(*t))
        .collect();
    assert_eq!(m.len(), 20);
    assert!(m.contains(&"[3,1]".to_owned()), "{m:?}");
    // Key-bound head uses a direct lookup.
    let user7 = h.binary(b"user7");
    let p2 = h.tuple(&[heap::small(7), user7, a("_")]);
    assert_eq!(
        fmt(tab.match_object(owner, p2, &mut h).unwrap()[0]),
        "{7,<<\"user7\">>,21}"
    );
    // select_count / select_delete with `true` bodies.
    let head2 = h.tuple(&[a("_"), a("_"), a("$1")]);
    let g = h.tuple(&[a("<"), a("$1"), heap::small(15)]);
    let gl = h.list(&[g]);
    let tb = h.list(&[heap::true_term()]);
    let c2 = h.tuple(&[head2, gl, tb]);
    let s2t = h.list(&[c2]);
    let s2 = MatchSpec::compile(s2t).unwrap();
    assert_eq!(tab.select_count(owner, &s2).unwrap(), 4);
    assert_eq!(tab.select_delete(owner, &s2).unwrap(), 4);
    assert_eq!(tab.size(), 16);
    // Malformed spec is rejected; runaway evaluation is bounded.
    assert!(MatchSpec::compile(a("bad")).is_err());
}

#[test]
fn persistent_term_lock_free_reads_under_concurrent_puts() {
    const READERS: usize = 6;
    let mut h = Heap::new();
    let key = h.tuple(&[a("t5_pt"), heap::small(1)]);
    let v0 = h.tuple(&[heap::small(0), heap::small(0)]);
    ets::pterm::put(key, v0);
    let key_o = Arc::new(OwnedTerm::new(key));
    let stop = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let first_write = Arc::new(Barrier::new(READERS + 1));
    let first_reads = Arc::new(Barrier::new(READERS + 1));
    let mut readers = Vec::new();
    for _ in 0..READERS {
        let key_o = key_o.clone();
        let stop = stop.clone();
        let first_write = first_write.clone();
        let first_reads = first_reads.clone();
        readers.push(std::thread::spawn(move || {
            first_write.wait();
            let mut reads = 0u64;
            while !stop.load(Ordering::Acquire) {
                let snapshot = ets::pterm::get(key_o.term());
                if reads == 0 {
                    first_reads.wait();
                }
                let v = snapshot.expect("present");
                // Every snapshot is internally consistent: {N, 2*N}.
                let [x, y] = heap::tuple_elems(v.term()).unwrap() else {
                    panic!()
                };
                assert_eq!(heap::small_value(*y), 2 * heap::small_value(*x));
                reads += 1;
            }
            reads
        }));
    }
    for i in 1..=300i64 {
        let mut hh = Heap::new();
        let v = hh.tuple(&[heap::small(i), heap::small(2 * i)]);
        ets::pterm::put(key_o.term(), v);
        if i == 1 {
            first_write.wait();
        }
        if i == 2 {
            first_reads.wait();
        }
    }
    stop.store(true, Ordering::Release);
    let total: u64 = readers.into_iter().map(|r| r.join().unwrap()).sum();
    assert!(total >= READERS as u64);
    assert_eq!(fmt(ets::pterm::get(key).unwrap().term()), "{300,600}");
    assert!(ets::pterm::info().0 >= 1);
    assert!(ets::pterm::erase(key));
    assert!(ets::pterm::get(key).is_none());
    assert!(!ets::pterm::erase(key));
}

#[test]
fn atomics_and_counters_concurrency() {
    let at = Arc::new(Atomics::new(4, true).unwrap());
    let ct = Arc::new(Counters::new(2, true).unwrap());
    let mut hs = Vec::new();
    for _ in 0..8 {
        let at = at.clone();
        let ct = ct.clone();
        hs.push(std::thread::spawn(move || {
            for _ in 0..10_000 {
                at.add(1, 1).unwrap();
                at.sub(2, 2).unwrap();
                ct.add(1, 3).unwrap();
                ct.sub(2, 1).unwrap();
            }
        }));
    }
    for h in hs {
        h.join().unwrap();
    }
    assert_eq!(at.get(1).unwrap(), 80_000);
    assert_eq!(at.get(2).unwrap(), -160_000);
    assert_eq!(ct.get(1).unwrap(), 240_000);
    assert_eq!(ct.get(2).unwrap(), -80_000);
    assert_eq!(at.add_get(3, 5).unwrap(), 5);
    assert_eq!(at.exchange(3, 9).unwrap(), 5);
    assert_eq!(at.compare_exchange(3, 9, 11).unwrap(), None);
    assert_eq!(at.compare_exchange(3, 9, 12).unwrap(), Some(11));
    assert!(at.get(0).is_err() && at.get(5).is_err());
    let u = Atomics::new(1, false).unwrap();
    u.put(1, u64::MAX as i128).unwrap();
    assert_eq!(u.add_get(1, 1).unwrap(), 0, "unsigned atomics wrap");
    assert!(u.put(1, -1).is_err());
    ct.put(1, 7).unwrap();
    assert_eq!(ct.get(1).unwrap(), 7);
    let plain = Counters::new(1, false).unwrap();
    plain.add(1, i64::MAX as i128).unwrap();
    plain.add(1, 1).unwrap();
    assert_eq!(plain.get(1).unwrap(), i64::MIN, "counters wrap like ERTS");
}

// ---------------------------------------------------------------------------
// 3. ETF + distribution
// ---------------------------------------------------------------------------

#[test]
fn etf_decodes_real_otp29_bytes_including_compressed() {
    // term_to_binary(lists:duplicate(50, {abc, 123456789012345678901234567890, -5, "hello"}), [compressed])
    let otp: &[u8] = &[
        131, 80, 0, 0, 7, 14, 120, 156, 203, 97, 96, 96, 48, 202, 96, 41, 103, 78, 76, 74, 206,
        227, 101, 184, 196, 101, 239, 247, 238, 65, 241, 225, 111, 252, 47, 251, 24, 147, 254, 255,
        255, 255, 59, 155, 129, 53, 35, 53, 39, 39, 127, 84, 205, 168, 154, 81, 53, 163, 106, 70,
        213, 140, 170, 25, 174, 106, 178, 0, 130, 239, 48, 164,
    ];
    let mut h = Heap::new();
    let t = etf::decode(otp, &mut h).unwrap();
    let items = heap::list_elems(t).unwrap().collect::<Vec<_>>();
    assert_eq!(items.len(), 50);
    assert_eq!(
        fmt(items[49]),
        "{abc,123456789012345678901234567890,-5,\"hello\"}"
    );
    // Our uncompressed encoding of the decoded term round-trips and recompresses.
    let enc = etf::encode_with(
        t,
        etf::EncodeOpts {
            compressed: true,
            ..Default::default()
        },
    )
    .unwrap();
    assert!(enc.len() < 200);
    assert!(heap::eq_exact(etf::decode(&enc, &mut h).unwrap(), t));
    assert!(etf::decode(&otp[..20], &mut h).is_err());
    let mut safe_heap = Heap::new();
    let unknown = [
        131, 119, 19, b'n', b'e', b'v', b'e', b'r', b'_', b's', b'e', b'e', b'n', b'_', b'a', b't',
        b'o', b'm', b'_', b'x', b'y', b'z',
    ];
    assert!(matches!(
        etf::decode_prefix(&unknown, &mut safe_heap, true),
        Err(etf::EtfError::UnknownAtom(_))
    ));
}

#[test]
fn etf_rejects_hostile_lengths_without_allocating() {
    let mut h = Heap::new();
    // LARGE_TUPLE_EXT / LIST_EXT / MAP_EXT / LARGE_BIG_EXT / BINARY_EXT claiming 0xFFFF_FFFF elements in 6 bytes.
    for tag in [105u8, 108, 116, 109] {
        let bomb = [131, tag, 0xFF, 0xFF, 0xFF, 0xFF];
        assert_eq!(
            etf::decode(&bomb, &mut h),
            Err(etf::EtfError::Truncated),
            "tag {tag}"
        );
    }
    // A bignum of more than BIG_ARITY_MAX digits is refused by its length alone, as in OTP.
    let big = [131, 111, 0xFF, 0xFF, 0xFF, 0xFF, 0];
    assert_eq!(etf::decode(&big, &mut h), Err(etf::EtfError::BadTag(111)));
    // Compressed header claiming a 4 GiB payload: inflate is bounded by the declared size and fails cleanly.
    let z = [
        131, 80, 0xFF, 0xFF, 0xFF, 0xFF, 0x78, 0x9C, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01,
    ];
    assert!(etf::decode(&z, &mut h).is_err());
    assert_eq!(
        h.capacity_words(),
        0,
        "nothing was allocated for hostile input"
    );
}

#[test]
fn enif_allocation_failure_returns_null_instead_of_panicking() {
    use beamrt::nif::api::{enif_alloc_env, enif_free_env, enif_make_new_binary};
    let env = enif_alloc_env();
    let mut t: Term = 0;
    // An impossible size makes malloc fail; the C contract is a NULL return, never an unwind.
    let p = unsafe { enif_make_new_binary(env, usize::MAX / 2, &mut t) };
    assert!(p.is_null());
    let ok = unsafe { enif_make_new_binary(env, 1000, &mut t) };
    assert!(!ok.is_null());
    unsafe { enif_free_env(env) };
}

#[test]
fn dist_handshake_between_two_beamrt_nodes() {
    let cookie = "t5-cookie";
    let b = Node::start_with("beamc_b_local@localhost", cookie, Publish::ListenOnly).unwrap();
    let port = b.port().unwrap();
    let server = std::thread::spawn(move || {
        let mut conn = b.accept().unwrap();
        let mut h = Heap::new();
        let m = conn.recv(&mut h).unwrap();
        let Control::RegSend { to_name, .. } = m.control else {
            panic!("{:?}", m.control)
        };
        (
            heap::atom_text(to_name).unwrap().to_owned(),
            fmt(m.payload.unwrap()),
            conn.peer.name.clone(),
        )
    });
    let a_node = Node::start_with("beamc_a_local@localhost", cookie, Publish::No).unwrap();
    let conn = a_node.connect_addr(("127.0.0.1", port)).unwrap();
    assert_eq!(conn.peer.name, "beamc_b_local@localhost");
    assert!(conn.peer.flags & dist::DFLAGS_MANDATORY == dist::DFLAGS_MANDATORY);
    let mut h = Heap::new();
    let me = a_node.make_pid(&mut h);
    let big = h.int128(1 << 100);
    let msg = h.tuple(&[a("hello"), big, NIL]);
    conn.reg_send(me, "mbox", msg).unwrap();
    let (name, payload, peer) = server.join().unwrap();
    assert_eq!(name, "mbox");
    assert_eq!(payload, "{hello,1267650600228229401496703205376,[]}");
    assert_eq!(peer, "beamc_a_local@localhost");
    // Wrong cookie is rejected.
    let c = Node::start_with("beamc_c_local@localhost", "other", Publish::ListenOnly).unwrap();
    let port_c = c.port().unwrap();
    let srv = std::thread::spawn(move || c.accept().err());
    assert!(a_node.connect_addr(("127.0.0.1", port_c)).is_err());
    assert!(matches!(
        srv.join().unwrap(),
        Some(dist::DistError::BadCookie)
    ));
}

fn find_erl() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("BEAMC_ERL") {
        return Some(PathBuf::from(p));
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join("erl"))
            .find(|p| p.is_file())
    })
}

struct ErlNode {
    child: Child,
    name: String,
}

impl Drop for ErlNode {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn start_erl(alive: &str, cookie: &str) -> Option<ErlNode> {
    let erl = find_erl()?;
    // Both peers use IPv4 TCP on this machine. Avoid depending on hostname
    // resolution or the order of localhost's IPv4 and IPv6 addresses.
    let name = format!("{alive}@127.0.0.1");
    let mut child = Command::new(erl)
        .args(["-name", &name, "-setcookie", cookie, "-noshell", "-noinput", "-kernel", "start_pg", "true"])
        .args([
            "-eval",
            "ok = pg:join(g_erl, self()), io:format(\"READY ~s~n\", [node()]), receive stop -> ok end.",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .ok()?;
    let stdout = child.stdout.take()?;
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for line in BufReader::new(stdout).lines().map_while(Result::ok) {
            if let Some(n) = line.strip_prefix("READY ") {
                let _ = tx.send(n.trim().to_owned());
            }
        }
    });
    let name = rx.recv_timeout(Duration::from_secs(30)).ok()?;
    Some(ErlNode { child, name })
}

#[test]
fn dist_interop_with_real_beam_smp_erpc_pg_and_incoming_connection() {
    let id = std::process::id();
    let cookie = format!("beamc_t5_{id}");
    let Some(erl) = start_erl(&format!("t5_erl_{id}"), &cookie) else {
        otp29::missing("erl that starts a node (BEAMC_ERL, or on PATH)");
        return;
    };
    let host = erl.name.split_once('@').unwrap().1.to_owned();
    let node = Node::start(&format!("beamc_t5_{id}@{host}"), &cookie, true)
        .expect("start + EPMD register");
    let info = dist::epmd::port_please(&host, &format!("beamc_t5_{id}"))
        .unwrap()
        .unwrap();
    assert_eq!(Some(info.port), node.port());
    let mut conn = node.connect(&erl.name).expect("handshake with beam.smp");
    assert_eq!(conn.peer.name, erl.name);
    let mut h = Heap::new();
    let t = Duration::from_secs(10);

    // erpc:call/4 exactly like erpc does it (spawn_request + monitor + DOWN reason).
    let l = h.list(&[heap::small(1), heap::small(2), heap::small(3)]);
    let r = node
        .erpc_call(&mut conn, &mut h, "lists", "reverse", &[l], t)
        .unwrap();
    assert_eq!(fmt(r), "[3,2,1]");
    let r = node
        .erpc_call(&mut conn, &mut h, "erlang", "node", &[], t)
        .unwrap();
    assert_eq!(heap::atom_text(r), Some(erl.name.as_str()));

    // ETF byte-identity: beam.smp's term_to_binary/1 of a rich term == ours.
    let me = node.make_pid(&mut h);
    let rf = node.make_ref(&mut h);
    let fl = h.float(-0.125);
    let big = h.int128(-(1i128 << 90));
    let bits = h.bitstring(&[0xAB, 0xC0], 11);
    let bin = h.binary(&[7u8; 100]);
    let s = h.string(b"str");
    let exp = h.export(a("lists"), a("map"), 2);
    let m = h
        .map(&[(a("k"), heap::small(1)), (heap::small(2), fl)], true)
        .unwrap();
    let rich = h.tuple(&[me, rf, fl, big, bits, bin, s, exp, m, a("ünïcødé"), NIL]);
    let remote = node
        .erpc_call(&mut conn, &mut h, "erlang", "term_to_binary", &[rich], t)
        .unwrap();
    let ours = etf::encode(rich).unwrap();
    assert_eq!(
        heap::binary_bytes(remote).unwrap(),
        ours.as_slice(),
        "byte-identical ETF"
    );
    let back = node
        .erpc_call(&mut conn, &mut h, "erlang", "binary_to_term", &[remote], t)
        .unwrap();
    assert!(heap::eq_exact(back, rich), "{} vs {}", fmt(back), fmt(rich));

    // pg (OTP 29 data_publisher protocol): discover, learn remote groups, publish ours.
    let mut pg = PgScope::new(&node, "pg");
    pg.discover(&conn).unwrap();
    let deadline = Instant::now() + t;
    while pg.remote_members(a("g_erl")).is_empty() {
        assert!(Instant::now() < deadline, "pg sync from beam.smp timed out");
        if let Some(m) = conn
            .recv_timeout(&mut h, Duration::from_millis(200))
            .unwrap()
        {
            if let Some(p) = m.payload {
                pg.handle(&conn, p).unwrap();
            }
        }
    }
    assert_eq!(
        dist::term_node(pg.remote_members(a("g_erl"))[0].term()),
        Some(erl.name.as_str())
    );
    let member = node.make_pid(&mut h);
    pg.join(&conn, a("g_rust"), &[member]).unwrap();
    let mut members = String::new();
    for _ in 0..50 {
        let r = node
            .erpc_call(&mut conn, &mut h, "pg", "get_members", &[a("g_rust")], t)
            .unwrap();
        members = fmt(r);
        if members != "[]" {
            break;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(members, format!("[{}]", fmt(member)));

    // Incoming connection: beam.smp connects to a second beamrt node and sends to a registered name.
    let b2_name = format!("beamc_t5b_{id}@{host}");
    let b2 = Node::start(&b2_name, &cookie, true).unwrap();
    let srv = std::thread::spawn(move || {
        let mut c = b2.accept().expect("accept from beam.smp");
        let mut hh = Heap::new();
        loop {
            let m = c.recv(&mut hh).unwrap();
            if c.auto_reply(&m).unwrap() {
                continue;
            }
            if let Control::RegSend { to_name, .. } = m.control {
                if heap::atom_text(to_name) == Some("beamc_mbox") {
                    return (c.peer.name.clone(), fmt(m.payload.unwrap()));
                }
            }
        }
    });
    let r = node
        .erpc_call(&mut conn, &mut h, "net_adm", "ping", &[a(&b2_name)], t)
        .unwrap();
    assert_eq!(fmt(r), "pong");
    let dest = h.tuple(&[a("beamc_mbox"), a(&b2_name)]);
    let payload = h.tuple(&[a("hello_from_beam"), heap::small(42)]);
    node.erpc_call(&mut conn, &mut h, "erlang", "send", &[dest, payload], t)
        .unwrap();
    let (peer, got) = srv.join().unwrap();
    assert_eq!(peer, erl.name);
    assert_eq!(got, "{hello_from_beam,42}");
}

// ------------------------------------------------------------------------------------------
// Track 9C: hashed `set` shards, in-place `update_counter`
// ------------------------------------------------------------------------------------------

#[test]
fn ets_update_counter_in_place_and_overflow_to_bignum() {
    let owner = fresh_pid();
    let mut h = Heap::new();
    let tab = ets::new_table(a("t9c_uc"), TableOpts::default(), owner).unwrap();
    let max = heap::MAX_SMALL;
    let o = h.tuple(&[a("k"), heap::small(max - 1), a("x"), heap::small(7)]);
    tab.insert(owner, &[o]).unwrap();
    let uc = |tab: &ets::Table, op: Term, h: &mut Heap| tab.update_counter(owner, a("k"), op, None, h);
    // Small → small, in place.
    assert_eq!(fmt(uc(&tab, heap::small(1), &mut h).unwrap()), max.to_string());
    // Small → bignum (general path), bignum → small again.
    assert_eq!(
        fmt(uc(&tab, heap::small(1), &mut h).unwrap()),
        (max as i128 + 1).to_string()
    );
    let got = tab.lookup(owner, a("k"), &mut h).unwrap();
    assert_eq!(fmt(got[0]), format!("{{k,{},x,7}}", max as i128 + 1));
    assert_eq!(fmt(uc(&tab, heap::small(-2), &mut h).unwrap()), (max - 1).to_string());
    // `{Pos, Incr}` and the threshold form, in place on element 4.
    let op = h.tuple(&[heap::small(4), heap::small(5)]);
    assert_eq!(fmt(uc(&tab, op, &mut h).unwrap()), "12");
    let op = h.tuple(&[heap::small(4), heap::small(10), heap::small(20), heap::small(-1)]);
    assert_eq!(fmt(uc(&tab, op, &mut h).unwrap()), "-1");
    let got = tab.lookup(owner, a("k"), &mut h).unwrap();
    assert_eq!(fmt(got[0]), format!("{{k,{},x,-1}}", max - 1));
    // Errors: key position, non-integer element, missing key without default, bad op.
    let op = h.tuple(&[heap::small(1), heap::small(1)]);
    assert!(uc(&tab, op, &mut h).is_err());
    let op = h.tuple(&[heap::small(3), heap::small(1)]);
    assert!(uc(&tab, op, &mut h).is_err());
    let op = h.tuple(&[heap::small(9), heap::small(1)]);
    assert!(uc(&tab, op, &mut h).is_err());
    assert!(tab.update_counter(owner, a("nokey"), heap::small(1), None, &mut h).is_err());
    assert!(uc(&tab, a("one"), &mut h).is_err());
    // Missing key with a default object: inserted, then counted.
    let d = h.tuple(&[a("ignored"), heap::small(100)]);
    assert_eq!(
        fmt(tab.update_counter(owner, a("new"), heap::small(3), Some(d), &mut h).unwrap()),
        "103"
    );
    assert_eq!(
        fmt(tab.update_counter(owner, a("new"), heap::small(3), Some(d), &mut h).unwrap()),
        "106"
    );
    assert_eq!(tab.size(), 2);
    // Not allowed for another process on a protected table; bags are badarg.
    assert!(tab.update_counter(fresh_pid(), a("k"), heap::small(1), None, &mut h).is_err());
    let bag = ets::new_table(
        a("t9c_bag"),
        TableOpts {
            ty: TableType::Bag,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    let o = h.tuple(&[a("k"), heap::small(1)]);
    bag.insert(owner, &[o]).unwrap();
    assert!(bag.update_counter(owner, a("k"), heap::small(1), None, &mut h).is_err());
    // A counter in an ordered_set is updated in place too.
    let os = ets::new_table(
        a("t9c_os"),
        TableOpts {
            ty: TableType::OrderedSet,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    let o = h.tuple(&[heap::small(1), heap::small(41)]);
    os.insert(owner, &[o]).unwrap();
    let k = h.float(1.0);
    assert_eq!(fmt(os.update_counter(owner, k, heap::small(1), None, &mut h).unwrap()), "42");
}

#[test]
fn ets_set_iteration_order_and_delete_while_traversing() {
    for write_concurrency in [ets::WriteConcurrency::Off, ets::WriteConcurrency::On] {
        let owner = fresh_pid();
        let mut h = Heap::new();
        let tab = ets::new_table(
            a("t9c_iter"),
            TableOpts {
                write_concurrency,
                ..Default::default()
            },
            owner,
        )
        .unwrap();
        let mut bin_keys = Vec::new();
        for i in 0..500i64 {
            let k = h.binary(format!("key-{i}").as_bytes());
            bin_keys.push(k);
            let o = obj(&mut h, k, heap::small(i));
            tab.insert(owner, &[o]).unwrap();
            // Same bytes in a fresh term: =:= key, so it overwrites.
            let k2 = h.binary(format!("key-{i}").as_bytes());
            let o2 = obj(&mut h, k2, heap::small(i * 10));
            tab.insert(owner, &[o2]).unwrap();
        }
        assert_eq!(tab.size(), 500);
        // 1 and 1.0 are different keys in a set.
        let f = h.float(1.0);
        let o = obj(&mut h, f, a("float"));
        let o2 = obj(&mut h, heap::small(1), a("int"));
        assert!(tab.insert_new(owner, &[o, o2]).unwrap());
        assert!(!tab.insert_new(owner, &[o]).unwrap());
        assert_eq!(tab.size(), 502);
        if !write_concurrency.is_enabled() {
            // One shard: tab2list in insertion order.
            let l = tab.tab2list(owner, &mut h).unwrap();
            assert_eq!(fmt(l[0]), "{<<\"key-0\">>,0}");
            assert_eq!(fmt(l[499]), "{<<\"key-499\">>,4990}");
            assert_eq!(fmt(l[501]), "{1,int}");
        }
        // Delete every key while walking first/next: each is visited exactly once.
        let mut seen = std::collections::HashSet::new();
        let mut k = tab.first(owner, &mut h).unwrap();
        while let Some(key) = k {
            assert!(seen.insert(fmt(key)), "visited twice: {}", fmt(key));
            tab.delete(owner, key).unwrap();
            k = tab.next(owner, key, &mut h).unwrap();
        }
        assert_eq!(seen.len(), 502);
        assert_eq!(tab.size(), 0);
        assert_eq!(tab.first(owner, &mut h).unwrap(), None);
        // A key that was never in the table: badarg (ERTS, unfixed table).
        assert!(tab.next(owner, a("never"), &mut h).is_err());
        // Re-insert after the deletes; lookups and member still exact.
        for (i, &k) in bin_keys.iter().enumerate().take(50) {
            let o = obj(&mut h, k, heap::small(i as i64));
            tab.insert(owner, &[o]).unwrap();
        }
        assert_eq!(tab.size(), 50);
        let k = h.binary(b"key-7");
        assert_eq!(fmt(tab.lookup(owner, k, &mut h).unwrap()[0]), "{<<\"key-7\">>,7}");
        assert!(!tab.member(owner, bin_keys[60]).unwrap());
        let mut n = 0;
        let mut k = tab.first(owner, &mut h).unwrap();
        while let Some(key) = k {
            n += 1;
            k = tab.next(owner, key, &mut h).unwrap();
        }
        assert_eq!(n, 50);
        ets::delete_table(&tab, owner).unwrap();
    }
}

#[test]
fn ets_public_set_concurrent_update_counter_and_insert() {
    let owner = fresh_pid();
    let tab = ets::new_table(
        a("t9c_conc"),
        TableOpts {
            access: Access::Public,
            write_concurrency: ets::WriteConcurrency::On,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    let threads = 8;
    let keys = 64i64;
    let per = 4000;
    std::thread::scope(|s| {
        for t in 0..threads {
            let tab = &tab;
            s.spawn(move || {
                let me = fresh_pid();
                let mut h = Heap::new();
                for i in 0..per {
                    let k = heap::small((i * 7 + t) % keys);
                    // The knucleotide idiom: update_counter, insert on a miss. Racing
                    // inserts of the same new key are resolved by insert_new + retry.
                    if tab.update_counter(me, k, heap::small(1), None, &mut h).is_err() {
                        let o = obj(&mut h, k, heap::small(1));
                        if !tab.insert_new(me, &[o]).unwrap() {
                            tab.update_counter(me, k, heap::small(1), None, &mut h).unwrap();
                        }
                    }
                    h.clear();
                }
            });
        }
    });
    let mut h = Heap::new();
    let mut total = 0i128;
    for o in tab.tab2list(owner, &mut h).unwrap() {
        total += heap::int_value(heap::tuple_elems(o).unwrap()[1]).unwrap();
    }
    assert_eq!(tab.size(), keys as usize);
    assert_eq!(total, (threads * per) as i128);
}

fn concurrent_opts(ty: TableType) -> TableOpts {
    TableOpts {
        ty,
        access: Access::Public,
        read_concurrency: true,
        write_concurrency: ets::WriteConcurrency::On,
        ..TableOpts::default()
    }
}

#[test]
fn ets_concurrent_writes_keep_the_decentralized_size_exact() {
    use std::sync::atomic::AtomicBool;
    let owner = fresh_pid();
    for ty in [TableType::Set, TableType::OrderedSet, TableType::Bag] {
        let tab = ets::new_table(a("conc_size"), concurrent_opts(ty), owner).unwrap();
        let stop = AtomicBool::new(false);
        let kept = std::thread::scope(|threads| {
            // `member` and `info(size)` readers run against every write.
            let readers: Vec<_> = (0..2)
                .map(|_| {
                    threads.spawn(|| {
                        while !stop.load(Ordering::Relaxed) {
                            assert!(tab.size() <= 4 * 2_000);
                            let _ = tab.member(owner, heap::small(5)).unwrap();
                        }
                    })
                })
                .collect();
            let writers: Vec<_> = (0..4i64)
                .map(|w| {
                    let tab = &tab;
                    threads.spawn(move || {
                        let mut h = Heap::new();
                        let mut kept = 0usize;
                        for i in 0..2_000 {
                            let key = heap::small(w * 10_000 + i);
                            let row = h.tuple(&[key, key]);
                            tab.insert(owner, &[row]).unwrap();
                            if i % 3 == 0 {
                                tab.delete(owner, key).unwrap();
                            } else {
                                kept += 1;
                            }
                        }
                        kept
                    })
                })
                .collect();
            let kept: usize = writers.into_iter().map(|w| w.join().unwrap()).sum();
            stop.store(true, Ordering::Relaxed);
            readers.into_iter().for_each(|r| r.join().unwrap());
            kept
        });
        assert_eq!(tab.size(), kept, "{ty:?}");
        let mut out = Heap::new();
        let mut objects = 0;
        for w in 0..4i64 {
            for i in 0..2_000 {
                objects += tab.lookup(owner, heap::small(w * 10_000 + i), &mut out).unwrap().len();
            }
        }
        assert_eq!(objects, kept, "{ty:?}");
        ets::delete_table(&tab, owner).unwrap();
    }
}

#[test]
fn ets_delete_frees_objects_while_other_threads_cache_the_table() {
    use std::sync::atomic::AtomicBool;
    let owner = fresh_pid();
    for ty in [TableType::Set, TableType::OrderedSet] {
        let tab = ets::new_table(a("conc_delete"), concurrent_opts(ty), owner).unwrap();
        let mut h = Heap::new();
        let tid = ets::tid_term(&tab, &mut h).0;
        let blob = h.binary(&[7; 48]);
        for i in 0..2_000 {
            let row = h.tuple(&[heap::small(i), blob]);
            tab.insert(owner, &[row]).unwrap();
        }
        assert!(tab.memory_words() > 2_000);
        let (cached_tx, cached_rx) = std::sync::mpsc::channel();
        let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
        let stop = AtomicBool::new(false);
        std::thread::scope(|threads| {
            // Owned here so a failed assertion below releases the caching thread.
            let done_tx = done_tx;
            // Another thread resolves the table (its whereis cache now holds it) and stays.
            threads.spawn(move || {
                assert!(ets::whereis(tid).is_some());
                cached_tx.send(()).unwrap();
                let _ = done_rx.recv();
                // Its cache entry is stale now.
                assert!(ets::whereis(tid).is_none());
            });
            // Writers race the deletion through their own references.
            let racers: Vec<_> = (0..3i64)
                .map(|w| {
                    let (tab, stop) = (&tab, &stop);
                    threads.spawn(move || {
                        let mut h = Heap::new();
                        let mut i = 0;
                        while !stop.load(Ordering::Relaxed) {
                            let key = heap::small(100_000 * (w + 1) + i % 512);
                            let row = h.tuple(&[key, key]);
                            match tab.insert(owner, &[row]) {
                                Ok(()) | Err(ets::EtsError::NoTable) => {}
                                Err(e) => panic!("{e:?}"),
                            }
                            i += 1;
                            if i % 512 == 0 {
                                h.clear();
                            }
                        }
                    })
                })
                .collect();
            cached_rx.recv().unwrap();
            ets::delete_table(&tab, owner).unwrap();
            stop.store(true, Ordering::Relaxed);
            racers.into_iter().for_each(|r| r.join().unwrap());
            // The other thread still caches the table, yet its objects are gone.
            assert!(Arc::strong_count(&tab) >= 2, "{ty:?}");
            assert_eq!(tab.memory_words(), 0, "{ty:?}");
            assert_eq!(tab.size(), 0, "{ty:?}");
            assert_eq!(tab.member(owner, heap::small(1)), Err(ets::EtsError::NoTable));
            done_tx.send(()).unwrap();
        });
    }
}
