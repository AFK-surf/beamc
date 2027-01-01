//! beamrt against OTP 29.1.2 for the oracles of the reference semantics that stand for the world,
//! `Runtime.invokeBif`, `send` and `wait` (TCB-ORACLE). They are
//! parameters in Lean, with nothing to run, so the reference is what OTP does with the same request
//! in the same state.
//!
//! `oracle_world/oracle_world.erl` runs the cases and prints a record for each: the answer and what can
//! be observed afterwards (the mailbox, the receiver's messages, what a monitor and a link see).
//! `oracle_world.expected` holds OTP's records and `oracle_world_halt.expected` how each `halt/2` case
//! ends the program; `scripts/specfuzz/oracle-world.sh` records them and checks that they are still what
//! OTP answers (`refsem-check.sh bif`). Here the program compiled by beamc, with the optimizer and
//! without, must print the same records.
//!
//! A difference that is known is a line of `oracle_world.known`; the list only shrinks. Not covered:
//! the rest of TCB-ORACLE (spawn, links and monitors as such, registered names as such, ETS), and
//! builtins outside `ADMITTED`, which certified code cannot call (`R-RT-BIF-GATE`).

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use beamc_core::mach_verify::linear::table::ADMITTED;
use beamc_driver::link::{host_target, link_executable};
use beamc_driver::{append_entry_glue, compile_beams, entry_xentry_symbol, write_object};
use common::{host_libbeamrt, BuiltExe, TempDir};

const MODULES: [&str; 3] = ["oracle_world", "oracle_world_info", "oracle_world_nif"];

fn case_file(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/oracle_world").join(name)
}

fn read(name: &str) -> String {
    let path = case_file(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Key -> the lines observed.
type Records = BTreeMap<String, Vec<String>>;

/// The records of an output; an error if it is cut short, repeats a key or holds none.
fn records(text: &str) -> Result<Records, String> {
    let (mut out, mut key, mut ended) = (Records::new(), None::<String>, false);
    for line in text.lines() {
        if ended {
            return Err(format!("output after the last record: {line}"));
        }
        if line == "{case,end}" {
            ended = true;
        } else if let Some(k) = line.strip_prefix("{case,").and_then(|l| l.strip_suffix('}')) {
            if out.insert(k.to_owned(), Vec::new()).is_some() {
                return Err(format!("two records of {k}"));
            }
            key = Some(k.to_owned());
        } else {
            let k = key.as_ref().ok_or_else(|| format!("output before the first record: {line}"))?;
            out.get_mut(k).unwrap().push(line.to_owned());
        }
    }
    match (ended, out.is_empty(), out.iter().find(|(_, lines)| lines.is_empty())) {
        (false, ..) => Err(format!("the program stopped in {key:?}")),
        (_, true, _) => Err("no record".into()),
        (_, _, Some((k, _))) => Err(format!("nothing observed in {k}")),
        _ => Ok(out),
    }
}

/// A known difference: beamrt's lines (joined with `⏎`) for a key, and why.
struct Known {
    bug: bool,
    beamrt: String,
}

/// `Kind<TAB>Key<TAB>Beamrt's lines<TAB>Reason`. `scope`: beamrt does something else by design, named in
/// TCB-ORACLE's text; `bug`: to be fixed, with an open row in TCB_UNTESTED while there is one.
fn known(text: &str) -> BTreeMap<String, Known> {
    let lines = text.lines().filter(|l| !l.starts_with('#') && !l.is_empty());
    lines
        .map(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            let [kind, key, beamrt, reason] = fields[..] else { panic!("oracle_world.known: {line}") };
            assert!(matches!(kind, "scope" | "bug") && !reason.is_empty(), "oracle_world.known: {line}");
            (key.to_owned(), Known { bug: kind == "bug", beamrt: beamrt.to_owned() })
        })
        .fold(BTreeMap::new(), |mut all, (key, line)| {
            assert!(all.insert(key.clone(), line).is_none(), "oracle_world.known: two lines for {key}");
            all
        })
}

/// Every key whose record is not OTP's, or not the known difference, with what is wrong.
fn differences(otp: &Records, beamrt: &Records, known: &BTreeMap<String, Known>) -> BTreeMap<String, String> {
    let keys: BTreeSet<&String> = otp.keys().chain(beamrt.keys()).chain(known.keys()).collect();
    let mut out = BTreeMap::new();
    for key in keys {
        let wrong = match (otp.get(key), beamrt.get(key), known.get(key)) {
            (Some(a), Some(b), None) if a == b => continue,
            (Some(a), Some(b), Some(k)) if a != b && b.join("⏎") == k.beamrt => continue,
            (Some(a), Some(b), Some(_)) if a == b => "a known difference that is gone: drop it from oracle_world.known".into(),
            (Some(a), Some(b), _) => format!("OTP {a:?}\n    beamrt {b:?}"),
            (None, _, _) => "no such case".into(),
            (_, None, _) => "not run".into(),
        };
        out.insert(key.clone(), wrong);
    }
    out
}

fn assert_same(what: &str, wrong: &BTreeMap<String, String>) {
    let shown: Vec<String> = wrong.iter().map(|(k, w)| format!("  {k}\n    {w}")).collect();
    assert!(wrong.is_empty(), "{what}: {} records differ from OTP 29.1.2\n{}", wrong.len(), shown.join("\n"));
}

fn build(optimized: bool) -> BuiltExe {
    let raw: Vec<Vec<u8>> = MODULES.iter().map(|m| std::fs::read(case_file(&format!("{m}.beam"))).unwrap()).collect();
    let beams: Vec<&[u8]> = raw.iter().map(Vec::as_slice).collect();
    let mut program = compile_beams(&beams, host_target(), optimized).unwrap_or_else(|e| panic!("[{}] {}", e.stage, e.message));
    let entry = entry_xentry_symbol(&program, "oracle_world", "main", 0).unwrap();
    append_entry_glue(&mut program, &entry, 0).unwrap();
    let dir = TempDir::new("oracle-world");
    let (object, exe) = (dir.join("oracle_world.o"), dir.join("oracle_world"));
    std::fs::write(&object, write_object(&program).unwrap()).unwrap();
    link_executable(host_target(), object, host_libbeamrt().to_path_buf(), exe.clone(), Vec::new()).unwrap();
    BuiltExe::new(dir, exe)
}

/// Builds `oracle_world_nif.c` as the library of its module and of another one.
fn build_nifs(dir: &Path) {
    for module in ["oracle_world_nif", "oracle_world_other"] {
        let mut cc = Command::new(std::env::var("CC").unwrap_or_else(|_| "cc".into()));
        cc.args(["-shared", "-fPIC", "-O2", "-Wall", "-Werror", "-I"])
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamrt/include"))
            .arg(format!("-DORACLE_MODULE={module}"))
            .arg(case_file("oracle_world_nif.c"))
            .arg("-o")
            .arg(dir.join(format!("{module}.so")));
        if cfg!(target_os = "macos") {
            cc.args(["-undefined", "dynamic_lookup"]);
        }
        let out = cc.output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
}

fn run(exe: &Path, var: &str, value: &str) -> Output {
    use std::os::unix::process::CommandExt;
    extern "C" {
        fn setrlimit(resource: std::ffi::c_int, limit: *const [u64; 2]) -> std::ffi::c_int;
    }
    // `halt(abort, [])` would write a core dump of the whole address space, which takes minutes where
    // the kernel pipes it to a program. A limit of 1 byte is the one that stops that too (core(5));
    // RLIMIT_CORE is 4 on Linux and macOS.
    // It fails where the limit is 0 already and may not be raised: no dump there either.
    let no_core = || {
        unsafe { setrlimit(4, &[1, 1]) };
        Ok(())
    };
    let mut command = Command::new(exe);
    // SAFETY: `setrlimit` is async-signal-safe and the closure allocates nothing.
    unsafe { command.pre_exec(no_core) };
    let mut child = command
        .env(var, value)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    // A case that never ends is a wrong answer, not a stuck job. (All of them take 40 s to 135 s of a debug build, by how busy the machine is.)
    let (pid, done) = (child.id(), std::sync::mpsc::channel::<()>());
    let watch = std::thread::spawn(move || {
        if done.1.recv_timeout(std::time::Duration::from_secs(400)) == Err(std::sync::mpsc::RecvTimeoutError::Timeout) {
            let _ = Command::new("kill").args(["-KILL", &pid.to_string()]).status();
        }
    });
    let mut out = Output { status: Default::default(), stdout: Vec::new(), stderr: Vec::new() };
    use std::io::Read;
    child.stdout.take().unwrap().read_to_end(&mut out.stdout).unwrap();
    child.stderr.take().unwrap().read_to_end(&mut out.stderr).unwrap();
    drop(done.0);
    watch.join().unwrap();
    out.status = child.wait().unwrap();
    out
}

/// The status as a shell gives it.
fn status(out: &Output) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    out.status.code().unwrap_or_else(|| 128 + out.status.signal().unwrap())
}

fn answers_as_otp(optimized: bool) {
    let exe = build(optimized);
    let nifs = TempDir::new("oracle-world-nif");
    build_nifs(&nifs);
    let out = run(&exe, "ORACLE_NIF_DIR", nifs.path().to_str().unwrap());
    let stderr = String::from_utf8_lossy(&out.stderr);
    let beamrt = records(&String::from_utf8_lossy(&out.stdout)).unwrap_or_else(|e| panic!("{e}\n{stderr}"));
    assert!(out.status.success() && stderr.is_empty(), "{:?}\n{stderr}", out.status);
    let (otp, known) = (records(&read("oracle_world.expected")).unwrap(), known(&read("oracle_world.known")));
    assert_same("oracle_world", &differences(&otp, &beamrt, &known));
    // Each halt case ends a program of its own.
    let expected = read("oracle_world_halt.expected");
    for line in expected.lines() {
        let case = line.split(' ').next().unwrap();
        let out = run(&exe, "ORACLE_HALT", case);
        let text = String::from_utf8_lossy(&out.stdout).trim_end().replace('\n', "|");
        assert_eq!(format!("{case} {} {text}", status(&out)), line, "erlang:halt/2, case {case}");
    }
    println!(
        "oracle_world: optimized {optimized}, {} records, known differences: {} scope, {} bug, {} halt cases",
        beamrt.len(),
        known.values().filter(|k| !k.bug).count(),
        known.values().filter(|k| k.bug).count(),
        expected.lines().count()
    );
}

#[test]
fn builtins_sends_and_waits_answer_as_otp() {
    answers_as_otp(true);
}

#[test]
fn builtins_sends_and_waits_answer_as_otp_without_the_optimizer() {
    answers_as_otp(false);
}

/// Every builtin certified code may call has cases in each form of a call, and one in which it returns
/// (`halt/2` returns never, `nif_error/1`, `exit/1`, `error/1,2,3` and `throw/1` always raise). A row added to `ADMITTED` fails
/// here until it has cases.
#[test]
fn every_admitted_builtin_has_cases() {
    let otp = records(&read("oracle_world.expected")).unwrap();
    assert!(!ADMITTED.is_empty());
    for row in ADMITTED {
        let name = format!("{}:{}/{}", row.module, row.function, row.arity);
        for form in ["s", "t", "a"] {
            let cases = |wanted: &str| {
                otp.iter()
                    .filter(|(k, v)| {
                        k.starts_with(&format!("{{\"{name}\",")) && k.ends_with(&format!(",{form}}}")) && v.last().unwrap().starts_with(wanted)
                    })
                    .count()
            };
            match name.as_str() {
                "erlang:halt/2" => {
                    assert!(cases("{error,badarg}") > 0, "{name} {form}");
                    assert!(read("oracle_world_halt.expected").lines().count() >= 9, "{name}: every form ends programs");
                }
                "erlang:nif_error/1" => assert!(cases("{true,erlang,nif_error,true,") > 0, "{name} {form}"),
                "erlang:exit/1" => assert!(cases("{exit,") > 0 && cases("{down,") > 0, "{name} {form}"),
                "erlang:error/1" | "erlang:error/2" | "erlang:error/3" => {
                    assert!(cases("{error,") > 0 && cases("{top,true,") > 0, "{name} {form}")
                }
                "erlang:throw/1" => assert!(cases("{throw,") > 0, "{name} {form}"),
                "erlang:monotonic_time/1" => assert!(cases("{true,true,true,true}") > 0, "{name} {form}"),
                "erlang:has_prepared_code_on_load/1" => assert!(cases("{error,badarg}") > 0, "{name} {form}"),
                _ => assert!(cases("{r,") > 0, "{name}: no case returns in form {form}"),
            }
        }
    }
}

/// The comparison notices each kind of wrong answer, and reports that record alone.
#[test]
fn the_comparison_reports_a_changed_answer_and_nothing_else() {
    let (otp, none) = (records(&read("oracle_world.expected")).unwrap(), BTreeMap::new());
    assert!(differences(&otp, &otp, &none).is_empty());
    let changed = |key: &str, from: &str, to: &str| {
        let mut beamrt = otp.clone();
        let line = beamrt.get_mut(key).unwrap_or_else(|| panic!("no record {key}")).last_mut().unwrap();
        assert!(line.contains(from), "{key}: {line}");
        *line = line.replacen(from, to, 1);
        let wrong: Vec<String> = differences(&otp, &beamrt, &none).into_keys().collect();
        assert_eq!(wrong, [key], "{from} -> {to}");
    };
    // a wrong result, a wrong reason, a wrong class
    changed("{\"erlang:get_module_info/2\",module,s}", "oracle_world_info", "oracle_world");
    changed("{\"erlang:nif_error/1\",atom,t}", "true,erlang", "false,erlang");
    changed("{\"erlang:exit/1\",{caught,atom},a}", "{exit,", "{error,");
    changed("{\"erlang:exit/1\",{uncaught,atom},s}", "down,bye", "down,normal");
    // a message lost, two messages the wrong way round, a message left that was taken
    changed("{send,other,s}", "[{m,s}]", "[]");
    changed("{send,order_with_exit,a}", "[first,{'EXIT',signal},last]", "[first,last,{'EXIT',signal}]");
    changed("{wait,{there,{later,0}},all}", "[a,b,", "[b,a,");
    changed("{wait,{there,{last,50}},all}", "[a,b]", "[a,b,{want,1}]");
    // the other branch of a wait
    changed("{wait,{finite,others_arrive},all}", "{timeout,true}", "{timeout,false}");
    changed("{wait,{zero,empty},all}", "timeout", "{got,1}");

    // a record missing, one too many, a known difference that is gone, a known one that changed
    let key = "{send,self,s}".to_owned();
    let mut short = otp.clone();
    short.remove(&key);
    assert_eq!(differences(&otp, &short, &none).into_keys().collect::<Vec<_>>(), [key.as_str()]);
    assert_eq!(differences(&short, &otp, &none).into_keys().collect::<Vec<_>>(), [key.as_str()]);
    let listed = BTreeMap::from([(key.clone(), Known { bug: false, beamrt: "x".into() })]);
    assert_eq!(differences(&otp, &otp, &listed).into_keys().collect::<Vec<_>>(), [key.as_str()]);
    let mut other = otp.clone();
    other.insert(key.clone(), vec!["y".into()]);
    assert_eq!(differences(&otp, &other, &listed).into_keys().collect::<Vec<_>>(), [key.as_str()]);
    other.insert(key, vec!["x".into()]);
    assert!(differences(&otp, &other, &listed).is_empty());

    // an output that is empty, cut short, or repeats a case is no output
    let text = read("oracle_world.expected");
    assert!(records("").is_err() && records("{case,end}\n").is_err());
    assert!(records(text.strip_suffix("{case,end}\n").unwrap()).is_err());
    assert!(records("{case,a}\n1\n{case,a}\n1\n{case,end}\n").is_err());
    assert!(records("{case,a}\n{case,b}\n1\n{case,end}\n").is_err());
}
