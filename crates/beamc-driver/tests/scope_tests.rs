//! Execution scopes and Islands from the source to the running program: `lib/beamc_scope` and
//! `beamc --island`.

mod common;

use common::{host_libbeamrt, otp29, TempDir};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Compiles Erlang files to `dir`; `None` without an OTP 29.
fn erlc(dir: &Path, sources: &[PathBuf]) -> Option<()> {
    let erlc = otp29::lib_dir()?.parent().unwrap().join("bin/erlc");
    let out = Command::new(erlc).arg("-o").arg(dir).args(sources).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stdout));
    Some(())
}

fn beams_in(dir: &Path) -> Vec<PathBuf> {
    let files = std::fs::read_dir(dir).unwrap().map(|file| file.unwrap().path());
    files.filter(|path| path.extension().is_some_and(|x| x == "beam")).collect()
}

/// The modules of kernel, stdlib and erts.
fn otp_beams() -> Vec<PathBuf> {
    let apps = std::fs::read_dir(otp29::lib_dir().unwrap()).unwrap().map(|app| app.unwrap());
    apps.filter(|app| ["kernel-", "stdlib-", "erts-"].iter().any(|a| app.file_name().to_str().unwrap().starts_with(a)))
        .flat_map(|app| beams_in(&app.path().join("ebin")))
        // Its on-load function wants a NIF library.
        .filter(|beam| !beam.ends_with("zstd.beam"))
        .collect()
}

fn library() -> Vec<PathBuf> {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/beamc_scope/src");
    vec![src.join("beamc_scope.erl"), src.join("beamc_scope_gleam.erl")]
}

fn beamc(args: &[&str], out: &Path, beams: &[PathBuf]) -> Output {
    let mut beamc = Command::new(env!("CARGO_BIN_EXE_beamc"));
    beamc.args(["--emit", "exe", "--runtime"]).arg(host_libbeamrt()).args(args).arg("-o").arg(out).args(beams);
    beamc.output().unwrap()
}

#[test]
fn the_modules_of_an_island_run_in_its_scopes_alone() {
    let dir = TempDir::new("scope");
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/scope_fixtures");
    let mut sources = library();
    sources.extend(["scope_main", "plugin", "plugin_util", "other"].map(|m| fixtures.join(m).with_extension("erl")));
    let Some(()) = erlc(dir.path(), &sources) else { return };
    let mut beams = beams_in(dir.path());
    beams.extend(otp_beams());
    let exe = dir.path().join("scopes");
    let islands = ["--entry", "scope_main:main", "--island", "plugins=plugin,plugin_*", "--island", "others=other"];
    let built = beamc(&islands, &exe, &beams);
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let ran = Command::new(&exe).output().unwrap();
    let (out, err) = (String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    assert!(ran.status.success() && out.trim().ends_with("done"), "{}\n{out}\n{err}", ran.status);
}

/// Compiles a program of `mainland` and the Islands `a` and `b` of one module each; what the
/// compiler says when it refuses it.
fn refusal(label: &str, mainland: &str, a: &str) -> Option<String> {
    let dir = TempDir::new(label);
    let write = |name: &str, body: &str| {
        let path = dir.path().join(name).with_extension("erl");
        std::fs::write(&path, format!("-module({name}).\n{body}\n")).unwrap();
        path
    };
    let mut sources = library();
    sources.push(write("mainland", &format!("-export([main/0]).\n{mainland}")));
    sources.push(write("a", &format!("-export([f/1]).\n{a}")));
    sources.push(write("b", "-export([f/1]).\nf(X) -> X."));
    erlc(dir.path(), &sources)?;
    let args = ["--entry", "mainland:main", "--island", "a=a", "--island", "b=b"];
    let built = beamc(&args, &dir.path().join("exe"), &beams_in(dir.path()));
    Some(if built.status.success() { String::new() } else { String::from_utf8_lossy(&built.stderr).into_owned() })
}

#[test]
fn a_function_of_an_island_is_only_named_as_the_entry_of_a_scope() {
    let plain = "f(X) -> X.";
    let limits = "#{memory => 1000000}";
    if refusal("scope-ok", &format!("main() -> beamc_scope:run({limits}, fun a:f/1, 1)."), plain).is_none() {
        return;
    }
    let accepted = [
        (format!("main() -> {{ok, _}} = beamc_scope:start({limits}, fun a:f/1, 1), beamc_scope:run({limits}, fun b:f/1, 1)."), plain),
        // A name the program computes is the runtime's to refuse.
        ("main() -> (get(module)):f(1).".to_owned(), plain),
        ("main() -> ok.".to_owned(), "f(X) -> mainland:main(), lists:sort(X)."),
        ("main() -> ok.".to_owned(), "f(X) -> G = fun a:f/1, G(X)."),
    ];
    let run = |what: &str| format!("main() -> beamc_scope:run({what}).");
    let refused = [
        ("main() -> X = a:f(1), X + 1.".to_owned(), plain, "mainland:main/0 calls a:f/1 of the Island `a`"),
        ("main() -> a:f(1).".to_owned(), plain, "mainland:main/0 calls a:f/1"),
        ("main() -> G = fun a:f/1, G(1).".to_owned(), plain, "a:f/1"),
        ("main() -> self() ! fun a:f/1.".to_owned(), plain, "mainland:main/0 names a:f/1"),
        ("main() -> [{x, #{y => fun a:f/1}}].".to_owned(), plain, "mainland:main/0 names a:f/1"),
        ("main() -> fun a:f/1.".to_owned(), plain, "mainland:main/0 names a:f/1"),
        ("main() -> apply(a, f, [1]).".to_owned(), plain, "a:f/1"),
        (run(&format!("{limits}, fun b:f/1, fun a:f/1")), plain, "mainland:main/0 names a:f/1"),
        ("main() -> ok.".to_owned(), "f(X) -> b:f(X).", "a:f/1 calls b:f/1 of the Island `b`"),
        ("main() -> ok.".to_owned(), "f(X) -> [fun b:f/1 | X].", "a:f/1 names b:f/1"),
        ("main() -> ok.".to_owned(), "-on_load(l/0).\nl() -> ok.\nf(X) -> X.", "-on_load"),
    ];
    std::thread::scope(|threads| {
        for (n, (mainland, a)) in accepted.iter().enumerate() {
            threads.spawn(move || {
                assert_eq!(refusal(&format!("scope-accepted-{n}"), mainland, a).unwrap(), "", "{mainland} {a}");
            });
        }
        for (n, (mainland, a, message)) in refused.iter().enumerate() {
            threads.spawn(move || {
                let said = refusal(&format!("scope-refused-{n}"), mainland, a).unwrap();
                assert!(said.contains("[islands]") && said.contains(message), "{mainland} {a}: {said:?}");
            });
        }
    });
}

#[test]
fn an_island_is_named_with_modules_of_the_program() {
    let entry = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/e2e_fixtures/entry_stubs.beam");
    let dir = TempDir::new("scope-args");
    for (island, message) in [
        (&["entry_stubs"][..], "NAME=MODULE"),
        (&["=entry_stubs"], "NAME=MODULE"),
        (&["a="], "no modules"),
        (&["a=no_such_*"], "no input is a module `no_such_*`"),
        (&["a=entry_stubs", "b=entry_*"], "module entry_stubs is of two Islands"),
        (&["a=entry_stubs"], "the program's entry"),
    ] {
        let mut args = vec!["--entry", "entry_stubs:main"];
        args.extend(island.iter().flat_map(|spec| ["--island", spec]));
        let out = beamc(&args, &dir.path().join("exe"), std::slice::from_ref(&entry));
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && said.contains(message), "{island:?}: {said}");
    }
}
