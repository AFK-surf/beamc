//! Execution scopes and Islands from the source to the running program: `lib/beamc_scope` and
//! `beamc --island`.

mod common;

use common::{host_libbeamrt, otp29, TempDir};
use beamc_core::beam::{self, BeamProgram};
use beamc_core::opt::facts::{self, bifs::{Bifs, Row, ROWS}, fine, safe};
use beamc_core::ssa;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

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
        ("main() -> ok.".to_owned(), "f(X) -> beamc_scope:run(X, fun b:f/1, 1).", "a:f/1 names b:f/1"),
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

fn fixture(file: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/scope_fixtures").join(file)
}

fn modules(beams: &[PathBuf]) -> Vec<beam::BeamModule> {
    beams.iter().map(|file| beam::decode_module(&std::fs::read(file).unwrap()).unwrap()).collect()
}

struct Checked {
    refused: Vec<String>,
    /// What is declared of functions written in Erlang and not proved of this program.
    unproved: Vec<String>,
    /// Every function that `from` may come to run, as the check follows its calls.
    reached: Vec<String>,
}

/// The function a row is of.
fn declared(row: &Row) -> String {
    format!("{}:{}/{}", row.module, row.function, row.arity)
}

/// Checks a program as one with Islands is checked.
fn checked(beams: &[PathBuf], from: &str) -> Checked {
    let input = BeamProgram { modules: modules(beams) };
    let program = ssa::lift_program(&input).unwrap();
    let facts = facts::check(&program, &beamc_oracle::infer_values(&input, &program).1);
    let (bifs, roots) = (Bifs::new(&program), safe::roots(&program));
    let found = beamc_oracle::type_infer::fine::solve(&program, &bifs, &facts, &roots);
    let proof = safe::Proof::new(&program, &bifs, &facts, &roots, &found);
    let mut types = found.types.clone();
    let all = 0..program.functions.len();
    let refused = all.clone().filter_map(|f| proof.check(&mut types, f, f + 1).err()).map(|r| r.message).collect();
    let proved = |r: usize| proof.program().rows.get(bifs.functions[r] as usize) == Some(&(r as u32));
    let unproved = (0..ROWS.len()).filter(|&r| !ROWS[r].runtime && !proved(r)).map(|r| declared(&ROWS[r])).collect();

    let name = |f: usize| {
        let f = &program.functions[f];
        format!("{}:{}/{}", program.atom_table[f.mod_atom as usize], program.atom_table[f.fun_atom as usize], f.arity)
    };
    let mut todo: Vec<_> = all.filter(|&f| name(f) == from).collect();
    let mut reached = vec![false; program.functions.len()];
    while let Some(f) = todo.pop() {
        if std::mem::replace(&mut reached[f], true) {
            continue;
        }
        let shape = fine::Shape::new(&program.functions[f]);
        let claims = found.claims[f].general.as_ref().expect("what may run is checked");
        todo.extend(fine::check(&proof.program(), &mut types, &mut Vec::new(), f, &shape, claims).used.iter().map(|&g| g as usize));
    }
    Checked { refused, unproved, reached: (0..reached.len()).filter(|&f| reached[f]).map(name).collect() }
}

/// erlc leaves out tests because of what it takes functions of other modules to return. Where it
/// may, the check has to find the same in the code of those functions.
#[test]
fn what_erlc_assumes_of_otp_is_proved() {
    let dir = TempDir::new("scope-erlc-assumes");
    let Some(()) = erlc(dir.path(), &[fixture("erlc_assumes.erl")]) else { return };
    let own = beams_in(dir.path());
    let of_otp = checked(&[own.clone(), otp_beams()].concat(), "");
    assert!(of_otp.refused.is_empty(), "{}", of_otp.refused.join("\n"));
    assert!(of_otp.unproved.is_empty(), "{:?}", of_otp.unproved);

    // There is a case of every function erlc assumes something of, but it puts code of its own in
    // place of three; and nothing is declared of others.
    let calls: Vec<_> = modules(&own).iter().flat_map(|m| {
        let call = |i: &beam::ImportEntry| format!("{}:{}/{}", m.atoms[i.mod_atom as usize], m.atoms[i.fun_atom as usize], i.arity);
        m.imports.iter().map(call).collect::<Vec<_>>()
    }).collect();
    let assumed = std::fs::read_to_string(fixture("erlc_assumes.txt")).unwrap();
    let mut assumed: Vec<_> = assumed.lines().map(|line| line.split('(').next().unwrap()).collect();
    assumed.dedup();
    let missing: Vec<_> = assumed.iter().filter(|name| !calls.iter().any(|call| call == *name)).copied().collect();
    assert_eq!(missing, ["maps:get/3", "maps:new/0", "math:pi/0"]);
    let of_others: Vec<_> = ROWS.iter().filter(|row| !row.runtime).map(declared).filter(|name| !assumed.contains(&name.as_str())).collect();
    assert!(of_others.is_empty(), "{of_others:?}");
}

/// A line that is not in `erlc_assumes.txt` is an assumption `erlc_assumes.erl` may have no case of.
#[test]
fn erlc_assumes_what_it_did() {
    let Some(lib) = otp29::lib_dir() else { return };
    let escript = lib.parent().unwrap().join("bin/escript");
    let dir = TempDir::new("scope-erlc-assumed");
    let now = dir.path().join("assumed");
    let out = Command::new(escript).arg(fixture("erlc_assumes.escript")).arg(&now).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    let (says, said) = (std::fs::read_to_string(now).unwrap(), std::fs::read_to_string(fixture("erlc_assumes.txt")).unwrap());
    let other = |a: &str, b: &str| a.lines().filter(|x| !b.lines().any(|y| x == &y)).collect::<Vec<_>>().join("\n");
    assert!(says == said, "new:\n{}\ngone:\n{}", other(&says, &said), other(&said, &says));
}

/// What only runs for some text that is read when the program runs is checked too.
#[test]
fn what_text_makes_run_is_checked() {
    let dir = TempDir::new("scope-runtime-text");
    let Some(()) = erlc(dir.path(), &[fixture("scope_runtime_text.erl")]) else { return };
    let beams = [beams_in(dir.path()), otp_beams()].concat();
    let Checked { refused, reached, .. } = checked(&beams, "scope_runtime_text:main/0");
    assert!(refused.is_empty(), "{}", refused.join("\n"));
    let eval = ["expr/6", "eval_fun/2", "if_clauses/7", "receive_clauses/8", "eval_op/7"].map(|f| format!("erl_eval:{f}"));
    let pretty = [
        "pp_binary_bin/10", "pp_binary_bin_ind/10", "pp_field_bin/11", "pp_fields_tail_bin/12", "pp_map_bin/11",
        "pp_pair_bin/11", "pp_pairs_tail_bin/12", "pp_record_bin/12",
    ];
    for f in eval.into_iter().chain(pretty.map(|f| format!("io_lib_pretty:{f}"))) {
        assert!(reached.contains(&f), "{f}");
    }

    let exe = dir.path().join("runtime-text");
    let built = beamc(&["--entry", "scope_runtime_text:main"], &exe, &beams);
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let mut run = Command::new(exe).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let text = "F = fun(X) -> X + 1 end, Y = 21, {F(41), if true -> if_ok end, receive after 0 -> timeout end, Y + Y}.";
    writeln!(run.stdin.take().unwrap(), "{text}").unwrap();
    let ran = run.wait_with_output().unwrap();
    assert!(ran.status.success() && String::from_utf8_lossy(&ran.stdout).contains("scope_runtime_text_ok"), "{ran:?}");
}
