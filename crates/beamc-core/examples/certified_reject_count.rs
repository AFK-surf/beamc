//! Count what the certified build's lowering rejects (`proofs/scoreboard/SCOPE_REJECT.jsonl`).
//!
//! `cargo run --release -p beamc-core --example certified_reject_count -- <otp>/lib/erlang/lib`
//!
//! Every `ebin/*.beam` below the directory is compiled as its own program on the certified
//! build's input (decode, take the reflection chunks, lift, `wf` check; no optimizer) and lowered
//! with `lower_function_with_atom_mode(.., CERTIFIED_BUILD)`. It prints one `WIDE <app> <module>
//! <functions>` line per module with a function stage 101 rejects, and a `SUMMARY` line that also
//! counts the functions the certified re-check (`wf::check_function`, `verify_code`) rejects in
//! the modules that lower.
use beamc_core::{beam, build_mode, lower_rt, opt, ssa};
use std::path::{Path, PathBuf};

fn main() {
    let root = std::env::args()
        .nth(1)
        .expect("usage: certified_reject_count <otp lib dir>");
    let mut files = Vec::new();
    walk(Path::new(&root), &mut files);
    files.sort();
    let (mut modules, mut functions, mut wide_modules, mut wide_functions) = (0, 0, 0, 0);
    let (mut other, mut rechecked) = (0, 0);
    for path in &files {
        let Ok(mut module) = beam::decode_module(&std::fs::read(path).expect("read")) else {
            continue;
        };
        let _ = beam::take_reflection_chunks(&mut module);
        modules += 1;
        let name = path.file_stem().unwrap().to_string_lossy().into_owned();
        let app = path
            .parent()
            .and_then(Path::parent)
            .and_then(Path::file_name);
        let app = app
            .map(|a| a.to_string_lossy().into_owned())
            .unwrap_or_default();
        let core = match ssa::lift_program(&beam::BeamProgram {
            modules: vec![module],
        }) {
            Ok(core) => core,
            Err(e) => {
                println!("LIFT {app} {name} {}", e.message);
                continue;
            }
        };
        if let Err(e) = opt::wf::check_program(&core) {
            println!("WF {app} {name} {}", e.message);
            continue;
        }
        let all = lower_rt::program_all_atom_id(&core);
        let (mut lowered, mut wide) = (Vec::new(), 0);
        for f in &core.functions {
            functions += 1;
            match lower_rt::lower_function_with_atom_mode(f, all, build_mode::CERTIFIED_BUILD) {
                Ok(low) => lowered.push(low.ssa),
                // `CompileError` has no stage number field: this matches the message of
                // `lower_function_with_atom_mode` ("certified build: wide operations are not lowered (stage 101)").
                Err(e) if e.message.contains("stage 101") => wide += 1,
                Err(e) => {
                    other += 1;
                    println!("LOWER {app} {name} {}", e.message);
                }
            }
        }
        if wide > 0 {
            wide_modules += 1;
            wide_functions += wide;
            println!("WIDE {app} {name} {wide}");
        }
        if lowered.len() != core.functions.len() {
            continue;
        }
        let program = ssa::SsaProgram {
            functions: lowered,
            ..core
        };
        for k in 0..program.functions.len() {
            if opt::wf::check_function(&program, k).is_err()
                || ssa::verify::verify_code(&program.functions[k]) != ssa::verify::VERIFY_OK
            {
                rechecked += 1;
            }
        }
    }
    println!(
        "SUMMARY modules={modules} functions={functions} wide_modules={wide_modules} \
         wide_functions={wide_functions} other_lowering_errors={other} recheck_rejected={rechecked}"
    );
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("read_dir").flatten() {
        let path = entry.path();
        if path.is_dir() {
            walk(&path, out);
        } else if path.extension().is_some_and(|e| e == "beam")
            && path.parent().is_some_and(|p| p.ends_with("ebin"))
        {
            out.push(path);
        }
    }
}
