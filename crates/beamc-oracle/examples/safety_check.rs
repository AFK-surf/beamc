//! Which functions the memory-safety check refuses.
//!
//! `cargo run --release -p beamc-oracle --example safety_check -- [--each] <file or directory>...`
//!
//! Every `.beam` file named or below a directory is part of one program, or with `--each` a
//! program of its own. Prints a line for every function refused, and a summary.
use beamc_core::safety::{self, bifs::Bifs};
use beamc_oracle::safety::text;
use beamc_core::{beam, ssa};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

#[derive(Default)]
struct Sums {
    modules: usize,
    functions: usize,
    never_called: usize,
    refused: usize,
    solve: Duration,
    check: Duration,
}

fn main() {
    let mut each = false;
    let mut files = Vec::new();
    for a in std::env::args().skip(1) {
        if a == "--each" {
            each = true;
        } else {
            walk(Path::new(&a), &mut files);
        }
    }
    files.sort();
    let mut sums = Sums::default();
    let mut modules = Vec::new();
    for path in &files {
        match beam::decode_module(&std::fs::read(path).expect("read")) {
            Ok(mut m) => {
                let _ = beam::take_reflection_chunks(&mut m);
                sums.modules += 1;
                modules.push(m);
            }
            Err(e) => println!("DECODE {} {}", path.display(), e.message),
        }
        if each {
            one(std::mem::take(&mut modules), &mut sums);
        }
    }
    if !each {
        one(modules, &mut sums);
    }
    println!(
        "{} modules, {} functions ({} never called), {} refused, solve {:?}, check {:?}",
        sums.modules, sums.functions, sums.never_called, sums.refused, sums.solve, sums.check
    );
}

fn one(modules: Vec<beam::BeamModule>, sums: &mut Sums) {
    let program = match ssa::lift_program(&beam::BeamProgram { modules }) {
        Ok(p) => p,
        Err(e) => return println!("LIFT {}", e.message),
    };
    let t = Instant::now();
    let bifs = Bifs::new(&program);
    let root = safety::roots(&program);
    let found = beamc_oracle::safety::solve(&program, &bifs, &root);
    sums.solve += t.elapsed();
    let t = Instant::now();
    let mut types = found.types.clone();
    let n = program.functions.len();
    sums.functions += n;
    sums.never_called += found.claims.iter().filter(|c| c.general.is_none()).count();
    let mut at = 0;
    let show = std::env::var("SHOW").unwrap_or_default();
    for (f, c) in program.functions.iter().zip(&found.claims) {
        let name = |a: u32| &program.atom_table[a as usize];
        if format!("{}:{}/{}", name(f.mod_atom), name(f.fun_atom), f.arity) != show {
            continue;
        }
        for c in c.general.iter().chain(&c.open) {
        for p in &c.params {
            println!("param {}", text(&found.types, *p, &program.atom_table));
        }
        for (v, ty) in &c.loops {
            println!("loop {v}: {}", text(&found.types, *ty, &program.atom_table));
        }
        for a in &c.answers {
            let of: Vec<_> = a.params.iter().map(|p| text(&found.types, *p, &program.atom_table)).collect();
            println!("ret {} OF {}", text(&found.types, a.ret, &program.atom_table), of.join(", "));
        }
        }
        for b in &f.blocks {
            println!("{:?} {:?}", b.id, b.params);
            for i in &b.instrs {
                println!("  {}", named(&program, format!("{i:?}")));
            }
            println!("  {}", named(&program, format!("{:?}", b.term)));
        }
    }
    while let Err(e) = safety::check(&program, &bifs, &root, &found.claims, &mut types, at, n) {
        println!("REFUSED {} GOT {}", named(&program, e.message), text(&types, e.ty, &program.atom_table));
        sums.refused += 1;
        at = e.function + 1;
    }
    sums.check += t.elapsed();
}

/// `s` with the functions' and atoms' names.
fn named(p: &ssa::SsaProgram, mut s: String) -> String {
    for (what, name) in [
        ("FuncId(", (|p, n| {
            let f = &p.functions[n];
            format!("{}/{}", p.atom_table[f.fun_atom as usize], f.arity)
        }) as fn(&ssa::SsaProgram, usize) -> String),
        ("_atom: ", |p, n| p.atom_table[n].clone()),
        ("atom_id: ", |p, n| p.atom_table[n].clone()),
    ] {
        let mut from = 0;
        while let Some(at) = s[from..].find(what) {
            let start = from + at + what.len();
            let len = s[start..].bytes().take_while(u8::is_ascii_digit).count();
            let name = name(p, s[start..start + len].parse().expect("a number"));
            s.replace_range(start..start + len, &name);
            from = start + name.len();
        }
    }
    s
}

fn walk(p: &Path, out: &mut Vec<PathBuf>) {
    if p.is_dir() {
        for e in std::fs::read_dir(p).expect("readable directory").flatten() {
            walk(&e.path(), out);
        }
    } else if p.extension().is_some_and(|x| x == "beam") {
        out.push(p.to_path_buf());
    }
}
