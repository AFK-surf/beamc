//! Count the `bs_match` (182) command lists that name a typed register
//! (`proofs/scoreboard/SCOPE_REJECT.jsonl` row `BSM-CMD-UNTYPED`).
//!
//! `cargo run --release -p beamc-core --example bsm_typed_census -- <file.beam>...`
//!
//! Every `.beam` given is decoded (`beam::decode_module`); for each function (a `func_info`) it
//! notes whether one of its `bs_match` instructions has a `TypedReg` anywhere in its command list,
//! which `ssa::program::registers_narrow` refuses. It prints one `TYPED <module> <functions>` line
//! per module with such a function and a `SUMMARY` line.
use beamc_core::beam::{self, BeamArg};

fn main() {
    let (mut modules, mut functions, mut with_bs_match, mut typed) = (0u64, 0u64, 0u64, 0u64);
    for path in std::env::args().skip(1) {
        let Ok(m) = beam::decode_module(&std::fs::read(&path).expect("read")) else {
            eprintln!("decode failed: {path}");
            continue;
        };
        modules += 1;
        let mut module_typed = 0u64;
        // (has a bs_match, has a typed register in a bs_match command list) of the current function
        let mut cur: Option<(bool, bool)> = None;
        let mut flush = |c: Option<(bool, bool)>, module_typed: &mut u64| {
            if let Some((b, t)) = c {
                functions += 1;
                with_bs_match += u64::from(b);
                typed += u64::from(t);
                *module_typed += u64::from(t);
            }
        };
        for ins in &m.code {
            if ins.opcode == 2 {
                flush(cur, &mut module_typed);
                cur = Some((false, false));
            }
            if ins.opcode == 182 {
                if let Some(c) = cur.as_mut() {
                    c.0 = true;
                    for a in &ins.args {
                        if let BeamArg::List(items) = a {
                            c.1 |= items.iter().any(|b| matches!(b, BeamArg::TypedReg { .. }));
                        }
                    }
                }
            }
        }
        flush(cur, &mut module_typed);
        if module_typed > 0 {
            println!("TYPED {} {module_typed}", m.name);
        }
    }
    println!("SUMMARY modules {modules} functions {functions} with_bs_match {with_bs_match} typed {typed}");
}
