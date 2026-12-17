//! `cert-term-cover`: the non-vacuity witness of `CERT-TERM-COVER` on terminator rows only (lead 12-17 03:11).
//!
//! usage: cert-term-cover <file.beam>...
//!
//! Runs the certified selection gate (`linear_check_cert` + `check_func_cert`, as
//! `linear_check_certified`) on every function of the program, on the certified build's lowering
//! and selection (`headline::selected_program`, as `b2-census`). For every function the gate
//! accepts, every terminator row (`blockPc + instrs.len()`) of its certificate is read: its
//! `op_at` must be a Mach op (`!= NONE`), which is what the Lean theorems
//! `checkFunc_cover` / `Checked.certCover` state (proved from `check_row`'s why 42).
//!
//! Output: one TSV row per terminator row of an accepted function whose terminator is a
//! `TailCallBif` (`function`, `block`, `row`, `op_at`, `callee`), then `#`-lines with the counts.
//! Exits non-zero when an accepted function has a terminator row with `op_at = NONE` (the
//! checker would have to be wrong) or when no accepted function ends in a `TailCallBif` (the
//! witness would be empty).

use beamc_bench::headline::selected_program;
use beamc_core::mach_verify::cert::{check_func_cert, FuncCert, NONE};
use beamc_core::mach_verify::linear::{linear_check_cert, LinearVerdict};
use beamc_core::ssa::SsaTerm;
use beamc_core::Target;

fn fail(msg: String) -> ! {
    eprintln!("cert-term-cover: {msg}");
    std::process::exit(1);
}

fn main() {
    let files: Vec<String> = std::env::args().skip(1).collect();
    if files.is_empty() {
        fail("usage: cert-term-cover <file.beam>...".into());
    }
    let raw: Vec<Vec<u8>> =
        files.iter().map(|p| std::fs::read(p).unwrap_or_else(|e| fail(format!("read {p}: {e}")))).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|r| r.as_slice()).collect();
    let target = Target::LinuxX86_64;
    let s = selected_program(&slices, target, |beam, ssa| beamc_oracle::analyze_program_for(beam, ssa, target))
        .unwrap_or_else(|e| fail(format!("front end ({}): {}", e.stage, e.message)));
    let at = &s.low.atom_table;
    let (mut accepted, mut term_rows, mut none_rows, mut tcb_fns, mut tcb_rows) = (0usize, 0usize, 0usize, 0usize, 0usize);
    println!("function\tblock\trow\top_at\tcallee");
    for i in 0..s.low.functions.len() {
        let f = &s.low.functions[i].ssa;
        let mf = &s.mach.functions[i];
        let mut cert: Option<FuncCert> = None;
        let ok = matches!(linear_check_cert(&s.low, i, target, mf, &s.match_ctx, &mut cert), LinearVerdict::Accepted(_))
            && cert.as_ref().is_some_and(|c| check_func_cert(&s.low, i, target, mf, c).is_ok());
        if !ok {
            continue;
        }
        accepted += 1;
        let c = cert.as_ref().unwrap();
        let name = format!("{}:{}/{}", at[f.mod_atom as usize], at[f.fun_atom as usize], f.arity);
        let mut row = 0usize;
        let mut has_tcb = false;
        for (b, blk) in f.blocks.iter().enumerate() {
            let tr = row + blk.instrs.len();
            row = tr + 1;
            term_rows += 1;
            let op_at = c.rows.get(tr).map(|r| r.op_at).unwrap_or(NONE);
            if op_at == NONE {
                none_rows += 1;
                eprintln!("cert-term-cover: {name} block {b} row {tr}: op_at NONE in an accepted certificate");
            }
            if let SsaTerm::TailCallBif { mod_atom, fun_atom, args } = &blk.term {
                has_tcb = true;
                tcb_rows += 1;
                println!(
                    "{name}\t{b}\t{tr}\t{op_at}\t{}:{}/{}",
                    at[*mod_atom as usize],
                    at[*fun_atom as usize],
                    args.len()
                );
            }
        }
        if has_tcb {
            tcb_fns += 1;
        }
    }
    println!("#functions\t{}", s.low.functions.len());
    println!("#accepted\t{accepted}");
    println!("#terminator_rows_of_accepted\t{term_rows}");
    println!("#terminator_rows_op_at_none\t{none_rows}");
    println!("#accepted_with_tailcallbif\t{tcb_fns}");
    println!("#tailcallbif_rows\t{tcb_rows}");
    if none_rows != 0 {
        fail(format!("{none_rows} terminator rows of accepted functions have op_at NONE"));
    }
    if tcb_fns == 0 {
        fail("no accepted function ends in a TailCallBif: the witness is empty".into());
    }
}
