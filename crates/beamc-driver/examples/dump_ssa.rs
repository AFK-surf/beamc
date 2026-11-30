//! Debug helper: print the lifted CoreSSA of `.beam` files.
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::ssa::lift_program;

fn main() {
    let mods = std::env::args()
        .skip(1)
        .map(|p| decode_module(&std::fs::read(&p).expect("read")).expect("decode"))
        .collect();
    let prog = lift_program(&BeamProgram { modules: mods }).expect("lift");
    for f in &prog.functions {
        println!(
            "== {}:{}/{} ({:?})",
            prog.atom_table[f.mod_atom as usize],
            prog.atom_table[f.fun_atom as usize],
            f.arity,
            f.id
        );
        for b in &f.blocks {
            println!("  {:?} {:?}", b.id, b.params);
            for i in &b.instrs {
                println!("    {i:?}");
            }
            println!("    -> {:?}", b.term);
        }
    }
}
