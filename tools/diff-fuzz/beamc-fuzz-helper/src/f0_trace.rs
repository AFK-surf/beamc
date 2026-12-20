//! `f0-trace <path>`: the parts of a certified-build run (`compile_program_certified`, x86-64,
//! default witness) that are not extracted, for `proofs/scripts/f0-rundata.sh`:
//! * `EXTRA <ids>`: `reflected_fun_ids_for_low` of the lowered program (`extra_external`);
//! * the `CompiledProgram` the production ends' `finish` returns: `TEXT`, `FUNC`, `STACKMAP`,
//!   `PCLN`, `RELOC`, `ATOMS` lines;
//! * for x86-64 and AArch64, the encoder's grouping of each selected function's Mach ops
//!   (`encode_program_witness_plain`, the certified build's encoder; not extracted): `STEP <target> <function> <first> <count> <kind>
//!   <out> <phase> <aux> <off>`, and each function's `text_offset`: `FUNCOFF <target> <offsets>`.
//!   On x86-64 this re-encoding is asserted to give the text and offsets of the certified build
//!   (the only target it accepts); on AArch64 the lines are that encoder's own;
//! * for x86-64 and AArch64, the `beamc_xret` symbol of that text (`mach::SYM_XRET`, the
//!   symbol `verify_encoded` checks against the x-return stub, `encode/verify/meta.rs`):
//!   `XRET <target> <offset> <size>`.
//! * on x86-64, the reduction sites `verify_encoded_sites` finds in that text:
//!   `REDS x86 <address:cost,...>`.

use beamc_core::beam::{self, BeamProgram};
use beamc_core::witness::ProgramWitness;
use beamc_core::{encode, lower_rt, mach, module_reflection, opt, ssa, Target};
use std::fs;

fn join<T: ToString>(xs: impl IntoIterator<Item = T>) -> String {
    xs.into_iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",")
}

pub fn f0_trace(path: &str) {
    let bytes = fs::read(path).expect("read");
    let target = Target::LinuxX86_64;
    let witness = ProgramWitness::default();
    let mut module = beam::decode_module(&bytes).expect("decode");
    let (attributes, compile) = beam::take_reflection_chunks(&mut module);
    let reflection = vec![module_reflection::ModuleReflection::from_parts(
        &module, attributes, compile, &bytes,
    )];
    let core = ssa::lift_program(&BeamProgram {
        modules: vec![module],
    })
    .expect("lift");
    opt::wf::check_program(&core).expect("wf");
    let low = lower_rt::lower_program(&core, target).expect("lower");
    // `extra_external` as `ProductionEnds::extra_external` computes it inside
    // `compile_program_certified` (crates/beamc-core/src/lib.rs). The ends are crate-private, so
    // this replays the certified pipeline up to `lower_rt`; it has to follow
    // `compile_program_with` (no optimizer in the certified build) if that changes.
    let extra = module_reflection::reflected_fun_ids_for_low(&low, &reflection);
    println!("EXTRA {}", join(extra.iter().map(|f| f.0)));
    let out = beamc_core::compile_program_certified(&[&bytes], target, &witness).expect("compile").program;
    println!("TEXT {}", join(out.text.iter()));
    for f in &out.funcs {
        println!(
            "FUNC {} {} {} {} {} {}",
            f.mod_atom, f.fun_atom, f.arity, f.text_offset, f.text_len, f.xentry
        );
    }
    for s in &out.stack_maps {
        println!("STACKMAP {s:?}");
    }
    for p in &out.pcln {
        println!("PCLN {p:?}");
    }
    for r in &out.relocs {
        println!("RELOC {r:?}");
    }
    println!(
        "ATOMS {}",
        join(out.atom_table.iter().map(|a| format!("{a:?}")))
    );
    for (name, t) in [("x86", Target::LinuxX86_64), ("a64", Target::LinuxAArch64)] {
        let selected = mach::select_and_validate_mode(&low, t, &witness.regalloc, &extra, true)
            .expect("select");
        let (encoded, w) = encode::encode_program_witness_plain(&selected, t).expect("encode");
        // The certified build accepts only linux-x86_64 (`compile_program_certified`): on x86-64
        // this re-encoding is asserted to be the certified build's own (the run above, `TEXT`,
        // `FUNC`): same text and function offsets. AArch64 has no certified build; its lines are
        // the certified build's encoder (`encode_program_witness_plain`) on the same selection.
        if t == target {
            assert_eq!(encoded.text, out.text, "re-encoding differs from the certified build ({name})");
            assert!(
                encoded
                    .funcs
                    .iter()
                    .map(|f| f.text_offset)
                    .eq(out.funcs.iter().map(|f| f.text_offset)),
                "re-encoded function offsets differ from the certified build ({name})"
            );
        }
        if t == target {
            // The reduction sites the encode validator's walk finds in the certified text (what
            // `Image.redsSites` of the image reads, `Top/ImageOf.lean`): `REDS <addr:cost,...>`.
            // The certified build's own sites (`finish_checked` records the walk's).
            let sites = &out.reds_sites;
            println!(
                "REDS {name} {}",
                join(sites.iter().map(|(a, c)| format!("{a}:{c}")))
            );
        }
        for (i, steps) in w.steps.iter().enumerate() {
            for st in steps {
                println!(
                    "STEP {name} {i} {} {} {} {} {} {} {}",
                    st.first, st.count, st.kind, st.out, st.phase, st.aux, st.off
                );
            }
        }
        println!(
            "FUNCOFF {name} {}",
            join(encoded.funcs.iter().map(|f| f.text_offset))
        );
        let symbols = if t == target { &out.symbols } else { &encoded.symbols };
        let xret: Vec<_> = symbols
            .iter()
            .filter(|s| s.name == mach::SYM_XRET && s.section == encode::SymSection::Text)
            .collect();
        assert_eq!(xret.len(), 1, "one {} text symbol ({name})", mach::SYM_XRET);
        println!("XRET {name} {} {}", xret[0].offset, xret[0].size);
    }
}
