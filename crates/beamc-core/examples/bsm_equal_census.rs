//! Count the `=:=` commands of `bs_match` (182) whose value does not fit their width
//! (`proofs/scoreboard/SCOPE_REJECT.jsonl` row `BSM-EQUAL-WIDE`).
//!
//! `cargo run --release -p beamc-core --example bsm_equal_census -- <file.beam>...`
//!
//! Every `.beam` given is decoded (`beam::decode_module`); each `bs_match` command list is walked
//! with the widths `validate::match_command_width` reads, and every `=:=` command is counted, with
//! the ones `validate::equal_ok` refuses (width above 64, or a value at or above `2^width`). It
//! prints one `WIDE <module> <commands>` line per module with such a command and a `SUMMARY`
//! line.
use beamc_core::beam::{self, BeamArg};

fn atom<'a>(m: &'a beam::BeamModule, a: &BeamArg) -> Option<&'a str> {
    match a {
        BeamArg::Atom(i) => m.atoms.get(*i as usize).map(String::as_str),
        _ => None,
    }
}

fn main() {
    let (mut modules, mut with_bs_match, mut equal) = (0u64, 0u64, 0u64);
    let (mut wide, mut unparsed) = (0u64, 0u64);
    for path in std::env::args().skip(1) {
        let Ok(m) = beam::decode_module(&std::fs::read(&path).expect("read")) else {
            eprintln!("decode failed: {path}");
            continue;
        };
        modules += 1;
        let mut module_wide = 0u64;
        for ins in &m.code {
            if ins.opcode != 182 {
                continue;
            }
            with_bs_match += 1;
            let Some(BeamArg::List(c)) = ins.args.get(2) else {
                unparsed += 1;
                continue;
            };
            let mut k = 0;
            while k < c.len() {
                let w = match atom(&m, &c[k]) {
                    Some("ensure_at_least") => 3,
                    Some("ensure_exactly") | Some("skip") => 2,
                    Some("integer") | Some("binary") => 6,
                    Some("get_tail") | Some("=:=") => 4,
                    _ => 0,
                };
                if w == 0 || k + w > c.len() {
                    unparsed += 1;
                    break;
                }
                if atom(&m, &c[k]) == Some("=:=") {
                    equal += 1;
                    let fits = match (&c[k + 2], &c[k + 3]) {
                        (BeamArg::Unsigned(w), BeamArg::Unsigned(v)) => {
                            *w <= 64 && (*w == 64 || *v < (1u64 << *w))
                        }
                        _ => false,
                    };
                    if !fits {
                        wide += 1;
                        module_wide += 1;
                    }
                }
                k += w;
            }
        }
        if module_wide > 0 {
            println!("WIDE {} {module_wide}", m.name);
        }
    }
    println!(
        "SUMMARY modules {modules} bs_match {with_bs_match} equal {equal} wide {wide} unparsed {unparsed}"
    );
}
