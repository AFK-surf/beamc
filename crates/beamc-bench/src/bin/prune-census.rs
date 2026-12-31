//! `prune-census`: the census (`beamc_bench::headline`) restricted to what the production
//! tree-shake keeps for one entry, function by function.
//!
//! usage: prune-census [--entry mod:fun/arity] [--keep-boot file.boot]... [--keep-module m]...
//!                     [--why out.tsv] [--static-only] <file.beam>...
//!   --why: per module, the edge kind and source function that first queued it (TSV);
//!   --static-only: follow only statically resolved edges (a hypothetical, unsound closure).
//!   runs `tree_shake_beams_with_decoded` exactly as `beamc --emit exe --tree-shake` configures it
//!   (runtime hooks included, function-level masks), then the census over the kept modules as one
//!   program, and prints one JSON object: kept modules / functions and, over the kept functions
//!   only, each census stage's accept count and the most frequent rejection classes.
//!   With `FNS=path`, writes the kept functions' census rows (the `headline` bin's TSV layout).
//!
//! A measurement tool: the certified build does not prune functions (`main.rs`, `--certified`
//! sets `prune_functions = false`); this shows how small the closure an entry really needs is.

use beamc_bench::headline::{census, Verdict};
use beamc_core::beam::{decode_module, opcodes::OP_FUNC_INFO, BeamArg};
use beamc_core::Target;
use beamc_driver::treeshake::{tree_shake_beams_diagnostic, TreeShakeConfig, TreeShakeDiagnostics};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;

fn fail(msg: String) -> ! {
    eprintln!("prune-census: {msg}");
    std::process::exit(1);
}

fn main() {
    let mut entry: Vec<(String, String, u32)> = Vec::new();
    let mut boots: Vec<Vec<u8>> = Vec::new();
    let mut keep: Vec<String> = Vec::new();
    let mut files: Vec<String> = Vec::new();
    let mut diag = TreeShakeDiagnostics::default();
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut val = || args.next().unwrap_or_else(|| fail(format!("{a} needs a value")));
        match a.as_str() {
            "--entry" => {
                let v = val();
                let (m, rest) = v.split_once(':').unwrap_or_else(|| fail(format!("bad --entry {v}")));
                let (f, ar) = rest.split_once('/').unwrap_or_else(|| fail(format!("bad --entry {v}")));
                entry.push((m.into(), f.into(), ar.parse().unwrap_or_else(|_| fail(format!("bad arity {v}")))));
            }
            "--keep-boot" => {
                let p = val();
                boots.push(std::fs::read(&p).unwrap_or_else(|e| fail(format!("read {p}: {e}"))));
            }
            "--keep-module" => keep.push(val()),
            "--why" => diag.why_path = Some(val().into()),
            "--static-only" => diag.static_only = true,
            _ => files.push(a),
        }
    }
    let raw: Vec<Vec<u8>> = files
        .iter()
        .map(|p| std::fs::read(p).unwrap_or_else(|e| fail(format!("read {p}: {e}"))))
        .collect();
    let slices: Vec<&[u8]> = raw.iter().map(|r| r.as_slice()).collect();
    let (rep, _) = tree_shake_beams_diagnostic(
        &slices,
        &TreeShakeConfig {
            roots: Vec::new(),
            keep_apps: Vec::new(),
            entry_mfas: entry.clone(),
            keep_patterns: keep,
            boot_etf: boots,
            include_runtime_hooks: true,
        },
        &diag,
    )
    .unwrap_or_else(|e| fail(format!("tree-shake [{}]: {}", e.stage, e.message)));

    // The kept functions by name, from each kept module's func_info in code order (the order of
    // the masks, `prune_beam_module_functions`).
    let mut kept_names: HashSet<String> = HashSet::new();
    let mut kept_raw: Vec<&[u8]> = Vec::new();
    let mut partial_modules = 0usize;
    for (k, &idx) in rep.kept_indices.iter().enumerate() {
        kept_raw.push(slices[idx]);
        let m = decode_module(slices[idx]).unwrap_or_else(|e| fail(format!("decode {}: {}", files[idx], e.message)));
        let mask = &rep.kept_funcs[k];
        partial_modules += mask.is_some() as usize;
        let mut fi = 0usize;
        for ins in &m.code {
            if ins.opcode != OP_FUNC_INFO {
                continue;
            }
            let kept = mask.as_ref().is_none_or(|mk| mk.get(fi).copied().unwrap_or(true));
            fi += 1;
            let ar = match ins.args.get(2) {
                Some(BeamArg::Unsigned(v)) => Some(*v as i64),
                Some(BeamArg::LiteralInt(v)) => Some(*v),
                _ => None,
            };
            if let ([BeamArg::Atom(ma), BeamArg::Atom(fa), _], Some(ar)) = (ins.args.as_slice(), ar) {
                if kept {
                    let at = |i: u32| m.atoms.get(i as usize).cloned().unwrap_or_default();
                    kept_names.insert(format!("{}:{}/{}", at(*ma), at(*fa), ar));
                }
            } else {
                fail(format!("{}: func_info without module/function/arity", m.name));
            }
        }
    }

    let target = Target::LinuxX86_64;
    let c = census(&kept_raw, target, |beam, ssa| beamc_oracle::analyze_program_for(beam, ssa, target))
        .unwrap_or_else(|e| fail(format!("front end rejects the kept program ({}): {}", e.stage, e.message)));
    let rows: Vec<usize> = (0..c.names.len()).filter(|&i| kept_names.contains(&c.names[i])).collect();
    let unmatched = kept_names.len() - rows.len();
    let no_mi: Vec<usize> = rows.iter().copied().filter(|&i| !c.module_info[i]).collect();

    let mut j = String::new();
    let _ = write!(
        j,
        "{{\"entry\":{:?},\"modules_input\":{},\"modules_kept\":{},\"modules_partial\":{},\
\"functions_in_kept_modules\":{},\"functions_kept_by_treeshake\":{},\"census_functions_in_kept_modules\":{},\
\"kept_rows\":{},\"kept_rows_without_module_info\":{},\"kept_names_without_census_row\":{},\"stages\":[",
        entry.iter().map(|(m, f, a)| format!("{m}:{f}/{a}")).collect::<Vec<_>>(),
        files.len(),
        rep.kept_modules,
        partial_modules,
        rep.total_functions,
        rep.kept_functions,
        c.names.len(),
        rows.len(),
        no_mi.len(),
        unmatched
    );
    let mut all_ok = vec![true; c.names.len()];
    for (si, st) in c.stages.iter().enumerate() {
        let mut acc = 0usize;
        let mut rej: BTreeMap<&str, usize> = BTreeMap::new();
        for &i in &no_mi {
            match &st.verdicts[i] {
                Verdict::Accept => acc += 1,
                Verdict::Reject(r) => {
                    all_ok[i] = false;
                    *rej.entry(r.as_str()).or_default() += 1;
                }
            }
        }
        let mut top: Vec<(&str, usize)> = rej.into_iter().collect();
        top.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        top.truncate(8);
        let _ = write!(
            j,
            "{}{{\"stage\":\"{}\",\"checked\":{},\"accepted\":{},\"top_rejections\":[{}]}}",
            if si > 0 { "," } else { "" },
            st.name,
            st.name != "lift",
            acc,
            top.iter()
                .map(|(k, v)| format!("[{:?},{}]", k, v))
                .collect::<Vec<_>>()
                .join(",")
        );
    }
    let every = no_mi.iter().filter(|&&i| all_ok[i]).count();
    let mut cls: BTreeMap<&str, usize> = BTreeMap::new();
    for &i in &no_mi {
        for k in &c.classes[i] {
            *cls.entry(k.as_str()).or_default() += 1;
        }
    }
    let mut topc: Vec<(&str, usize)> = cls.into_iter().collect();
    topc.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
    topc.truncate(12);
    let _ = write!(
        j,
        "],\"accepted_by_every_stage\":{},\"top_classes\":[{}]}}",
        every,
        topc.iter().map(|(k, v)| format!("[{:?},{}]", k, v)).collect::<Vec<_>>().join(",")
    );
    if let Ok(p) = std::env::var("FNS") {
        let mut o = String::new();
        for &i in &rows {
            let _ = write!(o, "{}\t{}\t{}\t{}", c.names[i], i, c.modules[i], c.module_info[i] as u8);
            for st in &c.stages {
                match &st.verdicts[i] {
                    Verdict::Accept => o.push_str("\taccept"),
                    Verdict::Reject(r) => {
                        let _ = write!(o, "\treject:{}", r.replace('\t', " "));
                    }
                }
            }
            let cl = c.classes[i].join(";").replace('\t', " ");
            let _ = writeln!(o, "\t{}", if cl.is_empty() { "-" } else { &cl });
        }
        std::fs::write(&p, o).unwrap_or_else(|e| fail(format!("write {p}: {e}")));
    }
    println!("{j}");
}
