//! `b2-census`: reading (b), the certified build over one program, function by function.
//!
//! usage: b2-census <file.beam>...
//!
//! Runs the certified build's checks on the program (as `compile_program_with` in
//! `CERTIFIED_BUILD` runs them) and attributes each to the module or function it fails in:
//!   module level:   `check_fragment` (per module), the `-on_load` refusal, and `check_narrow`'s
//!                   module checks (`ssa::narrow_report`: code length, `erlang` /
//!                   override exports, repeated atoms, `tables_narrow`, code outside functions,
//!                   the literal table's records and shapes);
//!   function level: `check_narrow`'s function checks (narrow instructions, fallthrough,
//!                   `range_ok`, registers, select keys / `is_tagged_tuple` arities / try labels,
//!                   refused calls / constants of the lifted function), the certified
//!                   `lower_rt` and its re-check, the certified selection gate
//!                   (`linear_check_certified`: `linear_check` + `check_func_cert`), and the
//!                   runtime symbols the function's own `.text` relocates against that are neither
//!                   the program's nor a modelled callee (its share of `CERT-RT-RELOCS`), in the
//!                   certified encoding (`encode_program_witness_plain`).
//! (b1) is `compile_program_certified`'s verdict on the whole program (`finish_certified`'s, its
//! encoding and validation tail, is listed too); (b2) counts the functions (no
//! `module_info`) with no refusal of their own and none of their module; `fn_only` counts those
//! with no refusal of their own. A whole-program refusal never zeroes the others: it is listed.
//!
//! Output: one TSV row per function, then `#`-lines: the counts, the module-level refusals, the
//! unmodelled runtime symbols by the number of functions that relocate against each, any
//! relocation outside every function or in `.data.rel.ro`, and (b1).
//! `#prim` breaks the functions relocating against `beamrt_prim_thunk` down by the `PrimOp`
//! kinds of their descriptor table.
//! Also per function: `saved_csr_mask` and the safepoint count of its selected code (`csr_sp`).
//!
//! `B2_CUT_SWITCH=1` (CUT-SWITCH, measurement only): the selection gate is Route B instead of
//! the strict linear checker: per function, the oracle's certificate (`cut_cert::cut_certs`;
//! `no-cert:<why>` when its search finds none), then core's own check on the segments it
//! produces (`certcheck_mach::check_function_cut`; `check_mach:<code>` when refused); (b1) is
//! `compile_program_certified_cut` with those certificates, which also runs the program-level
//! checks (`check_program_cut`: signatures, header, calls). `#cut` lines count the three classes.
//! `#cut_program` lines are those program-level checks on their own, each `ok` or what it refuses:
//! `sigs` and `header` their first refusal, `calls` (`cut_calls`, i.e. `segprod::calls_checked`) every function it refuses. (b1)
//! stops at the first refusal of all, so it hides them. They are listed, never counted in (b2);
//! `calls` says how many of its functions (b2) counts.

use beamc_bench::headline::{selected_program, Verdict};
use beamc_core::certcheck_mach::cut_header;
use beamc_core::lower_rt::LowProgram;
use beamc_core::mach::{MachOp, PhysMachProgram};
use beamc_core::mach_verify::segprod::{calls_checked, mach_nothrow};
use beamc_core::opt_verify::VALID;
use beamc_core::beam::{check_fragment, decode_module, opcodes::OP_FUNC_INFO, take_reflection_chunks, BeamArg, BeamProgram};
use beamc_core::mach_verify::linear::{linear_check_certified, LinearVerdict};
use beamc_core::ssa::{
    narrow_report, NARROW_FN_BIF, NARROW_FN_FALLTHROUGH, NARROW_FN_INSTR, NARROW_FN_LITERAL, NARROW_FN_RANGE, NARROW_FN_REGS, NARROW_MOD_ATOMS,
    NARROW_MOD_CODE, NARROW_MOD_CODE_LEN, NARROW_MOD_LITERALS, NARROW_MOD_NAME, NARROW_MOD_SCAN, NARROW_MOD_TABLES,
};
use beamc_core::Target;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

/// The modelled runtime callees by symbol: the admitted rows of
/// `mach_verify::linear::table::RT_ENTRIES` (Yield, GcAlloc, Raise, CallBifDirect, ApplyMfaPacked, GrowStack, MakeFun, ApplyFun, ApplyMfa, BifCmp, BifAdd, BifSub, BifMul, Send, Prim; the table and
/// `NativeThunk` are crate-private). `main` checks each is a native thunk's symbol
/// (`native_thunk_symbol`), so a rename fails here, not silently; a row admitted there and not
/// listed here is counted as unmodelled (conservative).
/// `Prim` (`beamrt_prim_thunk`) is admitted as a runtime symbol (`encode::verify::certified_rt_symbol`
/// lets it through); per-`PrimOp` admission is enforced by `selection` (`linear_check` / `certcheck_mach`).
const MODELED: [&str; 15] =
    ["beamrt_yield_thunk", "beamrt_gc_alloc_thunk", "beamrt_raise_thunk", "beamrt_call_bif_direct", "beamrt_apply_mfa_packed_thunk", "beamrt_grow_stack_thunk", "beamrt_make_fun_thunk", "beamrt_apply_fun_thunk", "beamrt_apply_mfa_thunk", "beamrt_bif_cmp_thunk", "beamrt_bif_add_thunk", "beamrt_bif_sub_thunk", "beamrt_bif_mul_thunk", "beamrt_send_thunk", "beamrt_prim_thunk"];

/// The generic primitive dispatch (`RtSym::Prim`: `sel_prim_staged`, `CallRt Prim(ctx,
/// PrimDesc, nargs)`), broken down by the `PrimOp`s of the function's descriptor table.
const PRIM: &str = "beamrt_prim_thunk";

/// The variant name of a `PrimOp` (its `Debug` form up to the first field).
fn prim_kind(op: &beamc_core::ssa::PrimOp) -> String {
    let d = format!("{op:?}");
    d.split([' ', '(', '{']).next().unwrap_or("").to_string()
}

/// Functions of module `m` in the census (module_info excluded).
fn fn_count_of(s: &beamc_bench::headline::Selected, m: &str) -> usize {
    s.low.functions.iter().filter(|f| {
        let f = &f.ssa;
        s.low.atom_table[f.mod_atom as usize] == m && s.low.atom_table[f.fun_atom as usize] != "module_info"
    }).count()
}

fn fail(msg: String) -> ! {
    eprintln!("b2-census: {msg}");
    std::process::exit(1);
}

/// Every function `check_program_cut`'s last check (`calls_checked`) refuses, not only the first: a refused function is put aside (its code
/// replaced by code with no call that keeps whether it can raise, which is all the check reads of
/// it elsewhere) and the check runs again. `None`: it refuses the program as a whole.
fn cut_calls_refused(low: &LowProgram, target: Target, mach: &PhysMachProgram) -> Option<Vec<usize>> {
    let nothrow = mach_nothrow(mach);
    let mut rest = mach.clone();
    let mut refused = Vec::new();
    loop {
        let i = calls_checked(low, &rest, target);
        if i == rest.functions.len() {
            return Some(refused);
        }
        if refused.last() == Some(&i) {
            return None;
        }
        rest.functions[i].ops = if nothrow[i] { Vec::new() } else { vec![MachOp::TailJmpInd { reg: 0 }] };
        refused.push(i);
    }
}

fn names_of(b: u8, names: &[(u8, &'static str)]) -> String {
    let v: Vec<&str> = names.iter().filter(|(m, _)| b & m != 0).map(|(_, n)| *n).collect();
    if v.is_empty() {
        "-".into()
    } else {
        v.join(";")
    }
}

const MOD_NAMES: [(u8, &str); 7] = [
    (NARROW_MOD_CODE_LEN, "narrow:code_too_long"),
    (NARROW_MOD_CODE, "narrow:code_outside_functions"),
    (NARROW_MOD_NAME, "narrow:override_export"),
    (NARROW_MOD_ATOMS, "narrow:repeated_atom"),
    (NARROW_MOD_TABLES, "narrow:tables"),
    (NARROW_MOD_SCAN, "narrow:function_scan"),
    (NARROW_MOD_LITERALS, "narrow:literal_table"),
];
/// Bit of the lifted function's refused call / constant (`NarrowReport::lifted`), above the
/// `NARROW_FN_*` bits.
const FN_REFUSED: u8 = 128;
const FN_NAMES: [(u8, &str); 7] = [
    (NARROW_FN_INSTR, "narrow:instr"),
    (NARROW_FN_FALLTHROUGH, "narrow:fallthrough"),
    (NARROW_FN_RANGE, "narrow:range"),
    (NARROW_FN_REGS, "narrow:registers"),
    (NARROW_FN_LITERAL, "narrow:literal_keys_or_try_labels"),
    (NARROW_FN_BIF, "narrow:bif_import"),
    (FN_REFUSED, "narrow:refused_call_or_constant"),
];

fn main() {
    let files: Vec<String> = std::env::args().skip(1).collect();
    if files.is_empty() {
        fail("usage: b2-census <file.beam>...".into());
    }
    let thunks: HashSet<&str> = (u32::MAX - 63..=u32::MAX)
        .filter_map(beamc_core::abi_names::native_thunk::native_thunk_symbol)
        .collect();
    for m in MODELED.iter().chain([PRIM].iter()) {
        if !thunks.contains(m) {
            fail(format!("{m} is not a native thunk symbol any more: update MODELED"));
        }
    }
    let raw: Vec<Vec<u8>> = files.iter().map(|p| std::fs::read(p).unwrap_or_else(|e| fail(format!("read {p}: {e}")))).collect();
    let slices: Vec<&[u8]> = raw.iter().map(|r| r.as_slice()).collect();
    let target = Target::LinuxX86_64;

    // Module level, and check_narrow's function checks (on the modules as the certified build
    // has them: reflection chunks taken).
    let mut modules = Vec::with_capacity(slices.len());
    for (k, r) in slices.iter().enumerate() {
        let mut m = decode_module(r).unwrap_or_else(|e| fail(format!("decode {}: {}", files[k], e.message)));
        let _ = take_reflection_chunks(&mut m);
        modules.push(m);
    }
    let mut mod_why: Vec<Vec<String>> = vec![Vec::new(); modules.len()];
    for (k, m) in modules.iter().enumerate() {
        if let Err(e) = check_fragment(std::slice::from_ref(m), true) {
            mod_why[k].push(format!("fragment:{}", e.message.replace('\t', " ")));
        }
        if m.on_load.is_some() {
            mod_why[k].push("on_load".into());
        }
    }
    let beam = BeamProgram { modules };
    let lifted = beamc_core::ssa::lift_program_mode(&beam, beamc_core::build_mode::CERTIFIED_BUILD).unwrap_or_else(|e| fail(format!("lift: {}", e.message)));
    let nr = narrow_report(&beam, &lifted);
    let clear = nr.module.iter().all(|b| *b == 0)
        && nr.functions.iter().all(|fs| fs.iter().all(|f| f.1 == 0))
        && nr.lifted.iter().all(|b| !*b)
        && !nr.pool;
    if clear != beamc_core::ssa::check_narrow(&beam, &lifted, true).is_ok() {
        fail(format!("narrow_report (clear: {clear}) disagrees with check_narrow: a check is missing from it"));
    }
    // The same, module by module (each lifted on its own), so that a check `narrow_report`
    // misses shows on any module it refuses, not only on a program `check_narrow` accepts.
    let mut agree = (0usize, 0usize);
    for m in &beam.modules {
        let one = BeamProgram { modules: vec![m.clone()] };
        if let Ok(l1) = beamc_core::ssa::lift_program_mode(&one, beamc_core::build_mode::CERTIFIED_BUILD) {
            let r = narrow_report(&one, &l1);
            let c = r.module[0] == 0
                && r.functions[0].iter().all(|f| f.1 == 0)
                && r.lifted.iter().all(|b| !*b)
                && !r.pool;
            if c != beamc_core::ssa::check_narrow(&one, &l1, true).is_ok() {
                fail(format!("narrow_report (clear: {c}) disagrees with check_narrow on module {}", m.name));
            }
            agree.0 += 1;
            agree.1 += c as usize;
        }
    }
    let mut fn_narrow: HashMap<String, u8> = HashMap::new();
    let mut mod_of: HashMap<String, usize> = HashMap::new();
    for (k, m) in beam.modules.iter().enumerate() {
        if nr.module[k] != 0 {
            mod_why[k].push(names_of(nr.module[k], &MOD_NAMES));
        }
        mod_of.insert(m.name.clone(), k);
        for &(info, b) in &nr.functions[k] {
            let ins = &m.code[info];
            debug_assert_eq!(ins.opcode, OP_FUNC_INFO);
            let ar = match ins.args.get(2) {
                Some(BeamArg::Unsigned(v)) => *v as i64,
                Some(BeamArg::LiteralInt(v)) => *v,
                _ => fail(format!("{}: func_info without arity", m.name)),
            };
            if let Some(BeamArg::Atom(fa)) = ins.args.get(1) {
                let f = m.atoms.get(*fa as usize).cloned().unwrap_or_default();
                *fn_narrow.entry(format!("{}:{}/{}", m.name, f, ar)).or_default() |= b;
            }
        }
    }
    for (i, &bad) in nr.lifted.iter().enumerate() {
        if bad {
            let f = &lifted.functions[i];
            let at = &lifted.atom_table;
            *fn_narrow.entry(format!("{}:{}/{}", at[f.mod_atom as usize], at[f.fun_atom as usize], f.arity)).or_default() |= FN_REFUSED;
        }
    }

    // lower_rt, selection, encoding: the certified build's.
    let s = selected_program(&slices, target, |beam, ssa| beamc_oracle::analyze_program_for(beam, ssa, target))
        .unwrap_or_else(|e| fail(format!("front end ({}): {}", e.stage, e.message)));
    let (out, _w) = beamc_core::encode::encode_program_witness_plain(&s.mach, target)
        .unwrap_or_else(|e| fail(format!("encode ({}): {}", e.stage, e.message)));
    if out.funcs.len() != s.mach.functions.len() || s.mach.functions.len() != s.low.functions.len() {
        fail("one compiled function per selected function per lowered function".into());
    }
    let defined: HashSet<&str> = out.symbols.iter().map(|d| d.name.as_str()).collect();
    let modeled = |n: &str| defined.contains(n) || MODELED.contains(&n);
    let mut ranges: Vec<(u32, u32, usize)> = out.funcs.iter().enumerate().map(|(k, f)| (f.text_offset, f.text_offset + f.text_len, k)).collect();
    ranges.sort();
    let mut relocs: Vec<BTreeSet<String>> = vec![BTreeSet::new(); out.funcs.len()];
    // Every native thunk the function's `.text` relocates against, modelled or not.
    let mut thunk_relocs: Vec<BTreeSet<String>> = vec![BTreeSet::new(); out.funcs.len()];
    for r in out.relocs.iter().filter(|r| thunks.contains(r.symbol.as_str())) {
        let i = ranges.partition_point(|x| x.0 <= r.offset);
        if i > 0 && r.offset < ranges[i - 1].1 {
            thunk_relocs[ranges[i - 1].2].insert(r.symbol.clone());
        }
    }
    let mut outside: BTreeMap<String, usize> = BTreeMap::new();
    for r in out.relocs.iter().filter(|r| !modeled(&r.symbol)) {
        let i = ranges.partition_point(|x| x.0 <= r.offset);
        if i > 0 && r.offset < ranges[i - 1].1 {
            relocs[ranges[i - 1].2].insert(r.symbol.clone());
        } else {
            *outside.entry(r.symbol.clone()).or_default() += 1;
        }
    }
    let mut relro: BTreeMap<String, usize> = BTreeMap::new();
    for r in out.relro_relocs.iter().filter(|r| !modeled(&r.symbol)) {
        *relro.entry(r.symbol.clone()).or_default() += 1;
    }

    // CUT-SWITCH: Route B's verdict per function (all of them, not the first refusal).
    let cut = std::env::var("B2_CUT_SWITCH").ok().as_deref() == Some("1");
    let (cut_certs, cut_why) = if cut { beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach) } else { (Vec::new(), Vec::new()) };
    let cut_sigs: Vec<(u32, u32)> = s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect();
    let mut cut_count: BTreeMap<String, usize> = BTreeMap::new();

    let mut o = String::new();
    let _ = writeln!(o, "name\tmodule_info\tmodule\tnarrow\tlower_rt\tselection\tunmodeled_relocs\tsaved_csr_mask\tsafepoints\tfn_ok\tb2\tthunks\tprims");
    let (mut total, mut n_fn, mut n_b2, mut n_csr) = (0usize, 0usize, 0usize, 0usize);
    let mut in_b2: HashSet<usize> = HashSet::new();
    let mut stage_ok = [0usize; 4];
    let mut by_sym: BTreeMap<String, usize> = BTreeMap::new();
    // PrimOp kind -> (functions relocating against PRIM with it, of which PRIM is their only
    // unmodelled relocation, of which PRIM is their only refusal at all, of which also the module is clean).
    let mut by_prim: BTreeMap<String, [usize; 4]> = BTreeMap::new();
    // Every refusal of every function, by module (`#module_all`, `#reason`): the stages are
    // measured independently, so a module stopped by its first refusal (its literal table, say)
    // still shows everything behind it. Reasons are classes: the narrow bits, the lower_rt and
    // selection verdict up to its first space, one per unmodelled relocation symbol.
    let mut all_by_mod: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    for i in 0..s.low.functions.len() {
        let f = &s.low.functions[i].ssa;
        let (mname, fun) = (&s.low.atom_table[f.mod_atom as usize], &s.low.atom_table[f.fun_atom as usize]);
        let name = format!("{}:{}/{}", mname, fun, f.arity);
        let mi = fun == "module_info";
        let mw = mod_of.get(mname.as_str()).map(|&k| mod_why[k].join(";")).unwrap_or_else(|| "no-module".into());
        let mw = if mw.is_empty() { "-".to_string() } else { mw };
        let nb = fn_narrow.get(&name).copied().unwrap_or(0);
        let lower = match &s.lower[i] {
            Verdict::Accept => "accept".to_string(),
            Verdict::Reject(r) => r.replace('\t', " "),
        };
        let sel = if cut {
            let v = match cut_why.get(i) {
                Some(Some(why)) => format!("no-cert:{why}"),
                Some(None) => {
                    let code = beamc_core::certcheck_mach::check_function_cut(&s.low, target, &s.mach, &cut_certs, &cut_sigs, i);
                    if code == VALID {
                        "accept".to_string()
                    } else {
                        format!("check_mach:{}({code})", beamc_oracle::cut_cert::code_name(code))
                    }
                }
                None => "no-cert:missing".to_string(),
            };
            if !mi {
                let class = if v == "accept" { "accept" } else if v.starts_with("no-cert:") { "no-cert" } else { "check_mach" };
                *cut_count.entry(class.to_string()).or_default() += 1;
                *cut_count.entry(format!("reason:{v}")).or_default() += 1;
            }
            v
        } else {
            match linear_check_certified(&s.low, i, target, &s.mach.functions[i], &s.match_ctx) {
                LinearVerdict::Accepted(_) => "accept".to_string(),
                LinearVerdict::Uncovered(why) => format!("uncovered:{why}"),
                LinearVerdict::Mismatch { why, .. } => format!("mismatch:{why}"),
            }
        };
        let oks = [nb == 0, lower == "accept", sel == "accept", relocs[i].is_empty()];
        let fn_ok = oks.iter().all(|x| *x);
        let b2 = fn_ok && mw == "-";
        let mf = &s.mach.functions[i];
        let csr = mf.saved_csr_mask != 0 && !mf.safepoints.is_empty();
        if !mi {
            total += 1;
            n_fn += fn_ok as usize;
            n_b2 += b2 as usize;
            if b2 {
                in_b2.insert(i);
            }
            n_csr += csr as usize;
            for (k, ok) in oks.iter().enumerate() {
                stage_ok[k] += *ok as usize;
            }
            for sym in &relocs[i] {
                *by_sym.entry(sym.clone()).or_default() += 1;
            }
            if thunk_relocs[i].contains(PRIM) {
                let only_reloc = relocs[i].is_empty();
                let only = only_reloc && oks[0] && oks[1] && oks[2];
                let mut kinds: BTreeSet<String> = mf.prims.iter().map(prim_kind).collect();
                if kinds.is_empty() {
                    // `CallRt Prim` without a `PrimDesc` table entry: float slow paths, `sel_bs_start`.
                    kinds.insert("(no PrimDesc)".into());
                }
                for k in kinds {
                    let e = by_prim.entry(k).or_default();
                    e[0] += 1;
                    e[1] += only_reloc as usize;
                    e[2] += only as usize;
                    e[3] += (only && mw == "-") as usize;
                }
            }
        }
        if !mi {
            let mut cls: BTreeSet<String> = BTreeSet::new();
            if nb != 0 {
                for c in names_of(nb, &FN_NAMES).split(';') {
                    cls.insert(c.to_string());
                }
            }
            let class = |stage: &str, v: &str| format!("{stage}:{}", v.split(' ').next().unwrap_or(v).chars().take(80).collect::<String>());
            if lower != "accept" {
                cls.insert(class("lower_rt", &lower));
            }
            if sel != "accept" {
                cls.insert(class("selection", &sel));
            }
            for sym in &relocs[i] {
                cls.insert(format!("reloc:{sym}"));
            }
            let e = all_by_mod.entry(mname.to_string()).or_default();
            for c in cls {
                *e.entry(c).or_default() += 1;
            }
        }
        let rel = if relocs[i].is_empty() { "-".to_string() } else { relocs[i].iter().cloned().collect::<Vec<_>>().join(";") };
        let _ = writeln!(
            o,
            "{name}\t{}\t{mw}\t{}\t{lower}\t{}\t{rel}\t{:#x}\t{}\t{}\t{}\t{}\t{}",
            mi as u8,
            names_of(nb, &FN_NAMES),
            sel.replace('\t', " "),
            mf.saved_csr_mask,
            mf.safepoints.len(),
            fn_ok as u8,
            b2 as u8,
            if thunk_relocs[i].is_empty() { "-".to_string() } else { thunk_relocs[i].iter().cloned().collect::<Vec<_>>().join(";") },
            {
                let k: BTreeSet<String> = mf.prims.iter().map(prim_kind).collect();
                if k.is_empty() { "-".to_string() } else { k.into_iter().collect::<Vec<_>>().join(";") }
            }
        );
    }
    let _ = writeln!(o, "#count\tfunctions\t{total}\t(module_info excluded)");
    let _ = writeln!(o, "#count\tb2\t{n_b2}\t(no refusal of its own nor of its module)");
    let _ = writeln!(o, "#count\tfn_only\t{n_fn}\t(no refusal of its own)");
    for (k, n) in ["narrow", "lower_rt", "selection", "relocs"].iter().enumerate() {
        let _ = writeln!(o, "#count\tstage:{n}\t{}", stage_ok[k]);
    }
    for (k, n) in &cut_count {
        let _ = writeln!(o, "#cut\t{k}\t{n}\t(functions, module_info excluded)");
    }
    if cut {
        // An export may name a function that is not there (`CUT_EXPORT_ARITY`).
        let name = |i: usize| {
            s.low.functions.get(i).map_or_else(
                || format!("no function {i}"),
                |f| format!("{}:{}/{}", s.low.atom_table[f.ssa.mod_atom as usize], s.low.atom_table[f.ssa.fun_atom as usize], f.ssa.arity),
            )
        };
        let sigs = (0..s.low.functions.len()).find(|&i| s.mach.functions[i].nparams as usize != s.low.functions[i].ssa.blocks.first().map_or(0, |b| b.params.len()));
        let _ = writeln!(o, "#cut_program\tsigs\t{}", sigs.map_or("ok".into(), name));
        let (i, code) = cut_header(&s.low, &s.mach);
        let _ = writeln!(o, "#cut_program\theader\t{}", if code == VALID { "ok".into() } else { format!("{} (code {code})", name(i)) });
        match cut_calls_refused(&s.low, target, &s.mach) {
            None => {
                let _ = writeln!(o, "#cut_program\tcalls\tthe program as a whole");
            }
            Some(v) if v.is_empty() => {
                let _ = writeln!(o, "#cut_program\tcalls\tok");
            }
            Some(v) => {
                let n = v.iter().filter(|i| in_b2.contains(i)).count();
                let _ = writeln!(o, "#cut_program\tcalls\t{} functions (module_info included), {n} of them counted in b2", v.len());
                for i in v {
                    let _ = writeln!(o, "#cut_calls\t{}\t{}", name(i), if in_b2.contains(&i) { "b2" } else { "-" });
                }
            }
        }
    }
    let _ = writeln!(o, "#check\tnarrow_report agrees with check_narrow on the program and on {} modules alone ({} clear)", agree.0, agree.1);
    let _ = writeln!(o, "#pool\t{}\t(literal pool nodes: {})", if nr.pool { "refused" } else { "clear" }, lifted.literals.len());
    let _ = writeln!(o, "#count\tcsr_sp\t{n_csr}\t(saved_csr_mask != 0 and a safepoint)");
    for (k, m) in beam.modules.iter().enumerate() {
        if !mod_why[k].is_empty() {
            let _ = writeln!(o, "#module\t{}\t{}", m.name, mod_why[k].join(";"));
        }
    }
    // `#module_all <module> <module-level reasons> <class>=<functions>;...` and
    // `#reason <class> <modules> <functions>`: every refusal, not the first (module-level reasons
    // count their module's functions).
    let mut reason_mods: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for (k, m) in beam.modules.iter().enumerate() {
        let fns = all_by_mod.get(&m.name).cloned().unwrap_or_default();
        let nfn = fn_count_of(&s, &m.name);
        for r in &mod_why[k] {
            for c in r.split(';') {
                let e = reason_mods.entry(format!("module:{c}")).or_default();
                e.0 += 1;
                e.1 += nfn;
            }
        }
        for (c, n) in &fns {
            let e = reason_mods.entry(c.clone()).or_default();
            e.0 += 1;
            e.1 += n;
        }
        let mut v: Vec<(&String, &usize)> = fns.iter().collect();
        v.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
        let _ = writeln!(
            o,
            "#module_all\t{}\t{}\t{}",
            m.name,
            if mod_why[k].is_empty() { "-".to_string() } else { mod_why[k].join(";") },
            if v.is_empty() { "-".to_string() } else { v.iter().map(|(c, n)| format!("{c}={n}")).collect::<Vec<_>>().join(";") }
        );
    }
    let mut rv: Vec<(&String, &(usize, usize))> = reason_mods.iter().collect();
    rv.sort_by(|a, b| b.1 .0.cmp(&a.1 .0).then(b.1 .1.cmp(&a.1 .1)).then(a.0.cmp(b.0)));
    for (c, (nm, nf)) in rv {
        let _ = writeln!(o, "#reason\t{c}\t{nm}\t{nf}\t(modules hit / functions hit, module_info excluded)");
    }
    let mut syms: Vec<(&String, &usize)> = by_sym.iter().collect();
    syms.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
    for (sym, n) in syms {
        let _ = writeln!(o, "#unmodeled\t{sym}\t{n}\t(functions)");
    }
    let mut prims: Vec<(&String, &[usize; 4])> = by_prim.iter().collect();
    prims.sort_by(|a, b| b.1[0].cmp(&a.1[0]).then(a.0.cmp(b.0)));
    for (k, v) in prims {
        let _ = writeln!(o, "#prim\t{k}\t{}\t{}\t{}\t{}\t(functions / only unmodelled reloc / only refusal / and module clean)", v[0], v[1], v[2], v[3]);
    }
    for (k, v) in &outside {
        let _ = writeln!(o, "#outside-functions\t{k}\t{v}");
    }
    for (k, v) in &relro {
        let _ = writeln!(o, "#relro\t{k}\t{v}");
    }
    let _ = writeln!(
        o,
        "#finish_certified\t{}",
        match beamc_core::finish_certified(&s.mach, target, s.reflection) {
            Ok(_) => "accept".to_string(),
            Err(e) => format!("{}: {}", e.stage, e.message),
        }
    );
    // (b1): the certified build itself, end to end.
    let mut w = beamc_oracle::analyze_program_for(&beam, &lifted, target);
    let b1 = if cut {
        // The program core will select, certified by the oracle (as the driver's `--cut-switch`).
        match beamc_core::certified_selection(&slices, target, &w) {
            Ok((low, mach)) => {
                w.cut_certs = beamc_oracle::cut_cert::cut_certs_any(&low, &mach).0;
                match beamc_core::compile_program_certified_cut(&slices, target, &w) {
                    Ok(_) => "binary".to_string(),
                    Err(e) => format!("refused: {}: {}", e.stage, e.message),
                }
            }
            Err(e) => format!("refused: {}: {}", e.stage, e.message),
        }
    } else {
        match beamc_core::compile_program_certified(&slices, target, &w) {
            Ok(_) => "binary".to_string(),
            Err(e) => format!("refused: {}: {}", e.stage, e.message),
        }
    };
    let _ = writeln!(o, "#b1\t{b1}");
    print!("{o}");
}
