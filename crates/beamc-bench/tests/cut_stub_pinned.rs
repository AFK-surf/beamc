//! T6 cold stubs on whole functions (`check_function_cut`): a stub that also saves and restores
//! `heap` (r13) or `reds` (r14) is refused with the function's own certificate. The runtime call
//! sets both, so a restore would put the old heap top back where the `Gc` step takes the
//! register's word for the new one. The same edit with a scratch register is still accepted, so
//! the edit itself is not what is refused.

use beamc_core::certcheck_mach::check_function_cut;
use beamc_core::mach::{MachOp, PhysMachFunction, RtSym};
use beamc_core::Target;

const SP: u8 = 4;
const SCRATCH: u8 = 10;
const HEAP: u8 = 13;
const REDS: u8 = 14;

/// An 8-aligned frame slot that no op and no safepoint row of `f` names.
fn free_slot(f: &PhysMachFunction) -> Option<i32> {
    let mut frame = 0;
    let mut used = Vec::new();
    for op in &f.ops {
        match op {
            MachOp::FrameEnter { frame: n } => frame = *n as i64,
            MachOp::Store { base: SP, off, .. } | MachOp::Load { base: SP, off, .. } | MachOp::Lea { base: SP, off, .. } => {
                used.push(*off as i64)
            }
            _ => {}
        }
    }
    used.extend(f.safepoints.iter().flat_map(|s| s.roots.iter().map(|r| r.reg_or_slot as i64)));
    (0..frame / 8).map(|k| k * 8).find(|o| used.iter().all(|u| (u - o).abs() >= 8)).map(|o| o as i32)
}

/// `f` with `r` saved at the head of the stub around the call at `call`, and restored after it.
fn save_in_stub(f: &PhysMachFunction, call: usize, r: u8, off: i32) -> Option<PhysMachFunction> {
    let head = f.ops[..call].iter().rposition(|o| matches!(o, MachOp::Label(_)))?;
    let mut m = f.clone();
    m.ops.insert(call + 1, MachOp::Load { dst: r, base: SP, off });
    m.ops.insert(head + 1, MachOp::Store { src: r, base: SP, off });
    Some(m)
}

#[test]
fn a_stub_that_saves_the_heap_register_refuses_the_function() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/..");
    let raws = [
        std::fs::read(format!("{root}/beamc-driver/tests/clbg_fixtures/shim/clbg_stdin.beam")).unwrap(),
        std::fs::read(format!("{root}/beamc-driver/tests/popular_apps_fixtures/eunit/ra_lol.beam")).unwrap(),
    ];
    let slices: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let target = Target::LinuxX86_64;
    let mut s = beamc_bench::headline::selected_program(&slices, target, |beam, ssa| {
        beamc_oracle::analyze_program_for(beam, ssa, target)
    })
    .unwrap_or_else(|e| panic!("front end ({}): {}", e.stage, e.message));
    let (certs, _) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    let sigs: Vec<(u32, u32)> = s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect();
    // Edits accepted with the scratch register, at a `Yield` and at a `GcAlloc`.
    let (mut yields, mut allocs) = (0, 0);
    for fi in 0..s.mach.functions.len() {
        let f = s.mach.functions[fi].clone();
        let Some(off) = free_slot(&f) else { continue };
        for call in 0..f.ops.len() {
            let alloc = match &f.ops[call] {
                MachOp::CallRt { sym: RtSym::GcAlloc, .. } => true,
                MachOp::CallRt { sym: RtSym::Yield, .. } => false,
                _ => continue,
            };
            let mut code = |r: u8| {
                s.mach.functions[fi] = save_in_stub(&f, call, r, off)?;
                Some(check_function_cut(&s.low, target, &s.mach, &certs, &sigs, fi))
            };
            if code(SCRATCH) != Some(0) {
                continue;
            }
            assert_ne!(code(HEAP), Some(0), "function {fi}, call at {call}: a stub restores the old heap top");
            assert_ne!(code(REDS), Some(0), "function {fi}, call at {call}: a stub restores the old reds");
            if alloc {
                allocs += 1;
            } else {
                yields += 1;
            }
        }
        s.mach.functions[fi] = f;
    }
    println!("accepted with the scratch register: {yields} yield, {allocs} gc-alloc");
    assert!(yields > 0 && allocs > 0, "{yields} yield, {allocs} gc-alloc edits accepted with the scratch register");
}
