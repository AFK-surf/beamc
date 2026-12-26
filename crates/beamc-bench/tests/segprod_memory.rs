//! The memory `segprod::produce` takes when the certificate leaves out the cuts of a long chain of
//! branches: each branch keeps the labels passed so far for the arm it walks later.
use beamc_core::mach::{Cond, MachOp, PhysMachFunction, RegAllocSource};
use beamc_core::mach_verify::segprod::produce;
use beamc_core::ssa::FuncId;
use beamc_core::ssa_sym::sym::Arena;
use beamc_core::witness::FuncRegAllocWitness;
use beamc_core::Target;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

struct Counting;
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
// SAFETY: forwards to the system allocator; only counts bytes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        PEAK.fetch_max(LIVE.fetch_add(l.size(), Relaxed) + l.size(), Relaxed);
        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(l.size(), Relaxed);
        System.dealloc(p, l)
    }
}
#[global_allocator]
static GLOBAL: Counting = Counting;

/// `n` branches, each taken arm holding the next: `if x == 0 { if x == 1 { … } else { ret } } else { ret }`.
fn chain(n: u32) -> PhysMachFunction {
    let mut ops = Vec::new();
    for i in 0..n {
        ops.push(MachOp::CmpRI { a: 0, imm: i as i32 });
        ops.push(MachOp::Jcc { cond: Cond::Eq, label: i + 1 });
        ops.push(MachOp::Ret);
        ops.push(MachOp::Label(i + 1));
    }
    ops.push(MachOp::Ret);
    PhysMachFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity: 1,
        nparams: 1,
        nrets: 1,
        frame_size: 0,
        saved_csr_mask: 0,
        num_labels: n + 1,
        ops,
        jump_tables: Vec::new(),
        safepoints: Vec::new(),
        regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: 0, assignments: Vec::new() },
        regalloc_source: RegAllocSource::Baseline,
        prims: Vec::new(),
    }
}

/// Peak bytes `produce` takes above what was live before, and the segments it made.
fn peak(n: u32, cuts: &[(u32, u32)]) -> (usize, Result<usize, u16>) {
    let mf = chain(n);
    let base = LIVE.load(Relaxed);
    PEAK.store(base, Relaxed);
    let r = produce(&mut Arena::new(), &mf, Target::LinuxX86_64, n as usize + 1, cuts, &[], &[]).map(|o| o.segs.len());
    (PEAK.load(Relaxed) - base, r)
}

#[test]
fn a_chain_of_branches_without_cuts_stays_small() {
    for n in [1000u32, 4000] {
        let every: Vec<(u32, u32)> = (0..=n).map(|l| (l, l)).collect();
        let (all, segs) = peak(n, &every);
        assert_eq!(segs, Ok(n as usize + 1));
        let (none, segs) = peak(n, &[(0, 0)]);
        assert_eq!(segs, Ok(1));
        println!("{n} branches: {all} bytes with every cut, {none} with none");
        // The labels kept: at most `n` lists of at most `n` labels, 4 bytes each. The rest is linear.
        assert!(none <= 4 * (n as usize).pow(2) + 4096 * n as usize, "{n} branches: {none} bytes");
    }
}
