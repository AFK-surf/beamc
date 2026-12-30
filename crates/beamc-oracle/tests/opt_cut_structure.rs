//! Route B segments (`opt_verify::seg`): steps must move forward.
//!
//! The corpus check of the cut certificates' structure (identity certificate valid, each
//! corruption rejected) runs in `opt_cut_sim`'s corpus walk (`cut_structure/mod.rs`), which
//! loads each module once for both.

use beamc_core::certcheck_mach::{in_flags, in_reg};

#[test]
fn segment_steps_must_move_forward() {
    use beamc_core::opt_verify::seg::{check_segment, Loc, SegEnd, Segment, StepKind, SymStep, Write, NONE};
    use beamc_core::ssa_sym::sym::{Arena, Node};
    let mut ar = Arena::new();
    // A branch condition the arena holds (`check_segment` checks its tree, `MachTree`).
    let fl = ar.intern(in_flags());
    let cond = ar.intern(Node::SetCC(0, fl, fl));
    let step = |kind: StepKind, next: u32| SymStep { kind, writes: Vec::new(), fails: NONE, exit: NONE, next };
    let ok = Segment {
        steps: vec![
            step(StepKind::Branch { cond, then_step: 1, else_step: 2 }, NONE),
            step(StepKind::Float, 2),
            step(StepKind::Join, 3),
            step(StepKind::End, NONE),
        ],
        ends: vec![(3, SegEnd::Unreachable)],
    };
    assert!(check_segment(&ar, &ok));
    let mut back = ok.clone();
    back.steps[2].next = 1;
    assert!(!check_segment(&ar, &back));
    let mut self_branch = ok.clone();
    self_branch.steps[0].kind = StepKind::Branch { cond, then_step: 0, else_step: 2 };
    assert!(!check_segment(&ar, &self_branch));
    let mut unlisted = ok.clone();
    unlisted.ends = Vec::new();
    assert!(!check_segment(&ar, &unlisted));
    // Flags writes: only `Sub` / `Add` / `InFlags` / clobber (P1 `FlagsW`), fail-closed.
    let r0 = ar.intern(in_reg(0));
    let r1 = ar.intern(in_reg(1));
    let allowed = [ar.intern(Node::Sub(r0, r1)), ar.intern(Node::Add(r0, r1)), ar.intern(in_flags()), NONE];
    let refused = [ar.intern(Node::And(r0, r1)), ar.intern(Node::Shift(0, r0, 1)), ar.intern(Node::Imm(0)), r0, u32::MAX - 1];
    for (v, want) in allowed.iter().map(|v| (*v, true)).chain(refused.iter().map(|v| (*v, false))) {
        let mut s = ok.clone();
        s.steps[1].writes = vec![Write { loc: Loc::Flags, val: v }];
        assert_eq!(check_segment(&ar, &s), want, "flags write node {v}");
    }
    // Other locations are not shape-checked.
    let mut reg = ok.clone();
    reg.steps[1].writes = vec![Write { loc: Loc::Reg(3), val: refused[0] }];
    assert!(check_segment(&ar, &reg));
}
