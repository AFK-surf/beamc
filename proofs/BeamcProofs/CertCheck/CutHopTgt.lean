import BeamcProofs.CertCheck.CutChecked

/-!
# The walk side of a silent hop (SEGPROD `Hop.tgt`, P4)

`iter_silent_next`: one iteration of the extracted target walk
(`certcheck_mach.next_event_loop.body`) that stays running moves the cursor to the step's `next`
(`Stutter`, `Join`, an infallible `Float`: the only kinds that do not stop at an event). With the
producer's links (`SegprodTrace.LinkAt`: the step's `next` is pushed by a call that follows the
step's call) this is where the machine's next call comes from in `Hop.tgt`.

`Hop.tgt` (`TgtPc` kept by a hop) in the two hops of `semOfTrace` (lead ruling 12-19 18:40):

* **an empty step** (`tgtPc_stay`): the machine does not move, and the walk's next step is pushed
  by the same call (`StaySel`, what the prophecy `E` counts);
* **a macro step** (`tgtPc_move`): the machine runs the absorbed prefix and the call `c`, landing
  where `c` leaves the walk (`CallLand`, the machine side: P4, `localOp` / `rtCall` by op class,
  `callFunc` on LV's `CalleeOk`); the walk's next step is pushed by a call reached from there over
  absorbed ops (`MoveSel`, from `LinkAt`'s `Follows` on its `exit` side).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck

/-- A branch that stops the walk (`running = false`) is no silent iteration. -/
local macro "stops" h:ident : tactic =>
  `(tactic| first
    | (ok_inj $h:ident; first | done | exact absurd $h:ident.2.2.2.2 (by simp))
    | (split at $h:ident <;> (ok_inj $h:ident; first | done | exact absurd $h:ident.2.2.2.2 (by simp))))

/-- A silent iteration's cursor moves to the step's `next`. -/
local macro "moves" h:ident hs:ident : tactic =>
  `(tactic| (ok_inj $h:ident; obtain ⟨-, -, hc, -, -⟩ := $h:ident; exact ⟨_, $hs:ident, by rw [← hc]⟩))

/-- **A silent iteration moves the cursor to the step's `next`.** -/
theorem body_silent_next {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState}
    {cur' : certcheck_mach.Cursor} {ev' : certcheck_mach.Ev}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', ev', true))) :
    ∃ stp, s.steps.val[cur.step.val]? = some stp ∧ cur'.step = stp.next := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · stops h
  peel_bind h as i with hi
  split at h
  · stops h
  peel_bind h as i2 with hi2
  peel_bind h as stp with hstp
  have hs := step_at hi2 hstp
  split at h
  · -- Float
    split at h
    · -- fallible: every outcome is an event
      peel_bind h
      split at h
      · stops h
      peel_bind h
      peel_bind h
      split at h
      · stops h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · stops h
      split at h
      · stops h
      · peel_bind h as ⟨b, ar2, st2⟩
        try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
        split at h
        · stops h
        · stops h
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · moves h hs
      · stops h
  · -- Stutter
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · moves h hs
    · stops h
  · -- Barrier
    split at h
    · peel_bind h as ⟨a, ar0, st0⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h as hb
      split at h
      · stops h
      peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · peel_bind h as carry
        peel_bind h as st2
        stops h
      · stops h
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h as b
    split at h
    · stops h
    peel_bind h as b1
    split at h
    · stops h
    peel_bind h as v
    stops h
  · -- Gc
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · stops h
    · stops h
  · -- Branch
    peel_bind h
    split at h
    · stops h
    peel_bind h
    peel_bind h
    split at h
    · stops h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · stops h
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · stops h
    · stops h
  · -- Join
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · moves h hs
    · stops h
  · -- End
    peel_bind h as o
    split at h
    · stops h
    peel_bind h as ⟨o1, ar1, st1⟩
    rcases o1 with _ | r
    · change ok _ = _ at h; stops h
    change (Std.bind _ _) = _ at h
    peel_bind h as b
    split at h
    · stops h
    stops h

/-- **A silent walk iteration** (`Iter` to a running state) moves the cursor to the step's
`next`. -/
theorem iter_silent_next {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true) :
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ y'.2.2.1.step = stp.next := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running h
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases y' with ⟨ar', st', cur', ev', run'⟩
  simp only at hy hr
  subst hy hr
  exact body_silent_next h

section HopTgt

variable {World : Type}

open BeamcProofs.CertCheck.SegprodTrace (Call Absorb Pt)

/-- **The machine side of a macro step** (`CallLand`, SEGPROD, P4; lead ruling 12-19 18:40): from
`σt`, whose op reaches call `c`'s over absorbed ops at offset `d` with the pins and both
directions of `entered`, the hop to `σt'` runs the absorbed prefix and `c`'s op and lands where
`c` leaves the walk (`c.exit`), in the same function, with the pins moved to `c`'s new offset (for
the next call's register roles) and `EnterInv` / `Unent` there. Proved by op class: a local op
(`MachStep`) and a runtime call (`RowSat`) by P4 (`SegprodAbsorbStep.macro_run` gives the
`EnterInv` / `Unent` half), a function call on LV's `CalleeOk` / `callFunc_back`. -/
def CallLand (X : CutCtx World) (pin : EntryPin) (σt σt' : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ (mf : BeamcCore.Mach.mach.PhysMachFunction) (sigs : Slice (Std.U32 × Std.U32))
    (atoms : Slice String) (c c' : Call mf sigs atoms) (d : Std.I64) (e : Pt),
    X.prog.funcs[X.func]? = some mf.ops.val → σt.func = X.func →
    Absorb mf sigs atoms (σt.m.pc, d) c.entry →
    σt.m.regs c.pB.ri.ctx.val = pin.ctx → σt.m.regs c.pB.ri.sp.val = pin.sp + d.bv →
    BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val σt d.val →
    BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch X.func) σt d.val →
    c.exit = some e →
    σt'.func = X.func ∧ σt'.m.pc = e.1 ∧
      σt'.m.regs c'.pB.ri.ctx.val = pin.ctx ∧ σt'.m.regs c'.pB.ri.sp.val = pin.sp + e.2.bv ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val σt' e.2.val ∧
      BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch X.func) σt' e.2.val

/-- **The walk's next step after a macro step** (`MoveSel`, part of `HopSel`'s `E`: at `E k` the
walk's next step is not one the current call pushed): its call is reached from where the current
call leaves the walk, over absorbed ops (`LinkAt`'s `Follows`, `exit` side). -/
def MoveSel (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∀ (mf : BeamcCore.Mach.mach.PhysMachFunction) (sigs : Slice (Std.U32 × Std.U32))
    (atoms : Slice String) (steps : List opt_verify.seg.SymStep) (arF : BeamcCore.Opt.ssa_sym.sym.Arena)
    (C : Nat → Option (Call mf sigs atoms)) (c : Call mf sigs atoms),
    SegprodTrace.Inv mf sigs atoms steps arF C → C y.2.2.1.step.val = some c →
    ∃ c' e, C y'.2.2.1.step.val = some c' ∧ c.exit = some e ∧ Absorb mf sigs atoms e c'.entry

/-- **The walk's next step after an empty step** (`StaySel`, part of `HopSel`'s `E`: below `E k`
the walk's next step is one more the current call pushed, `OriginAt.inCall`). -/
def StaySel (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∀ (mf : BeamcCore.Mach.mach.PhysMachFunction) (sigs : Slice (Std.U32 × Std.U32))
    (atoms : Slice String) (steps : List opt_verify.seg.SymStep) (arF : BeamcCore.Opt.ssa_sym.sym.Arena)
    (C : Nat → Option (Call mf sigs atoms)) (c : Call mf sigs atoms),
    SegprodTrace.Inv mf sigs atoms steps arF C → C y.2.2.1.step.val = some c →
    C y'.2.2.1.step.val = some c

/-- **`Hop.tgt` at an empty step**: the machine stays, the walk's next step has the same call. -/
theorem tgtPc_stay {X : CutCtx World} {pin : EntryPin} {ci : Std.Usize}
    {σt : BeamcProofs.Sim.MachEv.State World} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (ht : TgtPc X pin ci σt y) (sel : StaySel y y') : TgtPc X pin ci σt y' := by
  obtain ⟨hf, hs, mf, sigs, atoms, arF, C, c, d, hops, hinv, hc, ha, hctx, hsp, hen, hun⟩ := ht
  exact ⟨hf, hs, mf, sigs, atoms, arF, C, c, d, hops, hinv, sel mf sigs atoms _ arF C c hinv hc,
    ha, hctx, hsp, hen, hun⟩

/-- **`Hop.tgt` at a macro step**: the machine lands where the call leaves the walk
(`CallLand`), and the walk's next call is reached from there (`MoveSel`). -/
theorem tgtPc_move {X : CutCtx World} {pin : EntryPin} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (ht : TgtPc X pin ci σt y) (sel : MoveSel y y') (land : CallLand X pin σt σt') :
    TgtPc X pin ci σt' y' := by
  obtain ⟨hf, hs, mf, sigs, atoms, arF, C, c, d, hops, hinv, hc, ha, hctx, hsp, hen, hun⟩ := ht
  obtain ⟨c', e, hc', hx, ha'⟩ := sel mf sigs atoms _ arF C c hinv hc
  obtain ⟨hf', hpc', hctx', hsp', hen', hun'⟩ :=
    land mf sigs atoms c c' d e hops hf ha hctx hsp hen hun hx
  refine ⟨hf', hs, mf, sigs, atoms, arF, C, c', e.2, hops, hinv, hc', ?_, hctx', hsp', hen', hun'⟩
  rw [hpc']
  exact ha'

/-- **P4's selection for `Hop.tgt`** (`HopSel`'s `tgt` part, with the prophecy `E` true to the walk):
an empty step (`e < E k`) meets a walk step whose successor the same call pushed, a macro step
(`e = E k`) one whose successor is reached from where the call leaves the walk, with the machine
landing there (`CallLand`). -/
def TgtSel (X : CutCtx World) {mabi : BeamcProofs.Sim.MachEv.Abi} (T : CutChecked.MTrace X mabi)
    (E : Nat → Nat) (pin : EntryPin) (k k' : Nat × Nat)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  (k.2 < E k.1 → StaySel y y') ∧
  (k.2 = E k.1 → MoveSel y y' ∧ CallLand X pin (T.st k.1) (T.st k'.1))

/-- **`Hop.tgt` for a hop of `semOfTrace`** from P4's selection: the empty step keeps the machine
state (`tgtPc_stay`), the macro step lands it (`tgtPc_move`). -/
theorem hop_tgt {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : CutChecked.MTrace X mabi}
    {B : Nat → Prop} {E : Nat → Nat} {k k' : Nat × Nat} {ev} {ci : Std.Usize}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (hop : T.hop B E k ev k') (sel : ∀ pin, TgtSel X T E pin k k' y y') (pin : EntryPin) :
    TgtPc X pin ci (T.st k.1) y → TgtPc X pin ci (T.st k'.1) y' := by
  intro ht
  unfold CutChecked.MTrace.hop at hop
  rcases hop with ⟨hlt, rfl, -, -⟩ | ⟨heq, -, -⟩
  · exact tgtPc_stay ht ((sel pin).1 hlt)
  · obtain ⟨ms, land⟩ := (sel pin).2 heq
    exact tgtPc_move ht ms land

end HopTgt

end BeamcProofs.CertCheck.CutWalk
