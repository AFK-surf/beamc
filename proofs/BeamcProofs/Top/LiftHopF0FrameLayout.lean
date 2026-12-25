/-
**Frames switch (U1, F-A): the layout facts of an F0 function with a Y area.** With `allocate*`
admitted an F0 function may have Y registers, so the facts that came from `ny = 0`
(`LiftHopF0Layout.placement_no_y`) are restated through L1's any-Y layout lemmas
(`LayoutXOperand`): an F0 operand is a `LayoutArg`, a placement inside its block is in the
function's code range, and `call_ext_only`'s arity is inside the X bank by its implicit X count.
-/
import BeamcProofs.Top.LayoutXOperand
import BeamcProofs.Top.ImplicitX
import BeamcProofs.Top.LiftHopSharedFacts
import BeamcProofs.Top.LiftF0Sites

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

/-- At a placement strictly inside its block, the bytecode index is in the function's code range
`[fi.start, fi.end)` of the prepared function. -/
theorem placement_in_range {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop) :
    site.lifted.ready.fi.start.val ≤ site.bytecode.val ∧ site.bytecode.val < site.lifted.ready.fi.end.val := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨-, -, startsLow, endsHigh⟩ := SharedRegisters.prepared_layout prepared
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, before, _, _⟩ := site.emission
  have bounds : LiftBoundsFields.effectTable site.state = LiftBoundsFields.effectTable site.lifted.start :=
    (LiftBoundsFields.emission_bounds before).trans
      ((LiftBoundsFields.block_start_bounds started).trans (LiftBoundsFields.function_bounds path))
  have startTables := site.lifted.startTables
  simp only [LiftMixed.analysisTables, Prod.mk.injEq] at startTables
  have pathBounds := LiftBoundsFields.function_bounds path
  simp only [LiftBoundsFields.effectTable, Prod.mk.injEq] at pathBounds bounds
  have blockInStarts : blockIn.bstart = site.lifted.ready.bstart := pathBounds.1.trans startTables.2.2.1
  have stateEnds : site.state.bend = site.lifted.ready.bend := bounds.2.1.trans startTables.2.2.2.1
  obtain ⟨_, label, _, _, _, labelAt, startIndex, _, _⟩ := LiftMixed.block_start_shape started
  have walked := SharedRegisters.emission_index_mono before
  rw [blockInStarts] at labelAt
  have low := startsLow _ _ labelAt
  rw [stateEnds] at stopAt
  have high := endsHigh _ _ stopAt
  have withinVal : site.bytecode.val < stop.val := within
  dsimp only at walked
  rw [prepared_ready_fi prepared]
  omega


/-- An F0 operand is one `compute_layout` reads without the F area (`LayoutXOperand.LayoutArg`). -/
theorem f0_layoutArg : ∀ ins, LiftAdmit.Admitted ins → ∀ a ∈ ins.args.val, LayoutXOperand.LayoutArg a := by
  intro ins h a mem
  have arg := LiftAdmit.Admitted.args h a mem
  cases a with
  | List l =>
    simp only [LiftF0Rows.F0Arg] at arg
    simp only [LayoutXOperand.LayoutArg]
    intro x hx
    have := arg x hx
    cases x <;> simp_all [LiftF0Rows.F0Leaf, LayoutXOperand.LayoutLeaf]
  | _ => revert arg; simp [LiftF0Rows.F0Arg, LiftF0Rows.F0Leaf, LayoutXOperand.LayoutArg, LayoutXOperand.LayoutLeaf]

/-- Every operand of every instruction of a placed function is a `LayoutArg` under `F0Only`. -/
theorem placement_layoutArgs {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram} {s t : BeamcProofs.Spec.FullMachine.Frame}
    (setting : Setting runtime core real lifted folded) (f0 : F0Only real)
    (site : LiftMixed.FramePlacement core s t) :
    ∀ ins ∈ site.lifted.input.m.code.val, ∀ a ∈ ins.args.val, LayoutXOperand.LayoutArg a :=
  fun ins member => f0_layoutArg ins (f0 _ (placement_module_mem setting site) ins member)

/-- `instruction_layout` raises the X count to the instruction's implicit X count, whatever its operands. -/
theorem instruction_layout_implicit {ins : beamc_core.beam.BeamInstr} {mx my mf : U32} {out : U32 × U32 × U32}
    (run : FnLift.instruction_layout ins mx my mf = ok out) {ix : U32}
    (implicit : BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix) : ix.val ≤ out.1.val := by
  unfold FnLift.instruction_layout at run
  obtain ⟨⟨i, v, mx1, my1, mf1⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl, -, -⟩ := SharedRegisters.instruction_layout_loop_spec ins mx my mf _ loopRun
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  rw [implicit, bind_ok] at run
  obtain ⟨mx2, mx2Run, run⟩ := (bind_eq_ok _ _ _).mp run
  have raised : ix.val ≤ mx2.val := by
    split at mx2Run <;> (obtain rfl := (Result.ok_injective mx2Run).symm) <;> scalar_tac
  have final : mx2.val ≤ out.1.val := by
    repeat' (first
      | (split at run)
      | (rw [bind_eq_ok] at run; obtain ⟨_, _, run⟩ := run))
    all_goals (obtain rfl := (Result.ok_injective run).symm; dsimp only; scalar_tac)
  exact le_trans raised final

/-- `compute_layout`'s loop raises the X count to every implicit X count of its range. -/
theorem compute_layout_loop_implicit {stop start : Usize} {bm : beamc_core.beam.BeamModule} {mx my mf : U32}
    {out : U32 × U32 × U32} (run : FnLift.compute_layout_loop stop bm mx my mf start = ok out) :
    ∀ (j : Nat) ins ix, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
      BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ out.1.val := by
  unfold FnLift.compute_layout_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (c : U32 × U32 × U32 × Usize) => start.val ≤ c.2.2.2.val ∧
      ∀ (j : Nat) ins ix, start.val ≤ j → j < c.2.2.2.val → bm.code.val[j]? = some ins →
        BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ c.1.val)
    (fun o => ∀ (j : Nat) ins ix, start.val ≤ j → j < stop.val → bm.code.val[j]? = some ins →
      BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix → ix.val ≤ o.1.val)
    ?_ ?_ (mx, my, mf, start) out ⟨le_refl _, fun j _ _ lo hi => by simp only at hi; omega⟩ run
  · rintro ⟨mx1, my1, mf1, k⟩ next ⟨lo, seen⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a, b, c⟩, layoutRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k2, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨inside, biEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ biAt
      have nextIndex := BeamcProofs.Ssa.add1_ok _ _ advanced
      have grown := (SharedRegisters.instruction_layout_spec bi mx1 my1 mf1 _ layoutRun).1.1
      dsimp only at lo seen grown
      refine ⟨by dsimp only; omega, fun j ins ix low high found implicit => ?_⟩
      dsimp only at high ⊢
      by_cases here : j = k.val
      · subst here
        rw [List.getElem?_eq_getElem inside, ← biEq] at found
        obtain rfl := Option.some.inj found
        exact instruction_layout_implicit layoutRun implicit
      · exact le_trans (seen j ins ix low (by omega) found implicit) grown
    · cases Result.ok_injective step
  · rintro ⟨mx1, my1, mf1, k⟩ result ⟨lo, seen⟩ step
    simp only [FnLift.compute_layout_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact fun j ins ix low high => seen j ins ix low (by dsimp only; scalar_tac)

/-- **The implicit X count of a placed instruction is inside the X bank** (up to the cap `MAX_REG + 2`), whatever
operands its function has. -/
theorem placed_implicit_x {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beamc_core.beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    {ix : U32} (implicit : BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix) (small : ix.val ≤ 1026) :
    ix.val ≤ site.state.lay.nx.val := by
  obtain ⟨lo, hi⟩ := placement_in_range site stopAt within
  obtain ⟨info, split, layout, splitFi, readyFi, run, siteLay⟩ := placement_lay site
  have same : split.fi = site.lifted.ready.fi := splitFi.trans readyFi.symm
  rw [siteLay]
  unfold FnLift.compute_layout at run
  obtain ⟨mx, -, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨mx1, my, mf⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have covered : ix.val ≤ mx1.val := compute_layout_loop_implicit loopRun site.bytecode.val ins ix
    (by rw [same]; exact lo) (by rw [same]; exact hi) found implicit
  obtain ⟨cap, capRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have capV : cap.val = 1026 := by
    have e := UScalar.add_equiv beamc_core.beam.MAX_REG 2#u32
    rw [capRun] at e
    simp [beamc_core.beam.MAX_REG] at e
    omega
  obtain ⟨nx, nxRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ny, -, run⟩ := (bind_eq_ok _ _ _).mp run
  have bound : ix.val ≤ nx.val := by
    split at nxRun <;> obtain rfl := (Result.ok_injective nxRun).symm <;> scalar_tac
  split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact bound

/-- **`CALL-ARITY-BELOW` for any Y area.** A placed `call_ext_only Arity Import` inside its block has
its arity inside the X bank: `compute_layout` raises `nx` to every instruction's implicit X count,
which for `call_ext_only` is the arity (`implicit_x`). -/
theorem callArityBelow_frames : LiftF0Sites.CallArityBelow := by
  intro World runtime core _ real lifted folded s t ins n i stop _ site atIns op operands small stopAt within
  have op16 : ins.opcode = 78#u16 := UScalar.eq_of_val_eq (by simpa using op)
  have implicit := ImplicitX.implicit_x_first (n := n) (.inr (.inr (.inr op16))) (by simp [operands])
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  have := placed_implicit_x site stopAt within atIns implicit (by omega)
  omega

/-- **`X-ARGS-BELOW` for any Y area.** The collected X registers are at most the placed
instruction's implicit X count, which `compute_layout` puts inside the X bank. -/
theorem xArgsBelow_frames : LiftF0Sites.XArgsBelow := by
  intro World runtime core _ real lifted folded s t site n ids ins stop ix _ found stopAt within
    implicit le le' _ small
  have := placed_implicit_x site stopAt within found implicit (by omega)
  omega

/-- **The closure register of a placed `call_fun Arity` is inside the X bank** (any Y area):
`compute_layout` raises `nx` past the implicit `Arity + 1`. -/
theorem placed_call_fun_bank {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {s t : BeamcProofs.Spec.FullMachine.Frame}
    (site : LiftMixed.FramePlacement core s t) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beamc_core.beam.BeamInstr} {n : U64}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (op : ins.opcode = 75#u16)
    (args : ins.args.val = [.Unsigned n]) (byte : n.val ≤ 255) :
    n.val < site.state.lay.nx.val := by
  obtain ⟨ix, implicit, ixv⟩ := ImplicitX.implicit_x_call_fun op (by simp [args]) byte
  have := placed_implicit_x site stopAt within found implicit (by omega)
  omega

end BeamcProofs.Top.LiftHopGeneric
