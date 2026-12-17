import BeamcProofs.Top.LiftB0Apply
import BeamcProofs.Top.LiftHopF0EntryLift

/-! # `APPLY-TAIL-F0`: the narrow external tail call lowered to `apply`

A placed `call_ext_only` (78) or `call_ext_last` (8) whose import the lifter resolves to
`Callee::Apply m f` (a name outside the program, an override or a deferred module) materializes the
two atoms and closes the row with `TailCallApply`. `Top/LiftB0Apply` (LV, #1529) proves the site from
its cursor (`ApplyTailCursor`) and the named row `APPLY-CALLEE-AGREE` (V5's link contract, where the
call goes). This file fills the cursor at an F0 placement:

* the rows and function ids fit (`PlacementFits`, `UniqueIds`);
* the value count leaves room for the two atoms: the dispatch allocates two values, and the lift's
  values fit `u32` (`LinkedLift.emitsIn_kept`, `EntryTypesF0`);
* the call reads its arguments inside the X bank (given by the call family, `CALL-ARITY-BELOW`).

The site takes `APPLY-CALLEE-AGREE` at the program's agreeing pairs (`LiftF0Sites.ApplyCallees`).
The narrow build gives it vacuously (no `callApply` row, `F0NoApply`); the switch that admits `apply`
gives it from the named input `ApplyCalleeF0` (owner V5) and adds that input to the closure. The
observation does not see the target's `evApply` (`eraseInternalEvents`), so a fallback needs none
of the former `FallbackFree` premise, now replaced by `eraseInternalEvents`. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Opt.Extracted
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open private new_value_id from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

/-- **Named input `APPLY-CALLEE-AGREE` on F0 (owner V5; `LiftMixed.ApplyCalleeAgree`)**, for the switch
that admits `apply`: every agreeing pair of an F0 program satisfies `LiftF0Sites.ApplyCallees`. The
narrow build does not need it (`LiftF0Sites.applyCallees_of_noApply`). -/
def ApplyCalleeF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World),
    Setting runtime core real lifted folded → F0Only real → LiftF0Sites.ApplyCallees runtime core lifted folded entry

/-- The `apply` call target allocates the two atom values: the dispatch's state has two more value
types than the placement's. -/
theorem apply_tail_values {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {n i : U64} {ma fa : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 8#u16 ∨ ins.opcode = 78#u16)
    (a0 : ins.args.val[0]? = some (.Unsigned n)) (a1 : ins.args.val[1]? = some (.Unsigned i))
    (imported : FnLift.import state input (.Unsigned i) = ok (.Apply ma fa))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after))
    {current : U32} {row : ssa.SsaBlock} (active : state.cur = some current)
    (rowAt : state.blocks.val[current.val]? = some row) :
    after.val_types.val.length = state.val_types.val.length + 2 := by
  obtain ⟨ids, callee, ⟨target, resolved⟩, readArgs, imported', selected⟩ :=
    LiftB0Apply.tail_ext_run found opcode a0 a1 run
  rw [imported] at imported'
  obtain rfl := Result.ok_injective imported'
  obtain ⟨mv, fv, s1, s2, s3, rfl, freshMod, emitMod, freshFun, emitFun⟩ :=
    LiftB0Apply.call_target_apply_shape selected
  have l1 := (new_value_id freshMod).1
  obtain ⟨f2, b2⟩ := LiftLiteral.emit_fields emitMod
  have l3 := (new_value_id freshFun).1
  obtain ⟨f4, b4⟩ := LiftLiteral.emit_fields emitFun
  have t2 : s2.val_types = s1.val_types := by rw [f2]
  have t4 : resolved.val_types = s3.val_types := by rw [f4]
  have c1 : s1.cur = some current := by rw [LiftRegisters.value_allocation_shape freshMod]; exact active
  have c2 : s2.cur = some current := by rw [f2]; exact c1
  have c3 : s3.cur = some current := by rw [LiftRegisters.value_allocation_shape freshFun]; exact c2
  have c4 : resolved.cur = some current := by rw [f4]; exact c3
  rw [c1] at b2
  rw [c3] at b4
  obtain ⟨o2, i2, found2, upd2, app2⟩ := b2
  obtain ⟨o4, i4, found4, upd4, app4⟩ := b4
  have inside : current.val < resolved.blocks.val.length := by
    rw [upd4, List.length_set]
    exact (List.getElem?_eq_some_iff.mp found4).1
  obtain ⟨after', ran, _, _, types⟩ := LiftCall.external_tail_dispatch state resolved input index block found
    opcode a0 a1 readArgs imported selected c4 (List.getElem?_eq_getElem inside)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans ran))
  rw [types, t4, l3, t2, l1]

/-- **`APPLY-TAIL-F0`, proved** from the narrow rows' fit, with `APPLY-CALLEE-AGREE` at the agreeing pairs (`ApplyCallees`) as the site's input. -/
theorem applyTailF0 (unique : UniqueIds) (fits : PlacementFits) (types : EntryTypesF0) :
    LiftF0Sites.ApplyTailSiteF0 := by
  intro World runtime core _ real lifted folded entry s t s' events site ins n i ma fa stop setting allowed
    callees reached agree found opcode a0 a1 byte xBank stopAt within imported fetched step
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have grown := apply_tail_values found opcode a0 a1 imported dispatch site.active site.prefixAt
  have valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32 := by
    obtain ⟨_, _, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
    have kept := (site.lifted.emitsIn_kept emission).1.length_le
    have total := types site.lifted
    have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
    rw [hmax] at total
    omega
  let cursor : LiftB0Apply.ApplyTailCursor folded lifted (s := s) (t := t) site :=
    { external := linkExternal real.link
      funIndex := real.funTable
      projected := setting.links
      uniqueFunctionIds := unique core real
      fits := fits runtime core real lifted folded s.frame t.frame setting site
      valuesFit := valuesFit
      ins := ins
      arity := n
      importIndex := i
      m := ma
      f := fa
      bytecode := found
      opcode := opcode
      arityArg := a0
      importArg := a1
      imported := imported
      byte := byte
      sourceAt := fetched
      stop := stop
      stopAt := stopAt
      within := within
      xBank := xBank }
  obtain ⟨ready, modOp, funOp, operands, values, pre, targetAt, sourceRead, targetRead, mRead, fRead⟩ :=
    cursor.placed step
  exact ⟨none, .placed site (.applyCall cursor.sourceAt pre targetAt sourceRead targetRead mRead fRead agree
    (callees s t ready ma.val fa.val _ _ values modOp funOp operands .tail reached agree pre fetched sourceRead
      targetAt targetRead mRead fRead))⟩

end BeamcProofs.Top.LiftHopGeneric
