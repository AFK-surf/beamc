/-
The lift of one module, stage by stage, computed by running the extracted functions outside the kernel: used by
`DiffFuzzMain/LiftRunData.lean`, which prints the values a kernel proof about that lift states (`Top/Rt`).
Executable only; nothing here is a proof, and no proof takes a value from here on trust: each is the right-hand side
of an equation the kernel checks.

`scheduled` is the extracted `FnLift.lift_all` up to its last loop, copied: the state the block loop starts from has no
name in the extraction.
-/
import BeamcProofs.DiffFuzz.F0Stages
import BeamcProofs.Sim.BeamToSsa.LiftCfgSim
import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcProofs.Top.FunIndexDef

open BeamcProofs.DiffFuzz.LeanSource

-- What `FnLift` needs beyond the types `F0Stages` derives.
deriving instance Lean.ToJson for BeamcCore.Lift.ssa.lift.Eff
deriving instance Lean.ToJson for BeamcCore.Lift.ssa.lift.Layout
deriving instance Lean.ToJson for BeamcCore.Lift.ssa.lift.FnLift

namespace BeamcProofs.DiffFuzz.LiftStages

open Aeneas Aeneas.Std Result ControlFlow Error
open BeamcCore.Lift BeamcCore.Opt beamc_core
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.DiffFuzz.F0Stages (ok?)

def scheduled
  (self : ssa.lift.FnLift) (input : ssa.lift.LiftInput) :
  Result (Option ssa.lift.FnLift)
  := do
  let nb := alloc.vec.Vec.len self.bstart
  let total ← ssa.lift.Layout.total self.lay
  let i ← lift (UScalar.cast .Usize total)
  let v ←
    alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      ssa.ValId.Insts.CoreCloneClone) self.regs i none
  let (entry, self1) ← ssa.lift.FnLift.new_block { self with regs := v }
  let i1 ← lift (UScalar.cast .Usize self1.fi.arity)
  let params := alloc.vec.Vec.with_capacity ssa.ValId i1
  let (v1, i2, i3, i4, i5, i6, i7, i8, l, v2, v3, v4, v5, v6, v7, v8, v9, v10,
    v11, v12, o, v13, params1) ←
    ssa.lift.FnLift.lift_all_loop0 self1 params 0#u32
  let v14 ← alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone params1
  let i9 ← lift (UScalar.cast .Usize entry)
  let (sb, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      ssa.SsaBlock) v8 i9
  let v15 ← alloc.vec.Vec.resize core.clone.CloneU32 v10 nb ssa.program.NONE
  let v16 := index_mut_back { sb with params := v14 }
  let (v17, i10, fi, l1, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28,
    o1, v29) ←
    ssa.lift.FnLift.lift_all_loop1 v1 i2
      {
        module := i3,
        start := i4,
        info_idx := i5,
        «end» := i6,
        fun_atom := i7,
        arity := i8
      } l v2 v3 v4 v5 v6 v7 v16 v9 v15 v11 v12 o v13 nb total 0#usize
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v24)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v28)
  let s2 := alloc.vec.Vec.deref params1
  let (s3, s4, o2) ← ssa.lift.start_entry s s1 o1 entry s2
  let i11 ← fi.info_idx + 1#usize
  let bi ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code i11
  let ba ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg)
      bi.args 0#usize
  let i12 ← ssa.lift.uval ba
  let entry_lab ← lift (UScalar.cast .U32 i12)
  let v30 := deref_mut_back s3
  let v31 := deref_mut_back1 s4
  let r ←
    ssa.lift.FnLift.target
      {
        new_lits := v17,
        lit_base := i10,
        fi,
        lay := l1,
        bstart := v18,
        bend := v19,
        label_block := v20,
        effs := v21,
        entry_state := v22,
        live := v23,
        blocks := v30,
        val_types := v25,
        ssa_of := v26,
        param_regs := v27,
        regs := v31,
        cur := o2,
        hstack := v29
      } input entry_lab fi.info_idx
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (tb, args) := val
    let (s5, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v30)
    let (s6, o3) ← ssa.lift.finish_jump s5 o2 tb args
    let v32 := deref_mut_back2 s6
    ok (some {
        new_lits := v17,
        lit_base := i10,
        fi,
        lay := l1,
        bstart := v18,
        bend := v19,
        label_block := v20,
        effs := v21,
        entry_state := v22,
        live := v23,
        blocks := v32,
        val_types := v25,
        ssa_of := v26,
        param_regs := v27,
        regs := v31,
        cur := o3,
        hstack := v29
      })
  | core.ops.control_flow.ControlFlow.Break _ => ok none

/-- A module's bytes, as a constant the printer can name. -/
abbrev RawTy := Slice Std.U8

def plain {α : Type} (what : String) (r : Result α) : Except String α :=
  match r.match with
  | .ok a => .ok a
  | .vis _ _ => .error s!"{what}: fail"
  | .div => .error s!"{what}: div"

/-- A stage that returns its new state beside its outcome. -/
def after {σ : Type} (what : String) (r : Result (core.result.Result Unit beamc_core.CompileError × σ)) : Except String σ := do
  match ← plain what r with
  | (.Ok (), s) => .ok s
  | (.Err _, _) => .error s!"{what}: Err"

/-- The states of one function's lift, named, in order. -/
def states (input : ssa.lift.LiftInput) (info : ssa.program.FuncInfo) :
    Except String (List (String × ssa.lift.FnLift)) := do
  let labels ← plain "labels" (alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32)
    (UScalar.cast .Usize input.m.label_count) ssa.program.NONE)
  let split ← after "split_blocks" (ssa.lift.FnLift.split_blocks (LiftFunction.initialState input info labels) input)
  let layout ← plain "compute_layout" (ssa.lift.FnLift.compute_layout split input)
  let effects ← after "compute_effects" (ssa.lift.FnLift.compute_effects layout input)
  let pruned ← after "prune_guard_failures" (ssa.lift.FnLift.prune_guard_failures effects input)
  let handled ← after "handler_analysis" (ssa.lift.FnLift.handler_analysis pruned input)
  let ready ← plain "liveness" (ssa.lift.FnLift.liveness handled)
  let some start ← plain "scheduled" (scheduled ready input) | throw "scheduled: Err"
  let mut out := [("split", split), ("layout", layout), ("effects", effects), ("pruned", pruned),
    ("handled", handled), ("ready", ready), ("scheduled", start)]
  let mut cur := start
  for b in [0:ready.bstart.val.length] do
    if start.ssa_of.val[b]? != some ssa.program.NONE then
      cur ← after s!"lift_block {b}" (ssa.lift.FnLift.lift_block cur input ⟨BitVec.ofNat _ b⟩)
      out := out ++ [(s!"after{b}", cur)]
  let emitted : ssa.lift.FnLift ← after "lift_all" (ssa.lift.FnLift.lift_all ready input)
  if (Lean.toJson emitted).compress != (Lean.toJson cur).compress then
    throw "the block runs do not end in the state of lift_all"
  return out

end BeamcProofs.DiffFuzz.LiftStages
