import BeamcProofs.Top.F0.RunData
import BeamcProofs.Sim.BeamToSsa.LiftF0Rows
import BeamcProofs.Abi

/-!
# The F0 lift premise on the F0 sample

`LiftF0Rows.lift_function_f0` (and its corollaries `_no_raise`, `_terms`, `_rows`) takes the
premise `F0Function m info` for the function it lifts. This file instantiates it on the module of
the F0 sample, `RunData.stF0` (`tests/fixtures/f0/f0.beam`), for each of its three functions.

* `f0_module`: the sample has one module; its opcodes are `f0Ops` and its `move` sources
  are `f0MoveSrcs` (by `rfl` on the generated data).
* `f0_function`: every function placed as `scan_functions` and `lift_prepare` place them
  (`f0Infos`: `(start, info_idx, end)` = `(0, 2, 6)`, `(6, 8, 12)`, `(12, 14, 19)`) is an
  `F0Function`.
* `f0_shape`: the `shape` premise of `lift_function_f0` for any function table whose rows are
  placed by `f0Infos` in module 0.

The function table itself (`ctx.funcs` of `lift_prepare stF0.beam`) is not computed in the kernel:
`f0Infos` restates the placement `crates/beamc-core/src/ssa/program.rs` gives (`scan_functions`:
`start` is the label before the `line` rows that precede `func_info`; `end` is the next
function's `start`, or the last code index, `int_code_end`). That table is part of the
`F0-RUN-TRACE` run (`Top/F0/RunTrace.lean`), with the same status as the rest of `RunData`.
-/

namespace BeamcProofs.Top.F0.LiftShape

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (F0Function F0Instr F0Opcodes F0Src)
open BeamcProofs.Sim.BeamToSsa.LiftF0Split (opAt)
open RunData

/-- The opcodes of the F0 sample's code. -/
def f0Ops : List U16 :=
  [1#u16, 153#u16, 2#u16, 1#u16, 64#u16, 19#u16,
   1#u16, 153#u16, 2#u16, 1#u16, 64#u16, 78#u16,
   1#u16, 153#u16, 2#u16, 1#u16, 64#u16, 64#u16, 78#u16, 3#u16]

/-- The source of a `move`. -/
def moveSrc (ins : _root_.beamc_core.beam.BeamInstr) : Option _root_.beamc_core.beam.BeamArg :=
  if ins.opcode = 64#u16 then ins.args.val[0]? else none

/-- The sources of the F0 sample's `move`s. -/
def f0MoveSrcs : List _root_.beamc_core.beam.BeamArg :=
  [.LiteralInt 42#i64, .Atom 0#u32, .XReg 0#u32, .Atom 0#u32]

/-- The placements `(start, info_idx, end)` of the F0 sample's functions. -/
def f0Infos : List (Nat × Nat × Nat) := [(0, 2, 6), (6, 8, 12), (12, 14, 19)]

theorem f0_module : ∃ m, stF0.beam.modules.val = [m] ∧ m.code.val.map (·.opcode) = f0Ops ∧
    m.code.val.filterMap moveSrc = f0MoveSrcs :=
  ⟨_, rfl, rfl, rfl⟩

private theorem ops_f0 : ∀ o ∈ f0Ops, o.val ∈ F0Opcodes := by decide

private theorem labels_at : ∀ p, p < 20 → f0Ops[p]? = some 1#u16 →
    p = 0 ∨ p = 3 ∨ p = 6 ∨ p = 9 ∨ p = 12 ∨ p = 15 := by decide

private theorem infos_at : ∀ p, p < 20 → f0Ops[p]? = some 2#u16 → p = 2 ∨ p = 8 ∨ p = 14 := by
  decide

private theorem ops_length : f0Ops.length = 20 := rfl

private theorem small_42 : ssa.program.small_fits 42#i64 = ok true := by
  have spec := BeamcProofs.Abi.encode_small_spec 42#i64
  have range : BeamcProofs.Abi.smallMin ≤ (42#i64).val ∧ (42#i64).val ≤ BeamcProofs.Abi.smallMax := by
    unfold BeamcProofs.Abi.smallMin BeamcProofs.Abi.smallMax
    decide
  split at spec
  · obtain ⟨t, encoded, -⟩ := spec
    simp [ssa.program.small_fits, encoded]
  · exact absurd range ‹_›

/-- Every function of the F0 sample's module, placed as `f0Infos` says, is an F0 function. -/
theorem f0_function {m : _root_.beamc_core.beam.BeamModule}
    (ops : m.code.val.map (·.opcode) = f0Ops) (moves : m.code.val.filterMap moveSrc = f0MoveSrcs)
    (info : ssa.program.FuncInfo)
    (placed : (info.start.val, info.info_idx.val, info.end.val) ∈ f0Infos) :
    F0Function m info := by
  have opAt_eq : ∀ p, opAt m.code p = f0Ops[p]? := fun p => by
    simp only [opAt, ← ops, List.getElem?_map]
  have none_of_large : ∀ p, 20 ≤ p → f0Ops[p]? = none := fun p large =>
    List.getElem?_eq_none (by rw [ops_length]; exact large)
  have where_ : (info.start.val = 0 ∧ info.info_idx.val = 2 ∧ info.end.val = 6) ∨
      (info.start.val = 6 ∧ info.info_idx.val = 8 ∧ info.end.val = 12) ∨
      (info.start.val = 12 ∧ info.info_idx.val = 14 ∧ info.end.val = 19) := by
    simpa [f0Infos] using placed
  refine ⟨?code, ?noLabel, ?entryLabel, ?order, ?fits, ?infoOnly⟩
  case code =>
    intro ins mem
    refine ⟨ops_f0 _ (ops ▸ List.mem_map_of_mem mem), fun move a first => ?_⟩
    have src : moveSrc ins = some a := by simp [moveSrc, move, first]
    have listed : a ∈ f0MoveSrcs := moves ▸ List.mem_filterMap.mpr ⟨ins, mem, src⟩
    simp only [f0MoveSrcs, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact small_42
    all_goals trivial
  case noLabel =>
    intro p after upTo label
    rw [opAt_eq] at label
    unfold beam.opcodes.OP_LABEL at label
    have small : p < 20 := by
      by_contra large
      rw [none_of_large p (by omega)] at label
      cases label
    have := labels_at p small label
    omega
  case entryLabel =>
    rw [opAt_eq]
    unfold beam.opcodes.OP_LABEL
    rcases where_ with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> rfl
  case order => omega
  case fits => omega
  case infoOnly =>
    intro i ins lo hi found isInfo
    have atOps : f0Ops[i]? = some 2#u16 := by
      rw [← ops, List.getElem?_map, found]
      simp [isInfo]
    have small : i < 20 := by
      by_contra large
      rw [none_of_large i (by omega)] at atOps
      cases atOps
    have := infos_at i small atOps
    omega

/-- The `shape` premise of `LiftF0Rows.lift_function_f0` on the F0 sample, for a function table
whose rows lie in module 0 at the placements `f0Infos`. -/
theorem f0_shape {ctx : ssa.program.ProgCtx} {fid : ssa.FuncId}
    (table : ∀ info ∈ ctx.funcs.val,
      info.module.val = 0 ∧ (info.start.val, info.info_idx.val, info.end.val) ∈ f0Infos) :
    ∀ info m, ctx.funcs.val[fid.val]? = some info → stF0.beam.modules.val[info.module.val]? = some m →
      F0Function m info := by
  intro info m atInfo atModule
  obtain ⟨module0, placed⟩ := table info (List.mem_of_getElem? atInfo)
  obtain ⟨_, single, ops, moves⟩ := f0_module
  rw [single, module0] at atModule
  cases atModule
  exact f0_function ops moves info placed

end BeamcProofs.Top.F0.LiftShape
