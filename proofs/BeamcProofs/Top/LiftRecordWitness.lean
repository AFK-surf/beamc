import BeamcProofs.Top.LiftRecordProgram
import BeamcProofs.Top.LiftTupleSetFamily

/-! # R10 witness for the F4 instructions

The whole code of this module, compiled by OTP 29.1.2's `erlc` and decoded by `beam::decode_module` (atom
and literal indices 0-based, literal 0 is `{nr_a, pt}`, a record another module exports):

```
-module(nr_b).
-export([mk/1, get/1, upd/2]).
mk(X) -> #nr_a:pt{x = X}.
get(P) -> P#nr_a:pt.x.
upd(P, Y) -> P#nr_a:pt{y = Y}.
```

It has a `{M, N}` creation and an update (189) and a `{M, N}` field read (191). Its instructions meet the
bytecode conditions of `RecordProgram` (`records_bytecode`). The source is ours: the libraries of OTP 29.1.2
contain none of 67, 189 and 191. `tuple_set_ok` is one `set_tuple_element` written by hand, since that
`erlc` was not seen to emit any.

This says that the bytecode conditions are satisfiable. It does not build a `RealLift`, and says nothing of
`RecordProgram`'s conditions on placements (`layouts`, `external`, `notTry`).
-/

namespace BeamcProofs.Top.LiftRecordWitness

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr)
open BeamcProofs.Top.LiftRecordProgram
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LayoutNarrow

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

@[simp] private theorem vec_val (xs : List α) (fits : xs.length ≤ Usize.max) : (vec xs fits).val = xs := by
  show (Slice.from xs fits).val = xs
  rw [Slice.from_val]

/-- The code of `nr_b`. -/
def recordCode : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 1#u64]⟩,
    ⟨153#u16, vec [.Unsigned 1#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 2#u64]⟩,
    ⟨189#u16, vec [.Label 0#u32, .LiteralRef 0#u32, .Nil, .XReg 0#u32, .Unsigned 1#u64,
      .List (vec [.Atom 2#u32, .XReg 0#u32])]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 3#u64]⟩,
    ⟨153#u16, vec [.Unsigned 2#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 3#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 4#u64]⟩,
    ⟨191#u16, vec [.Label 0#u32, .XReg 0#u32, .LiteralRef 0#u32, .Atom 2#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 5#u64]⟩,
    ⟨153#u16, vec [.Unsigned 3#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 4#u32, .Unsigned 2#u64]⟩,
    ⟨1#u16, vec [.Unsigned 6#u64]⟩,
    ⟨186#u16, vec [.Label 7#u32, .XReg 0#u32]⟩,
    ⟨187#u16, vec [.Label 7#u32, .TypedReg 0#u32 false 1#u32, .Atom 5#u32, .Atom 6#u32]⟩,
    ⟨190#u16, vec [.Label 7#u32, .XReg 0#u32, .Atom 7#u32]⟩,
    ⟨189#u16, vec [.Label 0#u32, .LiteralRef 0#u32, .XReg 0#u32, .XReg 0#u32, .Unsigned 2#u64,
      .List (vec [.Atom 8#u32, .XReg 1#u32])]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 7#u64]⟩,
    ⟨180#u16, vec [.XReg 0#u32]⟩,
    ⟨1#u16, vec [.Unsigned 8#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 9#u32, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 9#u64]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 1#u64, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 10#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 9#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 11#u64]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .XReg 1#u32]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 2#u64, .Unsigned 1#u64]⟩,
    ⟨3#u16, vec []⟩]

/-- One literal instruction inside the register files. -/
local macro "in_files" : tactic => `(tactic|
  (refine ⟨by simp [XBelow, XFlat], ?_, by simp [YBelow, YFlat], ?_⟩
   · intro ix run
     simp [BeamcCore.Lift.ssa.lift.implicit_x, BeamcCore.Lift.ssa.lift.uval, alloc.vec.Vec.is_empty,
       alloc.vec.Vec.index_usize, alloc.vec.Vec.index_slice_index] at run
     first
       | (rw [← Result.ok_injective (show (ok 0#u32 : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok 1#u32 : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 0#u64) : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 1#u64) : Result U32) = ok ix from run)]; decide)
       | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 2#u64) : Result U32) = ok ix from run)]; decide)
       | (split at run <;> first
           | (exfalso; rename_i h; revert h; decide)
           | (rw [← Result.ok_injective run]; decide)
           | (rw [← Result.ok_injective run]; simp; done)
           | (cases run; done)
           | (exfalso; simp_all; done))
   · intro op
     simp [beamc_core.beam.opcodes.OP_ALLOCATE, beamc_core.beam.opcodes.OP_ALLOCATE_ZERO,
       beamc_core.beam.opcodes.OP_ALLOCATE_HEAP, beamc_core.beam.opcodes.OP_ALLOCATE_HEAP_ZERO] at op))

theorem record_ok : ∀ ins ∈ recordCode, InstrInFiles ins ∧ ∀ r isY ty, .TypedReg r isY ty ∉ recordDsts ins := by
  intro ins mem
  simp only [recordCode, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by in_files, by simp [recordDsts]⟩

/-- **R10**: a program whose modules carry this code, and no native record literal, meets every bytecode
condition of `RecordProgram`. -/
theorem records_bytecode {prog : BeamcCore.Lift.beam.BeamProgram} (few : prog.modules.val.length ≤ 2 ^ 32 - 1)
    (code : ∀ m ∈ prog.modules.val, m.code.val = recordCode)
    (recordFree : BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.RecordFreeLiterals prog) :
    PlainBytecode prog ∧
      ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, ∀ r isY ty, .TypedReg r isY ty ∉ recordDsts ins := by
  refine ⟨⟨few, fun m member => ?_, recordFree, fun m member ins found => ?_⟩, fun m member ins found => ?_⟩
  · rw [code m member]
    simp only [recordCode, List.length_cons, List.length_nil]
    scalar_tac
  · exact (record_ok ins (by rw [← code m member]; exact found)).1
  · exact (record_ok ins (by rw [← code m member]; exact found)).2

/-- The witness has both instructions with a literal id. -/
theorem records_present :
    (∃ ins ∈ recordCode, ins.opcode.val = 189 ∧ ins.args.val[1]? = some (.LiteralRef 0#u32)) ∧
      ∃ ins ∈ recordCode, ins.opcode.val = 191 ∧ ins.args.val[2]? = some (.LiteralRef 0#u32) := by
  constructor <;> simp [recordCode]

/-- `set_tuple_element x0 x1 1` meets the conditions of `TupleSetProgram`. -/
theorem tuple_set_ok :
    let ins : BeamInstr := ⟨67#u16, vec [.XReg 0#u32, .XReg 1#u32, .Unsigned 1#u64]⟩
    InstrInFiles ins ∧ (∀ dst, ins.args.val[1]? = some dst → ∀ r isY ty, dst ≠ .TypedReg r isY ty) ∧
      ∀ index : U64, ins.args.val[2]? = some (.Unsigned index) → index.val ≤ U32.max := by
  refine ⟨by in_files, ?_, ?_⟩
  · intro dst at_ r isY ty
    simp at at_
    subst at_
    simp
  · intro index at_
    simp at at_
    subst at_
    scalar_tac

end BeamcProofs.Top.LiftRecordWitness
