import BeamcProofs.Top.LiftFloatFamilySites

/-! # R10 witness for the F3 float instructions

`inet_dns:decode_loc_altitude/1` (OTP 29.1.2 kernel `inet_dns.beam`, one of the 34 functions of stdlib
and kernel with float instructions), as `beam::decode_module` returns it (atom and literal indices
0-based):

```
label 695; line; func_info inet_dns decode_loc_altitude 1; label 696; line
gc_bif2 '-' {tr,x0} 10000000 x0; fconv {tr,x0} fr0; fmove {literal,100.0} fr1; fdiv fr0 fr1 fr0
test_heap {alloc,[{words,0},{floats,1},{funs,0}]} 0; fmove fr0 x0; return
```

It has a conversion, a float literal into a float register, an arithmetic row and a store (no
`fnegate`, and `fdiv` stands for the four binary opcodes). Its instructions
meet the conditions, so `FloatBytecode` holds of a program made of it (`altitude_bytecode`). This says
that the bytecode conditions are satisfiable by real float code; it does not build a `RealLift`.
-/

namespace BeamcProofs.Top.LiftFloatWitness

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr)
open BeamcProofs.Top.LiftFloatFamilySites
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LayoutNarrow

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

@[simp] private theorem vec_val (xs : List α) (fits : xs.length ≤ Usize.max) : (vec xs fits).val = xs := by
  show (Slice.from xs fits).val = xs
  rw [Slice.from_val]

/-- `inet_dns:decode_loc_altitude/1`. -/
def altitudeCode : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 695#u64]⟩,
    ⟨153#u16, vec [.Unsigned 365#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 184#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 696#u64]⟩,
    ⟨153#u16, vec [.Unsigned 366#u64]⟩,
    ⟨125#u16, vec [.Label 0#u32, .Unsigned 1#u64, .Unsigned 5#u64, .TypedReg 0#u32 false 35#u32,
      .LiteralInt 10000000#i64, .XReg 0#u32]⟩,
    ⟨97#u16, vec [.TypedReg 0#u32 false 38#u32, .FReg 0#u32]⟩,
    ⟨96#u16, vec [.LiteralRef 12#u32, .FReg 1#u32]⟩,
    ⟨101#u16, vec [.Label 0#u32, .FReg 0#u32, .FReg 1#u32, .FReg 0#u32]⟩,
    ⟨16#u16, vec [.AllocList (vec [(0#u32, 0#u32), (1#u32, 1#u32), (2#u32, 0#u32)]), .Unsigned 0#u64]⟩,
    ⟨96#u16, vec [.FReg 0#u32, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩]

/-- **R10**: every instruction of a real float function meets the bytecode conditions. -/
theorem altitude_ok : ∀ ins ∈ altitudeCode, InstrInFiles ins ∧
    (ins.opcode.val = 96 → ∀ src x isY ty, ins.args.val ≠ [src, .TypedReg x isY ty]) := by
  intro ins mem
  simp only [altitudeCode, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨⟨by simp [XBelow], ?_, by simp [YBelow], ?_⟩, ?_⟩
    · intro ix run
      simp [BeamcCore.Lift.ssa.lift.implicit_x, BeamcCore.Lift.ssa.lift.uval, alloc.vec.Vec.is_empty,
        alloc.vec.Vec.index_usize, alloc.vec.Vec.index_slice_index] at run
      first
        | (rw [← Result.ok_injective (show (ok 0#u32 : Result U32) = ok ix from run)]; decide)
        | (rw [← Result.ok_injective (show (ok 1#u32 : Result U32) = ok ix from run)]; decide)
        | (rw [← Result.ok_injective (show (ok (UScalar.cast .U32 1#u64) : Result U32) = ok ix from run)]; decide)
        | (split at run <;> first
            | (exfalso; rename_i h; revert h; decide)
            | (rw [← Result.ok_injective run]; decide)
            | (rw [← Result.ok_injective run]; simp; done)
            | (cases run; done)
            | (exfalso; simp_all; done))
    · intro op
      simp [beamc_core.beam.opcodes.OP_ALLOCATE, beamc_core.beam.opcodes.OP_ALLOCATE_ZERO,
        beamc_core.beam.opcodes.OP_ALLOCATE_HEAP, beamc_core.beam.opcodes.OP_ALLOCATE_HEAP_ZERO] at op
    · simp

/-- **`FloatBytecode` is satisfiable by real float code**: a program whose modules carry only this
function's instructions, and no native record literal, meets it. -/
theorem altitude_bytecode {prog : BeamcCore.Lift.beam.BeamProgram} (few : prog.modules.val.length ≤ 2 ^ 32 - 1)
    (code : ∀ m ∈ prog.modules.val, m.code.val = altitudeCode)
    (recordFree : BeamcProofs.Sim.BeamToSsa.LiftLiteralValue.RecordFreeLiterals prog) : FloatBytecode prog where
  modulesFit := few
  codeFits := fun m member => by rw [code m member]; simp only [altitudeCode, List.length_cons, List.length_nil]; scalar_tac
  recordFree := recordFree
  registers := fun m member ins found => (altitude_ok ins (by rw [← code m member]; exact found)).1
  plainStores := fun m member ins found => (altitude_ok ins (by rw [← code m member]; exact found)).2

/-- The witness has a float instruction of each kind it names. -/
theorem altitude_float :
    (⟨97#u16, vec [.TypedReg 0#u32 false 38#u32, .FReg 0#u32]⟩ : BeamInstr) ∈ altitudeCode ∧
      (⟨96#u16, vec [.LiteralRef 12#u32, .FReg 1#u32]⟩ : BeamInstr) ∈ altitudeCode ∧
      (⟨101#u16, vec [.Label 0#u32, .FReg 0#u32, .FReg 1#u32, .FReg 0#u32]⟩ : BeamInstr) ∈ altitudeCode ∧
      (⟨96#u16, vec [.FReg 0#u32, .XReg 0#u32]⟩ : BeamInstr) ∈ altitudeCode := by
  simp [altitudeCode]

end BeamcProofs.Top.LiftFloatWitness
