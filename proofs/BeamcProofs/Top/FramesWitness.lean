/-
R10 witness for the frames switch (U1, F-A): a real framed function of hello88 is in the narrow
fragment. `erl_parse:ret_err/2` (OTP 29.1.2 stdlib `erl_parse.beam`, instructions 1324–1332 of its
`Code` chunk, transcribed as `beam::decode_module` returns them; atom indices 0-based) allocates a
frame of one Y slot, saves `x1` into `y0` across a local call, reads it back and leaves with
`call_last` deallocating that frame:

```
line 104; func_info erl_parse ret_err 2; label 191
allocate 1 2; move x1 y0; line 105; call 1 f210; move y0 x1; call_last 2 f417 1
```

Every instruction is `LiftAdmit.Admitted` (`retErr_admitted`), so `F0Only` with a Y frame is satisfiable
by real code; the certified build's check accepts the same instructions (`narrow_instr`, Rust test
`frames_witness_ret_err`).
-/
import BeamcProofs.Sim.BeamToSsa.LiftAdmit

namespace BeamcProofs.Top.FramesWitness

open Aeneas Aeneas.Std Result
open beamc_core.beam (BeamArg BeamInstr)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

/-- `erl_parse:ret_err/2` as `beam::decode_module` returns it. -/
def retErrCode : List BeamInstr := [
    ⟨153#u16, vec [.Unsigned 104#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 115#u32, .Unsigned 2#u64]⟩,
    ⟨1#u16, vec [.Unsigned 191#u64]⟩,
    ⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 2#u64]⟩,
    ⟨64#u16, vec [.XReg 1#u32, .YReg 0#u32]⟩,
    ⟨153#u16, vec [.Unsigned 105#u64]⟩,
    ⟨4#u16, vec [.Unsigned 1#u64, .Label 210#u32]⟩,
    ⟨64#u16, vec [.YReg 0#u32, .XReg 1#u32]⟩,
    ⟨5#u16, vec [.Unsigned 2#u64, .Label 417#u32, .Unsigned 1#u64]⟩]

open BeamcProofs.Sim.BeamToSsa.LiftAdmit in
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows in
/-- **R10**: every instruction of a real framed hello88 function is admitted (`LiftAdmit.Admitted`,
the shape the certified build's `narrow_instr` establishes, `Narrow.narrow_instr_true`; that the
Rust check accepts these instructions is `ssa::program` test `frames_witness_ret_err`). -/
theorem retErr_admitted : ∀ ins ∈ retErrCode, Admitted ins := by
  intro ins mem
  simp only [retErrCode, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, mem_line, rfl, trivial, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
  · exact ⟨_, mem_funcInfo, rfl, ⟨_, _, 2#u64, rfl, by decide⟩, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
  · exact ⟨_, mem_label, rfl, trivial, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
  · exact ⟨_, mem_allocate, rfl, ⟨1#u64, 2#u64, rfl⟩, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
  · refine ⟨_, mem_move, rfl, ⟨fun a h => ?_, fun a b h => ?_⟩, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
    · simp [vec, alloc.vec.Vec.from] at h; subst h; trivial
    · simp [vec, alloc.vec.Vec.from] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, .inr rfl⟩
  · exact ⟨_, mem_line, rfl, trivial, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
  · exact ⟨_, mem_call, rfl, ⟨1#u64, 210#u32, rfl, by decide⟩, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
  · refine ⟨_, mem_move, rfl, ⟨fun a h => ?_, fun a b h => ?_⟩, by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩
    · simp [vec, alloc.vec.Vec.from] at h; subst h; trivial
    · simp [vec, alloc.vec.Vec.from] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, .inl rfl⟩
  · exact ⟨_, mem_callLast, rfl, ⟨2#u64, 417#u32, 1#u64, rfl, by decide⟩,
      by simp [vec, alloc.vec.Vec.from, F0Arg, F0Leaf]⟩

/-- The witness has a frame: an `allocate` of one Y slot and `move`s to and from `y0`. -/
theorem retErr_framed :
    (⟨12#u16, vec [.Unsigned 1#u64, .Unsigned 2#u64]⟩ : BeamInstr) ∈ retErrCode ∧
      (⟨64#u16, vec [.XReg 1#u32, .YReg 0#u32]⟩ : BeamInstr) ∈ retErrCode ∧
      (⟨64#u16, vec [.YReg 0#u32, .XReg 1#u32]⟩ : BeamInstr) ∈ retErrCode := by
  simp [retErrCode]

end BeamcProofs.Top.FramesWitness
