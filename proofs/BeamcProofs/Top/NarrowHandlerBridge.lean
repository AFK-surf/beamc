import BeamcProofs.Top.NarrowRowsLift
import BeamcProofs.Top.NarrowLiterals
import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding
import BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin

/-!
# Handler-edge bridge for `try`-admitted narrow certified builds

In `#2503`, `try` (`104`), `try_end` (`105`), `try_case` (`106`), `try_case_end` (`107`), and
`raise` (`108`) are admitted in `wideOps`, while `catch` (`62`) remains excluded.

Therefore:
1. No `Certified` instruction has opcode `62` (`certified_ne_catch`).
2. Every row pushed onto the lifter's handler stack has `isCatch = false` (`pushed_not_catch`,
   via `LiftHandlerOrigin.effect_push_origin`).
3. Every trampoline block created by `FnLift.exc_edge` therefore has `row.params = []`,
   `row.instrs = []`, and `row.term = .Jump dst args`, where `dst` is the block of a `try`
   handler label (`exc_edge_try_trampoline`, via `LiftExcEdge.exc_edge_row`).
-/

namespace BeamcProofs.Top.NarrowHandlerBridge

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Sim.BeamToSsa

/-- `catch` (`62`) is not accepted by the narrow certified build (`Admitted` or `wideOps`). -/
theorem certified_ne_catch {ins : beam.BeamInstr} (h : LiftAdmit.Certified ins) :
    ins.opcode ≠ 62#u16 := by
  intro e
  have h0 : LiftAdmit.Admitted ins := h.admitted (by rw [e]; decide)
  have member := h0.opcode_mem
  rw [LiftAdmit.opcodes_eq, e] at member
  exact absurd member (by decide)

/-- In a `Certified` module, every `LiftHandlerOrigin.Pushed` row comes from `try` (`104`),
never `catch` (`62`). -/
theorem pushed_not_catch {m : beam.BeamModule}
    (code : ∀ ins ∈ m.code.val, LiftAdmit.Certified ins)
    {lab : U32} {isCatch : Bool}
    (pushed : LiftHandlerOrigin.Pushed m lab isCatch) :
    isCatch = false := by
  obtain ⟨j, ins, _, atJ, _, kind, _, _⟩ := pushed
  have ne62 := certified_ne_catch (code ins (List.mem_of_getElem? atJ))
  simp [kind, ne62]

/-- Every row pushed on a `Certified` module's handler stack is a `try` row (`isCatch = false`). -/
theorem stack_no_catch {m : beam.BeamModule}
    (code : ∀ ins ∈ m.code.val, LiftAdmit.Certified ins)
    {st : alloc.vec.Vec (U32 × U32 × Bool)}
    (ok : LiftHandlerOrigin.StackPushed m st) :
    ∀ r ∈ st.val, r.2.2 = false :=
  fun r hr => pushed_not_catch code (ok r hr)

/-- On a `Certified` module whose handler stack contains only `Pushed` rows, every exception edge
created by `FnLift.exc_edge` is an empty `try` trampoline jumping to the block of a `try` handler
label (`isCatch = false`). -/
theorem exc_edge_try_trampoline {state after : FnLift} {input : LiftInput} {index : Usize}
    {e : ssa.BlockId}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (pushed : LiftHandlerOrigin.StackPushed input.m state.hstack)
    (run : FnLift.exc_edge state input index = ok (.Ok (some e), after))
    (fits : state.blocks.val.length < 2 ^ 32) :
    ∃ (y lab : U32) (b : Usize) (dst : U32) (args : alloc.vec.Vec ssa.ValId)
      (row : ssa.SsaBlock),
      LiftHandlerOrigin.Pushed input.m lab false ∧
      FnLift.block_of_label state input lab index = ok (.Ok b) ∧
      state.ssa_of.val[b.val]? = some dst ∧ dst ≠ BeamcCore.Lift.ssa.program.NONE ∧
      e.val = state.blocks.val.length ∧ after.cur = state.cur ∧ after.ssa_of = state.ssa_of ∧
      after.hstack = state.hstack ∧
      after.blocks.val = state.blocks.val ++ [row] ∧
      row.instrs.val = [] ∧ row.term = .Jump dst args := by
  obtain ⟨y, lab, isCatch, b, dst, args, row, top, labelled, dstAt, present,
    rawEq, cur, numbers, stack, blocks, term, _, tryRow⟩ :=
    LiftExcEdge.exc_edge_row run fits
  have mem : (y, lab, isCatch) ∈ state.hstack.val := List.mem_of_getLast? top
  have isTry : isCatch = false := stack_no_catch code pushed _ mem
  subst isTry
  exact ⟨y, lab, b, dst, args, row, pushed _ mem, labelled, dstAt, present,
    rawEq, cur, numbers, stack, blocks, tryRow rfl, term⟩

/-- A trampoline row (`params = []`, `instrs = []`, `term = .Jump dst _`) whose target block
`dst` starts with `GetException` is recognized by `CoreToFullSsa.handlerAt` as `.tryHandler`. -/
theorem handlerAt_of_try_trampoline {f : ssa.SsaFunction} {e dst : ssa.BlockId}
    {row land : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    {d : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr}
    (rowAt : f.blocks.val[e.val]? = some row)
    (rowInstrs : row.instrs.val = [])
    (rowTerm : row.term = .Jump dst args)
    (landAt : f.blocks.val[dst.val]? = some land)
    (landInstrs : land.instrs.val = .Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: rest) :
    BeamcProofs.Opt.Extracted.CoreToFullSsa.handlerAt f e = some .tryHandler := by
  simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.handlerAt,
    BeamcProofs.Opt.Extracted.CoreToFullSsa.afterReductionHeader,
    rowAt, rowInstrs, rowTerm, landAt, landInstrs]

end BeamcProofs.Top.NarrowHandlerBridge
