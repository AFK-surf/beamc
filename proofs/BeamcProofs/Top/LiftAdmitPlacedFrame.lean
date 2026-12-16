import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftHopF0AtStop

/-! **The `placed` field for the frame opcodes** (frames U1, E1; F-A's split 12-16): `allocate` (12)
and `deallocate` (18) are the register reset site (`RegisterStepSite.reset`: the lifter drops every
y binding, `kill_y`; the source is inert, `jump (pc + 1)`), and never stop. -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- **A placed frame reset** (`allocate` / `deallocate`): the source fetches `jump (pc + 1)` and the
placement stands inside its block on the instruction, so it is the register reset site. -/
theorem frame_reset_site {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (site : FramePlacement core s.frame t.frame) {ins : beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 12#u16 ∨ ins.opcode = 18#u16)
    (fetched : folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1)))) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  have notLabel : ins.opcode ≠ beamc_core.beam.opcodes.OP_LABEL := by
    rcases opcode with h | h <;> (rw [h]; with_unfolding_all decide)
  have within := site.before_stop_of_not_label stopAt found notLabel
  obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
  have offsets := moduleContext_offsets ctxRun
  have member := placement_module_mem setting site
  have codeF0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftAdmit.Admitted ins := allowed _ member
  have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
    (List.getElem?_eq_some_iff.mp found).1
  have pcEq : s.frame.point.pc = site.bytecode.val := by
    have pc := site.sourcePc
    rw [offsets, f0_offsets codeF0 (by omega)] at pc
    exact (Option.some.inj pc).symm
  have next : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := by
    rw [offsets, f0_offsets codeF0 (by omega), pcEq]
  exact ⟨some 0, .placed site (.registers (.reset found opcode fetched stopAt within next))⟩

set_option hygiene false in
/-- The common body of `allocate` and `deallocate`. -/
local macro "frame_reset_case" opcode:term : tactic => `(tactic| (
  obtain rfl := lowered_frame_inert (by simp [op]) ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  obtain rfl := sourceImage_jump image
  refine ⟨fun _ _ _ => frame_reset_site setting allowed site found $opcode fetched, fun noNext => ?_⟩
  jump_never_stops))

/-- `allocate`: the register reset site; it never stops. -/
theorem placed_allocate : PlacedOk LiftAdmit.specAllocate := by
  placed_start LiftAdmit.mem_allocate
  frame_reset_case (.inl (UScalar.eq_of_val_eq (by rw [op]; rfl)))

/-- `deallocate`: the register reset site; it never stops. -/
theorem placed_deallocate : PlacedOk LiftAdmit.specDeallocate := by
  placed_start LiftAdmit.mem_deallocate
  frame_reset_case (.inr (UScalar.eq_of_val_eq (by rw [op]; rfl)))

end BeamcProofs.Top.LiftF0Sites
