import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftHopF0AtStop
import BeamcProofs.Top.LiftAllocateHeapSite
import BeamcProofs.Top.LiftM1InitYregs
import BeamcProofs.Top.NarrowStackY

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

/-- `allocate_heap`: the GC safepoint of its heap need after the reset (`LiftB0Heap.allocateHeap_site`);
it never stops. -/
theorem placed_allocateHeap : PlacedOk LiftAdmit.specAllocateHeap := by
  placed_start LiftAdmit.mem_allocateHeap
  obtain ⟨n, hp, k, hargs⟩ := shape
  have e : Frontend.lowerInstruction site.context s.frame.point.pc ins =
      some [.exec (.gcSafepoint hp.val) [] []] := by
    simp only [Frontend.lowerInstruction, op, hargs]; rfl
  rw [e] at ref
  obtain rfl := (Option.some.inj ref).symm
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [LiftHopGeneric.image_gcSafepoint image] at fetched
  refine ⟨fun events s' _ => ?_, fun noNext => ?_⟩
  · have opcode13 : ins.opcode = 13#u16 := UScalar.eq_of_val_eq (by simpa using op)
    obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode13]; with_unfolding_all decide)
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    exact LiftB0Heap.allocateHeap_site site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found opcode13 fetched
      stopAt within offset
  · -- the GC safepoint continues
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]

open FullMachine in
/-- The source image of a nil fill is the fill itself. -/
theorem image_nilFill {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {n : Nat} {dsts : List Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.exec (.nilFill n) [] dsts)) instruction) :
    instruction = .reference (.exec (.nilFill n) [] dsts) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords]

/-- `init_yregs`: the nil fill site (`LiftM1InitYregs.init_yregs_site`); the listed registers are
below `ny` (`RegistersBelow`) and `ny ≤ 1024` (`check_narrow`), so each lowers to `1024 + y`. It never
stops. -/
theorem placed_initYregs : PlacedOk LiftAdmit.specInitYregs := by
  placed_start LiftAdmit.mem_initYregs
  obtain ⟨items, hargs, plain⟩ := shape
  have opcode172 : ins.opcode = 172#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode172]; with_unfolding_all decide)
  -- the listed registers
  have key : ∀ l : List beam.BeamArg, (∀ a ∈ l, ∃ r, a = .YReg r) →
      ∃ ys : List U32, l = ys.map beam.BeamArg.YReg := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons a rest ih =>
      intro h
      obtain ⟨r, rfl⟩ := h a (by simp)
      obtain ⟨ys, hys⟩ := ih (fun b hb => h b (by simp [hb]))
      exact ⟨r :: ys, by simp [hys]⟩
  have listedEx : ∃ ys : List U32, items.val = ys.map beam.BeamArg.YReg := key _ plain
  obtain ⟨ys, listed⟩ := listedEx
  have ranges := LiftM1InitYregs.init_yregs_ranges pi.inputs.below setting site found hargs listed stopAt within
  have nyNarrow := NarrowStackY.nyNarrow_of_narrow setting tailBif.narrow site
  have small : ∀ y ∈ ys, y.val < 1024 := fun y hy => by have := ranges y hy; omega
  have dstsEq : (ys.map beam.BeamArg.YReg).mapM Frontend.yRegister = some (ys.map (fun y => 1024 + y.val)) := by
    clear listed ranges
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      have hy := small y (by simp)
      simp [List.mapM_cons, Frontend.yRegister, hy, ih (fun z hz => small z (by simp [hz]))]
  have e : Frontend.lowerInstruction site.context s.frame.point.pc ins =
      some [.exec (.nilFill (ys.map (fun y => 1024 + y.val)).length) [] (ys.map (fun y => 1024 + y.val))] := by
    have e0 : Frontend.lowerInstruction site.context s.frame.point.pc ins = Option.map (· :: [])
        (do let dsts ← items.val.mapM Frontend.yRegister; return FullBeam.Instr.exec (.nilFill dsts.length) [] dsts) := by
      simp only [Frontend.lowerInstruction, op, hargs]; rfl
    rw [e0, listed, dstsEq]; rfl
  rw [e] at ref
  obtain rfl := (Option.some.inj ref).symm
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  rw [image_nilFill image] at fetched
  refine ⟨fun events s' _ => ?_, fun noNext => ?_⟩
  · have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    exact LiftM1InitYregs.init_yregs_site site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) found op hargs listed fetched
      ranges nyNarrow (NarrowRegisters.xNarrow_of_narrow setting tailBif.narrow site) stopAt within offset
  · -- the nil fill continues
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      simp [FullBeam.exec] at hstep
      repeat' split at hstep
      all_goals simp_all [Prim.eval]

end BeamcProofs.Top.LiftF0Sites
