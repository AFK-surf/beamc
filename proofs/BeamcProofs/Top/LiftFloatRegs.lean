import BeamcProofs.Top.LiftPrimDispatchSites
import BeamcProofs.Top.LiftF0Sites

/-!
**The F register bank at a frame placement (M1 floats, lift side).**

The lifter places float register `fr{i}` at compiler slot `nx + ny + i` (`FnLift.rid`); the
reference machine reads it at `2049 + i` (`Frontend.floatRegister`). `RegistersAgree` relates the
two (`f_agree`, `f_defined`). This file gives the lifter's float reads and writes on that bank and
the successor `FrameSite` after a primitive whose result goes to a float register:

* `read_f_register`, `write_f_register`: `read_f` / `write` on `.FReg i` in range read or bind the
  slot and change nothing else.
* `FloatReg`: an F register in the layout's range.
* `registers_write_fresh_f`, `FramePlacement.prim_write_successor_f`: the F-bank counterparts of
  `LiftPrimDispatchSites.registers_write_fresh` / `prim_write_successor`.
-/

namespace BeamcProofs.Top.LiftFloatRegs

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized)
open BeamcProofs.Top.LiftReadPrefix (RegistersBelow)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

/-- An F register inside the layout: its lifter slot and its reference slot. -/
structure FloatReg (state : FnLift) (r : U32) : Prop where
  inside : r.val < state.lay.nf.val

/-- The lifter slot of `.FReg r`. -/
def fslot (state : FnLift) (r : U32) : Nat := state.lay.nx.val + state.lay.ny.val + r.val

/-- `rid` of an F register in a sized layout. -/
theorem rid_f {state : FnLift} {r : U32} (sized : RegistersSized state) (range : FloatReg state r) :
    ∃ slot : U32, FnLift.rid state (.FReg r) = ok (some slot) ∧ slot.val = fslot state r := by
  have total := sized.2
  have width := sized.1
  have inside := range.inside
  obtain ⟨b, bRun, bVal⟩ := BeamcProofs.uadd_ok state.lay.nx state.lay.ny (by
    simp only [UScalar.max_UScalarTy_U32_eq] at total ⊢; omega)
  obtain ⟨slot, slotRun, slotVal⟩ := BeamcProofs.uadd_ok b r (by
    simp only [UScalar.max_UScalarTy_U32_eq] at total ⊢; omega)
  refine ⟨slot, ?_, ?_⟩
  · simp only [FnLift.rid, bRun, slotRun, bind_ok]
  · rw [slotVal, bVal]; rfl

theorem fslot_inside {state : FnLift} {r : U32} (sized : RegistersSized state) (range : FloatReg state r) :
    fslot state r < state.regs.val.length := by
  have := range.inside
  rw [sized.1]; unfold fslot; omega

/-- Reading a bound F register yields its SSA name and changes nothing. -/
theorem read_f_register {state : FnLift} {input : LiftInput} {index : Usize} {r : U32} {id : ssa.ValId}
    (sized : RegistersSized state) (range : FloatReg state r)
    (binding : state.regs.val[fslot state r]? = some (some id)) :
    FnLift.read_f state input (.FReg r) index = ok (.Ok id, state) := by
  obtain ⟨slot, ridRun, slotVal⟩ := rid_f sized range
  rw [← slotVal] at binding
  simp only [FnLift.read_f, ridRun, bind_ok, LiftRegisters.read_register state input index binding]

/-- Writing an F register in range binds its slot and changes nothing else. -/
theorem write_f_register {state after : FnLift} {input : LiftInput} {index : Usize} {r : U32}
    {id : ssa.ValId} (sized : RegistersSized state) (range : FloatReg state r)
    (run : FnLift.write state input (.FReg r) id index = ok (.Ok (), after)) :
    after = { state with regs := after.regs } ∧
      after.regs.val = state.regs.val.set (fslot state r) (some id) := by
  obtain ⟨slot, ridRun, slotVal⟩ := rid_f sized range
  have inside : slot.val < state.regs.val.length := slotVal ▸ fslot_inside sized range
  obtain ⟨updated, write, shape⟩ :=
    LiftEmission.write_register_binding (alloc.vec.Vec.deref state.regs) slot id (by
      simpa only [BeamcProofs.Ssa.deref_val] using inside)
  have dereferenced : alloc.vec.Vec.deref state.regs = state.regs.slice := by
    apply Slice.ext
    exact BeamcProofs.Ssa.deref_val state.regs
  rw [dereferenced] at write
  have eq : FnLift.write state input (.FReg r) id index = ok (.Ok (), { state with regs := ⟨updated⟩ }) := by
    simp only [FnLift.write, ridRun, lift, bind_ok, alloc.vec.Vec.deref_mut]
    simp [write, bind_ok]
  rw [eq] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨rfl, ?_⟩
  rw [← slotVal]
  simpa only [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.val] using shape

/-- The target reads the SSA name of a bound F register as the source reads the register. -/
theorem read_f_agrees {state : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    (agree : RegistersAgree state entry source target) {r : U32} (range : FloatReg state r)
    {id : ssa.ValId} (binding : state.regs.val[fslot state r]? = some (some id)) :
    ∃ value, source (2049 + r.val) = some value ∧ target (CoreToFullSsa.slot entry id) = some value :=
  agree.mapped_defined_f range.inside binding

/-- Binding an F register to a fresh SSA id keeps the register relation, when the source writes the
register's reference slot and the target writes the id's slot with the same value. -/
theorem registers_write_fresh_f {state after : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} {r : U32} {id : ssa.ValId} {value : FullVal}
    (range : FloatReg state r) (layout : after.lay = state.lay)
    (xNarrow : state.lay.nx.val ≤ 1024) (yNarrow : state.lay.ny.val ≤ 1025)
    (written : after.regs.val = state.regs.val.set (fslot state r) (some id))
    (below : RegistersBelow state) (fresh : state.val_types.val.length ≤ id.val)
    (agree : RegistersAgree state entry source target) :
    RegistersAgree after entry (source.write (2049 + r.val) value)
      (target.write (CoreToFullSsa.slot entry id) value) := by
  have inside := range.inside
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  have older : ∀ (i : Nat) (bound : ssa.ValId), state.regs.val[i]? = some (some bound) →
      CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry bound := by
    intro i bound binding equal
    have lt : bound.val < id.val := Nat.lt_of_lt_of_le (below _ bound binding) fresh
    exact Nat.ne_of_gt lt (congrArg (·.val) (CoreToFullSsa.slot_injective entry equal))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i range' bound binding
    rw [layout] at range'
    rw [written, List.getElem?_set_ne (by unfold fslot; omega)] at binding
    simp only [RegFile.write, if_neg (show ¬ (2049 + r.val = i) by omega), if_neg (older _ _ binding)]
    exact xs i range' bound binding
  · intro i range' bound binding
    rw [layout] at range' binding
    rw [written, List.getElem?_set_ne (by unfold fslot; omega)] at binding
    simp only [RegFile.write, if_neg (show ¬ (2049 + r.val = 1024 + i) by omega), if_neg (older _ _ binding)]
    exact ys i range' bound binding
  · intro i range' bound binding
    rw [layout] at range'
    rw [written, List.getElem?_set_ne (by unfold fslot; omega)] at binding
    simp only [RegFile.write, if_neg (show ¬ (2049 + r.val = i) by omega)]
    exact dxs i range' bound binding
  · intro i range' bound binding
    rw [layout] at range' binding
    rw [written, List.getElem?_set_ne (by unfold fslot; omega)] at binding
    simp only [RegFile.write, if_neg (show ¬ (2049 + r.val = 1024 + i) by omega)]
    exact dys i range' bound binding
  · intro i range' bound binding
    rw [layout] at range' binding
    rw [written] at binding
    by_cases same : i = r.val
    · subst i
      have slotInside : fslot state r < state.regs.val.length := by
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp binding
        simpa only [List.length_set, fslot] using lt
      rw [show state.lay.nx.val + state.lay.ny.val + r.val = fslot state r from rfl,
        List.getElem?_set_self slotInside] at binding
      obtain rfl := Option.some.inj (Option.some.inj binding)
      simp [RegFile.write]
    · rw [List.getElem?_set_ne (by unfold fslot; omega)] at binding
      simp only [RegFile.write, if_neg (show ¬ (2049 + r.val = 2049 + i) by omega), if_neg (older _ _ binding)]
      exact fs i range' bound binding
  · intro i range' bound binding
    rw [layout] at range' binding
    rw [written] at binding
    by_cases same : i = r.val
    · subst i
      simp [RegFile.write]
    · rw [List.getElem?_set_ne (by unfold fslot; omega)] at binding
      simp only [RegFile.write, if_neg (show ¬ (2049 + r.val = 2049 + i) by omega)]
      exact dfs i range' bound binding

/-- `LiftPrimDispatchSites.FramePlacement.prim_write_successor` for a float-register destination. -/
theorem FramePlacement.prim_write_successor_f {core : ssa.SsaProgram}
    [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t ready : State World}
    (site : FramePlacement core s.frame t.frame)
    {readState : FnLift} {readRow : ssa.SsaBlock} (done : LiftReadPrefix.ReadDone site readState readRow ready)
    {skip stop next : Usize} {after : FnLift} {nextRow : ssa.SsaBlock}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (step : next.val = site.bytecode.val + 1 + skip.val)
    (active : after.cur = some site.current)
    (nextAt : after.blocks.val[site.current.val]? = some nextRow)
    (sourcePc : site.context.offsets[next.val]? = some (s.frame.point.pc + 1))
    (targetPc : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) })
    {r : U32} {id : ssa.ValId} {value : FullVal}
    (range : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    (layout : after.lay = site.state.lay)
    (written : after.regs.val = readState.regs.val.set (fslot site.state r) (some id))
    (stack : after.hstack = site.state.hstack)
    (fresh : readState.val_types.val.length ≤ id.val)
    (handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame) :
    FrameSite core (s.advance.withRegs (s.frame.regs.write (2049 + r.val) value)).frame
      (ready.advance.withRegs
        (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) value)).frame := by
  obtain ⟨_, sameRegs, sameLay, _, _, _⟩ := done.frame
  have slotSame : fslot readState r = fslot site.state r := by simp only [fslot, sameLay]
  have rangeRead : FloatReg readState r := ⟨by rw [sameLay]; exact range.inside⟩
  have agreeSite : RegistersAgree after site.entry.params.val (s.frame.regs.write (2049 + r.val) value)
      (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) value) :=
    registers_write_fresh_f (value := value) rangeRead (layout.trans sameLay.symm)
      (by rw [sameLay]; exact xNarrow) (by rw [sameLay]; exact yNarrow)
      (by rw [written, slotSame]) done.below fresh done.registers
  exact ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
    targetPc agreeSite
    (LiftPrimDispatchSites.registers_sized_write site.registerWidth layout
      (by rw [written, List.length_set, sameRegs]))
    (LiftPrimDispatchSites.handlers_advance handlersReady stack)⟩

end BeamcProofs.Top.LiftFloatRegs
