import BeamcProofs.Top.LiftReadPrefix

/-!
**Successor placement after a primitive that writes one fresh value (workstream D, G4, shared by the
families).**

A family that simulates one BEAM instruction lowered as "operand reads, one primitive, one register
write" (binaries, maps, records, BIFs with a fail label) closes `LocalStepSite.fallibleValues`, whose
last premise is the successor `FrameSite`. This file builds that successor from the live placement
and the production dispatch:

* `registers_write_fresh`: binding a BEAM register to an SSA id allocated after every live binding
  (`RegistersBelow`, `val_types.length ≤ id`) keeps `RegistersAgree` when the source writes the
  register's slot and the target writes the id's slot with the same value.
* `registers_sized_write`, `registers_below_write`: the side relations the next site needs.
* `handlers_advance`: advancing and rewriting registers keeps `FrameHandlersAgree` when the dispatch
  leaves the handler stack alone.
* `FramePlacement.prim_write_successor`: the successor `FrameSite` on the next row position, after a
  target prefix `ready` (the operand materialization of `read_prefix`) and one primitive.

The successor target position reuses `FramePlacement.advance`; nothing here re-derives the
emission schedule.
-/

namespace BeamcProofs.Top.LiftPrimDispatchSites

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (RegistersAgree RegistersSized Register)
open BeamcProofs.Top.LiftReadPrefix (RegistersBelow)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

variable {World : Type}

private theorem slot_injective {state : FnLift} {a b : Register}
    (aRange : a.inRange state) (bRange : b.inRange state) (safe : b.unaliased state) :
    (a.liftSlot state = b.liftSlot state → a = b) ∧ (a.beamSlot = b.beamSlot → a = b) := by
  cases a <;> cases b <;> simp only [Register.liftSlot, Register.beamSlot, Register.inRange, Register.unaliased] at *
  all_goals constructor <;> intro equal
  all_goals first
    | congr
      exact UScalar.eq_of_val_eq (by omega)
    | omega

private theorem slots_distinct {state : FnLift} {a b : Register}
    (aRange : a.inRange state) (bRange : b.inRange state) (safe : b.unaliased state) (different : a ≠ b) :
    a.liftSlot state ≠ b.liftSlot state ∧ a.beamSlot ≠ b.beamSlot :=
  ⟨fun equal => different ((slot_injective aRange bRange safe).1 equal),
    fun equal => different ((slot_injective aRange bRange safe).2 equal)⟩

/-- Binding `dst` to a fresh SSA id keeps the register relation, when the source writes `dst`'s
slot and the target writes the id's slot with the same value. Every other live binding names an
older id (`RegistersBelow`), whose slot differs because `CoreToFullSsa.slot` is injective. -/
theorem registers_write_fresh {state after : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} {dst : Register} {id : ssa.ValId} {value : FullVal}
    (dstRange : dst.inRange state) (aliasFree : dst.unaliased state)
    (layout : after.lay = state.lay)
    (written : after.regs.val = state.regs.val.set (dst.liftSlot state) (some id))
    (sized : RegistersSized state)
    (below : RegistersBelow state) (fresh : state.val_types.val.length ≤ id.val)
    (agree : RegistersAgree state entry source target) :
    RegistersAgree after entry (source.write dst.beamSlot value)
      (target.write (CoreToFullSsa.slot entry id) value) := by
  have inside : dst.liftSlot state < state.regs.val.length := sized.slot_inside dstRange
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  have related : ∀ r : Register, r.inRange state → ∀ bound,
      state.regs.val[r.liftSlot state]? = some (some bound) →
      source r.beamSlot = target (CoreToFullSsa.slot entry bound) := by
    intro r range bound binding
    cases r with
    | x index => exact xs index.val range bound binding
    | y index => exact ys index.val range bound binding
  have goal : ∀ r : Register, r.inRange state → ∀ bound,
      after.regs.val[r.liftSlot state]? = some (some bound) →
      source.write dst.beamSlot value r.beamSlot =
        target.write (CoreToFullSsa.slot entry id) value (CoreToFullSsa.slot entry bound) := by
    intro r range bound binding
    rw [written] at binding
    by_cases same : r = dst
    · subst r
      rw [List.getElem?_set_self inside] at binding
      obtain rfl := Option.some.inj (Option.some.inj binding)
      simp [RegFile.write]
    · obtain ⟨liftNe, beamNe⟩ := slots_distinct range dstRange aliasFree same
      rw [List.getElem?_set_ne (Ne.symm liftNe)] at binding
      have older : bound.val < id.val := Nat.lt_of_lt_of_le (below _ bound binding) fresh
      have slotNe : CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry bound := fun equal =>
        Nat.ne_of_gt older (congrArg (·.val) (CoreToFullSsa.slot_injective entry equal))
      simp only [RegFile.write, if_neg (Ne.symm beamNe), if_neg slotNe]
      exact related r range bound binding
  have definedBefore : ∀ r : Register, r.inRange state → ∀ bound,
      state.regs.val[r.liftSlot state]? = some (some bound) → (source r.beamSlot).isSome := by
    intro r range bound binding
    cases r with
    | x index => exact dxs index.val range bound binding
    | y index => exact dys index.val range bound binding
  have defined : ∀ r : Register, r.inRange state → ∀ bound,
      after.regs.val[r.liftSlot state]? = some (some bound) →
      (source.write dst.beamSlot value r.beamSlot).isSome := by
    intro r range bound binding
    rw [written] at binding
    by_cases same : r = dst
    · subst r
      simp [RegFile.write]
    · obtain ⟨liftNe, beamNe⟩ := slots_distinct range dstRange aliasFree same
      rw [List.getElem?_set_ne (Ne.symm liftNe)] at binding
      simp only [RegFile.write, if_neg (Ne.symm beamNe)]
      exact definedBefore r range bound binding
  have liftBelow : dst.liftSlot state < state.lay.nx.val + state.lay.ny.val := by
    cases dst <;> simp only [Register.liftSlot, Register.inRange] at dstRange ⊢ <;> omega
  have beamBelow := Register.unaliased_below_float aliasFree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.nx.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range
    exact goal (.x index) range bound binding
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.ny.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range binding
    exact goal (.y index) range bound binding
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.nx.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range
    exact defined (.x index) range bound binding
  · intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (by
      have bound := state.lay.ny.bv.isLt
      rw [layout] at range
      exact Nat.lt_trans range bound)
    rw [layout] at range binding
    exact defined (.y index) range bound binding
  · intro i range bound binding
    rw [layout] at range binding
    rw [written, List.getElem?_set_ne (by omega)] at binding
    have older : bound.val < id.val := Nat.lt_of_lt_of_le (below _ bound binding) fresh
    have slotNe : CoreToFullSsa.slot entry id ≠ CoreToFullSsa.slot entry bound := fun equal =>
      Nat.ne_of_gt older (congrArg (·.val) (CoreToFullSsa.slot_injective entry equal))
    simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega), ite_eq_right slotNe]
    exact fs i range bound binding
  · intro i range bound binding
    rw [layout] at range binding
    rw [written, List.getElem?_set_ne (by omega)] at binding
    simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega)]
    exact dfs i range bound binding

theorem registers_sized_write {state after : FnLift} (sized : RegistersSized state)
    (layout : after.lay = state.lay) (width : after.regs.val.length = state.regs.val.length) :
    RegistersSized after := by
  obtain ⟨exact, small⟩ := sized
  exact ⟨by rw [width, layout]; exact exact, by rw [width]; exact small⟩

theorem registers_below_write {state after : FnLift} {slot : Nat} {id : ssa.ValId}
    (below : RegistersBelow state)
    (written : after.regs.val = state.regs.val.set slot (some id))
    (grows : state.val_types.val.length ≤ after.val_types.val.length)
    (allocated : id.val < after.val_types.val.length) :
    RegistersBelow after := by
  intro i bound binding
  rw [written] at binding
  by_cases same : slot = i
  · subst i
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp binding
    rw [List.length_set] at lt
    rw [List.getElem?_set_self lt] at binding
    obtain rfl := Option.some.inj (Option.some.inj binding)
    exact allocated
  · rw [List.getElem?_set_ne same] at binding
    exact Nat.lt_of_lt_of_le (below i bound binding) grows

/-- Moving both frames forward and rewriting their registers keeps the handler relation when the
dispatch leaves the lifter's handler stack alone. -/
theorem handlers_advance {ctx : Frontend.Context} {state after : FnLift} {s t : State World}
    {sourceRegs targetRegs : RegFile}
    (agree : FrameHandlersAgree ctx state s.frame t.frame) (stack : after.hstack = state.hstack) :
    FrameHandlersAgree ctx after (s.advance.withRegs sourceRegs).frame (t.advance.withRegs targetRegs).frame := by
  unfold FrameHandlersAgree at agree ⊢
  rw [stack]
  exact agree

/-- After the operand prefix `ready` (read through `read_prefix`, which ends in `done`) and one
primitive that binds `dst` to the fresh id `id`, the next bytecode sits on the next row position:
the successor `FrameSite` that `LocalStepSite.fallibleValues` asks for. `dispatch` is the actual
production dispatch; `written`, `layout`, `stack` describe the write on the read state (the
families get them from the lifter's `write` and `emit` lemmas); `fresh` bounds `id` by the read
state's value count, and `RegistersBelow` comes from `done.below`. -/
theorem FramePlacement.prim_write_successor {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {s t ready : State World}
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
    {dst : Register} {id : ssa.ValId} {value : FullVal}
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    (layout : after.lay = site.state.lay)
    (written : after.regs.val = readState.regs.val.set (dst.liftSlot site.state) (some id))
    (stack : after.hstack = site.state.hstack)
    (fresh : readState.val_types.val.length ≤ id.val)
    (handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame) :
    FrameSite core (s.advance.withRegs (s.frame.regs.write dst.beamSlot value)).frame
      (ready.advance.withRegs
        (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) value)).frame := by
  obtain ⟨_, sameRegs, sameLay, _, _, _⟩ := done.frame
  have liftSame : dst.liftSlot readState = dst.liftSlot site.state := by
    cases dst <;> simp only [Register.liftSlot, sameLay]
  have rangeRead : dst.inRange readState := by
    cases dst <;> simpa only [Register.inRange, sameLay] using dstRange
  have aliasRead : dst.unaliased readState := by
    cases dst <;> simpa only [Register.unaliased, sameLay] using aliasFree
  have sizedRead : RegistersSized readState := by
    obtain ⟨exact, small⟩ := site.registerWidth
    exact ⟨by rw [sameRegs, sameLay]; exact exact, by rw [sameRegs]; exact small⟩
  have agreeSite : RegistersAgree after site.entry.params.val (s.frame.regs.write dst.beamSlot value)
      (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val id) value) :=
    registers_write_fresh (value := value) rangeRead aliasRead (layout.trans sameLay.symm)
      (by rw [written, liftSame]) sizedRead done.below fresh done.registers
  exact ⟨site.advance stopAt within dispatch step active nextAt sourcePc rfl
    targetPc agreeSite
    (registers_sized_write site.registerWidth layout (by rw [written, List.length_set, sameRegs]))
    (handlers_advance handlersReady stack)⟩

end BeamcProofs.Top.LiftPrimDispatchSites
