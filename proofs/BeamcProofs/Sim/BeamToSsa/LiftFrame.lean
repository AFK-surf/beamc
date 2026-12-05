import BeamcProofs.Sim.BeamToSsa.LiftRegisters
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.Extracted.ProgramSimulation

namespace BeamcProofs.Sim.BeamToSsa.LiftFrame

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open BeamcProofs.Opt.Extracted

/-- The reference machine separates the X and Y banks at 1024. The lifter
places the Y bank immediately after the function's actual X range. -/
def RegistersAgree (state : FnLift) (entry : List ssa.ValId)
    (source target : RegFile) : Prop :=
  (∀ i < state.lay.nx.val, ∀ id, state.regs.val[i]? = some (some id) →
    source i = target (CoreToFullSsa.slot entry id)) ∧
  (∀ i < state.lay.ny.val, ∀ id, state.regs.val[state.lay.nx.val + i]? = some (some id) →
    source (1024 + i) = target (CoreToFullSsa.slot entry id))

theorem read_y_register (state : FnLift) (input : LiftInput) (index : Usize)
    {y slot : U32} {id : ssa.ValId}
    (mapped : state.lay.nx + y = ok slot)
    (binding : state.regs.val[slot.val]? = some (some id)) :
    FnLift.read state input (.YReg y) index = ok (.Ok id, state) := by
  simp only [FnLift.read, FnLift.rid, mapped, bind_ok,
    LiftRegisters.read_register state input index binding]

theorem write_y_register (state : FnLift) (input : LiftInput) (index : Usize)
    {y slot : U32} (id : ssa.ValId)
    (mapped : state.lay.nx + y = ok slot) (inside : slot.val < state.regs.val.length) :
    ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.write state input (.YReg y) id index = ok (.Ok (), { state with regs }) ∧
      regs.val = state.regs.val.set slot.val (some id) := by
  obtain ⟨updated, write, shape⟩ :=
    LiftEmission.write_register_binding (alloc.vec.Vec.deref state.regs) slot id (by
      simpa only [BeamcProofs.Ssa.deref_val] using inside)
  refine ⟨⟨updated⟩, ?_, ?_⟩
  · simp only [FnLift.write, FnLift.rid, mapped, lift, bind_ok, alloc.vec.Vec.deref_mut]
    have dereferenced : alloc.vec.Vec.deref state.regs = state.regs.slice := by
      apply Slice.ext
      exact BeamcProofs.Ssa.deref_val state.regs
    rw [dereferenced] at write
    simp [write, bind_ok]
  · simpa only [BeamcProofs.Ssa.deref_val, alloc.vec.Vec.val] using shape

private theorem add_value {left right sum : U32} (run : left + right = ok sum) :
    sum.val = left.val + right.val := by
  have shape := UScalar.add_equiv left right
  rw [run] at shape
  exact shape.2.1

/-- Clearing the actual Y bank drops all its SSA names. The X and F banks,
the generated blocks, the layout and the current block stay intact. -/
theorem kill_y_fields {state after : FnLift} (run : FnLift.kill_y state = ok after) :
    after = { state with regs := after.regs } ∧
    after.regs.val.length = state.regs.val.length ∧
    (∀ i, i < state.lay.nx.val ∨ state.lay.nx.val + state.lay.ny.val ≤ i →
      after.regs.val[i]? = state.regs.val[i]?) ∧
    (∀ y < state.lay.ny.val, after.regs.val[state.lay.nx.val + y]? = some none) := by
  unfold FnLift.kill_y at run
  obtain ⟨out, walked, run⟩ := (bind_eq_ok _ _ _).mp run
  let Invariant (cursor : FnLift × U32) :=
    let current := cursor.1
    let y := cursor.2.val
    current = { state with regs := current.regs } ∧ y ≤ state.lay.ny.val ∧
      current.regs.val.length = state.regs.val.length ∧
      (∀ i, i < state.lay.nx.val ∨ state.lay.nx.val + y ≤ i →
        current.regs.val[i]? = state.regs.val[i]?) ∧
      (∀ i < y, current.regs.val[state.lay.nx.val + i]? = some none)
  let Post out :=
    ∃ final : FnLift, Invariant (final, state.lay.ny) ∧
      FnLift.kill_y_loop.body final final.lay.ny = ok (done out)
  unfold FnLift.kill_y_loop at walked
  have derived := BeamcProofs.Opt.Escape.loop_success
    (fun (s, y) => FnLift.kill_y_loop.body s y) Invariant Post ?_ ?_ _ _ ?_ walked
  · obtain ⟨final, invariant, decoded⟩ := derived
    simp [FnLift.kill_y_loop.body] at decoded
    subst out
    obtain rfl := Result.ok_injective run
    exact ⟨invariant.1, invariant.2.2.1, invariant.2.2.2⟩
  · rintro ⟨current, y⟩ next ⟨same, within, size, fixed, cleared⟩ step
    simp only [FnLift.kill_y_loop.body] at step
    split at step
    · rename_i continues
      obtain ⟨slot, added, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨⟨_, writeBack⟩, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨successor, incremented, step⟩ := (bind_eq_ok _ _ _).mp step
      have nextEq : next = ({ current with regs := writeBack none }, successor) := by simpa using step.symm
      subst next
      obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ indexed
      have xSize : current.lay.nx = state.lay.nx := congrArg (·.lay.nx) same
      have ySize : current.lay.ny = state.lay.ny := congrArg (·.lay.ny) same
      have address : (UScalar.cast .Usize slot).val = state.lay.nx.val + y.val := by
        rw [cast_usize, add_value added, xSize]
      have advance := add_value incremented
      have beforeEnd : y.val < state.lay.ny.val := by
        rw [ySize] at continues
        exact continues
      change successor.val = y.val + 1 at advance
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg (fun (s : FnLift) => { s with regs := current.regs.set (UScalar.cast .Usize slot) none }) same
      · change successor.val ≤ state.lay.ny.val
        omega
      · simpa only [alloc.vec.Vec.set_val_eq, List.length_set] using size
      · intro i outside
        change i < state.lay.nx.val ∨ state.lay.nx.val + successor.val ≤ i at outside
        change ((current.regs.set (UScalar.cast .Usize slot) none).val)[i]? = _
        rw [alloc.vec.Vec.set_val_eq, address, List.getElem?_set_ne (by omega)]
        exact fixed i (show i < state.lay.nx.val ∨ state.lay.nx.val + y.val ≤ i by omega)
      · intro i before
        change i < successor.val at before
        change ((current.regs.set (UScalar.cast .Usize slot) none).val)[state.lay.nx.val + i]? = _
        rw [alloc.vec.Vec.set_val_eq, address]
        rw [address] at inside
        by_cases last : i = y.val
        · rw [last, List.getElem?_set_self inside]
        · rw [List.getElem?_set_ne (by omega)]
          exact cleared i (show i < y.val by omega)
    · simp at step
  · rintro ⟨current, y⟩ out ⟨same, within, size, fixed, cleared⟩ step
    have ySize : current.lay.ny = state.lay.ny := congrArg (·.lay.ny) same
    simp only [FnLift.kill_y_loop.body] at step
    split at step
    · simp [bind_eq_ok] at step
    · rename_i atEnd
      have cursor : y = state.lay.ny := by
        apply UScalar.eq_of_val_eq
        change y.val ≤ state.lay.ny.val at within
        rw [ySize] at atEnd
        have lower : state.lay.ny.val ≤ y.val := Nat.le_of_not_gt atEnd
        omega
      subst y
      exact ⟨current, ⟨same, within, size, fixed, cleared⟩,
        by simpa [FnLift.kill_y_loop.body, ySize] using step⟩
  · simp [Invariant]

/-- Nonzeroing allocate and deallocate apply exactly the Y-bank reset.
They do not emit any CoreSSA code, so their reference steps stutter on SSA. -/
theorem stack_reset_dispatch (state after : FnLift) (input : LiftInput) (index block : Usize)
    {ins : beam.BeamInstr} (atIndex : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 12#u16 ∨ ins.opcode = 18#u16)
    (reset : FnLift.kill_y state = ok after) :
    FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) := by
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, atIndex]
  have allocateRun : FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 12#u16 index =
      ok (.Ok (), after) := by
    change (do
      let s ← FnLift.kill_y state
      if (12#u16) = beam.opcodes.OP_ALLOCATE_ZERO then do
        let operand ← Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize
        let count ← BeamcCore.Lift.ssa.lift.uval operand
        let n ← lift (UScalar.cast .U32 count)
        let cleared ← FnLift.init_y_nil s n
        ok (core.result.Result.Ok (), cleared)
      else ok (core.result.Result.Ok (), s)) = _
    have ordinary : (12#u16) ≠ beam.opcodes.OP_ALLOCATE_ZERO := by
      simp [beam.opcodes.OP_ALLOCATE_ZERO]
    simp [reset, ordinary]
  have deallocateRun : FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) 18#u16 index =
      ok (.Ok (), after) := by
    change Std.bind (FnLift.kill_y state) _ = _
    rw [reset, bind_ok]
  unfold FnLift.lift_instr
  rw [read, bind_ok]
  rcases opcode with op | op
  all_goals
    rw [op]
    change (do
      let (r, next) ← FnLift.lift_stack state input (alloc.vec.Vec.deref ins.args) _ index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) = _
    first | rw [allocateRun] | rw [deallocateRun]
    change Std.bind (ok (core.result.Result.Ok (), after)) _ = _
    rw [bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]

theorem registers_agree_after_reset {state after : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} (reset : FnLift.kill_y state = ok after)
    (agree : RegistersAgree state entry source target) : RegistersAgree after entry source target := by
  obtain ⟨same, _, untouched, cleared⟩ := kill_y_fields reset
  have sameLayout : after.lay = state.lay := congrArg (·.lay) same
  constructor
  · intro i bounded id binding
    rw [sameLayout] at bounded
    exact agree.1 i bounded id ((untouched i (.inl bounded)).symm ▸ binding)
  · intro i bounded id binding
    rw [sameLayout] at bounded binding
    rw [cleared i bounded] at binding
    cases binding

/-- The existing FullBEAM decoding represents frame resets as forward inert
steps. Cleared Y names impose no register agreement after this step. -/
theorem frame_reset_steps (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    {state after : FnLift} {entry : List ssa.ValId}
    (reset : FnLift.kill_y state = ok after)
    (sourceAt : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.jump (source.frame.point.pc + 1)))
    (regAgreement : RegistersAgree state entry source.frame.regs target.frame.regs) :
    FullBeam.step runtime beamProgram source = .next [] source.advance ∧
      ProgramSimulation.Steps (FullSsa.step runtime ssaProgram) target [] target ∧
      RegistersAgree after entry source.advance.frame.regs target.frame.regs := by
  refine ⟨?_, .refl _, registers_agree_after_reset reset regAgreement⟩
  simp [FullBeam.step, sourceAt, FullBeam.exec, jump, State.advance]

inductive Register where
  | x (index : U32)
  | y (index : U32)
  deriving DecidableEq

def Register.operand : Register → beam.BeamArg
  | .x index => .XReg index
  | .y index => .YReg index

def Register.beamSlot : Register → Nat
  | .x index => index.val
  | .y index => 1024 + index.val

def Register.liftSlot (state : FnLift) : Register → Nat
  | .x index => index.val
  | .y index => state.lay.nx.val + index.val

def Register.inRange (state : FnLift) : Register → Prop
  | .x index => index.val < state.lay.nx.val
  | .y index => index.val < state.lay.ny.val

/-- The initialized emitter has room for all three register banks and the
checked total fits the lifter's scalar register indices. -/
def RegistersSized (state : FnLift) : Prop :=
  state.regs.val.length = state.lay.nx.val + state.lay.ny.val + state.lay.nf.val ∧
  state.regs.val.length ≤ U32.max

theorem RegistersSized.slot_inside {state : FnLift} (sized : RegistersSized state)
    {r : Register} (range : r.inRange state) : r.liftSlot state < state.regs.val.length := by
  rw [sized.1]
  cases r <;> simp only [Register.inRange, Register.liftSlot] at range ⊢ <;> omega

private theorem registers_agree_iff {state : FnLift} {entry : List ssa.ValId}
    {source target : RegFile} :
    RegistersAgree state entry source target ↔
      ∀ r : Register, r.inRange state → ∀ id,
        state.regs.val[r.liftSlot state]? = some (some id) →
        source r.beamSlot = target (CoreToFullSsa.slot entry id) := by
  constructor
  · rintro ⟨xs, ys⟩ r h id read
    cases r with
    | x index => exact xs index.val h id read
    | y index => exact ys index.val h id read
  · intro agree
    constructor
    · intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.nx.bv.isLt
        exact Nat.lt_trans inside bound)
      exact agree (.x index) inside id read
    · intro i inside id read
      let index := UScalar.ofNatCore (ty := .U32) i (by
        have bound := state.lay.ny.bv.isLt
        exact Nat.lt_trans inside bound)
      exact agree (.y index) inside id read

private theorem Register.slot_injective {state : FnLift} {a b : Register}
    (aRange : a.inRange state) (bRange : b.inRange state)
    (xFits : state.lay.nx.val ≤ 1024) :
    (a.liftSlot state = b.liftSlot state → a = b) ∧ (a.beamSlot = b.beamSlot → a = b) := by
  cases a <;> cases b <;> simp only [Register.liftSlot, Register.beamSlot, Register.inRange] at *
  all_goals constructor <;> intro equal
  all_goals first
    | congr
      exact UScalar.eq_of_val_eq (by omega)
    | omega

private theorem rid_slot {state : FnLift} {r : Register} {slot : U32}
    (run : FnLift.rid state r.operand = ok (some slot)) : slot.val = r.liftSlot state := by
  cases r with
  | x index =>
    simp [Register.operand, FnLift.rid] at run
    simp [Register.liftSlot, run]
  | y index =>
    simp only [Register.operand, FnLift.rid] at run
    obtain ⟨address, computed, resolved⟩ := (bind_eq_ok _ _ _).mp run
    have same : address = slot := Option.some.inj (Result.ok_injective resolved)
    subst address
    exact add_value computed

/-- A MOVE across either register bank updates the actual compiler binding
while preserving agreement on every live name. -/
theorem frame_move_registers (source target : RegFile)
    (state : FnLift) (input : LiftInput) (index block : Usize) (entry : List ssa.ValId)
    {ins : beam.BeamInstr} {src dst : Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [src.operand, dst.operand])
    (srcRange : src.inRange state) (dstRange : dst.inRange state) (xFits : state.lay.nx.val ≤ 1024)
    (srcMapped : FnLift.rid state src.operand = ok (some srcSlot))
    (dstMapped : FnLift.rid state dst.operand = ok (some dstSlot))
    (binding : state.regs.val[srcSlot.val]? = some (some id))
    (inside : dstSlot.val < state.regs.val.length)
    (sourceRead : source src.beamSlot = some value)
    (agree : RegistersAgree state entry source target) :
    ∃ after,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after = { state with regs := after.regs } ∧
      after.regs.val.length = state.regs.val.length ∧
      RegistersAgree after entry (source.write dst.beamSlot value) target := by
  have read : FnLift.read state input src.operand index = ok (.Ok id, state) := by
    cases src <;>
      simp only [Register.operand] at srcMapped ⊢
    · simp only [FnLift.read, srcMapped, bind_ok, LiftRegisters.read_register state input index binding]
    · simp only [FnLift.read, srcMapped, bind_ok, LiftRegisters.read_register state input index binding]
  obtain ⟨regs, write, contents⟩ : ∃ regs : alloc.vec.Vec (Option ssa.ValId),
      FnLift.write state input dst.operand id index = ok (.Ok (), { state with regs }) ∧
      regs.val = state.regs.val.set dstSlot.val (some id) := by
    cases dst with
    | x register =>
      have same : register = dstSlot := Option.some.inj (Result.ok_injective dstMapped)
      subst dstSlot
      exact LiftRegisters.write_x_register state input index register id inside
    | y register =>
      simp only [Register.operand, FnLift.rid] at dstMapped
      obtain ⟨address, computed, resolved⟩ := (bind_eq_ok _ _ _).mp dstMapped
      have same : address = dstSlot := Option.some.inj (Result.ok_injective resolved)
      subst address
      exact write_y_register state input index id computed inside
  refine ⟨{ state with regs }, LiftRegisters.move_dispatch state state { state with regs }
    input index block atIndex opcode arguments read write, rfl, by simp [contents], registers_agree_iff.mpr ?_⟩
  have srcIndex := rid_slot srcMapped
  have dstIndex := rid_slot dstMapped
  have related := registers_agree_iff.mp agree
  have dataEq : target (CoreToFullSsa.slot entry id) = some value := by
    rw [srcIndex] at binding
    exact (related src srcRange id binding).symm.trans sourceRead
  intro register bounded valueId nextBinding
  have bad : register.inRange state := by cases register <;> exact bounded
  have sameSlot : register.liftSlot { state with regs } = register.liftSlot state := by
    cases register <;> rfl
  change regs.val[register.liftSlot { state with regs }]? = some (some valueId) at nextBinding
  rw [sameSlot, contents, dstIndex] at nextBinding
  by_cases equal : register = dst
  · subst register
    rw [dstIndex] at inside
    rw [List.getElem?_set_self inside] at nextBinding
    have same := Option.some.inj (Option.some.inj nextBinding)
    subst valueId
    simp [RegFile.write, dataEq]
  · have injects := Register.slot_injective bad dstRange xFits
    rw [List.getElem?_set_ne (fun h => equal (injects.1 h.symm))] at nextBinding
    have other : dst.beamSlot ≠ register.beamSlot := fun h => equal (injects.2 h.symm)
    simp only [RegFile.write, ite_eq_right other]
    exact related register bad valueId nextBinding

/-- The reference semantics executes a register MOVE while the target
stutters at the same SSA point. -/
theorem frame_move (runtime : Runtime World) (beamProgram : FullBeam.Program)
    (ssaProgram : FullSsa.Program) (source target : State World)
    (state : FnLift) (input : LiftInput) (index block : Usize) (entry : List ssa.ValId)
    {ins : beam.BeamInstr} {src dst : Register} {srcSlot dstSlot : U32}
    {id : ssa.ValId} {value : FullVal}
    (atIndex : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 64#u16)
    (arguments : ins.args.val = [src.operand, dst.operand])
    (srcRange : src.inRange state) (dstRange : dst.inRange state) (xFits : state.lay.nx.val ≤ 1024)
    (srcMapped : FnLift.rid state src.operand = ok (some srcSlot))
    (dstMapped : FnLift.rid state dst.operand = ok (some dstSlot))
    (binding : state.regs.val[srcSlot.val]? = some (some id))
    (inside : dstSlot.val < state.regs.val.length)
    (sourceAt : (beamProgram.code source.currentModule)[source.frame.point.pc]? =
      some (.exec .move [.reg src.beamSlot] [dst.beamSlot]))
    (sourceRead : source.frame.regs src.beamSlot = some value)
    (agree : RegistersAgree state entry source.frame.regs target.frame.regs) :
    ∃ after,
      FnLift.lift_instr state input index block = ok (.Ok 0#usize, after) ∧
      after.blocks = state.blocks ∧
      FullBeam.step runtime beamProgram source =
        .next [] (source.advance.withRegs (source.frame.regs.write dst.beamSlot value)) ∧
      ProgramSimulation.Steps (FullSsa.step runtime ssaProgram) target [] target ∧
      RegistersAgree after entry (source.frame.regs.write dst.beamSlot value) target.frame.regs := by
  obtain ⟨after, emitted, blocks, _, related⟩ := frame_move_registers source.frame.regs target.frame.regs
    state input index block entry atIndex opcode arguments srcRange dstRange xFits srcMapped dstMapped
    binding inside sourceRead agree
  have sameBlocks := congrArg FnLift.blocks blocks
  exact ⟨after, emitted, sameBlocks,
    LiftBridge.move_step runtime beamProgram source src.beamSlot dst.beamSlot value sourceAt sourceRead,
    .refl _, related⟩

/-- A frame operation at a source point records the data needed by its
production emitter and the decoded source instruction at that point. -/
inductive FrameStep (program : FullBeam.Program) (input : LiftInput) (block : Usize) :
    FnLift → State World → FnLift → State World → Prop
  | reset {first last : FnLift} {source : State World} {index : Usize} {ins : beam.BeamInstr} :
      input.m.code.val[index.val]? = some ins →
      (ins.opcode = 12#u16 ∨ ins.opcode = 18#u16) →
      FnLift.kill_y first = ok last →
      (program.code source.currentModule)[source.frame.point.pc]? =
        some (.jump (source.frame.point.pc + 1)) →
      FrameStep program input block first source last source.advance
  | move {first last : FnLift} {source : State World} {index : Usize} {ins : beam.BeamInstr}
      {src dst : Register} {srcSlot dstSlot : U32} {id : ssa.ValId} {value : FullVal} :
      input.m.code.val[index.val]? = some ins → ins.opcode = 64#u16 →
      ins.args.val = [src.operand, dst.operand] →
      src.inRange first → dst.inRange first → first.lay.nx.val ≤ 1024 →
      FnLift.rid first src.operand = ok (some srcSlot) →
      FnLift.rid first dst.operand = ok (some dstSlot) →
      first.regs.val[srcSlot.val]? = some (some id) → dstSlot.val < first.regs.val.length →
      (program.code source.currentModule)[source.frame.point.pc]? =
        some (.exec .move [.reg src.beamSlot] [dst.beamSlot]) →
      source.frame.regs src.beamSlot = some value →
      FnLift.lift_instr first input index block = ok (.Ok 0#usize, last) →
      FrameStep program input block first source last
        (source.advance.withRegs (source.frame.regs.write dst.beamSlot value))

private theorem frame_step (runtime : Runtime World) {program : FullBeam.Program}
    (code : FullSsa.Program) {input : LiftInput} {block : Usize} {entry : List ssa.ValId}
    {source next target : State World} {first last : FnLift}
    (operation : FrameStep program input block first source last next)
    (agree : RegistersAgree first entry source.frame.regs target.frame.regs) :
    FullBeam.step runtime program source = .next [] next ∧ last.blocks = first.blocks ∧
      RegistersAgree last entry next.frame.regs target.frame.regs := by
  cases operation with
  | reset atIndex opcode reset sourceAt =>
    obtain ⟨sourceStep, _, agreement⟩ := frame_reset_steps runtime program code source target
      reset sourceAt agree
    have sameBlocks := congrArg FnLift.blocks (kill_y_fields reset).1
    exact ⟨sourceStep, sameBlocks, agreement⟩
  | move atIndex opcode operands srcRange dstRange fits srcDst dstDst bound inside
      sourceAt sourceRead actual =>
    obtain ⟨last, emitted, blocks, sourceStep, _, agreement⟩ :=
      frame_move runtime program code source target first input _ block entry atIndex opcode operands
        srcRange dstRange fits srcDst dstDst bound inside sourceAt sourceRead agree
    have same := Prod.mk.inj (Result.ok_injective (emitted.symm.trans actual))
    cases same.2
    exact ⟨sourceStep, blocks, agreement⟩

/-- Arbitrarily long prefixes of frame resets and register aliases preserve
the linked target state. Each move or reset is tied to the production
dispatcher at its source index. -/
theorem frame_prefix_steps (runtime : Runtime World) {program : FullBeam.Program}
    (code : FullSsa.Program) {input : LiftInput} {block : Usize} {entry : List ssa.ValId}
    {source next target : State World} {first last : FnLift}
    (operations : Relation.ReflTransGen
      (fun start finish : FnLift × State World =>
        FrameStep program input block start.1 start.2 finish.1 finish.2)
      (first, source) (last, next))
    (agree : RegistersAgree first entry source.frame.regs target.frame.regs) :
    ProgramSimulation.Steps (FullBeam.step runtime program) source [] next ∧
      ProgramSimulation.Steps (FullSsa.step runtime code) target [] target ∧
      last.blocks = first.blocks ∧ RegistersAgree last entry next.frame.regs target.frame.regs := by
  suffices ∀ point : FnLift × State World,
      Relation.ReflTransGen (fun start finish : FnLift × State World =>
        FrameStep program input block start.1 start.2 finish.1 finish.2) (first, source) point →
      ProgramSimulation.Steps (FullBeam.step runtime program) source [] point.2 ∧
        point.1.blocks = first.blocks ∧ RegistersAgree point.1 entry point.2.frame.regs target.frame.regs by
    obtain ⟨walk, unchanged, related⟩ := this (last, next) operations
    exact ⟨walk, .refl _, unchanged, related⟩
  intro point path
  induction path with
  | refl => exact ⟨.refl _, rfl, agree⟩
  | tail _ operation ih =>
    obtain ⟨sourceStep, unchanged, related⟩ := frame_step runtime code operation ih.2.2
    exact ⟨ih.1.append (.next sourceStep (.refl _)), unchanged.trans ih.2.1, related⟩

end BeamcProofs.Sim.BeamToSsa.LiftFrame
