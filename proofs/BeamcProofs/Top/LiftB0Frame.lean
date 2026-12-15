import BeamcProofs.Top.LiftF0Sites

/-! # Batch 0 widening, frame rows (E1): `allocate` / `deallocate` and `move` with Y registers

Lift rows for the first module of the widening (`prim_tty_sighandler`), stated per placement and
independent of the F0 allowlist: whoever opens the switch for these opcodes calls them directly.

* **L3** `allocate` (12) / `deallocate` (18): the reference machine keeps Y slots implicitly, so
  the source steps over `jump (pc + 1)`, while the lifter clears the Y bindings (`kill_y`) and
  the target stutters (`RegisterStepSite.reset`).
* **L4** `move` between X and Y registers: the lifter binds the destination slot to the source
  slot's id, the target stutters (`RegisterStepSite.move`), for any of x→x, x→y, y→x, y→y.

A Y destination needs the X area below the reference Y window (`nx ≤ 1024`, so the X slots never
reach slot `1024 + i`); this is the premise `xNarrow` (G3b `LayoutBelow` only caps `nx` at 1026). -/

namespace BeamcProofs.Top.LiftB0Frame

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric

variable {World : Type}

/-- A decoded register operand stays below the reference bank width (`Frontend.register`). -/
def Small : Register → Prop
  | .x i => i.val < 1024
  | .y i => i.val < 1024

/-- **L3: the placed `allocate` / `deallocate` site.** At a placement strictly inside its block
whose bytecode is `allocate` (12) or `deallocate` (18), fetching `jump (pc + 1)`, with the next
bytecode one PC on, the pair is a continuing site: the lifter clears the Y bindings and emits
nothing (`RegisterStepSite.reset`). -/
theorem frame_reset_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {lifted : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame) {ins : beam.BeamInstr} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode.val = 12 ∨ ins.opcode.val = 18)
    (fetched : folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 12#u16 ∨ ins.opcode = 18#u16 := by
    rcases opcode with h | h
    · exact .inl (UScalar.eq_of_val_eq (by rw [h]; rfl))
    · exact .inr (UScalar.eq_of_val_eq (by rw [h]; rfl))
  exact ⟨some 0, .placed site (.registers (.reset code opcode16 fetched stopAt within offset))⟩

/-- A register operand's compiler slot: `rid` answers the bank offset (`nx + i` for Y). -/
theorem register_rid (state : FnLift) (r : Register) (fits : r.liftSlot state ≤ U32.max) :
    ∃ slot : U32, FnLift.rid state r.operand = ok (some slot) ∧ slot.val = r.liftSlot state := by
  cases r with
  | x index => exact ⟨index, rfl, rfl⟩
  | y index =>
    obtain ⟨slot, added, address⟩ := BeamcProofs.uadd_ok state.lay.nx index
      (by simpa only [LiftFrame.Register.liftSlot, UScalar.max_UScalarTy_U32_eq] using fits)
    exact ⟨slot, by simp only [LiftFrame.Register.operand, FnLift.rid, added, bind_ok], address⟩

/-- Reading an X or Y register succeeds only on a bound register and emits nothing. -/
theorem read_register {state readState : FnLift} {input : LiftInput} {index : Usize} {r : Register}
    {value : ssa.ValId} (fits : r.liftSlot state ≤ U32.max)
    (run : FnLift.read state input r.operand index = ok (.Ok value, readState)) :
    readState = state ∧ state.regs.val[r.liftSlot state]? = some (some value) := by
  obtain ⟨slot, rid, address⟩ := register_rid state r fits
  unfold FnLift.read at run
  rw [rid, bind_ok] at run
  obtain ⟨result, valued, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨rfl, address ▸ LiftReadPrefix.reg_val_binding valued⟩

/-- A decoded plain register operand. -/
theorem register_of_decoded {b : beam.BeamArg} {slot : Nat}
    (decoded : Frontend.register b = some slot) (plain : ∀ r isY ty, b ≠ .TypedReg r isY ty) :
    ∃ r : Register, b = r.operand ∧ slot = r.beamSlot ∧ Small r := by
  rcases LiftF0Sites.register_dst decoded with ⟨d, rfl, small, rfl⟩ | ⟨d, rfl, small, rfl⟩ |
      ⟨d, isY, ty, rfl⟩
  · exact ⟨.x d, rfl, rfl, small⟩
  · exact ⟨.y d, rfl, rfl, small⟩
  · exact absurd rfl (plain d isY ty)

/-- **L4: the register `move` site, X or Y on either side.** At a placement strictly inside its
block whose bytecode is `move` (64) between plain registers, the dispatch binds the destination
slot to the source slot's id and the source copies the register (`RegisterStepSite.move`). -/
theorem move_register_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {lifted : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {src dst : Register} {value : FullVal} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 64)
    (operands : ins.args.val = [src.operand, dst.operand])
    (fetched : folded.fetch s.frame.point =
      some (.reference (.exec .move [.reg src.beamSlot] [dst.beamSlot])))
    (sourceRead : s.frame.regs src.beamSlot = some value)
    (srcRange : src.inRange site.state) (dstRange : dst.inRange site.state)
    (dstSmall : Small dst)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 64#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, src', _, id, readState, srcAt, _, read, _⟩ := LiftF0Sites.move_parts code opcode16 dispatch
  have srcEq : src' = src.operand := by
    have := LiftRegisters.indexed_of_getElem? ins.args 0#usize src.operand (by simp [operands])
    exact Result.ok_injective (srcAt.symm.trans this)
  subst srcEq
  have fits : src.liftSlot site.state ≤ U32.max :=
    (Nat.le_of_lt (site.registerWidth.slot_inside srcRange)).trans site.registerWidth.2
  obtain ⟨_, binding⟩ := read_register fits read
  have aliasFree : dst.unaliased site.state := by
    cases dst with
    | x i => simp only [LiftFrame.Register.unaliased, Small] at dstSmall ⊢; omega
    | y i => simp only [LiftFrame.Register.unaliased, Small] at dstSmall ⊢; omega
  exact ⟨some 0, .placed site (.registers (.move code opcode16 operands fetched sourceRead srcRange dstRange
    aliasFree binding stopAt within offset))⟩

/-- **L4 from the decoded instruction.** The same site from the shape the bridge hands over: a
`move` whose lowering is `move [src] [dst]` with both operands plain registers, the register
ranges of `RegistersBelow` and the one-PC step of `InBlock`. -/
theorem move_register_b0 (inside : PlacementInsideAll) (below : RegistersBelow) (inBlock : InBlock)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace}
    (setting : Setting runtime core real lifted folded)
    (site : FramePlacement core s.frame t.frame)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr} {a b : beam.BeamArg} {src : FullBeam.Src} {dst : Nat}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 64)
    (args : ins.args.val = [a, b])
    (srcPlain : ∀ r isY ty, a ≠ .TypedReg r isY ty) (dstPlain : ∀ r isY ty, b ≠ .TypedReg r isY ty)
    {srcSlot : Nat} (srcReg : Frontend.register a = some srcSlot) (srcOk : src = .reg srcSlot)
    (dstOk : Frontend.register b = some dst)
    (lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins =
      some [.reference (.exec .move [src] [dst])])
    (fetched : folded.fetch s.frame.point = some (.reference (.exec .move [src] [dst])))
    (xNarrow : site.state.lay.nx.val ≤ 1024) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  subst srcOk
  obtain ⟨srcR, rfl, rfl, _⟩ := register_of_decoded srcReg srcPlain
  obtain ⟨dstR, rfl, rfl, dstSmall⟩ := register_of_decoded dstOk dstPlain
  obtain ⟨stop, stopAt, within⟩ := inside runtime core real lifted folded s t _ setting site fetched
    (by simp [instrFamily, primFamily])
  have regs := below runtime core real lifted folded s t ins setting site stop stopAt within code
  have srcRange : srcR.inRange site.state := by
    have := regs srcR.operand (by simp [args])
    cases srcR <;> simpa [RegisterBelow, LiftFrame.Register.operand, LiftFrame.Register.inRange] using this
  have dstRange : dstR.inRange site.state := by
    have := regs dstR.operand (by simp [args])
    cases dstR <;> simpa [RegisterBelow, LiftFrame.Register.operand, LiftFrame.Register.inRange] using this
  have offset := inBlock runtime core real lifted folded s t ins _ setting site code lowered
  obtain ⟨value, sourceRead⟩ := LiftF0Sites.move_read fetched moves
  exact move_register_site site code opcode args fetched (by simpa [FullBeam.Src.read] using sourceRead)
    srcRange dstRange dstSmall xNarrow stopAt within offset

end BeamcProofs.Top.LiftB0Frame
