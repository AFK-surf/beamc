import BeamcProofs.Top.NarrowStackY
import BeamcProofs.Top.LiftB0Frame

/-! # M1 widening, frames package, lift side (F-A): `swap`, `trim`, `init_yregs`

Lift rows for the register-only frame opcodes of the OTP boot closure, stated per placement and
independent of the F0 allowlist, in the shape of E1's `LiftB0Frame` (`allocate` / `deallocate`,
`move`): a placed site gives `∃ width, ContinuingSite`.

* **`swap` (169)**: the lifter reads both operands and exchanges their compiler bindings, the target
  stutters (`RegisterStepSite.swap`); the reference machine reads both registers, then writes the
  first with the second's value and the second with the first's (`LiftGuard.SourceData` `swap`).
* **`trim` (136)**: the lifter shifts its Y bindings down by N and lowers its handler rows' slots
  by N, the target stutters (`RegisterStepSite.trim`); the reference machine shifts its Y window
  and its handlers' catch tags with it (`LiftGuard.SourceTrim.shift`).

Both operands are plain registers (`beam_validator.erl`), X or Y on either side; a Y operand needs
the X area below the reference Y window (`xNarrow`, as in `LiftB0Frame.move_register_site`). -/

namespace BeamcProofs.Top.LiftM1Frames

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftB0Frame (Small read_register register_of_decoded)

variable {World : Type}

/-- A plain register below the reference bank width, with the X area below the Y window, is
unaliased. -/
theorem unaliased_of_small {state : FnLift} {r : Register} (small : Small r)
    (xNarrow : state.lay.nx.val ≤ 1024) : r.unaliased state := by
  cases r <;> simp only [LiftB0Frame.Small, LiftFrame.Register.unaliased] at small ⊢ <;> omega

/-- **The placed `swap` site.** At a placement strictly inside its block whose bytecode is `swap`
(169) between plain unaliased registers, both read, the pair is a continuing site: the dispatch
exchanges the two compiler bindings (`RegisterStepSite.swap`). Shared by the frame family
(`swap_register_b1`, X or Y) and the F0 admission (`LiftF0Sites.placed_swap`, X only). -/
theorem swap_register_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {lifted : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {a b : Register} {va vb : FullVal} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 169)
    (operands : ins.args.val = [a.operand, b.operand])
    (fetched : folded.fetch s.frame.point =
      some (.data ⟨.swap, [.reg a.beamSlot, .reg b.beamSlot], [a.beamSlot, b.beamSlot]⟩))
    (aRead : s.frame.regs a.beamSlot = some va) (bRead : s.frame.regs b.beamSlot = some vb)
    (aRange : a.inRange site.state) (bRange : b.inRange site.state)
    (aSmall : Small a) (bSmall : Small b)
    (aUnaliased : a.unaliased site.state) (bUnaliased : b.unaliased site.state)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have opcode16 : ins.opcode = 169#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨a', b', x, y, first, second, aAt, bAt, readA, readB⟩ :=
    LiftFrame.swap_parts code opcode16 dispatch
  have aIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok a.operand := by
    simp [Slice.index_usize, operands]
  have bIs : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok b.operand := by
    simp [Slice.index_usize, operands]
  obtain rfl := Result.ok_injective (aAt.symm.trans aIs)
  obtain rfl := Result.ok_injective (bAt.symm.trans bIs)
  have aFits : a.liftSlot site.state ≤ U32.max :=
    (Nat.le_of_lt (site.registerWidth.slot_inside aRange)).trans site.registerWidth.2
  have bFits : b.liftSlot site.state ≤ U32.max :=
    (Nat.le_of_lt (site.registerWidth.slot_inside bRange)).trans site.registerWidth.2
  obtain ⟨sameFirst, aBinding⟩ := read_register aFits readA
  subst sameFirst
  obtain ⟨_, bBinding⟩ := read_register bFits readB
  exact ⟨some 0, .placed site (.registers (.swap code opcode16 operands fetched aRead bRead aRange bRange
    aUnaliased bUnaliased aBinding bBinding stopAt within offset))⟩

/-- **`swap` from the decoded instruction.** The same site from the shape the bridge hands over: a
`swap` whose lowering is the data step on its two plain registers, a source step that ran (so both
registers are read), the register ranges of `RegistersBelow` and the one-PC step of `InBlock`. -/
theorem swap_register_b1 (inside : PlacementInsideAll) (below : RegistersBelow) (inBlock : InBlock)
    {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t s' : State World}
    {events : Trace}
    (setting : Setting runtime core real lifted folded)
    (site : FramePlacement core s.frame t.frame)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s')
    {ins : beam.BeamInstr} {left right : beam.BeamArg} {la lb : Nat}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 169)
    (args : ins.args.val = [left, right])
    (leftPlain : ∀ r isY ty, left ≠ .TypedReg r isY ty) (rightPlain : ∀ r isY ty, right ≠ .TypedReg r isY ty)
    (leftReg : Frontend.register left = some la) (rightReg : Frontend.register right = some lb)
    (lowered : LiftGuard.lowerSource site.context s.frame.point.pc ins =
      some [.data ⟨.swap, [.reg la, .reg lb], [la, lb]⟩])
    (fetched : folded.fetch s.frame.point = some (.data ⟨.swap, [.reg la, .reg lb], [la, lb]⟩))
    (xNarrow : site.state.lay.nx.val ≤ 1024) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨aR, rfl, rfl, aSmall⟩ := register_of_decoded leftReg leftPlain
  obtain ⟨bR, rfl, rfl, bSmall⟩ := register_of_decoded rightReg rightPlain
  obtain ⟨stop, stopAt, within⟩ := inside runtime core real lifted folded s t _ setting site fetched
    (by simp [instrFamily])
  have regs := below runtime core real lifted folded s t ins setting site stop stopAt within code
  have aRange : aR.inRange site.state := by
    have := regs aR.operand (by simp [args])
    cases aR <;> simpa [RegisterBelow, LiftFrame.Register.operand, LiftFrame.Register.inRange] using this
  have bRange : bR.inRange site.state := by
    have := regs bR.operand (by simp [args])
    cases bR <;> simpa [RegisterBelow, LiftFrame.Register.operand, LiftFrame.Register.inRange] using this
  have offset := inBlock runtime core real lifted folded s t ins _ setting site code lowered
  have step := moves
  rw [LiftGuard.source_fetch_data runtime folded s fetched] at step
  rcases aRead : s.frame.regs aR.beamSlot with _ | va
  · simp [LiftGuard.SourceData.step, FullBeam.Src.read, aRead] at step
  rcases bRead : s.frame.regs bR.beamSlot with _ | vb
  · simp [LiftGuard.SourceData.step, FullBeam.Src.read, aRead, bRead] at step
  exact swap_register_site site code opcode (by rw [args]) fetched aRead bRead aRange bRange aSmall bSmall
    (unaliased_of_small aSmall xNarrow) (unaliased_of_small bSmall xNarrow) stopAt within offset

/-- **The placed `trim` site.** At a placement strictly inside its block whose bytecode is
`trim N Remaining` (136), the pair is a continuing site (`RegisterStepSite.trim`), inside a
`try`/`catch` region too: the lifter lowers its handler rows' slots by N and the reference machine
shifts its handlers' catch tags with the Y window (`LiftGuard.SourceTrim.shift`). -/
theorem trim_register_site {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {lifted : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    {real : LiftHopGeneric.RealLift core}
    (setting : LiftHopGeneric.Setting runtime core real lifted folded)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow real.beam core true = ok (.Ok ()))
    (site : FramePlacement core s.frame t.frame)
    {ins : beam.BeamInstr} {count remaining : U64} {stop : Usize}
    (code : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : ins.opcode.val = 136)
    (operands : ins.args.val = [.Unsigned count, .Unsigned remaining])
    (fetched : folded.fetch s.frame.point = some (.trim ⟨count.val, remaining.val⟩))
    (small : count.val + remaining.val ≤ 1024)
    (xNarrow : site.state.lay.nx.val ≤ 1024)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  have nyNarrow := BeamcProofs.Top.NarrowStackY.nyNarrow_of_narrow setting narrow site
  have opcode16 : ins.opcode = 136#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have effects : ∀ effect, FnLift.eff site.state site.bytecode = ok effect →
      effect.push = none ∧ effect.pop = none ∧ effect.trim = UScalar.cast .U32 count := fun effect read =>
    site.lifted.computed_trim_effect site.emission code opcode16 operands read
  exact ⟨some 0, .placed site (.registers (.trim code opcode16 operands fetched dispatch effects
    (by omega) nyNarrow xNarrow stopAt within offset))⟩

end BeamcProofs.Top.LiftM1Frames
