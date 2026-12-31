import BeamcProofs.Opt.FullPassSound.Licm.ReferenceWalk
import BeamcProofs.Opt.FullPassSound.Licm.RegisterAgreement

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open Spec FullMachine FullSsa
open Gvn (ReferenceFunctionCode ReferenceWriteSite instructionCount)
open Extracted.CoreToFullSsa (slot)

/-- Transfers within an activation after its most recent entrance into
the natural loop. A resumed call accounts for the same caller result writes. -/
def LoopTransfer {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base) (runtime : Runtime World)
    (members : opt.util.BitSet) (before after : State World) : Prop :=
  ∃ writes, ∃ point : SourcePoint f,
    code.cfg.contains before.frame.point.pc ∧
    code.cfg.edge before.frame.point.pc after.frame.point.pc writes ∧
    FunctionTransfer runtime program before after writes ∧
    point.pc base = after.frame.point.pc ∧ bmem members point.row.val = true

/-- Each source register defined outside the body retains its value from
loop entry across all local transfers inside the body. -/
theorem outside_register_unchanged {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {members : opt.util.BitSet}
    {first current : State World}
    (within : Relation.ReflTransGen (LoopTransfer code runtime members) first current)
    (checked : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    {id : ssa.ValId} {writer : SourcePoint f}
    (writtenAt : ReferenceWriteSite f base id (writer.pc base))
    (exterior : bmem members writer.row.val = false) :
    current.frame.regs (slot code.entry.params.val id) = first.frame.regs (slot code.entry.params.val id) := by
  induction within with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨writes, point, withinCode, edge, taken, address, interior⟩ := step
    rw [← ih]
    apply taken.registers.unchanged
    intro written
    have samePc := code.write_only_at (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify checked) fits writtenAt withinCode edge written
    have same := SourcePoint.pc_injective (address.trans samePc)
    rw [same, exterior] at interior
    cases interior

end BeamcProofs.Opt.FullPassSound.Licm
