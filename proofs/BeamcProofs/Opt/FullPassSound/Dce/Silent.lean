import BeamcProofs.Opt.Extracted.InstDceFull
import BeamcProofs.Opt.FullPassSound.Shared.ArithmeticFacts

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Extracted.InstDceFull (Agree skipped_primitive)

/-- The existing checked range calculation discharges the DCE replay
obligation for a dead result of a raw integer operation. -/
theorem facts_implies_dce_silent (runtime : Runtime World) (state : State World)
    (op : I64Op) (left right : Int64) {args : List Operand} {dst : Nat}
    {live : Nat → Bool} {target : RegFile} {leftFact rightFact resultFact : witness.ValFact}
    (agree : Agree live state.frame.regs target) (dead : live dst = false)
    (read : args.mapM (Operand.read state.frame.regs) = some [.i64 left, .i64 right])
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) leftFact rightFact =
      ok (some resultFact))
    (leftValid : FactsProofs.gamma leftFact (.int left.toInt))
    (rightValid : FactsProofs.gamma rightFact (.int right.toInt)) :
    let value := FullVal.i64 (Int64.ofInt (op.eval left.toInt right.toInt))
    execPrim runtime state ⟨.checkedI64 op, args, [dst], none⟩ =
      .next [] (state.advance.withRegs (state.frame.regs.write dst value)) ∧
    Agree live (state.frame.regs.write dst value) target :=
  skipped_primitive runtime state _ agree dead rfl read
    (checked_i64_eval_of_facts op left right certified leftValid rightValid runtime
      state.currentModule state.process)

end BeamcProofs.Opt.FullPassSound.Dce
