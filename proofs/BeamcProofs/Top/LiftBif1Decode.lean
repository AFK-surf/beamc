import BeamcProofs.Top.LiftArithmeticEdge

/-! # The decoded `bif1` (10) and `gc_bif1` (124)

The operands of the two opcodes, and the call that the front end lowers them to. -/

namespace BeamcProofs.Top.LiftBif1Decode

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

/-- The arguments of `bif1` (10) and `gc_bif1` (124). -/
def bifArgs (gc : Bool) (fail live imported a c : beam.BeamArg) : List beam.BeamArg :=
  if gc then [fail, live, imported, a, c] else [fail, imported, a, c]

/-- `bif1` (10) and `gc_bif1` (124). -/
theorem bif1_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (gc : Bool) (at_ : lowerSingle ctx pc (if gc then 124 else 10) args = some i) :
    ∃ fail live index a c f, args = bifArgs gc fail live (.Unsigned index) a c ∧
      ctx.failTarget fail = some f ∧ Frontend.lowerBif ctx f index [a] c = some i := by
  cases gc with
  | false =>
    match args, at_ with
    | [fail, u, a, c], at_ =>
      cases u with
      | Unsigned index =>
        obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
          Frontend.lowerBif ctx f index [a] c) = some i from at_)
        exact ⟨fail, .Nil, index, a, c, f, rfl, hf, at_⟩
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, u], at_ => cases u <;> cases at_
    | [_, u, _], at_ => cases u <;> cases at_
    | _ :: u :: _ :: _ :: _ :: _, at_ => cases u <;> cases at_
  | true =>
    match args, at_ with
    | [fail, l, u, a, c], at_ =>
      cases l with
      | Unsigned live =>
        cases u with
        | Unsigned index =>
          obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
            Frontend.lowerBif ctx f index [a] c) = some i from at_)
          exact ⟨fail, .Unsigned live, index, a, c, f, rfl, hf, at_⟩
        | _ => cases at_
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, l], at_ => cases l <;> cases at_
    | [_, l, u], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _], at_ => cases l <;> cases u <;> cases at_
    | _ :: l :: u :: _ :: _ :: _ :: _, at_ => cases l <;> cases u <;> cases at_

end BeamcProofs.Top.LiftBif1Decode
