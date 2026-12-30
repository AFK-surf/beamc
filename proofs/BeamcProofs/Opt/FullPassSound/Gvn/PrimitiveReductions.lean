import BeamcProofs.Spec.FullPrim

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Spec

local elab "primitiveHelper%" helper:ident : term => do
  let moduleName := `BeamcProofs.Spec.FullPrim
  let decl := Lean.mkPrivateNameCore moduleName ((`BeamcProofs.Spec).append helper.getId)
  Lean.mkConstWithLevelParams decl

open Lean Elab Tactic in
local elab "unfoldPrimitive" helper:ident : tactic => do
  let decl := mkIdent
    (Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim ((`BeamcProofs.Spec).append helper.getId))
  evalTactic (← `(tactic| unfold $decl:ident))

private abbrev mapPutManyImpl := primitiveHelper% mapPutMany

private def KeepsReductions (reds : Nat) : PrimOutcome World → Prop
  | .malformed => True
  | .values _ process _ | .failed _ process _ => process.reds = reds


private theorem map_put_keeps_reductions (exact : Bool) (process : Process World)
    (entries : List (FullVal × FullVal)) (args : List FullVal) :
    KeepsReductions process.reds (mapPutManyImpl exact process entries args) := by
  cases args with
  | nil => rfl
  | cons key tail =>
    cases tail with
    | nil => exact True.intro
    | cons value rest =>
      unfoldPrimitive mapPutMany
      split
      · rfl
      · exact map_put_keeps_reductions exact process _ rest
termination_by args.length

private theorem independent_keeps_reductions (runtime : Runtime World)
    (process : Process World) (op : Prim) (operands : List FullVal) :
    KeepsReductions process.reds ((primitiveHelper% evalIndependent) runtime process op operands) := by
  unfoldPrimitive evalIndependent
  split
  all_goals
    try first
    | exact map_put_keeps_reductions _ _ _ _
    | (unfoldPrimitive arithmetic; unfold arithOutcome)
    | unfoldPrimitive fixnumCheckedOutcome
    | unfoldPrimitive divRem
    | unfoldPrimitive consume
    | unfoldPrimitive mapGetMany
    | unfoldPrimitive floatArith
    | unfoldPrimitive bsGetFloatAt
  all_goals
    repeat' first
      | exact True.intro
      | rfl
      | exact runtime.lookIn_reds process
      | split
      | dsimp only; split
      | unfoldPrimitive consumeDecoded

/-- Primitive operations can change the heap, mailbox or oracle world.
The charge instruction and control transfers own the reduction counter. -/
theorem primitive_keeps_reductions (runtime : Runtime World) (actor : Nat)
    (process : Process World) (op : Prim) (operands : List FullVal) :
    KeepsReductions process.reds (op.eval runtime actor process operands) := by
  unfold Prim.eval
  split
  all_goals
    first
    | exact independent_keeps_reductions runtime process op operands
    | (generalize hr : runtime.callBif process actor _ _ _ = r
       have hh := congrArg (fun r : BifOutcome × Process World × Trace => r.2.1.reds) hr
       simp only [Runtime.callBif_reds] at hh
       obtain ⟨o, u, t⟩ := r
       dsimp only at hh
       cases o <;> first | exact hh.symm | exact True.intro)
    | (split
       · exact True.intro
       · generalize hr : runtime.callBif process actor _ _ _ = r
         have hh := congrArg (fun r : BifOutcome × Process World × Trace => r.2.1.reds) hr
         simp only [Runtime.callBif_reds] at hh
         obtain ⟨o, u, t⟩ := r
         dsimp only at hh
         cases o <;> exact hh.symm)
    | repeat' first
        | exact True.intro
        | rfl
        | split

end BeamcProofs.Opt.FullPassSound.Gvn
