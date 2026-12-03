import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLink

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open Compaction (blockOperands)
open Extracted
open Extracted.CoreToFullSsa (operand slot)
open BeamcProofs.Ssa (bind_eq_ok push_ok deref_val)

theorem verifier_append_operands {initial input output : alloc.vec.Vec ssa.ValId}
    (computed : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone initial input.deref = ok output) :
    output.val = initial.val ++ input.val := by
  unfold alloc.vec.Vec.extend_from_slice at computed
  split at computed
  · change Std.bind (List.clone _ _) _ = _ at computed
    rw [bind_eq_ok] at computed
    obtain ⟨cloned, copied, produced⟩ := computed
    have specification := List.clone_spec
      (clone := ssa.ValId.Insts.CoreCloneClone.clone)
      (l := input.deref.val) (fun _ _ => rfl)
    rw [copied] at specification
    have content := ((WP.spec_ok cloned).mp specification).1
    rw [← Result.ok_injective produced]
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, content, deref_val]
  · simp at computed

/-- CoreSSA verifier operands at an instruction. -/
def verifierInstructionUses : ssa.SsaInstr → List ssa.ValId
  | .BoxI64 _ src | .UnboxI64 _ src _ | .TupleGet _ src _ | .ConsHead _ src | .ConsTail _ src => [src]
  | .Add _ lhs rhs _ | .Sub _ lhs rhs _ | .Mul _ lhs rhs _ | .IntDiv _ lhs rhs _ | .IntRem _ lhs rhs _
  | .CmpEq _ lhs rhs | .CmpLt _ lhs rhs | .MakeCons _ lhs rhs | .Send _ lhs rhs _ => [lhs, rhs]
  | .MakeTuple _ args _ | .CallDirect _ _ args _ | .CallBif _ _ _ args _
  | .MakeFun _ _ args | .Prim _ _ args _ => args.val
  | .CallApply _ modAtom funAtom args _ => modAtom :: funAtom :: args.val
  | .CallFun _ fn args _ => fn :: args.val
  | .RecvWait timeout _ => timeout.toList
  | _ => []

/-- The list is exactly the data consumed by the production verifier. -/
theorem verifierInstructionUses_eq {instruction : ssa.SsaInstr} {values : alloc.vec.Vec ssa.ValId}
    (computed : ssa.verify.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierInstructionUses instruction := by
  cases instruction <;> simp only [verifierInstructionUses, ssa.verify.instr_uses] at computed ⊢
  case' RecvWait timeout _ => cases timeout
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        replace more := push_ok _ _ _ more
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | replace computed := verifier_append_operands computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append, Option.toList]

/-- The supported reference exits read these IDs in verifier order. A
switch is rejected by the reference bridge. -/
def verifierTerminatorUses : ssa.SsaTerm → List ssa.ValId
  | .Return args | .Jump _ args | .TailCallDirect _ args | .TailCallBif _ _ args => args.val
  | .Branch cond _ yes _ no => cond :: (yes.val ++ no.val)
  | .TailCallApply m f args => m :: f :: args.val
  | .TailCallFun f args => f :: args.val
  | .Raise _ reason => [reason]
  | .Unreachable => []
  | .Switch val _ cases _ defaultArgs =>
    val :: ((cases.val.flatMap fun arm => arm.args.val) ++ defaultArgs.val)

theorem verifierTerminatorUses_eq {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link}
    {source : ssa.SsaTerm} {actual : Term} {values : alloc.vec.Vec ssa.ValId}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (computed : ssa.verify.term_uses source (alloc.vec.Vec.new ssa.ValId) = ok values) :
    values.val = verifierTerminatorUses source := by
  cases source
  case Switch => cases lowered
  all_goals simp only [verifierTerminatorUses, ssa.verify.term_uses] at computed ⊢
  all_goals
    repeat' first
      | change Std.bind _ _ = _ at computed
        rw [bind_eq_ok] at computed
        obtain ⟨_, more, computed⟩ := computed
        first
        | replace more := push_ok _ _ _ more
        | replace more := verifier_append_operands more
  all_goals
    first
    | replace computed := push_ok _ _ _ computed
    | replace computed := verifier_append_operands computed
    | cases Result.ok_injective computed
  all_goals
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from,
      Slice.from_val, List.nil_append, List.cons_append]


open Lean Elab Tactic in
local elab "simplifyLowered" helper:ident h:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))
  evalTactic (← `(tactic| simp only [$decl:ident] at $h:ident))

open Lean Elab Tactic in
local elab "simplifyLoweredGoal" helper:ident : tactic => do
  let moduleName := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  let decl := mkIdent (Lean.mkPrivateNameCore moduleName (moduleName.append helper.getId))
  evalTactic (← `(tactic| simp only [$decl:ident]))

theorem reference_bind_success (p : Option α) (next : α → Option β) (result : β) :
    (do let value ← p; next value : Option β) = some result ↔
      ∃ value, p = some value ∧ next value = some result := by
  cases p <;> simp

private theorem reference_operands_slots (entry : List ssa.ValId) (values : List ssa.ValId) :
    (values.map (operand entry)).flatMap operandSlots = values.map (slot entry) := by
  induction values with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.flatMap_cons, operand, operandSlots, List.singleton_append, ih]

set_option maxHeartbeats 1200000 in
/-- Every reference instruction reads exactly the registers named by
the verifier, in the same order. Constants occupy no register slot. -/
theorem lowered_instruction_read_slots {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {source : ssa.SsaInstr} {actual : Block}
    (lowered : CoreToFullSsa.instr f base entry source link = some actual) :
    (blockOperands actual).flatMap operandSlots = (verifierInstructionUses source).map (slot entry) := by
  cases source
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  all_goals simp only [CoreToFullSsa.instr] at lowered
  all_goals
    repeat' first
      | contradiction
      | rw [reference_bind_success] at lowered
        obtain ⟨_, _, lowered⟩ := lowered
      | rw [Option.map_eq_some_iff] at lowered
        obtain ⟨_, lowered, rfl⟩ := lowered
        try simplifyLoweredGoal operation
      | simplifyLowered arith lowered
      | simplifyLowered divide lowered
      | simplifyLowered directCall lowered
      | split at lowered
      | have equal := Option.some.inj lowered
        clear lowered
        cases equal
        try simplifyLoweredGoal operation
  all_goals
    simp_all (config := {failIfUnchanged := false}) [blockOperands, controlOperands, verifierInstructionUses,
      reference_operands_slots, operand, operandSlots]


private theorem zip_second {α β : Type} (first : List α) (second : List β)
    (equal : first.length = second.length) : (first.zip second).map Prod.snd = second := by
  induction first generalizing second with
  | nil => cases second <;> simp_all
  | cons item rest ih =>
    cases second with
    | nil => simp at equal
    | cons value tail =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at equal
      simp only [List.zip_cons_cons, List.map_cons, ih tail equal]

private theorem edge_read_operands {f : ssa.SsaFunction} {base : Nat} {entry args : List ssa.ValId}
    {destination : ssa.BlockId} {actual : Edge}
    (lowered : CoreToFullSsa.edge f base entry destination args = some actual) :
    actual.arguments.map Prod.snd = args.map (operand entry) := by
  unfold CoreToFullSsa.edge at lowered
  obtain ⟨target, _, lowered⟩ := (reference_bind_success _ _ _).mp lowered
  split at lowered
  · next equal =>
      cases Option.some.inj lowered
      simp only [List.map_map]
      change (target.params.val.zip args).map (operand entry ∘ Prod.snd) = _
      rw [← List.map_map, zip_second target.params.val args equal]
  · cases lowered

set_option maxHeartbeats 1200000 in
/-- Every register used by a lowered terminator is a verifier operand.
A jump uses a constant condition and repeats its one edge. -/
theorem lowered_terminator_read_slots {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {source : ssa.SsaTerm}
    {actual : Term} {readSlot : Nat}
    (lowered : CoreToFullSsa.term f base entry resolve source link = some actual)
    (used : readSlot ∈ (controlOperands actual).flatMap operandSlots) :
    readSlot ∈ (verifierTerminatorUses source).map (slot entry) := by
  cases source <;> simp only [CoreToFullSsa.term] at lowered
  all_goals
    repeat' first
      | contradiction
      | rw [reference_bind_success] at lowered
        obtain ⟨_, edgeRead, lowered⟩ := lowered
        try replace edgeRead := edge_read_operands edgeRead
      | rw [Option.map_eq_some_iff] at lowered
        obtain ⟨_, lowered, rfl⟩ := lowered
      | simplifyLowered directCall lowered
      | split at lowered
      | have equal := Option.some.inj lowered
        clear lowered
        cases equal
  all_goals
    simp_all (config := {failIfUnchanged := false}) [controlOperands, verifierTerminatorUses,
      reference_operands_slots, operand, operandSlots, List.flatMap_append]

end BeamcProofs.Opt.FullPassSound.Gvn
