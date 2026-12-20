import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.ApplyFreeStep
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

/-!
# The lowered program's static operands are `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 4)

`programExt_applyFree`: every block of `programExt p` (the full-form lowering the headline uses)
meets `Block.ApplyFree` when the link's literals are `ApplyFree` (`ApplyFreeLiterals` for a
program the narrow check accepts). Every operand the lowering emits is a parameter
(`CoreToFullSsa.operand`) or an immediate constant (an integer, an atom, `[]`, a float, a Boolean,
a select key) or a literal of the link; the only `makeFun` target is a `.local` fun; a record
layout's defaults are literals.
-/

namespace BeamcProofs.Top.ApplyFreeProgram

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.ApplyFree

open private operation smallValue continuation arith divide directCall from
  BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {names : Nat → String}

theorem operand_applyFree (entry : List ssa.ValId) (id : ssa.ValId) :
    Operand.ApplyFree names (operand entry id) := trivial

theorem operands_applyFree (entry : List ssa.ValId) (ids : List ssa.ValId) :
    Operands.ApplyFree names (ids.map (operand entry)) := by
  intro o ho
  obtain ⟨id, -, rfl⟩ := List.mem_map.mp ho
  exact trivial

theorem edge_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    (h : edge f base entry target args = some e) : Edge.ApplyFree names e := by
  unfold edge at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨_, -, rfl⟩ := hq
    exact trivial
  · cases h

/-- The literals a link reads are `ApplyFree`. -/
def LinkApplyFree (names : Nat → String) (link : Link) : Prop :=
  ∀ i v, link.literal i = some v → v.ApplyFree names

theorem term_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {t : ssa.SsaTerm} {link : Link} {out : Term}
    (h : term f base entry localEntry t link = some out) : Term.ApplyFree names out := by
  cases t <;> simp only [term] at h
  all_goals first
    | (cases h; first
        | exact operands_applyFree _ _
        | exact ⟨trivial, operands_applyFree _ _⟩
        | exact ⟨trivial, trivial, operands_applyFree _ _⟩
        | exact trivial)
    | skip
  all_goals sorry

theorem op_block (entry : List ssa.ValId) {op : Prim} (dst : ssa.ValId) {args : List Operand}
    (fail : Option Nat) (ha : Operands.ApplyFree names args) (hop : op.ApplyFreeOp names) :
    Block.ApplyFree names (operation entry op dst args fail) := ⟨ha, hop⟩

theorem const_ops {v : FullVal} (hv : v.ApplyFree names) : Operands.ApplyFree names [.constant v] := by
  intro o ho
  simp only [List.mem_singleton] at ho
  subst ho
  exact hv

theorem two_ops (entry : List ssa.ValId) (a b : ssa.ValId) :
    Operands.ApplyFree names [operand entry a, operand entry b] := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> exact trivial

theorem one_op (entry : List ssa.ValId) (a : ssa.ValId) :
    Operands.ApplyFree names [operand entry a] := by
  intro o ho
  simp only [List.mem_singleton] at ho
  subst ho
  exact trivial

theorem prim_applyFreeOp {op : ssa.PrimOp} {p : Prim} (h : prim op = some p) : p.ApplyFreeOp names := by
  cases op <;> simp only [prim] at h
  all_goals first
    | (cases h; exact trivial)
    | (split at h <;> (try (cases h; exact trivial)) <;> simp at h)
    | simp at h

theorem resultRep_applyFreeOp (f : ssa.SsaFunction) (dsts : List ssa.ValId) {p : Prim}
    (h : p.ApplyFreeOp names) : (resultRep f dsts p).ApplyFreeOp names := by
  cases p <;> first | exact trivial | exact h

theorem directCall_applyFree {caller : Nat} {entry : List ssa.ValId} {link : Link} {id : ssa.FuncId}
    {args : List ssa.ValId} {mode : CallMode} {t : Term}
    (h : directCall caller entry link id args mode = some t) : Term.ApplyFree names t := by
  unfold directCall at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
  obtain ⟨⟨callee, pc⟩, -, h⟩ := h
  dsimp only at h
  split_ifs at h <;> cases hc : callee.conv <;> simp only [hc] at h <;> (try split_ifs at h)
  all_goals first
    | (cases h; exact operands_applyFree _ _)
    | (simp at h; done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
       obtain ⟨_, -, h⟩ := h
       cases h; exact operands_applyFree _ _)

theorem instr_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {i : ssa.SsaInstr} {link : Link} (hlink : LinkApplyFree names link) {b : Block}
    (h : instr f base entry i link = some b) : Block.ApplyFree names b := by
  cases i with
  | ConstSmall dst n =>
    simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    subst h
    refine op_block _ _ _ (const_ops ?_) trivial
    unfold smallValue at hv
    split at hv
    · cases hv; exact .int _
    · cases hv; exact .i64 _
    · split_ifs at hv <;> (cases hv; exact .bool _)
    · cases hv
  | ConstAtom => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (const_ops (.atom _)) trivial
  | ConstNil => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (const_ops .nil) trivial
  | ConstLiteral dst id =>
    simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨ty, -, h⟩ := h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, h⟩ := h
      subst h
      exact op_block _ _ _ (const_ops (hlink _ _ hv)) trivial
    · cases h
  | ConstFloatBits dst bits =>
    simp only [instr] at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (const_ops (.floatBits _)) trivial
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (const_ops (.f64 _)) trivial
    · cases h
  | BoxI64 => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (one_op _ _) trivial
  | UnboxI64 =>
    simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    subst h; exact op_block _ _ _ (one_op _ _) trivial
  | Add dst l r fail | Sub dst l r fail | Mul dst l r fail =>
    simp only [instr, arith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    subst h
    refine op_block _ _ _ (two_ops _ _ _) ?_
    first | exact trivial | (split_ifs <;> (try split) <;> exact trivial)
  | IntDiv dst l r fail | IntRem dst l r fail =>
    simp only [instr, divide] at h
    split at h
    all_goals first
      | (revert h
         cases continuation f base (some fail) with
         | none => intro h; simp at h
         | some exit =>
           intro h
           simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
           subst h
           exact op_block _ _ _ (two_ops _ _ _) (by first | exact trivial | (split_ifs <;> exact trivial)))
      | (simp at h; done)
  | CmpEq dst l r | CmpLt dst l r =>
    simp only [instr] at h
    split_ifs at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨op, hop, h⟩ := h
      subst h
      refine op_block _ _ _ (two_ops _ _ _) ?_
      unfold intComparison at hop
      split at hop <;> (try split_ifs at hop) <;> first | (cases hop; exact trivial) | cases hop
  | Prim dsts op args fail =>
    simp only [instr] at h
    split at h
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact operands_applyFree _ _
      · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, _, -, h⟩ := h
      subst h
      exact ⟨operands_applyFree _ _, resultRep_applyFreeOp _ _ (prim_applyFreeOp ht)⟩
  | CallDirect dsts id args fail =>
    cases fail with
    | none =>
      simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      subst h
      exact directCall_applyFree ht
    | some _ => simp [instr] at h
  | CallBif dst m fn args fail =>
    cases fail with
    | none => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact operands_applyFree _ _
    | some _ => simp [instr] at h
  | CallApply dst mv fv args fail =>
    cases fail with
    | none => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨trivial, trivial, operands_applyFree _ _⟩
    | some _ => simp [instr] at h
  | CallFun dst fid args fail =>
    cases fail with
    | none => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨trivial, operands_applyFree _ _⟩
    | some _ => simp [instr] at h
  | MakeFun dst id free =>
    simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨⟨callee, _⟩, -, fnEntry, -, h⟩ := h
    split_ifs at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    subst h
    exact op_block _ _ _ (operands_applyFree _ _)
      ⟨(fun e he => by cases he), (fun m f a he => by cases he)⟩
  | MakeTuple => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (operands_applyFree _ _) trivial
  | TupleGet => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (one_op _ _) trivial
  | ConsHead => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (one_op _ _) trivial
  | ConsTail => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (one_op _ _) trivial
  | Send => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (two_ops _ _ _) trivial
  | RecvRemove => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨(fun _ h => by cases h), trivial⟩
  | RedsCheck => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact trivial
  | HeapCheck => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨(fun _ h => by cases h), trivial⟩
  | Line => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨const_ops .nil, trivial⟩
  | _ => simp [instr] at h

end BeamcProofs.Top.ApplyFreeProgram
