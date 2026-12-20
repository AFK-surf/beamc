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

theorem term_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {t : ssa.SsaTerm} {link : Link} {out : Term}
    (h : term f base entry localEntry t link = some out) : Term.ApplyFree names out := by
  cases t with
  | Return values => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact operands_applyFree _ _
  | Jump dst args =>
    simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    exact ⟨(by exact .bool _), edge_applyFree he, edge_applyFree he⟩
  | Branch cond yes ys no ns =>
    simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, n, hn, h⟩ := h
    subst h
    exact ⟨trivial, edge_applyFree hy, edge_applyFree hn⟩
  | TailCallDirect callee args =>
    simp only [term] at h
    split at h
    · exact directCall_applyFree h
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      subst h
      exact operands_applyFree _ _
  | TailCallBif => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact operands_applyFree _ _
  | TailCallFun => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨trivial, operands_applyFree _ _⟩
  | TailCallApply => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨trivial, trivial, operands_applyFree _ _⟩
  | Unreachable => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact trivial
  | _ => simp [term] at h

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
    rotate_left 2
    · simp at h
    all_goals
      cases hc : continuation f base (some fail) with
      | none => simp [hc] at h
      | some exit =>
        simp [hc] at h
        subst h
        exact op_block _ _ _ (two_ops _ _ _) (by first | exact trivial | (split_ifs <;> exact trivial))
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


/-! ## The extended lowering -/

/-- The record layouts a lowering context resolves have `ApplyFree` defaults. -/
abbrev CtxApplyFree (names : Nat → String) (ctx : ExtCtx) : Prop :=
  ∀ (i : Nat) (v : FullVal), ctx.literals[i]?.join = some v → v.ApplyFree names

theorem layout_applyFree {ctx : ExtCtx} (hctx : CtxApplyFree names ctx) {m n : Nat}
    {layout : RecordLayout} (h : ctx.layout m n = some (some layout)) :
    ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.ApplyFree names := by
  unfold ExtCtx.layout at h
  split at h
  · cases h
  · rename_i r _
    by_cases hlen : r.field_atoms.val.length ≠ r.field_defaults.val.length
    · simp [hlen] at h
    · rw [if_neg hlen] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨defaults, hdefs, h⟩ := h
      cases h
      intro d hd v hv
      obtain ⟨⟨field, value⟩, -, hq⟩ :=
        BeamcProofs.Sim.ApplyFree.forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hdefs) d hd
      dsimp only at hq
      split at hq
      · cases hq; cases hv
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hq
        obtain ⟨w, hw, hq⟩ := hq
        cases hq; cases hv
        exact hctx _ _ hw

theorem testPrim_applyFreeOp {op : ssa.PrimOp} {p : Prim} (h : testPrim op = some p) :
    p.ApplyFreeOp names := by
  cases op <;> simp only [testPrim] at h
  all_goals first
    | (cases h; exact trivial)
    | (split at h <;> first | (cases h; exact trivial) | simp at h)
    | simp at h

theorem putRecordExt_applyFreeOp {ctx : ExtCtx} (hctx : CtxApplyFree names ctx)
    {record : ssa.RecordRef} {create : Bool} {keys : List Nat} {p : Prim}
    (h : putRecordExt ctx record create keys = some p) : p.ApplyFreeOp names := by
  unfold putRecordExt at h
  split at h
  · cases h; exact trivial
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ol, hol, layout, hl, h⟩ := h
    cases h
    subst hl
    exact layout_applyFree hctx hol
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ol, hol, h⟩ := h
    cases h
    cases ol with
    | none => exact trivial
    | some layout =>
      simp only [Option.filter]
      split
      · exact layout_applyFree hctx hol
      · exact trivial
  · cases h

theorem primExt_applyFreeOp {ctx : ExtCtx} (hctx : CtxApplyFree names ctx) {op : ssa.PrimOp}
    {p : ExtPrim} (h : primExt ctx op = some p) : ExtPrim.ApplyFreeOp names p := by
  unfold primExt at h
  split at h
  · rename_i old hold
    cases h
    exact prim_applyFreeOp hold
  · split at h
    all_goals first
      | (cases h; exact trivial)
      | (simp at h; done)
      | (obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
         cases h
         first | exact trivial | exact putRecordExt_applyFreeOp hctx hq)
      | (simp only [getInteger, Option.some.injEq] at h; subst h; exact trivial)
      | (obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
         cases h
         unfold getFloat at hq
         split at hq
         · cases hq
         · cases hq; exact trivial)

theorem boxResult_applyFreeOp (f : ssa.SsaFunction) (dsts : List ssa.ValId) {p : ExtPrim}
    (h : ExtPrim.ApplyFreeOp names p) : ExtPrim.ApplyFreeOp names (boxResult f dsts p) := by
  cases p with
  | reference op => exact resultRep_applyFreeOp f dsts h
  | _ => simp only [boxResult]; split <;> exact h

theorem primitiveBlock_applyFree {f : ssa.SsaFunction} {base : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat}
    (hop : ExtPrim.ApplyFreeOp names op) (ha : Operands.ApplyFree names args) :
    Block.ApplyFree names (primitiveBlock f base op args writes raw lowered) := by
  unfold primitiveBlock
  split
  · exact ⟨hop, ha⟩
  · unfold lowerPrimitive
    split
    · exact ⟨ha, hop⟩
    · exact ⟨ha, trivial⟩
    · exact ⟨ha _ (List.mem_singleton_self _), .nil⟩
    · exact ⟨hop, ha⟩

theorem createBinWithUtf_mem {α : Type} :
    ∀ {segs : List ssa.BsSegment} {args : List α} {out : List BinSegment × List α},
      createBinWithUtf segs args = some out → ∀ o ∈ out.2, o ∈ args
  | [], [], out, h => by simp [createBinWithUtf] at h; subst h; simp
  | [], _ :: _, _, h => by simp [createBinWithUtf] at h
  | seg :: tail, args, out, h => by
    unfold createBinWithUtf at h
    have step : ∀ (op : BinSegment) (kept remaining : List α),
        (∀ o ∈ kept, o ∈ args) → (∀ o ∈ remaining, o ∈ args) →
        ((createBinWithUtf tail remaining).bind fun x =>
          some (op :: x.1, kept ++ x.2)) = some out → ∀ o ∈ out.2, o ∈ args := by
      intro op kept remaining hk hr hb
      obtain ⟨⟨suffix, ops⟩, hrest, hb⟩ := Option.bind_eq_some_iff.mp hb
      cases hb
      intro o ho
      rcases List.mem_append.mp ho with ho | ho
      · exact hk o ho
      · exact hr o (createBinWithUtf_mem hrest o ho)
    split at h
    · obtain ⟨⟨op, kept, rem⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, -, hm⟩ := Option.map_eq_some_iff.mp hm
      cases hm
      exact step _ _ _ (fun _ h => by cases h) (fun _ h => h) h
    · rename_i value size rest
      split at h
      · obtain ⟨⟨op, kept, rem⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
        cases hm
        exact step _ _ _ (fun o ho => by simp at ho; subst ho; simp)
          (fun o ho => by simp [ho]) h
      · obtain ⟨⟨op, kept, rem⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_, -, hm⟩ := Option.map_eq_some_iff.mp hm
        cases hm
        exact step _ _ _ (fun o ho => by simp at ho; rcases ho with rfl | rfl <;> simp)
          (fun o ho => by simp [ho]) h
    · simp at h

theorem createBinWithUtf_operands {entry : List ssa.ValId} {segs : List ssa.BsSegment}
    {ids : List ssa.ValId} {segments : List BinSegment} {ops : List Operand}
    (h : createBinWithUtf segs (ids.map (operand entry)) = some (segments, ops)) :
    Operands.ApplyFree names ops := by
  intro o ho
  obtain ⟨id, -, rfl⟩ := List.mem_map.mp (createBinWithUtf_mem h o ho)
  exact trivial

theorem instrExt_applyFree {ctx : ExtCtx} (hctx : CtxApplyFree names ctx) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : Link}
    (hlink : LinkApplyFree names link) {resume : Option Edge}
    (hres : ∀ e, resume = some e → Edge.ApplyFree names e) {b : Block}
    (h : instrExt ctx f base entry i link resume = some b) : Block.ApplyFree names b := by
  unfold instrExt at h
  split at h
  · split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨blk, hblk, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact instr_applyFree (b := .control _) hlink hblk
      · cases h
    · unfold bifFailure at h
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨_, -, h⟩ := h
        subst h; exact ⟨operands_applyFree _ _, trivial⟩
      · split at h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨_, -, h⟩ := h
          subst h; exact ⟨operands_applyFree _ _, trivial⟩
        · cases h
      · cases h
  · split at h
    · cases h
      have hb := instr_applyFree hlink (by assumption)
      exact primitiveBlock_applyFree hb.2 hb.1
    · cases h
      exact instr_applyFree hlink (by assumption)
    · split at h
      · simp only [Option.bind_eq_bind] at h
        split at h
        all_goals first
          | (simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact trivial)
          | (split at h
             · simp only [Option.some.injEq] at h; subst h; exact ⟨const_ops .nil, trivial⟩
             · cases h)
          | (obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             exact ⟨trivial, trivial, trivial, operands_applyFree _ _⟩)
          | (obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             exact primitiveBlock_applyFree (testPrim_applyFreeOp ht) (operands_applyFree _ _))
          | (obtain ⟨⟨translated, operands⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             unfold primitiveWithOperands at ht
             split at ht
             · rename_i tr htr
               cases ht
               exact primitiveBlock_applyFree (boxResult_applyFreeOp _ _ (primExt_applyFreeOp hctx htr))
                 (operands_applyFree _ _)
             · split at ht
               · cases ht
                 exact primitiveBlock_applyFree (boxResult_applyFreeOp _ _ trivial)
                   (fun _ h => by cases h)
               · simp only [Option.bind_eq_bind] at ht
                 obtain ⟨⟨segs, ops⟩, hseg, ht⟩ := Option.bind_eq_some_iff.mp ht
                 simp only [Option.pure_def, Option.some.injEq] at ht
                 cases ht
                 exact primitiveBlock_applyFree (boxResult_applyFreeOp _ _ trivial)
                   (createBinWithUtf_operands hseg)
               · cases ht)
      · cases h; exact ⟨trivial, two_ops _ _ _⟩
      · split at h
        · cases h; exact trivial
        · cases h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨expired, hexp, next, hnext, h⟩ := h
        subst h
        exact ⟨trivial, hres _ hnext⟩
      · obtain ⟨next, hnext, h⟩ := Option.map_eq_some_iff.mp h
        subst h
        exact hres _ hnext
      · cases h

theorem termExt_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : Link} {t : Term}
    (h : termExt f base entry control link = some t) : Term.ApplyFree names t := by
  unfold termExt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, h⟩ := h
    subst h
    exact ⟨trivial, .nil⟩
  · exact term_applyFree h

theorem lowerSelect_applyFree {kind : SelectKind} {value : Operand} {cases : List (FullVal × Edge)}
    {fallback : Edge} {pc : Nat} (hv : Operand.ApplyFree names value)
    (hcases : ∀ c ∈ cases, Edge.ApplyFree names c.2) (hkeys : ∀ c ∈ cases, c.1.ApplyFree names)
    (hfb : Edge.ApplyFree names fallback) :
    Block.ApplyFree names (lowerSelect kind value cases fallback pc) := by
  have hsd : ∀ k v, Edge.ApplyFree names (selectDestination k v cases fallback) := by
    intro k v
    rcases BeamcProofs.Sim.ApplyFree.selectDestination_mem k v cases fallback with he | ⟨c, hc, he⟩
    · rw [he]; exact hfb
    · rw [he]; exact hcases c hc
  have hsel : ∀ k, Block.ApplyFree names (.ext (.select k value cases fallback)) :=
    fun _ => ⟨hv, hfb, hcases⟩
  cases value with
  | constant v => simp only [lowerSelect]; exact ⟨.bool _, hsd _ _, hsd _ _⟩
  | param n =>
    cases kind with
    | tupleArity => simp only [lowerSelect]; exact hsel _
    | exact =>
      rcases cases with _ | ⟨⟨key, yes⟩, _ | ⟨c2, rest⟩⟩
      · simp only [lowerSelect]; exact hsel _
      · have hk : key.ApplyFree names := hkeys (key, yes) (List.mem_singleton_self _)
        have hops : Operands.ApplyFree names [.param n, .constant key] := by
          intro o ho
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl
          · exact trivial
          · exact hk
        simp only [lowerSelect]
        split_ifs
        · exact ⟨hops, trivial⟩
        · exact ⟨hops, trivial⟩
        · exact hsel _
        · exact hsel _
      · simp only [lowerSelect]; exact hsel _

theorem termBlockExt_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : Link} {pc : Nat} {b : Block}
    (h : termBlockExt f base entry control link pc = some b) : Block.ApplyFree names b := by
  unfold termBlockExt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨lowered, hl, fb, hfb, h⟩ := h
    subst h
    refine lowerSelect_applyFree trivial ?_ ?_ (edge_applyFree hfb)
    · intro c hc
      obtain ⟨sc, -, hsc⟩ := BeamcProofs.Sim.ApplyFree.forall₂_mem_right'
        (List.mapM_eq_some_iff_forall₂.mp hl) c hc
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hsc
      exact edge_applyFree he
    · intro c hc
      obtain ⟨sc, -, hsc⟩ := BeamcProofs.Sim.ApplyFree.forall₂_mem_right'
        (List.mapM_eq_some_iff_forall₂.mp hl) c hc
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hsc
      unfold switchKey
      split
      · exact .int _
      · exact .atom _
  · obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    exact termExt_applyFree ht


/-! ## Blocks, functions, modules, the program -/

theorem resumeEdge_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {t : ssa.SsaTerm} : ∀ e, resumeEdge f base entry t = some e → Edge.ApplyFree names e := by
  intro e h
  unfold resumeEdge at h
  split at h
  · exact edge_applyFree h
  · cases h

theorem bodyExt_applyFree {ctx : ExtCtx} (hctx : CtxApplyFree names ctx) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} (hlink : LinkApplyFree names link)
    {resume : Option Edge} (hres : ∀ e, resume = some e → Edge.ApplyFree names e) :
    ∀ {instrs : List ssa.SsaInstr} {rows : List Block},
      bodyExt ctx f base entry link resume instrs = some rows → ∀ b ∈ rows, Block.ApplyFree names b
  | [], rows, h => by simp only [bodyExt, Option.some.injEq] at h; subst h; simp
  | i :: rest, rows, h => by
    simp only [bodyExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨row, hrow, rows', hrows, h⟩ := h
    subst h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine instrExt_applyFree hctx hlink ?_ hrow
      intro e he
      split at he
      · exact hres e he
      · cases he
    · exact bodyExt_applyFree hctx hlink hres hrows b hb

theorem blockExt_applyFree {ctx : ExtCtx} (hctx : CtxApplyFree names ctx) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} (hlink : LinkApplyFree names link)
    {blk : ssa.SsaBlock} {index : Nat} {rows : List Block}
    (h : blockExt ctx f base entry link blk index = some rows) : ∀ b ∈ rows, Block.ApplyFree names b := by
  simp only [blockExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨body, hbody, tail, htail, h⟩ := h
  subst h
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact bodyExt_applyFree hctx hlink resumeEdge_applyFree hbody b hb
  · simp only [List.mem_singleton] at hb
    subst hb
    exact termBlockExt_applyFree htail

theorem functionExt_applyFree {ctx : ExtCtx} (hctx : CtxApplyFree names ctx) {f : ssa.SsaFunction}
    {base : Nat} {link : Link} (hlink : LinkApplyFree names link) {arr : Array Block}
    (h : functionExt ctx f base link = some arr) : ∀ b ∈ arr, Block.ApplyFree names b := by
  simp only [functionExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨entry, -, blocks, hblocks, h⟩ := h
  subst h
  intro b hb
  rw [List.mem_toArray, List.mem_flatten] at hb
  obtain ⟨rows, hrows, hb⟩ := hb
  obtain ⟨⟨blk, index⟩, -, hrow⟩ :=
    BeamcProofs.Sim.ApplyFree.forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hblocks) rows hrows
  exact blockExt_applyFree hctx hlink hrow b hb

theorem foldl_append_mem {l : List (Array Block)} {acc : Array Block} {b : Block}
    (h : b ∈ l.foldl (· ++ ·) acc) : b ∈ acc ∨ ∃ a ∈ l, b ∈ a := by
  induction l generalizing acc with
  | nil => exact .inl h
  | cons a rest ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with h | ⟨a', ha', h⟩
    · rcases Array.mem_append.mp h with h | h
      · exact .inl h
      · exact .inr ⟨a, List.mem_cons_self .., h⟩
    · exact .inr ⟨a', List.mem_cons_of_mem _ ha', h⟩

theorem moduleCodeExt_applyFree {p : ssa.SsaProgram} {link : Link}
    (hctx : CtxApplyFree names (.ofProgram p)) (hlink : LinkApplyFree names link) {m : Nat}
    {out : Nat × Array Block} (h : moduleCodeExt p link m = some out) :
    ∀ b ∈ out.2, Block.ApplyFree names b := by
  simp only [moduleCodeExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨members, hmembers, h⟩ := h
  subst h
  intro b hb
  rcases foldl_append_mem hb with hb | ⟨a, ha, hb⟩
  · simp at hb
  · obtain ⟨⟨fn, base⟩, -, hfn⟩ :=
      BeamcProofs.Sim.ApplyFree.forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hmembers) a ha
    exact functionExt_applyFree hctx hlink hfn b hb

theorem lookup_mem {α β : Type} [BEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : ∃ p ∈ l, p.2 = b := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨(k, b), List.mem_cons_self .., rfl⟩
    · obtain ⟨q, hq, hqb⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hqb⟩

/-- **The lowered program's static operands are `ApplyFree`** when its literals are. -/
theorem programExt_applyFree_of {p : ssa.SsaProgram} {external : Exports}
    {funIndex : Option FunIndexTable} {prog : Program}
    (hlit : ∀ i v, (programLink (funIndex := none) p).literal i = some v → v.ApplyFree names)
    (h : programExt p external funIndex = some prog) : Program.ApplyFree names prog := by
  have hlink : LinkApplyFree names (programLink p funIndex) := fun i v hv =>
    hlit i v (by rw [← programLink_literal_table p funIndex i]; exact hv)
  have hctx : CtxApplyFree names (.ofProgram p) := fun i v hv => hlit i v hv
  simp only [programExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨code, hcode, h⟩ := h
  subst h
  intro m pc b hb
  simp only at hb
  cases hl : code.lookup m with
  | none => simp [hl] at hb
  | some arr =>
    rw [hl, Option.getD_some] at hb
    have hmem : b ∈ arr := by
      rw [Array.getElem?_eq_some_iff] at hb
      obtain ⟨hlt, rfl⟩ := hb
      exact Array.getElem_mem hlt
    obtain ⟨⟨m', arr'⟩, hp, rfl⟩ := lookup_mem hl
    obtain ⟨mod, -, hmod⟩ :=
      BeamcProofs.Sim.ApplyFree.forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hcode) _ hp
    exact moduleCodeExt_applyFree hctx hlink hmod b hmem

end BeamcProofs.Top.ApplyFreeProgram
