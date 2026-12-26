import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
import BeamcProofs.Sim.FloatFiniteStep
import BeamcProofs.Top.ApplyFreeProgram

/-!
# The lowered program's static operands are `FloatFinite` (`FLOAT-FINITE`)

`programExt_floatFinite_of`: every block of `programExt p` (the full-form lowering the headline uses) meets
`Block.FloatFinite` when the literal table's values are `FloatFinite` and every `ConstFloatBits` row of the
program is finite (`ConstsFinite`). Both hold for a program the narrow check accepts
(`FloatFiniteLowered.lean`). Every other operand the lowering emits is a parameter, an integer, an atom, `[]`, a
Boolean or a select key.
-/

namespace BeamcProofs.Top.FloatFiniteProgram

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.FloatFinite
open BeamcProofs.Sim.ApplyFree (forall₂_mem_right' selectDestination_mem)
open BeamcProofs.Top.ApplyFreeProgram (createBinWithUtf_mem foldl_append_mem lookup_mem)

/-- A `ConstFloatBits` row is finite; any other row is. -/
def InstrFinite (i : ssa.SsaInstr) : Prop :=
  ∀ dst bits, i = .ConstFloatBits dst bits → FiniteBits (UInt64.ofNat bits.val)

/-- Every `ConstFloatBits` row of a function is finite. -/
def FunctionFinite (f : ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, ∀ i ∈ b.instrs.val, InstrFinite i

/-- Every `ConstFloatBits` row of a program is finite. -/
def ConstsFinite (p : ssa.SsaProgram) : Prop := ∀ f ∈ p.functions.val, FunctionFinite f

open private operation smallValue continuation arith divide directCall from
  BeamcProofs.Opt.Extracted.CoreToFullSsa

theorem operand_floatFinite (entry : List ssa.ValId) (id : ssa.ValId) :
    Operand.FloatFinite (operand entry id) := trivial

theorem operands_floatFinite (entry : List ssa.ValId) (ids : List ssa.ValId) :
    Operands.FloatFinite (ids.map (operand entry)) := by
  intro o ho
  obtain ⟨id, -, rfl⟩ := List.mem_map.mp ho
  exact trivial

theorem edge_floatFinite {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    (h : edge f base entry target args = some e) : Edge.FloatFinite e := by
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

/-- The literals a link reads are `FloatFinite`. -/
def LinkFloatFinite (link : Link) : Prop :=
  ∀ i v, link.literal i = some v → v.FloatFinite

theorem op_block (entry : List ssa.ValId) {op : Prim} (dst : ssa.ValId) {args : List Operand}
    (fail : Option Nat) (ha : Operands.FloatFinite args) (hop : op.FloatFiniteOp) :
    Block.FloatFinite (operation entry op dst args fail) := ⟨ha, hop⟩

theorem const_ops {v : FullVal} (hv : v.FloatFinite) : Operands.FloatFinite [.constant v] := by
  intro o ho
  simp only [List.mem_singleton] at ho
  subst ho
  exact hv

theorem two_ops (entry : List ssa.ValId) (a b : ssa.ValId) :
    Operands.FloatFinite [operand entry a, operand entry b] := by
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> exact trivial

theorem one_op (entry : List ssa.ValId) (a : ssa.ValId) :
    Operands.FloatFinite [operand entry a] := by
  intro o ho
  simp only [List.mem_singleton] at ho
  subst ho
  exact trivial

theorem prim_floatFiniteOp {op : ssa.PrimOp} {p : Prim} (h : prim op = some p) : p.FloatFiniteOp := by
  cases op <;> simp only [prim] at h
  all_goals first
    | (cases h; exact trivial)
    | (split at h <;> (try (cases h; exact trivial)) <;> simp at h)
    | simp at h

theorem resultRep_floatFiniteOp (f : ssa.SsaFunction) (dsts : List ssa.ValId) {p : Prim}
    (h : p.FloatFiniteOp) : (resultRep f dsts p).FloatFiniteOp := by
  cases p <;> first | exact trivial | exact h

theorem directCall_floatFinite {caller : Nat} {entry : List ssa.ValId} {link : Link} {id : ssa.FuncId}
    {args : List ssa.ValId} {mode : CallMode} {t : Term}
    (h : directCall caller entry link id args mode = some t) : Term.FloatFinite t := by
  unfold directCall at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
  obtain ⟨⟨callee, pc⟩, -, h⟩ := h
  dsimp only at h
  split_ifs at h <;> cases hc : callee.conv <;> simp only [hc] at h <;> (try split_ifs at h)
  all_goals first
    | (cases h; exact operands_floatFinite _ _)
    | (simp at h; done)
    | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
       obtain ⟨_, -, h⟩ := h
       cases h; exact operands_floatFinite _ _)

theorem term_floatFinite {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {t : ssa.SsaTerm} {link : Link} {out : Term}
    (h : term f base entry localEntry t link = some out) : Term.FloatFinite out := by
  cases t with
  | Return values => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact operands_floatFinite _ _
  | Jump dst args =>
    simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e, he, h⟩ := h
    subst h
    exact ⟨(by exact .bool _), edge_floatFinite he, edge_floatFinite he⟩
  | Branch cond yes ys no ns =>
    simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, n, hn, h⟩ := h
    subst h
    exact ⟨trivial, edge_floatFinite hy, edge_floatFinite hn⟩
  | TailCallDirect callee args =>
    simp only [term] at h
    split at h
    · exact directCall_floatFinite h
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      subst h
      exact operands_floatFinite _ _
  | TailCallBif => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact operands_floatFinite _ _
  | TailCallFun => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨trivial, operands_floatFinite _ _⟩
  | TailCallApply => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨trivial, trivial, operands_floatFinite _ _⟩
  | Unreachable => simp only [term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; subst h; exact trivial
  | _ => simp [term] at h

theorem instr_floatFinite {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {i : ssa.SsaInstr} {link : Link} (hlink : LinkFloatFinite link) (hi : InstrFinite i) {b : Block}
    (h : instr f base entry i link = some b) : Block.FloatFinite b := by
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
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (const_ops (.floatBits (hi _ _ rfl))) trivial
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (const_ops (.f64 (hi _ _ rfl))) trivial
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
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact operands_floatFinite _ _
      · cases h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, _, -, h⟩ := h
      subst h
      exact ⟨operands_floatFinite _ _, resultRep_floatFiniteOp _ _ (prim_floatFiniteOp ht)⟩
  | CallDirect dsts id args fail =>
    cases fail with
    | none =>
      simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, h⟩ := h
      subst h
      exact directCall_floatFinite ht
    | some _ => simp [instr] at h
  | CallBif dst m fn args fail =>
    cases fail with
    | none => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact operands_floatFinite _ _
    | some _ => simp [instr] at h
  | CallApply dst mv fv args fail =>
    cases fail with
    | none => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨trivial, trivial, operands_floatFinite _ _⟩
    | some _ => simp [instr] at h
  | CallFun dst fid args fail =>
    cases fail with
    | none => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact ⟨trivial, operands_floatFinite _ _⟩
    | some _ => simp [instr] at h
  | MakeFun dst id free =>
    simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨⟨callee, _⟩, -, fnEntry, -, h⟩ := h
    split_ifs at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h
    subst h
    exact op_block _ _ _ (operands_floatFinite _ _)
      trivial
  | MakeTuple => simp only [instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at h; subst h; exact op_block _ _ _ (operands_floatFinite _ _) trivial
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

/-- The record layouts a lowering context resolves have `FloatFinite` defaults. -/
abbrev CtxFloatFinite (ctx : ExtCtx) : Prop :=
  ∀ (i : Nat) (v : FullVal), ctx.literals[i]?.join = some v → v.FloatFinite

theorem layout_floatFinite {ctx : ExtCtx} (hctx : CtxFloatFinite ctx) {m n : Nat}
    {layout : RecordLayout} (h : ctx.layout m n = some (some layout)) :
    ∀ d ∈ layout.defaults, ∀ v, d.2 = some v → v.FloatFinite := by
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
        forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hdefs) d hd
      dsimp only at hq
      split at hq
      · cases hq; cases hv
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hq
        obtain ⟨w, hw, hq⟩ := hq
        cases hq; cases hv
        exact hctx _ _ hw

theorem testPrim_floatFiniteOp {op : ssa.PrimOp} {p : Prim} (h : testPrim op = some p) :
    p.FloatFiniteOp := by
  cases op <;> simp only [testPrim] at h
  all_goals first
    | (cases h; exact trivial)
    | (split at h <;> first | (cases h; exact trivial) | simp at h)
    | simp at h

theorem putRecordExt_floatFiniteOp {ctx : ExtCtx} (hctx : CtxFloatFinite ctx)
    {record : ssa.RecordRef} {create : Bool} {keys : List Nat} {p : Prim}
    (h : putRecordExt ctx record create keys = some p) : p.FloatFiniteOp := by
  unfold putRecordExt at h
  split at h
  · cases h; exact trivial
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ol, hol, layout, hl, h⟩ := h
    cases h
    subst hl
    exact layout_floatFinite hctx hol
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ol, hol, h⟩ := h
    cases h
    cases ol with
    | none => exact trivial
    | some layout =>
      simp only [Option.filter]
      split
      · exact layout_floatFinite hctx hol
      · exact trivial
  · cases h

theorem primExt_floatFiniteOp {ctx : ExtCtx} (hctx : CtxFloatFinite ctx) {op : ssa.PrimOp}
    {p : ExtPrim} (h : primExt ctx op = some p) : ExtPrim.FloatFiniteOp p := by
  unfold primExt at h
  split at h
  · rename_i old hold
    cases h
    exact prim_floatFiniteOp hold
  · split at h
    all_goals first
      | (cases h; exact trivial)
      | (simp at h; done)
      | (obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
         cases h
         first | exact trivial | exact putRecordExt_floatFiniteOp hctx hq)
      | (simp only [getInteger, Option.some.injEq] at h; subst h; exact trivial)
      | (obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
         cases h
         unfold getFloat at hq
         split at hq
         · cases hq
         · cases hq; exact trivial)

theorem boxResult_floatFiniteOp (f : ssa.SsaFunction) (dsts : List ssa.ValId) {p : ExtPrim}
    (h : ExtPrim.FloatFiniteOp p) : ExtPrim.FloatFiniteOp (boxResult f dsts p) := by
  cases p with
  | reference op => exact resultRep_floatFiniteOp f dsts h
  | _ => simp only [boxResult]; split <;> exact h

theorem primitiveBlock_floatFinite {f : ssa.SsaFunction} {base : Nat} {op : ExtPrim}
    {args : List Operand} {writes : List Nat} {raw : Option ssa.BlockId} {lowered : Option Nat}
    (hop : ExtPrim.FloatFiniteOp op) (ha : Operands.FloatFinite args) :
    Block.FloatFinite (primitiveBlock f base op args writes raw lowered) := by
  unfold primitiveBlock
  split
  · exact ⟨hop, ha⟩
  · unfold lowerPrimitive
    split
    · exact ⟨ha, hop⟩
    · exact ⟨ha, trivial⟩
    · exact ⟨ha _ (List.mem_singleton_self _), .nil⟩
    · exact ⟨hop, ha⟩

theorem createBinWithUtf_operands {entry : List ssa.ValId} {segs : List ssa.BsSegment}
    {ids : List ssa.ValId} {segments : List BinSegment} {ops : List Operand}
    (h : createBinWithUtf segs (ids.map (operand entry)) = some (segments, ops)) :
    Operands.FloatFinite ops := by
  intro o ho
  obtain ⟨id, -, rfl⟩ := List.mem_map.mp (createBinWithUtf_mem h o ho)
  exact trivial

/-- The call a caught row makes is no float constant. -/
theorem callEdge_finite {i ordinary : ssa.SsaInstr} {edge : ssa.BlockId}
    (h : callEdge i = some (ordinary, edge)) : InstrFinite ordinary := by
  rintro dst bits rfl
  unfold callEdge at h
  split at h <;> simp at h

theorem instrExt_floatFinite {ctx : ExtCtx} (hctx : CtxFloatFinite ctx) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {i : ssa.SsaInstr} {link : Link}
    (hlink : LinkFloatFinite link) (hi : InstrFinite i) {resume : Option Edge}
    (hres : ∀ e, resume = some e → Edge.FloatFinite e) {b : Block}
    (h : instrExt ctx f base entry i link resume = some b) : Block.FloatFinite b := by
  unfold instrExt at h
  split at h
  · rename_i hedge
    split at h
    · simp only [Option.bind_eq_bind] at h
      obtain ⟨blk, hblk, h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      · simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact instr_floatFinite (b := .control _) hlink (callEdge_finite hedge) hblk
      · cases h
    · unfold bifFailure at h
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨_, -, h⟩ := h
        subst h; exact ⟨operands_floatFinite _ _, trivial⟩
      · split at h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
          obtain ⟨_, -, h⟩ := h
          subst h; exact ⟨operands_floatFinite _ _, trivial⟩
        · cases h
      · cases h
  · split at h
    · cases h
      have hb := instr_floatFinite hlink hi (by assumption)
      exact primitiveBlock_floatFinite hb.2 hb.1
    · cases h
      exact instr_floatFinite hlink hi (by assumption)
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
             exact ⟨trivial, trivial, trivial, operands_floatFinite _ _⟩)
          | (obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             exact primitiveBlock_floatFinite (testPrim_floatFiniteOp ht) (operands_floatFinite _ _))
          | (obtain ⟨⟨translated, operands⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
             obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
             simp only [Option.pure_def, Option.some.injEq] at h
             subst h
             unfold primitiveWithOperands at ht
             split at ht
             · rename_i tr htr
               cases ht
               exact primitiveBlock_floatFinite (boxResult_floatFiniteOp _ _ (primExt_floatFiniteOp hctx htr))
                 (operands_floatFinite _ _)
             · split at ht
               · cases ht
                 exact primitiveBlock_floatFinite (boxResult_floatFiniteOp _ _ trivial)
                   (fun _ h => by cases h)
               · simp only [Option.bind_eq_bind] at ht
                 obtain ⟨⟨segs, ops⟩, hseg, ht⟩ := Option.bind_eq_some_iff.mp ht
                 simp only [Option.pure_def, Option.some.injEq] at ht
                 cases ht
                 exact primitiveBlock_floatFinite (boxResult_floatFiniteOp _ _ trivial)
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

theorem termExt_floatFinite {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : Link} {t : Term}
    (h : termExt f base entry control link = some t) : Term.FloatFinite t := by
  unfold termExt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, -, h⟩ := h
    subst h
    exact ⟨trivial, .nil⟩
  · exact term_floatFinite h

theorem lowerSelect_floatFinite {kind : SelectKind} {value : Operand} {cases : List (FullVal × Edge)}
    {fallback : Edge} {pc : Nat} (hv : Operand.FloatFinite value)
    (hcases : ∀ c ∈ cases, Edge.FloatFinite c.2) (hkeys : ∀ c ∈ cases, c.1.FloatFinite)
    (hfb : Edge.FloatFinite fallback) :
    Block.FloatFinite (lowerSelect kind value cases fallback pc) := by
  have hsd : ∀ k v, Edge.FloatFinite (selectDestination k v cases fallback) := by
    intro k v
    rcases selectDestination_mem k v cases fallback with he | ⟨c, hc, he⟩
    · rw [he]; exact hfb
    · rw [he]; exact hcases c hc
  have hsel : ∀ k, Block.FloatFinite (.ext (.select k value cases fallback)) :=
    fun _ => ⟨hv, hfb, hcases⟩
  cases value with
  | constant v => simp only [lowerSelect]; exact ⟨.bool _, hsd _ _, hsd _ _⟩
  | param n =>
    cases kind with
    | tupleArity => simp only [lowerSelect]; exact hsel _
    | exact =>
      rcases cases with _ | ⟨⟨key, yes⟩, _ | ⟨c2, rest⟩⟩
      · simp only [lowerSelect]; exact hsel _
      · have hk : key.FloatFinite := hkeys (key, yes) (List.mem_singleton_self _)
        have hops : Operands.FloatFinite [.param n, .constant key] := by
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

theorem termBlockExt_floatFinite {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {control : ssa.SsaTerm} {link : Link} {pc : Nat} {b : Block}
    (h : termBlockExt f base entry control link pc = some b) : Block.FloatFinite b := by
  unfold termBlockExt at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨lowered, hl, fb, hfb, h⟩ := h
    subst h
    refine lowerSelect_floatFinite trivial ?_ ?_ (edge_floatFinite hfb)
    · intro c hc
      obtain ⟨sc, -, hsc⟩ := forall₂_mem_right'
        (List.mapM_eq_some_iff_forall₂.mp hl) c hc
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hsc
      exact edge_floatFinite he
    · intro c hc
      obtain ⟨sc, -, hsc⟩ := forall₂_mem_right'
        (List.mapM_eq_some_iff_forall₂.mp hl) c hc
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp hsc
      unfold switchKey
      split
      · exact .int _
      · exact .atom _
  · obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    exact termExt_floatFinite ht


/-! ## Blocks, functions, modules, the program -/

theorem resumeEdge_floatFinite {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {t : ssa.SsaTerm} : ∀ e, resumeEdge f base entry t = some e → Edge.FloatFinite e := by
  intro e h
  unfold resumeEdge at h
  split at h
  · exact edge_floatFinite h
  · cases h

theorem bodyExt_floatFinite {ctx : ExtCtx} (hctx : CtxFloatFinite ctx) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} (hlink : LinkFloatFinite link)
    {resume : Option Edge} (hres : ∀ e, resume = some e → Edge.FloatFinite e) :
    ∀ {instrs : List ssa.SsaInstr} {rows : List Block}, (∀ i ∈ instrs, InstrFinite i) →
      bodyExt ctx f base entry link resume instrs = some rows → ∀ b ∈ rows, Block.FloatFinite b
  | [], rows, _, h => by simp only [bodyExt, Option.some.injEq] at h; subst h; simp
  | i :: rest, rows, hi, h => by
    simp only [bodyExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨row, hrow, rows', hrows, h⟩ := h
    subst h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine instrExt_floatFinite hctx hlink (hi i (List.mem_cons_self ..)) ?_ hrow
      intro e he
      split at he
      · exact hres e he
      · cases he
    · exact bodyExt_floatFinite hctx hlink hres (fun j hj => hi j (List.mem_cons_of_mem _ hj)) hrows b hb

theorem blockExt_floatFinite {ctx : ExtCtx} (hctx : CtxFloatFinite ctx) {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : Link} (hlink : LinkFloatFinite link)
    {blk : ssa.SsaBlock} (hblk : ∀ i ∈ blk.instrs.val, InstrFinite i) {index : Nat} {rows : List Block}
    (h : blockExt ctx f base entry link blk index = some rows) : ∀ b ∈ rows, Block.FloatFinite b := by
  simp only [blockExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨body, hbody, tail, htail, h⟩ := h
  subst h
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact bodyExt_floatFinite hctx hlink resumeEdge_floatFinite hblk hbody b hb
  · simp only [List.mem_singleton] at hb
    subst hb
    exact termBlockExt_floatFinite htail

theorem functionExt_floatFinite {ctx : ExtCtx} (hctx : CtxFloatFinite ctx) {f : ssa.SsaFunction}
    {base : Nat} {link : Link} (hlink : LinkFloatFinite link) (hf : FunctionFinite f) {arr : Array Block}
    (h : functionExt ctx f base link = some arr) : ∀ b ∈ arr, Block.FloatFinite b := by
  simp only [functionExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨entry, -, blocks, hblocks, h⟩ := h
  subst h
  intro b hb
  rw [List.mem_toArray, List.mem_flatten] at hb
  obtain ⟨rows, hrows, hb⟩ := hb
  obtain ⟨⟨blk, index⟩, hmem, hrow⟩ :=
    forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hblocks) rows hrows
  exact blockExt_floatFinite hctx hlink (hf blk (List.fst_mem_of_mem_zipIdx hmem)) hrow b hb

theorem layout_member {p : ssa.SsaProgram} {m : Nat} {g : ssa.SsaFunction} {b : Nat}
    (located : (g, b) ∈ Internal.moduleLayout p m) : g ∈ p.functions.val := by
  change (g, b) ∈ Internal.placeFunctions (p.functions.val.filter (fun f => f.mod_atom.val == m)) 0 at located
  exact (List.mem_filter.mp (placeFunctions_fst_mem located)).1

theorem moduleCodeExt_floatFinite {p : ssa.SsaProgram} {link : Link}
    (hctx : CtxFloatFinite (.ofProgram p)) (hlink : LinkFloatFinite link) (hp : ConstsFinite p) {m : Nat}
    {out : Nat × Array Block} (h : moduleCodeExt p link m = some out) :
    ∀ b ∈ out.2, Block.FloatFinite b := by
  simp only [moduleCodeExt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨members, hmembers, h⟩ := h
  subst h
  intro b hb
  rcases foldl_append_mem hb with hb | ⟨a, ha, hb⟩
  · simp at hb
  · obtain ⟨⟨fn, base⟩, hmem, hfn⟩ :=
      forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hmembers) a ha
    exact functionExt_floatFinite hctx hlink (hp fn (layout_member hmem)) hfn b hb

/-- **The lowered program's static operands are `FloatFinite`** when its literals and
its float constants are. -/
theorem programExt_floatFinite_of {p : ssa.SsaProgram} {external : Exports}
    {funIndex : Option FunIndexTable} {prog : Program}
    (hlit : ∀ i v, (programLink (funIndex := none) p).literal i = some v → v.FloatFinite)
    (hp : ConstsFinite p) (h : programExt p external funIndex = some prog) : Program.FloatFinite prog := by
  have hlink : LinkFloatFinite (programLink p funIndex) := fun i v hv =>
    hlit i v (by rw [← programLink_literal_table p funIndex i]; exact hv)
  have hctx : CtxFloatFinite (.ofProgram p) := fun i v hv => hlit i v hv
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
    obtain ⟨⟨m', arr'⟩, hmem', rfl⟩ := lookup_mem hl
    obtain ⟨mod, -, hmod⟩ :=
      forall₂_mem_right' (List.mapM_eq_some_iff_forall₂.mp hcode) _ hmem'
    exact moduleCodeExt_floatFinite hctx hlink hp hmod b hmem

end BeamcProofs.Top.FloatFiniteProgram
