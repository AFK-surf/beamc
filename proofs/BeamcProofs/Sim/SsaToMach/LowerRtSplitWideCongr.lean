/-
L1 (stage 101): the reference translation of an instruction reads its function only through the
value types of the instruction's own values and the block layout (parameters, row counts).

So a function whose value types extend `f`'s and whose blocks have `f`'s shells and row counts
translates every instruction of `f` (all of whose values lie below `f`'s value count) exactly as
`f` does.
-/
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Sim.SsaToMach.LowerRtSplitWide.Congr

open Aeneas Aeneas.Std BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

/-- `f'` has `f`'s block parameters and row counts, hence `f`'s block PCs and continuations. -/
structure SameLayout (f f' : ssa.SsaFunction) : Prop where
  len : f'.blocks.val.length = f.blocks.val.length
  params : ∀ k (h1 : k < f.blocks.val.length) (h2 : k < f'.blocks.val.length),
    f'.blocks.val[k].params = f.blocks.val[k].params
  rows : ∀ k (h1 : k < f.blocks.val.length) (h2 : k < f'.blocks.val.length),
    f'.blocks.val[k].instrs.val.length = f.blocks.val[k].instrs.val.length
  mod : f'.mod_atom = f.mod_atom

theorem foldl_rows : ∀ (l l' : List ssa.SsaBlock) (b n : Nat), l'.length = l.length →
    (∀ k (h1 : k < l.length) (h2 : k < l'.length), l'[k].instrs.val.length = l[k].instrs.val.length) →
    (l'.take n).foldl (fun pc b => pc + b.instrs.val.length + 1) b =
      (l.take n).foldl (fun pc b => pc + b.instrs.val.length + 1) b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, len, _ => by simp at len
  | _ :: _, [], _, _, len, _ => by simp at len
  | x :: xs, y :: ys, b, 0, _, _ => rfl
  | x :: xs, y :: ys, b, n + 1, len, rows => by
    simp only [List.take_succ_cons, List.foldl_cons]
    have r0 := rows 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at r0
    rw [r0]
    exact foldl_rows xs ys _ n (by simpa using len)
      (fun k h1 h2 => by
        have r := rows (k + 1) (by simp; omega) (by simp; omega)
        simp only [List.getElem_cons_succ] at r
        exact r)

theorem SameLayout.blockPc {f f' : ssa.SsaFunction} (s : SameLayout f f') (base : Nat) :
    ∀ k, blockPc f' base k = blockPc f base k := by
  intro k
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc
  exact foldl_rows _ _ base k s.len s.rows

theorem SameLayout.block? {f f' : ssa.SsaFunction} (s : SameLayout f f') (k : Nat) :
    (f'.blocks.val[k]?).map (·.params) = (f.blocks.val[k]?).map (·.params) := by
  by_cases h : k < f.blocks.val.length
  · rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by rw [s.len]; exact h)]
    simp [s.params k h (by rw [s.len]; exact h)]
  · rw [List.getElem?_eq_none (by rw [s.len]; omega), List.getElem?_eq_none (by omega)]

theorem SameLayout.continuation {f f' : ssa.SsaFunction} (s : SameLayout f f') (base : Nat) :
    ∀ fail, continuation f' base fail = continuation f base fail := by
  intro fail
  cases fail with
  | none => rfl
  | some t =>
    unfold Internal.continuation
    have hb := s.block? t.val
    cases h1 : f.blocks.val[t.val]? <;> cases h2 : f'.blocks.val[t.val]? <;> rw [h1, h2] at hb <;>
      simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hb <;>
      simp [h1, h2, hb, s.blockPc]

theorem SameLayout.edge {f f' : ssa.SsaFunction} (s : SameLayout f f') (base : Nat) (entry : List ssa.ValId) :
    ∀ target args, edge f' base entry target args = edge f base entry target args := by
  intro target args
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.edge
  have hb := s.block? target.val
  cases h1 : f.blocks.val[target.val]? <;> cases h2 : f'.blocks.val[target.val]? <;> rw [h1, h2] at hb <;>
    simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at hb <;>
    simp [h1, h2, hb, s.blockPc]

/-- The value types of `f'` agree with `f`'s on the values below `n`. -/
def TypesAgree (f f' : ssa.SsaFunction) (n : Nat) : Prop :=
  ∀ x : ssa.ValId, x.val < n → f'.val_types.val[x.val]? = f.val_types.val[x.val]?

/-- **Translation congruence for an instruction.** -/
theorem instr_congr {f f' : ssa.SsaFunction} (s : SameLayout f f') {n : Nat} (ty : TypesAgree f f' n)
    (base : Nat) (entry : List ssa.ValId) (link : Link) (i : ssa.SsaInstr)
    (inRange : ∀ x ∈ instrDests i ++ instrOperands i, x.val < n) :
    instr f' base entry i link = instr f base entry i link := by
  have vt : ∀ x : ssa.ValId, x ∈ instrDests i ++ instrOperands i →
      f'.val_types.val[x.val]? = f.val_types.val[x.val]? := fun x hx => ty x (inRange x hx)
  have cont := s.continuation base
  cases i
  case ConstSmall dst v =>
    have e := vt dst (by simp [instrDests, instrOperands])
    simp only [instr, smallValue, valueType, e]
  case ConstLiteral dst v =>
    have e := vt dst (by simp [instrDests, instrOperands])
    simp only [instr, valueType, e]
  case ConstFloatBits dst v =>
    have e := vt dst (by simp [instrDests, instrOperands])
    simp only [instr, valueType, e]
  case UnboxI64 dst src fl => simp only [instr, cont]
  case Add dst l r fl =>
    have e := vt dst (by simp [instrDests, instrOperands])
    simp only [instr, arith, isI64, valueType, cont, e]
  case Sub dst l r fl =>
    have e := vt dst (by simp [instrDests, instrOperands])
    simp only [instr, arith, isI64, valueType, cont, e]
  case Mul dst l r fl =>
    have e := vt dst (by simp [instrDests, instrOperands])
    simp only [instr, arith, isI64, valueType, cont, e]
  case IntDiv dst l r fb =>
    have e1 := vt dst (by simp [instrDests, instrOperands])
    have e2 := vt l (by simp [instrDests, instrOperands])
    have e3 := vt r (by simp [instrDests, instrOperands])
    simp only [instr, divide, valueType, cont, e1, e2, e3]
  case IntRem dst l r fb =>
    have e1 := vt dst (by simp [instrDests, instrOperands])
    have e2 := vt l (by simp [instrDests, instrOperands])
    have e3 := vt r (by simp [instrDests, instrOperands])
    simp only [instr, divide, valueType, cont, e1, e2, e3]
  case CmpEq dst l r =>
    have e1 := vt dst (by simp [instrDests, instrOperands])
    have e2 := vt l (by simp [instrDests, instrOperands])
    have e3 := vt r (by simp [instrDests, instrOperands])
    simp [instr, isI64, valueType, e1, e2, e3]
  case CmpLt dst l r =>
    have e1 := vt dst (by simp [instrDests, instrOperands])
    have e2 := vt l (by simp [instrDests, instrOperands])
    have e3 := vt r (by simp [instrDests, instrOperands])
    simp [instr, isI64, valueType, e1, e2, e3]
  case Prim dsts op args fl =>
    have hb : boxedFor f' dsts.val = boxedFor f dsts.val := by
      cases hd : dsts.val with
      | nil => rfl
      | cons d rest =>
        cases rest with
        | nil => simp only [boxedFor]; rw [vt d (by simp [instrDests, hd])]
        | cons _ _ => rfl
    simp only [instr, cont, resultRep_of_boxedFor hb]
  case CallDirect dsts id args fl => cases fl <;> simp only [instr, s.mod]
  all_goals first
    | rfl
    | (simp only [instr, cont, s.mod]; done)
    | (rename_i fl; cases fl <;> first | rfl | (simp only [instr, cont, s.mod]; done) | simp [instr, cont, s.mod])
    | simp [instr, cont, s.mod]


/-- **Translation congruence for a terminator.** -/
theorem term_congr {f f' : ssa.SsaFunction} (s : SameLayout f f') (base : Nat) (entry : List ssa.ValId)
    (localEntry : ssa.FuncId → Option Nat) (link : Link) (t : ssa.SsaTerm) :
    term f' base entry localEntry t link = term f base entry localEntry t link := by
  cases t <;> simp only [term, s.edge base entry, s.mod]
