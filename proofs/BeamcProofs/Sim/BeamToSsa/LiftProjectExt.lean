import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Sim.BeamToSsa.LiftF0Compact
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtCode

/-! # The lift's extended rows project to `programExt`

`LiftVertical.lowerBlock` lowers a lift row with the row functions `programExt` uses
(`CoreToFullSsa.lowerPrimitive`, `CoreToFullSsa.lowerSelect`). So wherever a lift row lowers, it
lowers to the row `programExt` emits for the same source instruction or terminator. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftVertical

open Spec FullMachine
open Aeneas.Std BeamcCore.Opt BeamcProofs.Opt.Extracted

open private primitiveBlock function_width mapM_at from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.FullPassSound.Gvn (instructionCount)

private theorem boxedFor_of_bool {f : ssa.SsaFunction} {d : List ssa.ValId}
    (h : CoreToFullSsa.boolRep f d = some false) : CoreToFullSsa.boxedFor f d = false := by
  rcases d with _ | ⟨dst, _ | ⟨d2, rest⟩⟩
  · simp [CoreToFullSsa.boolRep] at h
  · simp only [CoreToFullSsa.boolRep, CoreToFullSsa.boxedFor] at h ⊢
    split at h <;> simp_all
  · simp [CoreToFullSsa.boolRep] at h

private theorem rawFailure_f0 {direct : ssa.FuncId → Nat → Prop} {i : ssa.SsaInstr}
    (shape : LiftF0Compact.F0Emit direct i) : CoreToFullSsa.rawFailure i = none := by
  cases i
  all_goals first
    | (simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.rawFailure]; done)
    | (rename_i e; cases e <;> simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.rawFailure])

private theorem callEdge_f0 {direct : ssa.FuncId → Nat → Prop} {i : ssa.SsaInstr}
    (shape : LiftF0Compact.F0Emit direct i) : CoreToFullSsa.callEdge i = none := by
  cases i
  all_goals first
    | (simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.callEdge]; done)
    | (rename_i e; cases e <;> simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.callEdge])
    | (rename_i op _ e; cases e <;> cases op <;> simp_all [LiftF0Compact.F0Emit, CoreToFullSsa.callEdge])

/-- **Row agreement** on the rows of the narrow fragment (`LiftF0Compact.F0Emit`): a lift row that
lowers, and it lowers to the row `instrExt` emits. A guard primitive's destination is a raw Boolean. -/
theorem instr_lower_f0 {direct : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {i : ssa.SsaInstr} {row : LiftSsaExt.Block} (pc : Nat) (resume : Option FullSsa.Edge)
    (shape : LiftF0Compact.F0Emit direct i)
    (typed : ∀ dsts op args, i = .Prim dsts op args none → CoreToFullSsa.boolRep f dsts.val = some false)
    (lifted : LiftSsaExt.instr names f base entry i link = some row) :
    CoreToFullSsa.instrExt names f base entry i link resume = lowerBlock row pc ∧
      (lowerBlock row pc).isSome := by
  unfold LiftSsaExt.instr at lifted
  unfold CoreToFullSsa.instrExt
  rcases hc : CoreToFullSsa.callEdge i with _ | ⟨ordinary, edge⟩
  · simp only [hc] at lifted ⊢
    rcases hi : CoreToFullSsa.instr f base entry i link with _ | body
    · simp only [hi] at lifted ⊢
      cases i
      all_goals try (simp only [LiftF0Compact.F0Emit] at shape; done)
      all_goals try (simp at lifted; done)
      case Prim dsts op args fail =>
        cases fail with
        | some _ => simp only [LiftF0Compact.F0Emit] at shape
        | none =>
          have bool := typed dsts op args rfl
          have guard := shape.2
          cases op <;> simp only [LiftF0Compact.GuardPrim] at guard
          all_goals try (cases ‹ssa.TypeTest›)
          all_goals dsimp only at lifted ⊢
          all_goals first
            | (obtain ⟨test, ht, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨boxed, hb, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨failure, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain rfl := Option.some.inj lifted
               refine ⟨?_, rfl⟩
               simp only [ht, hb, hf, Option.bind_eq_bind, Option.bind_some]
               rfl)
            | (rw [CoreToFullSsa.liftPrimitiveWithOperands_eq] at lifted
               obtain ⟨x, hx, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain ⟨⟨p, ops⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
               obtain ⟨failure, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
               obtain rfl := Option.some.inj lifted
               simp only [hp, hf, Option.bind_eq_bind, Option.bind_some]
               simp only [CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.prim,
                 Option.some.injEq, Prod.mk.injEq] at hp
               obtain ⟨rfl, rfl⟩ := hp
               refine ⟨?_, rfl⟩
               simp [primitiveBlock, CoreToFullSsa.primitiveBlock, lowerBlock, CoreToFullSsa.ofExt,
                 CoreToFullSsa.toExt, CoreToFullSsa.boxResult, boxedFor_of_bool bool, CoreToFullSsa.extCmp_cmpOfExt]
               done)
            | (exact absurd hi (Option.isSome_iff_ne_none.mp rfl))
    · cases body with
      | prim body =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        unfold primitiveBlock
        unfold CoreToFullSsa.primitiveBlock
        simp only [rawFailure_f0 shape, Option.bind_none]
        exact ⟨rfl, rfl⟩
      | control term =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        exact ⟨rfl, rfl⟩
      | ext body =>
        simp only [hi] at lifted ⊢
        obtain rfl := Option.some.inj lifted
        exact ⟨rfl, rfl⟩
  · exact absurd hc (by rw [callEdge_f0 shape]; simp)

/-- **Terminator agreement.** Every lift terminator row lowers, to the row `termBlockExt` emits at
the same program point: a `Switch` through `lowerSelect` on both sides, any other terminator as its
reference row. -/
theorem term_lower {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {t : ssa.SsaTerm} {row : LiftSsaExt.Block} (pc : Nat)
    (lifted : LiftSsaExt.termBlock f base entry t link = some row) :
    CoreToFullSsa.termBlockExt f base entry t link pc = lowerBlock row pc ∧ (lowerBlock row pc).isSome := by
  cases t
  case Switch value kind cases target args =>
    simp only [LiftSsaExt.termBlock] at lifted
    simp only [CoreToFullSsa.termBlockExt]
    obtain ⟨lowered, hl, lifted⟩ := Option.bind_eq_some_iff.mp lifted
    obtain ⟨fallback, hf, lifted⟩ := Option.bind_eq_some_iff.mp lifted
    obtain rfl := Option.some.inj lifted
    simp only [hl, hf, Option.bind_eq_bind, Option.bind_some]
    exact ⟨rfl, rfl⟩
  all_goals
    simp only [LiftSsaExt.termBlock, CoreToFullSsa.termBlockExt, CoreToFullSsa.liftTerm_eq] at lifted ⊢
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp lifted
    simp only [ht, Option.map_some]
    exact ⟨rfl, rfl⟩

private theorem blockPc_all (f : ssa.SsaFunction) (base : Nat) :
    CoreToFullSsa.blockPc f base f.blocks.val.length =
      base + (instructionCount f.blocks.val + f.blocks.val.length) := by
  unfold CoreToFullSsa.blockPc
  rw [List.take_length]
  generalize f.blocks.val = bs
  induction bs generalizing base with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.foldl_cons, ih, instructionCount, List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem base_le_blockPc (f : ssa.SsaFunction) (base n : Nat) :
    base ≤ CoreToFullSsa.blockPc f base n := by
  unfold CoreToFullSsa.blockPc
  generalize f.blocks.val.take n = bs
  induction bs generalizing base with
  | nil => exact le_refl _
  | cons block rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (by omega) (ih _)

/-- The row of a lift array at offset `k` lowers, at program point `start + k`, to the row of the
`FullSsa` array at `k`. -/
def Lowered (rows : Array LiftSsaExt.Block) (code : Array FullSsa.Block) (start : Nat) : Prop :=
  rows.size = code.size ∧ ∀ k (inside : k < rows.size) (inside' : k < code.size),
    lowerBlock rows[k] (start + k) = some code[k]

/-- The narrow facts a function needs for its rows to agree: F0 rows, and a raw Boolean
destination for each guard primitive. -/
def NarrowRows (direct : ssa.FuncId → Nat → Prop) (f : ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, (∀ i ∈ b.instrs.val, LiftF0Compact.F0Emit direct i) ∧
    ∀ dsts op args, ssa.SsaInstr.Prim dsts op args none ∈ b.instrs.val →
      CoreToFullSsa.boolRep f dsts.val = some false

/-- **Function agreement.** A narrow function the lift compiles, `functionExt` compiles to its
lowered rows. -/
theorem function_lower {direct : ssa.FuncId → Nat → Prop} {names : CoreToFullSsa.ExtCtx}
    {f : ssa.SsaFunction} {base : Nat} {link : CoreToFullSsa.Link} {rows : Array LiftSsaExt.Block}
    (narrow : NarrowRows direct f)
    (lifted : LiftSsaExt.function names f base link = some rows) :
    ∃ code, CoreToFullSsa.functionExt names f base link = some code ∧ Lowered rows code base := by
  obtain ⟨entry, head, _⟩ := Option.bind_eq_some_iff.mp lifted
  have width := function_width lifted
  rw [blockPc_all] at width
  -- every row translates
  have translated : ∃ code, CoreToFullSsa.functionExt names f base link = some code := by
    refine CoreToFullSsa.functionExt_of_rows head ?_ ?_
    · intro row b index i atRow atIndex
      obtain ⟨entry', body, tail, head', bodyRun, _, _⟩ := LiftSsaExt.function_block lifted atRow
      obtain rfl : entry = entry' := Option.some.inj (head.symm.trans head')
      obtain ⟨r, _, run⟩ := mapM_at bodyRun atIndex
      have member := List.mem_of_getElem? atRow
      have agree := instr_lower_f0 (direct := direct) 0 (CoreToFullSsa.resumeAt f base entry.params.val b index)
        ((narrow b member).1 i (List.mem_of_getElem? atIndex))
        (fun dsts op args h => (narrow b member).2 dsts op args (h ▸ List.mem_of_getElem? atIndex)) run
      exact Option.isSome_iff_exists.mp (by rw [agree.1]; exact agree.2)
    · intro row b atRow
      obtain ⟨entry', body, tail, head', _, termRun, _⟩ := LiftSsaExt.function_block lifted atRow
      obtain rfl : entry = entry' := Option.some.inj (head.symm.trans head')
      have agree := term_lower (CoreToFullSsa.blockPc f base row + b.instrs.val.length) termRun
      exact Option.isSome_iff_exists.mp (by rw [agree.1]; exact agree.2)
  obtain ⟨code, run⟩ := translated
  have size := CoreToFullSsa.functionExt_size head run
  refine ⟨code, run, by omega, fun k inside inside' => ?_⟩
  obtain ⟨row, b, index, atRow, pcEq, origin⟩ :=
    CoreToFullSsa.functionExt_position head run (Array.getElem?_eq_getElem inside')
  obtain ⟨entry', body, tail, head', bodyRun, termRun, placed⟩ := LiftSsaExt.function_block lifted atRow
  obtain rfl : entry = entry' := Option.some.inj (head.symm.trans head')
  have member := List.mem_of_getElem? atRow
  have bodyLength := (List.mapM_eq_some_iff_forall₂.mp bodyRun).length_eq
  have ge := base_le_blockPc f base row
  have offset : CoreToFullSsa.blockPc f base row - base + index = k := by omega
  rcases origin with ⟨i, atIndex, ext⟩ | ⟨atEnd, ext⟩
  · have indexInside : index < body.length := by
      rw [← bodyLength]; exact (List.getElem?_eq_some_iff.mp atIndex).1
    obtain ⟨r, atR, run⟩ := mapM_at bodyRun atIndex
    have read := placed index indexInside.le
    rw [offset, List.getElem?_append_left indexInside, atR, Array.getElem?_eq_getElem inside] at read
    obtain rfl := Option.some.inj read
    have agree := instr_lower_f0 (direct := direct) (base + k)
      (CoreToFullSsa.resumeAt f base entry.params.val b index)
      ((narrow b member).1 i (List.mem_of_getElem? atIndex))
      (fun dsts op args h => (narrow b member).2 dsts op args (h ▸ List.mem_of_getElem? atIndex)) run
    rw [← agree.1, ext]
  · have read := placed index (by omega)
    rw [offset, atEnd, bodyLength, List.getElem?_append_right (le_refl _), Nat.sub_self,
      Array.getElem?_eq_getElem inside] at read
    obtain rfl := Option.some.inj read
    have agree := term_lower (base + k) termRun
    rw [← agree.1, ext]

end BeamcProofs.Sim.BeamToSsa.LiftVertical
