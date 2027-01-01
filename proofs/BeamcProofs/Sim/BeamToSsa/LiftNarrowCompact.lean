import BeamcCore.Abi.Funs
import BeamcProofs.Opt.Extracted.LiftLayout
import BeamcProofs.Sim.BeamToSsa.LiftF0Compact

/-!
# Handler-tolerant row invariants across `compact_and_mark_loops`

`LiftF0Compact.F0Emit` requires `exc = none` on every call and primitive row and `EXC_ERROR` on
every `Raise`, so `set_instr_edge_f0` can show `set_instr_edge ins map = ok ins`.

This module defines `NarrowEmit` / `NarrowTermOut`, which keep the `CallDirect`, `TailCallDirect`,
and `MakeFun` predicates while allowing exception edges (`exc : Option ssa.BlockId`) and any
production `Raise` class (`1`, `2`, `3`). `compacted_narrow` proves that
`compact_and_mark_loops_core` preserves both predicates by remapping edges in place, with no
handler-free premise.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val)
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftLayout (compact_and_mark_loop_layout)
open BeamcProofs.Sim.BeamToSsa.LiftF0Compact (F0Prim)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- Primitives allowed in the narrow certified build: `F0Prim` plus exception landing/re-raise and
`MapGetElements` (`F0EdgePrim`). -/
def NarrowPrim : ssa.PrimOp → Prop
  | .GetException | .ReRaise | .MapGetElements => True
  | op => F0Prim op

/-- Instruction rows kept by the narrow certified build, allowing exception edges. -/
def NarrowEmit (direct made : ssa.FuncId → Nat → Prop) : ssa.SsaInstr → Prop
  | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstLiteral _ _ | .ConstFloatBits _ _
  | .Line _ | .RedsCheck _
  | .HeapCheck _ | .ConsHead _ _ | .ConsTail _ _ | .MakeCons _ _ _ | .MakeTuple _ _ _
  | .TupleGet _ _ _ => True
  | .Prim _ op _ _ => NarrowPrim op
  | .CallDirect dsts c args _ => dsts.val.length = 1 ∧ direct c args.val.length
  | .MakeFun _ id free => made id free.val.length
  | .CallFun _ _ _ _ | .CallApply _ _ _ _ _ => True
  | .Send _ _ _ _ => True
  | .RecvRemove | .RecvPeek _ _ | .RecvWait _ _ => True
  | .CallBif _ _ _ _ _ | .Add _ _ _ _ | .Sub _ _ _ _ | .Mul _ _ _ _ => True
  | _ => False

/-- Terminators allowed in the narrow certified build. -/
def NarrowTermOut (direct : ssa.FuncId → Nat → Prop) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | .Return _ | .Jump _ _ | .TailCallBif _ _ _ | .TailCallApply _ _ _ | .TailCallFun _ _
  | .Unreachable | .Branch _ _ _ _ _ | .Switch _ _ _ _ _ => True
  | .Raise cls _ => cls = 1#u64 ∨ cls = 2#u64 ∨ cls = 3#u64

/-- Every block before compaction satisfies `NarrowEmit` and `NarrowTermOut`. -/
def NarrowRowsOk (direct made : ssa.FuncId → Nat → Prop) (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    (∀ ins ∈ blk.instrs.val, NarrowEmit direct made ins) ∧ NarrowTermOut direct blk.term

/-- Remapping an instruction's exception edge preserves `NarrowEmit`. -/
theorem set_instr_edge_narrow {ins ins' : ssa.SsaInstr} {map : Slice U32}
    (shape : NarrowEmit direct made ins)
    (run : ssa.verify.set_instr_edge ins map = ok ins') :
    NarrowEmit direct made ins' := by
  cases ins <;> try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; exact shape)
  case CallDirect dsts c args exc =>
    simp only [ssa.verify.set_instr_edge] at run
    cases exc with
    | none => obtain rfl := Result.ok_injective run; exact shape
    | some b =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact shape
  case Prim dsts op args exc =>
    simp only [ssa.verify.set_instr_edge] at run
    cases exc with
    | none => obtain rfl := Result.ok_injective run; exact shape
    | some b =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact shape
  case UnboxI64 | IntDiv | IntRem => simp [NarrowEmit] at shape
  case RecvWait d t =>
    simp only [ssa.verify.set_instr_edge] at run
    cases t with
    | none => obtain rfl := Result.ok_injective run; exact shape
    | some b =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact shape
  all_goals
    rename_i exc
    cases exc with
    | none =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain rfl := Result.ok_injective run
      exact shape
    | some b =>
      simp only [ssa.verify.set_instr_edge] at run
      try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run)
      try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run)
      try (obtain rfl := Result.ok_injective run)
      try (exact shape)
      all_goals trivial

private theorem remap_instrs_narrow {map : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs.val, NarrowEmit direct made ins)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    ∀ ins ∈ result.val, NarrowEmit direct made ins := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize =>
      ∀ ins ∈ state.1.val, NarrowEmit direct made ins)
    (fun result => ∀ ins ∈ result.val, NarrowEmit direct made ins)
    ?_ ?_ _ _ rows run
  · rintro ⟨cur, j⟩ next kept step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have siOk : NarrowEmit direct made si' :=
        set_instr_edge_narrow (kept _ (List.getElem_mem inside)) edgeRun
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      intro ins mem
      change ins ∈ (cur.set j si').val at mem
      rw [alloc.vec.Vec.set_val_eq] at mem
      rcases List.mem_or_eq_of_mem_set mem with old | rfl
      · exact kept ins old
      · exact siOk
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final kept step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact kept

/-- Remapping block edges preserves `NarrowTermOut`. -/
theorem remap_term_narrow {t moved : ssa.SsaTerm} {map : Slice U32}
    (run : ssa.verify.remap_term t map = ok moved) (allowed : NarrowTermOut direct t) :
    NarrowTermOut direct moved := by
  cases t with
  | Return _ | TailCallApply _ _ _ | TailCallBif _ _ _ | TailCallFun _ _ | Unreachable =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | TailCallDirect _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    exact allowed
  | Raise _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    exact allowed
  | Jump _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    trivial
  | Branch _ _ _ _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    trivial
  | Switch _ _ _ _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    trivial

theorem header_narrow {flag : Bool} {instrs : List ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs, NarrowEmit direct made ins) :
    ∀ ins ∈ headerInstructions flag instrs, NarrowEmit direct made ins := by
  unfold headerInstructions
  split
  · split
    · exact rows
    · intro ins member
      rcases List.mem_cons.mp member with rfl | rest
      · trivial
      · exact rows ins rest
  · exact rows

/-- Compaction preserves `NarrowEmit` and `NarrowTermOut` (including exception edges). -/
theorem compacted_narrow {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : NarrowRowsOk direct made source.val) :
    ∀ final ∈ output.val,
      (∀ ins ∈ final.instrs.val, NarrowEmit direct made ins) ∧ NarrowTermOut direct final.term := by
  obtain ⟨_, ids, _, beforeHeaders, _, size, _, _, number, layout, _, marks⟩ :=
    compact_and_mark_loop_layout fits run
  intro final member
  obtain ⟨r, atR⟩ := List.getElem?_of_mem member
  have rInside := (List.getElem?_eq_some_iff.mp atR).1
  obtain ⟨idsLength, _, _⟩ := compact_ids_rank number
  rw [deref_val] at idsLength
  have beforeInside : r < beforeHeaders.val.length := by rw [← marks.1]; exact rInside
  have rankBound : r < reachableRank ids.val ids.val.length := by
    rw [idsLength, size, ← layout.1]; exact beforeInside
  obtain ⟨k, _, kInside, present, rank⟩ := rank_origin ids.val ids.val.length (le_refl _) r rankBound
  cases idAt : ids.val[k]? with
  | none => simp [idAt] at present
  | some id =>
    have idPresent : id ≠ ssa.verify.NONE := by simpa [idAt] using present
    have kSource : k < source.val.length := by rw [← size, ← idsLength]; exact kInside
    obtain ⟨moved, atMoved, remapped⟩ :=
      layout.2 k (by rw [← size, ← idsLength]; exact kInside) id source.val[k] idAt idPresent
        (List.getElem?_eq_getElem kSource)
    rw [rank] at atMoved
    obtain ⟨result, flag, atResult, _, shape, instructions⟩ := marks.2 _ _ atMoved
    obtain rfl : result = final := Option.some.inj (atResult.symm.trans atR)
    obtain ⟨instrsOk, termOk⟩ := rows k source.val[k] (List.getElem?_eq_getElem kSource)
    obtain ⟨_, _, instrsRun, termRun⟩ := remapped
    refine ⟨?_, ?_⟩
    · rw [instructions]
      exact header_narrow (remap_instrs_narrow instrsOk instrsRun)
    · rw [shape]
      exact remap_term_narrow termRun termOk

end BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact
