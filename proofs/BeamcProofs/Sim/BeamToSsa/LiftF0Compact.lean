import BeamcProofs.Opt.Extracted.LiftLayout

/-! Rows of the F0 shape survive `compact_and_mark_loops`: compaction only drops blocks and
renumbers edges, so every retained block keeps its F0 instructions and the kind of its
terminator. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Compact

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val marked none_val push_ok slot vidx_ok)
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank compactId rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftLayout (RemappedBlock compact_and_mark_loop_layout)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- The test primitives a guard of the tests/branches family emits (`FnLift.test`): a type test,
a term comparison, a tuple-arity test, `is_function2` and `is_tagged_tuple`. Each has one `Bool`
result and no failure edge; the branch on it is the block's terminator. -/
def GuardPrim : ssa.PrimOp → Prop
  | .TypeTest _ | .Cmp _ | .TestArity _ | .IsFunctionArity | .IsTaggedTuple _ _ => True
  | _ => False

/-- The rows the lifter emits for the F0 fragment. A non-tail direct call (`call`, 4) has one
result, no exception edge, and meets `direct` (callee, argument count) like a direct tail call.
A closure creation (`make_fun3`, 171) meets `made` (callee, capture count), and a non-tail
closure call with no exception edge (`call_fun` / `call_fun2`, 75 / 178) is a row too; a caller that
needs nothing of closure creations takes `fun _ _ => True`. A guard primitive has one result and no
failure edge. -/
def F0Emit (direct made : ssa.FuncId → Nat → Prop) : ssa.SsaInstr → Prop
  | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstLiteral _ _ | .Line _ | .RedsCheck _
  | .HeapCheck _ => True
  | .CallDirect dsts c args none => dsts.val.length = 1 ∧ direct c args.val.length
  | .MakeFun _ id free => made id free.val.length
  | .CallFun _ _ _ none => True
  | .Prim dsts op _ none => dsts.val.length = 1 ∧ GuardPrim op
  | _ => False

/-- The terminators the lifter emits for the F0 fragment: every terminator. A direct tail call
meets `direct` (callee, argument count), and a raise is an `error` (`abi::EXC_ERROR`, the class
`func_info` raises). A caller that needs nothing of direct tail calls takes `fun _ _ => True`. -/
def F0TermOut (direct : ssa.FuncId → Nat → Prop) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | .Raise cls _ => cls.val = 2
  | _ => True

/-- Every row of the lifter's output before compaction has the F0 shape. -/
def RowsOk (direct made : ssa.FuncId → Nat → Prop) (blocks : List ssa.SsaBlock) : Prop :=
  ∀ blk ∈ blocks, (∀ ins ∈ blk.instrs.val, F0Emit direct made ins) ∧ F0TermOut direct blk.term

theorem instr_edge_f0 {ins : ssa.SsaInstr} (shape : F0Emit direct made ins) : ssa.verify.instr_edge ins = ok none := by
  cases ins <;> try simp_all [F0Emit, ssa.verify.instr_edge]
  case CallDirect exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]
  case CallFun exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]
  case Prim fail => cases fail <;> simp_all [F0Emit, ssa.verify.instr_edge]

theorem set_instr_edge_f0 {ins : ssa.SsaInstr} (shape : F0Emit direct made ins) (map : Slice U32) :
    ssa.verify.set_instr_edge ins map = ok ins := by
  cases ins <;> try simp_all [F0Emit, ssa.verify.set_instr_edge]
  case CallDirect exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]
  case CallFun exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]
  case Prim fail => cases fail <;> simp_all [F0Emit, ssa.verify.set_instr_edge]

private theorem remap_instrs_f0 {map : alloc.vec.Vec U32} {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs.val, F0Emit direct made ins)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    result.val = instrs.val := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine loop_success _ (fun state : alloc.vec.Vec ssa.SsaInstr × Usize => state.1.val = instrs.val)
    (fun result => result.val = instrs.val) ?_ ?_ _ _ rfl run
  · rintro ⟨cur, j⟩ next same step
    change cur.val = instrs.val at same
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      rw [set_instr_edge_f0 (rows _ (same ▸ List.getElem_mem inside))] at edgeRun
      obtain rfl := Result.ok_injective edgeRun
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      change (cur.set j cur.val[j.val]).val = instrs.val
      rw [alloc.vec.Vec.set_val_eq, List.set_getElem_self, same]
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final same step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact same



/-- Remapping keeps the terminator's kind and a direct tail call's callee and arguments. -/
theorem remap_term_out {t moved : ssa.SsaTerm} {map : Slice U32}
    (run : ssa.verify.remap_term t map = ok moved) (allowed : F0TermOut direct t) :
    F0TermOut direct moved := by
  cases t with
  | TailCallDirect _ _ =>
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
  | _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    exact allowed

theorem header_f0 {flag : Bool} {instrs : List ssa.SsaInstr} (rows : ∀ ins ∈ instrs, F0Emit direct made ins) :
    ∀ ins ∈ headerInstructions flag instrs, F0Emit direct made ins := by
  unfold headerInstructions
  split
  · split
    · exact rows
    · intro ins member
      rcases List.mem_cons.mp member with rfl | rest
      · trivial
      · exact rows ins rest
  · exact rows

/-- Compaction of F0 rows keeps F0 rows and F0 terminators. -/
theorem compacted_f0 {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : RowsOk direct made source.val) :
    ∀ final ∈ output.val, (∀ ins ∈ final.instrs.val, F0Emit direct made ins) ∧ F0TermOut direct final.term := by
  obtain ⟨visited, ids, count, beforeHeaders, headers, size, _, _, number, layout, _, marks⟩ :=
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
    obtain ⟨instrsOk, termOk⟩ := rows source.val[k] (List.getElem_mem kSource)
    obtain ⟨_, _, instrsRun, termRun⟩ := remapped
    refine ⟨?_, ?_⟩
    · rw [instructions, remap_instrs_f0 instrsOk instrsRun]
      exact header_f0 instrsOk
    · rw [shape]
      exact remap_term_out termRun termOk
