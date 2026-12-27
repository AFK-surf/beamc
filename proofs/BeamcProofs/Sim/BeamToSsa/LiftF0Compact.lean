import BeamcCore.Abi.Funs
import BeamcProofs.Opt.Extracted.LiftLayout

/-! Rows of the F0 shape survive `compact_and_mark_loops`. A raising row has class `error`; jumps
may enter the function head's `func_info` block (a clause that does not match falls to
`function_clause`), so compaction keeps it when some retained block
jumps to it (`REFERENCE-F0-RAISE`). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Compact

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val marked none_val push_ok slot vidx_ok)
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank compactId rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftReachability (Reachable Successor)
open BeamcProofs.Opt.Extracted.LiftLayout (RemappedBlock compact_and_mark_loop_layout)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- The primitives an F0 row may call (`Prim d op args none`): a whitelist, one line per
`PrimOp`. `NifStart` is the `-nifs` stub's check (`lift_nif_start`, NIFSTART-ADMIT); `Cmp` is a
comparison (39–44) and the tests are `is_integer` … `is_boolean`, `test_arity` and
`is_tagged_tuple`; their `Branch` is the block's terminator. -/
def F0Prim : ssa.PrimOp → Prop
  | .NifStart => True
  | .Cmp _ => True
  | .TypeTest _ | .TestArity _ | .IsTaggedTuple _ _ => True
  | _ => False

/-- The rows the lifter emits for the F0 fragment. A non-tail direct call (`call`, 4) has one
result, no exception edge, and meets `direct` (callee, argument count) like a direct tail call.
A closure creation (`make_fun3`, 171) meets `made` (callee, capture count), and a non-tail
closure call with no exception edge (`call_fun` / `call_fun2`, 75 / 178) is a row too; a caller that
needs nothing of closure creations takes `fun _ _ => True`. A comparison (39 to 44) is a row
with no exception edge; its `Branch` is the block's terminator. List cells and tuples are built
(`put_list`, `put_tuple2`) and read (`get_list`, `get_hd`, `get_tl`, `get_tuple_element`). A BIF call
(`bif0`–`bif3`, `gc_bif1`–`gc_bif3`) and the `+`, `-`, `*` the lifter makes of one have no failure edge. A remote call
(`call_ext`) is a `CallDirect`, a `CallBif` or, for an import that resolves to neither, a `CallApply`
(`check_narrow` refuses the function that keeps one, `ssa::program::refused_instr`). A `send` outside a handler is
a `Send`. -/
def F0Emit (direct made : ssa.FuncId → Nat → Prop) : ssa.SsaInstr → Prop
  | .ConstSmall _ _ | .ConstAtom _ _ | .ConstNil _ | .ConstLiteral _ _ | .Line _ | .RedsCheck _
  | .HeapCheck _ | .ConsHead _ _ | .ConsTail _ _ | .MakeCons _ _ _ | .MakeTuple _ _ _
  | .TupleGet _ _ _ => True
  | .Prim _ op _ none => F0Prim op
  | .CallDirect dsts c args none => dsts.val.length = 1 ∧ direct c args.val.length
  | .MakeFun _ id free => made id free.val.length
  | .CallFun _ _ _ none | .CallApply _ _ _ _ none => True
  | .Send _ _ _ _ => True
  | .CallBif _ _ _ _ none | .Add _ _ _ none | .Sub _ _ _ none | .Mul _ _ _ none => True
  | _ => False

/-- The terminators the lifter emits for the F0 fragment. A raise (`func_info`, and the error
opcodes in any block) has class `error`, and a direct tail call meets `direct`
(callee, argument count); a caller that needs nothing of direct tail calls takes
`fun _ _ => True`. -/
def F0TermOk (direct : ssa.FuncId → Nat → Prop) (_avoid _here : Nat) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | .Return _ | .Jump _ _ | .TailCallBif _ _ _ | .TailCallApply _ _ _ | .TailCallFun _ _ | .Unreachable => True
  | .Branch _ _ _ _ _ | .Switch _ _ _ _ _ => True
  | .Raise cls _ => cls = beamc_core.abi.EXC_ERROR

/-- Every row of the lifter's output before compaction has the F0 shape. -/
def RowsOk (direct made : ssa.FuncId → Nat → Prop) (avoid : Nat) (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    (∀ ins ∈ blk.instrs.val, F0Emit direct made ins) ∧ F0TermOk direct avoid k blk.term

theorem instr_edge_f0 {ins : ssa.SsaInstr} (shape : F0Emit direct made ins) : ssa.verify.instr_edge ins = ok none := by
  cases ins <;> try simp_all [F0Emit, ssa.verify.instr_edge]
  case CallDirect exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]
  case CallFun exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]
  case Prim exc => cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge]
  all_goals (rename_i exc; cases exc <;> simp_all [F0Emit, ssa.verify.instr_edge])

theorem set_instr_edge_f0 {ins : ssa.SsaInstr} (shape : F0Emit direct made ins) (map : Slice U32) :
    ssa.verify.set_instr_edge ins map = ok ins := by
  cases ins <;> try simp_all [F0Emit, ssa.verify.set_instr_edge]
  case CallDirect exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]
  case CallFun exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]
  case Prim exc => cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge]
  all_goals (rename_i exc; cases exc <;> simp_all [F0Emit, ssa.verify.set_instr_edge])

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

/-- The terminators left after compaction: what `F0TermOk` allows, a raise of class `error`
wherever compaction placed its block. -/
def F0TermOut (direct : ssa.FuncId → Nat → Prop) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | .Return _ | .Jump _ _ | .TailCallBif _ _ _ | .TailCallApply _ _ _ | .TailCallFun _ _ | .Unreachable => True
  | .Branch _ _ _ _ _ | .Switch _ _ _ _ _ => True
  | .Raise cls _ => cls = beamc_core.abi.EXC_ERROR

/-- Remapping keeps the terminator's kind, so an F0 terminator stays one. -/
theorem remap_term_out {avoid here : Nat} {t moved : ssa.SsaTerm} {map : Slice U32}
    (run : ssa.verify.remap_term t map = ok moved) (allowed : F0TermOk direct avoid here t) :
    F0TermOut direct moved := by
  cases t with
  | Return _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | Jump _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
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
  | Unreachable =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | TailCallApply _ _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
  | TailCallBif _ _ _ =>
    simp only [ssa.verify.remap_term] at run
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
  | TailCallFun _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial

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

/-- Compaction of F0 rows keeps F0 rows and F0 terminators; the `func_info` block's raise
stays when some retained block jumps to it. -/
theorem compacted_f0 {avoid : Nat} {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : RowsOk direct made avoid source.val) :
    ∀ final ∈ output.val, (∀ ins ∈ final.instrs.val, F0Emit direct made ins) ∧ F0TermOut direct final.term := by
  obtain ⟨_, ids, _, beforeHeaders, _, size, _, _, number, layout, _, marks⟩ :=
    compact_and_mark_loop_layout fits run
  intro final member
  obtain ⟨r, atR⟩ := List.getElem?_of_mem member
  have rInside := (List.getElem?_eq_some_iff.mp atR).1
  obtain ⟨idsLength, _, assigned⟩ := compact_ids_rank number
  rw [deref_val] at idsLength assigned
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
    · rw [instructions, remap_instrs_f0 instrsOk instrsRun]
      exact header_f0 instrsOk
    · rw [shape]
      exact remap_term_out termRun termOk
