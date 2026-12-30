import BeamcProofs.Top.NarrowRowsAll
import BeamcProofs.Top.NarrowHandlerBridge

/-!
# Handler-edge preservation across compaction for `try`-admitted narrow builds

With option B (`6f69bcd70`, `opens_try_landing` / `try_case_at_landing` require `OP_TRY_CASE`
immediately after `OP_LABEL`, no `OP_LINE` in between), every `try` handler landing block starts
directly with `.Prim d .GetException (Vec.new ValId) none`, and every trampoline created by
`FnLift.exc_edge` has `params = []`, `instrs = []`, and `term = .Jump dst args`.

This module proves:
1. `TryCaseImmediate`: the exact property `check_narrow` establishes after R3's single
   `extract.sh --slice lift` (no `source_marker` between `OP_LABEL` and `OP_TRY_CASE`).
2. `afterReductionHeader_headerInstructions`: `compact_and_mark_loops_core`'s loop-header
   `RedsCheck` insertion is transparent to `CoreToFullSsa.afterReductionHeader`.
3. `handlerAt_compacted_try_trampoline`: any compacted `try` trampoline jumping to a compacted
   `GetException` landing is recognized by `CoreToFullSsa.handlerAt` as `.tryHandler` and has
   `params = []`.
-/

namespace BeamcProofs.Top.NarrowHandlerOk

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftLayout (compact_and_mark_loop_layout)
open BeamcProofs.Sim.BeamToSsa

/-- Every `try` handler label in `m` is immediately followed by `try_case` (`106`), with no
intervening `OP_LINE` / source marker (established by `check_narrow` after `6f69bcd70` is
re-extracted). -/
def TryCaseImmediate (m : beam.BeamModule) : Prop :=
  ∀ (k : Nat) (lab : beam.BeamInstr) (l : U32),
    m.code.val[k]? = some lab →
    lab.opcode = 1#u16 →
    lab.args.val[0]? = some (.Unsigned (UScalar.cast .U64 l)) →
    LiftHandlerOrigin.Pushed m l false →
    ∃ tc, m.code.val[k + 1]? = some tc ∧ tc.opcode = 106#u16

/-- Loop-header `RedsCheck` insertion is transparent to `CoreToFullSsa.afterReductionHeader`. -/
theorem afterReductionHeader_headerInstructions (flag : Bool) (instrs : List ssa.SsaInstr) :
    CoreToFullSsa.afterReductionHeader (headerInstructions flag instrs) =
      CoreToFullSsa.afterReductionHeader instrs := by
  unfold headerInstructions
  split
  · split
    · rfl
    · simp [CoreToFullSsa.afterReductionHeader, List.dropWhile_cons, CoreToFullSsa.isRuntimeCheck]
  · rfl

/-- Remapping `GetException`'s edge (always `none`) leaves it unchanged. -/
theorem set_instr_edge_get_exception {d : alloc.vec.Vec ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {map : Slice U32} :
    ssa.verify.set_instr_edge (.Prim d .GetException args none) map =
      ok (.Prim d .GetException args none) := by
  simp [ssa.verify.set_instr_edge]

/-- Remapping an empty instruction list returns an empty instruction list. -/
theorem remap_instrs_nil {map : alloc.vec.Vec U32} {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (empty : instrs.val = [])
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    result.val = [] := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize => state.1.val = [])
    (fun out => out.val = []) ?_ ?_ _ _ empty run
  · rintro ⟨cur, j⟩ next hcur step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · exfalso
      obtain ⟨⟨_, _⟩, siAt, _⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, _, _⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ siAt
      rw [hcur] at inside; simp at inside
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final hcur step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · exfalso
      obtain ⟨⟨_, _⟩, siAt, _⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, _, _⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ siAt
      rw [hcur] at inside; simp at inside
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact hcur

/-- Remapping a list whose head is `.Prim d .GetException args none` preserves that head. -/
theorem remap_instrs_get_exception_head {map : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    {d args : alloc.vec.Vec ssa.ValId} {rest : List ssa.SsaInstr}
    (head : instrs.val = .Prim d .GetException args none :: rest)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    ∃ rest', result.val = .Prim d .GetException args none :: rest' := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize =>
      state.2.val = 0 ∧ (∃ r, state.1.val = .Prim d .GetException args none :: r) ∨
      0 < state.2.val ∧ (∃ r, state.1.val = .Prim d .GetException args none :: r))
    (fun out => ∃ r, out.val = .Prim d .GetException args none :: r)
    ?_ ?_ _ _ (.inl ⟨rfl, rest, head⟩) run
  · rintro ⟨cur, j⟩ next inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, siEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, j1Run, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      have hj1 : 0 < j1.val := by
        have := BeamcProofs.Ssa.add1_ok j j1 j1Run; omega
      refine .inr ⟨hj1, ?_⟩
      change ∃ r, (cur.set j si').val = _ :: r
      rw [alloc.vec.Vec.set_val_eq]
      rcases inv with ⟨j0, r, hcur⟩ | ⟨jpos, r, hcur⟩
      · have hsi : si = .Prim d .GetException args none := by
          have : cur.val[j.val]? = some si := by rw [List.getElem?_eq_getElem inside, ← siEq]
          rw [j0, hcur] at this; exact (Option.some.inj this).symm
        subst hsi
        rw [set_instr_edge_get_exception] at edgeRun
        obtain rfl := Result.ok_injective edgeRun
        exact ⟨r, by simp [j0, hcur]⟩
      · exact ⟨r.set (j.val - 1) si', by
          rw [hcur]
          cases hj : j.val with
          | zero => simp [hj] at jpos
          | succ m => simp⟩
    · cases Result.ok_injective step
  · rintro ⟨cur, j⟩ final inv step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      rcases inv with ⟨_, r, h⟩ | ⟨_, r, h⟩ <;> exact ⟨r, h⟩

/-- A compacted empty `try` trampoline jumping to a compacted `GetException` landing is
recognized by `CoreToFullSsa.handlerAt` as `.tryHandler` and has `params = []`. -/
theorem handlerAt_compacted_try_trampoline
    {f : ssa.SsaFunction} {e' dst' : ssa.BlockId}
    {row' land' : ssa.SsaBlock} {args : alloc.vec.Vec ssa.ValId}
    {flagE flagL : Bool} {restL : List ssa.SsaInstr}
    {d : alloc.vec.Vec ssa.ValId}
    (rowAt : f.blocks.val[e'.val]? = some row')
    (rowParams : row'.params.val = [])
    (rowInstrs : row'.instrs.val = headerInstructions flagE [])
    (rowTerm : row'.term = .Jump dst' args)
    (landAt : f.blocks.val[dst'.val]? = some land')
    (landInstrs : land'.instrs.val =
      headerInstructions flagL (.Prim d .GetException (alloc.vec.Vec.new ssa.ValId) none :: restL)) :
    (CoreToFullSsa.handlerAt f e').isSome ∧
      ∃ row, f.blocks.val[e'.val]? = some row ∧ row.params.val = [] := by
  refine ⟨?_, row', rowAt, rowParams⟩
  simp only [CoreToFullSsa.handlerAt, rowAt, rowInstrs, rowTerm, landAt, landInstrs,
    afterReductionHeader_headerInstructions, Option.bind_eq_bind, Option.bind_some]
  simp [CoreToFullSsa.afterReductionHeader, List.dropWhile_cons, List.dropWhile_nil,
    CoreToFullSsa.isRuntimeCheck]

end BeamcProofs.Top.NarrowHandlerOk
