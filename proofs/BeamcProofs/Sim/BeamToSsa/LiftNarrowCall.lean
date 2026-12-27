import BeamcProofs.Sim.BeamToSsa.LiftExcEdgeLanding
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact

/-!
# Handler-tolerant direct-call and closure-row invariants

`DirectRow` / `DirectTerm` track only the facts that `DirectTailsLinked`, `DirectCallsLinked`,
and `MakeFunsLinked` read from the lifter's output:
* `CallDirect dsts c args _` satisfies `dsts.val.length = 1 ∧ direct c args.val.length`,
* `MakeFun _ id free` satisfies `made id free.val.length`,
* `TailCallDirect c args` satisfies `direct c args.val.length`,
* every other instruction and terminator is unconstrained (`True`).

Unlike `LiftF0Compact.F0Emit`, this invariant ignores exception edges and `Raise` classes, so it
survives `FnLift.exc_edge` (both `none` and `some e`) without any `hstack = []` or
`admitted_not_push` / `admitted_not_handler` premise.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowCall

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val push_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftLayout (compact_and_mark_loop_layout)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (Frame)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- Instruction invariant tracking only `CallDirect` and `MakeFun`. -/
def DirectRow (direct made : ssa.FuncId → Nat → Prop) : ssa.SsaInstr → Prop
  | .CallDirect dsts c args _ => dsts.val.length = 1 ∧ direct c args.val.length
  | .MakeFun _ id free => made id free.val.length
  | _ => True

/-- Terminator invariant tracking only `TailCallDirect`. -/
def DirectTerm (direct : ssa.FuncId → Nat → Prop) : ssa.SsaTerm → Prop
  | .TailCallDirect c args => direct c args.val.length
  | _ => True

/-- Every block satisfies `DirectRow` on its body and `DirectTerm` on its terminator. -/
def DirectRowsOk (direct made : ssa.FuncId → Nat → Prop) (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    (∀ ins ∈ blk.instrs.val, DirectRow direct made ins) ∧ DirectTerm direct blk.term

theorem rows_set_instrs {l : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock}
    (rows : DirectRowsOk direct made l) (found : l[i]? = some row)
    (instrs : ∀ ins ∈ next.instrs.val, DirectRow direct made ins)
    (term : next.term = row.term) : DirectRowsOk direct made (l.set i next) := by
  intro k blk atK
  by_cases same : k = i
  · subst same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_set_self inside] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨instrs, term ▸ (rows k row found).2⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at atK
    exact rows k blk atK

theorem rows_set_term {l : List ssa.SsaBlock} {i : Nat} {row : ssa.SsaBlock} {t : ssa.SsaTerm}
    (rows : DirectRowsOk direct made l) (found : l[i]? = some row) (allowed : DirectTerm direct t) :
    DirectRowsOk direct made (l.set i { row with term := t }) := by
  intro k blk atK
  by_cases same : k = i
  · subst same
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [List.getElem?_set_self inside] at atK
    obtain rfl := Option.some.inj atK
    exact ⟨(rows k row found).1, allowed⟩
  · rw [List.getElem?_set_ne (Ne.symm same)] at atK
    exact rows k blk atK

theorem rows_append {l : List ssa.SsaBlock} {row : ssa.SsaBlock}
    (rows : DirectRowsOk direct made l)
    (instrs : ∀ ins ∈ row.instrs.val, DirectRow direct made ins)
    (term : DirectTerm direct row.term) : DirectRowsOk direct made (l ++ [row]) := by
  intro k blk atK
  by_cases lt : k < l.length
  · rw [List.getElem?_append_left lt] at atK
    exact rows k blk atK
  · rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at atK
    by_cases eq : k = l.length
    · subst eq
      simp at atK
      subst atK
      exact ⟨instrs, term⟩
    · have : 1 ≤ k - l.length := by omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' this
      rw [hn] at atK
      simp at atK

/-- `FnLift.emit` preserves `DirectRowsOk` for any instruction meeting `DirectRow`. -/
theorem emit_direct (s : FnLift) (ins : ssa.SsaInstr) (shape : DirectRow direct made ins)
    (ok : DirectRowsOk direct made s.blocks.val) :
    Post (FnLift.emit s ins) (fun out => DirectRowsOk direct made out.blocks.val ∧ Frame s out) := by
  intro out run
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run
    exact ⟨ok, Frame.refl _⟩
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    change DirectRowsOk direct made (s.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    refine rows_set_instrs ok (List.getElem?_eq_getElem inside) ?_ rfl
    intro x mem
    change x ∈ v.val at mem
    rw [push_ok _ _ _ pushed] at mem
    rcases List.mem_append.mp mem with old | new
    · exact (ok _ _ (List.getElem?_eq_getElem inside)).1 x old
    · obtain rfl := List.mem_singleton.mp new
      exact shape

/-- `FnLift.terminate` preserves `DirectRowsOk` for any terminator meeting `DirectTerm`. -/
theorem terminate_direct (s : FnLift) (t : ssa.SsaTerm) (allowed : DirectTerm direct t)
    (ok : DirectRowsOk direct made s.blocks.val) :
    Post (FnLift.terminate s t) (fun out => DirectRowsOk direct made out.blocks.val ∧ Frame s out) := by
  intro out run
  unfold FnLift.terminate at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨s1, o⟩, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective run
  cases hc : s.cur with
  | none =>
    rw [hc] at termRun
    simp only [ssa.lift.terminate_block] at termRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective termRun)
    exact ⟨ok, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | some c =>
    rw [hc] at termRun
    by_cases inside : c.val < s.blocks.slice.val.length
    · obtain ⟨actual, done, shape⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s.blocks.slice c t inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans termRun))
      refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      change DirectRowsOk direct made actual.val
      rw [shape]
      exact rows_set_term ok (List.getElem?_eq_getElem inside) allowed
    · simp only [ssa.lift.terminate_block, lift, bind_ok] at termRun
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp termRun
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact (inside bound).elim

/-- **`FnLift.exc_edge` preserves `DirectRowsOk` whether a handler is open or not.**
When no handler is open, the state is unchanged; when one is open, the appended trampoline block
contains either `[]` or `[CatchValue]` and ends in `.Jump`. -/
theorem exc_edge_direct {s after : FnLift} {input : LiftInput} {idx : Usize}
    {edge : Option ssa.BlockId}
    (run : FnLift.exc_edge s input idx = ok (.Ok edge, after))
    (ok : DirectRowsOk direct made s.blocks.val)
    (fits : s.blocks.val.length < 2 ^ 32) :
    DirectRowsOk direct made after.blocks.val ∧ after.cur = s.cur ∧
      after.ssa_of = s.ssa_of ∧ after.hstack = s.hstack := by
  cases edge with
  | none =>
    cases he : s.hstack.val with
    | nil =>
      have h : FnLift.exc_edge s input idx =
          Result.ok ((core.result.Result.Ok none : core.result.Result (Option ssa.BlockId) CompileError), s) :=
        BeamcProofs.Sim.BeamToSsa.LiftF0Rows.exc_edge_empty s input idx he
      have eq := Result.ok_injective (h.symm.trans run)
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact ⟨ok, rfl, rfl, rfl⟩
    | cons _ _ =>
      unfold FnLift.exc_edge at run
      simp only [alloc.vec.Vec.is_empty, bind_ok] at run
      have hne : decide (s.hstack.length = 0) = false := by
        simp [alloc.vec.Vec.length, he]
      rw [hne] at run
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, lab, is_catch⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [uncurry_apply_pair] at run
      cases is_catch
      · simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨⟨made, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases made with
        | Err _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
          obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
          have heq := (Prod.mk.inj (Result.ok_injective run)).1
          rw [heq] at h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          cases Result.ok_injective h
        | Ok _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          cases (Prod.mk.inj (Result.ok_injective run)).1
      · simp only [↓reduceIte] at run
        obtain ⟨resolution, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases resolution with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at run
          obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
          have heq := (Prod.mk.inj (Result.ok_injective run)).1
          rw [heq] at h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          cases Result.ok_injective h
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          split at run
          · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases (Prod.mk.inj (Result.ok_injective run)).1
          · obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
            simp only [lift, bind_ok] at run
            obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨r2, _, run⟩ := (bind_eq_ok _ _ _).mp run
            cases r2 with
            | Err _ =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from, bind_ok] at run
              obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
              have heq := (Prod.mk.inj (Result.ok_injective run)).1
              rw [heq] at h
              obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
              cases Result.ok_injective h
            | Ok _ =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
              cases (Prod.mk.inj (Result.ok_injective run)).1
  | some e =>
    obtain ⟨_, _, isCatch, _, _, _, row, _, _, _, _, _, cur, numbers, stack, rows, term,
      catchRow, tryRow⟩ := LiftExcEdge.exc_edge_row run fits
    refine ⟨?_, cur, numbers, stack⟩
    rw [rows]
    refine rows_append ok ?_ (by rw [term]; trivial)
    intro ins mem
    cases hc : isCatch with
    | false =>
      rw [tryRow hc] at mem
      cases mem
    | true =>
      obtain ⟨d, instrs⟩ := catchRow hc
      rw [instrs] at mem
      obtain rfl := List.mem_singleton.mp mem
      trivial

/-- `set_instr_edge` preserves `DirectRow` (it modifies only exception-edge fields). -/
theorem set_instr_edge_direct {ins ins' : ssa.SsaInstr} {map : Slice U32}
    (shape : DirectRow direct made ins)
    (run : ssa.verify.set_instr_edge ins map = ok ins') :
    DirectRow direct made ins' := by
  cases ins <;> try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; exact shape)
  case CallDirect dsts c args exc =>
    simp only [ssa.verify.set_instr_edge] at run
    cases exc with
    | none => obtain rfl := Result.ok_injective run; exact shape
    | some _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      exact shape
  case UnboxI64 | IntDiv | IntRem =>
    simp only [ssa.verify.set_instr_edge] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    trivial
  all_goals
    rename_i exc
    cases exc with
    | none =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain rfl := Result.ok_injective run
      trivial
    | some _ =>
      simp only [ssa.verify.set_instr_edge] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := Result.ok_injective run
      trivial

private theorem remap_instrs_direct {map : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs.val, DirectRow direct made ins)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    ∀ ins ∈ result.val, DirectRow direct made ins := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize =>
      ∀ ins ∈ state.1.val, DirectRow direct made ins)
    (fun result => ∀ ins ∈ result.val, DirectRow direct made ins)
    ?_ ?_ _ _ rows run
  · rintro ⟨cur, j⟩ next kept step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have siOk : DirectRow direct made si' :=
        set_instr_edge_direct (kept _ (List.getElem_mem inside)) edgeRun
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

theorem remap_term_direct {t moved : ssa.SsaTerm} {map : Slice U32}
    (run : ssa.verify.remap_term t map = ok moved) (allowed : DirectTerm direct t) :
    DirectTerm direct moved := by
  cases t with
  | TailCallDirect _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    exact allowed
  | Return _ | Raise _ _ | Unreachable | TailCallApply _ _ _ | TailCallBif _ _ _ | TailCallFun _ _ =>
    simp only [ssa.verify.remap_term] at run
    obtain rfl := Result.ok_injective run
    trivial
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

theorem header_direct {flag : Bool} {instrs : List ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs, DirectRow direct made ins) :
    ∀ ins ∈ headerInstructions flag instrs, DirectRow direct made ins := by
  unfold headerInstructions
  split
  · split
    · exact rows
    · intro ins member
      rcases List.mem_cons.mp member with rfl | rest
      · trivial
      · exact rows ins rest
  · exact rows

/-- Compaction preserves `DirectRow` and `DirectTerm` regardless of handlers. -/
theorem compacted_direct {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : DirectRowsOk direct made source.val) :
    ∀ final ∈ output.val,
      (∀ ins ∈ final.instrs.val, DirectRow direct made ins) ∧ DirectTerm direct final.term := by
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
      exact header_direct (remap_instrs_direct instrsOk instrsRun)
    · rw [shape]
      exact remap_term_direct termRun termOk

end BeamcProofs.Sim.BeamToSsa.LiftNarrowCall
