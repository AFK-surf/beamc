import BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact
import BeamcProofs.Sim.BeamToSsa.LiftNarrowRowsData
import BeamcProofs.Top.NarrowHandlerEdge

/-!
# `NoArithExc` and combined narrow-row preservation across compaction

`LiftNarrowCompact.compacted_narrow` preserves `NarrowEmit` and `NarrowTermOut` across
`compact_and_mark_loops_core`.  This module adds the matching preservation theorem for
`NoArithExc` (which rules out `Add`/`Sub`/`Mul` with an exception/overflow edge, matching
`crates/beamc-core/src/ssa/lift.rs:480-510`, where `bif_instr` always sets `overflow: None`).
-/

namespace BeamcProofs.Top.NarrowRowsLift

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok deref_val)
open BeamcProofs.Opt.Extracted.LiftCompaction (headerInstructions)
open BeamcProofs.Opt.Extracted.LiftNumbering (reachableRank rank_origin compact_ids_rank)
open BeamcProofs.Opt.Extracted.LiftLayout (compact_and_mark_loop_layout)
open BeamcProofs.Sim.BeamToSsa

/-- `Add`/`Sub`/`Mul` never carry an overflow/exception edge in the narrow certified build. -/
def NoArithExc : ssa.SsaInstr → Prop
  | .Add _ _ _ (some _) | .Sub _ _ _ (some _) | .Mul _ _ _ (some _) => False
  | _ => True

/-- Every block in `blocks` satisfies `NoArithExc`. -/
def NoArithExcRows (blocks : List ssa.SsaBlock) : Prop :=
  ∀ (k : Nat) (blk : ssa.SsaBlock), blocks[k]? = some blk →
    ∀ ins ∈ blk.instrs.val, NoArithExc ins

/-- `NoArithExc` unpacked to the three-conjunct form expected by `NarrowHandlerEdge.narrowFunction_of_rows`. -/
theorem noArithExc_tuple {f : ssa.SsaFunction}
    (h : ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val, NoArithExc ins) :
    ∀ b ∈ f.blocks.val,
      (∀ d l r e, ssa.SsaInstr.Add d l r (some e) ∉ b.instrs.val) ∧
      (∀ d l r e, ssa.SsaInstr.Sub d l r (some e) ∉ b.instrs.val) ∧
      (∀ d l r e, ssa.SsaInstr.Mul d l r (some e) ∉ b.instrs.val) :=
  fun b hb =>
    ⟨fun d l r e hm => h b hb _ hm,
     fun d l r e hm => h b hb _ hm,
     fun d l r e hm => h b hb _ hm⟩

/-- Remapping an instruction's edge preserves `NoArithExc`. -/
theorem set_instr_edge_noArithExc {ins ins' : ssa.SsaInstr} {map : Slice U32}
    (hok : NoArithExc ins) (run : ssa.verify.set_instr_edge ins map = ok ins') :
    NoArithExc ins' := by
  cases ins <;>
    try (simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; exact hok)
  case Add dst l r exc =>
    cases exc with
    | none => simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; trivial
    | some _ => exact False.elim hok
  case Sub dst l r exc =>
    cases exc with
    | none => simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; trivial
    | some _ => exact False.elim hok
  case Mul dst l r exc =>
    cases exc with
    | none => simp only [ssa.verify.set_instr_edge] at run; obtain rfl := Result.ok_injective run; trivial
    | some _ => exact False.elim hok
  case Prim _ _ _ exc | CallDirect _ _ _ exc | CallBif _ _ _ _ exc
    | CallApply _ _ _ _ exc | CallFun _ _ _ exc | RecvWait _ exc =>
    simp only [ssa.verify.set_instr_edge] at run
    cases exc with
    | none => obtain rfl := Result.ok_injective run; exact hok
    | some _ =>
      try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run)
      try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run)
      try (obtain rfl := Result.ok_injective run)
      all_goals trivial
  case UnboxI64 | IntDiv | IntRem =>
    simp only [ssa.verify.set_instr_edge] at run
    try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run)
    try (obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run)
    try (obtain rfl := Result.ok_injective run)
    all_goals trivial

private theorem remap_instrs_noArithExc {map : alloc.vec.Vec U32}
    {instrs result : alloc.vec.Vec ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs.val, NoArithExc ins)
    (run : ssa.verify.compact_and_mark_loops_core_loop1_loop0 map instrs 0#usize = ok result) :
    ∀ ins ∈ result.val, NoArithExc ins := by
  unfold ssa.verify.compact_and_mark_loops_core_loop1_loop0 at run
  refine loop_success _
    (fun state : alloc.vec.Vec ssa.SsaInstr × Usize =>
      ∀ ins ∈ state.1.val, NoArithExc ins)
    (fun result => ∀ ins ∈ result.val, NoArithExc ins)
    ?_ ?_ _ _ rows run
  · rintro ⟨cur, j⟩ next kept step
    simp only [ssa.verify.compact_and_mark_loops_core_loop1_loop0.body] at step
    split at step
    · obtain ⟨⟨si, back⟩, siAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, rfl, rfl⟩ := vidx_mut_ok _ _ _ _ siAt
      obtain ⟨si', edgeRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have siOk : NoArithExc si' :=
        set_instr_edge_noArithExc (kept _ (List.getElem_mem inside)) edgeRun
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

theorem header_noArithExc {flag : Bool} {instrs : List ssa.SsaInstr}
    (rows : ∀ ins ∈ instrs, NoArithExc ins) :
    ∀ ins ∈ headerInstructions flag instrs, NoArithExc ins := by
  unfold headerInstructions
  split
  · split
    · exact rows
    · intro ins member
      rcases List.mem_cons.mp member with rfl | rest
      · trivial
      · exact rows ins rest
  · exact rows

/-- Compaction preserves `NoArithExc`. -/
theorem compacted_noArithExc {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : NoArithExcRows source.val) :
    ∀ final ∈ output.val, ∀ ins ∈ final.instrs.val, NoArithExc ins := by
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
    obtain ⟨result, flag, atResult, _, _, instructions⟩ := marks.2 _ _ atMoved
    obtain rfl : result = final := Option.some.inj (atResult.symm.trans atR)
    have instrsOk := rows k source.val[k] (List.getElem?_eq_getElem kSource)
    obtain ⟨_, _, instrsRun, _⟩ := remapped
    rw [instructions]
    exact header_noArithExc (remap_instrs_noArithExc instrsOk instrsRun)

/-- `ssa.lift.bif_instr` always emits `Add`/`Sub`/`Mul` with `overflow := none` (or `CallBif`). -/
theorem bif_instr_noArithExc {dst m f : ssa.ValId} {args : alloc.vec.Vec ssa.ValId}
    {fail1 : Option ssa.BlockId} {arith : Option BeamcCore.Opt.ssa.lift.ArithmeticOp}
    {ins : ssa.SsaInstr}
    (h : BeamcCore.Opt.ssa.lift.bif_instr dst m f args fail1 arith = ok ins) :
    NoArithExc ins := by
  unfold BeamcCore.Opt.ssa.lift.bif_instr at h
  cases arith with
  | none =>
    dsimp only at h
    obtain rfl := Result.ok_injective h
    trivial
  | some op =>
    cases op <;> (
      dsimp only at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain rfl := Result.ok_injective h
      trivial)

end BeamcProofs.Top.NarrowRowsLift
