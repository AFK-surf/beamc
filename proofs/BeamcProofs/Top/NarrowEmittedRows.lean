import BeamcProofs.Top.NarrowHandlerBridge
import BeamcProofs.Sim.BeamToSsa.LiftNarrowCall

/-!
# `NarrowEmit` + `NoArithExc` + `NarrowTermOut` row invariants for `FnLift`

Combines `LiftNarrowCompact.NarrowRowsOk` (`NarrowEmit` / `NarrowTermOut`) with
`NarrowRowsLift.NoArithExcRows` (`NoArithExc`) into a single predicate `NGood` on `FnLift` states,
and proves preservation across `emit`, `terminate`, `exc_edge` (on `Certified` modules where
`catch` `62` is excluded), and `compact_and_mark_loops_core`.
-/

namespace BeamcProofs.Top.NarrowEmittedRows

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (Frame)
open BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact (NarrowEmit NarrowTermOut NarrowRowsOk)
open BeamcProofs.Top.NarrowRowsLift (NoArithExc NoArithExcRows)
open BeamcProofs.Top.NarrowHandlerBridge (exc_edge_try_trampoline)

/-- Combined instruction invariant for `NarrowHandlerEdge.narrowFunction_of_rows`. -/
abbrev NInstr (ins : ssa.SsaInstr) : Prop :=
  NarrowEmit (fun _ _ => True) (fun _ _ => True) ins ∧ NoArithExc ins

/-- Combined terminator invariant. -/
abbrev NTerm (t : ssa.SsaTerm) : Prop :=
  NarrowTermOut (fun _ _ => True) t

/-- Block-list invariant combining `NarrowRowsOk` and `NoArithExcRows`. -/
def NRowsOk (blocks : List ssa.SsaBlock) : Prop :=
  NarrowRowsOk (fun _ _ => True) (fun _ _ => True) blocks ∧ NoArithExcRows blocks

/-- State-level invariant on `FnLift`. -/
def NGood (s : FnLift) : Prop :=
  NRowsOk s.blocks.val

theorem nRowsOk_set_instrs {l : List ssa.SsaBlock} {i : Nat} {row next : ssa.SsaBlock}
    (rows : NRowsOk l) (found : l[i]? = some row)
    (instrs : ∀ ins ∈ next.instrs.val, NInstr ins)
    (term : next.term = row.term) : NRowsOk (l.set i next) := by
  refine ⟨?_, ?_⟩
  · intro k blk atK
    by_cases same : k = i
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_set_self inside] at atK
      obtain rfl := Option.some.inj atK
      exact ⟨fun ins h => (instrs ins h).1, term ▸ (rows.1 k row found).2⟩
    · rw [List.getElem?_set_ne (Ne.symm same)] at atK
      exact rows.1 k blk atK
  · intro k blk atK
    by_cases same : k = i
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_set_self inside] at atK
      obtain rfl := Option.some.inj atK
      exact fun ins h => (instrs ins h).2
    · rw [List.getElem?_set_ne (Ne.symm same)] at atK
      exact rows.2 k blk atK

theorem nRowsOk_set_term {l : List ssa.SsaBlock} {i : Nat} {row : ssa.SsaBlock} {t : ssa.SsaTerm}
    (rows : NRowsOk l) (found : l[i]? = some row) (allowed : NTerm t) :
    NRowsOk (l.set i { row with term := t }) := by
  refine ⟨?_, ?_⟩
  · intro k blk atK
    by_cases same : k = i
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_set_self inside] at atK
      obtain rfl := Option.some.inj atK
      exact ⟨(rows.1 k row found).1, allowed⟩
    · rw [List.getElem?_set_ne (Ne.symm same)] at atK
      exact rows.1 k blk atK
  · intro k blk atK
    by_cases same : k = i
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp found).1
      rw [List.getElem?_set_self inside] at atK
      obtain rfl := Option.some.inj atK
      exact rows.2 k row found
    · rw [List.getElem?_set_ne (Ne.symm same)] at atK
      exact rows.2 k blk atK

theorem nRowsOk_append {l : List ssa.SsaBlock} {row : ssa.SsaBlock}
    (rows : NRowsOk l)
    (instrs : ∀ ins ∈ row.instrs.val, NInstr ins)
    (term : NTerm row.term) : NRowsOk (l ++ [row]) := by
  refine ⟨?_, ?_⟩
  · intro k blk atK
    by_cases lt : k < l.length
    · rw [List.getElem?_append_left lt] at atK
      exact rows.1 k blk atK
    · rw [List.getElem?_append_right (by omega)] at atK
      have heq : k - l.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp atK).1
        simp at this; omega
      rw [heq] at atK
      obtain rfl := Option.some.inj atK
      exact ⟨fun ins h => (instrs ins h).1, term⟩
  · intro k blk atK
    by_cases lt : k < l.length
    · rw [List.getElem?_append_left lt] at atK
      exact rows.2 k blk atK
    · rw [List.getElem?_append_right (by omega)] at atK
      have heq : k - l.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp atK).1
        simp at this; omega
      rw [heq] at atK
      obtain rfl := Option.some.inj atK
      exact fun ins h => (instrs ins h).2

/-- `FnLift.emit` preserves `NGood` for any instruction meeting `NInstr`. -/
theorem emit_ngood (s : FnLift) (ins : ssa.SsaInstr) (shape : NInstr ins)
    (hok : NGood s) :
    LiftEmissionGrowth.Post (FnLift.emit s ins) (fun out => NGood out ∧ Frame s out) := by
  intro out run
  unfold FnLift.emit at run
  split at run
  · obtain rfl := Result.ok_injective run
    exact ⟨hok, Frame.refl _⟩
  · simp only [lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, rfl, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    change NRowsOk (s.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    refine nRowsOk_set_instrs hok (List.getElem?_eq_getElem inside) ?_ rfl
    intro x mem
    change x ∈ v.val at mem
    rw [BeamcProofs.Ssa.push_ok _ _ _ pushed] at mem
    rcases List.mem_append.mp mem with old | new
    · exact ⟨(hok.1 _ _ (List.getElem?_eq_getElem inside)).1 x old,
             hok.2 _ _ (List.getElem?_eq_getElem inside) x old⟩
    · obtain rfl := List.mem_singleton.mp new
      exact shape

/-- `FnLift.terminate` preserves `NGood` for any terminator meeting `NTerm`. -/
theorem terminate_ngood (s : FnLift) (t : ssa.SsaTerm) (allowed : NTerm t)
    (hok : NGood s) :
    LiftEmissionGrowth.Post (FnLift.terminate s t) (fun out => NGood out ∧ Frame s out) := by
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
    exact ⟨hok, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  | some c =>
    rw [hc] at termRun
    by_cases inside : c.val < s.blocks.slice.val.length
    · obtain ⟨actual, done, shape⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s.blocks.slice c t inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans termRun))
      refine ⟨?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
      change NRowsOk actual.val
      rw [shape]
      exact nRowsOk_set_term hok (List.getElem?_eq_getElem inside) allowed
    · simp only [ssa.lift.terminate_block, lift, bind_ok] at termRun
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp termRun
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact (inside bound).elim

/-- `FnLift.exc_edge` preserves `NGood` on any `Certified` module whose handler stack contains
only `Pushed` rows (empty `try` trampoline jumping to the handler label block). -/
theorem exc_edge_ngood {s after : FnLift} {input : LiftInput} {idx : Usize}
    {edge : Option ssa.BlockId}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (pushed : LiftHandlerOrigin.StackPushed input.m s.hstack)
    (run : FnLift.exc_edge s input idx = ok (.Ok edge, after))
    (hok : NGood s)
    (fits : s.blocks.val.length < 2 ^ 32) :
    NGood after ∧ after.cur = s.cur ∧ after.ssa_of = s.ssa_of ∧ after.hstack = s.hstack := by
  cases edge with
  | none =>
    cases he : s.hstack.val with
    | nil =>
      have h := LiftF0Rows.exc_edge_empty s input idx he
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (h.symm.trans run))
      exact ⟨hok, rfl, rfl, rfl⟩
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
    obtain ⟨_, _, _, dst, args, row, _, _, _, _, _, cur, numbers, stack, blocks, instrs, term⟩ :=
      exc_edge_try_trampoline code pushed run fits
    refine ⟨?_, cur, numbers, stack⟩
    change NRowsOk after.blocks.val
    rw [blocks]
    exact nRowsOk_append hok (by intro ins h; rw [instrs] at h; cases h) (by rw [term]; trivial)

/-- Compaction preserves `NarrowEmit`, `NarrowTermOut`, and `NoArithExc`. -/
theorem compacted_ngood {source output : alloc.vec.Vec ssa.SsaBlock}
    (fits : source.val.length < ssa.verify.NONE.val)
    (run : ssa.verify.compact_and_mark_loops_core source = ok (.Ok output))
    (rows : NRowsOk source.val) :
    ∀ final ∈ output.val,
      (∀ ins ∈ final.instrs.val, NarrowEmit (fun _ _ => True) (fun _ _ => True) ins) ∧
        (∀ ins ∈ final.instrs.val, NoArithExc ins) ∧
        NarrowTermOut (fun _ _ => True) final.term := by
  intro final mem
  have h1 := LiftNarrowCompact.compacted_narrow fits run rows.1 final mem
  have h2 := NarrowRowsLift.compacted_noArithExc fits run rows.2 final mem
  exact ⟨h1.1, h2, h1.2⟩

end BeamcProofs.Top.NarrowEmittedRows
