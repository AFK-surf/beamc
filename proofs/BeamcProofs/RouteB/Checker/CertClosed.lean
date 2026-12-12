import BeamcProofs.RouteB.Checker.CertPlacement
import BeamcProofs.RouteB.Checker.CertRows

/-!
# `CERT-OPT`: an unchanged function's steps stay in it (LV, 12-12)

The rows of a `programExt` function target its own interval and call link entries
(`CertRows`); a frame step goes only to its row's targets, its held handlers or a callee entry
(`FrameTargets.frameStep_lands`). This file puts the two together in program coordinates.
-/

namespace BeamcProofs.RouteB.Checker.Placement

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.FullPassSound (PcLayout SameFunctionHeader)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programExt programExt_pc_origin
  functionExt_position terminator_before_end programLink InFunc BlockStart CalleeEntry
  instrExt_row termBlockExt_row resumeAt resumeEdge_in_func)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (moduleLayout findEntry)
open BeamcProofs.Refine.FrameTargets (localTargets callTargets)

/-- **The targets of a source row**, in program coordinates: every row of `programExt` lies in
the interval of a placed function, its static targets stay in that interval, and its local calls
go to link entries of the module. -/
theorem source_row_targets {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt input external = some source) {m p : Nat} {row : FullSsa.Block}
    (read : (source.blocks m)[p]? = some row) :
    ∃ g base, (g, base) ∈ moduleLayout input m ∧ base ≤ p ∧ p < fend (g, base) ∧
      (∀ t ∈ localTargets p row, base ≤ t ∧ t < fend (g, base)) ∧
      ∀ t ∈ callTargets row, CalleeEntry (programLink input) m t := by
  obtain ⟨g, base, old, -, moduleEq, location, oldLink, -, low, cell⟩ :=
    programExt_pc_origin before read
  subst moduleEq
  obtain ⟨n, b, index, rowAt, atPc, origin⟩ :=
    functionExt_position old.entryRead old.lowered (offset := p - base) cell
  have ends := terminator_before_end (base := base) rowAt
  have startIn : ∀ t, BlockStart g base t → base ≤ t ∧ t < fend (g, base) := by
    rintro t ⟨b', blk, hb, rfl⟩
    have := terminator_before_end (base := base) hb
    rw [blockPc_add_base] at this ⊢
    unfold fend; dsimp only
    rw [blockPc_add_base]
    omega
  refine ⟨g, base, location, low, ?_, ?_⟩
  · unfold fend; dsimp only
    rcases origin with ⟨i, instrAt, -⟩ | ⟨last, -⟩
    · have := (List.getElem?_eq_some_iff.mp instrAt).1
      omega
    · omega
  rcases origin with ⟨i, instrAt, translated⟩ | ⟨last, translated⟩
  · have inside := (List.getElem?_eq_some_iff.mp instrAt).1
    have resumeIn : ∀ r, resumeAt g base old.entry.params.val b index = some r →
        BlockStart g base r.target := by
      intro r hr
      unfold resumeAt at hr
      split at hr
      · obtain ⟨b', blk, hb, hpc⟩ := resumeEdge_in_func hr
        exact ⟨b', blk, hb, hpc⟩
      · cases hr
    obtain ⟨locals, calls⟩ := instrExt_row (pc := p) resumeIn translated
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases locals t ht with rfl | start
      · unfold fend; dsimp only; omega
      · exact startIn t start
    · rw [← oldLink]; exact calls t ht
  · have pcEq : base + (p - base) = p := by omega
    rw [pcEq] at translated
    obtain ⟨locals, calls⟩ := termBlockExt_row translated
    refine ⟨fun t ht => startIn t (locals t ht), fun t ht => ?_⟩
    rw [← oldLink]; exact calls t ht

/-! ## Callee entries -/

open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal (captureCounts)

/-- A point a call may enter: the entry of a function of its module, or any point of a module
with no function of the program (an external export). -/
def EntryPoint (input : ssa.SsaProgram) (pt : Point) : Prop :=
  (∃ x ∈ moduleLayout input pt.modAtom, x.2 = pt.pc) ∨ moduleLayout input pt.modAtom = []

theorem findEntry_mem {l : List (ssa.SsaFunction × Nat)} {id : ssa.FuncId} {pc : Nat}
    (h : findEntry l id = some pc) : ∃ x ∈ l, x.2 = pc := by
  change l.findSome? (fun (f, base) => if f.id.val = id.val then some base else none) = some pc at h
  obtain ⟨⟨f, base⟩, mem, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx; exact ⟨_, mem, rfl⟩
  · cases hx

theorem calleeEntry_point {input : ssa.SsaProgram} {m t : Nat}
    (h : CalleeEntry (programLink input) m t) : EntryPoint input ⟨m, t⟩ := by
  obtain ⟨cid, g, found, rfl⟩ := h
  change (do
    let f ← input.functions.val[cid.val]?
    if f.id.val ≠ cid.val then none else
    let pc ← findEntry (moduleLayout input f.mod_atom.val) cid
    return (f, pc)) = some (g, t) at found
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨f, -, found⟩ := found
  split at found
  · cases found
  · obtain ⟨pc, hpc, found⟩ := Option.bind_eq_some_iff.mp found
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    exact .inl (findEntry_mem hpc)

theorem funs_point {input : ssa.SsaProgram} {m index : Nat} {e : LocalFunEntry}
    (h : (programLink input).funs m index = some e) : EntryPoint input ⟨m, e.pc⟩ := by
  change (do
    let f ← input.functions.val[index]?
    if f.id.val ≠ index ∨ f.mod_atom.val ≠ m then none else
    let n ← (captureCounts input).lookup index
    if n > f.param_types.val.length then none else
    match f.conv with
    | .UnboxedWorker => none
    | .Boxed => do
      let pc ← findEntry (moduleLayout input m) f.id
      return (⟨pc, ⟨f.param_types.val.length - n, n⟩⟩ : LocalFunEntry)) = some e at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, -, h⟩ := h
  split at h
  · cases h
  · obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain ⟨pc, hpc, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [Option.pure_def, Option.some.injEq] at h
        subst h
        exact .inl (findEntry_mem hpc)

/-- **The entries of a lowered program are entry points**, given that external exports name only
modules with no function of the program. -/
theorem entries_points {input : ssa.SsaProgram} {external : Exports} {source : FullSsa.Program}
    (before : programExt input external = some source)
    (externalOut : ∀ m n a pc, external m n a = .function pc → moduleLayout input m = []) :
    BeamcProofs.Refine.FrameTargets.Entries (EntryPoint input) source where
  exports := by
    intro m n a pc found
    have tables := BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables
      (member := BeamcProofs.Opt.Extracted.CoreToFullSsa.extMember) before
    rw [tables.2.2] at found
    dsimp only at found
    split at found
    · cases hf : findEntry (moduleLayout input m) _ with
      | none => rw [hf] at found; cases found
      | some q =>
        rw [hf] at found
        simp only [Option.map_some, Option.getD_some, Export.function.injEq] at found
        subst found
        exact .inl (findEntry_mem hf)
    · exact .inr (externalOut _ _ _ _ found)
  funs := by
    intro m index e found
    have tables := BeamcProofs.Opt.Extracted.CoreToFullSsa.programWith_tables
      (member := BeamcProofs.Opt.Extracted.CoreToFullSsa.extMember) before
    rw [tables.2.1] at found
    exact funs_point found

end BeamcProofs.RouteB.Checker.Placement
