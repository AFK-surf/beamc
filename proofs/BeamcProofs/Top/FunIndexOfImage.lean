import BeamcProofs.Top.OrchLocalFuns

/-!
# MAKE-FUN-LINK on the image: every `MakeFun` target has its FunT index in the object

`FUNINDEX-OF-IMAGE` binds `Prog.funIndexAt g` to `Image.funIndexOf g` (`ProgOfImage.funIndexAt`):
the `new_index` of the linked local fun row at `g`'s x-entry. `RowSem.makeFun` steps only when that
is `some`; beamrt's `program::local_fun` finds the row (`intern_fun_entry` never takes its fallback
index 0 / uniq 0) exactly then. This file shows it is `some` for every closure the Mach program
builds (`MachClosure`): `closure_rows::check_local_funs` (fail closed, in `finish_checked`) gave
every `MakeFun g free` its row `(xentry g, free)` (`finish_checked_linked_rows`, IMAGE-FUNS), and
`Image.ofProgram` reads the same rows with their indices (`localFunIndexedRows`).
-/

namespace BeamcProofs.Top.Orch.LocalFuns

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcProofs.Top

/-- A row `find?` finds by its first component is found, with its partner, in the rows zipped with
a list at least as long. -/
theorem find?_zip_fst {α β : Type} {p : α → Bool} :
    ∀ (rows : List α) (idx : List β) {r : α}, rows.length ≤ idx.length →
      rows.find? p = some r → ∃ k, (rows.zip idx).find? (fun e => p e.1) = some (r, k)
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, hl, _ => by simp at hl
  | a :: xs, b :: ys, r, hl, h => by
    simp only [List.find?_cons] at h
    simp only [List.zip_cons_cons, List.find?_cons]
    cases hp : p a with
    | true =>
      rw [hp] at h
      obtain rfl := Option.some.inj h
      exact ⟨b, rfl⟩
    | false =>
      rw [hp] at h
      exact find?_zip_fst xs ys (by simpa using hl) h

/-- **MAKE-FUN-LINK, machine side**: on the image `finish_checked` returns, every function the
Mach program builds a closure of (`MachClosure`) has its FunT index (`Image.funIndexOf`), so
`RowSem.makeFun` and beamrt's `program::local_fun` find its row. -/
theorem funIndexOf_of_closure {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    {mod fid n : Nat} (hmc : MachClosure m target mod fid n) :
    ∃ i, (Image.ofProgram img).funIndexOf fid = some i := by
  obtain ⟨tail, first, rows, hL, hto, -, -⟩ := finish_checked_linked_rows ends e0 e1 m target c img h
  have ht := hto mod fid n hmc
  unfold tailFuns at ht
  cases hf : img.funcs.val[fid]? with
  | none => rw [hf] at ht; cases ht
  | some cf =>
    rw [hf] at ht
    simp only at ht
    split at ht
    · cases ht
    cases hr : (rowsOf tail.val first.val rows.val).find? (fun r => r.1 == cf.xentry.val) with
    | none => rw [hr] at ht; cases ht
    | some r =>
      have hlen : (rowsOf tail.val first.val rows.val).length ≤
          (rowIndicesOf tail.val first.val rows.val).length := by
        simp [rowsOf, rowIndicesOf]
      obtain ⟨k, hk⟩ := find?_zip_fst _ _ hlen hr
      refine ⟨k, ?_⟩
      have hk' : ((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)).find?
          (fun e : (Nat × Nat × Nat) × Nat => e.1.1 == cf.xentry.val) = some (r, k) := hk
      unfold Image.funIndexOf
      have hfuncs : (Image.ofProgram img).funcs[fid]? =
          some (cf.xentry.val, cf.mod_atom.val, cf.arity.val) := by
        simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hf]
      have hloc : (Image.ofProgram img).localFuns =
          (rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val) := by
        simp [Image.ofProgram, hL]
      rw [hfuncs, hloc]
      show (((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)).find?
          (fun e : (Nat × Nat × Nat) × Nat => e.1.1 == cf.xentry.val) >>= fun row => pure row.2) = some k
      rw [hk']
      rfl

/-- **The linked rows' x-entries are distinct** (FUNINDEX-OF-IMAGE uniqueness, Fable on #1831): when
the rows' x-entries strictly increase (`check_local_funs` / `check_linked_indices`, `RowLinked`),
no two rows share an x-entry. So the row `Image.funIndexOf` finds by x-entry (`List.find?`) is the
one row with that x-entry: the row beamrt's `program::local_fun` binary-searches by
`(x-entry, num_free)` (the rows are sorted by x-entry, and the free count is that row's). -/
theorem rowsOf_xentries_nodup (t : List Std.U8) (first rows : Nat)
    (mono : ∀ r < rows, ∀ r' < r, rdv t (first + 28 * r') < rdv t (first + 28 * r)) :
    ((rowsOf t first rows).map (·.1)).Nodup := by
  unfold rowsOf
  rw [List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb e
  simp only [List.mem_range] at ha hb
  simp only [Function.comp] at e
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := mono b hb a h; omega
  · exact h
  · have := mono a ha b h; omega

/-- **Uniqueness on the image** `finish_checked` returns, once `check_linked_indices` accepted it
(`LinkedRowsChecked`): the linked local fun rows' x-entries are distinct. -/
theorem linked_rows_xentries_nodup {E : Type} (ends : BeamcCore.Orch.PipelineEnds E) (e0 e1 : E)
    (m : mach.PhysMachProgram) (target : Target) (c : Bool)
    (img : BeamcCore.Verify.encode.CompiledProgram)
    (h : BeamcCore.Orch.finish_checked ends e0 m target c = ok (.Ok img, e1))
    {fi ff : Slice Std.U32}
    (linked : BeamcCore.Orch.closure_rows.check_linked_indices img fi ff = ok true) :
    ∃ rows : List ((Nat × Nat × Nat) × Nat), localFunIndexedRows img = some rows ∧
      (rows.map (·.1.1)).Nodup := by
  obtain ⟨tail, first, rows, hL, -, -, hlink⟩ := finish_checked_linked_rows ends e0 e1 m target c img h
  refine ⟨_, hL, ?_⟩
  have hn := rowsOf_xentries_nodup tail.val first.val rows.val
    (fun r hr => (hlink fi ff linked r hr).1)
  have hlen : (rowsOf tail.val first.val rows.val).length ≤
      (rowIndicesOf tail.val first.val rows.val).length := by
    simp [rowsOf, rowIndicesOf]
  have hz : ((rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val)).map
      (·.1.1) = (rowsOf tail.val first.val rows.val).map (·.1) := by
    rw [show (fun x : (Nat × Nat × Nat) × Nat => x.1.1) = (fun x : Nat × Nat × Nat => x.1) ∘ Prod.fst
      from rfl, ← List.map_map, List.map_fst_zip hlen]
  rw [hz]
  exact hn

end BeamcProofs.Top.Orch.LocalFuns
