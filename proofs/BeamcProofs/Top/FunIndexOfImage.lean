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
  | a :: as, b :: bs, r, hl, h => by
    simp only [List.find?_cons] at h
    simp only [List.zip_cons_cons, List.find?_cons]
    cases hp : p a with
    | true =>
      rw [hp] at h
      obtain rfl := Option.some.inj h
      exact ⟨b, rfl⟩
    | false =>
      rw [hp] at h
      exact find?_zip_fst as bs (by simpa using hl) h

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
      unfold Image.funIndexOf
      have hfuncs : (Image.ofProgram img).funcs[fid]? =
          some (cf.xentry.val, cf.mod_atom.val, cf.arity.val) := by
        simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hf]
      have hloc : (Image.ofProgram img).localFuns =
          (rowsOf tail.val first.val rows.val).zip (rowIndicesOf tail.val first.val rows.val) := by
        simp [Image.ofProgram, hL]
      rw [hfuncs, hloc]
      simp only [Option.bind_eq_bind, Option.some_bind]
      rw [show (fun (e : (Nat × Nat × Nat) × Nat) => e.1.1 == (cf.xentry.val, cf.mod_atom.val, cf.arity.val).1) =
        (fun e => (fun r : Nat × Nat × Nat => r.1 == cf.xentry.val) e.1) from rfl, hk]
      rfl

end BeamcProofs.Top.Orch.LocalFuns
