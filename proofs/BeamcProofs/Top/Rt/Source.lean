import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow
import BeamcProofs.Top.Rt.Data
import BeamcProofs.Top.Rt.Safe

/-!
# The lift hop's witness: the source program

The reference front end's projection of `rt.beam` from the lift plan, evaluated in the kernel for any linkage with the
lifted program's atom table (`linkWith`; the builtin registry `b` enters only the exports, as in
`Top/F0/SourceWitness.lean`). It has the rows and exports `Safe.RtShape` asks.
-/

namespace BeamcProofs.Top.Rt.Source

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceProgram)
open BeamcProofs.Sim.BeamToSsa.LiftIndirect (closureNames)
open BeamcProofs.Top.Rt.Data (beamModule beamProgram core moduleContext plan)
open BeamcProofs.Top.Rt.Safe (RtShape)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The program's atom table with the builtin registry `b`. -/
def linkWith (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) :
    Frontend.Linkage where
  names := core.atom_table.val
  builtin := b
  dataAddr := d
  dataBase := e

theorem plan_module : plan.prog.modules.val[0]? = some beamModule := rfl

theorem plan_context : plan.ctx.mods.val[0]? = some moduleContext := rfl

theorem plan_length : plan.prog.modules.val.length = 1 := rfl

theorem no_closures : closureNames beamModule moduleContext = [] := rfl

section Projected

variable (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64)

/-! ## The module -/

/-- The reference front end's projection of the module. -/
def srcWith : SourceProgram :=
  match LiftGuard.projectSource (linkWith b d e) beamModule [] with
  | some src => src
  | none => .extended {code := fun _ => #[], exports := fun _ _ _ => .undefined} (fun _ => #[])

theorem projectSource_with : LiftGuard.projectSource (linkWith b d e) beamModule [] = some (srcWith b d e) := rfl

theorem srcWith_exports (m n a : Nat) :
    (srcWith b d e).tables.exports m n a =
      if b m n a then .builtin
      else if m = 31 then
        match (#[((35, 1), 40), ((35, 0), 34), ((32, 1), 3)] : Array ((Nat × Nat) × Nat)).findSome?
            (fun (key, pc) => if key = (n, a) then some pc else none) with
        | some pc => .function pc
        | none => .undefined
      else .undefined := rfl

theorem srcWith_shape : RtShape (srcWith b d e) where
  entry := by
    intro m n a pc h
    rw [srcWith_exports] at h
    split at h
    · cases h
    by_cases hm : m = 31
    · subst hm
      refine ⟨rfl, ?_⟩
      simp only [↓reduceIte] at h
      by_cases e1 : (35, 1) = (n, a)
      · simp [e1] at h; cases e1; simp_all
      by_cases e2 : (35, 0) = (n, a)
      · simp [e1, e2] at h; cases e2; simp_all
      by_cases e3 : (32, 1) = (n, a)
      · simp [e1, e2, e3] at h; cases e3; simp_all
      simp [e1, e2, e3] at h
      all_goals (split at h <;> cases h)
    · rw [ite_eq_right hm] at h
      cases h
  builtin := by
    intro k pc h
    rw [srcWith_exports] at h
    split at h
    · cases h
    rw [ite_eq_right (show (25 : Nat) ≠ 31 by decide)] at h
    cases h
  r3 := rfl
  r4 := rfl
  r5 := rfl
  r6 := rfl
  r7 := rfl
  r8 := rfl
  r9 := rfl
  r10 := rfl
  r11 := rfl
  r12 := rfl
  r13 := rfl
  r14 := rfl
  r15 := rfl
  r16 := rfl
  r17 := rfl
  r18 := rfl
  r19 := rfl
  r20 := rfl
  r21 := rfl
  r22 := rfl
  r23 := rfl
  r24 := rfl
  r25 := rfl
  r26 := rfl
  r27 := rfl
  r28 := rfl
  r29 := rfl
  r30 := rfl
  r34 := rfl
  r35 := rfl
  r36 := rfl
  r40 := rfl
  r41 := rfl
  r42 := rfl
  r43 := rfl

/-- The module has no literals. -/
theorem moduleLiterals_with : moduleLiterals (linkWith b d e) beamProgram.modules.val = fun _ => [] := by
  have modules : beamProgram.modules.val = [beamModule] := rfl
  have empty : Frontend.literalValues (linkWith b d e) beamModule.literals.val = ok [] := rfl
  rw [modules]
  funext i
  unfold moduleLiterals
  cases i with
  | zero =>
    rw [List.getElem?_cons_zero]
    simp only
    rw [dite_cond_eq_true (eq_true ⟨_, empty⟩)]
    have := Classical.choose_spec (⟨[], empty⟩ : ∃ v, Frontend.literalValues (linkWith b d e)
      beamModule.literals.val = ok v)
    exact Result.ok_injective (this.symm.trans empty)
  | succ n => rw [List.getElem?_cons_succ, List.getElem?_nil]

/-! ## The program -/

def projectedWith : Option (SourceProgram × LiftSourceNames.ModuleNames) :=
  LiftSourceNames.projectModules (linkWith b d e) plan (fun _ => [])

def rawWith : SourceProgram :=
  match projectedWith b d e with
  | some (raw, _) => raw
  | none => .extended {code := fun _ => #[], exports := fun _ _ _ => .undefined} (fun _ => #[])

def namesWith : LiftSourceNames.ModuleNames :=
  match projectedWith b d e with
  | some (_, names) => names
  | none => fun _ => []

theorem projectedWith_some : projectedWith b d e = some (rawWith b d e, namesWith b d e) := rfl

/-- The front end's projection is `rawWith`. -/
theorem projects : LiftSourceNames.projectModules (linkWith b d e) plan
    (moduleLiterals (linkWith b d e) beamProgram.modules.val) = some (rawWith b d e, namesWith b d e) := by
  rw [moduleLiterals_with]
  exact projectedWith_some b d e

theorem named_with : Frontend.atomId (linkWith b d e) beamModule 0 = some moduleContext.mod_atom.val := rfl

theorem prepared_with : LiftSourceNames.preparedModule (linkWith b d e) plan (fun _ => []) 0 =
    some (moduleContext.mod_atom.val, srcWith b d e, closureNames beamModule moduleContext) :=
  LiftSourceNames.prepared_module_at plan_module plan_context (named_with b d e) (projectSource_with b d e)
    (by rw [no_closures]; exact List.nodup_nil) (by rw [no_closures]; exact List.nodup_nil)

theorem module_exports (f a : Nat) : (rawWith b d e).tables.exports 31 f a =
    if LiftSourceNames.bifShadowed (linkWith b d e) 31 f a then
      (if (linkWith b d e).builtin 31 f a then .builtin else .undefined)
    else (srcWith b d e).tables.exports 31 f a :=
  (LiftSourceNames.project_module_at (projectedWith_some b d e) plan_module plan_context (named_with b d e)
    (projectSource_with b d e) (by rw [no_closures]; exact List.nodup_nil)
    (by rw [no_closures]; exact List.nodup_nil)).2.1 f a

/-- **The linked source has the rows and exports of `RtShape`.** -/
theorem rawWith_shape : RtShape (rawWith b d e) := by
  have fetch : ∀ pc, (rawWith b d e).fetch ⟨31, pc⟩ = ((srcWith b d e).fetch ⟨31, pc⟩).map
      (LiftSourceNames.resolveRecords (LiftSourceNames.programRecords (linkWith b d e) plan (fun _ => []))) :=
    (LiftSourceNames.project_module_at (projectedWith_some b d e) plan_module plan_context (named_with b d e)
      (projectSource_with b d e) (by rw [no_closures]; exact List.nodup_nil)
      (by rw [no_closures]; exact List.nodup_nil)).2.2.2
  have external : ∀ {m : Nat}, m ≠ 31 → ∀ n a,
      (rawWith b d e).tables.exports m n a = if b m n a then .builtin else .undefined := by
    intro m other n a
    refine LiftSourceNames.project_external_export (projectedWith_some b d e) ?_
    intro i inside source table same
    rw [plan_length] at inside
    obtain rfl : i = 0 := by omega
    rw [prepared_with] at same
    exact other (congrArg Prod.fst (Option.some.inj same)).symm
  have sw := srcWith_shape b d e
  exact {
    entry := by
      intro m n a pc h
      by_cases hm : m = 31
      · subst hm
        rw [module_exports] at h
        split at h
        · split at h <;> cases h
        · exact sw.entry _ _ _ _ h
      · rw [external hm] at h
        split at h <;> cases h
    builtin := by
      intro k pc h
      rw [external (by decide)] at h
      split at h <;> cases h
    r3 := by rw [fetch, sw.r3]; rfl
    r4 := by rw [fetch, sw.r4]; rfl
    r5 := by rw [fetch, sw.r5]; rfl
    r6 := by rw [fetch, sw.r6]; rfl
    r7 := by rw [fetch, sw.r7]; rfl
    r8 := by rw [fetch, sw.r8]; rfl
    r9 := by rw [fetch, sw.r9]; rfl
    r10 := by rw [fetch, sw.r10]; rfl
    r11 := by rw [fetch, sw.r11]; rfl
    r12 := by rw [fetch, sw.r12]; rfl
    r13 := by rw [fetch, sw.r13]; rfl
    r14 := by rw [fetch, sw.r14]; rfl
    r15 := by rw [fetch, sw.r15]; rfl
    r16 := by rw [fetch, sw.r16]; rfl
    r17 := by rw [fetch, sw.r17]; rfl
    r18 := by rw [fetch, sw.r18]; rfl
    r19 := by rw [fetch, sw.r19]; rfl
    r20 := by rw [fetch, sw.r20]; rfl
    r21 := by rw [fetch, sw.r21]; rfl
    r22 := by rw [fetch, sw.r22]; rfl
    r23 := by rw [fetch, sw.r23]; rfl
    r24 := by rw [fetch, sw.r24]; rfl
    r25 := by rw [fetch, sw.r25]; rfl
    r26 := by rw [fetch, sw.r26]; rfl
    r27 := by rw [fetch, sw.r27]; rfl
    r28 := by rw [fetch, sw.r28]; rfl
    r29 := by rw [fetch, sw.r29]; rfl
    r30 := by rw [fetch, sw.r30]; rfl
    r34 := by rw [fetch, sw.r34]; rfl
    r35 := by rw [fetch, sw.r35]; rfl
    r36 := by rw [fetch, sw.r36]; rfl
    r40 := by rw [fetch, sw.r40]; rfl
    r41 := by rw [fetch, sw.r41]; rfl
    r42 := by rw [fetch, sw.r42]; rfl
    r43 := by rw [fetch, sw.r43]; rfl }

/-- **The canonical source has the shape.** -/
theorem canonical_shape : RtShape (LiftSourceNames.canonicalModules (namesWith b d e) (rawWith b d e)) :=
  (rawWith_shape b d e).canonical _

/-- `f/1` is the function at instruction 3, when no builtin has its name. -/
theorem entry_f (own : b 31 32 1 = false) :
    (LiftSourceNames.canonicalModules (namesWith b d e) (rawWith b d e)).tables.exports 31 32 1 = .function 3 := by
  have n31 : (linkWith b d e).names[31]? = some "rt" := rfl
  have n32 : (linkWith b d e).names[32]? = some "f" := rfl
  have open_ := LiftSourceShadow.bifShadowed_false (a := 1) n31 n32 (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [LiftSourceNames.canonical_exports, module_exports, open_, srcWith_exports, own]
  rfl

end Projected

end BeamcProofs.Top.Rt.Source
