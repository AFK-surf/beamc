/-
F0 row 4 (`sourceProjects`, DECODE-PROJ on the F0 sample): the source program `SourceProgramOf`
builds for the F0 run, from the lift plan of the run.

The plan is `RunData.planF0`, the value of the extracted `lift_prepare` on `stF0.beam` (P3's
export, recomputed and compared by `f0-rundata.sh --check`). That `lift_prepare stF0.beam` returns
it is the `F0-RUN-TRACE` field `RunTrace.prepared` (`Top/F0/RunTrace.lean`, `trace.prepared` at the wiring); nothing here
evaluates the extracted loop (the kernel cannot: `Aeneas.Std.loop` is a `partial_fixpoint`, and
`by rfl` fails even on a zero-iteration loop). On that data the reference front end's linking
`projectModules` is evaluated in the kernel (`rfl`), for any linkage with the run's atom table
(`linkTable`) and any builtin registry `b` (`linkWith b d e`: the registry only enters the `exports`
fallback), and the shape facts the F0 `liftHop` instance needs are decided on the result, given
`linkBuiltins` (`b` makes the two calls below builtins):
* `F0Shape (canonicalModules names raw) 31 25 34` (`Top/F0SafeWitness.lean`);
* the three exports of module 31 (`f0`): `f/0` at pc 3, `module_info/0` at 9, `module_info/1`
  at 15 (function atoms 32 / 33 / 33);
* `erlang:get_module_info/1,2` (atoms 25 / 34) resolve to `.builtin`.
-/
import BeamcProofs.Top.F0SafeWitness
import BeamcProofs.Top.F0.SourceFacts
import BeamcProofs.Top.Fragment
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Top.F0.SourceWitness

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceProgram)
open BeamcProofs.Top.F0Safe (F0Shape)
open BeamcProofs.Sim.BeamToSsa.LiftIndirect (closureNames)
open BeamcCore.Opt

/-- The run's linkage. -/
abbrev f0Link : Frontend.Linkage := F0.RunData.f0Link

/-! ### The one module of the plan -/

/-- The module context the plan gives `f0`. -/
def f0Ctx : ssa.program.ModCtx := F0.RunData.planF0.ctx.mods.val[0]'(by decide)

set_option maxRecDepth 8192 in
theorem plan_module : F0.RunData.planF0.prog.modules.val[0]? = some F0Safe.f0Module := rfl

theorem plan_context : F0.RunData.planF0.ctx.mods.val[0]? = some f0Ctx := rfl

theorem plan_length : F0.RunData.planF0.prog.modules.val.length = 1 := rfl

theorem f0Ctx_atom : f0Ctx.mod_atom.val = 31 := rfl

theorem f0_closureNames : closureNames F0Safe.f0Module f0Ctx = [] := rfl

/-! ### Any builtin registry over the run's atom table

The theorems below do not depend on `model.link = f0Link` (`linkF0`): they hold for any linkage
with the run's atom table (`linkTable`, `model.link.names = stF0.core.atom_table.val`) whose
registry makes the two builtins the F0 sample calls builtins (`linkBuiltins`). The top theorem
still takes `linkF0`; weakening it is the restatement PR's step (P2). The registry `builtin` enters the projection only in the
`exports` fallback (an atom no module defines), so everything above holds with `f0Link.builtin`
replaced by any `b`; the facts are re-derived here for a free `b`, by the same evaluation. -/

/-- The run's atom table with the builtin registry `b`. -/
def linkWith (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) : Frontend.Linkage where
  names := F0.RunData.stF0.core.atom_table.val
  builtin := b
  dataAddr := d
  dataBase := e

/-- A linkage with the run's atom table is `linkWith` of its registry. -/
theorem linkWith_of {link : Frontend.Linkage}
    (linkTable : link.names = F0.RunData.stF0.core.atom_table.val) :
    link = linkWith link.builtin link.dataAddr link.dataBase := by
  cases link
  cases linkTable
  rfl

/-- The reference front end's projection of the module under `linkWith b d e`. -/
def srcWith (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) : SourceProgram :=
  match LiftGuard.projectSource (linkWith b d e) F0Safe.f0Module [] with
  | some src => src
  | none => .extended {code := fun _ => #[], exports := fun _ _ _ => .undefined} (fun _ => #[])

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem projectSource_with (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) :
    LiftGuard.projectSource (linkWith b d e) F0Safe.f0Module [] = some (srcWith b d e) := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem srcWith_exports (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) (m n a : Nat) :
    (srcWith b d e).tables.exports m n a =
      if b m n a then .builtin
      else if m = 31 then
        match (#[((33, 1), 15), ((33, 0), 9), ((32, 0), 3)] : Array ((Nat × Nat) × Nat)).findSome?
            (fun (key, pc) => if key = (n, a) then some pc else none) with
        | some pc => .function pc
        | none => .undefined
      else .undefined := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem srcWith_exportsAgree (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) (n a pc : Nat)
    (h : (srcWith b d e).tables.exports 31 n a = .function pc) :
    (pc = 3 ∧ n = 32) ∨ (pc = 9 ∧ n = 33) ∨ (pc = 15 ∧ n = 33) := by
  rw [srcWith_exports] at h
  split at h
  · cases h
  simp only [↓reduceIte] at h
  by_cases e1 : (33, 1) = (n, a)
  · simp [e1] at h; cases e1; simp_all
  by_cases e2 : (33, 0) = (n, a)
  · simp [e1, e2] at h; cases e2; simp_all
  by_cases e3 : (32, 0) = (n, a)
  · simp [e1, e2, e3] at h; cases e3; simp_all
  simp [e1, e2, e3] at h
  all_goals (split at h <;> cases h)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem srcWith_shape (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) : F0Shape (srcWith b d e) 31 25 34 where
  entry := by
    intro m n a pc h
    rw [srcWith_exports] at h
    split at h
    · cases h
    by_cases hm : m = 31
    · subst hm
      refine ⟨rfl, ?_⟩
      simp only [↓reduceIte] at h
      by_cases e1 : (33, 1) = (n, a)
      · simp [e1] at h; cases e1; simp_all
      by_cases e2 : (33, 0) = (n, a)
      · simp [e1, e2] at h; cases e2; simp_all
      by_cases e3 : (32, 0) = (n, a)
      · simp [e1, e2, e3] at h; cases e3; simp_all
      simp [e1, e2, e3] at h
      all_goals (split at h <;> cases h)
    · rw [if_neg hm] at h
      cases h
  builtin := by
    intro k pc h
    rw [srcWith_exports] at h
    split at h
    · cases h
    rw [if_neg (show (25 : Nat) ≠ 31 by decide)] at h
    cases h
  r3 := rfl
  r4 := rfl
  r5 := rfl
  r9 := rfl
  r10 := rfl
  r11 := rfl
  r15 := rfl
  r16 := rfl
  r17 := rfl
  r18 := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The three exports of `f0` are there, under a registry that registers none of them as a
builtin (`own`: builtins come first). -/
theorem srcWith_entries (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64)
    (own : b 31 32 0 = false ∧ b 31 33 0 = false ∧ b 31 33 1 = false) :
    (srcWith b d e).tables.exports 31 32 0 = .function 3 ∧ (srcWith b d e).tables.exports 31 33 0 = .function 9 ∧
      (srcWith b d e).tables.exports 31 33 1 = .function 15 := by
  obtain ⟨o1, o2, o3⟩ := own
  refine ⟨?_, ?_, ?_⟩ <;> rw [srcWith_exports] <;> simp only [o1, o2, o3] <;> rfl

/-- The F0 module has no literals under any registry. -/
theorem moduleLiterals_with (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) :
    moduleLiterals (linkWith b d e) F0.RunData.stF0.beam.modules.val = fun _ => [] := by
  funext i
  unfold moduleLiterals
  cases i with
  | zero =>
    have empty : Frontend.literalValues (linkWith b d e)
        (F0.RunData.stF0.beam.modules.val[0]'(by decide)).literals.val = ok [] := rfl
    have some0 : F0.RunData.stF0.beam.modules.val[0]? =
        some (F0.RunData.stF0.beam.modules.val[0]'(by decide)) := rfl
    rw [some0]
    simp only
    rw [dite_cond_eq_true (eq_true ⟨_, empty⟩)]
    have := Classical.choose_spec (⟨[], empty⟩ : ∃ v, Frontend.literalValues (linkWith b d e)
      (F0.RunData.stF0.beam.modules.val[0]'(by decide)).literals.val = ok v)
    exact (Result.ok_injective (this.symm.trans empty))
  | succ n =>
    have none1 : F0.RunData.stF0.beam.modules.val[n + 1]? = none := by
      simp [F0.RunData.stF0]
    rw [none1]

/-- The linked source of the F0 plan under `linkWith b d e`, evaluated. -/
def projectedWith (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) : Option (SourceProgram × LiftSourceNames.ModuleNames) :=
  LiftSourceNames.projectModules (linkWith b d e) F0.RunData.planF0 (fun _ => [])

def rawWith (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) : SourceProgram :=
  match projectedWith b d e with
  | some (raw, _) => raw
  | none => .extended {code := fun _ => #[], exports := fun _ _ _ => .undefined} (fun _ => #[])

def namesWith (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) : LiftSourceNames.ModuleNames :=
  match projectedWith b d e with
  | some (_, names) => names
  | none => fun _ => []

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem projectedWith_some (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) :
    projectedWith b d e = some (rawWith b d e, namesWith b d e) := rfl

set_option maxRecDepth 8192 in
theorem named_with (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) :
    Frontend.atomId (linkWith b d e) F0Safe.f0Module 0 = some f0Ctx.mod_atom.val := rfl

theorem prepared_with (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) :
    LiftSourceNames.preparedModule (linkWith b d e) F0.RunData.planF0 (fun _ => []) 0 =
      some (f0Ctx.mod_atom.val, srcWith b d e, closureNames F0Safe.f0Module f0Ctx) :=
  LiftSourceNames.prepared_module_at plan_module plan_context (named_with b d e) (projectSource_with b d e)
    (by rw [f0_closureNames]; exact List.nodup_nil) (by rw [f0_closureNames]; exact List.nodup_nil)

/-- Under `linkWith b d e`, every projection of the run's plan has the F0 source facts, given that
`b` makes `erlang:get_module_info/1,2` builtins. -/
theorem facts_with (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64) (b1 : b 25 34 1 = true) (b2 : b 25 34 2 = true)
    {raw : SourceProgram} {names : LiftSourceNames.ModuleNames}
    (proj : LiftSourceNames.projectModules (linkWith b d e) F0.RunData.planF0 (fun _ => []) =
      some (raw, names)) :
    SourceFacts.F0SourceFacts (LiftSourceNames.canonicalModules names raw) := by
  obtain ⟨_, ex, _, fetch⟩ := LiftSourceNames.project_module_at proj plan_module
    plan_context (named_with b d e) (projectSource_with b d e)
    (by rw [f0_closureNames]; exact List.nodup_nil) (by rw [f0_closureNames]; exact List.nodup_nil)
  have ex : ∀ f a, raw.tables.exports 31 f a =
      if LiftSourceNames.bifShadowed (linkWith b d e) 31 f a then
        (if (linkWith b d e).builtin 31 f a then .builtin else .undefined)
      else (srcWith b d e).tables.exports 31 f a := ex
  have exF : ∀ n a pc, raw.tables.exports 31 n a = .function pc →
      (srcWith b d e).tables.exports 31 n a = .function pc := fun n a pc h => by
    rw [ex n a] at h
    split at h
    · split at h <;> cases h
    · exact h
  have fetch : ∀ pc, raw.fetch ⟨31, pc⟩ = ((srcWith b d e).fetch ⟨31, pc⟩).map
      (LiftSourceNames.resolveRecords
        (LiftSourceNames.programRecords (linkWith b d e) F0.RunData.planF0 (fun _ => []))) := fetch
  have external : ∀ {m : Nat}, m ≠ 31 → ∀ n a,
      raw.tables.exports m n a = if b m n a then .builtin else .undefined := by
    intro m other n a
    refine LiftSourceNames.project_external_export proj ?_
    intro i inside source table same
    rw [plan_length] at inside
    obtain rfl : i = 0 := by omega
    rw [prepared_with] at same
    exact other (congrArg Prod.fst (Option.some.inj same)).symm
  have sw := srcWith_shape b d e
  have shape : F0Shape raw 31 25 34 := {
    entry := by
      intro m n a pc h
      by_cases hm : m = 31
      · subst hm
        exact sw.entry _ _ _ _ (exF _ _ _ h)
      · rw [external hm] at h
        split at h <;> cases h
    builtin := by
      intro k pc h
      rw [external (by decide)] at h
      split at h <;> cases h
    r3 := by rw [fetch, sw.r3]; rfl
    r4 := by rw [fetch, sw.r4]; rfl
    r5 := by rw [fetch, sw.r5]; rfl
    r9 := by rw [fetch, sw.r9]; rfl
    r10 := by rw [fetch, sw.r10]; rfl
    r11 := by rw [fetch, sw.r11]; rfl
    r15 := by rw [fetch, sw.r15]; rfl
    r16 := by rw [fetch, sw.r16]; rfl
    r17 := by rw [fetch, sw.r17]; rfl
    r18 := by rw [fetch, sw.r18]; rfl }
  refine ⟨shape.canonical names, ?_, ?_, ?_⟩
  · intro n a pc h
    rw [LiftSourceNames.canonical_exports] at h
    exact srcWith_exportsAgree b d e n a pc (exF _ _ _ h)
  · rw [LiftSourceNames.canonical_exports, external (by decide), b1]; rfl
  · rw [LiftSourceNames.canonical_exports, external (by decide), b2]; rfl

/-- Under `linkWith b d e`, the projection of the run's plan is `rawWith b d e`, and module `f0` of it has
its three exports. -/
theorem entries_with (b : Nat → Nat → Nat → Bool) (d : String → Option (BitVec 64)) (e : Nat → BitVec 64)
    (own : b 31 32 0 = false ∧ b 31 33 0 = false ∧ b 31 33 1 = false) {raw : SourceProgram}
    {names : LiftSourceNames.ModuleNames}
    (proj : LiftSourceNames.projectModules (linkWith b d e) F0.RunData.planF0 (fun _ => []) =
      some (raw, names)) :
    raw = rawWith b d e ∧ names = namesWith b d e ∧
      (LiftSourceNames.canonicalModules names raw).tables.exports 31 32 0 = .function 3 ∧
      (LiftSourceNames.canonicalModules names raw).tables.exports 31 33 0 = .function 9 ∧
      (LiftSourceNames.canonicalModules names raw).tables.exports 31 33 1 = .function 15 := by
  have same : some (raw, names) = some (rawWith b d e, namesWith b d e) :=
    proj.symm.trans (projectedWith_some b d e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  obtain ⟨_, ex, _, _⟩ := LiftSourceNames.project_module_at (projectedWith_some b d e) plan_module
    plan_context (named_with b d e) (projectSource_with b d e)
    (by rw [f0_closureNames]; exact List.nodup_nil) (by rw [f0_closureNames]; exact List.nodup_nil)
  have ex : ∀ f a, (rawWith b d e).tables.exports 31 f a =
      if LiftSourceNames.bifShadowed (linkWith b d e) 31 f a then
        (if (linkWith b d e).builtin 31 f a then .builtin else .undefined)
      else (srcWith b d e).tables.exports 31 f a := ex
  obtain ⟨e1, e2, e3⟩ := srcWith_entries b d e own
  have names : ∀ i : Nat, (linkWith b d e).names[i]? = F0.RunData.stF0.core.atom_table.val[i]? := fun _ => rfl
  have n31 : (linkWith b d e).names[31]? = some "f0" := by rw [names]; decide
  have n32 : (linkWith b d e).names[32]? = some "f" := by rw [names]; decide
  have n33 : (linkWith b d e).names[33]? = some "module_info" := by rw [names]; decide
  have s1 := LiftSourceShadow.bifShadowed_false (a := 0) n31 n32 (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  have s2 := LiftSourceShadow.bifShadowed_false (a := 0) n31 n33 (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  have s3 := LiftSourceShadow.bifShadowed_false (a := 1) n31 n33 (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> rw [LiftSourceNames.canonical_exports, ex]
  · rw [s1]; simpa using e1
  · rw [s2]; simpa using e2
  · rw [s3]; simpa using e3

/-! ### F0 row 4 -/

/-- The plan of the field `prepared` is `planF0`, and the F0 module has no literals. -/
private theorem run_plan {link : Frontend.Linkage}
    (linkTable : link.names = F0.RunData.stF0.core.atom_table.val)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam =
      ok (.Ok F0.RunData.planF0))
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    (prep : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam = ok (.Ok plan)) :
    plan = F0.RunData.planF0 ∧ moduleLiterals link F0.RunData.stF0.beam.modules.val = fun _ => [] := by
  rw [prepared] at prep
  have := Result.ok_injective prep
  cases this
  refine ⟨rfl, ?_⟩
  rw [linkWith_of linkTable]
  exact moduleLiterals_with _ _ _

/-- **F0 row 4.** For a linkage with the run's atom table (`linkTable`) whose registry makes
`erlang:get_module_info/1,2` builtins (`linkBuiltins`) and none of `f0`'s three exports
(`linkOwn`: a builtin comes before a module's export), under the `F0-RUN-TRACE` field `prepared`:
the run's plan projects to `rawWith link.builtin link.dataAddr link.dataBase` (`namesWith`), which has the F0 source facts
(`F0Shape … 31 25 34`, module `f0` exports only `f/0` at 3, `module_info/0` at 9,
`module_info/1` at 15, the builtins) and those three exports. -/
theorem f0_source {link : Frontend.Linkage}
    (linkTable : link.names = F0.RunData.stF0.core.atom_table.val)
    (linkBuiltins : link.builtin 25 34 1 = true ∧ link.builtin 25 34 2 = true)
    (linkOwn : link.builtin 31 32 0 = false ∧ link.builtin 31 33 0 = false ∧
      link.builtin 31 33 1 = false)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam =
      ok (.Ok F0.RunData.planF0)) :
    ∀ plan raw names,
      BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam = ok (.Ok plan) →
      LiftSourceNames.projectModules link plan
          (moduleLiterals link F0.RunData.stF0.beam.modules.val) = some (raw, names) →
      raw = rawWith link.builtin link.dataAddr link.dataBase ∧ names = namesWith link.builtin link.dataAddr link.dataBase ∧
        SourceFacts.F0SourceFacts (LiftSourceNames.canonicalModules names raw) ∧
        (LiftSourceNames.canonicalModules names raw).tables.exports 31 32 0 = .function 3 ∧
        (LiftSourceNames.canonicalModules names raw).tables.exports 31 33 0 = .function 9 ∧
        (LiftSourceNames.canonicalModules names raw).tables.exports 31 33 1 = .function 15 := by
  intro plan raw names prep proj
  obtain ⟨rfl, lits⟩ := run_plan linkTable prepared prep
  rw [lits, linkWith_of linkTable] at proj
  obtain ⟨r, n, e⟩ := entries_with link.builtin link.dataAddr link.dataBase linkOwn proj
  exact ⟨r, n, facts_with link.builtin link.dataAddr link.dataBase linkBuiltins.1 linkBuiltins.2 proj, e⟩

/-- `SourceProgramOf` on the F0 run, for a linkage with the run's atom table, under `prepared`. -/
theorem f0_sourceProgramOf {link : Frontend.Linkage}
    (linkTable : link.names = F0.RunData.stF0.core.atom_table.val)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam =
      ok (.Ok F0.RunData.planF0)) :
    SourceProgramOf link F0.RunData.stF0.beam
      (LiftSourceNames.canonicalModules (namesWith link.builtin link.dataAddr link.dataBase) (rawWith link.builtin link.dataAddr link.dataBase)) := by
  refine ⟨F0.RunData.planF0, rawWith link.builtin link.dataAddr link.dataBase, namesWith link.builtin link.dataAddr link.dataBase, prepared, ?_, rfl⟩
  rw [(run_plan linkTable prepared prepared).2, linkWith_of linkTable]
  exact projectedWith_some _ _ _

/-! ### The fields of `f0_end_to_end` (R15) -/

/-- **The `sourceProjects` field of `f0_end_to_end`, in its type** (R15), for any `link` with the
run's atom table (`linkTable`) and the field `prepared`. The field's `InFragment` hypothesis is not
needed on F0. `f0_end_to_end` passes `f0_sourceProjects (linkF0 ▸ rfl) trace.prepared`. -/
theorem f0_sourceProjects {link : Frontend.Linkage}
    (linkTable : link.names = F0.RunData.stF0.core.atom_table.val)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam =
      ok (.Ok F0.RunData.planF0)) :
    ∀ plan, BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam = ok (.Ok plan) →
      (∀ i m, F0.RunData.stF0.beam.modules.val[i]? = some m →
        Fragment.InFragment link m (moduleLiterals link F0.RunData.stF0.beam.modules.val i)) →
      ∃ raw names, LiftSourceNames.projectModules link plan
        (moduleLiterals link F0.RunData.stF0.beam.modules.val) = some (raw, names) := by
  intro plan prep _
  obtain ⟨rfl, lits⟩ := run_plan linkTable prepared prep
  rw [lits, linkWith_of linkTable]
  exact ⟨_, _, projectedWith_some _ _ _⟩

/-- **The `F0RunSource` premise of `f0_end_to_end`, in its type** (R15), for any `link` with the
run's atom table (`linkTable`) whose registry makes `erlang:get_module_info/1,2` builtins
(`linkBuiltins`), under the field `prepared`. Wiring: `f0_runSourceOf linkTable linkBuiltins trace.prepared`. -/
theorem f0_runSourceOf {link : Frontend.Linkage}
    (linkTable : link.names = F0.RunData.stF0.core.atom_table.val)
    (linkBuiltins : link.builtin 25 34 1 = true ∧ link.builtin 25 34 2 = true)
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam =
      ok (.Ok F0.RunData.planF0)) :
    SourceFacts.F0RunSource link := by
  intro plan raw names prep proj
  obtain ⟨rfl, lits⟩ := run_plan linkTable prepared prep
  rw [lits, linkWith_of linkTable] at proj
  exact facts_with link.builtin link.dataAddr link.dataBase linkBuiltins.1 linkBuiltins.2 proj

/-- `F0RunSource` for the run's own linkage `f0Link`. -/
theorem f0_runSource
    (prepared : BeamcCore.Lift.ssa.program.lift_prepare F0.RunData.stF0.beam =
      ok (.Ok F0.RunData.planF0)) :
    SourceFacts.F0RunSource f0Link :=
  f0_runSourceOf rfl ⟨by decide, by decide⟩ prepared

end BeamcProofs.Top.F0.SourceWitness
