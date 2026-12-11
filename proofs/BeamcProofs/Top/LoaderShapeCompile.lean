/-
Clause 1 of `LoaderShape` for a compiled program (DECODE row, E1): every module a
`compile_program` run (`CompileSpec`) decodes and lifts satisfies `LoaderShape`, under the
reference front end's atom namespace `link` when it is the lifter's atom table (`LinkAgrees`) and
its literals convert (`literalsTotal`).

Call path (R11): `compile_program` decodes every module with `beam::decode_module`
(`CompileSpec.decoded`), which runs `validate::validate_module` → `check_code` →
`check_labels` / `check_instrs` → `check_instr` → `check_instr_operands`
(`crates/beamc-core/src/beam/mod.rs`, `beam/validate.rs`); it lifts the program with
`ssa::program::lift_program` (`CompileSpec.lifted`), whose `lift_prepare` runs
`collect_input_modules` → `collect_module` and `AtomCollector::finish`
(`crates/beamc-core/src/ssa/program.rs`, `ssa/atoms.rs`).
-/
import BeamcProofs.Top.LoaderShapeDecode
import BeamcProofs.Top.Pipeline
import BeamcProofs.Lift.AtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftProgram
import BeamcProofs.Frontend.DecodeSoundness

namespace BeamcProofs.Top.Loader

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine

/-- The collector `lift_prepare` builds (an empty one, seeded by `seed_atom_names`, then filled
by `collect_input_modules`, `ssa/program.rs` `lift_prepare_with_on_load`) holds fewer than `2^32`
atom appearances: appearance numbers are `u32` (`ssa/atoms.rs`, `AtomCollector::add` /
`finish`), and past that `finish` can drop names. An explicit parameter until `lift_prepare`
refuses larger programs (the fail-closed bound decided for the next Lift re-extraction), which
then derives it. Not instantiated on a real program: the collector is an extracted loop that the
kernel does not evaluate, and the F0 data (`F0.RunData`) does not record it. -/
def AtomsFit (prog : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ ea col1 y col2,
    BeamcCore.Lift.ssa.program.seed_atom_names { appearances := alloc.vec.Vec.new String } =
      ok (ea, col1) →
    BeamcCore.Lift.ssa.program.collect_input_modules prog col1 = ok (.Ok y, col2) →
    col2.appearances.val.length < 2 ^ 32

private theorem decoded_of_member {rs : List (Slice Std.U8)} {ms : List beamc_core.beam.BeamModule}
    (h : List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded) rs ms) :
    ∀ m ∈ ms, ∃ r decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
      m = stripReflection decoded := by
  induction h with
  | nil => simp
  | cons head _ ih =>
    intro m inside
    rcases List.mem_cons.mp inside with rfl | later
    · obtain ⟨decoded, ok, rfl⟩ := head
      exact ⟨_, decoded, ok, rfl⟩
    · exact ih m later

/-- **Clause 1 of `LoaderShape`** on every module of a compiled program. The hypothesis `linked`
is the content of `LinkAgrees`; once #1126 lands it is derived from `loadsAtoms` and
`atomsEncoded` rather than assumed. -/
theorem CompileSpec.loaderShape {mode : Std.U64} {raw : List (Slice Std.U8)} {target : BeamcCore.Opt.Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {extra : Slice BeamcCore.Opt.ssa.FuncId}
    {st : Stages}
    (compiled : CompileSpec mode raw target witness extra st) {link : Frontend.Linkage}
    (linked : link.names = st.core.atom_table.val)
    (literalsTotal : ∀ m ∈ st.beam.modules.val, ∀ values,
      Frontend.literalValues link m.literals.val = ok values → ∀ v ∈ values, v.isSome)
    (fits : AtomsFit st.beam) :
    ∀ i m, st.beam.modules.val[i]? = some m →
      LoaderShape link m (moduleLiterals link st.beam.modules.val i) := by
  intro i m hm
  have mem : m ∈ st.beam.modules.val := List.mem_of_getElem? hm
  have mem' : m ∈ st.modules := by rw [← compiled.program]; exact mem
  obtain ⟨r, d, hd, rfl⟩ := decoded_of_member compiled.decoded m mem'
  -- atoms: collected by `lift_prepare` and named by `finish`
  obtain ⟨plan, prepared, _, _, atomsEq, _⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables compiled.lifted
  obtain ⟨ea, col1, y, col2, hseed, hcoll, hfin⟩ :=
    BeamcProofs.Lift.AtomTable.lift_prepare_atoms prepared
  have atomsIn : ∀ a ∈ d.atoms.val, a ∈ link.names := by
    intro a am
    have inCol := BeamcProofs.Lift.AtomTable.collect_input_atoms hcoll _ mem a am
    have inNames := BeamcProofs.Lift.AtomTable.finish_names (fits _ _ _ _ hseed hcoll) hfin a inCol
    rw [linked, atomsEq]
    exact inNames
  -- literals: the values `moduleLiterals` picks
  obtain ⟨values, hvalues⟩ := compiled.literals_decode link _ mem
  have pick : moduleLiterals link st.beam.modules.val i = values := by
    unfold moduleLiterals
    rw [hm]
    simp only
    rw [dite_cond_eq_true (eq_true ⟨values, hvalues⟩)]
    have := Classical.choose_spec (⟨values, hvalues⟩ : ∃ v, Frontend.literalValues link
      (stripReflection d).literals.val = ok v)
    exact Result.ok_injective (this.symm.trans hvalues)
  rw [pick]
  exact loaderShape_of_decoded hd rfl rfl rfl atomsIn (Frontend.literalValues_length hvalues)
    (literalsTotal _ mem values hvalues)

/-- **One raw input has one decoded program and one lifted program**: `decode_module` and
`lift_program` are functions, so two `compile_program` runs on the same raw modules (whatever
`extra`, mode, target or witness they take) agree on `st.modules`, `st.beam` and `st.core`. This is the
determinism the `LinkAgrees` note relies on; it moves `literalsTotal` and `AtomsFit` from one
`CompileSpec` to every `CompileSpec` of the same input. -/
theorem CompileSpec.beam_unique {mode₁ mode₂ : Std.U64} {raw : List (Slice Std.U8)}
    {target₁ target₂ : BeamcCore.Opt.Target}
    {witness₁ witness₂ : BeamcCore.Opt.witness.ProgramWitness}
    {extra₁ extra₂ : Slice BeamcCore.Opt.ssa.FuncId} {st₁ st₂ : Stages}
    (c₁ : CompileSpec mode₁ raw target₁ witness₁ extra₁ st₁)
    (c₂ : CompileSpec mode₂ raw target₂ witness₂ extra₂ st₂) :
    st₁.modules = st₂.modules ∧ st₁.beam = st₂.beam ∧ st₁.core = st₂.core := by
  have mods : st₁.modules = st₂.modules := by
    have key : ∀ {rs : List (Slice Std.U8)} {ms₁ ms₂ : List beamc_core.beam.BeamModule},
        List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
          m = stripReflection decoded) rs ms₁ →
        List.Forall₂ (fun r m => ∃ decoded, beamc_core.beam.decode_module r = ok (.Ok decoded) ∧
          m = stripReflection decoded) rs ms₂ → ms₁ = ms₂ := by
      intro rs ms₁ ms₂ h₁
      induction h₁ generalizing ms₂ with
      | nil => intro h₂; cases h₂; rfl
      | cons head _ ih =>
        intro h₂
        cases h₂ with
        | cons head₂ tail₂ =>
          obtain ⟨d₁, e₁, rfl⟩ := head
          obtain ⟨d₂, e₂, rfl⟩ := head₂
          have := core.result.Result.Ok.inj (Result.ok_injective (e₁.symm.trans e₂))
          subst this
          rw [ih tail₂]
    exact key c₁.decoded c₂.decoded
  have beam : st₁.beam = st₂.beam := by
    have hv : st₁.beam.modules = st₂.beam.modules :=
      alloc.vec.Vec.ext _ _ (c₁.program.trans (mods.trans c₂.program.symm))
    have ext : ∀ a b : BeamcCore.Lift.beam.BeamProgram, a.modules = b.modules → a = b := by
      intro a b h; cases a; cases b; simp_all
    exact ext _ _ hv
  refine ⟨mods, beam, ?_⟩
  have l₁ := c₁.lifted
  rw [beam] at l₁
  exact core.result.Result.Ok.inj (Result.ok_injective (l₁.symm.trans c₂.lifted))

end BeamcProofs.Top.Loader
