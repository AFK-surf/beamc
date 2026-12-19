import BeamcCore.Lift.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Sim.BeamToSsa.LiftBifSearch

/-!
# The lifter's shadowed names (`ssa::bifs::export_shadowed`)

`export_shadowed` is `is_override_shadowed ∨ resolves_to_bif`; `is_override_shadowed` (the
closed-world overrides of `abi_names::OVERRIDE_SHADOWED`: all but `prim_inet:send/2,3`, the
`BOOT_EXPORT_FIRST` names and `code:ensure_loaded/1`) reads `is_closed_world_override` (once the
module is one of `is_shadow_module`'s), so every shadowed name is BIF first to beamrt
(`bifFirst_of_export_shadowed`, `ssa::bifs::bif_first`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftExportShadowed

open Aeneas Aeneas.Std Result
open BeamcProofs.Ssa (bind_eq_ok)

/-- A `Result Bool` that is `ok`. -/
def IsBool (r : Result Bool) : Prop := r = ok true ∨ r = ok false

theorem isBool_true : IsBool (ok true) := .inl rfl

theorem isBool_false : IsBool (ok false) := .inr rfl

theorem isBool_ite {c : Prop} [Decidable c] {x y : Result Bool} (hx : IsBool x) (hy : IsBool y) :
    IsBool (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem exists_of_isBool {r : Result Bool} (h : IsBool r) : ∃ b, r = ok b := by
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

/-- `is_closed_world_override` answers on every name (a chain of string comparisons). -/
theorem override_total (m f : Str) (a : U32) :
    ∃ b, BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok b := by
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_closed_world_override
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  repeat' first
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite
    | (unfold IsBool; split <;> simp)

theorem isBool_ok (b : Bool) : IsBool (ok b) := by
  cases b
  · exact isBool_false
  · exact isBool_true

/-- `is_shadow_module` answers on every module name. -/
theorem shadow_module_total (m : Str) :
    ∃ b, BeamcCore.Lift.abi_names.is_shadow_module m = ok b := by
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_shadow_module
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  repeat' first
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite

/-- `override_shadowed_entry` answers on every name. -/
theorem shadowed_entry_total (m f : Str) :
    ∃ b, BeamcCore.Lift.abi_names.override_shadowed_entry m f = ok b := by
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.override_shadowed_entry
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  repeat' first
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite

/-- `is_override_shadowed` answers on every name. -/
theorem override_shadowed_total (m f : Str) (a : U32) :
    ∃ b, BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok b := by
  obtain ⟨s, hs⟩ := shadow_module_total m
  obtain ⟨c, hc⟩ := override_total m f a
  obtain ⟨e, he⟩ := shadowed_entry_total m f
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_override_shadowed
  simp only [hs, hc, he, bind_ok]
  repeat' first
    | exact isBool_ok _
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite

/-- **The shadowed overrides are closed-world overrides**: `is_override_shadowed` reads
`is_closed_world_override` (after `is_shadow_module`). -/
theorem override_of_override_shadowed {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok true) :
    BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true := by
  unfold BeamcCore.Lift.abi_names.is_override_shadowed at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
  · simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
    · exact hb1

/-- An `is_override_shadowed` name is shadowed (`export_shadowed`). -/
theorem export_shadowed_of_override {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed
  rw [h, bind_ok]
  rfl

/-- A BIF-first name (`resolves_to_bif`) is shadowed (`export_shadowed`). -/
theorem export_shadowed_of_resolves {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true := by
  obtain ⟨c, hc⟩ := override_shadowed_total m f a
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed
  rw [hc, bind_ok]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact h
  · rfl

/-- **A shadowed name is BIF first by the compiler's predicate** (`ssa::bifs::bif_first`):
`resolves_to_bif` or a closed-world override. This is a statement about the compiler's tables only;
that beamrt resolves these names BIF first is the tests' half (`beamrt`
`override_shadowed_never_fall_back`, `R-RT-BIFTABLE`). -/
theorem bifFirst_of_export_shadowed {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = ok true ∨
      BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inl h
  · exact .inr (override_of_override_shadowed hb)

/-- A closed-world override `override_unshadowed` lets through is shadowed in the certified build
(`export_shadowed_mode`) or an OTP boot export-first name (`is_boot_export_first`, whose export
stays visible). -/
theorem override_shadowed_of_unshadowed_false {m f : Str} {a : U32}
    (hu : BeamcCore.Lift.ssa.program.override_unshadowed m f a = ok false)
    (hc : BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode BeamcCore.Lift.build_mode.CERTIFIED_BUILD m f a =
        ok true ∨
      BeamcCore.Lift.abi_names.is_boot_export_first m f a = ok true := by
  unfold BeamcCore.Lift.ssa.program.override_unshadowed at hu
  rw [hc, bind_ok] at hu
  simp only [↓reduceIte] at hu
  obtain ⟨b, hb, hu⟩ := (bind_eq_ok _ _ _).mp hu
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hu
    obtain ⟨b2, hb2, hu⟩ := (bind_eq_ok _ _ _).mp hu
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu
      cases Result.ok_injective hu
    · exact .inr hb2
  · exact .inl hb

/-- `Str` equality answering `true` equates the byte lists. -/
private theorem str_eq_true {x y : Str} (h : Str.Insts.CoreCmpPartialEqStr.eq x y = ok true) :
    x.val = y.val := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, ok.injEq, beq_iff_eq] at h
  exact h

/-- The four OTP boot export-first names (`abi_names::BOOT_EXPORT_FIRST`), by their byte strings and
arity. -/
def BootName (m f : Str) (a : U32) : Prop :=
  (m.val = (toStr "init").val ∧ f.val = (toStr "get_argument").val ∧ a.val = 1) ∨
  (m.val = (toStr "init").val ∧ f.val = (toStr "get_arguments").val ∧ a.val = 0) ∨
  (m.val = (toStr "init").val ∧ f.val = (toStr "get_plain_arguments").val ∧ a.val = 0) ∨
  (m.val = (toStr "code").val ∧ f.val = (toStr "get_mode").val ∧ a.val = 0)

/-- `is_boot_export_first` accepts exactly the four `BootName`s. -/
theorem bootName_of_boot {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_boot_export_first m f a = ok true) : BootName m f a := by
  unfold BeamcCore.Lift.abi_names.is_boot_export_first at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
    · simp only [↓reduceIte] at h
      obtain ⟨b, hg, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [↓reduceIte, ok.injEq, decide_eq_true_eq] at h
        exact .inr (.inr (.inr ⟨str_eq_true hc, str_eq_true hg, by rw [h]; rfl⟩))
  · simp only [↓reduceIte] at h
    obtain ⟨b, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨b, h3, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
        · simp only [↓reduceIte, ok.injEq, decide_eq_true_eq] at h
          exact .inr (.inr (.inl ⟨str_eq_true hb, str_eq_true h3, by rw [h]; rfl⟩))
      · simp only [↓reduceIte, ok.injEq, decide_eq_true_eq] at h
        exact .inr (.inl ⟨str_eq_true hb, str_eq_true h2, by rw [h]; rfl⟩)
    · simp only [↓reduceIte, ok.injEq, decide_eq_true_eq] at h
      exact .inl ⟨str_eq_true hb, str_eq_true h1, by rw [h]; rfl⟩

private theorem str_ext {x y : Str} (h : x.val = y.val) : x = y :=
  Slice.ext _ _ h

private theorem u32_ext {x : U32} {n : Nat} (h : x.val = n) (hn : n < 2 ^ 32) :
    x = UScalar.ofNatCore (ty := .U32) n (by simpa using hn) :=
  UScalar.eq_of_val_eq (by rw [h]; rfl)

/-- `is_override_shadowed` is `false` wherever `override_shadowed_entry` is. -/
theorem override_shadowed_false_of_entry {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.override_shadowed_entry m f = ok false) :
    BeamcCore.Lift.abi_names.is_override_shadowed m f a = ok false := by
  obtain ⟨s, hs⟩ := shadow_module_total m
  obtain ⟨c, hc⟩ := override_total m f a
  unfold BeamcCore.Lift.abi_names.is_override_shadowed
  cases s <;> cases c <;> simp [hs, hc, h]

private theorem init_code : ((toStr "init").val == (toStr "code").val) = false := by decide +kernel
private theorem arg_fetch : ((toStr "get_argument").val == (toStr "fetch_loaded").val) = false := by
  decide +kernel
private theorem args_fetch : ((toStr "get_arguments").val == (toStr "fetch_loaded").val) = false := by
  decide +kernel
private theorem plain_fetch :
    ((toStr "get_plain_arguments").val == (toStr "fetch_loaded").val) = false := by decide +kernel

/-- `override_shadowed_entry` excludes the four `BootName`s. -/
theorem entry_false_of_boot {m f : Str} {a : U32} (h : BootName m f a) :
    BeamcCore.Lift.abi_names.override_shadowed_entry m f = ok false := by
  unfold BeamcCore.Lift.abi_names.override_shadowed_entry
  rcases h with ⟨hm, hf, -⟩ | ⟨hm, hf, -⟩ | ⟨hm, hf, -⟩ | ⟨hm, hf, -⟩ <;>
  simp [Str.Insts.CoreCmpPartialEqStr.eq, hm, hf, init_code, arg_fetch, args_fetch, plain_fetch]

/-- **An OTP boot export-first name is not shadowed** (`export_shadowed` is `false` on each of the
four): it is no `is_override_shadowed` entry (`override_shadowed_entry` excludes them) and in
neither BIF table (`resolves_to_bif`, decided by the table searches). Its export row stays visible. -/
theorem export_shadowed_false_of_boot {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_boot_export_first m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok false := by
  have b := bootName_of_boot h
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed
  rw [override_shadowed_false_of_entry (entry_false_of_boot b), bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases b with ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩ | ⟨hm, hf, ha⟩ <;>
  · rw [str_ext hm, str_ext hf, u32_ext ha (by decide)]
    exact LiftBifSearch.resolves_false_of_search (by decide +kernel) (by decide +kernel)

/-! ## The certified build's shadow set (`ssa::bifs::export_shadowed_mode`) -/

/-- The certified build's mode, as the Lift slice reads it. -/
abbrev liftCertified : Std.U64 := BeamcCore.Lift.build_mode.CERTIFIED_BUILD

/-- `is_boot_export_first` answers on every name. -/
theorem boot_total (m f : Str) (a : U32) :
    ∃ b, BeamcCore.Lift.abi_names.is_boot_export_first m f a = ok b := by
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_boot_export_first
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  repeat' first
    | exact isBool_ok _
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite

/-- `is_certified_shadow_module` answers on every module name. -/
theorem certified_module_total (m : Str) :
    ∃ b, BeamcCore.Lift.abi_names.is_certified_shadow_module m = ok b := by
  apply exists_of_isBool
  unfold BeamcCore.Lift.abi_names.is_certified_shadow_module
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  repeat' first
    | exact isBool_true
    | exact isBool_false
    | apply isBool_ite

/-- A name `export_shadowed` shadows is shadowed in every mode. -/
theorem export_shadowed_mode_of_shadowed {mode : Std.U64} {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.export_shadowed m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode mode m f a = ok true := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed_mode
  rw [h, bind_ok]
  rfl

/-- A BIF-first name (`resolves_to_bif`) is shadowed in every mode. -/
theorem export_shadowed_mode_of_resolves {mode : Std.U64} {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode mode m f a = ok true :=
  export_shadowed_mode_of_shadowed (export_shadowed_of_resolves h)

/-- **A name the certified build shadows is BIF first** by the compiler's predicate: `resolves_to_bif`
or a closed-world override (`is_certified_shadowed` reads `is_closed_world_override`). -/
theorem bifFirst_of_export_shadowed_mode {mode : Std.U64} {m f : Str} {a : U32}
    (h : BeamcCore.Lift.ssa.bifs.export_shadowed_mode mode m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.resolves_to_bif m f a = ok true ∨
      BeamcCore.Lift.abi_names.is_closed_world_override m f a = ok true := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed_mode at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
    split at h
    · unfold BeamcCore.Lift.abi_names.is_certified_shadowed at h
      obtain ⟨c, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases c
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
      · simp only [↓reduceIte] at h
        obtain ⟨d, hd, h⟩ := (bind_eq_ok _ _ _).mp h
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
        · exact .inr hd
    · cases Result.ok_injective h
  · exact bifFirst_of_export_shadowed hb

/-- **An OTP boot export-first name is shadowed in no mode** (`export_shadowed_false_of_boot`, and
`is_certified_shadowed` excludes it). -/
theorem export_shadowed_mode_false_of_boot {mode : Std.U64} {m f : Str} {a : U32}
    (h : BeamcCore.Lift.abi_names.is_boot_export_first m f a = ok true) :
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode mode m f a = ok false := by
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed_mode
  rw [export_shadowed_false_of_boot h, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
  split
  · obtain ⟨s, hs⟩ := certified_module_total m
    obtain ⟨c, hc⟩ := override_total m f a
    obtain ⟨o, ho⟩ := override_shadowed_total m f a
    unfold BeamcCore.Lift.abi_names.is_certified_shadowed
    cases s <;> cases c <;> cases o <;> simp [hs, hc, ho, h]
  · rfl

/-! ## Every certified mode lifts alike (`mode & CERTIFIED_BUILD == CERTIFIED_BUILD`) -/

theorem liftCertified_self : liftCertified &&& liftCertified = liftCertified := by
  unfold liftCertified BeamcCore.Lift.build_mode.CERTIFIED_BUILD
    BeamcCore.Lift.build_mode.CERTIFIED BeamcCore.Lift.build_mode.OPT_VERIFY
  decide

/-- A mode with every bit of `CERTIFIED_BUILD` (the certified build, with or without CUT-SWITCH)
shadows what the certified build shadows. -/
theorem export_shadowed_mode_certified {mode : Std.U64} (h : mode &&& liftCertified = liftCertified)
    (m f : Str) (a : U32) :
    BeamcCore.Lift.ssa.bifs.export_shadowed_mode mode m f a =
      BeamcCore.Lift.ssa.bifs.export_shadowed_mode liftCertified m f a := by
  have self := liftCertified_self
  unfold liftCertified at h self ⊢
  unfold BeamcCore.Lift.ssa.bifs.export_shadowed_mode
  simp only [lift, bind_ok, h, self]

theorem visible_exports_certified {mode : Std.U64} (h : mode &&& liftCertified = liftCertified)
    (names : Slice String) (rows) :
    BeamcCore.Lift.ssa.program.visible_exports names rows mode =
      BeamcCore.Lift.ssa.program.visible_exports names rows liftCertified := by
  have body : BeamcCore.Lift.ssa.program.visible_exports_loop.body names rows mode =
      BeamcCore.Lift.ssa.program.visible_exports_loop.body names rows liftCertified := by
    funext out e
    unfold BeamcCore.Lift.ssa.program.visible_exports_loop.body
    simp only [export_shadowed_mode_certified h]
  unfold BeamcCore.Lift.ssa.program.visible_exports BeamcCore.Lift.ssa.program.visible_exports_loop
  rw [body]

/-- **The lifter's output is the certified build's at every mode with the bits of
`CERTIFIED_BUILD`** (`lift_program_mode`: the mode is read only by `visible_exports`). The CUT build's
lift is the certified build's. -/
theorem lift_program_mode_certified {mode : Std.U64} (h : mode &&& liftCertified = liftCertified)
    (prog : BeamcCore.Lift.beam.BeamProgram) :
    BeamcCore.Lift.ssa.program.lift_program_mode prog mode =
      BeamcCore.Lift.ssa.program.lift_program_mode prog liftCertified := by
  unfold BeamcCore.Lift.ssa.program.lift_program_mode BeamcCore.Lift.ssa.program.program_tables
  simp only [visible_exports_certified h]

end BeamcProofs.Sim.BeamToSsa.LiftExportShadowed
