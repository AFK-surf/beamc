import BeamcProofs.Frontend.DecodeTables
import BeamcProofs.Opt.Extracted.ScalarPostStaticStage

/-!
# F0 row 6: the imports are the runtime's builtins

beamc compiles a closed world: a call between the program's modules is linked inside the
program, and a name the program does not define can only be a builtin of the runtime. The
imports the linked program sees (`external`) are therefore fixed by the runtime's builtin
registry `Linkage.builtin`, the same fallback the reference front end gives every name outside
the module (`Frontend.moduleToFullBeam`, `LiftSourceNames.combine`): `.builtin` where the
runtime registers one, `.undefined` elsewhere, and never a function of the program
(`EXT-OUTSIDE`).

Which `link.builtin` is (the runtime's registry, versus the compiler's `CallBif` table
`is_otp_bif ∨ is_direct_fast_bif`) does not matter here: every choice names no function of the
program. Relating the two is the business of the lift (`LIFT-HOP`), which will define
`link.builtin` as the extracted compiler table when it consumes it.
-/

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine

/-- The imports of a linked program: the runtime's builtins, and nothing else. -/
def linkExternal (link : Frontend.Linkage) : Exports :=
  fun m f a => if link.builtin m f a then .builtin else .undefined

/-- **F0 row 6 (`EXT-OUTSIDE`).** The imports resolve to no function of the program. -/
theorem linkExternal_outside (link : Frontend.Linkage) :
    Opt.Extracted.ScalarPost.ExternalWithoutCode (linkExternal link) := by
  intro m n a pc found
  unfold linkExternal at found
  split at found <;> cases found

/-- A builtin the runtime registers is imported as `.builtin`. -/
theorem linkExternal_builtin {link : Frontend.Linkage} {m f a : Nat}
    (registered : link.builtin m f a = true) : linkExternal link m f a = .builtin := by
  simp [linkExternal, registered]

/-- A name the runtime does not register is `.undefined` (calling it raises `undef`). -/
theorem linkExternal_undefined {link : Frontend.Linkage} {m f a : Nat}
    (unregistered : link.builtin m f a = false) : linkExternal link m f a = .undefined := by
  simp [linkExternal, unregistered]

end BeamcProofs.Top
