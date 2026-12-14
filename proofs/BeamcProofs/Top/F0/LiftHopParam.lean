/-
The `liftHop` parameter of `f0_end_to_end` (`Top/F0/EndToEnd.lean`), as a theorem of exactly its
type, so that the wiring is one `exact` (R15). The field is stated on the run's translation under
the model's own linkage, `LinkAny.f0LiftedAt model.link`, and `entries` on
`LinkAny.f0InputAt model.link`.

`LiftHop.f0_liftHop_on` gives the hop for any target program with module 31's rows `f0Rows` whose
exports make the two imports it calls (`erlang:get_module_info/1,2`, atoms 25 / 34) builtins. Under
any linkage `L`, `programExt` builds the same `blocks` and fills only the exports of names the
program does not define from `linkExternal L` (`HopAt.programExt_pair`), so `f0InputAt L` has
`f0Input`'s rows (`rows_at`), its two imports are builtins when `L` resolves them
(`builtin_at`, from `linkBuiltins`), and an entry of a call in `f0InputAt L` is its entry in
`f0Input` (`entry_at`: `linkExternal` never gives a `.function`). The premises:
* `linkBuiltins` (a premise of `f0_end_to_end`, `HopAt.LinkBuiltins`);
* the instance premise `F0RunSource model.link` (F0 row 4, owner E1:
  `SourceWitness.f0_runSourceOf`);
* the open field `entries`. Its entry makes the arguments terms (`terms_of_entry`) and makes
  `linkedStart` agree with `f0LinkedStart` on the call, so `linkedStart` stays the field's free
  [W] parameter.
-/
import BeamcProofs.Top.F0.RunTrace
import BeamcProofs.Top.F0.LiftHop
import BeamcProofs.Sim.F0.HopAt

namespace BeamcProofs.Top.F0

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.FullPassSound (ExportedCall)
open BeamcProofs.Top
open RunData

namespace LiftHopAt

variable {dataAddr : String → Option (BitVec 64)}

open LinksWitness (f0Input f0_inputLinks)
open LinkAny (f0InputAt f0_inputLinks_at)
open BeamcProofs.Sim.F0.HopAt (programExt_blocks programExt_pair programExt_exports_builtin
  LinkBuiltins linkExternal_builtin_f0)

/-- `f0InputAt L` has `f0Input`'s module 31 rows. -/
theorem rows_at (L : Frontend.Linkage) : (f0InputAt L).blocks 31 = LiftHop.f0Rows := by
  rw [← programExt_blocks f0_inputLinks (f0_inputLinks_at L)]
  exact LiftHop.f0Input_rows

/-- The imports F0 calls are builtins of `f0InputAt L` when `L` resolves them. -/
theorem builtin_at {L : Frontend.Linkage} (linkBuiltins : LinkBuiltins L) :
    (f0InputAt L).exports 25 34 1 = .builtin ∧ (f0InputAt L).exports 25 34 2 = .builtin :=
  ⟨programExt_exports_builtin f0_inputLinks (f0_inputLinks_at L)
      (show f0Input.exports 25 34 1 = .builtin from rfl) (linkExternal_builtin_f0 linkBuiltins),
    programExt_exports_builtin f0_inputLinks (f0_inputLinks_at L)
      (show f0Input.exports 25 34 2 = .builtin from rfl) (linkExternal_builtin_f0 linkBuiltins)⟩

/-- An entry of a call in `f0InputAt L` is its entry in `f0Input`: an export that is a function is
one the program defines, which does not depend on the imports. -/
theorem entry_at {L : Frontend.Linkage} {call : ExportedCall} {s : Point}
    (entry : call.entry (f0InputAt L) = some s) : call.entry f0Input = some s := by
  rcases (programExt_pair f0_inputLinks (f0_inputLinks_at L)).2
      call.modAtom call.funAtom call.args.length with same | ⟨_, imported⟩
  · unfold ExportedCall.entry at entry ⊢
    rw [same]
    exact entry
  · exfalso
    by_cases hb : L.builtin call.modAtom call.funAtom call.args.length = true <;>
      by_cases ht : call.args.all (CallRep.accepts .term) = true <;>
      simp [ExportedCall.entry, imported, linkExternal, hb, ht] at entry

end LiftHopAt

/-- **`liftHop` of `f0_end_to_end`**, with the type of that parameter. -/
theorem f0_liftHop_param_at {World : Type} {obj : Image}
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (linkBuiltins : model.link.builtin 25 34 1 = true ∧ model.link.builtin 25 34 2 = true)
    (notApply : model.runtime.isApply 25 34 1 = false ∧ model.runtime.isApply 25 34 2 = false)
    (f0RunSource : SourceFacts.F0RunSource model.link)
    (linkedStart : ExportedCall → Process World → State World)
    (entries : ∀ call process native, model.boot obj call process native →
      ∃ s, call.ValidFor (LinkAny.f0InputAt model.link) ∧
        call.entry (LinkAny.f0InputAt model.link) = some s ∧
        linkedStart call process = State.initial s process call.args) :
    ∀ plan raw names, BeamcCore.Lift.ssa.program.lift_prepare stF0.beam = ok (.Ok plan) →
      LiftSourceNames.projectModules model.link plan (moduleLiterals model.link stF0.beam.modules.val) =
        some (raw, names) →
      ∀ call process native start, model.boot obj call process native →
        SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
        SafeHop (FullSsa.step model.runtime (LiftVertical.project (LinkAny.f0LiftedAt model.link)))
          (LiftGuard.sourceStep model.runtime (LiftSourceNames.canonicalModules names raw))
          (linkedStart call process) start := by
  intro plan raw names prepared projected call process native start booted boot
  obtain ⟨s, _, entry, linked⟩ := entries call process native booted
  have same : linkedStart call process = LiftWitness.f0LinkedStart call process := by
    rw [linked]
    unfold LiftWitness.f0LinkedStart
    rw [LiftHopAt.entry_at entry]
  rw [same, LinkAny.f0_liftProject_at]
  have builtins := LiftHopAt.builtin_at (L := model.link) linkBuiltins
  exact fun _ => LiftHop.f0_liftHop_on (LinkAny.f0InputAt model.link) (LiftHopAt.rows_at model.link)
    builtins.1 builtins.2 (f0RunSource plan raw names prepared projected) model.runtime
    notApply.1 notApply.2 call process start (LiftHop.terms_of_entry entry) boot

end BeamcProofs.Top.F0
