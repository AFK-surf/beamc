import BeamcProofs.Opt.Extracted.SroaLockTerm
import BeamcProofs.Opt.Extracted.SroaApplicationCode
import BeamcProofs.Opt.Extracted.ProgramAppend
/-
  The state relation of installing a wrapper.

  The source runs the program with the worker appended, the target the
  program with the wrapper installed. A source frame relates to a target
  frame in one of three ways (`AppliedOne.rel`):
  - outside the original, at the PC the install layout moves it to;
  - inside the original, at the same offset in the target's worker;
  - at the original's entry, at the wrapper's entry, before the wrapper
    calls the worker.
  A target frame in the worker for a source frame in the original is
  wrapped (`AppliedOne.inWrap`): right below it the target has the wrapper's
  continuation, waiting for the worker's results (`AppliedOne.Wrapper`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink appendBase layout_append)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)

/-- The original's module. -/
abbrev AppliedOne.module : Nat := out.original.mod_atom.val

/-- The worker's base in the program with the worker appended. -/
abbrev AppliedOne.workerBase : Nat := appendBase p out.module

/-- The length of the original's code, and of the worker's. -/
abbrev AppliedOne.span : Nat := out.originalEnd - out.base

/-- The worker's base once the wrapper is installed. -/
abbrev AppliedOne.workerTarget : Nat := out.layout out.module out.workerBase

/-- A source point inside the original. -/
def AppliedOne.InOriginal (sp : Point) : Prop :=
  sp.modAtom = out.module ∧ out.base ≤ sp.pc ∧ sp.pc < out.originalEnd

/-- A target point inside the installed worker. -/
def AppliedOne.InWorker (tp : Point) : Prop :=
  tp.modAtom = out.module ∧ out.workerTarget ≤ tp.pc ∧ tp.pc < out.workerTarget + out.span

/-- **Related points**: moved by the layout outside the original, at the
same offset of the worker inside it, or at the wrapper's entry for the
original's. -/
def AppliedOne.rel (sp tp : Point) : Prop :=
  tp.modAtom = sp.modAtom ∧
    ((¬ out.InOriginal sp ∧ tp.pc = out.layout sp.modAtom sp.pc) ∨
     (out.InOriginal sp ∧ tp.pc = out.workerTarget + (sp.pc - out.base)) ∨
     (sp.modAtom = out.module ∧ sp.pc = out.base ∧ tp.pc = out.base))

/-- A target frame of the worker standing for a source frame of the
original has the wrapper's continuation right below it. -/
noncomputable def AppliedOne.inWrap (sp tp : Point) : Bool := by
  classical
  exact decide (out.InOriginal sp ∧ out.InWorker tp)

/-- The registers the wrapper's call to the worker writes. -/
abbrev AppliedOne.resultSlots : List Nat :=
  out.wrapperCode.results.val.map (CoreToFullSsa.slot out.wrapperCode.params.val)

/-- The wrapper's continuation, waiting for the worker's results. -/
def AppliedOne.Wrapper (c : Continuation) : Prop :=
  c.frame.point = ⟨out.module, out.base + 1⟩ ∧ c.workerDsts = some out.resultSlots ∧
    c.frame.handlers = [] ∧ c.frame.caught = none

/-! ### The worker's place -/

theorem AppliedOne.original_in_layout :
    (out.original, out.base) ∈ moduleLayout p out.module := by
  have selected := out.replacement.selected_locations.1
  change (out.original, out.base) ∈ moduleLayout { p with functions := out.beforeCalls } out.module
    at selected
  rw [layout_append out.appended] at selected
  rcases List.mem_append.mp selected with old | new
  · exact old
  · have workerModule : out.worker.mod_atom.val = out.module := by rw [out.workerHeader]
    simp only [workerModule, ite_true, List.mem_singleton, Prod.mk.injEq] at new
    obtain ⟨same, _⟩ := new
    have conv := out.candidate.boxed
    rw [same, out.workerConv] at conv
    cases conv

theorem AppliedOne.end_le_worker : out.originalEnd ≤ out.workerBase := by
  have bounds := (CoreToFullSsa.placeFunctions_mem_bounds out.original_in_layout).2
  have span := CoreToFullSsa.blockPc_eq_add_zero_local out.original out.base out.original.blocks.val.length
  show blockPc out.original out.base out.original.blocks.val.length ≤ _
  rw [span]
  exact bounds

end BeamcProofs.Opt.Extracted.Sroa
