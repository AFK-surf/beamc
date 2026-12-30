import BeamcProofs.RouteB.Checker.FunSim
import BeamcProofs.Refine.FunRefl

/-!
# `CERT-OPT` skeleton: certified functions next to unchanged ones (LV, 12-12)

`opt::optimize_certified` rewrites some functions and leaves the others alone. Its output
refines its input when the lowered programs are simulated function by function
(`StageResumable.of_funwise`):

* a **changed** function `i` carries an accepted certificate (`FunCert`, from P1's L3 bridge),
  so its frames are simulated by `FunCert.toFunSim` (④);
* an **unchanged** function `i` is only moved by the lowering (`PcLayout`: a function that grows
  shifts every later point), so `FunSim.refl` simulates it.

Both relate processes up to the reduction budget (`procIff`): certified code runs a different
number of `RedsCheck`s, and a frame step never reads the budget (`FrameBudget.frameStep_same`).

`StageResumable.of_certified` assembles the two kinds. What it still takes as premises is the
widening: the L3 bridge (`certs`) and the relocation facts of the lowering for the unchanged
functions (`RelocParts`).
-/

namespace BeamcProofs.RouteB.Checker

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (ExportedCall PcLayout rewriteBlock)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.RelocatedCodeRegion (RowLayout)
open BeamcProofs.Refine.FrameLift (FunSim Owned ContOwned)
open BeamcProofs.Top (StageResumable)

variable {World : Type}

/-- The relocation facts `FunSim.refl` takes for an unchanged function `i`. -/
structure RelocParts (runtime : Runtime World) (target source : FullSsa.Program)
    (layout : PcLayout) (owner : Point → Nat) (Entry : Frame → Frame → Prop) (i : Nat) : Prop where
  rows : ∀ frame : Frame, Owned layout owner i frame →
    (target.blocks frame.point.modAtom)[layout frame.point.modAtom frame.point.pc]? =
      ((source.blocks frame.point.modAtom)[frame.point.pc]?).map
        (rewriteBlock (layout frame.point.modAtom) id)
  checked : ∀ (frame : Frame) row, Owned layout owner i frame →
    (source.blocks frame.point.modAtom)[frame.point.pc]? = some row →
    RowLayout layout frame.point row
  closed : ∀ {frame : Frame} {process : Process World} {tr : Trace} {frame' : Frame}
      {pushed : List Continuation} {process' : Process World}, Owned layout owner i frame →
    (frameStep runtime source frame process = .next tr frame' pushed process' ∨
      frameStep runtime source frame process = .blocked tr frame' pushed process') →
    ((pushed = [] ∧ Owned layout owner i frame') ∨ Entry (layout.frame frame') frame') ∧
      ∀ c ∈ pushed, ContOwned layout owner i c

variable {runtime : Runtime World} {target source : FullSsa.Program} {layout : PcLayout}
  {owner : Point → Nat} {proc : Process World → Process World → Prop}
  {Entry : Frame → Frame → Prop}

/-- The simulation of function `i`: its certificate's when it changed, the relocation's
otherwise. -/
noncomputable def mixedSim (changed : Nat → Prop)
    (certs : ∀ i, changed i → FunCert runtime target source owner proc Entry i)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (relocs : ∀ i, ¬ changed i → RelocParts runtime target source layout owner Entry i)
    (procIff : ∀ a b : Process World, proc a b ↔ { a with reds := 0 } = { b with reds := 0 })
    (i : Nat) : FunSim runtime target source owner proc Entry i := by
  classical
  exact if h : changed i then (certs i h).toFunSim
    else FunSim.refl layout i exports funs (relocs i h).rows (relocs i h).checked
      (relocs i h).closed procIff

/-- **`CERT-OPT` from its parts.** Lowered programs whose functions are each either certified
(`certs`) or only relocated (`relocs`) are related by a resumable stage, given that callee entries
are related by the simulation of the callee (`entryCert`, `entryReloc`) and that every valid
exported call enters such entries. -/
theorem StageResumable.of_certified {external : Exports}
    {a b : BeamcCore.Opt.ssa.SsaProgram}
    (ha : CoreToFullSsa.programExt (funIndex := none) a external = some source)
    (hb : CoreToFullSsa.programExt (funIndex := none) b external = some target)
    (atoms : target.atomTable = source.atomTable)
    (sigs : funSignatures target.funs = funSignatures source.funs)
    (entries : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry source).isSome)
    (changed : Nat → Prop)
    (certs : source.RuntimeLinked runtime → ∀ i, changed i →
      FunCert runtime target source owner proc Entry i)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (relocs : ∀ i, ¬ changed i → RelocParts runtime target source layout owner Entry i)
    (procIff : ∀ a b : Process World, proc a b ↔ { a with reds := 0 } = { b with reds := 0 })
    (entryCert : ∀ (linked : source.RuntimeLinked runtime) {fg ff : Frame} {πg πf : Process World}
      (h : changed (owner fg.point)), Entry fg ff → proc πg πf →
      ∃ x, RelI (certs linked _ h).C x (ff, πf) (fg, πg))
    (entryReloc : ∀ {fg ff : Frame}, ¬ changed (owner fg.point) → Entry fg ff →
      fg = layout.frame ff ∧ Owned layout owner (owner fg.point) ff)
    (enters : ∀ (call : ExportedCall) (process : Process World) (s t : Point), call.ValidFor source →
      call.entry source = some s → call.entry target = some t →
      Entry (State.initial t process call.args).frame (State.initial s process call.args).frame) :
    StageResumable runtime external none a b := by
  classical
  refine BeamcProofs.Top.StageResumable.of_funwise ha hb atoms sigs entries
    (fun linked => mixedSim changed (certs linked) exports funs relocs procIff) ?_
    (fun p => (procIff p p).2 rfl) enters
  intro linked fg ff πg πf entry procs
  unfold mixedSim
  by_cases h : changed (owner fg.point)
  · rw [dif_pos h]
    exact entryCert linked h entry procs
  · rw [dif_neg h]
    obtain ⟨hf, own⟩ := entryReloc h entry
    exact ⟨hf, (procIff _ _).1 procs, own⟩

end BeamcProofs.RouteB.Checker
