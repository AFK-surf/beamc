import BeamcProofs.Opt.Extracted.SroaViewTerm
import BeamcProofs.Opt.Extracted.SroaForwarded
import BeamcProofs.Opt.Extracted.SroaApplicationCode
/-
  The state relation of one call edit.

  The source runs the program before the edit, the target the program after
  it. Both programs place every function alike but the edited caller, whose
  dropped projections the target compacts away; the edit's layout moves
  every source PC to its target PC, a dropped projection to the next
  retained instruction (`CallEdit.rel`). Related points are where the source
  has code.

  Registers relate by a view (`CallEdit.view`). Outside the caller, every
  register of the target frame holds the same value in the source. Inside
  the caller (`CallEdit.EditRegs`):
  - every other register of the target holds the same value in the source,
    except the call's results, the dropped destinations and the tuple;
  - where the call dominates the position, the source's tuple has one
    element per result, and each result in the target holds its element.
  An exported call may pass more arguments than parameters, so the results,
  the dropped destinations and the tuple may hold such arguments; the
  target never reads the dropped destinations or the tuple, and reads a
  result only where the call dominates.

  Below the worker's frame for the edited call, the source has the
  wrapper's continuation and the caller's, waiting for the tuple
  (`CallEdit.WrapCont`, `CallEdit.EditCont`); the target has the caller's,
  waiting for the results.
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.SroaLock (RegLe)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- The caller's module. -/
abbrev CallEdit.module : Nat := edit.caller.mod_atom.val

/-- The caller's base. -/
abbrev CallEdit.base : Nat := (edit.functionEdit p0).referenceBase

/-- The end of the caller's code in the source. -/
abbrev CallEdit.callerEnd : Nat := blockPc edit.caller (edit.base p0) edit.caller.blocks.val.length

/-- The edit's layout. -/
abbrev CallEdit.layout : PcLayout := (edit.functionEdit p0).pcLayout

/-- The position of the edited call. -/
abbrev CallEdit.callPos : Pos := (edit.block.val, edit.index.val)

/-- A source point in the caller. -/
def CallEdit.InCaller (sp : Point) : Prop :=
  sp.modAtom = edit.module ∧ edit.base p0 ≤ sp.pc ∧ sp.pc < edit.callerEnd p0

/-- **Related points**: the target point is the source point moved by the
layout, where the source has code. -/
def CallEdit.rel (source : Program) (sp tp : Point) : Prop :=
  tp.modAtom = sp.modAtom ∧ tp.pc = edit.layout p0 sp.modAtom sp.pc ∧
    ∃ block, (source.blocks sp.modAtom)[sp.pc]? = some block

/-- The call's site dominates the position of the caller's PC. -/
def CallEdit.CallDom (pc : Nat) : Prop :=
  ∃ u, Valid edit.caller u ∧ posPc edit.caller (edit.base p0) u = pc ∧
    PDom edit.caller (edit.block.val, edit.index.val + 1) u

/-- The registers of the call's results. -/
abbrev CallEdit.resultRegs (entry : List ssa.ValId) : List Nat := edit.results.val.map (CoreToFullSsa.slot entry)

/-- The register of a dropped projection's destination. -/
def CallEdit.DroppedReg (entry : List ssa.ValId) (r : Nat) : Prop :=
  ∃ d i, Dropped edit.caller.blocks tuple d i ∧ r = CoreToFullSsa.slot entry d

/-- **The caller's register view.** -/
def CallEdit.EditRegs (entry : List ssa.ValId) (pc : Nat) (tregs sregs : RegFile) : Prop :=
  (∀ r v, tregs r = some v → r ∉ edit.resultRegs entry → ¬ edit.DroppedReg entry r →
    r ≠ CoreToFullSsa.slot entry tuple → sregs r = some v) ∧
  (edit.CallDom p0 pc → ∃ vs, sregs (CoreToFullSsa.slot entry tuple) = some (.tuple vs) ∧
    vs.length = (edit.resultRegs entry).length ∧
    ∀ (k r : Nat) (v : FullVal), (edit.resultRegs entry)[k]? = some r → tregs r = some v → vs[k]? = some v)

/-- **The register view**: the caller's inside it, fewer registers in the
target outside it. -/
def CallEdit.view (entry : List ssa.ValId) (sp : Point) (tregs sregs : RegFile) : Prop :=
  (edit.InCaller p0 sp → edit.EditRegs p0 entry sp.pc tregs sregs) ∧ (¬ edit.InCaller p0 sp → RegLe tregs sregs)

/-- The wrapper's continuation in the source, waiting for the worker's
results at the wrapper's heap check. -/
def CallEdit.WrapCont (wrapperBase : Nat) (wrapperResults : List Nat) (c : Continuation) : Prop :=
  c.frame.point = ⟨edit.module, wrapperBase + 1⟩ ∧ c.workerDsts = some wrapperResults ∧ c.frame.handlers = []

/-- The edited caller's continuations: the source's waiting for the tuple,
the target's for the results, both after the call, with the registers of
the call's position in the view. -/
def CallEdit.EditCont (entry : List ssa.ValId) (c c' : Continuation) : Prop :=
  c.frame.point = ⟨edit.module, posPc edit.caller (edit.base p0) edit.callPos + 1⟩ ∧
    c.workerDsts = some [CoreToFullSsa.slot entry tuple] ∧ c.frame.handlers = [] ∧
    c'.frame.point = ⟨edit.module, edit.layout p0 edit.module (posPc edit.caller (edit.base p0) edit.callPos) + 1⟩ ∧
    c'.workerDsts = some (edit.resultRegs entry) ∧ c'.frame.handlers = [] ∧
    edit.EditRegs p0 entry (posPc edit.caller (edit.base p0) edit.callPos) c'.frame.regs c.frame.regs

end BeamcProofs.Opt.Extracted.Sroa
