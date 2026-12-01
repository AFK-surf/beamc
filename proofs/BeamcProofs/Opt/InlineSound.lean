/-
Module provenance for static BIF sites. Every copy must pass the guard against the current
callee body. A TailCallBif copied as a CallBif keeps its target and argument count.

Dynamic CallApply and CallFun can reach the loader through the runtime resolver. The static
scan does not recognize these executions. The resolved-event lemma states that premise
explicitly.
-/
import BeamcProofs.Opt.InlineGuard

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Inline
open BeamcCore.Opt

def HasStaticBif (fn : ssa.SsaFunction) (target : BifTarget) : Prop :=
  ∃ b ∈ fn.blocks.val, termBif b.term = some target ∨
    ∃ i ∈ b.instrs.val, instrBif i = some target

theorem HasStaticBif.hasLoadNif {atoms : Slice String} {fn : ssa.SsaFunction} {target : BifTarget}
    (h : HasStaticBif fn target) (hs : target.isCallerModSensitive atoms = true) :
    HasLoadNif atoms fn := by
  obtain ⟨b, hb, ht | ⟨i, hi, ht⟩⟩ := h
  · exact ⟨b, hb, .inl (by simpa [termLoadsNif, ht] using hs)⟩
  · exact ⟨b, hb, .inr ⟨i, hi, by simpa [instrLoadsNif, ht] using hs⟩⟩

/-- Operand renaming changes value IDs at a static call without changing its
target or arity. -/
theorem renamed_call_target (dst dst' : ssa.ValId) (m f : Std.U32)
    (args args' : alloc.vec.Vec ssa.ValId) (exc exc' : Option ssa.BlockId)
    (arity : args'.val.length = args.val.length) :
    instrBif (.CallBif dst' m f args' exc') = instrBif (.CallBif dst m f args exc) := by
  simp [instrBif, arity]

/-- Turning a tail BIF into a BIF followed by a continuation edge preserves the
static target used by the guard. -/
theorem tail_to_call_target (dst : ssa.ValId) (m f : Std.U32)
    (args args' : alloc.vec.Vec ssa.ValId) (arity : args'.val.length = args.val.length) :
    instrBif (.CallBif dst m f args' none) = termBif (.TailCallBif m f args) := by
  simp [instrBif, termBif, arity]

/-- Successful guard test from inline_site, using the current callee in each step. -/
def GuardAllows (atoms : Slice String) (callerMod : Std.U32) (callee : ssa.SsaFunction) : Prop :=
  callerMod = callee.mod_atom ∨ opt.inline.loads_nif callee atoms = ok false

theorem GuardAllows.sameModule {atoms : Slice String} {callerMod : Std.U32}
    {callee : ssa.SsaFunction} {target : BifTarget}
    (h : GuardAllows atoms callerMod callee) (hc : HasStaticBif callee target)
    (hs : target.isCallerModSensitive atoms = true) : callerMod = callee.mod_atom := by
  rcases h with he | hg
  · exact he
  · exact False.elim ((loads_nif_false_iff atoms callee).mp hg (hc.hasLoadNif hs))

/-- Track one BIF occurrence through zero or more inlinings. Each callee is the
current function containing the occurrence, so prior copies cannot evade a later check. -/
inductive CopiedBif (atoms : Slice String) (target : BifTarget)
    (source : ssa.SsaFunction) : ssa.SsaFunction → Prop where
  | original (h : HasStaticBif source target) : CopiedBif atoms target source source
  | copied {callee caller : ssa.SsaFunction} :
      CopiedBif atoms target source callee → HasStaticBif caller target →
      GuardAllows atoms caller.mod_atom callee → CopiedBif atoms target source caller

theorem CopiedBif.present {atoms : Slice String} {target : BifTarget}
    {source current : ssa.SsaFunction} (h : CopiedBif atoms target source current) :
    HasStaticBif current target := by
  cases h with
  | original hs => exact hs
  | copied _ hp _ => exact hp

theorem CopiedBif.sameModule {atoms : Slice String} {target : BifTarget}
    {source current : ssa.SsaFunction} (h : CopiedBif atoms target source current)
    (hs : target.isCallerModSensitive atoms = true) :
    current.mod_atom = source.mod_atom := by
  induction h with
  | original => rfl
  | copied prev _ guard ih => exact (guard.sameModule prev.present hs).trans ih

/-- The module observations agree for sensitive resolved calls if each such call
comes from a tracked static site. The premise excludes an indirect loader call
inside a copied body when the runtime performs the resolution at that call site. -/
theorem resolved_caller_module {atoms : Slice String} {target : BifTarget}
    {source current : ssa.SsaFunction}
    (noIndirectLoadNif : target.isCallerModSensitive atoms = true →
      CopiedBif atoms target source current) :
    (if target.isCallerModSensitive atoms then some current.mod_atom.val else none) =
    (if target.isCallerModSensitive atoms then some source.mod_atom.val else none) := by
  by_cases hs : target.isCallerModSensitive atoms = true
  · simp only [hs, ↓reduceIte, (noIndirectLoadNif hs).sameModule hs]
  · simp [hs]

end BeamcProofs.Opt.Inline
