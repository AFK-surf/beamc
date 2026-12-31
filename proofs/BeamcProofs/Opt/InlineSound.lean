/-
The extracted guard preserves module provenance for a resolved loader call across
any number of copies. It checks the current callee body at every hop.
-/
import BeamcProofs.Opt.InlineGuard

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Inline
open BeamcCore.Opt

/-- Conservative classification of BIFs reached at a resolver entry. Dynamic MFA
and fun sites, and the two apply BIFs, allow any resolved BIF target. This includes
arbitrarily many apply indirections without making assumptions about their operands. -/
inductive ResolvesBif (atoms : Slice String) : CallSite → BifTarget → Prop where
  | direct (target : BifTarget) : ResolvesBif atoms (.bif target) target
  | applyBif {entry result : BifTarget} (h : entry.isApply atoms = true) :
      ResolvesBif atoms (.bif entry) result
  | apply (target : BifTarget) : ResolvesBif atoms .apply target
  | closure (target : BifTarget) : ResolvesBif atoms .closure target

theorem ResolvesBif.mayLoadNif {atoms : Slice String} {site : CallSite} {target : BifTarget}
    (resolved : ResolvesBif atoms site target) (sensitive : target.isCallerModSensitive atoms = true) :
    site.mayLoadNif atoms = true := by
  cases resolved with
  | direct => simp [CallSite.mayLoadNif, sensitive]
  | applyBif dispatch => simp [CallSite.mayLoadNif, dispatch]
  | apply | closure => rfl

def HasCallSite (fn : ssa.SsaFunction) (site : CallSite) : Prop :=
  ∃ b ∈ fn.blocks.val, termCallSite b.term = some site ∨
    ∃ i ∈ b.instrs.val, instrCallSite i = some site

theorem HasCallSite.hasLoadNif {atoms : Slice String} {fn : ssa.SsaFunction} {site : CallSite}
    (h : HasCallSite fn site) (sensitive : site.mayLoadNif atoms = true) : HasLoadNif atoms fn := by
  obtain ⟨b, hb, ht | ⟨i, hi, ht⟩⟩ := h
  · exact ⟨b, hb, .inl (by simpa [termLoadsNif, ht] using sensitive)⟩
  · exact ⟨b, hb, .inr ⟨i, hi, by simpa [instrLoadsNif, ht] using sensitive⟩⟩

/-- Operand renaming preserves a static call's target and arity. Dynamic call
classification is independent of its value IDs. -/
theorem renamed_call_target (dst dst' : ssa.ValId) (m f : Std.U32)
    (args args' : alloc.vec.Vec ssa.ValId) (exc exc' : Option ssa.BlockId)
    (arity : args'.val.length = args.val.length) :
    instrCallSite (.CallBif dst' m f args' exc') = instrCallSite (.CallBif dst m f args exc) := by
  simp [instrCallSite, arity]

/-- Rewriting tail calls with a continuation preserves the resolver entry. -/
theorem tail_to_call_target (dst : ssa.ValId) (m f : Std.U32)
    (args args' : alloc.vec.Vec ssa.ValId) (arity : args'.val.length = args.val.length) :
    instrCallSite (.CallBif dst m f args' none) = termCallSite (.TailCallBif m f args) := by
  simp [instrCallSite, termCallSite, arity]

theorem tail_apply_to_call (dst m f m' f' : ssa.ValId) (args args' : alloc.vec.Vec ssa.ValId) :
    instrCallSite (.CallApply dst m' f' args' none) = termCallSite (.TailCallApply m f args) := rfl

theorem tail_fun_to_call (dst f f' : ssa.ValId) (args args' : alloc.vec.Vec ssa.ValId) :
    instrCallSite (.CallFun dst f' args' none) = termCallSite (.TailCallFun f args) := rfl

/-- A successful guard test at inline_site. -/
def GuardAllows (atoms : Slice String) (callerMod : Std.U32) (callee : ssa.SsaFunction) : Prop :=
  callerMod = callee.mod_atom ∨ opt.inline.loads_nif callee atoms = ok false

theorem GuardAllows.sameModule {atoms : Slice String} {callerMod : Std.U32}
    {callee : ssa.SsaFunction} (guard : GuardAllows atoms callerMod callee)
    (hasLoader : HasLoadNif atoms callee) : callerMod = callee.mod_atom := by
  rcases guard with same | scan
  · exact same
  · exact False.elim ((loads_nif_false_iff atoms callee).mp scan hasLoader)

/-- The source and each successive callee contain the same resolver entry kind.
The caller after each copy is used as the callee for the next hop. -/
inductive CopiedCall (atoms : Slice String) (site : CallSite)
    (source : ssa.SsaFunction) : ssa.SsaFunction → Prop where
  | original (h : HasCallSite source site) : CopiedCall atoms site source source
  | copied {callee caller : ssa.SsaFunction} :
      CopiedCall atoms site source callee → HasCallSite caller site →
      GuardAllows atoms caller.mod_atom callee → CopiedCall atoms site source caller

theorem CopiedCall.present {atoms : Slice String} {site : CallSite}
    {source current : ssa.SsaFunction} (copy : CopiedCall atoms site source current) :
    HasCallSite current site := by
  cases copy with
  | original h => exact h
  | copied _ h _ => exact h

/-- Every copied dynamic resolver entry retains its module before resolution.
The same holds for the static targets recognized by the guard. -/
theorem CopiedCall.sameModuleOfGuardedSite {atoms : Slice String} {site : CallSite}
    {source current : ssa.SsaFunction} (copy : CopiedCall atoms site source current)
    (sensitive : site.mayLoadNif atoms = true) :
    current.mod_atom = source.mod_atom := by
  induction copy with
  | original => rfl
  | copied prev _ guard ih =>
    exact (guard.sameModule (prev.present.hasLoadNif sensitive)).trans ih

/-- Includes static BIFs, dynamic MFA/fun calls, and chains of apply dispatch. -/
theorem CopiedCall.sameModule {atoms : Slice String} {site : CallSite} {target : BifTarget}
    {source current : ssa.SsaFunction} (copy : CopiedCall atoms site source current)
    (resolved : ResolvesBif atoms site target) (sensitive : target.isCallerModSensitive atoms = true) :
    current.mod_atom = source.mod_atom :=
  copy.sameModuleOfGuardedSite (resolved.mayLoadNif sensitive)

end BeamcProofs.Opt.Inline
