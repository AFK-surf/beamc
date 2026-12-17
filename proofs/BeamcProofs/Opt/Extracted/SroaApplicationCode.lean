import BeamcProofs.Opt.Extracted.SroaInstallLayout
import BeamcProofs.Opt.Extracted.SroaApplicationLowering
/-
  The code facts of each production application.

  Along the actual plan sequence of `sroa`, every application relates its
  programs' code as S-4 consumes it:
  - installing the wrapper moves every linker entry by its layout, and the
    worker's instructions are the original's with their failure exits moved
    with the function (`AppliedOne.relocates`, `AppliedOne.worker_instr`);
  - every call edit of the application's chain, in a ready program, has its
    substitution respect value types, so its edited caller holds the
    caller's code relocated and substituted at each retained position and
    terminator (`CallEdit.code_facts`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}

/-- The lowered code of a call edit's programs, as S-4 consumes it. -/
def CallEdit.CodeFacts (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)
    {source target : Program} (code : ReferenceEditCode (edit.functionEdit p0) source target) : Prop :=
  (∀ {row column : Nat} {original : ssa.SsaBlock} {x : ssa.SsaInstr} {body : Block},
    edit.caller.blocks.val[row]? = some original → (edit.source row original)[column]? = some x →
    KeptBy tuple x = true → (∀ id ∈ referenceTypeReads x, id.val < edit.caller.val_types.val.length) →
    CoreToFullSsa.instr edit.caller (edit.functionEdit p0).referenceBase code.original.entry.params.val x
      code.original.link = some body →
    (target.blocks edit.caller.mod_atom.val)[(edit.functionEdit p0).pcLayout edit.caller.mod_atom.val
        (blockPc edit.caller (edit.functionEdit p0).referenceBase row + column)]? =
      some (rewriteBlock ((edit.functionEdit p0).pcLayout edit.caller.mod_atom.val)
        (rewriteReferenceOperand code.original.entry.params.val edit.aliases) body)) ∧
  (∀ {row : Nat} {original : ssa.SsaBlock} {old : Term},
    edit.caller.blocks.val[row]? = some original →
    CoreToFullSsa.term edit.caller (edit.functionEdit p0).referenceBase code.original.entry.params.val
      code.original.resolve original.term code.original.link = some old →
    (target.blocks edit.caller.mod_atom.val)[(edit.functionEdit p0).pcLayout edit.caller.mod_atom.val
        (blockPc edit.caller (edit.functionEdit p0).referenceBase row + original.instrs.val.length)]? =
      some (rewriteBlock ((edit.functionEdit p0).pcLayout edit.caller.mod_atom.val)
        (rewriteReferenceOperand code.original.entry.params.val edit.aliases) (.control old)))

/-- **A call edit in a program with `Term` projections and room for its
results has the code facts.** -/
theorem CallEdit.code_facts (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)
    (terms : TupleTerm before) (room : Room after) {source target : Program}
    (code : ReferenceEditCode (edit.functionEdit p0) source target) : edit.CodeFacts p0 code := by
  have typed := (edit.rows edit.start_typed (edit.erased_typed terms (edit.caller_room room))).2.1
  exact ⟨fun atRow atX kept types lowered => edit.code_kept p0 code typed atRow atX kept types lowered,
    fun atRow lowered => edit.code_term p0 code atRow lowered⟩

/-- Each call edit of an application's chain, in a ready program, has the
code facts. -/
theorem AppliedOne.edit_code_facts {s s' : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne s s' fi arity)
    {external : Exports} {source : Program} (ready : ApplicationReady s) (terms : TupleTerm s.functions)
    (local_ : CallersLocal s.functions fi out.original.mod_atom) (room : Room s'.functions)
    (lowered : CoreToFullSsa.program (funIndex := none) s external = some source)
    {b c : Functions} {gi : Usize} {tuple : ssa.ValId} (edit : CallEdit b c gi fi s.functions.len arity tuple)
    (earlier : CallChain fi s.functions.len arity out.installed b)
    (later : CallChain fi s.functions.len arity c s'.functions)
    {source' target' : Program} (code : ReferenceEditCode (edit.functionEdit s) source' target') :
    edit.CodeFacts s code := by
  have fiBound := (List.getElem?_eq_some_iff.mp out.originalAt).1
  have widNe : (UScalar.cast .U32 s.functions.len : U32).val ≠ fi.val := by
    rw [UScalar.cast_val_eq]
    simp only [alloc.vec.Vec.len_val]
    rw [Nat.mod_eq_of_lt (by simpa using ready.fits)]
    have lengths : s.functions.length = s.functions.val.length := rfl
    omega
  have roomC : Room c := room.of_grows later.grows
  have readyB := earlier.ready widNe (out.installed_ready ready terms local_ lowered) (roomC.of_grows edit.grows)
  exact edit.code_facts s readyB.terms roomC code

/-- **Every production application relates its programs' code.** Along
the actual plan sequence of `sroa`, each plan step leaves the program
unchanged or is an application whose wrapper installation moves every
linker entry by its layout, whose worker holds the original's instructions
with their exits moved, and every call edit of whose chain has the code
facts, given a ready, lowered input with `Term` projections and local
callers and room for the output's values. -/
theorem sroa_application_code {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {i : Usize} {s s' : ssa.SsaProgram}, PlanStep plans callers i s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          out.replacement.RelocatesEntries out.layout ∧
          (∀ (base relocated : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (instruction : ssa.SsaInstr),
            CoreToFullSsa.instr out.worker relocated entry instruction link =
              (CoreToFullSsa.instr out.original base entry instruction link).map
                (rewriteInstructionExits (fun pc => pc) (fun pc => relocated + (pc - base)))) ∧
          (∀ {external : Exports} {source : Program}, ApplicationReady s → TupleTerm s.functions →
            CallersLocal s.functions fi out.original.mod_atom → Room s'.functions →
            CoreToFullSsa.program (funIndex := none) s external = some source →
            ∀ {b c : Functions} {gi : Usize} {tuple : ssa.ValId}
              (edit : CallEdit b c gi fi s.functions.len arity tuple),
              CallChain fi s.functions.len arity out.installed b → CallChain fi s.functions.len arity c s'.functions →
              ∀ {source' target' : Program} (code : ReferenceEditCode (edit.functionEdit s) source' target'),
                edit.CodeFacts s code) := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun step => ?_⟩
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, out.relocates, fun base relocated entry link instruction =>
      out.worker_instr base relocated entry link instruction, ?_⟩
    intro _ _ ready terms local_ room lowered _ _ _ _ edit earlier later _ _ code
    exact out.edit_code_facts ready terms local_ room lowered edit earlier later code

end BeamcProofs.Opt.Extracted.Sroa
