import BeamcProofs.Opt.FullPassSound.Fold.CheckedStepSound
import BeamcProofs.Opt.FullPassSound.Fold.LocalCandidate

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn

private theorem reference_entry_parameter {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {id : ssa.ValId}
    (scope : ReferenceValueInScope code id base) : id ∈ code.entry.params.val := by
  obtain ⟨writer, defined, dominates⟩ := scope
  have atBase := dominates.resolve_right (fun noPath => noPath .refl)
  subst writer
  obtain ⟨row, offset, block, dsts, atRow, location, member, pc⟩ := defined
  cases row with
  | zero =>
    have entryAt : f.blocks.val[0]? = some code.entry := by
      simpa only [List.head?_eq_getElem?] using code.entryRead
    cases Option.some.inj (atRow.symm.trans entryAt)
    have zero : offset = 0 := by simp [CoreToFullSsa.blockPc] at pc; omega
    subst offset
    change some code.entry.params.val = some dsts at location
    exact (Option.some.inj location).symm ▸ member
  | succ row =>
    have later := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.succ_pos row)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).1)
    change base < CoreToFullSsa.blockPc f base (row + 1) at later
    omega

/-- Old entry facts supply the local candidate's exact entry seeds. The
reachable observation is the entry frame itself, including its real arguments. -/
private theorem local_candidate_at_entry
    {program : Program} {f : ssa.SsaFunction} {base : Nat} {fi : Usize}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {installed : opt.facts.Facts} {candidate : alloc.vec.Vec witness.ValFact}
    {process : Process World} {args : List FullVal} {callers : List Continuation}
    (known : ValueFacts (ReferenceSlotValues code runtime fi) installed.vals)
    (seeds : ∀ id ∈ code.entry.params.val,
      ∃ seed learned, opt.facts.Facts.val installed fi id = ok seed ∧
        candidate.val[id.val]? = some learned ∧ opt.facts.leq seed learned = ok true)
    (reached : ProgramReachable runtime program
      { State.initial ⟨f.mod_atom.val, base⟩ process args with stack := callers }) :
    ScopedFacts code candidate.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs := by
  intro id value scope read
  obtain ⟨seed, learned, fetched, stored, covers⟩ := seeds id (reference_entry_parameter scope)
  have prior := known.function_fact fetched ⟨rfl, id, process, args, callers, _, rfl, reached,
    ReachableReferenceRun.entry, scope, read⟩
  rw [FactsCheckProofs.deref_val, FactsCheckProofs.getP, List.getD_eq_getElem?_getD, stored]
  exact FactsProofs.leq_sound seed learned covers (factValue value) prior

/-- The local solve and the interprocedural witness checker share the
concrete instruction proof. The local check reads the installed return
table and carries its own candidate facts along actual CFG edges. -/
theorem local_candidate_activation
    {core : ssa.SsaProgram} {installed : opt.facts.Facts} {fi : Usize}
    {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (fits : instructionCount f.blocks.val < 2 ^ 32) (rows : f.blocks.val.length ≤ 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (link : code.link = CoreToFullSsa.programLink core)
    (domain : ReferenceTransferInput code runtime fi core)
    (builtins : BifDestinationFacts code runtime fi)
    (returned : CallDestinationFacts code runtime fi installed.rets)
    (float : ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts inputs fail},
      f.blocks.val[row]? = some block →
      block.instrs.val[column]? = some (.Prim dsts (.TypeTest .Float) inputs fail) →
      FloatTestOperandIsBoxed code runtime row column inputs candidate)
    (known : ValueFacts (ReferenceSlotValues code runtime fi) installed.vals)
    (definitions : opt.cfg.def_sites f = ok defs)
    (validated : opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref
      installed.rets.deref = ok true)
    (seeds : ∀ id ∈ code.entry.params.val,
      ∃ seed learned, opt.facts.Facts.val installed fi id = ok seed ∧
        candidate.val[id.val]? = some learned ∧ opt.facts.leq seed learned = ok true)
    (reached : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    Nonempty (CheckedActivation code candidate.deref defs.deref state) := by
  have beginReached : ProgramReachable runtime program
      { State.initial ⟨f.mod_atom.val, base⟩ process args with stack := callers } := by
    induction history with
    | entry => exact reached
    | take _ beforeReached _ _ _ ih => exact ih beforeReached
  refine checked_local_activation_history validated verified rows fits edgesFit definitions
    (local_candidate_at_entry known seeds beginReached) ?_ reached history
  intro before after writes active prior beforeReached afterReached transfer observed edge
    opcode found checked adjacent id value scope read
  exact ScopedFacts.commit_checked_instruction verified fits rows edgesFit found link
    active.pc.symm adjacent prior edge transfer observed beforeReached afterReached (fun {_ _} => active.known)
    checked domain builtins returned (fun eq => float active.point.atRow (eq ▸ found)) scope read

end BeamcProofs.Opt.FullPassSound.Fold
