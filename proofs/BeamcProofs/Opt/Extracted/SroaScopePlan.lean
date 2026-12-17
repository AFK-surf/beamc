import BeamcProofs.Opt.Extracted.SroaScopeInstall
/-
  Every program along the production `sroa` pass has unique definitions and
  its instruction and terminator reads in scope at positions.

  A verified function is scope-ready (`verified_scope_ready`), and each
  application keeps the table scope-ready (`AppliedOne.scope_ready`), so
  along the actual plan sequence every program is (`PlanSequence.scope_ready`),
  down to the output of the production pass (`sroa_scope_ready`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions instructionCount)
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-- Every function of the program passes the verifier and fits its counts. -/
def AllVerified (p : ssa.SsaProgram) : Prop :=
  ∀ f ∈ p.functions.val, ssa.verify.verify_code f = ok 0#u8 ∧ instructionCount f.blocks.val < 2 ^ 32 ∧
    ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32

theorem verifier_destinations_dests {x : ssa.SsaInstr} {v : ssa.ValId} (member : v ∈ verifierDestinations x) :
    v ∈ instrDests x := by
  cases x <;> simp_all [verifierDestinations, instrDests]

/-- **A verified function of a lowered program is scope-ready.** -/
theorem verified_scope_ready {p : ssa.SsaProgram} {external : Exports} {source : Program}
    (lowered : program (funIndex := none) p external = some source) (verified : AllVerified p) : AllScopeReady p.functions := by
  intro f member
  obtain ⟨accepted, fits, edgesFit⟩ := verified f member
  obtain ⟨_, code, _, _⟩ := FullPassSound.Gvn.linked_reference_function lowered member
  refine ⟨FullPassSound.Gvn.verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted) fits, fun blk blkMember v defined => ?_,
    verified_pos_scoped code accepted fits edgesFit, verified_pos_term_scoped code accepted fits edgesFit,
    BeamcProofs.Ssa.verify_code_blocks_bound accepted, fun blk blkMember => ?_⟩
  · obtain ⟨params, instrs, _⟩ := VerifyBounds.verify_code_value_bounds accepted blk blkMember
    rcases List.mem_append.mp defined with param | written
    · exact params v param
    · obtain ⟨x, xMember, vIn⟩ := List.mem_flatMap.mp written
      exact (instrs x xMember).1 v (verifier_destinations_dests vIn)
  · have le : blk.instrs.val.length ≤ instructionCount f.blocks.val :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨blk, blkMember, rfl⟩)
    omega

variable {p q : ssa.SsaProgram}

/-- **Every program along the actual plan sequence is scope-ready.** -/
theorem PlanSequence.scope_ready {plans : Slice witness.SroaReturnPlan} {callers : Callers}
    {i : Usize} {s : ssa.SsaProgram} (sequence : PlanSequence plans callers p i s)
    (room : ∀ {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    (start : AllScopeReady p.functions) : AllScopeReady s.functions := by
  induction sequence with
  | initial => exact start
  | @advance i j before after earlier step inc ih =>
    have later := PlanSequence.advance earlier step inc
    cases step with
    | skip same => rw [same]; exact ih
    | apply planAt toFi read _ accepted applied =>
      obtain ⟨candidate⟩ := candidate_sound accepted
      obtain ⟨out⟩ := apply_one_production read candidate applied
      exact out.scope_ready ih (room later).1

/-- **The production `sroa` pass keeps definitions unique, below value
counts, and reads in scope.** For a lowered program whose functions all pass
the verifier, every program along the actual plan sequence, and so the
output, is scope-ready, given room for value ids and functions along it. -/
theorem sroa_scope_ready {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} {source : Program} (lowered : program (funIndex := none) p external = some source)
    (verified : AllVerified p)
    (room : ∀ {callers : Callers} {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t →
      Room t.functions ∧ t.functions.val.length < 2 ^ 32) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {j : Usize} {t : ssa.SsaProgram}, PlanSequence plans callers p j t → AllScopeReady t.functions := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  exact ⟨callers, sequence, fun later => later.scope_ready room (verified_scope_ready lowered verified)⟩

end BeamcProofs.Opt.Extracted.Sroa
