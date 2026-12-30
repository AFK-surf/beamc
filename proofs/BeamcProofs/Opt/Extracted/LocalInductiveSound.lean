import BeamcProofs.Opt.Extracted.LocalInductiveReachability
import BeamcProofs.Opt.Extracted.LocalInductiveMeet

namespace BeamcProofs.Opt.Extracted.LocalInductive

open Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Opt.FactsProofs (V gamma leq_sound)
open BeamcProofs.Spec FullMachine FullSsa
open ProgramSimulation (Steps)

def ClaimsHold (cv : Slice Fact) (observed : Nat → Option V) : Prop :=
  ∀ (slot : Nat) fact value, cv.val[slot]? = some fact → observed slot = some value → gamma fact value

/-- Provenance of a value exposed by a projected execution step. The
projection supplies transfer soundness for actual outputs and soundness of
refinement on the edge that executes. These are the semantic facts needed
in addition to the order comparisons performed by the checker. -/
inductive ValueOrigin (f : ssa.SsaFunction) (lits : Slice ssa.LitNode) (defs : Slice opt.cfg.DefSite)
    (cv : Slice Fact) (rets : Returns) (observed : Nat → Option V) (blockIndex slot : Nat) (value : V) : Prop where
  | preserved : observed slot = some value → ValueOrigin f lits defs cv rets observed blockIndex slot value
  | result {block : ssa.SsaBlock} {index : Nat} {ins : ssa.SsaInstr} :
      f.blocks.val[blockIndex]? = some block → block.instrs.val[index]? = some ins →
      (ClaimsHold cv observed → ∀ (emptyOut : alloc.vec.Vec Fact) (emptyDefs : Values)
        (output : alloc.vec.Vec Fact) (written : Values),
        emptyOut.val = [] → emptyDefs.val = [] → opt.facts.transfer f lits ins cv rets emptyOut = ok output →
        opt.ir.instr_defs ins emptyDefs = ok written → ∃ (q : Nat) (dst : ssa.ValId),
          written.val[q]? = some dst ∧ dst.val = slot ∧ gamma (output.val[q]?.getD .Any) value) →
      ValueOrigin f lits defs cv rets observed blockIndex slot value
  | argument {block target : ssa.SsaBlock} {arms : Arms} {index q : Nat} {arm : U32}
      {destination : ssa.BlockId} {rf : opt.facts.EdgeRefine} {args : Values} {arg param : ssa.ValId} :
      f.blocks.val[blockIndex]? = some block →
      opt.ir.term_arms block.term (alloc.vec.Vec.new (U32 × ssa.BlockId)) = ok arms → arms.val[index]? = some (arm, destination) →
      opt.facts.refine_arm f defs cv block.term arm = ok rf → rf.feasible = true →
      f.blocks.val[destination.val]? = some target → opt.ir.arm_args block.term arm = ok (some args) →
      args.val[q]? = some arg → target.params.val[q]? = some param → param.val = slot →
      (ClaimsHold cv observed → ∀ passed, opt.facts.edge_arg_fact rf cv arg = ok passed → gamma passed value) →
      ValueOrigin f lits defs cv rets observed blockIndex slot value

theorem ValueOrigin.sound {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite}
    {cv : Slice Fact} {rets : Returns} {observed : Nat → Option V} {b slot : Nat} {fact : Fact} {value : V}
    (checked : opt.fold.local_inductive f lits defs cv rets = ok true) (reachable : Reachable f defs cv b)
    (before : ClaimsHold cv observed) (declared : cv.val[slot]? = some fact)
    (origin : ValueOrigin f lits defs cv rets observed b slot value) : gamma fact value := by
  cases origin with
  | preserved same => exact before slot fact value declared same
  | result atBlock atInstr produced =>
    obtain ⟨checkedBlock⟩ := accepted_reachable checked b _ atBlock reachable
    obtain ⟨emptyOut, emptyDefs, output, written, emptyOutEq, emptyDefsEq, transfer, definitions, rows⟩ :=
      checkedBlock.instructions _ _ atInstr
    obtain ⟨q, dst, atDst, eq, sound⟩ := produced before emptyOut emptyDefs output written
      emptyOutEq emptyDefsEq transfer definitions
    obtain ⟨claim, atClaim, order⟩ := rows q dst atDst
    rw [eq, declared] at atClaim
    cases Option.some.inj atClaim
    exact leq_sound _ _ order value sound
  | argument atBlock enumerated atArm refined feasible atTarget readArgs atArg atParam eq delivered =>
    obtain ⟨checkedBlock⟩ := accepted_reachable checked b _ atBlock reachable
    have sameArms := Result.ok_injective (enumerated.symm.trans checkedBlock.enumerated)
    rw [sameArms] at atArm
    obtain ⟨rf, computed, checkedArm⟩ := checkedBlock.edges _ _ atArm
    have sameRefinement := Result.ok_injective (computed.symm.trans refined)
    subst rf
    obtain ⟨actualTarget, args, actualAt, taken, checkedArguments⟩ := checkedArm feasible
    have sameTarget := Option.some.inj (actualAt.symm.trans atTarget)
    subst actualTarget
    have argsEq := Result.ok_injective (taken.symm.trans readArgs)
    obtain ⟨passed, claim, checkedValue, atClaim, order⟩ := checkedArguments _ argsEq _ _ _ atArg atParam
    rw [eq, declared] at atClaim
    cases Option.some.inj atClaim
    exact leq_sound _ _ order value (delivered before passed checkedValue)

/-- The observable slice of a FullSsa execution at a function's sites. -/
structure Observation (World : Type) where
  block : State World → Nat
  value : State World → Nat → Option V

structure StepSite {World : Type} (view : Observation World) (f : ssa.SsaFunction)
    (lits : Slice ssa.LitNode) (defs : Slice opt.cfg.DefSite) (cv : Slice Fact) (rets : Returns)
    (before after : State World) : Prop where
  block : view.block after = view.block before ∨ ∃ row target,
    f.blocks.val[view.block before]? = some row ∧ Successor f defs cv row target ∧ view.block after = target.val
  values : ∀ (slot : Nat) (value : V), view.value after slot = some value →
    ValueOrigin f lits defs cv rets (view.value before) (view.block before) slot value

/-- The checked candidate is an inductive invariant of the linked
FullSsa execution. The entry values and per-operation transfer laws are
supplied by the projection and the validated entry and return facts. -/
theorem execution_sound {World : Type} (runtime : Runtime World) (program : Program)
    (view : Observation World) {f : ssa.SsaFunction} {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite}
    {cv : Slice Fact} {rets : Returns} (checked : opt.fold.local_inductive f lits defs cv rets = ok true)
    (linked : ∀ s t events, step runtime program s = .next events t → StepSite view f lits defs cv rets s t)
    {start finish : State World} {trace : Trace} (run : Steps (step runtime program) start trace finish)
    (entry : view.block start = 0) (initial : ClaimsHold cv (view.value start)) : ClaimsHold cv (view.value finish) := by
  have walk {s t : State World} {trace : Trace} (steps : Steps (step runtime program) s trace t) :
      Reachable f defs cv (view.block s) → ClaimsHold cv (view.value s) → ClaimsHold cv (view.value t) := by
    induction steps with
    | refl => exact fun _ sound => sound
    | next executed _ next =>
      intro reached sound
      have site := linked _ _ _ executed
      apply next
      · rcases site.block with same | ⟨row, target, located, successor, dest⟩
        · rw [same]; exact reached
        · rw [dest]; exact .next reached located successor
      · intro slot fact value declared observed
        exact (site.values slot value observed).sound checked reached sound declared
  exact walk run (entry.symm ▸ Reachable.entry) initial

/-- Meet the actual accepted candidate into the facts for one linked
execution. Other function rows continue to use the original assignment. -/
theorem execution_adopted_facts {World : Type} (runtime : Runtime World) (program : Program)
    (view : Observation World) {input : ssa.SsaProgram} {fi : Usize} {facts out : opt.facts.Facts}
    {accepted : Bool} (adopted : opt.fold.local_fixpoint input fi facts = ok (accepted, out))
    {start finish : State World} {trace : Trace} (run : Steps (step runtime program) start trace finish)
    (entry : view.block start = 0) {assignment : Nat → Nat → Option V}
    (current : assignment fi.val = view.value finish) (original : TableHolds assignment facts.vals)
    (linked : ∀ f defs (candidate : LocalFixpoint.FactRow),
      input.functions.val[fi.val]? = some f → opt.cfg.def_sites f = ok defs →
      opt.fold.local_inductive f input.literals.deref defs.deref candidate.deref facts.rets.deref = ok true →
      ClaimsHold candidate.deref (view.value start) ∧
      ∀ s t events, step runtime program s = .next events t →
        StepSite view f input.literals.deref defs.deref candidate.deref facts.rets.deref s t) :
    TableHolds assignment out.vals := by
  apply adopted_facts_hold adopted original
  intro f defs candidate atFunction defined checked
  obtain ⟨initialized, sites⟩ := linked f defs candidate atFunction defined checked
  have safe := execution_sound runtime program view checked sites run entry initialized
  intro slot fact value declared observed
  rw [current] at observed
  exact safe slot fact value (by simpa [alloc.vec.Vec.deref, Slice.from_val] using declared) observed

end BeamcProofs.Opt.Extracted.LocalInductive
