import BeamcProofs.Opt.FullPassSound.Fold.LocalFacts
import BeamcProofs.Opt.FullPassSound.Fold.CheckedActivation
import BeamcProofs.Opt.FullPassSound.Fold.CheckedClaims

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc operand slot)
open FactsCheckProofs (EdgesOK EdgeOK argFact armArgs)
open BeamcProofs.Ssa (bind_eq_ok push_ok)

private theorem local_arm_edge_ok {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {defs : Slice opt.cfg.DefSite} {table : Slice witness.ValFact} {source : ssa.SsaTerm}
    {arm : U32} {destination : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} {translated : Edge}
    (checked : LocalArmFacts f defs table source arm destination)
    (edge : CoreToFullSsa.edge f base entry destination args.val = some translated)
    (read : opt.ir.arm_args source arm = ok (some args))
    (same : armArgs source arm = args.val) :
    ∃ refined, opt.facts.refine_arm f defs table source arm = ok refined ∧
      (refined.feasible = true → EdgeOK f destination.val (armArgs source arm) (some refined) table) := by
  obtain ⟨refined, calculated, claims⟩ := checked
  refine ⟨refined, calculated, ?_⟩
  intro feasible
  obtain ⟨row, rowAt, width, _⟩ := Licm.reference_edge_exists edge
  rw [same]
  refine ⟨row, rowAt, width, ?_⟩
  intro index hasArg hasParam
  exact claims feasible rowAt read (List.getElem?_eq_getElem hasArg) (List.getElem?_eq_getElem hasParam)

/-- The checker covers the exact refined arguments. The lowering check
supplies the target row and the required equality of argument counts. -/
theorem LocalBlockFacts.edges_ok {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {term : Term}
    {lits : Slice ssa.LitNode} {defs : Slice opt.cfg.DefSite} {values : Slice witness.ValFact}
    {returns : Slice (alloc.vec.Vec witness.ValFact)} {block : ssa.SsaBlock}
    (checked : LocalBlockFacts f lits defs values returns block)
    (lowered : CoreToFullSsa.term f base entry resolve block.term link = some term) :
    EdgesOK f defs values block.term := by
  obtain ⟨arms, enumerated, verified⟩ := checked.arms
  refine ⟨arms, enumerated, ?_⟩
  intro index inside
  let selected := arms.val[index]
  have atIndex : arms.val[index]? = some selected := List.getElem?_eq_getElem inside
  have sem : LocalArmFacts f defs values block.term selected.1 selected.2 := verified atIndex
  have member := List.mem_of_getElem? atIndex
  change ∃ refined, opt.facts.refine_arm f defs values block.term selected.1 = ok refined ∧
    (refined.feasible = true → EdgeOK f selected.2.val (armArgs block.term selected.1) (some refined) values)
  clear checked verified atIndex
  cases original : block.term
  case Jump destination args =>
    rw [original] at enumerated
    have code : arms.val = [(opt.ir.ARM_JUMP, destination)] := push_ok _ _ _ enumerated
    have same := List.mem_singleton.mp (code ▸ member)
    rw [same, original] at sem
    rw [same]
    rw [original] at lowered
    obtain ⟨jump, read, _⟩ := Option.bind_eq_some_iff.mp lowered
    exact local_arm_edge_ok sem read (by simp [opt.ir.arm_args]) (by simp [armArgs])
  case Branch condition yes yesArgs no noArgs =>
    rw [original] at enumerated
    simp only [opt.ir.term_arms, bind_eq_ok] at enumerated
    obtain ⟨first, added, appended⟩ := enumerated
    have code : arms.val = [(opt.ir.ARM_THEN, yes), (opt.ir.ARM_ELSE, no)] := by
      rw [push_ok _ _ _ appended, push_ok _ _ _ added]
      rfl
    rw [original] at lowered
    obtain ⟨left, right, yesEdge, noEdge, _⟩ := lower_reference_branch lowered
    have branches : selected = (opt.ir.ARM_THEN, yes) ∨ selected = (opt.ir.ARM_ELSE, no) := by
      rw [code] at member
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using member
    rcases branches with selectedThen | selectedElse
    · rw [selectedThen, original] at sem
      rw [selectedThen]
      exact local_arm_edge_ok sem yesEdge (by simp [opt.ir.arm_args]) (by simp [armArgs])
    · rw [selectedElse, original] at sem
      rw [selectedElse]
      have other : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
        intro equal
        have values := congrArg (fun word : U32 => word.val) equal
        simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN] at values
      exact local_arm_edge_ok sem noEdge (by simp [opt.ir.arm_args, other]) (by simp [armArgs, other])
  case Switch => rw [original] at lowered; cases lowered
  all_goals
    rw [original] at enumerated
    have empty : arms.val = [] := by cases Result.ok_injective enumerated; rfl
    exact (List.not_mem_nil (empty ▸ member)).elim

/-- Advance the local candidate on an actual step using its checked row.
Successful instruction results supply the only sequential obligation. -/
theorem CheckedActivation.move_local
    {core : ssa.SsaProgram} {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {before after : State World} {writes : List Nat} {process : Process World}
    {args : List FullVal} {callers : List Continuation}
    {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {returns : Slice (alloc.vec.Vec witness.ValFact)}
    (active : CheckedActivation code candidate.deref defs.deref before)
    (validated : opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref returns = ok true)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    (history : ReferenceRun code.cfg runtime program process args callers before)
    (edge : code.cfg.edge before.frame.point.pc after.frame.point.pc writes)
    (transfer : ReferenceTransfer runtime program before after writes)
    (commits : ∀ {opcode : ssa.SsaInstr},
      active.point.block.instrs.val[active.point.column]? = some opcode →
      LocalDefinitionFacts f core.literals.deref candidate.deref returns opcode →
      after.frame.point.pc = active.point.pc base + 1 →
      ScopedFacts code candidate.deref after.frame.point.pc after.frame.regs) :
    Nonempty (CheckedActivation code candidate.deref defs.deref after) := by
  have checks := local_inductive_checks_reached_blocks validated active.point.atRow active.executable
  obtain ⟨_, _, term⟩ := code.terminator_at active.point.atRow
  exact active.move_with_checks verified rows fits edgesFit definitions (checks.edges_ok term)
    history edge transfer (fun {_} atOpcode adjacent {_ _} scope read =>
      commits atOpcode (checks.instructions atOpcode) adjacent scope read)

/-- For an ordinary instruction the local and interprocedural checkers
make the same destination comparison. Calls have their own argument and
return obligations and are handled by their checked transitions. -/
theorem LocalDefinitionFacts.instruction_ok {core : ssa.SsaProgram} {facts : opt.facts.Facts}
    {f : ssa.SsaFunction} {fi : Usize} {values : alloc.vec.Vec witness.ValFact}
    {opcode : ssa.SsaInstr}
    (atFunction : core.functions.val[fi.val]? = some f)
    (table : facts.vals.val[fi.val]? = some values)
    (checked : LocalDefinitionFacts f core.literals.deref values.deref facts.rets.deref opcode)
    (ordinary : ∀ dsts callee args fail, opcode ≠ .CallDirect dsts callee args fail) :
    FactsCheckProofs.InstrOK core fi.val opcode facts := by
  obtain ⟨out, dsts, transferred, defined, certified⟩ := checked
  refine ⟨f, values, out, dsts, atFunction, table, transferred, defined, ?_, ?_⟩
  · intro _ index inside
    have claim := certified (List.getElem?_eq_getElem inside)
    simpa only [FactsCheckProofs.deref_val] using claim
  · intro dsts callee args fail actual _ _
    exact (ordinary dsts callee args fail actual).elim

/-- A local candidate can justify an informative raw arithmetic claim
only by checking the same production range as the witness checker. -/
theorem LocalDefinitionFacts.arithmetic_range {f : ssa.SsaFunction}
    {lits : Slice ssa.LitNode} {values : Slice witness.ValFact}
    {returns : Slice (alloc.vec.Vec witness.ValFact)} {op : I64Op}
    {dst lhs rhs : ssa.ValId} {left right claim : witness.ValFact}
    (checked : LocalDefinitionFacts f lits values returns (arithmeticInstruction op dst lhs rhs))
    (atLeft : opt.facts.get values lhs = ok left)
    (atRight : opt.facts.get values rhs = ok right)
    (atClaim : opt.facts.get values dst = ok claim)
    (useful : claim ≠ .Any) :
    ∃ range, opt.facts.arith_proven_small (i64ArithmeticCode op) left right = ok (some range) := by
  obtain ⟨out, destinations, transferred, defines, checked⟩ := checked
  have onlyDestination : destinations.val = [dst] := by cases op <;> exact push_ok _ _ _ defines
  have atDestination : destinations.val[0]? = some dst := by rw [onlyDestination]; rfl
  have used := checked atDestination
  rw [FactsCheckProofs.get_eq] at atClaim
  rw [Result.ok_injective atClaim] at used
  exact arithmetic_range_of_transfer transferred atLeft atRight used useful

/-- Local checking covers every row of a reachable history. Entry facts
and actual instruction commits are carried through the same scoped
invariant used by the interprocedural checker. -/
theorem checked_local_activation_history
    {core : ssa.SsaProgram} {program : Program} {f : ssa.SsaFunction}
    {base : Nat} {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
    {candidate : alloc.vec.Vec witness.ValFact} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {returns : Slice (alloc.vec.Vec witness.ValFact)}
    (validated : opt.fold.local_inductive f core.literals.deref defs.deref candidate.deref returns = ok true)
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : f.blocks.val.length ≤ 2 ^ 32)
    (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (definitions : opt.cfg.def_sites f = ok defs)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (entry : ScopedFacts code candidate.deref base
      (State.initial ⟨f.mod_atom.val, base⟩ process args).frame.regs)
    (commits : ∀ {before after : State World} {writes : List Nat}
      (active : CheckedActivation code candidate.deref defs.deref before),
      ReachableReferenceRun code.cfg runtime program process args callers before →
      ProgramReachable runtime program before →
      ReferenceTransfer runtime program before after writes →
      ReferenceBuiltinTransition runtime program before after →
      code.cfg.edge before.frame.point.pc after.frame.point.pc writes →
      ∀ {opcode : ssa.SsaInstr},
        active.point.block.instrs.val[active.point.column]? = some opcode →
        LocalDefinitionFacts f core.literals.deref candidate.deref returns opcode →
        after.frame.point.pc = active.point.pc base + 1 →
        ScopedFacts code candidate.deref after.frame.point.pc after.frame.regs)
    (history : ReachableReferenceRun code.cfg runtime program process args callers state) :
    Nonempty (CheckedActivation code candidate.deref defs.deref state) := by
  induction history with
  | entry => exact CheckedActivation.entry entry callers
  | take prior reached transfer observed edge ih =>
    obtain ⟨active⟩ := ih
    exact active.move_local validated verified rows fits edgesFit definitions prior.run edge transfer
      (fun {_} atOpcode checked adjacent {_ _} scope read =>
        commits active prior reached transfer observed edge atOpcode checked adjacent scope read)

end BeamcProofs.Opt.FullPassSound.Fold
