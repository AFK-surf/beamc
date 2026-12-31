import BeamcProofs.Opt.Extracted.SroaScopePlan
import BeamcProofs.Opt.Extracted.SinkWindow
/-
  A dropped projection's destination holds the projected element.

  In a reachable activation of a caller, consider the call that defines a
  tuple and a projection of it. The projection's site does not dominate the
  call: the call's site dominates the projection, which reads the tuple, and
  two positions dominating each other are equal (`TupleSite.call_avoids`). So
  wherever a run has executed the call without the projection since, there is
  an entry path to its position avoiding the projection's site. Otherwise the
  projection ran after the call, and neither register has been written since
  (`TupleSite.fresh_history`). At a position the projection's site dominates,
  the destination therefore holds the element of the tuple
  (`TupleSite.forwarded_value`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open SinkLayout (UniqueDefs Defines)

variable {World : Type}

/-- Positions dominating each other from a reached one are equal. -/
theorem pdom_antisymm {g : ssa.SsaFunction} {a y : Pos} (reached : PReach g y) (forward : PDom g a y)
    (backward : PDom g y a) : a = y := by
  by_contra different
  have avoids := strict_dominator_prefix different reached forward
  rcases backward with root | blocked
  · rcases forward with root' | blocked'
    · exact different (root'.trans root.symm)
    · exact blocked' (root ▸ (Relation.ReflTransGen.refl : PathAvoids (PosEdge g) a (0, 0) (0, 0)))
  · exact blocked avoids

/-- A projection reads its tuple through the tuple's register. -/
theorem tuple_get_step {runtime : Runtime World} {program : Program} {s first : State World} {trace : Trace}
    {index : Nat} {input : Operand} {dst : Nat}
    (code : (program.blocks s.currentModule)[s.frame.point.pc]? = some (.prim ⟨.tupleGet index, [input], [dst], none⟩))
    (takes : ssaLocalStep runtime program s = .next trace first) :
    ∃ elements value, input.read s.frame.regs = some (.tuple elements) ∧ elements[index]? = some value ∧
      first = s.advance.withRegs (s.frame.regs.write dst value) := by
  obtain ⟨full, _, _, _⟩ := scopedStep_next.mp takes
  change (match (program.blocks s.currentModule)[s.frame.point.pc]? with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _ at full
  rw [code] at full
  cases readInput : input.read s.frame.regs with
  | none => simp [exec, execPrim, readInput] at full
  | some read =>
    cases read
    case tuple elements =>
      cases element : elements[index]? with
      | none =>
        simp [exec, execPrim, readInput, Prim.eval, element] at full
      | some value =>
        refine ⟨elements, value, rfl, element, ?_⟩
        have eval : Prim.eval runtime s.currentModule s.process (.tupleGet index) [.tuple elements] =
            .values [value] s.process := by
          change (match elements[index]? with
            | some selected => PrimOutcome.values [selected] s.process []
            | none => .malformed) = _
          rw [element]
        simp [exec, execPrim, readInput, eval, bindResults, State.withRegs, State.advance] at full
        rw [← full.2]
        rfl
    all_goals simp [exec, execPrim, readInput, Prim.eval] at full

section Program

variable {program : Program} {f : ssa.SsaFunction} {base : Nat} (code : ReferenceFunctionCode program f base)

/-- The PC of a position. -/
abbrev posPc (f : ssa.SsaFunction) (base : Nat) (u : Pos) : Nat := blockPc f base u.1 + u.2

include code in
/-- **A reference edge is a position edge**, writing only values defined by
the instruction it leaves or parameters of the row it enters. -/
theorem cfg_pos {p q : Nat} {writes : List Nat} (inside : code.cfg.contains p) (edge : code.cfg.edge p q writes) :
    ∃ u w, Valid f u ∧ Valid f w ∧ p = posPc f base u ∧ q = posPc f base w ∧ PosEdge f u w ∧
      (∀ x, (∃ blk, f.blocks.val[u.1]? = some blk ∧ blk.instrs.val[u.2]? = some x) →
        w = (u.1, u.2 + 1) → writes = (verifierDestinations x).map (CoreToFullSsa.slot code.entry.params.val)) ∧
      ∀ v, CoreToFullSsa.slot code.entry.params.val v ∈ writes →
        (∃ blk x, f.blocks.val[u.1]? = some blk ∧ blk.instrs.val[u.2]? = some x ∧ v ∈ verifierDestinations x ∧
          w = (u.1, u.2 + 1)) ∨
        (∃ blk, f.blocks.val[w.1]? = some blk ∧ v ∈ blk.params.val) := by
  have notSlot {v : ssa.ValId} {list : List ssa.ValId}
      (member : CoreToFullSsa.slot code.entry.params.val v ∈ list.map (CoreToFullSsa.slot code.entry.params.val)) :
      v ∈ list := by
    obtain ⟨w, wIn, same⟩ := List.mem_map.mp member
    exact CoreToFullSsa.slot_injective _ same ▸ wIn
  rcases SinkLayout.edge_shape code inside edge with
    ⟨row, col, blk, instr, rowAt, colAt, position, ⟨advance, wrote⟩ | ⟨target, exit, within, landed, wrote⟩⟩ |
    ⟨row, blk, rowAt, position, id, member, tblk, targetAt, landed, wrote, notSwitch⟩
  · have colInside := (List.getElem?_eq_some_iff.mp colAt).1
    have inside' := (List.getElem?_eq_some_iff.mp rowAt).1
    have blkIs := (List.getElem?_eq_some_iff.mp rowAt).2
    refine ⟨(row, col), (row, col + 1), ⟨inside', by simp only; rw [blkIs]; omega⟩,
      ⟨inside', by simp only; rw [blkIs]; omega⟩, position, by rw [advance, position]; rfl,
      ⟨blk, rowAt, .inl ⟨colInside, rfl⟩⟩, fun x ⟨blk', at', atX⟩ _ => ?_, fun v member => ?_⟩
    · rw [rowAt] at at'
      cases Option.some.inj at'
      rw [colAt] at atX
      cases Option.some.inj atX
      exact wrote
    · rw [wrote] at member
      exact .inl ⟨blk, instr, rowAt, colAt, notSlot member, rfl⟩
  · have colInside := (List.getElem?_eq_some_iff.mp colAt).1
    have inside' := (List.getElem?_eq_some_iff.mp rowAt).1
    have blkIs := (List.getElem?_eq_some_iff.mp rowAt).2
    refine ⟨(row, col), (target.val, 0), ⟨inside', by simp only; rw [blkIs]; omega⟩,
      ⟨within, Nat.zero_le _⟩, position, by rw [landed]; rfl,
      ⟨blk, rowAt, .inr (.inl ⟨instr, target, colAt, exit, rfl, within⟩)⟩, fun _ _ same => ?_, fun v member => ?_⟩
    · simp at same
    · rw [wrote] at member
      cases member
  · have inside' := (List.getElem?_eq_some_iff.mp rowAt).1
    have blkIs := (List.getElem?_eq_some_iff.mp rowAt).2
    have targetInside := (List.getElem?_eq_some_iff.mp targetAt).1
    refine ⟨(row, blk.instrs.val.length), (id.val, 0), ⟨inside', by simp only; rw [blkIs]⟩,
      ⟨targetInside, Nat.zero_le _⟩, position, by rw [landed]; rfl,
      ⟨blk, rowAt, .inr (.inr ⟨rfl, SinkLayout.termTargets_arms member notSwitch, rfl, targetInside⟩)⟩,
      fun x ⟨blk', at', atX⟩ _ => ?_, fun v member => ?_⟩
    · rw [rowAt] at at'
      cases Option.some.inj at'
      have := (List.getElem?_eq_some_iff.mp atX).1
      simp only at this
      omega
    · rw [wrote] at member
      exact .inr ⟨tblk, targetAt, notSlot member⟩

theorem pos_pc_inj {u w : Pos} (uValid : Valid f u) (wValid : Valid f w)
    (same : posPc f base u = posPc f base w) : u = w := by
  obtain ⟨uInside, uWithin⟩ := uValid
  obtain ⟨wInside, wWithin⟩ := wValid
  obtain ⟨rows, offsets⟩ := position_eq f base uInside wInside uWithin wWithin same
  exact Prod.ext rows offsets

end Program

section Call

/-- A call defining a single tuple, and a projection of it. -/
structure TupleSite (g : ssa.SsaFunction) (t d : ssa.ValId) (index : U32) where
  callRow : Nat
  callCol : Nat
  callBlock : ssa.SsaBlock
  callAt : g.blocks.val[callRow]? = some callBlock
  call : ssa.SsaInstr
  callInstr : callBlock.instrs.val[callCol]? = some call
  single : ∃ ids callee args fail, call = .CallDirect ids callee args fail ∧ ids.val = [t]
  getRow : Nat
  getCol : Nat
  getBlock : ssa.SsaBlock
  getAt : g.blocks.val[getRow]? = some getBlock
  getInstr : getBlock.instrs.val[getCol]? = some (.TupleGet d t index)

variable {g : ssa.SsaFunction} {t d : ssa.ValId} {i : U32} (site : TupleSite g t d i)
include site

theorem TupleSite.defines_call : Defines g t site.callRow (some site.callCol) := by
  obtain ⟨ids, callee, args, fail, shape, one⟩ := site.single
  exact ⟨site.callBlock, site.call, site.callAt, site.callInstr, by simp [shape, verifierDestinations, one]⟩

theorem TupleSite.defines_get : Defines g d site.getRow (some site.getCol) :=
  ⟨site.getBlock, _, site.getAt, site.getInstr, by simp [verifierDestinations]⟩

/-- **The projection's site does not dominate the call.** -/
theorem TupleSite.call_avoids (unique : UniqueDefs g) (inScope : PScoped g)
    (reached : PReach g (site.callRow, site.callCol)) :
    PathAvoids (PosEdge g) (site.getRow, site.getCol + 1) (0, 0) (site.callRow, site.callCol) := by
  have atBg := site.getAt
  have atKg := site.getInstr
  by_contra notAvoids
  have dominates : PDom g (site.getRow, site.getCol + 1) (site.callRow, site.callCol) := .inr notAvoids
  have reachedG : PReach g (site.getRow, site.getCol) := (reached.of_dom dominates).pred
  obtain ⟨usG, listedG, valG⟩ := tuple_get_uses d t i
  obtain ⟨b', p', definesT, domT⟩ :=
    inScope site.getRow site.getBlock atBg site.getCol _ usG atKg reachedG listedG t (by rw [valG]; simp)
  obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique definesT site.defines_call
  subst sameB sameP
  have callDom : PDom g (site.callRow, site.callCol + 1) (site.getRow, site.getCol + 1) := dom_succ domT
  have tgDom : PDom g (site.getRow, site.getCol + 1) (site.callRow, site.callCol + 1) := dom_succ dominates
  have same := pdom_antisymm (reached.of_dom dominates) callDom tgDom
  simp only [Prod.mk.injEq] at same
  obtain ⟨sameRow, sameK⟩ := same
  have kIs : site.getCol = site.callCol := by omega
  rw [← sameRow, site.callAt] at atBg
  have sameBlock := Option.some.inj atBg
  rw [← sameBlock, kIs, site.callInstr] at atKg
  obtain ⟨ids, callee, args, fail, shape, _⟩ := site.single
  rw [shape] at atKg
  cases Option.some.inj atKg

/-- The destination holds the element of the tuple. -/
def Fresh (entry : List ssa.ValId) (t d : ssa.ValId) (index : Nat) (regs : RegFile) : Prop :=
  ∃ elements value, regs (CoreToFullSsa.slot entry t) = some (.tuple elements) ∧ elements[index]? = some value ∧
    regs (CoreToFullSsa.slot entry d) = some value

theorem TupleSite.tuple_ne (unique : UniqueDefs g) : t ≠ d := by
  intro same
  subst same
  obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique site.defines_get site.defines_call
  have atKg := site.getInstr
  have atBg := site.getAt
  rw [sameB, site.callAt] at atBg
  have sameBlock := Option.some.inj atBg
  rw [← sameBlock, show site.getCol = site.callCol from Option.some.inj sameP, site.callInstr] at atKg
  obtain ⟨ids, callee, args, fail, shape, _⟩ := site.single
  rw [shape] at atKg
  cases Option.some.inj atKg

/-- **A run has projected the latest tuple, or has a way around the
projection.** In a reference activation, at every position either the
destination holds the element of the tuple, or some entry path to the
position avoids the projection's site. -/
theorem TupleSite.fresh_history (unique : UniqueDefs g) (inScope : PScoped g)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program g base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state) :
    ∃ u, Valid g u ∧ state.frame.point.pc = posPc g base u ∧ PReach g u ∧
      (Fresh code.entry.params.val t d i.val state.frame.regs ∨
        PathAvoids (PosEdge g) (site.getRow, site.getCol + 1) (0, 0) u) := by
  have atBg := site.getAt
  have atKg := site.getInstr
  have kgInside := (List.getElem?_eq_some_iff.mp atKg).1
  have tupleNotD := site.tuple_ne unique
  induction run with
  | entry =>
    obtain ⟨zeroBlk, zeroAt⟩ : ∃ blk, g.blocks.val[0]? = some blk := by
      have head := code.entryRead
      rw [List.head?_eq_getElem?] at head
      exact ⟨_, head⟩
    refine ⟨(0, 0), ⟨(List.getElem?_eq_some_iff.mp zeroAt).1, Nat.zero_le _⟩, ?_, .refl, .inr .refl⟩
    change base = blockPc g base 0 + 0
    simp [blockPc]
  | @take before after writes earlier transfer edge ih =>
    obtain ⟨u, uValid, uPc, uReach, inv⟩ := ih
    have inside := earlier.functionRun.inFunction code.closed
    obtain ⟨u0, w, u0Valid, wValid, pIs, qIs, posEdge, _, writesFrom⟩ := cfg_pos code inside edge
    obtain rfl := pos_pc_inj u0Valid uValid (pIs.symm.trans uPc)
    refine ⟨w, wValid, qIs, uReach.tail posEdge, ?_⟩
    by_cases atTg : u0 = (site.getRow, site.getCol)
    · -- the projection runs
      subst atTg
      left
      have moduleAt : before.currentModule = g.mod_atom.val := earlier.functionRun.inModule
      obtain ⟨actual, read, located⟩ := code.instruction_location inside
      have lowered : actual = .prim ⟨.tupleGet i.val, [CoreToFullSsa.operand code.entry.params.val t],
          [CoreToFullSsa.slot code.entry.params.val d], none⟩ := by
        cases located with
        | instruction row col blk instr actual rowAt colAt position lowered =>
          have colInside := (List.getElem?_eq_some_iff.mp colAt).1
          obtain ⟨rfl, rfl⟩ := SinkLayout.pc_eq (base := base) rowAt atBg (Nat.le_of_lt colInside)
            (Nat.le_of_lt kgInside) (position.symm.trans uPc)
          rw [atBg] at rowAt
          cases Option.some.inj rowAt
          rw [atKg] at colAt
          cases Option.some.inj colAt
          exact (Option.some.inj lowered).symm
        | terminator row blk term rowAt position lowered =>
          obtain ⟨rfl, same⟩ := SinkLayout.pc_eq (base := base) rowAt atBg (Nat.le_refl _)
            (Nat.le_of_lt kgInside) (position.symm.trans uPc)
          rw [atBg] at rowAt
          cases Option.some.inj rowAt
          omega
      subst lowered
      obtain ⟨trace, _, step⟩ := transfer.localStepAt (by rw [moduleAt]; exact read) rfl
      obtain ⟨elements, value, tupleRead, element, rfl⟩ := tuple_get_step (by rw [moduleAt]; exact read) step
      refine ⟨elements, value, ?_, element, ?_⟩
      · change (before.frame.regs.write (CoreToFullSsa.slot code.entry.params.val d) value)
          (CoreToFullSsa.slot code.entry.params.val t) = _
        have different : CoreToFullSsa.slot code.entry.params.val d ≠ CoreToFullSsa.slot code.entry.params.val t :=
          fun same => tupleNotD (CoreToFullSsa.slot_injective _ same).symm
        simp only [RegFile.write, different, ite_false]
        exact tupleRead
      · change (before.frame.regs.write (CoreToFullSsa.slot code.entry.params.val d) value)
          (CoreToFullSsa.slot code.entry.params.val d) = _
        simp [RegFile.write]
    · by_cases atCall : u0 = (site.callRow, site.callCol)
      · -- the call runs
        subst atCall
        right
        refine (site.call_avoids unique inScope uReach).tail ⟨posEdge, fun same => ?_⟩
        subst same
        exact atTg posEdge.into_inner.1
      · -- neither writes the tuple or the destination
        have notWritten : ∀ v, (v = t ∨ v = d) → CoreToFullSsa.slot code.entry.params.val v ∉ writes := by
          intro v which member
          rcases writesFrom v member with ⟨blk, x, at_, atX, vIn, _⟩ | ⟨blk, at_, param⟩
          · have defines : Defines g v u0.1 (some u0.2) := ⟨blk, x, at_, atX, vIn⟩
            rcases which with rfl | rfl
            · obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique defines site.defines_call
              exact atCall (Prod.ext sameB (Option.some.inj sameP))
            · obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique defines site.defines_get
              exact atTg (Prod.ext sameB (Option.some.inj sameP))
          · have defines : Defines g v w.1 none := ⟨blk, at_, param⟩
            rcases which with rfl | rfl
            · cases (SinkLayout.Defines.unique unique defines site.defines_call).2
            · cases (SinkLayout.Defines.unique unique defines site.defines_get).2
        have keepT := transfer.registers.registers.unchanged _ (notWritten t (.inl rfl))
        have keepD := transfer.registers.registers.unchanged _ (notWritten d (.inr rfl))
        rcases inv with ⟨elements, value, tupleAt, element, dAt⟩ | avoids
        · exact .inl ⟨elements, value, keepT.trans tupleAt, element, keepD.trans dAt⟩
        · refine .inr (avoids.tail ⟨posEdge, fun same => ?_⟩)
          subst same
          exact atTg posEdge.into_inner.1

/-- **A projection's destination holds the element of the latest tuple**
wherever it is in scope at the position of a reference activation. -/
theorem TupleSite.forwarded_value (unique : UniqueDefs g) (inScope : PScoped g)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program g base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    {u : Pos} (uValid : Valid g u) (atPc : state.frame.point.pc = posPc g base u)
    (defined : PDefBefore g d u) :
    Fresh code.entry.params.val t d i.val state.frame.regs := by
  obtain ⟨u', u'Valid, pcIs, _, inv⟩ := site.fresh_history unique inScope code run
  obtain rfl := pos_pc_inj u'Valid uValid (pcIs.symm.trans atPc)
  rcases inv with fresh | avoids
  · exact fresh
  · exfalso
    obtain ⟨b', p, defines, dom⟩ := defined
    obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique defines site.defines_get
    subst sameB sameP
    rcases dom with root | blocked
    · simp [Sroa.site] at root
    · exact blocked avoids

end Call

/-- **Along the production `sroa` pass, projections hold the elements of
their latest tuples.** For a lowered input whose functions all pass the
verifier, in every program along the actual plan sequence, every reference
activation of a function holds, wherever a projection's destination is in
scope at positions, the projected element of the tuple its call returned
last. -/
theorem sroa_forwarded_values {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) p external = some source)
    (verified : AllVerified p)
    (room : ∀ {callers : Callers} {j : Usize} {s : ssa.SsaProgram}, PlanSequence plans callers p j s →
      Room s.functions ∧ s.functions.val.length < 2 ^ 32) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {j : Usize} {s : ssa.SsaProgram}, PlanSequence plans callers p j s →
        ∀ {g : ssa.SsaFunction} {t d : ssa.ValId} {i : U32}, g ∈ s.functions.val → TupleSite g t d i →
        ∀ {program : Program} {base : Nat} (code : ReferenceFunctionCode program g base)
          {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
          {state : State World}, ReferenceRun code.cfg runtime program process args callers state →
        ∀ {u : Pos}, Valid g u → state.frame.point.pc = posPc g base u → PDefBefore g d u →
          Fresh code.entry.params.val t d i.val state.frame.regs := by
  obtain ⟨callers, sequence, ready⟩ := sroa_scope_ready run lowered verified room
  refine ⟨callers, sequence, ?_⟩
  intro j s later g t d i member site program base code runtime process args callers' state reference u uValid atPc
    defined
  obtain ⟨unique, _, inScope, _, _⟩ := ready later _ member
  exact site.forwarded_value unique inScope code reference uValid atPc defined

end BeamcProofs.Opt.Extracted.Sroa
