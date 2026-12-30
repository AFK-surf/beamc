import BeamcProofs.Opt.Extracted.SroaForwarded
/-
  A returned tuple holds the current values of its constructor's operands.

  In a reachable activation, consider a tuple constructor `t = MakeTuple es`.
  Each operand's definition dominates the constructor, which reads it. The
  constructor's site therefore does not dominate an operand's site: the two
  would dominate each other and be equal, but the constructor defines only
  `t`, which is not among its operands (`BuildSite.operand_avoids`). So
  whenever a run writes an operand, there is an entry path to its position
  avoiding the constructor's site. Otherwise the constructor ran after the
  latest write of every operand, and `t` holds their tuple
  (`BuildSite.built_history`). Where the constructor's site dominates a
  position, the second case remains (`BuildSite.built_value`). At a
  converted return of the original this is the worker's return window
  (`AppliedOne.return_window`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open SinkLayout (UniqueDefs Defines)

variable {World : Type}

theorem make_tuple_step {runtime : Runtime World} {program : Program} {s first : State World} {trace : Trace}
    {operands : List Operand} {dst : Nat}
    (code : (program.blocks s.currentModule)[s.frame.point.pc]? = some (.prim ⟨.makeTuple, operands, [dst], none⟩))
    (takes : ssaLocalStep runtime program s = .next trace first) :
    ∃ elements, operands.mapM (Operand.read s.frame.regs) = some elements ∧
      first = s.advance.withRegs (s.frame.regs.write dst (.tuple elements)) := by
  obtain ⟨full, _, _, _⟩ := scopedStep_next.mp takes
  change (match (program.blocks s.currentModule)[s.frame.point.pc]? with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _ at full
  rw [code] at full
  cases readArgs : operands.mapM (Operand.read s.frame.regs) with
  | none => simp [exec, execPrim, readArgs] at full
  | some elements =>
    refine ⟨elements, rfl, ?_⟩
    have eval : Prim.eval runtime s.currentModule s.process .makeTuple elements =
        .values [.tuple elements] s.process := rfl
    simp [exec, execPrim, readArgs, eval, bindResults, State.withRegs, State.advance] at full
    rw [← full.2]
    rfl

theorem read_operands (entry : List ssa.ValId) (regs : RegFile) (values : List ssa.ValId) :
    (values.map (CoreToFullSsa.operand entry)).mapM (Operand.read regs) =
      values.mapM fun v => regs (CoreToFullSsa.slot entry v) := by
  induction values with
  | nil => rfl
  | cons v rest ih => simp only [List.map_cons, List.mapM_cons, ih]; rfl

theorem mapM_congr_mem {α β : Type} {f h : α → Option β} {items : List α} (same : ∀ a ∈ items, f a = h a) :
    items.mapM f = items.mapM h := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, same a List.mem_cons_self,
      ih (fun b member => same b (List.mem_cons_of_mem _ member))]

/-- The operands' slots hold values whose tuple `t` holds. -/
def Built (entry : List ssa.ValId) (t : ssa.ValId) (elems : List ssa.ValId) (regs : RegFile) : Prop :=
  ∃ values, elems.mapM (fun v => regs (CoreToFullSsa.slot entry v)) = some values ∧
    regs (CoreToFullSsa.slot entry t) = some (.tuple values)

/-- A tuple constructor of a function. -/
structure BuildSite (g : ssa.SsaFunction) (t : ssa.ValId) (elems : alloc.vec.Vec ssa.ValId) where
  row : Nat
  col : Nat
  block : ssa.SsaBlock
  stack : Bool
  at_ : g.blocks.val[row]? = some block
  instr : block.instrs.val[col]? = some (.MakeTuple t elems stack)

section Build

variable {g : ssa.SsaFunction} {t : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} (site : BuildSite g t elems)
include site

theorem BuildSite.defines : Defines g t site.row (some site.col) :=
  ⟨site.block, _, site.at_, site.instr, by simp [verifierDestinations]⟩

/-- Only `t` is defined at the constructor. -/
theorem BuildSite.defines_only {v : ssa.ValId} (defines : Defines g v site.row (some site.col)) : v = t := by
  obtain ⟨blk, x, at_, atX, vIn⟩ := defines
  rw [site.at_] at at_
  cases Option.some.inj at_
  rw [site.instr] at atX
  cases Option.some.inj atX
  simpa [verifierDestinations] using vIn

/-- Each operand's definition dominates the constructor, which reads it. -/
theorem BuildSite.operand_dom (inScope : PScoped g) (reached : PReach g (site.row, site.col))
    {v : ssa.ValId} (member : v ∈ elems.val) :
    ∃ b p, Defines g v b p ∧ PDom g (b, Sroa.site p) (site.row, site.col) := by
  obtain ⟨us, listed, val⟩ := push_all_new elems
  exact inScope site.row site.block site.at_ site.col _ us site.instr reached
    (by simp only [opt.ir.instr_uses]; exact listed) v (by rw [val]; exact member)

/-- The constructor does not read its own result. -/
theorem BuildSite.not_operand (unique : UniqueDefs g) (inScope : PScoped g) (reached : PReach g (site.row, site.col)) :
    t ∉ elems.val := by
  intro member
  obtain ⟨b, p, defines, dom⟩ := site.operand_dom inScope reached member
  obtain ⟨rfl, rfl⟩ := SinkLayout.Defines.unique unique defines site.defines
  have back : PDom g (site.row, site.col) (site.row, site.col + 1) := dom_pred
  have same := pdom_antisymm reached dom back
  simp [Sroa.site] at same

/-- **The constructor's site does not dominate an operand's site.** -/
theorem BuildSite.operand_avoids (unique : UniqueDefs g) (inScope : PScoped g)
    {v : ssa.ValId} (member : v ∈ elems.val) {b : Nat} {p : Option Nat} (defines : Defines g v b p)
    (reachedV : PReach g (b, Sroa.site p)) :
    PathAvoids (PosEdge g) (site.row, site.col + 1) (0, 0) (b, Sroa.site p) := by
  by_contra notAvoids
  have dominates : PDom g (site.row, site.col + 1) (b, Sroa.site p) := .inr notAvoids
  have reached : PReach g (site.row, site.col) := (reachedV.of_dom dominates).pred
  obtain ⟨b', p', defines', dom⟩ := site.operand_dom inScope reached member
  obtain ⟨rfl, rfl⟩ := SinkLayout.Defines.unique unique defines defines'
  have same := pdom_antisymm reachedV dominates (dom_succ dom)
  cases p with
  | none => simp [Sroa.site] at same
  | some k =>
    simp only [Sroa.site, Prod.mk.injEq] at same
    obtain ⟨rfl, sameK⟩ := same
    have kIs : k = site.col := by omega
    subst kIs
    exact site.not_operand unique inScope reached (site.defines_only defines ▸ member)

/-- **A run has built the tuple of the current operands, or has a way
around the constructor.** -/
theorem BuildSite.built_history (unique : UniqueDefs g) (inScope : PScoped g)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program g base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state) :
    ∃ u, Valid g u ∧ state.frame.point.pc = posPc g base u ∧ PReach g u ∧
      (Built code.entry.params.val t elems.val state.frame.regs ∨
        PathAvoids (PosEdge g) (site.row, site.col + 1) (0, 0) u) := by
  have atB := site.at_
  have atK := site.instr
  have kInside := (List.getElem?_eq_some_iff.mp atK).1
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
    obtain ⟨u0, w, u0Valid, wValid, pIs, qIs, posEdge, exactWrites, writesFrom⟩ := cfg_pos code inside edge
    obtain rfl := pos_pc_inj u0Valid uValid (pIs.symm.trans uPc)
    have wReach : PReach g w := uReach.tail posEdge
    refine ⟨w, wValid, qIs, wReach, ?_⟩
    by_cases atBuild : u0 = (site.row, site.col)
    · -- the constructor runs
      subst atBuild
      left
      have notOperand := site.not_operand unique inScope uReach
      have moduleAt : before.currentModule = g.mod_atom.val := earlier.functionRun.inModule
      obtain ⟨actual, read, located⟩ := code.instruction_location inside
      have lowered : actual = .prim ⟨.makeTuple, elems.val.map (CoreToFullSsa.operand code.entry.params.val),
          [CoreToFullSsa.slot code.entry.params.val t], none⟩ := by
        cases located with
        | instruction row col blk instr actual rowAt colAt position lowered =>
          have colInside := (List.getElem?_eq_some_iff.mp colAt).1
          obtain ⟨rfl, rfl⟩ := SinkLayout.pc_eq (base := base) rowAt atB (Nat.le_of_lt colInside)
            (Nat.le_of_lt kInside) (position.symm.trans uPc)
          rw [atB] at rowAt
          cases Option.some.inj rowAt
          rw [atK] at colAt
          cases Option.some.inj colAt
          exact (Option.some.inj lowered).symm
        | terminator row blk term rowAt position lowered =>
          obtain ⟨rfl, same⟩ := SinkLayout.pc_eq (base := base) rowAt atB (Nat.le_refl _)
            (Nat.le_of_lt kInside) (position.symm.trans uPc)
          rw [atB] at rowAt
          cases Option.some.inj rowAt
          omega
      subst lowered
      obtain ⟨trace, _, step⟩ := transfer.localStepAt (by rw [moduleAt]; exact read) rfl
      obtain ⟨values, readAll, rfl⟩ := make_tuple_step (by rw [moduleAt]; exact read) step
      rw [read_operands] at readAll
      refine ⟨values, ?_, ?_⟩
      · change elems.val.mapM (fun v => (before.frame.regs.write (CoreToFullSsa.slot code.entry.params.val t)
          (.tuple values)) (CoreToFullSsa.slot code.entry.params.val v)) = some values
        rw [← readAll]
        apply mapM_congr_mem
        intro v member
        have different : CoreToFullSsa.slot code.entry.params.val t ≠ CoreToFullSsa.slot code.entry.params.val v :=
          fun same => notOperand (CoreToFullSsa.slot_injective _ same ▸ member)
        simp only [RegFile.write, different, ite_false]
      · change (before.frame.regs.write (CoreToFullSsa.slot code.entry.params.val t) (.tuple values))
          (CoreToFullSsa.slot code.entry.params.val t) = _
        simp [RegFile.write]
    · by_cases wroteOperand : ∃ v ∈ elems.val, CoreToFullSsa.slot code.entry.params.val v ∈ writes
      · -- an operand is written: its site is reached around the constructor
        right
        obtain ⟨v, member, written⟩ := wroteOperand
        rcases writesFrom v written with ⟨blk, x, at_, atX, vIn, rfl⟩ | ⟨blk, at_, param⟩
        · exact site.operand_avoids unique inScope member (p := some u0.2) ⟨blk, x, at_, atX, vIn⟩ wReach
        · have defines : Defines g v w.1 none := ⟨blk, at_, param⟩
          have wIs : w = (w.1, Sroa.site none) := by
            obtain ⟨w1, w2⟩ := w
            cases w2 with
            | zero => rfl
            | succ j =>
              exfalso
              obtain ⟨rfl, blk', at', inside'⟩ := posEdge.into_inner
              obtain ⟨x, atX⟩ : ∃ x, blk'.instrs.val[j]? = some x := ⟨_, List.getElem?_eq_getElem inside'⟩
              have exact := exactWrites x ⟨blk', at', atX⟩ rfl
              rw [exact] at written
              obtain ⟨v', vIn, same⟩ := List.mem_map.mp written
              rw [CoreToFullSsa.slot_injective _ same] at vIn
              have definesAt : Defines g v w1 (some j) := ⟨blk', x, at', atX, vIn⟩
              cases (SinkLayout.Defines.unique unique defines definesAt).2
          rw [wIs]
          exact site.operand_avoids unique inScope member defines (wIs ▸ wReach)
      · -- neither the tuple nor an operand is written
        have notT : CoreToFullSsa.slot code.entry.params.val t ∉ writes := by
          intro member
          rcases writesFrom t member with ⟨blk, x, at_, atX, vIn, _⟩ | ⟨blk, at_, param⟩
          · have definesT : Defines g t u0.1 (some u0.2) := ⟨blk, x, at_, atX, vIn⟩
            obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique definesT site.defines
            exact atBuild (Prod.ext sameB (Option.some.inj sameP))
          · have definesT : Defines g t w.1 none := ⟨blk, at_, param⟩
            cases (SinkLayout.Defines.unique unique definesT site.defines).2
        have keepT := transfer.registers.registers.unchanged _ notT
        rcases inv with ⟨values, readAll, tupleAt⟩ | avoids
        · left
          refine ⟨values, ?_, keepT.trans tupleAt⟩
          rw [← readAll]
          apply mapM_congr_mem
          intro v member
          exact transfer.registers.registers.unchanged _ (fun written => wroteOperand ⟨v, member, written⟩)
        · refine .inr (avoids.tail ⟨posEdge, fun same => ?_⟩)
          subst same
          exact atBuild posEdge.into_inner.1

/-- **The tuple holds the current operands** wherever the constructor's
site dominates the position of a reference activation. -/
theorem BuildSite.built_value (unique : UniqueDefs g) (inScope : PScoped g)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program g base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    {u : Pos} (uValid : Valid g u) (atPc : state.frame.point.pc = posPc g base u)
    (defined : PDefBefore g t u) :
    Built code.entry.params.val t elems.val state.frame.regs := by
  obtain ⟨u', u'Valid, pcIs, _, inv⟩ := site.built_history unique inScope code run
  obtain rfl := pos_pc_inj u'Valid uValid (pcIs.symm.trans atPc)
  rcases inv with built | avoids
  · exact built
  · exfalso
    obtain ⟨b', p, defines, dom⟩ := defined
    obtain ⟨sameB, sameP⟩ := SinkLayout.Defines.unique unique defines site.defines
    subst sameB sameP
    rcases dom with root | blocked
    · simp [Sroa.site] at root
    · exact blocked avoids

end Build

/-- The constructor of a tuple the original returns, located by its
recorded definition site. -/
theorem AppliedOne.build_site {p q : ssa.SsaProgram} {fi : Usize} {arity : U32} (out : AppliedOne p q fi arity)
    (small : Small out.original) {t : ssa.ValId} {operands : alloc.vec.Vec ssa.ValId}
    (elements : opt.sroa.tuple_elems out.original out.candidate.definitions.deref t = ok (some operands)) :
    Nonempty (BuildSite out.original t operands) := by
  obtain ⟨block, index, row, dst, stack, entry, rowAt, instrAt⟩ := tuple_elems_sound elements
  obtain ⟨bb, ii, row', x, bVal, iVal, rowAt', instrAt', defined⟩ :=
    def_sites_sound out.candidate.definitionsAre t block index (by simpa [BeamcProofs.Ssa.deref_val] using entry)
  have bbIs : bb = block.val := by
    have := (List.getElem?_eq_some_iff.mp rowAt').1
    have := small.1
    rw [bVal, Nat.mod_eq_of_lt (by omega)]
  subst bbIs
  rw [rowAt] at rowAt'
  cases Option.some.inj rowAt'
  have iiIs : ii = index.val := by
    have := (List.getElem?_eq_some_iff.mp instrAt').1
    have := small.2 row (List.mem_of_getElem? rowAt)
    rw [iVal, Nat.mod_eq_of_lt (by omega)]
  subst iiIs
  rw [instrAt] at instrAt'
  cases Option.some.inj instrAt'
  simp only [verifierDestinations, List.mem_singleton] at defined
  subst defined
  exact ⟨⟨block.val, index.val, row, stack, rowAt, instrAt⟩⟩

/-- **The worker's return window.** At a converted return of the original,
in any reference activation, the returned tuple holds the current values of
the worker's return operands. -/
theorem AppliedOne.return_window {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}
    (out : AppliedOne p q fi arity) (ready : ScopeReady out.original)
    {program : Program} {base : Nat} (code : ReferenceFunctionCode program out.original base)
    {runtime : Runtime World} {process : Process World} {args : List FullVal} {callers : List Continuation}
    {state : State World} (run : ReferenceRun code.cfg runtime program process args callers state)
    {b : Nat} {row : ssa.SsaBlock} (atRow : out.original.blocks.val[b]? = some row)
    {t : ssa.ValId} (returns : opt.sroa.return_value row.term = ok (true, some t))
    {operands : alloc.vec.Vec ssa.ValId}
    (elements : opt.sroa.tuple_elems out.original out.candidate.definitions.deref t = ok (some operands))
    (atPc : state.frame.point.pc = posPc out.original base (b, row.instrs.val.length)) :
    ∃ values, operands.val.mapM (fun v => state.frame.regs (CoreToFullSsa.slot code.entry.params.val v)) =
        some values ∧
      state.frame.regs (CoreToFullSsa.slot code.entry.params.val t) = some (.tuple values) := by
  obtain ⟨unique, _, inScope, termScoped, small⟩ := ready
  obtain ⟨site⟩ := out.build_site small elements
  have valid : Valid out.original (b, row.instrs.val.length) :=
    ⟨(List.getElem?_eq_some_iff.mp atRow).1, by simp only; rw [(List.getElem?_eq_some_iff.mp atRow).2]⟩
  obtain ⟨u, uValid, pcIs, reached, _⟩ := site.built_history unique inScope code run
  obtain rfl := pos_pc_inj uValid valid (pcIs.symm.trans atPc)
  obtain ⟨_, values, term, single⟩ := return_value_sound returns
  obtain ⟨us, listed, val⟩ := push_all_new values
  have defined : PDefBefore out.original t (b, row.instrs.val.length) :=
    termScoped b row atRow reached us (by rw [term]; exact listed) t (by rw [val, single]; simp)
  exact site.built_value unique inScope code run valid atPc defined

/-- **Along the production `sroa` pass, every converted return returns the
tuple of its operands' current values.** For a lowered input whose
functions all pass the verifier, each application along the actual plan
sequence has, in every reference activation of its original, the worker's
return window at each converted return. -/
theorem sroa_return_windows {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more))
    {external : Exports} {source : Program} (lowered : CoreToFullSsa.program (funIndex := none) p external = some source)
    (verified : AllVerified p)
    (room : ∀ {callers : Callers} {j : Usize} {s : ssa.SsaProgram}, PlanSequence plans callers p j s →
      Room s.functions ∧ s.functions.val.length < 2 ^ 32) :
    ∃ callers : Callers, PlanSequence plans callers p plans.len q ∧
      ∀ {j : Usize} {s s' : ssa.SsaProgram}, PlanSequence plans callers p j s → PlanStep plans callers j s s' →
        s' = s ∨ ∃ (fi : Usize) (arity : U32) (out : AppliedOne s s' fi arity),
          ∀ {program : Program} {base : Nat} (code : ReferenceFunctionCode program out.original base)
            {runtime : Runtime World} {process : Process World} {args : List FullVal}
            {callers : List Continuation} {state : State World},
            ReferenceRun code.cfg runtime program process args callers state →
          ∀ {b : Nat} {row : ssa.SsaBlock}, out.original.blocks.val[b]? = some row →
          ∀ {t : ssa.ValId}, opt.sroa.return_value row.term = ok (true, some t) →
          ∀ {operands : alloc.vec.Vec ssa.ValId},
            opt.sroa.tuple_elems out.original out.candidate.definitions.deref t = ok (some operands) →
            state.frame.point.pc = posPc out.original base (b, row.instrs.val.length) →
            ∃ values, operands.val.mapM (fun v => state.frame.regs (CoreToFullSsa.slot code.entry.params.val v)) =
                some values ∧
              state.frame.regs (CoreToFullSsa.slot code.entry.params.val t) = some (.tuple values) := by
  obtain ⟨_, callers, _, sequence⟩ := production_sequence run
  refine ⟨callers, sequence, fun earlier step => ?_⟩
  have ready := earlier.scope_ready room (verified_scope_ready lowered verified)
  cases step with
  | skip same => exact .inl same
  | apply _ _ read _ accepted applied =>
    obtain ⟨candidate⟩ := candidate_sound accepted
    obtain ⟨out⟩ := apply_one_production read candidate applied
    refine .inr ⟨_, _, out, ?_⟩
    intro program base code runtime process args callers' state reference b row atRow t returns operands
      elements atPc
    exact out.return_window (ready _ (List.mem_of_getElem? out.originalAt)) code reference atRow returns
      elements atPc

end BeamcProofs.Opt.Extracted.Sroa
