import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftKeptCallRow
import BeamcProofs.Top.LiftAdmitPlacedClosureStop

/-! # The closure calls, by opcode (G4 and G5 `call`): `call_fun` (75) and `call_fun2` (178)

Any closure value and any callee: code, a builtin, a fault, or an unwrapped `erlang:apply/2,3`; any operand of
`call_fun2`; with or without an open handler; kept, or folded into a tail call where the lifter makes one.

`closure_target` gives what the target does at the call, behind the rows that read the closure. `closure_image` gives
what the folded source does. `call_fun_sites`, `call_fun_stops`, `call_fun2_sites` and `call_fun2_stops` put the two
together.
-/

namespace BeamcProofs.Top.LiftClosureCallSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcProofs.Sim.BeamToSsa.LiftIndirect (Callee CallPair)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftCallSites
open BeamcProofs.Top.LiftKeptCallRow
open BeamcProofs.Top.LiftB0Funs (ClosureCallTail)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 2000000

/-! ## The operands -/

section Operands

open private lowerSingle arguments from BeamcProofs.Frontend.DecodeInstructions

/-- A `call_fun` that lowers has one arity operand, at most 255. -/
theorem call_fun_operands {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 75) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ n : U64, ins.args.val = [.Unsigned n] ∧ n.val ≤ 255 := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i n
    refine ⟨n, rfl, ?_⟩
    by_contra large
    simp [arguments, large] at ref
  · simp at ref

/-- A `call_fun2` that lowers has a tag, an arity at most 255 and the closure operand. -/
theorem call_fun2_operands {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 178) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ (tag f : beam.BeamArg) (n : U64), ins.args.val = [tag, .Unsigned n, f] ∧ n.val ≤ 255 := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i tag n f
    refine ⟨tag, f, n, rfl, ?_⟩
    by_contra large
    cases found : ctx.src f <;> simp [arguments, large, found] at ref
  · simp at ref

end Operands

/-- An operand inside the layout is in range for `read`. -/
theorem argInRange_of_below {state : FnLift} {arg : beam.BeamArg} (below : RegisterBelow state.lay arg) :
    LiftReadPrefix.ArgInRange state arg := by
  cases arg <;> first | exact below | trivial

/-- `tail_after` reads the block bounds and the handler stack only. -/
theorem tail_after_congr {state ready : FnLift} {input : LiftInput} {index block : Usize}
    (bend : ready.bend = state.bend) (hstack : ready.hstack = state.hstack) :
    FnLift.tail_after ready input index block = FnLift.tail_after state input index block := by
  unfold FnLift.tail_after
  rw [bend, hstack]

/-- The lifter makes no tail call under an open handler. -/
theorem tail_after_clear {state : FnLift} {input : LiftInput} {index block tail : Usize}
    (run : FnLift.tail_after state input index block = ok tail) (positive : 0#usize < tail) :
    state.hstack.val = [] := by
  have zero {x : Usize} (same : ok 0#usize = ok x) (pos : 0#usize < x) : False := by
    obtain rfl := Result.ok_injective same
    exact absurd pos (by simp)
  unfold FnLift.tail_after at run
  obtain ⟨j, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨i, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨bm, j1, n⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨bi, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨empty, emptyRun, run⟩ := (bind_eq_ok _ _ _).mp run
      unfold alloc.vec.Vec.is_empty at emptyRun
      split at run
      · rename_i isEmpty
        have same := Result.ok_injective emptyRun
        rw [isEmpty] at same
        simpa using same
      · exact (zero run positive).elim
    · exact (zero run positive).elim
  · exact (zero run positive).elim

/-! ## The target -/

section Target

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- What the target does at a placed closure call of `fn` on `values`: a silent prefix, then the call. It is a tail
call exactly where the lifter's test says so, and no handler is open there. -/
def ClosureCall (p : PlacedImage runtime core real lifted folded entry s t op instruction) (fn : FullVal)
    (values : List FullVal) : Prop :=
  ∃ (u : State World) (tail : Usize) (funOp : FullSsa.Operand) (operands : List FullSsa.Operand),
    LiftBranchTrace.Prefix runtime lifted t u [] ∧ s.currentModule = u.currentModule ∧
    funOp.read u.frame.regs = some fn ∧ operands.mapM (FullSsa.Operand.read u.frame.regs) = some values ∧
    FnLift.tail_after p.site.state p.site.lifted.input p.site.bytecode p.site.block = ok tail ∧
    ((0#usize < tail ∧ s.frame.handlers = [] ∧
        lifted.fetch u.frame.point = some (.reference (.control (.callClosure funOp operands .tail)))) ∨
      (¬ 0#usize < tail ∧
        ∃ dst, KeptCall core lifted s u dst (.callClosure funOp operands (.keep dst))))

/-- **The target at a placed closure call**, from the lifter's emission (`ClosureCallTail`) after the read of the
closure operand (`callee`). -/
theorem closure_target (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    {n : U64} {closure : ssa.ValId} {vals : alloc.vec.Vec ssa.ValId} {ready after : FnLift} {skip : Usize}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok skip, after))
    (grown : LiftEmissionGrowth.Grows p.site.state ready)
    (mono : LiftReadPrefix.Mono p.site.current p.site.state ready)
    (labels : ready.label_block = p.site.state.label_block)
    (parts : ClosureCallTail ready after p.site.lifted.input p.site.bytecode p.site.block skip closure vals)
    (xArgs : FnLift.x_args ready p.site.lifted.input (UScalar.cast .U32 n) p.site.bytecode = ok (.Ok vals))
    (byte : n.val ≤ 255) (bank : n.val ≤ p.site.state.lay.nx.val) {fn : FullVal} {values : List FullVal}
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values)
    (callee : ∀ readRow, ready.blocks.val[p.site.current.val]? = some readRow →
      readRow.instrs.val <+: p.site.original.instrs.val → ready.val_types.val <+: p.site.fn.val_types.val →
      ready.new_lits.val <+: p.site.lifted.emitted.new_lits.val →
      ∃ u, LiftBranchTrace.Prefix runtime lifted t u [] ∧ LiftReadPrefix.ReadDone p.site ready readRow u ∧
        (CoreToFullSsa.operand p.site.entry.params.val closure).read u.frame.regs = some fn ∧
        ∀ id : ssa.ValId, id.val < p.site.state.val_types.val.length →
          u.frame.regs (CoreToFullSsa.slot p.site.entry.params.val id) =
            t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val id)) :
    ClosureCall p fn values := by
  have projected := p.setting.links
  have fits := p.site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨-, typesKept, litsKept, -⟩ := LiftB0Test.dispatch_bounds p.site fits p.stopAt p.within dispatch
  obtain ⟨-, layR, curR, bendR, hstackR, -⟩ := mono.fields
  obtain ⟨readRow, rowAt, grows⟩ := mono.row _ p.site.prefixAt
  have readyActive : ready.cur = some p.site.current := curR.trans p.site.active
  have sameModule {u : State World} (done : LiftReadPrefix.ReadDone p.site ready readRow u) :
      s.currentModule = u.currentModule := by
    change s.frame.point.modAtom = u.frame.point.modAtom
    rw [done.point, p.site.sourceMod, p.site.functionMod, p.site.targetPc]
  have reads {u : State World} (done : LiftReadPrefix.ReadDone p.site ready readRow u) :
      (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val)).mapM (FullSsa.Operand.read u.frame.regs) =
        some values :=
    (collected_reads (collected_args xArgs) done.registers byte (by rw [layR]; exact bank)).trans valuesRead
  obtain ⟨tail, tailRun, tailCase⟩ := parts
  rw [tail_after_congr bendR hstackR] at tailRun
  rcases tailCase with ⟨pos, _, blocks, cur, finished, afterEq⟩ | ⟨notPos, skipZero, handler, exceptional,
    allocated, emitted, clobbered, d, row, edge, fresh, rowRun, emit, clobber, width, finish⟩
  · have terminated : FnLift.terminate ready (.TailCallFun closure vals) = ok after := by
      unfold ssa.lift.finish_tail_call at finished
      simp only [bind_ok] at finished
      unfold FnLift.terminate
      simp [lift, alloc.vec.Vec.deref_mut, finished, afterEq]
    obtain ⟨instrsEq, fetched⟩ := LiftClosureFaultStop.tail_term_fetch_read p.site projected unique fits p.stopAt
      p.within dispatch readyActive rowAt grows terminated
      (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
      (tail := .reference (.control (.callClosure (CoreToFullSsa.operand p.site.entry.params.val closure)
        (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val)) .tail)))
      (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
    obtain ⟨u, prelude, done, funRead, -⟩ := callee readRow rowAt (by rw [instrsEq])
      (by rw [afterEq] at typesKept; exact typesKept) (by rw [afterEq] at litsKept; exact litsKept)
    have clear : s.frame.handlers = [] := by
      have stack := p.site.handlers.1
      rw [p.uncaught, tail_after_clear tailRun pos] at stack
      exact List.forall₂_nil_right_iff.mp stack
    refine ⟨u, tail, _, _, prelude, sameModule done, funRead, reads done, tailRun, .inl ⟨pos, clear, ?_⟩⟩
    rw [done.point]
    exact fetched
  · subst skipZero
    have rowEq : row = .CallFun d closure vals handler := by
      unfold ssa.lift.call_instr at rowRun
      exact (Result.ok_injective rowRun).symm
    let run : CallRowEmission ready after p.site.lifted.input row :=
      ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
    have rowsFinal := LiftB0BifCaught.dispatch_rows_le p.site p.stopAt p.within dispatch
    have rowsReady := emission_rows run
    have readyRows : ready.blocks.val.length < 2 ^ 32 := by
      have := fits
      rw [BeamcProofs.Ssa.none_val] at this
      simp [U32.max, U32.numBits] at this
      omega
    obtain ⟨typesRA, litsRA⟩ := emission_prefixes run
    have valuesReady : ready.val_types.val.length + 1 < 2 ^ 32 :=
      lt_of_le_of_lt (run.values_grow readyRows) (p.site.lifted.values_fit typesKept)
    obtain ⟨-, -, -, -, ⟨nextRow, nextAt, nextBody⟩, -, -, -, -⟩ :=
      run.effects readyRows valuesReady readyActive rowAt
    obtain ⟨_, _, emission⟩ := p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
    obtain ⟨final, atFinal, _, finalBody⟩ := (p.site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
    obtain ⟨u, prelude, done, funRead, slots⟩ := callee readRow rowAt
      (List.IsPrefix.trans (by rw [nextBody]; exact List.prefix_append _ _) finalBody) (typesRA.trans typesKept)
      (litsRA.trans litsKept)
    have kept := kept_call_row (mk := fun edge => .CallFun d closure vals edge) p.setting p.shape.codeFits p.site
      p.uncaught p.stopAt p.within p.next dispatch grown mono labels done slots run rowEq closureRow
    exact ⟨u, tail, _, _, prelude, sameModule done, funRead, reads done, tailRun, .inr ⟨notPos, _, kept⟩⟩

end Target

/-! ## Both sides -/

section Sites

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- The folded image of a placed closure call: the call itself, or its tail call. -/
theorem closure_shape (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    {fnSrc : FullBeam.Src} {args : List FullBeam.Src} (first : p.first = .callFun fnSrc args (.keep 0)) :
    instruction = .reference (.callFun fnSrc args (.keep 0)) ∨ instruction = .tailClosure fnSrc args := by
  have image := p.image
  rw [first] at image
  rw [LiftF0Sites.image_callFun image]
  exact LiftF0Sites.fold_callFun_cases _ _ _ _ _

/-- **A placed closure call**: a continuing step is matched, and a step that ends the run ends the target's. -/
theorem closure_run (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 75 ∨ op = 178) {fnSrc : FullBeam.Src} {args : List FullBeam.Src}
    (first : p.first = .callFun fnSrc args (.keep 0)) {fn : FullVal} {values : List FullVal}
    (fnRead : fnSrc.read s.frame.regs = some fn)
    (valuesRead : args.mapM (FullBeam.Src.read s.frame.regs) = some values) (target : ClosureCall p fn values) :
    (∀ trace s', LiftGuard.sourceStep runtime folded s = .next trace s' →
      ∃ raw t', ObservedSteps core runtime folded lifted s t trace raw s' t' ∧
        EmissionSpan (LiftSsaExt.step runtime lifted) t raw t' ∧ StatesAgree core lifted s' t') ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  obtain ⟨u, tail, funOp, operands, prelude, sameModule, funRead, reads, tailRun, row⟩ := target
  have opcode : p.ins.opcode.val = 75 ∨ p.ins.opcode.val = 178 := by rw [p.opcode]; exact listed
  have image := p.image
  rw [first] at image
  have folds := LiftF0Sites.image_callFun image
  have targetClear : t.frame.handlers = [] := p.site.handlers.2.1
  obtain ⟨outcome, goes⟩ := closure_goes runtime folded.tables.exports folded.tables.funs s values fn
  rcases row with ⟨pos, clear, fetchedT⟩ | ⟨notPos, dst, kept⟩
  · have fetched := p.fetched
    rw [folds, LiftF0Sites.fold_tail p.setting p.site clear p.uncaught p.found opcode tailRun pos] at fetched
    have pair : CallPair folded s u values .tail .tail (.closure fn) (.callClosure funOp operands .tail) :=
      .foldedClosure fetched clear rfl fnRead funRead valuesRead reads
    obtain ⟨targetOutcome, paired, targetGoes⟩ := LiftCalleeTables.goes_transfer p.setting p.shape p.bifs goes
    exact ⟨fun trace s' step => plain_callee_matched paired goes targetGoes prelude pair fetchedT .tail clear
        targetClear sameModule p.agree step,
      fun noNext => plain_callee_stop paired goes targetGoes prelude pair fetchedT .tail clear targetClear
        sameModule p.agree noNext p.notStuck⟩
  · have pair (clear : s.frame.handlers = []) : CallPair folded s u values (.keep 0) (.keep dst) (.closure fn)
        (.callClosure funOp operands (.keep dst)) := by
      have fetched := p.fetched
      rw [folds, LiftF0Sites.fold_keep p.setting p.site clear p.uncaught p.found opcode tailRun notPos] at fetched
      exact .closure fetched fnRead funRead valuesRead reads
    have sourceCall : LiftGuard.sourceStep runtime folded s =
        (Callee.closure fn).call runtime folded.tables.exports folded.tables.funs s values (.keep 0) := by
      cases handlers : s.frame.handlers with
      | nil => exact (pair handlers).source_step
      | cons handler outer =>
        have fetched := p.fetched
        rcases closure_shape p first with same | same
        · rw [same] at fetched
          rw [LiftGuard.source_fetch_reference runtime folded s fetched]
          simp only [FullBeam.exec, fnRead, valuesRead, Callee.call]
        · rw [same] at fetched
          rw [LiftGuard.source_fetch_tailClosure runtime folded s fetched]
          simp only [handlers, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, FullBeam.exec, fnRead, valuesRead,
            Callee.call]
    have targetCall (v : State World) (regs : v.frame.regs = u.frame.regs) :
        FullSsa.execTerm runtime lifted.tables v (.callClosure funOp operands (.keep dst)) =
          (Callee.closure fn).call runtime lifted.tables.exports lifted.tables.funs v values (.keep dst) := by
      simp only [FullSsa.execTerm, regs, funRead, reads, Callee.call]
    exact ⟨fun trace s' step => kept_call_matched p.setting p.shape p.bifs kept prelude goes sourceCall targetCall pair
        targetClear sameModule p.agree step,
      fun noNext => kept_call_stop p.setting p.shape p.bifs kept prelude goes sourceCall targetCall pair targetClear
        sameModule p.agree noNext p.notStuck⟩

/-- The operands of a placed closure call have values, because the run is not stuck. -/
theorem closure_reads (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    {fnSrc : FullBeam.Src} {args : List FullBeam.Src} (first : p.first = .callFun fnSrc args (.keep 0)) :
    ∃ fn values, fnSrc.read s.frame.regs = some fn ∧
      args.mapM (FullBeam.Src.read s.frame.regs) = some values :=
  LiftF0Sites.closure_call_reads p.fetched (closure_shape p first) p.notStuck

/-- From `closure_run`, the two obligations of a closure call. -/
theorem closure_site (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 75 ∨ op = 178) {fnSrc : FullBeam.Src} {args : List FullBeam.Src}
    (first : p.first = .callFun fnSrc args (.keep 0))
    (target : ∀ fn values, fnSrc.read s.frame.regs = some fn →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values → ClosureCall p fn values) :
    ContinuingSite runtime folded lifted core s t ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  obtain ⟨fn, values, fnRead, valuesRead⟩ := closure_reads p first
  obtain ⟨moves, stops⟩ := closure_run p listed first fnRead valuesRead (target fn values fnRead valuesRead)
  refine ⟨.matched p.fetched (fun o a d f same => ?_) moves, stops⟩
  rcases closure_shape p first with shape | shape <;> rw [shape] at same <;> cases same

/-! ### `call_fun` -/

/-- **`call_fun`** (75), both halves. -/
theorem call_fun_site (p : PlacedImage runtime core real lifted folded entry s t 75 instruction) :
    ContinuingSite runtime folded lifted core s t ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  have opcode16 : p.ins.opcode = 75#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨n, args, byte⟩ := call_fun_operands p.opcode p.lowered
  have first := (List.cons.inj (LiftF0Sites.lowered_call_fun75 p.opcode args byte p.lowered)).1
  refine closure_site p (.inl rfl) first fun fn values fnRead valuesRead => ?_
  have bank := placed_call_fun_bank p.site p.stopAt p.within p.found opcode16 args byte
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have call := LiftB0FunCalls.fun_call_dispatch p.found (.inl opcode16) dispatch
  rw [opcode16] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, parts⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨_, argAt, regRead, rfl⟩ | ⟨bad, _⟩
  swap
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref p.ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  rw [← castEq] at xArgs regRead
  have bound := LiftReadPrefix.reg_val_binding regRead
  have cast : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
  rw [cast] at bound
  refine closure_target p dispatch (LiftEmissionGrowth.grows_of_keeps fun _ held => held) (.refl _ _) rfl parts
    xArgs byte (le_of_lt bank) valuesRead fun readRow rowAt _ _ _ => ?_
  obtain rfl := Option.some.inj (p.site.prefixAt.symm.trans rowAt)
  exact ⟨t, .refl runtime lifted t, .start p.site,
    (p.site.registers.1 n.val bank closure bound).symm.trans fnRead, fun _ _ => rfl⟩

/-! ### `call_fun2` -/

/-- **`call_fun2`** (178), both halves, for any closure operand. -/
theorem call_fun2_site (p : PlacedImage runtime core real lifted folded entry s t 178 instruction) :
    ContinuingSite runtime folded lifted core s t ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  have opcode16 : p.ins.opcode = 178#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨tag, f, n, args, byte⟩ := call_fun2_operands p.opcode p.lowered
  obtain ⟨src, decoded, lowered⟩ := LiftF0Sites.lowered_call_fun178 p.opcode args byte p.lowered
  have first := (List.cons.inj lowered).1
  refine closure_site p (.inr rfl) first fun fn values fnRead valuesRead => ?_
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have call := LiftB0FunCalls.fun_call_dispatch p.found (.inr opcode16) dispatch
  rw [opcode16] at call
  obtain ⟨arityArg, i, n32, closure, ready, vals, which, uvalRun, castEq, xArgs, parts⟩ :=
    LiftB0Funs.fun_call_parts call
  rcases which with ⟨bad, _⟩ | ⟨_, argAt, closureArg, closureAt, readRun⟩
  · exact absurd bad (by decide)
  have argIs : Slice.index_usize (alloc.vec.Vec.deref p.ins.args) 1#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  have closureIs : Slice.index_usize (alloc.vec.Vec.deref p.ins.args) 2#usize = ok f := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (closureAt.symm.trans closureIs)
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  rw [← castEq] at xArgs
  have mono := LiftReadPrefix.read_mono readRun p.site.active
  have xRun : FnLift.x_args p.site.state p.site.lifted.input (UScalar.cast .U32 n) p.site.bytecode = ok (.Ok vals) := by
    have collected := collected_args xArgs
    rw [mono.fields.1] at collected
    simp only [FnLift.x_args, collected, bind_ok]
    try rfl
  have cast : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
  have bank := xArgsBelow_frames runtime core real lifted folded s.frame t.frame p.site n vals p.ins p.stop _ p.setting
    p.found p.stopAt p.within (ImplicitX.implicit_x_call_fun2 (n := n) opcode16 (by simp [args])) (by omega) (by omega)
    xRun byte
  have grown : LiftEmissionGrowth.Grows p.site.state ready :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1
  have labels : ready.label_block = p.site.state.label_block :=
    congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)
  refine closure_target p dispatch grown mono labels parts xArgs byte bank valuesRead
    fun readRow rowAt later typesKept litsKept => ?_
  have valuesFit := p.site.lifted.values_fit typesKept
  have longer := mono.types.length_le
  obtain ⟨u, prelude, done, funRead, reads⟩ := LiftReadPrefix.read_step (runtime := runtime) p.site p.setting.links
    (uniqueIds core real) p.site.lifted.rows (.start p.site) readRun decoded fnRead
    (argInRange_of_below (p.below _ (by simp [args]))) p.linked litsKept rowAt later
    (types_kept_of_prefix typesKept) p.site.lifted.fits.2 (by omega)
  exact ⟨u, prelude, done, funRead, reads.kept⟩

end Sites

/-- **`call_fun`** (75). -/
theorem call_fun_sites : ImageSites 75 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _
  exact ⟨none, (call_fun_site p).1⟩

theorem call_fun_stops : ImageStops 75 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  exact (call_fun_site p).2 noNext

/-- **`call_fun2`** (178). -/
theorem call_fun2_sites : ImageSites 178 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _
  exact ⟨none, (call_fun2_site p).1⟩

theorem call_fun2_stops : ImageStops 178 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  exact (call_fun2_site p).2 noNext

end BeamcProofs.Top.LiftClosureCallSites
