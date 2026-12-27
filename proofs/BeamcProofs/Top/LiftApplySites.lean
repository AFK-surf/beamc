import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftClosureCallSites

/-! # `apply` (112) and `apply_last` (113) at a placement (G4 and G5 `call`)

Any module and function value, and any callee: code, a builtin, a fault, or an unwrapped `erlang:apply/2,3`.
`apply_sites` and `apply_stops` hold with or without an open handler.

`apply_last_site` asks that no handler is open: a tail call has no exception edge, so one that faults under an open
handler would land in the source's own function and in the target's caller. The lifter refuses such a call
(`LiftTailDispatch.tail_dispatch_empty`), and `erlc` emits none (`beam_validator`: `unfinished_catch_try`).
-/

namespace BeamcProofs.Top.LiftApplySites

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
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 2000000

/-! ## The operands -/

section Operands

open private lowerSingle arguments from BeamcProofs.Frontend.DecodeInstructions

/-- An `apply` that lowers has one arity operand, at most 255; it calls `x[n]:x[n+1]` on `x[0..n)`. -/
theorem lowered_apply {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 112) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ n : U64, ins.args.val = [.Unsigned n] ∧ n.val ≤ 255 ∧
      is = [.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) (.keep 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i n
    by_cases byte : n.val ≤ 255
    · simp only [arguments, byte, if_true] at ref
      exact ⟨n, rfl, byte, by simpa using ref.symm⟩
    · simp [arguments, byte] at ref
  · simp at ref

/-- An `apply_last` that lowers has an arity at most 255 and a frame size; it is the tail call. -/
theorem lowered_apply_last {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {is : List FullBeam.Instr}
    (op : ins.opcode.val = 113) (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ n size : U64, ins.args.val = [.Unsigned n, .Unsigned size] ∧ n.val ≤ 255 ∧
      is = [.apply (.reg n.val) (.reg (n.val + 1)) ((List.range n.val).map FullBeam.Src.reg) .tail] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i n size
    by_cases byte : n.val ≤ 255
    · simp only [arguments, byte, if_true] at ref
      exact ⟨n, size, rfl, byte, by simpa using ref.symm⟩
    · simp [arguments, byte] at ref
  · simp at ref

end Operands

/-- `implicit_x` of `apply Arity` and `apply_last Arity _`: the arity plus the module and the function register. -/
theorem implicit_x_apply {ins : beam.BeamInstr} {n : U64} (op : ins.opcode = 112#u16 ∨ ins.opcode = 113#u16)
    (h0 : ins.args.val[0]? = some (.Unsigned n)) (small : n.val ≤ 255) :
    ∃ ix : U32, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix ∧ ix.val = n.val + 2 := by
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
  obtain ⟨ix, hix⟩ : ∃ ix : U32, UScalar.cast .U32 n + 2#u32 = ok ix ∧ ix.val = n.val + 2 := by
    have h := UScalar.add_equiv (UScalar.cast .U32 n) 2#u32
    revert h
    cases e : UScalar.cast .U32 n + 2#u32 <;> intro h <;> simp_all <;> scalar_tac
  refine ⟨ix, ?_, hix.2⟩
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  have len : ins.args.val.length ≠ 0 := by
    have := (List.getElem?_eq_some_iff.mp h0).1; omega
  split
  · rename_i hz; simp only [decide_eq_true_eq] at hz; exact absurd hz len
  · rw [LiftRegisters.indexed_of_getElem? ins.args 0#usize _ h0, bind_ok]
    simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok]
    rcases op with o | o <;> rw [o] <;> exact hix.1

section Sites

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- **The operands on the target**: what the lifter reads for the module, the function and the arguments has the
source's values. -/
theorem apply_operands (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (opcode : p.ins.opcode = 112#u16 ∨ p.ins.opcode = 113#u16) {n : U64}
    (arity : p.ins.args.val[0]? = some (.Unsigned n)) (byte : n.val ≤ 255) {n1 : U32}
    {vals : alloc.vec.Vec ssa.ValId} {modV funV : ssa.ValId}
    (xArgs : FnLift.x_args p.site.state p.site.lifted.input (UScalar.cast .U32 n) p.site.bytecode = ok (.Ok vals))
    (modRun : FnLift.reg_val p.site.state p.site.lifted.input (UScalar.cast .U32 n) p.site.bytecode = ok (.Ok modV))
    (next1 : UScalar.cast .U32 n + 1#u32 = ok n1)
    (funRun : FnLift.reg_val p.site.state p.site.lifted.input n1 p.site.bytecode = ok (.Ok funV))
    {m f : FullVal} {values : List FullVal} (mRead : s.frame.regs n.val = some m)
    (fRead : s.frame.regs (n.val + 1) = some f)
    (valuesRead : ((List.range n.val).map FullBeam.Src.reg).mapM (FullBeam.Src.read s.frame.regs) = some values) :
    (CoreToFullSsa.operand p.site.entry.params.val modV).read t.frame.regs = some m ∧
    (CoreToFullSsa.operand p.site.entry.params.val funV).read t.frame.regs = some f ∧
    (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val)).mapM (FullSsa.Operand.read t.frame.regs) =
      some values := by
  obtain ⟨ix, implicit, ixv⟩ := implicit_x_apply opcode arity byte
  have bank := placed_implicit_x p.site p.stopAt p.within p.found implicit (by omega)
  have cast : (UScalar.cast .U32 n).val = n.val := arity_cast byte
  have n1Val : n1.val = n.val + 1 := by
    have := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    rw [next1] at this
    simp at this
    omega
  have modBound := LiftReadPrefix.reg_val_binding modRun
  have funBound := LiftReadPrefix.reg_val_binding funRun
  rw [cast] at modBound
  rw [n1Val] at funBound
  refine ⟨?_, ?_, (collected_reads (collected_args xArgs) p.site.registers byte (by omega)).trans valuesRead⟩
  · show t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val modV) = some m
    rw [← p.site.registers.1 n.val (by omega) modV modBound]
    exact mRead
  · show t.frame.regs (CoreToFullSsa.slot p.site.entry.params.val funV) = some f
    rw [← p.site.registers.1 (n.val + 1) (by omega) funV funBound]
    exact fRead

/-- An `apply` that is not stuck reads its module, its function and its arguments. -/
theorem apply_reads {source : LiftGuard.SourceProgram} {modSrc funSrc : FullBeam.Src} {args : List FullBeam.Src}
    {mode : CallMode} (fetched : source.fetch s.frame.point = some (.reference (.apply modSrc funSrc args mode)))
    (notStuck : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ m f values, modSrc.read s.frame.regs = some m ∧ funSrc.read s.frame.regs = some f ∧
      args.mapM (FullBeam.Src.read s.frame.regs) = some values := by
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at notStuck
  cases h1 : modSrc.read s.frame.regs with
  | none => simp [FullBeam.exec, h1] at notStuck
  | some m =>
    cases h2 : funSrc.read s.frame.regs with
    | none => simp [FullBeam.exec, h1, h2] at notStuck
    | some f =>
      cases h3 : args.mapM (FullBeam.Src.read s.frame.regs) with
      | none => simp [FullBeam.exec, h1, h2, h3] at notStuck
      | some values => exact ⟨m, f, values, rfl, rfl, rfl⟩

theorem same_module (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    s.currentModule = t.currentModule :=
  p.site.sourceMod.trans (p.site.functionMod.trans (congrArg Point.modAtom p.site.targetPc).symm)

/-- The source image of an `apply` is itself: only a kept closure call is folded. -/
theorem apply_fetched (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    {modSrc funSrc : FullBeam.Src} {args : List FullBeam.Src} {mode : CallMode}
    (first : p.first = .apply modSrc funSrc args mode) :
    instruction = .reference (.apply modSrc funSrc args mode) ∧
      folded.fetch s.frame.point = some (.reference (.apply modSrc funSrc args mode)) := by
  have image := p.image
  rw [first] at image
  obtain rfl : instruction = .reference (.apply modSrc funSrc args mode) := by
    rw [image]
    rfl
  exact ⟨rfl, p.fetched⟩

/-! ## `apply` -/

/-- **`apply`** (112), both halves, with or without an open handler. -/
theorem apply_site (p : PlacedImage runtime core real lifted folded entry s t 112 instruction) :
    ContinuingSite runtime folded lifted core s t ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  have opcode16 : p.ins.opcode = 112#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨n, args, byte, lowered⟩ := lowered_apply p.opcode p.lowered
  obtain ⟨shape, fetched⟩ := apply_fetched p (List.cons.inj lowered).1
  obtain ⟨m, f, values, mRead, fRead, valuesRead⟩ := apply_reads fetched p.notStuck
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨skipZero, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch p.found (.inl opcode16) dispatch
  subst skipZero
  rw [opcode16] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, d, handler, exceptional, allocated, emitted, clobbered,
    argAt, uvalRun, castEq, xArgs, modRun, next1, funRun, edge, fresh, emit, clobber, width, finish⟩ :=
    LiftB0Funs.apply_parts call
  have argIs : Slice.index_usize (alloc.vec.Vec.deref p.ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  subst castEq
  obtain ⟨modRead, funRead, reads⟩ := apply_operands p (.inl opcode16) (by simp [args]) byte xArgs modRun next1
    funRun mRead fRead valuesRead
  let run : CallRowEmission p.site.state after p.site.lifted.input (.CallApply d modV funV vals handler) :=
    ⟨handler, d, exceptional, allocated, emitted, clobbered, ⟨_, edge⟩, fresh, emit, clobber, width, finish⟩
  have kept := kept_call_row (u := t) (mk := fun edge => .CallApply d modV funV vals edge) p.setting p.shape.codeFits
    p.site p.uncaught p.stopAt p.within p.next dispatch
    (LiftEmissionGrowth.grows_of_keeps fun _ held => held) (.refl _ _) rfl (.start p.site) (fun _ _ => rfl) run rfl
    applyRow
  obtain ⟨outcome, goes⟩ := apply_goes runtime folded.tables.exports folded.tables.funs values m f
  have sourceCall : LiftGuard.sourceStep runtime folded s =
      (Callee.apply m f).call runtime folded.tables.exports folded.tables.funs s values (.keep 0) := by
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp only [FullBeam.exec, mRead, fRead, valuesRead, Callee.call]
  have targetCall (v : State World) (regs : v.frame.regs = t.frame.regs) :
      FullSsa.execTerm runtime lifted.tables v
          (.callApply (CoreToFullSsa.operand p.site.entry.params.val modV)
            (CoreToFullSsa.operand p.site.entry.params.val funV)
            (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val))
            (.keep (CoreToFullSsa.slot p.site.entry.params.val d))) =
        (Callee.apply m f).call runtime lifted.tables.exports lifted.tables.funs v values
          (.keep (CoreToFullSsa.slot p.site.entry.params.val d)) := by
    simp only [FullSsa.execTerm, regs, modRead, funRead, reads, Callee.call]
  have pair (_ : s.frame.handlers = []) : CallPair folded s t values (.keep 0)
      (.keep (CoreToFullSsa.slot p.site.entry.params.val d)) (.apply m f)
      (.callApply (CoreToFullSsa.operand p.site.entry.params.val modV)
        (CoreToFullSsa.operand p.site.entry.params.val funV)
        (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val))
        (.keep (CoreToFullSsa.slot p.site.entry.params.val d))) :=
    .applied fetched mRead fRead modRead funRead valuesRead reads
  have targetClear : t.frame.handlers = [] := p.site.handlers.2.1
  refine ⟨.matched p.fetched (fun o a d f same => ?_) fun trace s' step =>
      kept_call_matched p.setting p.shape p.bifs kept (.refl runtime lifted t) goes sourceCall targetCall pair
        targetClear (same_module p) p.agree step,
    fun noNext => kept_call_stop p.setting p.shape p.bifs kept (.refl runtime lifted t) goes sourceCall targetCall pair
      targetClear (same_module p) p.agree noNext p.notStuck⟩
  rw [shape] at same
  cases same

/-! ## `apply_last` -/

/-- **`apply_last`** (113), both halves, where no handler is open. -/
theorem apply_last_site (p : PlacedImage runtime core real lifted folded entry s t 113 instruction)
    (clear : s.frame.handlers = []) :
    ContinuingSite runtime folded lifted core s t ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  have opcode16 : p.ins.opcode = 113#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨n, size, args, byte, lowered⟩ := lowered_apply_last p.opcode p.lowered
  obtain ⟨shape, fetched⟩ := apply_fetched p (List.cons.inj lowered).1
  obtain ⟨m, f, values, mRead, fRead, valuesRead⟩ := apply_reads fetched p.notStuck
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨-, call⟩ := LiftB0Funs.apply_or_make_fun_dispatch p.found (.inr (.inl opcode16)) dispatch
  rw [opcode16] at call
  obtain ⟨arityArg, i, n32, n1, vals, modV, funV, argAt, uvalRun, castEq, xArgs, modRun, next1, funRun,
    terminated⟩ := LiftB0Funs.apply_last_parts call
  have argIs : Slice.index_usize (alloc.vec.Vec.deref p.ins.args) 0#usize = ok (.Unsigned n) := by
    simp [Slice.index_usize, alloc.vec.Vec.deref, args]
  obtain rfl := Result.ok_injective (argAt.symm.trans argIs)
  have iEq : i = n := by
    simp [BeamcCore.Lift.ssa.lift.uval] at uvalRun
    exact uvalRun.symm
  subst i
  subst castEq
  obtain ⟨modRead, funRead, reads⟩ := apply_operands p (.inr opcode16) (by simp [args]) byte xArgs modRun next1
    funRun mRead fRead valuesRead
  have fetchedT := LiftB0FunCalls.tail_term_fetch p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
    p.stopAt p.within dispatch terminated
    (fun ids out run => by simp [ssa.verify.remap_term] at run; exact run.symm)
    (tail := .reference (.control (.callApply (CoreToFullSsa.operand p.site.entry.params.val modV)
      (CoreToFullSsa.operand p.site.entry.params.val funV)
      (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val)) .tail)))
    (by simp [LiftSsaExt.termBlock, LiftSsaExt.term, CoreToFullSsa.term])
  have pair : CallPair folded s t values .tail .tail (.apply m f)
      (.callApply (CoreToFullSsa.operand p.site.entry.params.val modV)
        (CoreToFullSsa.operand p.site.entry.params.val funV)
        (vals.val.map (CoreToFullSsa.operand p.site.entry.params.val)) .tail) :=
    .applied fetched mRead fRead modRead funRead valuesRead reads
  obtain ⟨outcome, goes⟩ := apply_goes runtime folded.tables.exports folded.tables.funs values m f
  obtain ⟨targetOutcome, paired, targetGoes⟩ := LiftCalleeTables.goes_transfer p.setting p.shape p.bifs goes
  have targetClear : t.frame.handlers = [] := p.site.handlers.2.1
  refine ⟨.matched p.fetched (fun o a d f same => ?_) fun trace s' step =>
      plain_callee_matched paired goes targetGoes (.refl runtime lifted t) pair fetchedT .tail clear targetClear
        (same_module p) p.agree step,
    fun noNext => plain_callee_stop paired goes targetGoes (.refl runtime lifted t) pair fetchedT .tail clear
      targetClear (same_module p) p.agree noNext p.notStuck⟩
  rw [shape] at same
  cases same

end Sites

/-- **`apply`** (112). -/
theorem apply_sites : ImageSites 112 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p _
  exact ⟨none, (apply_site p).1⟩

theorem apply_stops : ImageStops 112 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  exact (apply_site p).2 noNext

end BeamcProofs.Top.LiftApplySites
