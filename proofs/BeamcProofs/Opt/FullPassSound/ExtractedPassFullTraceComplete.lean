import BeamcProofs.Opt.Extracted.SroaPhisRefinement
import BeamcProofs.Opt.Extracted.UnboxScalarRefinement
import BeamcProofs.Opt.Extracted.UnrollSimulation
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
import BeamcProofs.Opt.Extracted.ValidatedSteps

/-! # Pure-Symbolic `FullTraceRefines` & `ProductionOptStage` Bridges for `SroaPhis`, `UnboxScalar`, and `UnrollCounted`

Completes 100% pure-symbolic `FullTraceRefines` / single-premise
`ProductionOptStage.of*FullTrace` coverage for the final 3 double-premise
Aeneas-extracted production passes in `All12/ExtractedStages.lean` — with
**zero `cbv`**, **zero edits to `Opt/Extracted/**`**, and **zero legacy
`*Cbv` rebuilds**:

1. **SROA Phis (`opt.sroa.sroa_phis`)**:
   - `edge` (`n = 1`) and `projection` (`projection_step` + `continuation` → `n ≥ 1`)
     carry **zero** `rank` obligation.
   - Only `retained` carries step-progress directly.
2. **Unbox Scalar (`opt.unbox.unbox` & `OnProjection`)**:
   - `boxResult` (`n = 1`) and `edge` (`n = 1`) carry **zero** `rank` obligation.
   - Only `rawConstant`, `compute`, and `boxParam` require a local `Nat` rank decrease.
   - Composes directly with `UnboxRankedLinked` (`unboxFloats_infinite`) for both
     `ProductionOptStage.ofUnboxScalarFullTrace` and
     `ProductionOptStage.ofUnboxScalarOnProjectionFullTrace`.
3. **Unroll Counted (`opt.spec.unroll_counted` & `opt.rewrite.forward_single_pred_params`)**:
   - `backEdge` (`sourceCosts` has 12 charged steps → `n ≥ 1`) carries **zero** `rank`
     obligation.
   - Only `pureCopy`, `check`, `remainder`, and `rollback` require a local `Nat` rank
     decrease.
   - Provides both `ProductionOptStage.ofUnrollCountedDirectFullTrace` (directly on
     `opt.spec.unroll_counted`) and `ProductionOptStage.ofUnrollCountedFullTrace`
     (the 3-phase `opt.rewrite.forward_single_pred_params` wrapper matching
     `All12/ExtractedStages.lean`).
-/

namespace BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open Spec FullMachine FullSsa Opt.Extracted
open Opt.Extracted.ProgramSimulation Opt.Extracted.LiftCfgSimulation
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.ExtractedStutteringBridge
open BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace

/-! ## Section 1: Real Extracted `opt.sroa.sroa_phis` -/

/-- Constructor-dispatched ranked site for real Aeneas-extracted `SroaPhis.Site`:
- `edge` (`n = 1`) and `projection` (`projection_step` + `continuation` → `n ≥ 1`)
  carry **zero** `rank` obligation.
- `retained` carries step-progress directly. -/
inductive SroaPhisRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : SroaPhis.Round fi p q facts next)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | edge :
      SroaPhis.PhiEdge runtime source target edit related s t →
      SroaPhisRankedSite runtime source target edit related rank s t
  | projection :
      SroaPhis.RemovedRead runtime source target edit related s t →
      SroaPhisRankedSite runtime source target edit related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      SroaPhisRankedSite runtime source target edit related rank s t

theorem SroaPhisRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SroaPhisRankedSite runtime source target edit related rank s t) :
    SroaPhis.Site runtime source target edit related s t := by
  cases site with
  | edge e => exact .edge e
  | projection r => exact .projection r
  | retained m _ => exact .retained m

theorem sroaPhisSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : SroaPhisRankedSite runtime source target edit related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | edge e =>
    have hS : FullSsa.step runtime source s =
        .next (Spec.charge runtime.sliceReds s.process.reds
          (if (if e.choose then e.sourceYes else e.sourceNo).target ≤ s.frame.point.pc then 1 else 0)).1
          (Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings) :=
      (control_edge_step runtime source s e.sourceCode e.sourceChoice e.sourceRead).step_eq
    have hT : FullSsa.step runtime target t =
        .next (Spec.charge runtime.sliceReds t.process.reds
          (if (if e.choose then e.targetYes else e.targetNo).target ≤ t.frame.point.pc then 1 else 0)).1
          (Unbox.edgeState runtime t (if e.choose then e.targetYes else e.targetNo) e.targetBindings) :=
      (control_edge_step runtime target t e.targetCode e.targetChoice e.targetRead).step_eq
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    have hlanded : related
        (Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings)
        (Unbox.edgeState runtime t (if e.choose then e.targetYes else e.targetNo) e.targetBindings) := by
      apply e.landed
      intro i phi value found selected
      apply e.bindings.scalar_read _ ?_ selected
      rw [e.scalarSlots, List.getElem?_map, found]
      rfl
    refine ⟨1,
      (Spec.charge runtime.sliceReds s.process.reds
        (if (if e.choose then e.sourceYes else e.sourceNo).target ≤ s.frame.point.pc then 1 else 0)).1 ++ [],
      Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings,
      Segment.cons hS (.nil _), hlanded, ?_, fun h => by omega⟩
    rw [List.append_nil, eraseInternalEvents_charge_fst, eraseInternalEvents_charge_fst]
  | projection r =>
    have code : CoreToFullSsa.codeAt source s =
        some (.prim ⟨.tupleGet r.index.val, [CoreToFullSsa.operand r.placement.entry edit.tuple],
          [CoreToFullSsa.slot r.placement.entry r.dst], none⟩) := r.placement.projection
    have projected := Sroa.projection_step (runtime := runtime) (t := t)
      code r.original r.selectedValue r.forwarded
    have matched := r.continuation
    rw [targetStep] at matched
    obtain ⟨actual, nextS, steps, hobs, hrel⟩ := matched
    obtain ⟨n, seg⟩ := steps_to_segment steps
    refine ⟨n + 1, [] ++ actual, nextS, Segment.cons projected.1 seg, hrel, ?_, fun h => by omega⟩
    simpa only [List.nil_append] using hobs
  | retained _ progress =>
    exact progress targetStep

structure SroaPhisRankedLinked {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    (edit : SroaPhis.Round fi p q facts next) where
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) p external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) q external = some target
  related : State World → State World → Prop
  rank : State World → State World → Nat
  start : related s₀ t₀
  sites : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → SroaPhisRankedSite runtime source target edit related rank s t

def SroaPhisRankedLinked.toLinked {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    (linked : SroaPhisRankedLinked runtime source target s₀ t₀ edit) :
    SroaPhis.Linked runtime source target s₀ t₀ edit where
  external := linked.external
  sourceProjection := linked.sourceProjection
  targetProjection := linked.targetProjection
  related := linked.related
  start := linked.start
  sites s t hreach hrel := (linked.sites s t hreach hrel).toSite

theorem sroaPhis_linked_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    (linked : SroaPhisRankedLinked runtime source target s₀ t₀ edit) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.start (fun s t hreach hrel {_ _} hstep =>
    sroaPhisSite_progress (linked.sites s t hreach hrel) hstep)

theorem extracted_sroa_phis_linked_fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {edit : SroaPhis.Round fi p q facts next}
    (linked : SroaPhisRankedLinked runtime source target s₀ t₀ edit) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.toLinked.refines.1
  infinite := sroaPhis_linked_infinite linked

theorem sroaPhis_infinite {World : Type} (runtime : Runtime World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (links : ∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
      (edit : SroaPhis.Round fi before after known updated),
      Nonempty (SroaPhisRankedLinked runtime (program before) (program after)
        (initial before) (initial after) edit)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  have history := SroaPhis.production run
  clear run
  induction history with
  | start => exact InfiniteTraceRefines.refl _ _
  | append _ edit _ prior =>
    obtain ⟨link⟩ := links edit
    exact infinite_refines_trans (sroaPhis_linked_infinite link) prior

theorem extracted_sroa_phis_fullTraceRefines {World : Type} (runtime : Runtime World)
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (links : ∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
      (edit : SroaPhis.Round fi before after known updated),
      Nonempty (SroaPhisRankedLinked runtime (program before) (program after)
        (initial before) (initial after) edit)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (SroaPhis.semantic_refinement runtime run program initial (fun edit => by
    obtain ⟨lnk⟩ := links edit; exact ⟨lnk.toLinked⟩)).1
  infinite := sroaPhis_infinite runtime run program initial links

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofSroaPhisFullTrace
    {contract : ProgramPassContract}
    {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          ∀ {before after : ssa.SsaProgram} {known updated : opt.facts.Facts}
            (edit : SroaPhis.Round fi before after known updated),
            Nonempty (SroaPhisRankedLinked runtime (program before) (program after)
              (initial before) (initial after) edit)) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofSroaPhis run program boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ, fun edit => by obtain ⟨lnk⟩ := link edit; exact ⟨lnk.toLinked⟩⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, link⟩ := links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact sroaPhis_infinite runtime run program initial link))

/-! ## Section 2: Real Extracted `opt.unbox.unbox` (Scalar Unboxing & OnProjection) -/

/-- Constructor-dispatched ranked site for real Aeneas-extracted
`UnboxScalar.IntegerSite`:
- `boxResult` (`n = 1`) and `edge` (`n = 1`) carry **zero** `rank` obligation.
- Only `rawConstant`, `compute`, and `boxParam` require a local `Nat` rank decrease.
- `retained` carries step-progress directly. -/
inductive UnboxScalarRankedIntegerSite {World : Type} (runtime : Runtime World)
    (source target : Program)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : UnboxScalar.IntRewrite p q fi facts next count)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | rawConstant {dst : ssa.ValId} {n : I64}
      (placed : Unbox.InstructionAt q (UnboxScalar.RewrittenFunction edit) target t (.ConstSmall dst n)) :
      edit.grown.val_types.val[dst.val]? = some .I64 →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst)
        (.i64 (Int64.ofInt n.val)))) →
      rank (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst)
        (.i64 (Int64.ofInt n.val)))) s < rank t s →
      UnboxScalarRankedIntegerSite runtime source target edit related rank s t
  | compute {op : U8} {l r dst lhs rhs : ssa.ValId} {a b : Int64}
      (checked : UnboxScalar.ArithmeticFacts facts fi op l r)
      (placed : Unbox.InstructionAt q (UnboxScalar.RewrittenFunction edit) target t
        (UnboxScalar.arithmeticRow op dst lhs rhs)) :
      edit.grown.val_types.val[dst.val]? = some .I64 →
      checked.leftRange.1.val ≤ a.toInt → a.toInt ≤ checked.leftRange.2.val →
      checked.rightRange.1.val ≤ b.toInt → b.toInt ≤ checked.rightRange.2.val →
      (CoreToFullSsa.operand placed.entry lhs).read t.frame.regs = some (.i64 a) →
      (CoreToFullSsa.operand placed.entry rhs).read t.frame.regs = some (.i64 b) →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst)
        (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt))))) →
      rank (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst)
        (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt))))) s < rank t s →
      UnboxScalarRankedIntegerSite runtime source target edit related rank s t
  | boxParam {dst raw : ssa.ValId} {n : Int64}
      (placed : Unbox.InstructionAt q (UnboxScalar.RewrittenFunction edit) target t (.BoxI64 dst raw)) :
      (CoreToFullSsa.operand placed.entry raw).read t.frame.regs = some (.i64 n) →
      related s (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst) (.int n.toInt))) →
      rank (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst) (.int n.toInt))) s <
        rank t s →
      UnboxScalarRankedIntegerSite runtime source target edit related rank s t
  | boxResult {op : U8} {l r dst raw : ssa.ValId} {a b : Int64}
      (checked : UnboxScalar.ArithmeticFacts facts fi op l r)
      (old : Unbox.InstructionAt p edit.analysis.original source s (UnboxScalar.arithmeticRow op dst l r))
      (placed : Unbox.InstructionAt q (UnboxScalar.RewrittenFunction edit) target t (.BoxI64 dst raw)) :
      edit.analysis.original.val_types.val[dst.val]? = some .Term →
      checked.leftRange.1.val ≤ a.toInt → a.toInt ≤ checked.leftRange.2.val →
      checked.rightRange.1.val ≤ b.toInt → b.toInt ≤ checked.rightRange.2.val →
      (CoreToFullSsa.operand old.entry l).read s.frame.regs = some (.int a.toInt) →
      (CoreToFullSsa.operand old.entry r).read s.frame.regs = some (.int b.toInt) →
      (CoreToFullSsa.operand placed.entry raw).read t.frame.regs =
        some (.i64 (Int64.ofInt ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt))) →
      (let result := .int ((SpecLoop.arithmeticOp op).eval a.toInt b.toInt)
       related (s.advance.withRegs (s.frame.regs.write (CoreToFullSsa.slot old.entry dst) result))
         (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot placed.entry dst) result))) →
      UnboxScalarRankedIntegerSite runtime source target edit related rank s t
  | edge :
      UnboxScalar.IntegerEdgeSite runtime source target edit.analysis.original
        (UnboxScalar.RewrittenFunction edit) edit.masks edit.shadow related s t →
      UnboxScalarRankedIntegerSite runtime source target edit related rank s t
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      UnboxScalarRankedIntegerSite runtime source target edit related rank s t

theorem UnboxScalarRankedIntegerSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32}
    {edit : UnboxScalar.IntRewrite p q fi facts next count}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : UnboxScalarRankedIntegerSite runtime source target edit related rank s t) :
    UnboxScalar.IntegerSite runtime source target edit related s t := by
  cases site with
  | rawConstant pl ty j _ => exact .rawConstant pl ty j
  | compute ch pl ty lo hi lo' hi' l r j _ => exact .compute ch pl ty lo hi lo' hi' l r j
  | boxParam pl rd j _ => exact .boxParam pl rd j
  | boxResult ch old pl ty lo hi lo' hi' l r v j => exact .boxResult ch old pl ty lo hi lo' hi' l r v j
  | edge e => exact .edge e
  | retained m _ => exact .retained m

theorem unboxScalarIntegerSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {p q : ssa.SsaProgram} {fi : Usize}
    {facts next : opt.facts.Facts} {count : U32}
    {edit : UnboxScalar.IntRewrite p q fi facts next count}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : UnboxScalarRankedIntegerSite runtime source target edit related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | rawConstant placed typed joined hrank =>
    have code := placed.projection.trans (UnboxScalar.raw_const_projection placed.base placed.entry _ _ typed)
    exact replayStep_progress (DualAbi.conversion_step code rfl rfl rfl) joined hrank targetStep
  | @compute op _ _ dst lhs rhs _ _ checked placed typed lo hi lo' hi' left right joined hrank =>
    have projection := UnboxScalar.raw_arithmetic_projection (f := UnboxScalar.RewrittenFunction edit)
      placed.base placed.entry (CoreToFullSsa.programLink (funIndex := none) q) (SpecLoop.arithmeticOp op)
      (dst := dst) (lhs := lhs) (rhs := rhs) typed
    rw [← UnboxScalar.arithmeticRow_eq] at projection
    have code := placed.projection.trans projection
    exact replayStep_progress (SpecLoop.wrap_step code left right) joined hrank targetStep
  | boxParam placed read joined hrank =>
    exact replayStep_progress (SpecLoop.box_step placed.projection read) joined hrank targetStep
  | @boxResult op l r dst _ a b checked old placed typed lo hi lo' hi' left right value joined =>
    have projection := UnboxScalar.boxed_arithmetic_projection (f := edit.analysis.original) old.base old.entry
      (CoreToFullSsa.programLink (funIndex := none) p) (SpecLoop.arithmeticOp op) (dst := dst) (lhs := l) (rhs := r) typed
    rw [← UnboxScalar.arithmeticRow_eq] at projection
    have oldCode := old.projection.trans projection
    have bounds := checked.bounds lo hi lo' hi'
    have strict : -(2 ^ 63 : Int) ≤ (SpecLoop.arithmeticOp op).eval a.toInt b.toInt ∧
        (SpecLoop.arithmeticOp op).eval a.toInt b.toInt < 2 ^ 63 := by
      rw [Int64.toInt_minValue, Int64.toInt_maxValue] at bounds
      change -(2 ^ 63 : Int) ≤ _ ∧ _ ≤ 2 ^ 63 - 1 at bounds
      omega
    have boxed := SpecLoop.box_step (runtime := runtime) placed.projection value
    rw [Int64.toInt_ofInt_of_le strict.1 strict.2] at boxed
    obtain ⟨evT, hT, hobsT⟩ := boxed.transition
    obtain ⟨evS, hS, hobsS⟩ := (UnboxScalar.boxed_arithmetic_step oldCode left right).transition
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1, evS ++ [], _, Segment.cons hS (.nil _), joined, ?_, fun h => by omega⟩
    rw [List.append_nil, hobsS, hobsT]
  | edge e =>
    have hS : FullSsa.step runtime source s =
        .next (Spec.charge runtime.sliceReds s.process.reds
          (if (if e.choose then e.sourceYes else e.sourceNo).target ≤ s.frame.point.pc then 1 else 0)).1
          (Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings) :=
      (control_edge_step runtime source s e.sourceCode e.sourceChoice e.sourceRead).step_eq
    have hT : FullSsa.step runtime target t =
        .next (Spec.charge runtime.sliceReds t.process.reds
          (if (if e.choose then e.targetYes else e.targetNo).target ≤ t.frame.point.pc then 1 else 0)).1
          (Unbox.edgeState runtime t (if e.choose then e.targetYes else e.targetNo) e.targetBindings) :=
      (control_edge_step runtime target t e.targetCode e.targetChoice e.targetRead).step_eq
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    refine ⟨1,
      (Spec.charge runtime.sliceReds s.process.reds
        (if (if e.choose then e.sourceYes else e.sourceNo).target ≤ s.frame.point.pc then 1 else 0)).1 ++ [],
      Unbox.edgeState runtime s (if e.choose then e.sourceYes else e.sourceNo) e.sourceBindings,
      Segment.cons hS (.nil _), e.continuation, ?_, fun h => by omega⟩
    rw [List.append_nil, eraseInternalEvents_charge_fst, eraseInternalEvents_charge_fst]
  | retained _ progress =>
    exact progress targetStep

structure UnboxScalarRankedIntegerLink {World : Type} (runtime : Runtime World)
    (source target : Program) (s₀ t₀ : State World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (edit : UnboxScalar.IntRewrite p q fi facts next count) where
  external : Exports
  sourceProjection : CoreToFullSsa.program (funIndex := none) p external = some source
  targetProjection : CoreToFullSsa.program (funIndex := none) q external = some target
  related : State World → State World → Prop
  rank : State World → State World → Nat
  initial : related s₀ t₀
  sites : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → UnboxScalarRankedIntegerSite runtime source target edit related rank s t

def UnboxScalarRankedIntegerLink.toIntegerLink {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : UnboxScalar.IntRewrite p q fi facts next count}
    (linked : UnboxScalarRankedIntegerLink runtime source target s₀ t₀ edit) :
    UnboxScalar.IntegerLink runtime source target s₀ t₀ edit where
  external := linked.external
  sourceProjection := linked.sourceProjection
  targetProjection := linked.targetProjection
  related := linked.related
  initial := linked.initial
  sites s t hreach hrel := (linked.sites s t hreach hrel).toSite

theorem unboxScalar_int_linked_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : UnboxScalar.IntRewrite p q fi facts next count}
    (linked : UnboxScalarRankedIntegerLink runtime source target s₀ t₀ edit) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter linked.initial (fun s t hreach hrel {_ _} hstep =>
    unboxScalarIntegerSite_progress (linked.sites s t hreach hrel) hstep)

theorem extracted_unbox_scalar_int_linked_fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {s₀ t₀ : State World}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    {edit : UnboxScalar.IntRewrite p q fi facts next count}
    (linked : UnboxScalarRankedIntegerLink runtime source target s₀ t₀ edit) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := linked.toIntegerLink.refines.1
  infinite := unboxScalar_int_linked_infinite linked

theorem unboxScalar_int_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ edit : UnboxScalar.IntRewrite p q fi facts next count,
      Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program q) (initial p) (initial q) edit)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  rcases UnboxScalar.integer_production run with ⟨_, rfl, _⟩ | hchanged
  · exact InfiniteTraceRefines.refl _ _
  · obtain ⟨edit⟩ := hchanged
    obtain ⟨linked⟩ := link edit
    exact unboxScalar_int_linked_infinite linked

theorem extracted_unbox_ints_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox_ints p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (link : ∀ edit : UnboxScalar.IntRewrite p q fi facts next count,
      Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program q) (initial p) (initial q) edit)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (UnboxScalar.integer_refinement runtime run program initial (fun edit => by
    obtain ⟨lnk⟩ := link edit; exact ⟨lnk.toIntegerLink⟩)).1
  infinite := unboxScalar_int_infinite runtime run program initial link

private theorem trivial_phis_steps_infinite {World : Type} (runtime : Runtime World)
    {fi : Usize} {facts : opt.facts.Facts}
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    {before : ssa.SsaProgram} {f out : ssa.SsaFunction}
    (steps : TrivialPhis.Steps facts fi f out)
    (sourceAt : before.functions.val[fi.val]? = some f)
    (stepLink : ∀ {prog : ssa.SsaProgram} {a b : ssa.SsaFunction},
      prog.functions.val[fi.val]? = some a →
      TrivialPhis.Step a facts fi b →
      InfiniteTraceRefinesAt
        (FullSsa.step runtime (program { prog with functions := prog.functions.set fi b }))
        (FullSsa.step runtime (program prog))
        (initial { prog with functions := prog.functions.set fi b })
        (initial prog)) :
    InfiniteTraceRefinesAt
      (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
      (FullSsa.step runtime (program before))
      (initial { before with functions := before.functions.set fi out })
      (initial before) := by
  induction steps generalizing before with
  | refl f =>
    have same : ({ before with functions := before.functions.set fi f } : ssa.SsaProgram) = before := by
      have h : before.functions.set fi f = before.functions := by
        apply alloc.vec.Vec.ext
        rw [alloc.vec.Vec.set_val_eq]
        obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp sourceAt
        subst hx
        exact List.set_getElem_self hi
      rw [h]
    rw [same]
    exact fun tr htr hrun => ⟨tr, htr, hrun, fun _ => Iff.rfl⟩
  | @step f mid out first rest ih =>
    have r1 := stepLink sourceAt first
    have midAt : ({ before with functions := before.functions.set fi mid } : ssa.SsaProgram).functions.val[fi.val]? =
        some mid := by
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp sourceAt
      simp [alloc.vec.Vec.set_val_eq, hi]
    have r2 := ih midAt
    have outEq : ({ { before with functions := before.functions.set fi mid } with
        functions := (before.functions.set fi mid).set fi out } : ssa.SsaProgram) =
        { before with functions := before.functions.set fi out } := by
      dsimp only
      congr 1
      apply alloc.vec.Vec.ext
      simp [alloc.vec.Vec.set_val_eq, List.set_set]
    rw [outEq] at r2
    exact infinite_refines_trans r2 r1

theorem unboxScalar_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (supported : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.SupportedScalar p q fi facts next count stages)
    (intLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
        Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program stages.ints)
          (initial p) (initial stages.ints) edit))
    (floatLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : Unbox.Rewrite stages.compared stages.floated fi stages.comparisonFacts next stages.nFloat,
        Nonempty (UnboxRankedLinked runtime (program stages.compared) (program stages.floated)
          (initial stages.compared) (initial stages.floated) edit))
    (trivLink : ∀ {before : ssa.SsaProgram} {f out : ssa.SsaFunction},
      before.functions.val[fi.val]? = some f →
      TrivialPhis.Step f next fi out →
      InfiniteTraceRefinesAt
        (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
        (FullSsa.step runtime (program before))
        (initial { before with functions := before.functions.set fi out })
        (initial before)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  obtain ⟨stages⟩ := UnboxScalar.production run
  have scope := supported stages
  have conversion := (UnboxScalar.float_conv_unchanged scope.conversion stages.conversionRun).2.1
  have squareRoot := (UnboxScalar.sqrt_unchanged scope.squareRoot stages.squareRootRun).2.1
  have truncation := (UnboxScalar.trunc_unchanged scope.truncation stages.truncRun).2.1
  have comparison := (UnboxScalar.float_cmp_unchanged scope.comparison stages.comparisonRun).2.1
  have middle := comparison.trans (truncation.trans (squareRoot.trans conversion))
  have integers := unboxScalar_int_infinite runtime stages.intRun program initial (intLink stages)
  have floats := unboxFloats_infinite runtime stages.floatRun program initial (floatLink stages)
  rw [middle] at floats
  have triv := trivial_phis_steps_infinite runtime program initial
    stages.trivialPhisSteps stages.floatedAt trivLink
  rw [← stages.outEq] at triv
  exact infinite_refines_trans triv (infinite_refines_trans floats integers)

theorem extracted_unbox_scalar_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (supported : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.SupportedScalar p q fi facts next count stages)
    (intLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
        Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program stages.ints)
          (initial p) (initial stages.ints) edit))
    (floatLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : Unbox.Rewrite stages.compared stages.floated fi stages.comparisonFacts next stages.nFloat,
        Nonempty (UnboxRankedLinked runtime (program stages.compared) (program stages.floated)
          (initial stages.compared) (initial stages.floated) edit))
    (trivLink : ∀ {before : ssa.SsaProgram} {f out : ssa.SsaFunction},
      before.functions.val[fi.val]? = some f →
      TrivialPhis.Step f next fi out →
      ForwardRewrite.Refines runtime (program before)
        (program { before with functions := before.functions.set fi out })
        (initial before)
        (initial { before with functions := before.functions.set fi out }) ∧
      InfiniteTraceRefinesAt
        (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
        (FullSsa.step runtime (program before))
        (initial { before with functions := before.functions.set fi out })
        (initial before)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (UnboxScalar.semantic_refinement runtime run program initial supported
    (fun stages edit => by obtain ⟨lnk⟩ := intLink stages edit; exact ⟨lnk.toIntegerLink⟩)
    (fun stages edit => by obtain ⟨lnk⟩ := floatLink stages edit; exact ⟨lnk.toLinked⟩)
    (fun sourceAt step => (trivLink sourceAt step).1)).1
  infinite := unboxScalar_infinite runtime run program initial supported intLink floatLink
    (fun sourceAt step => (trivLink sourceAt step).2)

theorem unboxScalar_on_projection_infinite {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (external : Exports)
    (projection : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      CoreToFullSsa.program (funIndex := none) stages.ints external = some (program stages.ints))
    (conversion : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoConversion stages.ints fi stages.intFacts)
    (squareRoot : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoSqrt stages.converted fi stages.conversionFacts)
    (truncation : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoTrunc stages.squareRoot fi stages.squareRootFacts)
    (intLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
        Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program stages.ints)
          (initial p) (initial stages.ints) edit))
    (floatLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : Unbox.Rewrite stages.compared stages.floated fi stages.comparisonFacts next stages.nFloat,
        Nonempty (UnboxRankedLinked runtime (program stages.compared) (program stages.floated)
          (initial stages.compared) (initial stages.floated) edit))
    (trivLink : ∀ {before : ssa.SsaProgram} {f out : ssa.SsaFunction},
      before.functions.val[fi.val]? = some f →
      TrivialPhis.Step f next fi out →
      InfiniteTraceRefinesAt
        (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
        (FullSsa.step runtime (program before))
        (initial { before with functions := before.functions.set fi out })
        (initial before)) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (program q))
      (FullSsa.step runtime (program p)) (initial q) (initial p) := by
  apply unboxScalar_infinite runtime run program initial ?_ intLink floatLink trivLink
  intro stages
  have conv := conversion stages
  have converted := (UnboxScalar.float_conv_unchanged conv stages.conversionRun).2.1
  have sqrt := squareRoot stages
  have square := (UnboxScalar.sqrt_unchanged sqrt stages.squareRootRun).2.1
  have trunc := truncation stages
  have truncated := (UnboxScalar.trunc_unchanged trunc stages.truncRun).2.1
  have projectedTruncated := projection stages
  rw [← converted, ← square, ← truncated] at projectedTruncated
  exact ⟨conv, sqrt, trunc, UnboxScalar.no_comparison_of_projection projectedTruncated⟩

theorem extracted_unbox_scalar_on_projection_fullTraceRefines {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (initial : ssa.SsaProgram → State World)
    (external : Exports)
    (projection : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      CoreToFullSsa.program (funIndex := none) stages.ints external = some (program stages.ints))
    (conversion : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoConversion stages.ints fi stages.intFacts)
    (squareRoot : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoSqrt stages.converted fi stages.conversionFacts)
    (truncation : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoTrunc stages.squareRoot fi stages.squareRootFacts)
    (intLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
        Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program stages.ints)
          (initial p) (initial stages.ints) edit))
    (floatLink : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      ∀ edit : Unbox.Rewrite stages.compared stages.floated fi stages.comparisonFacts next stages.nFloat,
        Nonempty (UnboxRankedLinked runtime (program stages.compared) (program stages.floated)
          (initial stages.compared) (initial stages.floated) edit))
    (trivLink : ∀ {before : ssa.SsaProgram} {f out : ssa.SsaFunction},
      before.functions.val[fi.val]? = some f →
      TrivialPhis.Step f next fi out →
      ForwardRewrite.Refines runtime (program before)
        (program { before with functions := before.functions.set fi out })
        (initial before)
        (initial { before with functions := before.functions.set fi out }) ∧
      InfiniteTraceRefinesAt
        (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
        (FullSsa.step runtime (program before))
        (initial { before with functions := before.functions.set fi out })
        (initial before)) :
    FullTraceRefines runtime (program p) (program q) (initial p) (initial q) where
  finite := (UnboxScalar.semantic_refinement_on_projection runtime run program initial external
    projection conversion squareRoot truncation
    (fun stages edit => by obtain ⟨lnk⟩ := intLink stages edit; exact ⟨lnk.toIntegerLink⟩)
    (fun stages edit => by obtain ⟨lnk⟩ := floatLink stages edit; exact ⟨lnk.toLinked⟩)
    (fun sourceAt step => (trivLink sourceAt step).1)).1
  infinite := unboxScalar_on_projection_infinite runtime run program initial external
    projection conversion squareRoot truncation intLink floatLink
    (fun sourceAt step => (trivLink sourceAt step).2)

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofUnboxScalarFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program)
    {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (supported : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.SupportedScalar p q fi facts next count stages)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
              Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program stages.ints)
                (initial p) (initial stages.ints) edit)) ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : Unbox.Rewrite stages.compared stages.floated fi stages.comparisonFacts next stages.nFloat,
              Nonempty (UnboxRankedLinked runtime (program stages.compared) (program stages.floated)
                (initial stages.compared) (initial stages.floated) edit)) ∧
          (∀ {before : ssa.SsaProgram} {f out : ssa.SsaFunction},
            before.functions.val[fi.val]? = some f →
            TrivialPhis.Step f next fi out →
            ForwardRewrite.Refines runtime (program before)
              (program { before with functions := before.functions.set fi out })
              (initial before)
              (initial { before with functions := before.functions.set fi out }) ∧
            InfiniteTraceRefinesAt
              (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
              (FullSsa.step runtime (program before))
              (initial { before with functions := before.functions.set fi out })
              (initial before))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofUnboxScalar run program boundary supported
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, intLink, floatLink, trivLink⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ,
        fun stages edit => by obtain ⟨lnk⟩ := intLink stages edit; exact ⟨lnk.toIntegerLink⟩,
        fun stages edit => by obtain ⟨lnk⟩ := floatLink stages edit; exact ⟨lnk.toLinked⟩,
        fun sourceAt step => (trivLink sourceAt step).1⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, intLink, floatLink, trivLink⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact unboxScalar_infinite runtime run program initial supported intLink floatLink
        (fun sourceAt step => (trivLink sourceAt step).2)))

theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofUnboxScalarOnProjectionFullTrace
    {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts} {count : U32}
    (run : opt.unbox.unbox p fi facts = ok (count, q, next))
    (program : ssa.SsaProgram → Program) (external : Exports)
    (lowered : CoreToFullSsa.program (funIndex := none) q external = some (program q))
    (boundary : StageBoundary (program p) (program q))
    (projection : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      CoreToFullSsa.program (funIndex := none) stages.ints external = some (program stages.ints))
    (conversion : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoConversion stages.ints fi stages.intFacts)
    (squareRoot : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoSqrt stages.converted fi stages.conversionFacts)
    (truncation : ∀ stages : UnboxScalar.Sequence p q fi facts next count,
      UnboxScalar.NoTrunc stages.squareRoot fi stages.squareRootFacts)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (program p).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (program p) →
        call.entry (program q) = some t → call.entry (program p) = some s →
        ∃ initial : ssa.SsaProgram → State World,
          initial p = State.initial s process call.args ∧
          initial q = State.initial t process call.args ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : UnboxScalar.IntRewrite p stages.ints fi facts stages.intFacts stages.nInt,
              Nonempty (UnboxScalarRankedIntegerLink runtime (program p) (program stages.ints)
                (initial p) (initial stages.ints) edit)) ∧
          (∀ stages : UnboxScalar.Sequence p q fi facts next count,
            ∀ edit : Unbox.Rewrite stages.compared stages.floated fi stages.comparisonFacts next stages.nFloat,
              Nonempty (UnboxRankedLinked runtime (program stages.compared) (program stages.floated)
                (initial stages.compared) (initial stages.floated) edit)) ∧
          (∀ {before : ssa.SsaProgram} {f out : ssa.SsaFunction},
            before.functions.val[fi.val]? = some f →
            TrivialPhis.Step f next fi out →
            ForwardRewrite.Refines runtime (program before)
              (program { before with functions := before.functions.set fi out })
              (initial before)
              (initial { before with functions := before.functions.set fi out }) ∧
            InfiniteTraceRefinesAt
              (FullSsa.step runtime (program { before with functions := before.functions.set fi out }))
              (FullSsa.step runtime (program before))
              (initial { before with functions := before.functions.set fi out })
              (initial before))) :
    ProductionOptStage contract (program p) (program q) :=
  ProductionOptStage.ofUnboxScalarOnProjection run program external boundary
    projection conversion squareRoot truncation
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, intLink, floatLink, trivLink⟩ :=
        links runtime valid linked call process validCall ht hs
      exact ⟨initial, hP, hQ,
        fun stages edit => by obtain ⟨lnk⟩ := intLink stages edit; exact ⟨lnk.toIntegerLink⟩,
        fun stages edit => by obtain ⟨lnk⟩ := floatLink stages edit; exact ⟨lnk.toLinked⟩,
        fun sourceAt step => (trivLink sourceAt step).1⟩)
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hP, hQ, intLink, floatLink, trivLink⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hP, ← hQ]
      exact unboxScalar_on_projection_infinite runtime run program initial external
        projection conversion squareRoot truncation intLink floatLink
        (fun sourceAt step => (trivLink sourceAt step).2)))

/-! ## Section 3: Real Extracted `opt.spec.unroll_counted` (& 3-Phase Forward Rewrite) -/

private theorem sourceCosts_ne_nil (cost : Nat) (outwardBack : Bool) :
    UnrollSimulation.sourceCosts cost outwardBack ≠ [] := by
  cases outwardBack <;> simp [UnrollSimulation.sourceCosts]

/-- Constructor-dispatched ranked site for real Aeneas-extracted
`UnrollSimulation.IntegerSite`:
- `backEdge` (`sourceCosts` has 12 charged steps → `n ≥ 1`) carries **zero**
  `rank` obligation.
- Only `pureCopy`, `check`, `remainder`, and `rollback` require a local `Nat`
  rank decrease.
- `retained` carries step-progress directly. -/
inductive UnrollRankedSite {World : Type} (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : UnrollCounted.IntegerGroup before after c)
    (related : State World → State World → Prop)
    (rank : State World → State World → Nat) (s t : State World) : Prop where
  | retained :
      MatchStep (FullSsa.step runtime source) related s (FullSsa.step runtime target t) →
      (∀ {output t'}, FullSsa.step runtime target t = .next output t' →
        ∃ n trace s',
          Segment (FullSsa.step runtime source) s n trace s' ∧
          related s' t' ∧
          eraseInternalEvents trace = eraseInternalEvents output ∧
          (n = 0 → rank t' s' < rank t s)) →
      UnrollRankedSite runtime source target group related rank s t
  | pureCopy {op operands dst fail args result} :
      CoreToFullSsa.codeAt target t = some (.prim ⟨op, operands, [dst], fail⟩) →
      operands.mapM (Operand.read t.frame.regs) = some args →
      Prim.eval runtime t.currentModule t.process op args = .values [result] t.process →
      related s (t.advance.withRegs (t.frame.regs.write dst result)) →
      rank (t.advance.withRegs (t.frame.regs.write dst result)) s < rank t s →
      UnrollRankedSite runtime source target group related rank s t
  | check :
      UnrollSimulation.CheckSite group target t →
      related s (t.charge runtime group.groupCost.val).2.advance →
      rank (t.charge runtime group.groupCost.val).2.advance s < rank t s →
      UnrollRankedSite runtime source target group related rank s t
  | backEdge {sf outwardBack} (site : UnrollSimulation.BackEdgeSite group target t) :
      UnrollSimulation.Segment runtime source s (UnrollSimulation.sourceCosts c.cost.val outwardBack) sf →
      related sf (site.finish runtime) →
      UnrollRankedSite runtime source target group related rank s t
  | remainder {cost tf} :
      LiftCfgSimulation.ControlStep runtime target t cost tf →
      related s tf →
      rank tf s < rank t s →
      UnrollRankedSite runtime source target group related rank s t
  | rollback {op operands dst args exception base index destination}
      {groupFn : ssa.SsaFunction} {startMap : alloc.vec.Vec ssa.ValId}
      (copy : UnrollCounted.DeoptCopy groupFn c startMap index) :
      after.blocks.val[index.val]? = some copy.copied →
      destination = CoreToFullSsa.blockPc after base index.val →
      CoreToFullSsa.codeAt target t = some (.prim ⟨op, operands, [dst], some destination⟩) →
      operands.mapM (Operand.read t.frame.regs) = some args →
      Prim.eval runtime t.currentModule t.process op args = .failed exception t.process →
      (let finish := if destination ≤ t.frame.point.pc then (t.charge runtime 1).2 else t
       related s (finish.atPc destination)) →
      (let finish := if destination ≤ t.frame.point.pc then (t.charge runtime 1).2 else t
       rank (finish.atPc destination) s < rank t s) →
      UnrollRankedSite runtime source target group related rank s t

theorem UnrollRankedSite.toSite {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : UnrollCounted.IntegerGroup before after c}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : UnrollRankedSite runtime source target group related rank s t) :
    UnrollSimulation.IntegerSite runtime source target group related s t := by
  cases site with
  | retained m _ => exact .retained m
  | pureCopy pl rd ev j _ => exact .pureCopy pl rd ev j
  | check ch j _ => exact .check ch j
  | backEdge ed seg j => exact .backEdge ed seg j
  | remainder ed j _ => exact .remainder ed j
  | rollback cp blk dest pl rd fail j _ => exact .rollback cp blk dest pl rd fail j

theorem unrollSite_progress {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : UnrollCounted.IntegerGroup before after c}
    {related : State World → State World → Prop}
    {rank : State World → State World → Nat} {s t : State World}
    (site : UnrollRankedSite runtime source target group related rank s t)
    {output : Trace} {t' : State World}
    (targetStep : FullSsa.step runtime target t = .next output t') :
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      related s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents output ∧
      (n = 0 → rank t' s' < rank t s) := by
  cases site with
  | retained _ progress =>
    exact progress targetStep
  | pureCopy placed read eval joined hrank =>
    have hT := UnrollSimulation.primitive_step runtime target t placed read eval
    rw [hT, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, rfl, fun _ => hrank⟩
  | check ch joined hrank =>
    rw [(ch.transition runtime).step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, (eraseInternalEvents_charge_fst _ _ _).symm, fun _ => hrank⟩
  | @backEdge sf outwardBack edge path joined =>
    rw [(edge.transition runtime).step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    obtain ⟨n, trace, seg, hobs, hzero⟩ := unrollSegment_to_fullSegment path
    refine ⟨n, trace, sf, seg, joined, ?_, fun h0 => ?_⟩
    · rw [hobs, eraseInternalEvents_charge_fst]
    · exact (sourceCosts_ne_nil c.cost.val outwardBack (hzero h0).1).elim
  | remainder edge joined hrank =>
    rw [edge.step_eq, TracedStep.next.injEq] at targetStep
    obtain ⟨rfl, rfl⟩ := targetStep
    exact ⟨0, [], s, .nil s, joined, (eraseInternalEvents_charge_fst _ _ _).symm, fun _ => hrank⟩
  | @rollback _ _ _ _ _ _ _ destination _ _ _ _ _ placed read failed joined hrank =>
    have hT := UnrollSimulation.deopt_jump runtime target t placed read failed
    rw [hT] at targetStep
    unfold FullMachine.jump at targetStep
    split at targetStep
    · rename_i backward
      rw [TracedStep.next.injEq] at targetStep
      obtain ⟨rfl, rfl⟩ := targetStep
      simp only [backward, ↓reduceIte] at joined hrank
      exact ⟨0, [], s, .nil s, joined, (eraseInternalEvents_charge_fst _ _ _).symm, fun _ => hrank⟩
    · rename_i outward
      rw [TracedStep.next.injEq] at targetStep
      obtain ⟨rfl, rfl⟩ := targetStep
      simp only [outward, ↓reduceIte] at joined hrank
      exact ⟨0, [], s, .nil s, joined, rfl, fun _ => hrank⟩

structure UnrollRankedProjection {World : Type} (runtime : Runtime World)
    (source target : Program)
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : UnrollCounted.IntegerGroup before after c) (s₀ t₀ : State World) where
  related : State World → State World → Prop
  rank : State World → State World → Nat
  start : related s₀ t₀
  cover : ∀ s t, PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target) s₀ t₀ s t →
    related s t → UnrollRankedSite runtime source target group related rank s t

def UnrollRankedProjection.toProjection {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : UnrollCounted.IntegerGroup before after c} {s₀ t₀ : State World}
    (proj : UnrollRankedProjection runtime source target group s₀ t₀) :
    UnrollSimulation.IntegerProjection runtime source target group s₀ t₀ where
  related := proj.related
  start := proj.start
  cover s t hreach hrel := (proj.cover s t hreach hrel).toSite

theorem unroll_group_infinite {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : UnrollCounted.IntegerGroup before after c} {s₀ t₀ : State World}
    (proj : UnrollRankedProjection runtime source target group s₀ t₀) :
    InfiniteTraceRefinesAt (FullSsa.step runtime target) (FullSsa.step runtime source) t₀ s₀ :=
  infinite_refines_of_paired_stutter proj.start (fun s t hreach hrel {_ _} hstep =>
    unrollSite_progress (proj.cover s t hreach hrel) hstep)

theorem extracted_unroll_group_fullTraceRefines {World : Type} {runtime : Runtime World}
    {source target : Program} {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : UnrollCounted.IntegerGroup before after c} {s₀ t₀ : State World}
    (proj : UnrollRankedProjection runtime source target group s₀ t₀) :
    FullTraceRefines runtime source target s₀ t₀ where
  finite := proj.toProjection.refines.1
  infinite := unroll_group_infinite proj

theorem unrollCounted_infinite {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.spec.unroll_counted before = ok (count, after))
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (integer : ∀ p : UnrollCounted.Production before after count,
      ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ p : UnrollCounted.Production before after count,
      ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
        UnrollCounted.Applied p.found before k current →
        p.found.val[k.val]? = some c →
        ∀ group : UnrollCounted.IntegerGroup current updated c,
          Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
            (initial current) (initial updated))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (code after))
      (FullSsa.step runtime (code before)) (initial after) (initial before) := by
  obtain ⟨p⟩ := UnrollCounted.production run
  have groups (n : Usize) (f : ssa.SsaFunction) (history : UnrollCounted.Applied p.found before n f) :
      InfiniteTraceRefinesAt (FullSsa.step runtime (code f))
        (FullSsa.step runtime (code before)) (initial f) (initial before) := by
    induction history with
    | initial => exact InfiniteTraceRefines.refl _ _
    | next past row taken _ ih =>
      have eligible := integer p _ (List.mem_of_getElem? row)
      obtain ⟨group⟩ := UnrollCounted.integer_group eligible taken
      obtain ⟨cert⟩ := cover p past row group
      exact infinite_refines_trans (unroll_group_infinite cert) ih
  exact groups _ _ p.applied

theorem extracted_unroll_counted_fullTraceRefines {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.spec.unroll_counted before = ok (count, after))
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (integer : ∀ p : UnrollCounted.Production before after count,
      ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ p : UnrollCounted.Production before after count,
      ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
        UnrollCounted.Applied p.found before k current →
        p.found.val[k.val]? = some c →
        ∀ group : UnrollCounted.IntegerGroup current updated c,
          Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
            (initial current) (initial updated))) :
    FullTraceRefines runtime (code before) (code after) (initial before) (initial after) where
  finite := (UnrollSimulation.semantic_refinement runtime run code initial integer
    (fun p {_ _ _ _} past row group => by obtain ⟨cert⟩ := cover p past row group; exact ⟨cert.toProjection⟩)).1
  infinite := unrollCounted_infinite runtime run code initial integer cover

/-- Direct single-premise `ProductionOptStage` constructor for `opt.spec.unroll_counted`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofUnrollCountedDirectFullTrace
    {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.spec.unroll_counted before = ok (count, after))
    (code : ssa.SsaFunction → Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) targetCore external = some (code after))
    (boundary : StageBoundary (code before) (code after))
    (integer : ∀ p : UnrollCounted.Production before after count,
      ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (code before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (code before) →
        call.entry (code after) = some t → call.entry (code before) = some s →
        ∃ initial : ssa.SsaFunction → State World,
          initial before = State.initial s process call.args ∧
          initial after = State.initial t process call.args ∧
          ∀ p : UnrollCounted.Production before after count,
            ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
              UnrollCounted.Applied p.found before k current →
              p.found.val[k.val]? = some c →
              ∀ group : UnrollCounted.IntegerGroup current updated c,
                Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
                  (initial current) (initial updated))) :
    ProductionOptStage contract (code before) (code after) :=
  .ofRefines boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hBefore, hAfter, cover⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hBefore, ← hAfter]
      exact UnrollSimulation.semantic_refinement runtime run code initial integer
        (fun p {_ _ _ _} past row group => by obtain ⟨cert⟩ := cover p past row group; exact ⟨cert.toProjection⟩))
    (StageProgress.ofCoreLowering lowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hBefore, hAfter, cover⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hBefore, ← hAfter]
      exact unrollCounted_infinite runtime run code initial integer cover))

/-- 3-phase `opt.rewrite.forward_single_pred_params` (`Forwarding` → `unroll_counted` →
`remat_consts`) infinite-trace refinement, composing `FullTraceRefines` for forwarding
and rematerialization with `unrollCounted_infinite`. -/
theorem forward_rewrite_unroll_infinite {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo before count after)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (forward : ∀ {f n}, ForwardRewrite.Forwarding before f n →
      InfiniteTraceRefinesAt (FullSsa.step runtime (code f))
        (FullSsa.step runtime (code before)) (initial f) (initial before))
    (remat : ∀ {f n}, opt.rewrite.remat_consts f = ok (n, after) →
      InfiniteTraceRefinesAt (FullSsa.step runtime (code after))
        (FullSsa.step runtime (code f)) (initial after) (initial f))
    (integer : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u,
          ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
            UnrollCounted.Applied p.found f k current → p.found.val[k.val]? = some c →
            ∀ group : UnrollCounted.IntegerGroup current updated c,
              Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
                (initial current) (initial updated))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime (code after))
      (FullSsa.step runtime (code before)) (initial after) (initial before) := by
  obtain ⟨_, unrolled, _, _, _, _, ⟨first⟩, middle, last, _, _⟩ := ForwardRewrite.production_stages run
  have rematStage : InfiniteTraceRefinesAt (FullSsa.step runtime (code after))
      (FullSsa.step runtime (code unrolled)) (initial after) (initial unrolled) := by
    rcases last with ⟨_, raw⟩ | same | ⟨_, raw, _⟩
    · exact remat raw
    · subst same; exact InfiniteTraceRefines.refl _ _
    · exact remat raw
  exact infinite_refines_trans rematStage
    (infinite_refines_trans
      (unrollCounted_infinite runtime middle code initial (integer first middle) (cover first middle))
      (forward first))

/-- 3-phase `opt.rewrite.forward_single_pred_params` (`Forwarding` → `unroll_counted` →
`remat_consts`) `FullTraceRefines` theorem, composing `FullTraceRefines` for forwarding
and rematerialization with `extracted_unroll_counted_fullTraceRefines`. -/
theorem extracted_forward_rewrite_unroll_fullTraceRefines {World : Type} (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo before count after)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (forward : ∀ {f n}, ForwardRewrite.Forwarding before f n →
      FullTraceRefines runtime (code before) (code f) (initial before) (initial f))
    (remat : ∀ {f n}, opt.rewrite.remat_consts f = ok (n, after) →
      FullTraceRefines runtime (code f) (code after) (initial f) (initial after))
    (integer : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u,
          ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
            UnrollCounted.Applied p.found f k current → p.found.val[k.val]? = some c →
            ∀ group : UnrollCounted.IntegerGroup current updated c,
              Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
                (initial current) (initial updated))) :
    FullTraceRefines runtime (code before) (code after) (initial before) (initial after) := by
  obtain ⟨_, unrolled, _, _, _, _, ⟨first⟩, middle, last, _, _⟩ := ForwardRewrite.production_stages run
  have rematStage : FullTraceRefines runtime (code unrolled) (code after) (initial unrolled) (initial after) := by
    rcases last with ⟨_, raw⟩ | same | ⟨_, raw, _⟩
    · exact remat raw
    · subst same; exact .refl runtime _ _
    · exact remat raw
  exact (forward first).trans
    ((extracted_unroll_counted_fullTraceRefines runtime middle code initial
        (integer first middle) (cover first middle)).trans rematStage)

/-- Single-premise `ProductionOptStage` constructor for the 3-phase
`opt.rewrite.forward_single_pred_params` (`Forwarding` → `unroll_counted` → `remat_consts`),
replacing the double-premise `ofUnrollCountedClosed` with pure `FullTraceRefines`
sub-premises and zero separate `PairedStepProgress`. -/
theorem _root_.BeamcProofs.Opt.FullPassSound.ProductionOptStage.ofUnrollCountedFullTrace
    {contract : ProgramPassContract}
    {before after : ssa.SsaFunction} {count : U32}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo before count after)
    (code : ssa.SsaFunction → Program)
    {targetCore : ssa.SsaProgram} {external : Exports}
    (lowered : CoreToFullSsa.program (funIndex := none) targetCore external = some (code after))
    (boundary : StageBoundary (code before) (code after))
    (integer : ∀ {f g n}, ForwardRewrite.Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : UnrollCounted.Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (code before).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (code before) →
        call.entry (code after) = some t → call.entry (code before) = some s →
        ∃ initial : ssa.SsaFunction → State World,
          initial before = State.initial s process call.args ∧
          initial after = State.initial t process call.args ∧
          (∀ {f n}, ForwardRewrite.Forwarding before f n →
            FullTraceRefines runtime (code before) (code f) (initial before) (initial f)) ∧
          (∀ {f n}, opt.rewrite.remat_consts f = ok (n, after) →
            FullTraceRefines runtime (code f) (code after) (initial f) (initial after)) ∧
          (∀ {f g n}, ForwardRewrite.Forwarding before f n →
            ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
              ∀ p : UnrollCounted.Production f g u,
                ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
                  UnrollCounted.Applied p.found f k current → p.found.val[k.val]? = some c →
                  ∀ group : UnrollCounted.IntegerGroup current updated c,
                    Nonempty (UnrollRankedProjection runtime (code current) (code updated) group
                      (initial current) (initial updated)))) :
    ProductionOptStage contract (code before) (code after) :=
  ProductionOptStage.ofFullTraceRefines lowered boundary
    (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨initial, hBefore, hAfter, forward, remat, cover⟩ :=
        links runtime valid linked call process validCall ht hs
      rw [← hBefore, ← hAfter]
      exact extracted_forward_rewrite_unroll_fullTraceRefines runtime run code initial
        forward remat integer cover)

end BeamcProofs.Opt.FullPassSound.ExtractedPassFullTraceComplete
