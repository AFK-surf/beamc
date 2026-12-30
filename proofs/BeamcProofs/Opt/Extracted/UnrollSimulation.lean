import BeamcProofs.Opt.Extracted.UnrollCounted
import BeamcProofs.Opt.Extracted.LiftCfgSimulation
import BeamcProofs.Opt.Extracted.ValidatedSteps

namespace BeamcProofs.Opt.Extracted.UnrollSimulation

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec
open FullMachine FullSsa FullPassSound
open ForwardRewrite UnrollCounted ProgramSimulation

/-- The signed change in the counter at each copy, including Rust's
separate subtract case. -/
def counterDelta (subtract : Bool) (amount : Int) : Int :=
  if subtract then -amount else amount

/-- The arithmetic test emitted for the integer group is strict. On its
fast arm, the four omitted equality tests are false and every computed
counter stays between the entering value and the original stop value. -/
theorem guarded_counter {start stop delta limit : Int} {descending : Bool}
    (boundary : limit = stop - 4 * delta)
    (direction : if descending then delta < 0 else 0 < delta)
    (fast : if descending then limit < start else start < limit)
    (i : Nat) (index : i ≤ 4) :
    min start stop ≤ start + (i : Int) * delta ∧
      start + (i : Int) * delta ≤ max start stop ∧
      start + (i : Int) * delta ≠ stop := by
  have iterations : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  cases descending <;> simp only [Bool.false_eq_true, ↓reduceIte] at direction fast
  · have order : start ≤ stop := by omega
    rw [min_eq_left order, max_eq_right order]
    rcases iterations with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  · have order : stop ≤ start := by omega
    rw [min_eq_right order, max_eq_left order]
    rcases iterations with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private theorem toInt_ofInt_exact {n : Int}
    (within : Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt) :
    (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · simpa [Int64.size, Int64.toInt_minValue] using within.1
  · simp only [Int64.size, Int64.toInt_maxValue] at within ⊢
    omega

private theorem toInt_bounds (n : Int64) :
    Int64.minValue.toInt ≤ n.toInt ∧ n.toInt ≤ Int64.maxValue.toInt :=
  ⟨by simpa only [Int64.toInt_minValue] using n.le_toInt, n.toInt_le⟩

private theorem checked_counter_eval {World : Type} (runtime : Runtime World) (caller : Nat)
    (process : Process World) (op : I64Op) (a b : Int64) (result : Int)
    (compute : op.eval a.toInt b.toInt = result)
    (bounded : Int64.minValue.toInt ≤ result ∧ result ≤ Int64.maxValue.toInt) :
    Prim.eval runtime caller process (.checkedI64 op) [.i64 a, .i64 b] =
      .values [.i64 (Int64.ofInt result)] process := by
  change (if Int64.minValue.toInt ≤ op.eval a.toInt b.toInt ∧
      op.eval a.toInt b.toInt ≤ Int64.maxValue.toInt then
    PrimOutcome.values [.i64 (Int64.ofInt (op.eval a.toInt b.toInt))] process
    else PrimOutcome.failed _ process []) = _
  rw [compute]
  split
  · rfl
  · contradiction

/-- One source counter instruction and its cumulative-offset copy both
take the successful FullSsa primitive step with the same value. -/
theorem checked_counter_agrees {World : Type} (runtime : Runtime World) (caller : Nat)
    (source target : Process World) (subtract : Bool) (initial stop amount : Int64)
    (limit : Int) (descending : Bool) (i : Nat) (index : i < 4)
    (boundary : limit = stop.toInt - 4 * counterDelta subtract amount.toInt)
    (direction : if descending then counterDelta subtract amount.toInt < 0
      else 0 < counterDelta subtract amount.toInt)
    (fast : if descending then limit < initial.toInt else initial.toInt < limit)
    (offset : Int64) (offsetValue : offset.toInt = (i + 1 : Nat) * amount.toInt) :
    let op := if subtract then I64Op.sub else I64Op.add
    let prior := initial.toInt + (i : Int) * counterDelta subtract amount.toInt
    let next := initial.toInt + (i + 1 : Nat) * counterDelta subtract amount.toInt
    Prim.eval runtime caller source (.checkedI64 op) [.i64 (Int64.ofInt prior), .i64 amount] =
      .values [.i64 (Int64.ofInt next)] source ∧
    Prim.eval runtime caller target (.checkedI64 op) [.i64 initial, .i64 offset] =
      .values [.i64 (Int64.ofInt next)] target := by
  let delta := counterDelta subtract amount.toInt
  have prior := guarded_counter boundary direction fast i (by omega)
  have next := guarded_counter boundary direction fast (i + 1) (by omega)
  have lower := le_min (toInt_bounds initial).1 (toInt_bounds stop).1
  have upper := max_le (toInt_bounds initial).2 (toInt_bounds stop).2
  have beforeBound : Int64.minValue.toInt ≤ initial.toInt + (i : Int) * delta ∧
      initial.toInt + (i : Int) * delta ≤ Int64.maxValue.toInt :=
    ⟨lower.trans prior.1, prior.2.1.trans upper⟩
  have afterBound : Int64.minValue.toInt ≤ initial.toInt + (i + 1 : Nat) * delta ∧
      initial.toInt + (i + 1 : Nat) * delta ≤ Int64.maxValue.toInt :=
    ⟨lower.trans next.1, next.2.1.trans upper⟩
  dsimp only
  constructor
  · apply checked_counter_eval
    · rw [toInt_ofInt_exact beforeBound]
      cases subtract <;> simp [delta, counterDelta, I64Op.eval, add_mul, sub_eq_add_neg, add_assoc]
      exact add_comm _ _
    · exact afterBound
  · apply checked_counter_eval
    · rw [offsetValue]
      cases subtract <;> simp [counterDelta, I64Op.eval, sub_eq_add_neg]
    · exact afterBound

/-- Connect the constant at the selected production offset to the
source counter step and the copied, group-relative primitive evaluation. -/
theorem group_counter_agrees {World : Type} (runtime : Runtime World) (caller : Nat)
    (source target : Process World) {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) (initial stop : Int64) (subtract : Bool) (i : Nat)
    {offsetId : ssa.ValId} (offsetRead : group.stepIds[i]? = some offsetId)
    (boundary : c.group_limit.val = stop.toInt - 4 * counterDelta subtract c.step_amount.val)
    (direction : if c.descending then counterDelta subtract c.step_amount.val < 0
      else 0 < counterDelta subtract c.step_amount.val)
    (fast : if c.descending then c.group_limit.val < initial.toInt else initial.toInt < c.group_limit.val) :
    let op := if subtract then I64Op.sub else I64Op.add
    let prior := initial.toInt + (i : Int) * counterDelta subtract c.step_amount.val
    let next := initial.toInt + (i + 1 : Nat) * counterDelta subtract c.step_amount.val
    ∃ payload : I64,
      group.installedHeader.instrs.val[group.headerPrefix.length + i]? = some (.ConstSmall offsetId payload) ∧
      Prim.eval runtime caller source (.checkedI64 op)
        [.i64 (Int64.ofInt prior), .i64 (Int64.ofBitVec c.step_amount.bv)] =
          .values [.i64 (Int64.ofInt next)] source ∧
      Prim.eval runtime caller target (.checkedI64 op)
        [.i64 initial, .i64 (Int64.ofBitVec payload.bv)] = .values [.i64 (Int64.ofInt next)] target := by
  obtain ⟨payload, placed, payloadValue⟩ := group.offsetCode.payload offsetRead
  have someIndex := (List.getElem?_eq_some_iff.mp offsetRead).1
  have lengths := group.offsetCode.lengths
  have index : i < 4 := by omega
  have inside := (List.getElem?_eq_some_iff.mp placed).1
  refine ⟨payload, ?_, ?_⟩
  · rw [group.headerCode, List.append_assoc, List.getElem?_append_right (by omega)]
    have adjust : group.headerPrefix.length + i - group.headerPrefix.length = i := by omega
    rw [adjust, List.getElem?_append_left inside]
    exact placed
  · exact checked_counter_agrees runtime caller source target subtract initial stop
      (Int64.ofBitVec c.step_amount.bv) c.group_limit.val c.descending i index
      boundary direction fast (Int64.ofBitVec payload.bv) payloadValue

/-- The FullSsa primitive of a lowered raw I64 counter row with exit `fail`: wrapping without
an exit, checked with one (`CoreToFullSsa.instr_i64_arith_op`, `loweredCounter_instr`). -/
def loweredCounter (op : I64Op) (fail : Option ssa.BlockId) : Prim :=
  if fail.isNone then .wrapI64 op else .checkedI64 op

theorem loweredCounter_instr {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {dst lhs rhs : ssa.ValId} {fail : Option ssa.BlockId} {link : CoreToFullSsa.Link}
    {pb : PrimBlock} (i64 : f.val_types.val[dst.val]? = some .I64) :
    (CoreToFullSsa.instr f base entry (.Add dst lhs rhs fail) link = some (.prim pb) →
      pb.op = loweredCounter .add fail) ∧
    (CoreToFullSsa.instr f base entry (.Sub dst lhs rhs fail) link = some (.prim pb) →
      pb.op = loweredCounter .sub fail) :=
  ⟨(CoreToFullSsa.instr_i64_arith_op i64).1, (CoreToFullSsa.instr_i64_arith_op i64).2.1⟩

/-- Exact = wrapped at the unroll counter step: where the checked counter step succeeds,
the lowered counter row gives the same value, whichever exit it has. -/
theorem lowered_counter_eval {World : Type} {runtime : Runtime World} {caller : Nat}
    {process : Process World} {op : I64Op} {args : List FullVal} {result : FullVal}
    (fail : Option ssa.BlockId)
    (checked : Prim.eval runtime caller process (.checkedI64 op) args = .values [result] process) :
    Prim.eval runtime caller process (loweredCounter op fail) args = .values [result] process := by
  unfold loweredCounter
  split
  · exact Prim.eval_wrapI64_of_checked checked
  · exact checked

/-- `group_counter_agrees` for the lowered counter rows: the source counter row and its
cumulative-offset copy step to the same value as FullSsa rows, including the exit-free rows
that lower to `wrapI64`. -/
theorem group_counter_agrees_lowered {World : Type} (runtime : Runtime World) (caller : Nat)
    (source target : Process World) {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) (initial stop : Int64) (subtract : Bool) (i : Nat)
    {offsetId : ssa.ValId} (offsetRead : group.stepIds[i]? = some offsetId)
    (boundary : c.group_limit.val = stop.toInt - 4 * counterDelta subtract c.step_amount.val)
    (direction : if c.descending then counterDelta subtract c.step_amount.val < 0
      else 0 < counterDelta subtract c.step_amount.val)
    (fast : if c.descending then c.group_limit.val < initial.toInt else initial.toInt < c.group_limit.val)
    (sourceFail targetFail : Option ssa.BlockId) :
    let op := if subtract then I64Op.sub else I64Op.add
    let prior := initial.toInt + (i : Int) * counterDelta subtract c.step_amount.val
    let next := initial.toInt + (i + 1 : Nat) * counterDelta subtract c.step_amount.val
    ∃ payload : I64,
      group.installedHeader.instrs.val[group.headerPrefix.length + i]? = some (.ConstSmall offsetId payload) ∧
      Prim.eval runtime caller source (loweredCounter op sourceFail)
        [.i64 (Int64.ofInt prior), .i64 (Int64.ofBitVec c.step_amount.bv)] =
          .values [.i64 (Int64.ofInt next)] source ∧
      Prim.eval runtime caller target (loweredCounter op targetFail)
        [.i64 initial, .i64 (Int64.ofBitVec payload.bv)] = .values [.i64 (Int64.ofInt next)] target := by
  obtain ⟨payload, placed, sourceEval, targetEval⟩ :=
    group_counter_agrees runtime caller source target group initial stop subtract i offsetRead
      boundary direction fast
  exact ⟨payload, placed, lowered_counter_eval sourceFail sourceEval,
    lowered_counter_eval targetFail targetEval⟩

/-- FullSsa accounts for the header checks and for each backwards edge.
Grouping four header checks does not combine the backwards edges. -/
def sourceCosts (cost : Nat) (outwardBack : Bool) : List Nat :=
  List.replicate 4 [cost, if outwardBack then 1 else 0, 1] |>.flatten

def groupCosts (cost : Nat) : List Nat := [4 * cost, 1]

theorem source_cost_sum (cost : Nat) (outwardBack : Bool) :
    (sourceCosts cost outwardBack).sum = 4 * cost + (if outwardBack then 8 else 4) := by
  cases outwardBack <;> simp [sourceCosts] <;> omega

theorem group_cost_sum (cost : Nat) : (groupCosts cost).sum = 4 * cost + 1 := by
  simp [groupCosts]

theorem production_group_cost {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) : group.groupCost.val = 4 * c.cost.val := by
  have cost := UScalar.mul_equiv c.cost 4#u32
  have computed : UScalar.mul c.cost 4#u32 = ok group.groupCost := group.multipliedCost
  rw [computed] at cost
  have exactCost := cost.2.1
  simpa only [show (4#u32).val = 4 from rfl, Nat.mul_comm] using exactCost

theorem erase_charges (slice budget : Nat) (costs : List Nat) :
    eraseInternalEvents (LiftCfgSimulation.chargePath slice budget costs).1 = [] := by
  induction costs generalizing budget with
  | nil => rfl
  | cons cost rest ih =>
    simp only [LiftCfgSimulation.chargePath, eraseInternalEvents_append, ih, List.append_nil]
    unfold BeamcProofs.Spec.charge
    split <;> simp [yieldTrace, eraseInternalEvents]

/-- Exact scheduler bookkeeping for a successful group. Its language
trace is the same whether or not the two schedules yield at the same
positions. -/
theorem group_schedule (slice sourceBudget targetBudget cost : Nat) (outwardBack : Bool) :
    eraseInternalEvents (LiftCfgSimulation.chargePath slice sourceBudget (sourceCosts cost outwardBack)).1 =
      eraseInternalEvents (LiftCfgSimulation.chargePath slice targetBudget (groupCosts cost)).1 := by
  rw [erase_charges, erase_charges]

variable {World : Type}

/-- Use a successful, effect-free primitive evaluation at its exact
FullSsa instruction location. A dormant failure edge does not affect the write. -/
theorem primitive_step (runtime : Runtime World) (program : Program) (s : State World)
    {op : Prim} {operands : List Operand} {dst : Nat} {fail : Option Nat}
    {args : List FullVal} {result : FullVal}
    (placed : CoreToFullSsa.codeAt program s = some (.prim ⟨op, operands, [dst], fail⟩))
    (read : operands.mapM (Operand.read s.frame.regs) = some args)
    (eval : Prim.eval runtime s.currentModule s.process op args = .values [result] s.process) :
    step runtime program s = .next [] (s.advance.withRegs (s.frame.regs.write dst result)) := by
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _
  simp [placed, exec, execPrim, read, eval, bindResults, State.withRegs, State.advance]

/-- The real grouped charge runs as a FullSsa reduction check, including
its scheduler transition and updated budget. -/
theorem check_step (runtime : Runtime World) (program : Program) (s : State World) (cost : Nat)
    (placed : CoreToFullSsa.codeAt program s = some (.control (.checkReductions cost))) :
    LiftCfgSimulation.ControlStep runtime program s cost (s.charge runtime cost).2.advance := by
  refine ⟨?_, rfl⟩
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _
  simp only [placed, exec, execTerm, State.charge]

/-- A silent arithmetic segment interleaved with genuine FullSsa charged
steps. Recording the separate list of costs retains actual yields and
the ending budget on each side. -/
inductive Segment (runtime : Runtime World) (program : Program) :
    State World → List Nat → State World → Prop where
  | refl (s) : Segment runtime program s [] s
  | pure {s t last costs} :
      step runtime program s = .next [] t →
      s.process.reds = t.process.reds →
      Segment runtime program t costs last →
      Segment runtime program s costs last
  | charge {s t last cost costs} :
      LiftCfgSimulation.ControlStep runtime program s cost t →
      Segment runtime program t costs last →
      Segment runtime program s (cost :: costs) last

theorem Segment.execution {runtime : Runtime World} {program : Program}
    {s t : State World} {costs : List Nat} (path : Segment runtime program s costs t) :
    let charged := LiftCfgSimulation.chargePath runtime.sliceReds s.process.reds costs
    Steps (step runtime program) s charged.1 t ∧ t.process.reds = charged.2 := by
  induction path with
  | refl => exact ⟨.refl _, rfl⟩
  | pure first remains _ ih =>
    dsimp only at ih ⊢
    rw [remains]
    exact ⟨by simpa only [List.nil_append] using Steps.next first ih.1, ih.2⟩
  | charge first _ ih =>
    dsimp only [LiftCfgSimulation.chargePath] at ih ⊢
    rw [← first.remaining]
    exact ⟨.next first.step_eq ih.1, ih.2⟩

/-- The source can consume the original loop segment at the target's
group boundary. Its budget follows its own checks and jumps. -/
theorem Segment.match_boundary {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t sf tf : State World}
    {costs : List Nat} {cost : Nat}
    (sourcePath : Segment runtime source s costs sf)
    (edge : LiftCfgSimulation.ControlStep runtime target t cost tf)
    (landed : related sf tf) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  rw [edge.step_eq]
  refine ⟨_, sf, sourcePath.execution.1, ?_, landed⟩
  rw [erase_charges]
  have same := erase_charges runtime.sliceReds t.process.reds [cost]
  simpa only [LiftCfgSimulation.chargePath, List.append_nil] using same.symm

/-- The target can run a pure copy or an early header instruction while
the source remains at the group start. Only the certified register and
program-point relation for the next site is required. -/
theorem match_pure {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t t' : State World}
    (stepEq : step runtime target t = .next [] t')
    (landed : related s t') :
    MatchStep (step runtime source) related s (step runtime target t) := by
  rw [stepEq]
  exact ⟨[], s, .refl _, rfl, landed⟩

/-- The certified program point is the beginning of the real appended
group body. The merged charge is read from the production body row. -/
structure CheckSite {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) (program : Program) (t : State World) where
  base : Nat
  entry : List ssa.ValId
  link : CoreToFullSsa.Link
  pc : t.frame.point.pc = CoreToFullSsa.blockPc after base group.bodyIndex.val
  projected : CoreToFullSsa.codeAt program t =
    (after.blocks.val[group.bodyIndex.val]?).bind fun row =>
      row.instrs.val.head?.bind fun instr => CoreToFullSsa.instr after base entry instr link

theorem CheckSite.transition {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : IntegerGroup before after c} {program : Program} {t : State World}
    (site : CheckSite group program t) (runtime : Runtime World) :
    LiftCfgSimulation.ControlStep runtime program t group.groupCost.val
      (t.charge runtime group.groupCost.val).2.advance := by
  apply check_step
  have code := site.projected
  rw [group.bodyAt, Option.bind_some, group.bodyShape, group.firstCharge] at code
  exact code

/-- The group body's actual terminator supplies the simultaneous
back-edge arguments and the PC to which FullSsa transfers control. -/
structure BackEdgeSite {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) (program : Program) (t : State World) where
  base : Nat
  entry : List ssa.ValId
  resolver : ssa.FuncId → Option Nat
  link : CoreToFullSsa.Link
  edge : Edge
  values : List (Nat × FullVal)
  pc : t.frame.point.pc =
    CoreToFullSsa.blockPc after base group.bodyIndex.val + group.bodyCode.val.length
  term : CoreToFullSsa.term after base entry resolver group.installedBody.term link =
    some (.condBr (.constant (.bool true)) edge edge)
  placed : CoreToFullSsa.codeAt program t =
    (after.blocks.val[group.bodyIndex.val]?).bind fun row =>
      (CoreToFullSsa.term after base entry resolver row.term link).map Block.control
  args : edge.arguments.mapM (fun (dst, operand) =>
    (operand.read t.frame.regs).map (dst, ·)) = some values
  backwards : edge.target ≤ t.frame.point.pc

def BackEdgeSite.finish {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : IntegerGroup before after c} {program : Program} {t : State World}
    (site : BackEdgeSite group program t) (runtime : Runtime World) : State World :=
  let regs := site.values.foldl (fun regs (dst, v) => regs.write dst v) t.frame.regs
  ((t.withRegs regs).charge runtime 1).2.atPc site.edge.target

theorem BackEdgeSite.transition {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : IntegerGroup before after c} {program : Program} {t : State World}
    (site : BackEdgeSite group program t) (runtime : Runtime World) :
    LiftCfgSimulation.ControlStep runtime program t 1 (site.finish runtime) := by
  refine ⟨?_, rfl⟩
  have placed := site.placed
  rw [group.bodyAt, Option.bind_some, site.term, Option.map_some] at placed
  have chosen : step runtime program t = execEdge runtime t site.edge := by
    change (match CoreToFullSsa.codeAt program t with
      | none => TracedStep.stuck
      | some block => exec runtime program t block) = _
    rw [placed]
    rfl
  rw [chosen]
  unfold execEdge
  rw [site.args]
  change jump runtime (t.withRegs (site.values.foldl
    (fun regs (dst, v) => regs.write dst v) t.frame.regs)) site.edge.target = _
  unfold jump
  split
  · rfl
  · rename_i forward
    exact (forward site.backwards).elim

/-- An overflow uses the new deopt block's actual address. Its only
immediate event is the scheduler's charge if that edge is backwards. -/
theorem deopt_jump (runtime : Runtime World) (program : Program) (s : State World)
    {op : Prim} {operands : List Operand} {dst : Nat} {args : List FullVal}
    {exception : Exception} {destination : Nat}
    (placed : CoreToFullSsa.codeAt program s = some (.prim ⟨op, operands, [dst], some destination⟩))
    (read : operands.mapM (Operand.read s.frame.regs) = some args)
    (failed : Prim.eval runtime s.currentModule s.process op args = .failed exception s.process) :
    step runtime program s = jump runtime s destination := by
  change (match CoreToFullSsa.codeAt program s with
    | none => TracedStep.stuck
    | some block => exec runtime program s block) = _
  rw [placed]
  simp only [exec, execPrim, read, failed]
  cases jump runtime s destination <;> rfl

/-- At the original loop head, an unrolled copy can advance without
moving the source. At an exit from the group, use the certified source
segment and the exact destination step. -/
inductive IntegerSite (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) (related : State World → State World → Prop)
    (s t : State World) : Prop where
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      IntegerSite runtime source target group related s t
  | pureCopy {op operands dst fail args result} :
      CoreToFullSsa.codeAt target t = some (.prim ⟨op, operands, [dst], fail⟩) →
      operands.mapM (Operand.read t.frame.regs) = some args →
      Prim.eval runtime t.currentModule t.process op args = .values [result] t.process →
      related s (t.advance.withRegs (t.frame.regs.write dst result)) →
      IntegerSite runtime source target group related s t
  | check : CheckSite group target t →
      related s (t.charge runtime group.groupCost.val).2.advance →
      IntegerSite runtime source target group related s t
  | backEdge {sf outwardBack} (site : BackEdgeSite group target t) :
      Segment runtime source s (sourceCosts c.cost.val outwardBack) sf →
      related sf (site.finish runtime) →
      IntegerSite runtime source target group related s t
  | remainder {cost tf} :
      LiftCfgSimulation.ControlStep runtime target t cost tf →
      related s tf →
      IntegerSite runtime source target group related s t
  | rollback {op operands dst args exception base index destination}
      {groupFn : ssa.SsaFunction} {startMap : alloc.vec.Vec ssa.ValId}
      (copy : DeoptCopy groupFn c startMap index) :
      after.blocks.val[index.val]? = some copy.copied →
      destination = CoreToFullSsa.blockPc after base index.val →
      CoreToFullSsa.codeAt target t = some (.prim ⟨op, operands, [dst], some destination⟩) →
      operands.mapM (Operand.read t.frame.regs) = some args →
      Prim.eval runtime t.currentModule t.process op args = .failed exception t.process →
      (let finish := if destination ≤ t.frame.point.pc then (t.charge runtime 1).2 else t
       related s (finish.atPc destination)) →
      IntegerSite runtime source target group related s t

theorem IntegerSite.match {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {c : opt.spec.Counted} {group : IntegerGroup before after c}
    {related : State World → State World → Prop} {s t : State World}
    (site : IntegerSite runtime source target group related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  cases site with
  | retained same => exact same
  | pureCopy placed read eval next => exact match_pure (primitive_step runtime target t placed read eval) next
  | check check next =>
    rw [(check.transition runtime).step_eq]
    refine ⟨[], s, .refl _, ?_, next⟩
    simpa only [LiftCfgSimulation.chargePath, eraseInternalEvents, List.filter_nil, List.append_nil] using
      (erase_charges runtime.sliceReds t.process.reds [group.groupCost.val]).symm
  | backEdge edge path reached => exact path.match_boundary (edge.transition runtime) reached
  | remainder edge reached => exact (Segment.refl s).match_boundary edge reached
  | @rollback op operands dst args exception base index destination groupFn startMap copy _ _ placed read failed reached =>
    rw [deopt_jump runtime target t placed read failed]
    unfold jump
    split
    · rename_i backward
      simp only [backward, ↓reduceIte] at reached
      refine ⟨[], s, .refl _, ?_, reached⟩
      change [] = eraseInternalEvents (BeamcProofs.Spec.charge runtime.sliceReds t.process.reds 1).1
      simpa only [LiftCfgSimulation.chargePath, eraseInternalEvents, List.filter_nil, List.append_nil] using
        (erase_charges runtime.sliceReds t.process.reds [1]).symm
    · rename_i outward
      simp only [outward, ↓reduceIte] at reached
      exact ⟨[], s, .refl _, rfl, reached⟩

/-- The integer group uses reachable-site certificates for linked code,
live operands, a completed four-iteration segment, and rollback to the
group's original inputs. The runtime proof covers both finite traces
and a matching result for every terminating target run. -/
structure IntegerProjection (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : IntegerGroup before after c) (s₀ t₀ : State World) where
  related : State World → State World → Prop
  start : related s₀ t₀
  cover : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → IntegerSite runtime source target group related s t

theorem IntegerProjection.refines {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {c : opt.spec.Counted} {group : IntegerGroup before after c}
    {s₀ t₀ : State World} (projection : IntegerProjection runtime source target group s₀ t₀) :
    Refines runtime source target s₀ t₀ := by
  have matchSite (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (same : projection.related s t) := (projection.cover s t reached same).match
  exact ⟨observable_trace_refines_paired runtime source target projection.related s₀ t₀ projection.start matchSite,
    fun _ _ _ finished => NativeTco.matched_final_run matchSite ⟨[], [], .refl _, .refl _, rfl⟩
      projection.start finished⟩

/-- The production application history composes the certified groups in
the order actually used by the optimizer. -/
theorem semantic_refinement (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.spec.unroll_counted before = ok (count, after))
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (integer : ∀ p : Production before after count, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ p : Production before after count, ∀ {current updated : ssa.SsaFunction}
      {k : Usize} {c : opt.spec.Counted}, Applied p.found before k current →
        p.found.val[k.val]? = some c →
        ∀ group : IntegerGroup current updated c,
          Nonempty (IntegerProjection runtime (code current) (code updated) group
            (initial current) (initial updated))) :
    Refines runtime (code before) (code after) (initial before) (initial after) := by
  obtain ⟨p⟩ := production run
  have groups (n : Usize) (f : ssa.SsaFunction) (history : Applied p.found before n f) :
      Refines runtime (code before) (code f) (initial before) (initial f) := by
    induction history with
    | initial =>
      exact ⟨fun _ observed => observed, fun amount trace _ finished => ⟨amount, trace, finished, rfl⟩⟩
    | next past row taken _ ih =>
      have eligible := integer p _ (List.mem_of_getElem? row)
      obtain ⟨group⟩ := integer_group eligible taken
      obtain ⟨cert⟩ := cover p past row group
      exact ih.trans cert.refines
  exact groups _ _ p.applied

/-- The forwarding and rematerialization proofs compose with the
certified integer middle phase of the real production entry point. -/
theorem forward_rewrite_refines (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : BeamcProofs.Opt.Extracted.ValidatedSteps.ForwardsTo before count after)
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (forward : ∀ {f n}, Forwarding before f n →
      Refines runtime (code before) (code f) (initial before) (initial f))
    (remat : ∀ {f}, BeamcProofs.Opt.Extracted.ValidatedSteps.StepOutcome opt.rewrite.remat_consts f after →
      Refines runtime (code f) (code after) (initial f) (initial after))
    (integer : ∀ {f g n}, Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : Production f g u, ∀ c ∈ p.found.val, c.bs_ctx = core.num.Usize.MAX)
    (cover : ∀ {f g n}, Forwarding before f n →
      ∀ {u}, opt.spec.unroll_counted f = ok (u, g) →
        ∀ p : Production f g u, ∀ {current updated : ssa.SsaFunction} {k : Usize} {c : opt.spec.Counted},
          Applied p.found f k current → p.found.val[k.val]? = some c →
          ∀ group : IntegerGroup current updated c,
            Nonempty (IntegerProjection runtime (code current) (code updated) group
              (initial current) (initial updated))) :
    Refines runtime (code before) (code after) (initial before) (initial after) := by
  apply ForwardRewrite.semantic_refinement runtime run
  intro f g _ _ first middle last
  exact ⟨code f, code g, initial f, initial g, forward first,
    semantic_refinement runtime middle code initial (integer first middle) (cover first middle), remat last⟩

end BeamcProofs.Opt.Extracted.UnrollSimulation
