import BeamcProofs.Opt.Extracted.UnrollBitGuard
import BeamcProofs.Opt.Extracted.UnrollBitCandidate
import BeamcProofs.Opt.Extracted.UnrollTreeSum

namespace BeamcProofs.Opt.Extracted.UnrollBitstring

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ForwardRewrite ProgramSimulation UnrollCounted UnrollSimulation UnrollBitGuard UnrollTreeSum
open UnrollEmission (Code Values)

variable {World : Type}

/-- The successful checked suffix reads the installed SSA slots. A single
valuation records the live inputs and the committed definition of each
fresh destination. -/
inductive CheckedExecution (runtime : Runtime World) (program : Program)
    (entry : List ssa.ValId) (value : ssa.ValId → Int) :
    State World → List Addition → State World → Prop where
  | done (s) : CheckedExecution runtime program entry value s [] s
  | add {s last a rest deopt left right output} :
      CoreToFullSsa.codeAt program s = some (.prim ⟨.checkedI64 .add,
        [CoreToFullSsa.operand entry a.lhs, CoreToFullSsa.operand entry a.rhs],
        [CoreToFullSsa.slot entry a.dst], some deopt⟩) →
      (CoreToFullSsa.operand entry a.lhs).read s.frame.regs = some (.i64 left) →
      (CoreToFullSsa.operand entry a.rhs).read s.frame.regs = some (.i64 right) →
      Prim.eval runtime s.currentModule s.process (.checkedI64 .add) [.i64 left, .i64 right] =
        .values [.i64 output] s.process →
      value a.lhs = left.toInt → value a.rhs = right.toInt → value a.dst = output.toInt →
      CheckedExecution runtime program entry value (s.advance.withRegs
        (s.frame.regs.write (CoreToFullSsa.slot entry a.dst) (.i64 output))) rest last →
      CheckedExecution runtime program entry value s (a :: rest) last

theorem CheckedExecution.sound {runtime : Runtime World} {program : Program}
    {entry : List ssa.ValId} {value : ssa.ValId → Int}
    {s last : State World} {adds : List Addition}
    (execution : CheckedExecution runtime program entry value s adds last) :
    (∀ a ∈ adds, a.holds value) ∧ Steps (step runtime program) s [] last := by
  induction execution with
  | done s => exact ⟨by simp, .refl s⟩
  | @add s last a rest deopt left right output placed readL readR evaluated lhs rhs dst _ ih =>
    constructor
    · intro op found
      rcases List.mem_cons.mp found with rfl | found
      · exact dst.trans ((successful_add runtime s.currentModule s.process evaluated).trans
          (congrArg₂ (· + ·) lhs.symm rhs.symm))
      · exact ih.1 op found
    · have actual := primitive_step runtime program s placed (args := [.i64 left, .i64 right])
        (by simp [readL, readR]) evaluated
      exact Steps.next actual ih.2

/-- A successful target tree gives exactly the sum of its scalar inputs and
executes the emitted checked suffix without a language event. -/
theorem tree_sum_checked {f g : ssa.SsaFunction} {initial final : Code}
    {exit : ssa.BlockId} {inputs : Slice ssa.ValId} {out : ssa.ValId}
    (run : opt.spec.tree_sum f initial inputs (some exit) = ok (out, g, final)) :
    ∃ adds : List Addition, final.val = initial.val ++ adds.map (Addition.instr (some exit)) ∧
      ∀ (runtime : Runtime World) (program : Program) (entry : List ssa.ValId)
        (value : ssa.ValId → Int) (start finish : State World),
        CheckedExecution runtime program entry value start adds finish →
        value out = total value inputs.val ∧ Steps (step runtime program) start [] finish := by
  obtain ⟨adds, emitted, same⟩ := tree_sum_emits run
  exact ⟨adds, emitted, fun _ _ _ value _ _ execution =>
    ⟨same value execution.sound.1, execution.sound.2⟩⟩

/-- A successful packed reduction writes the real back-edge slot and
agrees with scalar accumulation on the same live inputs. -/
theorem reduction_fast {f g : ssa.SsaFunction} {hp params cur back : Values}
    {red : alloc.vec.Vec Usize} {rows : alloc.vec.Vec Values}
    {exits : alloc.vec.Vec (Option ssa.BlockId)} {code final : Code}
    {q next : Usize} {site : Usize} {inputs : Values} {initial : ssa.ValId}
    {exit : ssa.BlockId}
    (inRange : q < hp.len) (active : site ≠ core.num.Usize.MAX)
    (siteAt : red.val[q.val]? = some site) (inputsAt : rows.val[q.val]? = some inputs)
    (nonempty : alloc.vec.Vec.is_empty inputs = ok false)
    (exitAt : exits.val[q.val]? = some (some exit))
    (initialAt : params.val[q.val]? = some initial)
    (run : opt.spec.unroll_one_loop6.body hp red params rows exits f q cur code =
      ok (.cont (g, next, back, final))) :
    ∃ (sum dst : ssa.ValId) (adds : List Addition),
      final.val = code.val ++ (adds ++ [Addition.mk dst initial sum]).map (Addition.instr (some exit)) ∧
      back.val[q.val]? = some dst ∧
      ∀ (runtime : Runtime World) (program : Program) (entry : List ssa.ValId)
        (value : ssa.ValId → Int) (start finish : State World) (caller : Nat)
        (source : Process World) (acc : Int64) (args : List Int64) (scalar : Int),
        CheckedExecution runtime program entry value start (adds ++ [Addition.mk dst initial sum]) finish →
        value initial = acc.toInt → inputs.val.map value = args.map Int64.toInt →
        ScalarSum runtime caller source acc args scalar →
        value dst = scalar ∧ Steps (step runtime program) start [] finish := by
  obtain ⟨sum, dst, adds, emitted, output, math⟩ :=
    reduction_row inRange active siteAt inputsAt nonempty exitAt initialAt run
  refine ⟨sum, dst, adds, emitted, output, ?_⟩
  intro runtime program entry value start finish caller source acc args scalar executed old inputValues original
  refine ⟨?_, executed.sound.2⟩
  rw [math value executed.sound.1, old, total, inputValues, original.exact]

/-- A recognized candidate supplies the stride and unit premise for the
scalar tests from the actual production recognizer. -/
theorem recognized_scalar_guard {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {original : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {body : opt.util.BitSet} {header : Usize}
    (candidate : opt.spec.bs_loop original defs body header = ok (some c))
    (group : BitstringGroup before after c) (runtime : Runtime World) (caller : Nat)
    {start current : Process World} {address : Nat} {initial ctx : MatchCtx}
    (initialLive : start.heap[address]? = some initial)
    (currentLive : current.heap[address]? = some ctx) (i : Nat) (iteration : i < 4)
    (slice : ctx.slice = initial.slice) (position : ctx.position = initial.position + i * c.bs_step.val)
    (fast : Prim.eval runtime caller start (.bsEnsureAtLeast group.width.val c.bs_unit.val false)
      [.matchCtx address] = .values [.bool true] start) :
    Prim.eval runtime caller current (.bsEnsureAtLeast c.bs_bits.val c.bs_unit.val false)
      [.matchCtx address] = .values [.bool true] current := by
  obtain ⟨_, _, _, _, _, stride, _⟩ := recognized candidate
  exact runtime_scalar_guard group runtime caller stride initialLive currentLive i iteration slice position fast

/-- A checked reduction follows the overflow label to the actual appended
block. The label must index that row in the linked function. -/
theorem installed_overflow {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (runtime : Runtime World) (program : Program)
    (s : State World) (base : Nat) (entry : List ssa.ValId) (link : CoreToFullSsa.Link)
    (a : Addition) (index : Usize) {left right : Int64}
    (indexRun : (if c.d = core.num.Usize.MAX then ok core.num.Usize.MAX else group.base + 2#usize) =
      ok index)
    (existsRow : index ≠ core.num.Usize.MAX)
    (labelFits : (UScalar.cast .U32 index).val = index.val)
    (raw : after.val_types.val[a.dst.val]? = some .I64)
    (code : CoreToFullSsa.codeAt program s =
      CoreToFullSsa.instr after base entry (a.instr (some (UScalar.cast .U32 index))) link)
    (readLeft : (CoreToFullSsa.operand entry a.lhs).read s.frame.regs = some (.i64 left))
    (readRight : (CoreToFullSsa.operand entry a.rhs).read s.frame.regs = some (.i64 right))
    (overflow : ¬ fitsI64 (left.toInt + right.toInt)) :
    Specret.ReplayStep runtime program s
      (SpecLoop.recoveryState runtime s (CoreToFullSsa.blockPc after base index.val)) := by
  obtain ⟨_, _, copy, atRow⟩ := group.deopt index indexRun existsRow
  have target : after.blocks.val[(UScalar.cast .U32 index).val]? = some copy.copied := by
    simpa only [labelFits] using atRow
  have translated := CoreToFullSsa.instr_checkedAdd (base := base) (entry := entry) (link := link)
    (lhs := a.lhs) (rhs := a.rhs) raw target copy.params
  have placed := code.trans translated
  rw [labelFits] at placed
  exact overflow_edge entry a _ placed readLeft readRight overflow

/-- The checked failure and the actual rewind execute without a language
event. The saved group-start snapshot becomes the live heap context. -/
theorem overflow_and_rewind {runtime : Runtime World} {program : Program}
    {s recovered : State World} {ctxOperand saved : Operand} {failure : Option Nat}
    {address : Nat} {initial current : MatchCtx}
    (overflow : Specret.ReplayStep runtime program s recovered)
    (code : CoreToFullSsa.codeAt program recovered =
      some (.prim ⟨.bsSetPosition, [ctxOperand, saved], [], failure⟩))
    (ctxRead : ctxOperand.read recovered.frame.regs = some (.matchCtx address))
    (savedRead : saved.read recovered.frame.regs = some (.int initial.position))
    (live : recovered.process.heap[address]? = some current)
    (slice : current.slice = initial.slice)
    (valid : initial.position ≤ initial.slice.bits.length) :
    ∃ trace, eraseInternalEvents trace = [] ∧ Steps (step runtime program) s trace
      { recovered.advance with process :=
        { recovered.process with heap := recovered.process.heap.set! address initial } } := by
  obtain ⟨trace, reached, silent⟩ := overflow.transition
  have restored := rewind_step (runtime := runtime) recovered code ctxRead savedRead live slice valid
  refine ⟨trace, silent, ?_⟩
  simpa only [List.append_nil] using Steps.next reached (Steps.next restored (Steps.refl _))

/-- A linked generic continuation executes the original additions at its
actual FullSsa locations, allowing internal work between additions. Each addition's
result is an integer term (`intFits`; otherwise it raises `system_limit`). R10: the
`intFits` premise of `add` is not instantiated: no proof constructs `BoxedExecution`;
it is only destructed (`BoxedExecution.sound`, `overflow_replay_value`). -/
inductive BoxedExecution (runtime : Runtime World) (program : Program) :
    State World → Int → List Int64 → Int → State World → Prop where
  | done (s : State World) (acc : Int) : BoxedExecution runtime program s acc [] acc s
  | internal {s next last costs acc inputs value} :
      Segment runtime program s costs next →
      BoxedExecution runtime program next acc inputs value last →
      BoxedExecution runtime program s acc inputs value last
  | add {s last acc x xs value lhs rhs dst failure} :
      CoreToFullSsa.codeAt program s = some (.prim ⟨.add, [lhs, rhs], [dst], failure⟩) →
      lhs.read s.frame.regs = some (.int acc) →
      rhs.read s.frame.regs = some (.int x.toInt) →
      intFits (acc + x.toInt) = true →
      BoxedExecution runtime program
        (s.advance.withRegs (s.frame.regs.write dst (.int (acc + x.toInt))))
        (acc + x.toInt) xs value last →
      BoxedExecution runtime program s acc (x :: xs) value last

theorem BoxedExecution.sound {runtime : Runtime World} {program : Program}
    {s last : State World} {acc value : Int} {inputs : List Int64}
    (replay : BoxedExecution runtime program s acc inputs value last) :
    value = acc + (inputs.map Int64.toInt).sum ∧
      ∃ trace, eraseInternalEvents trace = [] ∧ Steps (step runtime program) s trace last := by
  induction replay with
  | done s acc => exact ⟨by simp, [], rfl, .refl s⟩
  | @internal s next last costs acc inputs value earlier _ ih =>
    obtain ⟨exactValue, trace, silent, walked⟩ := ih
    have initial := earlier.execution.1
    exact ⟨exactValue, _, by rw [eraseInternalEvents_append, erase_charges, silent, List.nil_append], initial.append walked⟩
  | @add s last acc x xs value lhs rhs dst failure code left right fits _ ih =>
    obtain ⟨exactValue, trace, silent, walked⟩ := ih
    have actual := primitive_step runtime program s code (args := [.int acc, .int x.toInt])
      (result := .int (acc + x.toInt)) (by simp [left, right])
      (Prim.eval_boxedPrim_int runtime _ _ .add acc x.toInt fits)
    exact ⟨by simpa [Int.add_assoc] using exactValue, trace, silent, Steps.next actual walked⟩

-- Relate the original accumulator to the group cursor after recovery and
-- compose the actual replay steps, including any scheduler charging.
/-- Recovering from an actual checked overflow restores the original
context and produces the scalar result if the installed continuation
replays the same operands with boxed arithmetic. -/
theorem overflow_replay_value {runtime : Runtime World} {program : Program}
    {s recovered finished : State World} {ctxOperand saved : Operand} {failure : Option Nat}
    {address : Nat} {initial current : MatchCtx} {acc : Int64}
    {inputs : List Int64} {scalar replayed : Int} {source : Process World} {caller : Nat}
    (overflow : Specret.ReplayStep runtime program s recovered)
    (code : CoreToFullSsa.codeAt program recovered =
      some (.prim ⟨.bsSetPosition, [ctxOperand, saved], [], failure⟩))
    (ctxRead : ctxOperand.read recovered.frame.regs = some (.matchCtx address))
    (savedRead : saved.read recovered.frame.regs = some (.int initial.position))
    (live : recovered.process.heap[address]? = some current)
    (slice : current.slice = initial.slice)
    (valid : initial.position ≤ initial.slice.bits.length)
    (original : ScalarSum runtime caller source acc inputs scalar)
    (restart : BoxedExecution runtime program
      { recovered.advance with process :=
        { recovered.process with heap := recovered.process.heap.set! address initial } }
      acc.toInt inputs replayed finished) :
    replayed = scalar ∧ ∃ trace, eraseInternalEvents trace = [] ∧
      Steps (step runtime program) s trace finished := by
  obtain ⟨same, rest, hidden, executed⟩ := restart.sound
  obtain ⟨earlier, silent, rewound⟩ :=
    overflow_and_rewind overflow code ctxRead savedRead live slice valid
  exact ⟨same.trans original.exact.symm, earlier ++ rest,
    by rw [eraseInternalEvents_append, silent, hidden, List.nil_append], rewound.append executed⟩

/-- Placement and live inputs of the actual production guard. -/
structure GuardSite {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (program : Program) (state : State World) where
  base : Nat
  entry : List ssa.ValId
  link : CoreToFullSsa.Link
  address : Nat
  context : MatchCtx
  pc : state.frame.point.pc = CoreToFullSsa.blockPc after base group.base.val +
    group.headerPrefix.length
  placed : CoreToFullSsa.codeAt program state =
    (after.blocks.val[group.base.val]?).bind fun row =>
      row.instrs.val.getLast?.bind fun i => CoreToFullSsa.instr after base entry i link
  read : (CoreToFullSsa.operand entry group.context).read state.frame.regs =
    some (.matchCtx address)
  live : state.process.heap[address]? = some context

def GuardSite.advance {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : BitstringGroup before after c} {program : Program} {state : State World}
    (site : GuardSite group program state) : State World :=
  let width := 3 * c.bs_step.val + c.bs_bits.val
  let passed := decide (width ≤ site.context.remaining) &&
    ((site.context.remaining - width) % max 1 c.bs_unit.val == 0)
  state.advance.withRegs
    (state.frame.regs.write (CoreToFullSsa.slot site.entry group.entryCondition)
      (FullVal.ofBool (CoreToFullSsa.boxedFor after [group.entryCondition]) passed))

theorem GuardSite.step {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : BitstringGroup before after c} {program : Program} {state : State World}
    (site : GuardSite group program state) (runtime : Runtime World) :
    FullSsa.step runtime program state = .next [] site.advance :=
  runtime_guard_step group runtime program state site.base site.entry site.link
    site.placed site.read site.live

/-- Each production group is matched using its linked FullSsa sites.
Local work may run ahead while the source remains poised at its header.
When the group commits, the source takes the corresponding scalar segment. -/
inductive Site (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target group related s t
  | guard (site : GuardSite group target t) : related s site.advance →
      Site runtime source target group related s t
  | copy {t'} : step runtime target t = .next [] t' → related s t' →
      Site runtime source target group related s t
  | overflow {t'} : Specret.ReplayStep runtime target t t' → related s t' →
      Site runtime source target group related s t
  | boundary {sf tf cost costs} :
      Segment runtime source s costs sf →
      LiftCfgSimulation.ControlStep runtime target t cost tf →
      related sf tf → Site runtime source target group related s t

theorem Site.match {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {c : opt.spec.Counted} {group : BitstringGroup before after c}
    {related : State World → State World → Prop} {s t : State World}
    (site : Site runtime source target group related s t) :
    MatchStep (step runtime source) related s (step runtime target t) := by
  cases site with
  | retained same => exact same
  | guard atGuard same => exact match_pure (atGuard.step runtime) same
  | copy actual same => exact match_pure actual same
  | overflow actual same => exact actual.matches same
  | boundary source target joined => exact source.match_boundary target joined

structure Projection (runtime : Runtime World) (source target : Program)
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    (group : BitstringGroup before after c) (s₀ t₀ : State World) where
  related : State World → State World → Prop
  entry : related s₀ t₀
  sites : ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
    related s t → Site runtime source target group related s t

theorem Projection.refines {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {c : opt.spec.Counted}
    {group : BitstringGroup before after c} {s₀ t₀ : State World}
    (projection : Projection runtime source target group s₀ t₀) :
    Refines runtime source target s₀ t₀ := by
  have matchSite (s t) (reached : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (related : projection.related s t) := (projection.sites s t reached related).match
  exact ⟨observable_trace_refines_paired runtime source target projection.related s₀ t₀
    projection.entry matchSite,
    fun _ _ _ finished => NativeTco.matched_final_run matchSite ⟨[], [], .refl _, .refl _, rfl⟩
      projection.entry finished⟩

/-- Mixed integer and bitstring candidates compose in their actual
production order, with each projection using the emitted version. -/
theorem semantic_refinement (runtime : Runtime World)
    {before after : ssa.SsaFunction} {count : U32}
    (run : opt.spec.unroll_counted before = ok (count, after))
    (code : ssa.SsaFunction → Program) (initial : ssa.SsaFunction → State World)
    (integer : ∀ {f g c} (group : IntegerGroup f g c),
      Nonempty (IntegerProjection runtime (code f) (code g) group (initial f) (initial g)))
    (bitstring : ∀ {f g c} (group : BitstringGroup f g c),
        Nonempty (Projection runtime (code f) (code g) group (initial f) (initial g))) :
    Refines runtime (code before) (code after) (initial before) (initial after) := by
  obtain ⟨p⟩ := production run
  have groups (n : Usize) (f : ssa.SsaFunction) (history : Applied p.found before n f) :
      Refines runtime (code before) (code f) (initial before) (initial f) := by
    induction history with
    | initial =>
      exact ⟨fun _ observed => observed, fun amount trace _ finished => ⟨amount, trace, finished, rfl⟩⟩
    | @next _ _ _ _ c _ _ chosen _ ih =>
      by_cases which : c.bs_ctx = core.num.Usize.MAX
      · obtain ⟨group⟩ := integer_group which chosen
        obtain ⟨cert⟩ := integer group
        exact ih.trans cert.refines
      · obtain ⟨group⟩ := bitstring_group which chosen
        obtain ⟨cert⟩ := bitstring group
        exact ih.trans cert.refines
  exact groups _ _ p.applied

end BeamcProofs.Opt.Extracted.UnrollBitstring
