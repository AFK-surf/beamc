import BeamcProofs.Opt.Extracted.CleanupStaticStage
import BeamcProofs.Opt.Extracted.FinishExecution
import BeamcProofs.Opt.Extracted.FinishForwarding
import BeamcProofs.Opt.Extracted.FinishRematConsts
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.Extracted.FinishBranchForwarding

open BeamcProofs.Spec FullMachine FullSsa FullPassSound

/-- A return arm may lose a single incoming copy and read its original operand. -/
structure Arm where
  pc : Nat
  value : Operand
  destination : Option Nat

def Arm.beforeEdge (arm : Arm) : Edge :=
  ⟨arm.pc, arm.destination.toList.map (·, arm.value)⟩

def Arm.afterEdge (arm : Arm) : Edge :=
  ⟨arm.pc, []⟩

def Arm.beforeReturn (arm : Arm) : Block :=
  .control (.retMany [arm.destination.elim arm.value (fun dst => .param (dst + 1))])

def Arm.afterReturn (arm : Arm) : Block :=
  .control (.retMany [arm.value])

def OperandAvailable (arity : Nat) : Operand → Prop
  | .constant _ => True
  | .param 0 => False
  | .param (slot + 1) => slot < arity

private theorem operand_read {regs : RegFile} {args : List FullVal} {operand : Operand}
    (preserved : ∀ slot, slot < args.length → regs slot = args[slot]?)
    (available : OperandAvailable args.length operand) :
    ∃ value, operand.read regs = some value := by
  cases operand with
  | constant value => exact ⟨value, rfl⟩
  | param id =>
    cases id with
    | zero => exact False.elim available
    | succ slot =>
      exact ⟨args[slot]'(available), (preserved slot available).trans (List.getElem?_eq_getElem available)⟩

/-- The leaf rows and their forward edge are checked against both actual
lowerings. The copied operand must be available before either edge executes. -/
structure ArmRows (source target : Program) (entry : Point) (arity : Nat) (arm : Arm) : Prop where
  forward : entry.pc < arm.pc
  available : OperandAvailable arity arm.value
  before : (source.blocks entry.modAtom)[arm.pc]? = some arm.beforeReturn
  after : (target.blocks entry.modAtom)[arm.pc]? = some arm.afterReturn

structure BranchRows (source target : Program) (entry : Point) (arity : Nat)
    (condition : Operand) (yes no : Arm) : Prop where
  before : (source.blocks entry.modAtom)[entry.pc]? =
    some (.control (.condBr condition yes.beforeEdge no.beforeEdge))
  after : (target.blocks entry.modAtom)[entry.pc]? =
    some (.control (.condBr condition yes.afterEdge no.afterEdge))
  yesRows : ArmRows source target entry arity yes
  noRows : ArmRows source target entry arity no

private theorem ArmRows.steps {World : Type} (runtime : Runtime World)
    {source target : Program} {entry : Point} {args : List FullVal} {arm : Arm}
    (rows : ArmRows source target entry args.length arm) (process : Process World)
    (regs : RegFile) (preserved : ∀ slot, slot < args.length → regs slot = args[slot]?) :
    let start := (State.initial entry process args).withRegs regs
    ∃ value srcNext dstNext,
      execEdge runtime start arm.beforeEdge = .next [] srcNext ∧
      execEdge runtime start arm.afterEdge = .next [] dstNext ∧
      step runtime source srcNext = .done [.evReturn value] (.returned value) ∧
      step runtime target dstNext = .done [.evReturn value] (.returned value) := by
  let start := (State.initial entry process args).withRegs regs
  obtain ⟨value, readArg⟩ := operand_read preserved rows.available
  have forward := Nat.not_le_of_lt rows.forward
  let dstNext := start.atPc arm.pc
  have targetNext : execEdge runtime start arm.afterEdge = .next [] dstNext := by
    simp [execEdge, Arm.afterEdge, jump, start, dstNext, State.withRegs, State.initial, forward]
  have targetReturn : step runtime target dstNext = .done [.evReturn value] (.returned value) := by
    change (match (target.blocks entry.modAtom)[arm.pc]? with
      | none => (TracedStep.stuck : TracedStep (State World))
      | some block => exec runtime target dstNext block) = _
    rw [rows.after]
    simp [Arm.afterReturn, exec, execTerm, dstNext, start, State.atPc, State.withRegs, returnValues, State.initial,
      readArg]
  refine ⟨value, (start.withRegs (arm.destination.elim start.frame.regs
    (fun dst => start.frame.regs.write dst value))).atPc arm.pc, dstNext, ?_, targetNext, ?_, targetReturn⟩
  · cases destination : arm.destination
    · simp [destination, execEdge, Arm.beforeEdge, jump, State.withRegs, start, State.initial, forward]
    · simp [destination, execEdge, Arm.beforeEdge, readArg, jump, State.withRegs, start, State.initial, forward]
  · rw [step]
    change (match (source.blocks entry.modAtom)[arm.pc]? with
      | none => (TracedStep.stuck : TracedStep (State World))
      | some block => exec runtime source _ block) = _
    rw [rows.before]
    cases destination : arm.destination
    · simp [Arm.beforeReturn, destination, exec, execTerm, start, State.initial, State.atPc, State.withRegs,
        returnValues, readArg]
    · simp [Arm.beforeReturn, destination, exec, execTerm, start, State.initial, State.atPc, State.withRegs,
        Operand.read, RegFile.write, returnValues]

private theorem BranchRows.steps {World : Type} (runtime : Runtime World)
    {source target : Program} {entry : Point} {args : List FullVal} {condition : Operand} {yes no : Arm}
    (rows : BranchRows source target entry args.length condition yes no) (process : Process World)
    (regs : RegFile) (preserved : ∀ slot, slot < args.length → regs slot = args[slot]?)
    {flag : Bool} (test : condition.read regs = some (.bool flag)) :
    let start := (State.initial entry process args).withRegs regs
    ∃ value srcNext dstNext,
      step runtime source start = .next [] srcNext ∧ step runtime target start = .next [] dstNext ∧
      step runtime source srcNext = .done [.evReturn value] (.returned value) ∧
      step runtime target dstNext = .done [.evReturn value] (.returned value) := by
  let start := (State.initial entry process args).withRegs regs
  have fromStep : step runtime source start = execTerm runtime source start
      (.condBr condition yes.beforeEdge no.beforeEdge) := by
    simp only [step, show start.currentModule = entry.modAtom from rfl,
      show start.frame.point.pc = entry.pc from rfl, rows.before, exec]
  have toStep : step runtime target start = execTerm runtime target start
      (.condBr condition yes.afterEdge no.afterEdge) := by
    simp only [step, show start.currentModule = entry.modAtom from rfl,
      show start.frame.point.pc = entry.pc from rfl, rows.after, exec]
  have testRead : condition.read start.frame.regs = some (.bool flag) := test
  change ∃ value srcNext dstNext,
    step runtime source start = .next [] srcNext ∧ step runtime target start = .next [] dstNext ∧
    step runtime source srcNext = .done [.evReturn value] (.returned value) ∧
    step runtime target dstNext = .done [.evReturn value] (.returned value)
  simp only [fromStep, toStep, execTerm, testRead]
  cases flag
  · exact rows.noRows.steps runtime process regs preserved
  · exact rows.yesRows.steps runtime process regs preserved

/-- A shared, nonthrowing Float type test computes the branch selector from
a boxed argument. The selector's fresh slot leaves all entry arguments readable. -/
structure EntryRows (source target : Program) (entry : Point) (arity : Nat)
    (tested : Operand) (selector : Nat) (yes no : Arm) : Prop where
  available : OperandAvailable arity tested
  fresh : arity ≤ selector
  before : (source.blocks entry.modAtom)[entry.pc]? = some (.prim ⟨.isFloat, [tested], [selector], none⟩)
  after : (target.blocks entry.modAtom)[entry.pc]? = some (.prim ⟨.isFloat, [tested], [selector], none⟩)
  branch : BranchRows source target { entry with pc := entry.pc + 1 } arity (.param (selector + 1)) yes no

/-- Check lowered rows for each callable export of a function-row replacement. -/
structure Checked (source target : Program) : Prop where
  exports : target.exports = source.exports
  signatures : funSignatures target.funs = funSignatures source.funs
  atoms : target.atomTable = source.atomTable
  rows : ∀ call : ExportedCall, ∀ entry, call.entry source = some entry →
    ∃ tested selector yes no, EntryRows source target entry call.args.length tested selector yes no

private theorem EntryRows.prefix {World : Type} (runtime : Runtime World)
    {source target : Program} {entry : Point} {args : List FullVal}
    {tested : Operand} {selector : Nat} {yes no : Arm}
    (rows : EntryRows source target entry args.length tested selector yes no) (process : Process World) :
    let start := State.initial entry process args
    ∃ (regs : RegFile) (flag : Bool),
      (∀ slot, slot < args.length → regs slot = args[slot]?) ∧ regs selector = some (.bool flag) ∧
      step runtime source start = .next [] ((State.initial { entry with pc := entry.pc + 1 } process args).withRegs regs) ∧
      step runtime target start = .next [] ((State.initial { entry with pc := entry.pc + 1 } process args).withRegs regs) := by
  obtain ⟨value, read⟩ := operand_read (regs := fun slot => args[slot]?) (fun _ _ => rfl) rows.available
  let flag := match value with | .floatBits _ => true | _ => false
  let regs := RegFile.write (fun slot => args[slot]?) selector (.bool flag)
  have evaluated : Prim.eval runtime entry.modAtom process .isFloat [value] =
      .values [.bool flag] process := by
    cases value <;> rfl
  have next : execPrim runtime (State.initial entry process args) ⟨.isFloat, [tested], [selector], none⟩ =
      .next [] ((State.initial { entry with pc := entry.pc + 1 } process args).withRegs regs) := by
    simp [execPrim, State.currentModule, State.initial, read, evaluated, bindResults,
      State.advance, State.atPc, State.withRegs, regs]
  refine ⟨regs, flag, fun slot h => ?_, by simp [regs, RegFile.write], ?_, ?_⟩
  · have different : selector ≠ slot := Nat.ne_of_gt (Nat.lt_of_lt_of_le h rows.fresh)
    simp [regs, RegFile.write, different]
  · simpa only [step, State.initial, State.currentModule, rows.before, exec] using next
  · simpa only [step, State.initial, State.currentModule, rows.after, exec] using next

private theorem EntryRows.finite {World : Type} (runtime : Runtime World)
    {source target : Program} {entry : Point} {args : List FullVal}
    {tested : Operand} {selector : Nat} {yes no : Arm}
    (rows : EntryRows source target entry args.length tested selector yes no) (process : Process World) :
    ObservableTraceRefines (executionTraces runtime target (State.initial entry process args))
      (executionTraces runtime source (State.initial entry process args)) := by
  intro observed ⟨trace, ⟨fuel, equal⟩, projection⟩
  refine ⟨trace, ⟨fuel, ?_⟩, projection⟩
  obtain ⟨regs, flag, preserved, tested, before, after⟩ := rows.prefix runtime process
  obtain ⟨_, _, _, src, dst, srcReturn, dstReturn⟩ := rows.branch.steps runtime process regs preserved tested
  cases fuel with
  | zero => exact equal
  | succ fuel =>
    cases fuel with
    | zero => simpa only [TracedStep.run, before, after, List.nil_append] using equal
    | succ fuel =>
      cases fuel <;>
        simpa only [TracedStep.run, before, after, List.nil_append, src, dst, srcReturn, dstReturn] using equal

private theorem EntryRows.infinite {World : Type} (runtime : Runtime World)
    {source target : Program} {entry : Point} {args : List FullVal}
    {tested : Operand} {selector : Nat} {yes no : Arm}
    (rows : EntryRows source target entry args.length tested selector yes no) (process : Process World) :
    InfiniteTraceRefinesAt (step runtime target) (step runtime source)
      (State.initial entry process args) (State.initial entry process args) := by
  intro states events ⟨start, steps⟩
  obtain ⟨regs, flag, preserved, tested, _, after⟩ := rows.prefix runtime process
  obtain ⟨_, _, _, _, moved, _, ret⟩ := rows.branch.steps runtime process regs preserved tested
  have first := steps 0
  rw [start, after] at first
  injection first with _ entered
  have second := steps 1
  rw [← entered, moved] at second
  injection second with _ landed
  have third := steps 2
  rw [← landed, ret] at third
  cases third

theorem Checked.sound {World : Type} (runtime : Runtime World)
    {source target : Program} {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    (checks : Checked source target) (lowered : CoreToFullSsa.program core external = some target) :
    ProgramPipelineSound runtime source target where
  exports := fun call => by simp only [ExportedCall.entry, checks.exports]
  signatures := checks.signatures
  atoms := checks.atoms
  finite := by
    intro _ call process t s _ targetEntry sourceEntry
    have entry : call.entry target = call.entry source := by simp only [ExportedCall.entry, checks.exports]
    rw [entry, sourceEntry] at targetEntry
    cases Option.some.inj targetEntry
    obtain ⟨tested, selector, yes, no, rows⟩ := checks.rows call t sourceEntry
    exact rows.finite runtime process
  infinite := by
    intro _ call process t s _ targetEntry sourceEntry
    have entry : call.entry target = call.entry source := by simp only [ExportedCall.entry, checks.exports]
    rw [entry, sourceEntry] at targetEntry
    cases Option.some.inj targetEntry
    obtain ⟨tested, selector, yes, no, rows⟩ := checks.rows call t sourceEntry
    exact rows.infinite runtime process
  preemption := fun _ _ => ⟨preemption_of_core_lowering lowered runtime⟩

end BeamcProofs.Opt.Extracted.FinishBranchForwarding

namespace BeamcProofs.Opt.Extracted.OptimizerPrefix

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)

/-- Forwarding and rematerialization run during finish. The scalar-round
history records its own pre, speculation, post and end-round stages. -/
def FinishRowStages (f g : ssa.SsaFunction) : Prop :=
  ∃ cleaned rewritten count forwarded unrolled n u r intermediate,
    opt.rewrite.cleanup f = ok cleaned ∧
    opt.rewrite.forward_single_pred_params cleaned = ok (count, rewritten) ∧
    Nonempty (ForwardRewrite.Forwarding cleaned forwarded n) ∧
    opt.spec.unroll_counted forwarded = ok (u, unrolled) ∧
    opt.rewrite.remat_consts unrolled = ok (r, rewritten) ∧
    n + u = ok intermediate ∧ intermediate + r = ok count ∧
    opt.rewrite.cleanup rewritten = ok g

inductive FinishSweepHistory {initial : ssa.SsaProgram} :
    {p : ssa.SsaProgram} → {i : Usize} → Finish.Sweep initial p i → Prop where
  | start : FinishSweepHistory Finish.Sweep.start
  | step {p i j f g} {prior : Finish.Sweep initial p i}
      {selected : p.functions.val[i.val]? = some f} {ran : opt.finish_one f = ok g}
      {advance : i + 1#usize = ok j} (earlier : FinishSweepHistory prior)
      (stages : FinishRowStages f g) : FinishSweepHistory (Finish.Sweep.step prior selected ran advance)

private theorem finish_sweep_history {initial p : ssa.SsaProgram} {i : Usize}
    (sweep : Finish.Sweep initial p i) : FinishSweepHistory sweep := by
  induction sweep with
  | start => exact .start
  | step _ selected ran advance ih =>
    obtain ⟨cleaned, rewritten, count, first, forward, last⟩ := Pipeline.finish_one_stages ran
    obtain ⟨forwarded, unrolled, n, u, r, intermediate, edit, unroll, remat, added, total⟩ :=
      ForwardRewrite.production_stages forward
    exact .step (selected := selected) (ran := ran) (advance := advance) ih
      ⟨cleaned, rewritten, count, forwarded, unrolled, n, u, r, intermediate,
        first, forward, edit, unroll, remat, added, total, last⟩

/-- Record finish whether the final decision selects the optimized candidate
or falls back to the original program. -/
def FinishHistory (last : opt.OptRun) (original : ssa.SsaProgram)
    (plan : witness.ProgramWitness) (output : ssa.SsaProgram) (stats : opt.OptStats) : Prop :=
  (opt.skip last = ok true ∧ opt.opt_result last original true = ok (output, stats)) ∨
    ∃ (rows : Pipeline.RunResult) (flagged : opt.OptRun) (valid : Bool) (i : Usize)
      (sweep : Finish.Sweep last.p (Pipeline.resultProgram rows) i),
      opt.skip last = ok false ∧ opt.opt_finish_loop last 0#usize = ok rows ∧ FinishSweepHistory sweep ∧
      opt.opt_finish_flags (Pipeline.finishLoopRun rows) plan = ok flagged ∧
      opt.opt_verify_final flagged = ok valid ∧ opt.opt_result flagged original valid = ok (output, stats)

theorem finish_history_of_run {last : opt.OptRun} {original output : ssa.SsaProgram}
    {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (ran : opt.opt_finish last original plan = ok (output, stats)) :
    FinishHistory last original plan output stats := by
  unfold opt.opt_finish at ran
  obtain ⟨skip, tested, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases skip
  · simp only [Bool.false_eq_true, ite_false] at ran
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, swept, ran⟩ :=
      (bind_eq_ok _ _ _).mp ran
    obtain ⟨flagged, flags, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨valid, verified, result⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨i, history⟩ := Finish.sweep_of_run swept
    exact .inr ⟨_, flagged, valid, i, history, tested, swept, finish_sweep_history history,
      flags, verified, result⟩
  · simp only [ite_true] at ran
    exact .inl ⟨tested, ran⟩

end BeamcProofs.Opt.Extracted.OptimizerPrefix

namespace BeamcProofs.Opt.Extracted.Finish

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open Pipeline (replaceFunction)

structure RowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (replaceFunction p i cleaned) external = some cleanedCode
  resultLowered : CoreToFullSsa.program (replaceFunction p i g) external = some resultCode
  checkedForward : FinishForwarding.StaticInput cleaned
  first : f ≠ cleaned → ∀ phases : Cleanup.Execution f cleaned,
    Nonempty (Cleanup.StaticInput p i phases external source)
  last : cleaned ≠ g → ∀ phases : Cleanup.Execution cleaned g,
    Nonempty (Cleanup.StaticInput (replaceFunction p i cleaned) i phases external cleanedCode)

/-- Each visited function has a checked no-edit forwarding scan and static
certificates for any cleanup rewrites. Inputs describe actual function rows
and lowerings, with no dynamic replay data. -/
def StaticInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p : ssa.SsaProgram} {i : Usize} {f cleaned forwarded g : ssa.SsaFunction} {n : U32},
    Sweep initial.p p i → p.functions.val[i.val]? = some f →
    opt.rewrite.cleanup f = ok cleaned →
    opt.rewrite.forward_single_pred_params cleaned = ok (n, forwarded) →
    opt.rewrite.cleanup forwarded = ok g →
    ∀ {source : Program}, CoreToFullSsa.program p external = some source →
    n = 0#u32 ∧ Nonempty (RowChecks p i f cleaned g external source)

/-- The two recorded cleanup boundaries enclose the exact forwarding
output. The intervening unrolling and rematerialization must leave it equal
to the program certified by the branch rows. -/
structure BranchRowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned rewritten g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  forwardedCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (replaceFunction p i cleaned) external = some cleanedCode
  forwardedLowered : CoreToFullSsa.program (replaceFunction p i rewritten) external = some forwardedCode
  resultLowered : CoreToFullSsa.program (replaceFunction p i g) external = some resultCode
  branch : FinishBranchForwarding.Checked cleanedCode forwardedCode
  first : f ≠ cleaned → ∀ phases : Cleanup.Execution f cleaned,
    Nonempty (Cleanup.StaticInput p i phases external source)
  last : rewritten ≠ g → ∀ phases : Cleanup.Execution rewritten g,
    Nonempty (Cleanup.StaticInput (replaceFunction p i rewritten) i phases external forwardedCode)

/-- Exact lowered programs around the recorded rematerialization and
the cleanup that follows it. The latter can remove the old literal using
the same symbolic return expression. -/
structure RematRowChecks (p : ssa.SsaProgram) (i : Usize) (f cleaned rewritten g : ssa.SsaFunction)
    (external : Exports) (source : Program) where
  cleanedCode : Program
  rematCode : Program
  resultCode : Program
  cleanedLowered : CoreToFullSsa.program (replaceFunction p i cleaned) external = some cleanedCode
  rematLowered : CoreToFullSsa.program (replaceFunction p i rewritten) external = some rematCode
  resultLowered : CoreToFullSsa.program (replaceFunction p i g) external = some resultCode
  remat : FinishRematConsts.Checked cleanedCode rematCode
  first : f ≠ cleaned → ∀ phases : Cleanup.Execution f cleaned,
    Nonempty (Cleanup.StaticInput p i phases external source)
  last : FinishRematConsts.Checked rematCode resultCode ∨
    (rewritten ≠ g → ∀ phases : Cleanup.Execution rewritten g,
      Nonempty (Cleanup.StaticInput (replaceFunction p i rewritten) i phases external rematCode))

/-- Check each recorded row against the no-edit, forwarding, or
rematerialization proof at its actual pass boundaries. -/
def RecordedInput (initial : opt.OptRun) (external : Exports) : Prop :=
  ∀ {p : ssa.SsaProgram} {i : Usize}
    {f cleaned forwarded unrolled rewritten g : ssa.SsaFunction} {n unrolls copies count : U32},
    Sweep initial.p p i → p.functions.val[i.val]? = some f →
    opt.rewrite.cleanup f = ok cleaned →
    opt.rewrite.forward_single_pred_params cleaned = ok (count, rewritten) →
    ForwardRewrite.Forwarding cleaned forwarded n →
    opt.spec.unroll_counted forwarded = ok (unrolls, unrolled) →
    opt.rewrite.remat_consts unrolled = ok (copies, rewritten) →
    opt.rewrite.cleanup rewritten = ok g →
    ∀ {source : Program}, CoreToFullSsa.program p external = some source →
    (count = 0#u32 ∧ Nonempty (RowChecks p i f cleaned g external source)) ∨
    (0#u32 < n ∧ forwarded = rewritten ∧
      Nonempty (BranchRowChecks p i f cleaned rewritten g external source)) ∨
    (0#u32 < copies ∧ cleaned = unrolled ∧
      Nonempty (RematRowChecks p i f cleaned rewritten g external source))

theorem StaticInput.recorded {initial : opt.OptRun} {external : Exports}
    (checked : StaticInput initial external) : RecordedInput initial external := by
  intro p i f cleaned forwarded unrolled rewritten g n unrolls copies count prior selected first forward edit unroll remat last source before
  exact .inl (checked prior selected first forward last before)

private theorem cleanup_stage {contract : ProgramPassContract} {p : ssa.SsaProgram}
    {i : Usize} {f g : ssa.SsaFunction} {external : Exports} {source target : Program}
    (selected : p.functions.val[i.val]? = some f) (ran : opt.rewrite.cleanup f = ok g)
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program (replaceFunction p i g) external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : f ≠ g → ∀ phases : Cleanup.Execution f g,
      Nonempty (Cleanup.StaticInput p i phases external source)) :
    ProductionOptStage contract source target := by
  by_cases same : f = g
  · subst g
    rw [Cleanup.replace_self selected, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  · exact .ofCleanupStatic ran selected before after outside
      (fun phases => Classical.choice (checked same phases))

private theorem row_stage {contract : ProgramPassContract} {initial : opt.OptRun}
    {p : ssa.SsaProgram} {i : Usize} {f g : ssa.SsaFunction} {external : Exports} {source : Program}
    (prior : Sweep initial.p p i) (selected : p.functions.val[i.val]? = some f)
    (stages : OptimizerPrefix.FinishRowStages f g)
    (before : CoreToFullSsa.program p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (checked : RecordedInput initial external) :
    ∃ target, CoreToFullSsa.program (replaceFunction p i g) external = some target ∧
      ProductionOptStage contract source target := by
  obtain ⟨cleaned, rewritten, count, forwarded, unrolled, n, unrolls, copies, _,
    first, forward, ⟨edit⟩, unroll, remat, _, _, last⟩ := stages
  rcases checked prior selected first forward edit unroll remat last before with
    ⟨rfl, ⟨row⟩⟩ | ⟨_, _, ⟨row⟩⟩ | ⟨_, _, ⟨row⟩⟩
  · have same := FinishForwarding.unchanged forward row.checkedForward
    subst rewritten
    have firstStage : ProductionOptStage contract source row.cleanedCode :=
      cleanup_stage selected first before row.cleanedLowered outside row.first
    have after : CoreToFullSsa.program (replaceFunction (replaceFunction p i cleaned) i g) external =
        some row.resultCode := by
      rw [Cleanup.replace_twice]
      exact row.resultLowered
    have lastStage : ProductionOptStage contract row.cleanedCode row.resultCode :=
      cleanup_stage (Cleanup.replace_selected selected _) last row.cleanedLowered after outside row.last
    exact ⟨row.resultCode, row.resultLowered,
      ⟨fun runtime valid => (firstStage.sound runtime valid).trans (lastStage.sound runtime valid)⟩⟩
  · have firstStage : ProductionOptStage contract source row.cleanedCode :=
      cleanup_stage selected first before row.cleanedLowered outside row.first
    have after : CoreToFullSsa.program (replaceFunction (replaceFunction p i rewritten) i g) external =
        some row.resultCode := by
      rw [Cleanup.replace_twice]
      exact row.resultLowered
    have lastStage : ProductionOptStage contract row.forwardedCode row.resultCode :=
      cleanup_stage (Cleanup.replace_selected selected _) last row.forwardedLowered after outside row.last
    exact ⟨row.resultCode, row.resultLowered, ⟨fun runtime valid =>
      (firstStage.sound runtime valid).trans
        ((row.branch.sound runtime row.forwardedLowered).trans (lastStage.sound runtime valid))⟩⟩

  · have firstStage : ProductionOptStage contract source row.cleanedCode :=
      cleanup_stage selected first before row.cleanedLowered outside row.first
    have finalStage : ProductionOptStage contract row.rematCode row.resultCode := by
      rcases row.last with pure | cleanup
      · exact ⟨fun runtime _ => pure.sound runtime row.resultLowered⟩
      · have after : CoreToFullSsa.program (replaceFunction (replaceFunction p i rewritten) i g) external =
            some row.resultCode := by
          rw [Cleanup.replace_twice]
          exact row.resultLowered
        exact cleanup_stage (Cleanup.replace_selected selected _) last row.rematLowered after outside cleanup
    exact ⟨row.resultCode, row.resultLowered, ⟨fun runtime valid =>
      (firstStage.sound runtime valid).trans
        ((row.remat.sound runtime row.rematLowered).trans (finalStage.sound runtime valid))⟩⟩

private theorem sweep_stage {contract : ProgramPassContract} {initial : opt.OptRun}
    {p : ssa.SsaProgram} {i : Usize} {external : Exports} {source : Program}
    {sweep : Sweep initial.p p i} (history : OptimizerPrefix.FinishSweepHistory sweep)
    (before : CoreToFullSsa.program initial.p external = some source)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (checked : RecordedInput initial external) :
    ∃ target, CoreToFullSsa.program p external = some target ∧ ProductionOptStage contract source target := by
  induction history with
  | start => exact ⟨source, before, .ofIdentity contract rfl⟩
  | @step _ _ _ _ _ prior selected _ _ _ stages ih =>
    obtain ⟨mid, lowered, earlier⟩ := ih
    obtain ⟨target, after, step⟩ := row_stage (contract := contract) prior selected stages lowered outside checked
    exact ⟨target, after, ⟨fun runtime valid => (earlier.sound runtime valid).trans (step.sound runtime valid)⟩⟩

theorem stage_from_history {contract : ProgramPassContract} {run : opt.OptRun}
    {plan : witness.ProgramWitness} {original output : ssa.SsaProgram} {stats : opt.OptStats}
    {external : Exports} {source initial target : Program}
    (history : OptimizerPrefix.FinishHistory run original plan output stats)
    (before : CoreToFullSsa.program original external = some source)
    (atFinish : CoreToFullSsa.program run.p external = some initial)
    (after : CoreToFullSsa.program output external = some target)
    (earlier : ProductionOptStage contract source initial)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : RecordedInput run external) : ProductionOptStage contract source target := by
  rcases history with ⟨_, result⟩ | ⟨rows, flagged, _, _, _, _, _, swept, flags, _, result⟩
  · rcases result_selected result with rfl | ⟨rfl, _⟩
    · exact .ofIdentity contract (Option.some.inj (before.symm.trans after))
    · have same := Option.some.inj (atFinish.symm.trans after)
      exact same ▸ earlier
  · rcases result_selected result with rfl | ⟨rfl, _⟩
    · exact .ofIdentity contract (Option.some.inj (before.symm.trans after))
    · obtain ⟨code, lowering, later⟩ := sweep_stage (contract := contract) swept atFinish outside checked
      rw [sweep_program rows, flags_preserve_lowering flags external, after] at lowering
      cases Option.some.inj lowering
      exact ⟨fun runtime valid => (earlier.sound runtime valid).trans (later.sound runtime valid)⟩

theorem stage {contract : ProgramPassContract} {run : opt.OptRun} {plan : witness.ProgramWitness}
    {original output : ssa.SsaProgram} {stats : opt.OptStats} {external : Exports}
    {source initial target : Program}
    (ran : opt.opt_finish run original plan = ok (output, stats))
    (before : CoreToFullSsa.program original external = some source)
    (atFinish : CoreToFullSsa.program run.p external = some initial)
    (after : CoreToFullSsa.program output external = some target)
    (earlier : ProductionOptStage contract source initial)
    (outside : ∀ m n a pc, external m n a ≠ .function pc)
    (checked : StaticInput run external) : ProductionOptStage contract source target :=
  stage_from_history (OptimizerPrefix.finish_history_of_run ran) before atFinish after earlier outside checked.recorded

end BeamcProofs.Opt.Extracted.Finish
