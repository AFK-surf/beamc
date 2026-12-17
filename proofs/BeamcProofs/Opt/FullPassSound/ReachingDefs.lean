import BeamcProofs.Opt.FullPassSound.Pipeline
import BeamcProofs.Spec.FullSsaExtTargets

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

/-- Results committed by one function-local transition. The write set is
specific to the taken edge, so a primitive's side exit never inherits its
success definitions. -/
structure RegisterEffect (before after : RegFile) (writes : List Nat) : Prop where
  unchanged : ∀ slot, slot ∉ writes → after slot = before slot
  defined : ∀ slot, slot ∈ writes → ∃ value, after slot = some value

theorem RegisterEffect.nil (regs : RegFile) : RegisterEffect regs regs [] :=
  ⟨fun _ _ => rfl, by simp⟩

theorem RegisterEffect.write (regs : RegFile) (dst : Nat) (value : FullVal) :
    RegisterEffect regs (regs.write dst value) [dst] := by
  constructor
  · intro slot missing
    have ne : dst ≠ slot := fun eq => missing (by simp [eq])
    simp [RegFile.write, ne]
  · intro slot present
    have eq : slot = dst := by simpa using present
    subst slot
    exact ⟨value, by simp [RegFile.write]⟩

theorem RegisterEffect.append {before mid after : RegFile} {first second : List Nat}
    (a : RegisterEffect before mid first) (b : RegisterEffect mid after second) :
    RegisterEffect before after (first ++ second) := by
  constructor
  · intro slot missing
    have hm : slot ∉ first ∧ slot ∉ second := by simpa using missing
    exact (b.unchanged slot hm.2).trans (a.unchanged slot hm.1)
  · intro slot present
    by_cases later : slot ∈ second
    · exact b.defined slot later
    · have earlier : slot ∈ first := (List.mem_append.mp present).resolve_right later
      obtain ⟨value, read⟩ := a.defined slot earlier
      exact ⟨value, (b.unchanged slot later).trans read⟩

theorem RegisterEffect.writeMany {regs result : RegFile} {slots : List Nat}
    {values : List FullVal} (ok : regs.writeMany slots values = some result) :
    RegisterEffect regs result slots := by
  induction slots generalizing regs result values with
  | nil =>
    cases values with
    | nil =>
      simp only [RegFile.writeMany, Option.some.injEq] at ok
      subst result
      exact RegisterEffect.nil regs
    | cons _ _ => simp [RegFile.writeMany] at ok
  | cons slot slots ih =>
    cases values with
    | nil => simp [RegFile.writeMany] at ok
    | cons v vs =>
      exact (RegisterEffect.write regs slot v).append (ih ok)

theorem RegisterEffect.bindResults {regs result : RegFile} {slots : List Nat}
    {values : List FullVal} (ok : FullSsa.bindResults regs slots values = some result) :
    RegisterEffect regs result slots := by
  rw [Sim.BeamToSsa.FullTrace.bindResults_simulates] at ok
  exact RegisterEffect.writeMany ok

/-- Parallel result slots are distinct for a well-formed worker call.
Each slot then contains the corresponding value in the return vector. -/
theorem writeMany_read_result {regs result : RegFile} {slots : List Nat} {values : List FullVal}
    (ok : regs.writeMany slots values = some result) (unique : slots.Nodup)
    (paired : (slot, value) ∈ slots.zip values) :
    result slot = some value := by
  induction slots generalizing regs result values with
  | nil => simp at paired
  | cons dst slots ih =>
    cases values with
    | nil => simp at paired
    | cons head values =>
      have tail : (regs.write dst head).writeMany slots values = some result := ok
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
      simp only [List.zip_cons_cons, List.mem_cons] at paired
      rcases paired with same | rest
      · cases same
        rw [(RegisterEffect.writeMany tail).unchanged _ fresh]
        simp [RegFile.write]
      · exact ih tail distinct rest

theorem bindResults_read_result {regs result : RegFile} {slots : List Nat} {values : List FullVal}
    (ok : FullSsa.bindResults regs slots values = some result) (unique : slots.Nodup)
    (paired : (slot, value) ∈ slots.zip values) :
    result slot = some value := by
  rw [Sim.BeamToSsa.FullTrace.bindResults_simulates] at ok
  exact writeMany_read_result ok unique paired

def operandSlots : Operand → List Nat
  | .param (slot + 1) => [slot]
  | .param 0 | .constant _ => []

theorem operand_read_of_agreement (operand : Operand) (left right : RegFile)
    (agreement : ∀ slot ∈ operandSlots operand, left slot = right slot) :
    operand.read left = operand.read right := by
  cases operand with
  | constant _ => rfl
  | param index =>
    cases index with
    | zero => rfl
    | succ slot => exact agreement slot (by simp [operandSlots])

theorem operands_read_of_agreement (operands : List Operand) (left right : RegFile)
    (agreement : ∀ slot ∈ operands.flatMap operandSlots, left slot = right slot) :
    operands.mapM (Operand.read left) = operands.mapM (Operand.read right) := by
  induction operands with
  | nil => rfl
  | cons operand rest ih =>
    have head := operand_read_of_agreement operand left right
      (fun slot h => agreement slot (by simp [h]))
    have tail := ih (fun slot h => agreement slot (by simp [h]))
    simp only [List.mapM_cons, head, tail]

theorem RegisterEffect.unaffectedOperands {before after : RegFile} {writes : List Nat}
    (effect : RegisterEffect before after writes) (operands : List Operand)
    (disjoint : ∀ slot ∈ operands.flatMap operandSlots, slot ∉ writes) :
    operands.mapM (Operand.read after) = operands.mapM (Operand.read before) :=
  operands_read_of_agreement operands after before
    (fun slot read => effect.unchanged slot (disjoint slot read))

/-- A finite source function's instruction interval in a module-wide code
array. A checked local edge carries only its committed writes. -/
structure FunctionCfg where
  modAtom : Nat
  entry : Nat
  limit : Nat
  successors : Nat → List (Nat × List Nat)

def FunctionCfg.contains (cfg : FunctionCfg) (pc : Nat) : Prop :=
  cfg.entry ≤ pc ∧ pc < cfg.limit

def FunctionCfg.edge (cfg : FunctionCfg) (src dst : Nat) (writes : List Nat) : Prop :=
  (dst, writes) ∈ cfg.successors src

structure FunctionCfg.Closed (cfg : FunctionCfg) : Prop where
  entry : cfg.entry < cfg.limit
  successor : ∀ {src dst writes}, cfg.contains src → cfg.edge src dst writes → cfg.contains dst

def FunctionCfg.checkClosed (cfg : FunctionCfg) : Bool :=
  decide (cfg.entry < cfg.limit) &&
    (List.range (cfg.limit - cfg.entry)).all fun offset =>
      (cfg.successors (cfg.entry + offset)).all fun edge =>
        decide (cfg.entry ≤ edge.1 ∧ edge.1 < cfg.limit)

theorem FunctionCfg.checkClosed_iff (cfg : FunctionCfg) :
    cfg.checkClosed = true ↔ cfg.Closed := by
  unfold FunctionCfg.checkClosed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨entry, edges⟩
    refine ⟨entry, ?_⟩
    intro src dst writes inside edge
    obtain ⟨lower, upper⟩ := inside
    have inRange : src - cfg.entry < cfg.limit - cfg.entry := by omega
    have offset : cfg.entry + (src - cfg.entry) = src := by omega
    exact edges _ inRange (dst, writes) (by simpa only [offset, FunctionCfg.edge] using edge)
  · intro closed
    refine ⟨closed.entry, ?_⟩
    intro offset inRange edge found
    have inside : cfg.contains (cfg.entry + offset) := by
      have entry := closed.entry
      unfold FunctionCfg.contains
      omega
    exact closed.successor (writes := edge.2) inside found

def installedHandlerTargets (blocks : Array Block) (entry limit : Nat) : List Nat :=
  (List.range (limit - entry)).filterMap fun offset =>
    match blocks[entry + offset]? with
    | some (.control (.installHandler _ target _)) => some target
    | _ => none

theorem handlerTarget_of_install {blocks : Array Block} {entry limit pc slot target : Nat}
    (lower : entry ≤ pc) (upper : pc < limit)
    (install : blocks[pc]? = some (.control (.installHandler slot target kind))) :
    target ∈ installedHandlerTargets blocks entry limit := by
  apply List.mem_filterMap.mpr
  refine ⟨pc - entry, List.mem_range.mpr (by omega), ?_⟩
  have atPc : entry + (pc - entry) = pc := by omega
  simp only [atPc, install]

/-- The latest definition of a slot names the entry argument or the source
instruction of the edge that last wrote it. -/
inductive DefinitionSite where
  | argument (slot : Nat)
  | instruction (pc : Nat)
  deriving DecidableEq, Repr

abbrev ReachingDefs := Nat → Option DefinitionSite

def ReachingDefs.entry (arity : Nat) : ReachingDefs :=
  fun slot => if slot < arity then some (.argument slot) else none

def ReachingDefs.transfer (defs : ReachingDefs) (pc : Nat) (writes : List Nat) : ReachingDefs :=
  fun slot => if slot ∈ writes then some (.instruction pc) else defs slot

def ReachingDefs.Sound (defs : ReachingDefs) (regs : RegFile) : Prop :=
  ∀ slot, (defs slot).isSome = true → (regs slot).isSome = true

theorem ReachingDefs.Sound.transfer {defs : ReachingDefs} {before after : RegFile}
    (sound : defs.Sound before) (effect : RegisterEffect before after writes) :
    (defs.transfer pc writes).Sound after := by
  intro slot found
  by_cases written : slot ∈ writes
  · obtain ⟨value, read⟩ := effect.defined slot written
    simp [read]
  · rw [effect.unchanged slot written]
    exact sound slot (by simpa only [ReachingDefs.transfer, ite_eq_right written] using found)

theorem ReachingDefs.entry_sound (point : Point) (process : Process World) (args : List FullVal) :
    (ReachingDefs.entry args.length).Sound (State.initial point process args).frame.regs := by
  intro slot found
  have inside : slot < args.length := by
    by_cases inside : slot < args.length
    · exact inside
    · simp [ReachingDefs.entry, inside] at found
  simp [State.initial, List.getElem?_eq_getElem inside]

/-- Reachability records the exact abstract definition state after each
taken intra-function edge. Definitions of untaken edges are absent. -/
inductive DefinitionWalk (cfg : FunctionCfg) (arity : Nat) : Nat → ReachingDefs → Prop where
  | entry : DefinitionWalk cfg arity cfg.entry (ReachingDefs.entry arity)
  | take : DefinitionWalk cfg arity src defs → cfg.edge src dst writes →
      DefinitionWalk cfg arity dst (defs.transfer src writes)

theorem DefinitionWalk.inFunction {cfg : FunctionCfg} (closed : cfg.Closed)
    (path : DefinitionWalk cfg arity pc defs) : cfg.contains pc := by
  induction path with
  | entry => exact ⟨Nat.le_refl _, closed.entry⟩
  | take _ edge ih => exact closed.successor ih edge

/-- A dataflow check can establish a fact at a function entry and verify
its transfer on each graph edge. Every reachable definition state then
satisfies the checked fact, including at loop headers and joins. -/
theorem DefinitionWalk.invariant {cfg : FunctionCfg}
    (path : DefinitionWalk cfg arity pc defs) (fact : Nat → ReachingDefs → Prop)
    (initial : fact cfg.entry (ReachingDefs.entry arity))
    (preserved : ∀ {src dst writes reaching}, cfg.edge src dst writes → fact src reaching →
      fact dst (reaching.transfer src writes)) :
    fact pc defs := by
  induction path with
  | entry => exact initial
  | take _ edge ih => exact preserved edge ih

/-- A must-definition map records only the slots it can justify uniformly
across all incoming paths. Unknown slots carry no assertion. -/
def ReachingDefs.AgreesWith (candidate actual : ReachingDefs) : Prop :=
  ∀ slot site, candidate slot = some site → actual slot = some site

theorem ReachingDefs.AgreesWith.sound {candidate actual : ReachingDefs} {regs : RegFile}
    (agrees : candidate.AgreesWith actual) (sound : actual.Sound regs) :
    candidate.Sound regs := by
  intro slot found
  cases site : candidate slot with
  | none => simp [site] at found
  | some origin => exact sound slot (congrArg Option.isSome (agrees slot origin site))

/-- A return into a saved continuation resumes at its saved point. Only
the call's declared result slots receive new reaching definitions. -/
theorem returnValues_register_effect (before : State World) (values : List FullVal)
    (saved : before.stack = caller :: rest)
    (takes : returnValues before values = .next trace after) :
    after.frame.point = caller.frame.point ∧ after.stack = rest ∧
      RegisterEffect caller.frame.regs after.frame.regs (caller.workerDsts.getD [caller.dst]) := by
  simp only [returnValues, saved] at takes
  cases written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
  | none => simp [written] at takes
  | some regs =>
    simp only [written, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, rfl, RegisterEffect.writeMany written⟩

private theorem unwind_to_caller (process : Process World) (exc : Exception)
    (current : Frame) (discarded : List Continuation) (saved : Continuation)
    (callers : List Continuation) (handler : Handler) (remaining : List Handler)
    (currentEmpty : current.handlers = [])
    (empty : ∀ frame ∈ discarded, frame.frame.handlers = [])
    (plain : ∀ frame ∈ discarded, frame.callHandler = none) (plainSaved : saved.callHandler = none)
    (installed : saved.frame.handlers = handler :: remaining) :
    unwind process exc current (discarded ++ saved :: callers) =
      .next [] ⟨{ saved.frame with
        point := { saved.frame.point with pc := handler.target }
        handlers := remaining
        caught := some (handler, exc) }, callers, process⟩ := by
  induction discarded generalizing current with
  | nil =>
    simp only [List.nil_append, unwind, currentEmpty, plainSaved]
    rw [unwind.eq_def]
    simp only [installed]
  | cons frame discarded ih =>
    simp only [List.cons_append, unwind, currentEmpty, plain frame (by simp)]
    exact ih frame.frame (empty frame (by simp)) (fun inner found => empty inner (by simp [found]))
      (fun inner found => plain inner (by simp [found]))

private theorem resume_exception_effect {before after callee : State World} {saved : Continuation}
    (stack : callee.stack = discarded ++ saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (currentEmpty : callee.frame.handlers = [])
    (empty : ∀ frame ∈ discarded, frame.frame.handlers = [])
    (plain : ∀ frame ∈ discarded, frame.callHandler = none) (plainSaved : saved.callHandler = none)
    (installed : saved.frame.handlers = handler :: remaining)
    (raised : callee.raise exc = .next trace after) :
    before.currentModule = after.currentModule ∧ after.frame.point.pc = handler.target ∧
      RegisterEffect before.frame.regs after.frame.regs [] := by
  rw [State.raise, stack, unwind_to_caller _ _ _ _ _ _ _ _ currentEmpty empty plain plainSaved installed] at raised
  obtain ⟨_, rfl⟩ := TracedStep.next.inj raised
  rw [frame]
  exact ⟨rfl, rfl, RegisterEffect.nil _⟩

/-- A local step or a successful return transfers definitions within one
activation. Returns and unwinds both start from the saved caller frame. -/
inductive FunctionTransfer (runtime : Runtime World) (program : Program) :
    State World → State World → List Nat → Prop where
  | step : ssaLocalStep runtime program before = .next trace after →
      RegisterEffect before.frame.regs after.frame.regs writes →
      FunctionTransfer runtime program before after writes
  | resumed {callee : State World} :
      callee.stack = saved :: before.stack → saved.frame = before.advance.frame →
      returnValues callee values = .next trace after →
      FunctionTransfer runtime program before after (saved.workerDsts.getD [saved.dst])
  | exception {callee : State World} {saved : Continuation} :
      callee.stack = discarded ++ saved :: before.stack → saved.frame = before.advance.frame →
      callee.frame.handlers = [] → (∀ frame ∈ discarded, frame.frame.handlers = []) →
      (∀ frame ∈ discarded, frame.callHandler = none) → saved.callHandler = none →
      saved.frame.handlers = handler :: remaining → callee.raise exc = .next trace after →
      FunctionTransfer runtime program before after []

theorem FunctionTransfer.registers {runtime : Runtime World} {program : Program}
    (transfer : FunctionTransfer runtime program before after writes) :
    RegisterEffect before.frame.regs after.frame.regs writes := by
  cases transfer with
  | step _ effect => exact effect
  | resumed stack frame returned =>
    have effect := (returnValues_register_effect _ _ stack returned).2.2
    rw [frame] at effect
    exact effect
  | exception stack frame currentEmpty empty plain plainSaved installed raised =>
    exact (resume_exception_effect stack frame currentEmpty empty plain plainSaved installed raised).2.2

theorem FunctionTransfer.module {runtime : Runtime World} {program : Program}
    (transfer : FunctionTransfer runtime program before after writes) :
    before.currentModule = after.currentModule := by
  cases transfer with
  | step take _ => exact (scopedStep_next.mp take).2.2.2
  | resumed stack frame returned =>
    have point := (returnValues_register_effect _ _ stack returned).1
    rw [frame] at point
    exact (congrArg Point.modAtom point).symm
  | exception stack frame currentEmpty empty plain plainSaved installed raised =>
    exact (resume_exception_effect stack frame currentEmpty empty plain plainSaved installed raised).1

/-- Concrete, scoped function transitions carry the dataflow
facts used by the optimizers. -/
inductive FunctionRun (cfg : FunctionCfg) (runtime : Runtime World) (program : Program)
    (process : Process World) (args : List FullVal) (callers : List Continuation) : State World → Prop where
  | entry : FunctionRun cfg runtime program process args callers
      { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers }
  | take : FunctionRun cfg runtime program process args callers before →
      FunctionTransfer runtime program before after writes →
      cfg.edge before.frame.point.pc after.frame.point.pc writes →
      FunctionRun cfg runtime program process args callers after

theorem FunctionRun.invariant {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal}
    (run : FunctionRun cfg runtime program process args callers state) (fact : State World → Prop)
    (initial : fact { State.initial ⟨cfg.modAtom, cfg.entry⟩ process args with stack := callers })
    (preserved : ∀ {before after writes}, cfg.edge before.frame.point.pc
      after.frame.point.pc writes → FunctionTransfer runtime program before after writes →
      fact before → fact after) :
    fact state := by
  induction run with
  | entry => exact initial
  | take _ transfer edge ih => exact preserved edge transfer ih

theorem FunctionRun.reaching {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    {process : Process World} {args : List FullVal} {state : State World}
    (run : FunctionRun cfg runtime program process args callers state) :
    ∃ defs, DefinitionWalk cfg args.length state.frame.point.pc defs ∧ defs.Sound state.frame.regs := by
  induction run with
  | entry => exact ⟨_, .entry, ReachingDefs.entry_sound _ process args⟩
  | take _ transfer edge ih =>
    obtain ⟨defs, reached, sound⟩ := ih
    exact ⟨_, reached.take edge, sound.transfer transfer.registers⟩

theorem FunctionRun.inModule {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    (run : FunctionRun cfg runtime program process args callers state) : state.currentModule = cfg.modAtom := by
  induction run with
  | entry => rfl
  | take _ transfer _ ih => exact transfer.module.symm.trans ih

theorem FunctionRun.inFunction {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    (closed : cfg.Closed) (run : FunctionRun cfg runtime program process args callers state) :
    cfg.contains state.frame.point.pc := by
  obtain ⟨_, path, _⟩ := run.reaching
  exact path.inFunction closed

theorem FunctionRun.mustDefinition {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    (run : FunctionRun cfg runtime program process args callers state)
    (annotate : Nat → ReachingDefs)
    (initial : (annotate cfg.entry).AgreesWith (ReachingDefs.entry args.length))
    (preserved : ∀ {src dst writes reaching}, cfg.edge src dst writes →
      (annotate src).AgreesWith reaching →
      (annotate dst).AgreesWith (reaching.transfer src writes)) :
    (annotate state.frame.point.pc).Sound state.frame.regs := by
  obtain ⟨_, path, sound⟩ := run.reaching
  exact (path.invariant (fun pc => (annotate pc).AgreesWith) initial preserved).sound sound

/-- Each actual function-local transition must be represented by an edge
with its own write footprint. This is a local graph obligation. -/
def FunctionCfg.Realizes (cfg : FunctionCfg) (runtime : Runtime World) (program : Program) : Prop :=
  ∀ {before after : State World} {trace : Trace},
    before.currentModule = cfg.modAtom → cfg.contains before.frame.point.pc →
    ssaLocalStep runtime program before = .next trace after →
    ∃ writes, cfg.edge before.frame.point.pc after.frame.point.pc writes ∧
      RegisterEffect before.frame.regs after.frame.regs writes

theorem FunctionRun.extend {cfg : FunctionCfg} {runtime : Runtime World} {program : Program}
    (closed : cfg.Closed) (realizes : cfg.Realizes runtime program)
    (path : Segment (ssaLocalStep runtime program) before steps trace after) :
    FunctionRun cfg runtime program process args callers before →
      FunctionRun cfg runtime program process args callers after := by
  induction path with
  | nil => exact id
  | cons first _ ih =>
    intro run
    obtain ⟨_, edge, effect⟩ := realizes run.inModule (run.inFunction closed) first
    exact ih (run.take (.step first effect) edge)

theorem jump_effect (runtime : Runtime World) (s : State World) (target : Nat)
    (takes : jump runtime s target = .next trace after) :
    after.frame.point.pc = target ∧ after.frame.regs = s.frame.regs := by
  by_cases backward : target ≤ s.frame.point.pc
  · simp only [jump, ite_eq_left backward, State.charge, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, rfl⟩
  · simp only [jump, ite_eq_right backward, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, rfl⟩

theorem readEdgeArgs_destinations (regs : RegFile) {arguments : List (Nat × Operand)}
    {moves : List (Nat × FullVal)}
    (read : arguments.mapM (fun (dst, operand) => (operand.read regs).map (dst, ·)) = some moves) :
    moves.map Prod.fst = arguments.map Prod.fst := by
  induction arguments generalizing moves with
  | nil => simpa using congrArg (Option.map (List.map Prod.fst)) read.symm
  | cons a args ih =>
    rcases a with ⟨dst, operand⟩
    cases head : operand.read regs with
    | none => simp [List.mapM_cons, head] at read
    | some value =>
      cases tail : args.mapM (fun (d, op) => (op.read regs).map (d, ·)) with
      | none => simp [List.mapM_cons, head, tail] at read
      | some rest =>
        have found : (dst, value) :: rest = moves := by
          simpa [List.mapM_cons, head, tail] using read
        subst moves
        simp only [List.map_cons, ih tail]

private theorem RegisterEffect.moves (regs : RegFile) (values : List (Nat × FullVal)) :
    RegisterEffect regs (values.foldl (fun r pair => r.write pair.1 pair.2) regs)
      (values.map Prod.fst) := by
  induction values generalizing regs with
  | nil => exact RegisterEffect.nil regs
  | cons pair values ih =>
    exact (RegisterEffect.write regs pair.1 pair.2).append (ih _)

theorem execEdge_effect (runtime : Runtime World) (s : State World) (edge : Edge)
    (takes : execEdge runtime s edge = .next trace after) :
    after.frame.point.pc = edge.target ∧
      RegisterEffect s.frame.regs after.frame.regs (edge.arguments.map Prod.fst) := by
  unfold execEdge at takes
  cases read : edge.arguments.mapM
      (fun (dst, operand) => (operand.read s.frame.regs).map (dst, ·)) with
  | none => simp [read] at takes
  | some values =>
    simp only [read] at takes
    obtain ⟨target, regs⟩ := jump_effect _ _ _ takes
    refine ⟨target, ?_⟩
    rw [regs, ← readEdgeArgs_destinations s.frame.regs read]
    exact RegisterEffect.moves s.frame.regs values

theorem execPrim_success_effect (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (reads : body.args.mapM (Operand.read s.frame.regs) = some operands)
    (evaluates : body.op.eval runtime s.currentModule s.process operands = .values results process trace)
    (takes : execPrim runtime s body = .next emitted after) :
    after.frame.point.pc = s.frame.point.pc + 1 ∧
      RegisterEffect s.frame.regs after.frame.regs body.replacements := by
  simp only [execPrim, reads, evaluates] at takes
  cases binds : bindResults s.frame.regs body.replacements results with
  | none => simp [binds] at takes
  | some regs =>
    simp only [binds, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, RegisterEffect.bindResults binds⟩

theorem execPrim_sideExit_effect (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (reads : body.args.mapM (Operand.read s.frame.regs) = some operands)
    (evaluates : body.op.eval runtime s.currentModule s.process operands = .failed exc process trace)
    (fail : body.failBlock = some target)
    (takes : execPrim runtime s body = .next emitted after) :
    after.frame.point.pc = target ∧ RegisterEffect s.frame.regs after.frame.regs [] := by
  simp only [execPrim, reads, evaluates, fail] at takes
  by_cases backward : target ≤ s.frame.point.pc
  · simp only [jump, ite_eq_left backward, State.charge, TracedStep.prepend,
      TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, RegisterEffect.nil _⟩
  · simp only [jump, ite_eq_right backward, TracedStep.prepend, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, RegisterEffect.nil _⟩

private theorem unwind_stack_suffix (process : Process World) (exc : Exception)
    (frame : Frame) (stack : List Continuation)
    (takes : unwind process exc frame stack = .next trace after) :
    ∃ discarded, stack = discarded ++ after.stack := by
  induction stack generalizing frame with
  | nil =>
    cases handlers : frame.handlers with
    | nil => simp [unwind, handlers] at takes
    | cons handler rest =>
      simp only [unwind, handlers, TracedStep.next.injEq] at takes
      obtain ⟨_, rfl⟩ := takes
      exact ⟨[], rfl⟩
  | cons caller rest ih =>
    cases handlers : frame.handlers with
    | nil =>
      cases edge : caller.callHandler with
      | some handler =>
        simp only [unwind, handlers, edge, TracedStep.next.injEq] at takes
        obtain ⟨_, rfl⟩ := takes
        exact ⟨[caller], rfl⟩
      | none =>
        have popped : unwind process exc caller.frame rest = .next trace after := by
          simpa only [unwind, handlers, edge] using takes
        obtain ⟨discarded, remains⟩ := ih caller.frame popped
        exact ⟨caller :: discarded, congrArg (caller :: ·) remains⟩
    | cons handler restHandlers =>
      simp only [unwind, handlers, TracedStep.next.injEq] at takes
      obtain ⟨_, rfl⟩ := takes
      exact ⟨[], rfl⟩

private theorem unwind_stack_length_le (process : Process World) (exc : Exception)
    (frame : Frame) (stack : List Continuation)
    (takes : unwind process exc frame stack = .next trace after) :
    after.stack.length ≤ stack.length := by
  obtain ⟨_, remaining⟩ := unwind_stack_suffix process exc frame stack takes
  rw [remaining, List.length_append]
  omega

/-- A raise that stays in its activation only transfers control to a handler
in the active frame. The landing pad commits the exception's registers on
its own subsequent edge. -/
theorem raise_local_effect (s : State World) (exc : Exception)
    (takes : s.raise exc = .next trace after) (stack : after.stack = s.stack) :
    ∃ handler ∈ s.frame.handlers, after.frame.point.pc = handler.target ∧
      RegisterEffect s.frame.regs after.frame.regs [] := by
  cases handlers : s.frame.handlers with
  | nil =>
    cases callers : s.stack with
    | nil => simp [State.raise, unwind, handlers, callers] at takes
    | cons caller rest =>
      have depth : after.stack.length ≤ rest.length := by
        cases edge : caller.callHandler with
        | some handler =>
          simp only [State.raise, unwind, handlers, callers, edge, TracedStep.next.injEq] at takes
          obtain ⟨_, rfl⟩ := takes
          exact Nat.le_refl _
        | none =>
          have popped : unwind s.process exc caller.frame rest = .next trace after := by
            simpa only [State.raise, unwind, handlers, callers, edge] using takes
          exact unwind_stack_length_le s.process exc caller.frame rest popped
      rw [stack, callers] at depth
      simp only [List.length_cons] at depth
      omega
  | cons handler rest =>
    cases callers : s.stack <;>
      simp only [State.raise, unwind, callers, handlers, TracedStep.next.injEq] at takes <;>
      obtain ⟨_, rfl⟩ := takes <;>
      exact ⟨handler, by simp, rfl, RegisterEffect.nil _⟩

/-- The function graph records one edge for success and the explicit side
exit or the reachable handler entries for failure. -/
def primitiveSuccessors (pc : Nat) (handlers : List Nat) (body : PrimBlock) :
    List (Nat × List Nat) :=
  (pc + 1, body.replacements) ::
    match body.failBlock with
    | some exit => [(exit, [])]
    | none => handlers.map (·, [])

theorem execPrim_on_successor (runtime : Runtime World) (s : State World) (body : PrimBlock)
    (handlers : ∀ h ∈ s.frame.handlers, h.target ∈ handlerTargets)
    (takes : execPrim runtime s body = .next emitted after) (stack : after.stack = s.stack) :
    ∃ writes, (after.frame.point.pc, writes) ∈ primitiveSuccessors s.frame.point.pc handlerTargets body ∧
      RegisterEffect s.frame.regs after.frame.regs writes := by
  cases reads : body.args.mapM (Operand.read s.frame.regs) with
  | none => simp [execPrim, reads] at takes
  | some operands =>
    cases evaluates : body.op.eval runtime s.currentModule s.process operands with
    | malformed => simp [execPrim, reads, evaluates] at takes
    | values results process trace =>
      obtain ⟨pc, effect⟩ := execPrim_success_effect runtime s body reads evaluates takes
      exact ⟨body.replacements, by simp [primitiveSuccessors, pc], effect⟩
    | failed exc process trace =>
      cases fail : body.failBlock with
      | some target =>
        obtain ⟨pc, effect⟩ := execPrim_sideExit_effect runtime s body reads evaluates fail takes
        exact ⟨[], by simp [primitiveSuccessors, fail, pc], effect⟩
      | none =>
        let raised : State World := { s with process }
        have emits : (raised.raise exc).prepend trace = .next emitted after := by
          simpa only [execPrim, reads, evaluates, fail] using takes
        cases step : raised.raise exc with
        | stuck | done | blocked => simp [step, TracedStep.prepend] at emits
        | next more resumed =>
          simp only [step, TracedStep.prepend, TracedStep.next.injEq] at emits
          obtain ⟨_, rfl⟩ := emits
          obtain ⟨handler, found, pc, effect⟩ := raise_local_effect raised exc step stack
          exact ⟨[], by simp [primitiveSuccessors, fail, pc, handlers handler found], effect⟩

private def handlerSuccessors (handlers : List Nat) : List (Nat × List Nat) :=
  handlers.map (·, [])

private def callSuccessors (pc : Nat) (handlers : List Nat) (mode : CallMode) :
    List (Nat × List Nat) :=
  match mode with
  | .keep dst => (pc + 1, [dst]) :: handlerSuccessors handlers
  | .keepMany dsts => (pc + 1, dsts) :: handlerSuccessors handlers
  | .tail => []

/-- Enumerate control exits within an activation. Non-tail calls also
contribute their continuation and exception edges for the resumed frame. -/
def controlSuccessors (pc : Nat) (handlers : List Nat) : Term → List (Nat × List Nat)
  | .branch target => [(target, [])]
  | .condBr _ yes no =>
    [(yes.target, yes.arguments.map Prod.fst), (no.target, no.arguments.map Prod.fst)]
  | .installHandler .. | .removeTry .. | .checkReductions .. => [(pc + 1, [])]
  | .landingPad .. => [(pc + 1, [0, 1, 2])]
  | .finishCatch .. => [(pc + 1, []), (pc + 1, [0])]
  | .raiseTryClause .. | .throwException .. => handlerSuccessors handlers
  | .recvWait resume _ | .recvWaitForever resume =>
    (resume, []) :: (pc + 1, []) :: handlerSuccessors handlers
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode |
    .callClosure _ _ mode | .callApply _ _ _ mode => callSuccessors pc handlers mode
  | _ => []

private theorem raise_on_handler (state : State World) (exc : Exception)
    (handlers : ∀ h ∈ state.frame.handlers, h.target ∈ handlerTargets)
    (takes : state.raise exc = .next trace after) (stack : after.stack = state.stack) :
    (after.frame.point.pc, []) ∈ handlerSuccessors handlerTargets ∧
      RegisterEffect state.frame.regs after.frame.regs [] := by
  obtain ⟨handler, found, pc, effect⟩ := raise_local_effect state exc takes stack
  exact ⟨by simp [handlerSuccessors, pc, handlers handler found], effect⟩

private theorem waitTimeout_on_successor (runtime : Runtime World) (state : State World)
    (resume : Nat) (value : FullVal)
    (handlers : ∀ h ∈ state.frame.handlers, h.target ∈ handlerTargets)
    (takes : waitTimeout runtime state resume value = .next trace after)
    (stack : after.stack = state.stack) :
    (after.frame.point.pc, []) ∈
        (resume, []) :: (state.frame.point.pc + 1, []) :: handlerSuccessors handlerTargets ∧
      RegisterEffect state.frame.regs after.frame.regs [] := by
  unfold waitTimeout at takes
  cases decoded : timeoutValue runtime value with
  | none =>
    simp only [decoded] at takes
    obtain ⟨edge, effect⟩ := raise_on_handler state _ handlers takes stack
    exact ⟨by simp [edge], effect⟩
  | some duration =>
    simp only [decoded] at takes
    split at takes
    · obtain ⟨target, regs⟩ := jump_effect _ _ _ takes
      exact ⟨by simp [target], regs ▸ RegisterEffect.nil _⟩
    · split at takes
      · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
        exact ⟨by simp [State.advance, State.atPc], RegisterEffect.nil _⟩
      · rcases oracle : runtime.wait state.process.world state.process.pid duration
          with ⟨result, world⟩
        cases result with
        | arrived messages =>
          simp only [oracle] at takes
          let process := { state.process with world }
          let mailbox := messages.foldl
            (fun mailbox (priority, message) => mailbox.enqueue priority message) process.mailbox
          let next := { state with process := { process with mailbox } }
          change (jump runtime next resume).prepend [.evYield] = .next trace after at takes
          cases step : jump runtime next resume with
          | stuck | done | blocked => simp [step, TracedStep.prepend] at takes
          | next events resumed =>
            simp only [step, TracedStep.prepend, TracedStep.next.injEq] at takes
            obtain ⟨_, rfl⟩ := takes
            obtain ⟨target, regs⟩ := jump_effect _ _ _ step
            exact ⟨by simp [target], regs ▸ RegisterEffect.nil _⟩
        | timedOut =>
          simp only [oracle] at takes
          split at takes
          · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
            exact ⟨by simp [State.advance, State.atPc], RegisterEffect.nil _⟩
          · cases takes
        | blocked => simp [oracle] at takes

private theorem execTerm_on_successor (runtime : Runtime World) (program : Program)
    (state : State World) (term : Term)
    (scope : ssaLocalBlock (.control term) = true)
    (handlers : ∀ h ∈ state.frame.handlers, h.target ∈ handlerTargets)
    (takes : execTerm runtime program state term = .next trace after)
    (stack : after.stack = state.stack) :
    ∃ writes, (after.frame.point.pc, writes) ∈
        controlSuccessors state.frame.point.pc handlerTargets term ∧
      RegisterEffect state.frame.regs after.frame.regs writes := by
  cases term <;> try contradiction
  case branch target =>
    obtain ⟨pc, regs⟩ := jump_effect _ _ _ takes
    exact ⟨[], by simp [controlSuccessors, pc], regs ▸ RegisterEffect.nil _⟩
  case condBr condition yes no =>
    cases read : condition.read state.frame.regs with
    | none => simp [execTerm, read] at takes
    | some value =>
      cases value <;> simp only [execTerm, read, reduceCtorEq] at takes
      case bool value =>
        cases value <;> simp only [Bool.false_eq_true, ite_false, ite_true] at takes
        · obtain ⟨pc, effect⟩ := execEdge_effect _ _ _ takes
          exact ⟨_, by simp [controlSuccessors, pc], effect⟩
        · obtain ⟨pc, effect⟩ := execEdge_effect _ _ _ takes
          exact ⟨_, by simp [controlSuccessors, pc], effect⟩
  case installHandler =>
    obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
    exact ⟨[], by simp [controlSuccessors, State.advance, State.atPc], RegisterEffect.nil _⟩
  case removeTry slot =>
    obtain ⟨point, regs⟩ := tryEnd_next state slot takes
    exact ⟨[], by simp [controlSuccessors, point, State.advance, State.atPc],
      regs ▸ RegisterEffect.nil _⟩
  case landingPad slot =>
    change tryCase state slot = .next trace after at takes
    unfold tryCase at takes
    split at takes
    · split at takes
      · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
        refine ⟨[0, 1, 2], by simp [controlSuccessors, State.advance, State.atPc], ?_⟩
        exact ((RegisterEffect.write _ 0 _).append (RegisterEffect.write _ 1 _)).append
          (RegisterEffect.write _ 2 _)
      · cases takes
    · cases takes
  case raiseTryClause operand =>
    simp only [execTerm] at takes
    split at takes
    · exact ⟨[], raise_on_handler state _ handlers takes stack⟩
    · cases takes
  case finishCatch slot =>
    change catchEnd runtime state slot = .next trace after at takes
    cases caught : state.frame.caught with
    | some result =>
      rcases result with ⟨handler, exc⟩
      simp only [catchEnd, caught] at takes
      split at takes
      · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
        exact ⟨[0], by simp [controlSuccessors, State.advance, State.atPc],
          RegisterEffect.write _ 0 _⟩
      · cases takes
    | none =>
      obtain ⟨point, regs⟩ := catchEnd_uncaught_next runtime state slot caught takes
      exact ⟨[], by simp [controlSuccessors, point, State.advance, State.atPc],
        regs ▸ RegisterEffect.nil _⟩
  case throwException =>
    simp only [execTerm] at takes
    split at takes
    · exact ⟨[], raise_on_handler state _ handlers takes stack⟩
    · cases takes
  case recvWait =>
    simp only [execTerm] at takes
    split at takes
    · exact ⟨[], waitTimeout_on_successor runtime state _ _ handlers takes stack⟩
    · cases takes
  case recvWaitForever =>
    simp only [execTerm] at takes
    exact ⟨[], waitTimeout_on_successor runtime state _ _ handlers takes stack⟩
  case checkReductions =>
    obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
    exact ⟨[], by simp [controlSuccessors, State.advance, State.atPc],
      RegisterEffect.nil _⟩

/-- Local exits of an extended row: its `targets`, each with the registers
its edge writes, plus the active handlers for a failure that unwinds. -/
def extSuccessors (pc : Nat) (handlers : List Nat) : ExtBlock → List (Nat × List Nat)
  | .primitive _ _ writes failure =>
    (pc + 1, writes) :: match failure with
      | some exit => [(exit, [])]
      | none => handlerSuccessors handlers
  | .landing _ writes => [(pc + 1, writes)]
  | .caughtPrimitive _ _ writes handler => [(pc + 1, writes), (handler.pc, [])]
  | .caughtCall call handler => [(pc + 1, call.callWrites), (handler.pc, [])]
  | .select _ _ cases fallback =>
    (fallback :: cases.map Prod.snd).map fun edge => (edge.target, edge.arguments.map Prod.fst)
  | .recvPeek message flag => [(pc + 1, [message, flag])]
  | .recvWait _ timedOut resume =>
    (pc + 1, []) :: (timedOut, []) :: (resume.target, resume.arguments.map Prod.fst) ::
      handlerSuccessors handlers
  | .recvWaitForever resume =>
    (pc + 1, []) :: (resume.target, resume.arguments.map Prod.fst) :: handlerSuccessors handlers
  | .nifStart _ _ _ _ writes _ => [(pc + 1, writes)]

private theorem execExtPrimitive_on_successor (runtime : Runtime World) (s : State World)
    (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World)) (failures : List (Nat × List Nat))
    (failed : ∀ process exc trace after, fail { s with process } exc = .next trace after →
      after.stack = s.stack → ∃ w, (after.frame.point.pc, w) ∈ failures ∧
        RegisterEffect s.frame.regs after.frame.regs w)
    (takes : execExtPrimitive runtime s op args writes fail = .next emitted after)
    (stack : after.stack = s.stack) :
    ∃ w, (after.frame.point.pc, w) ∈ (s.frame.point.pc + 1, writes) :: failures ∧
      RegisterEffect s.frame.regs after.frame.regs w := by
  unfold execExtPrimitive at takes
  split at takes
  · cases takes
  · split at takes
    · cases takes
    · split at takes
      · cases takes
      · rename_i regs bound
        simp only [TracedStep.next.injEq] at takes
        obtain ⟨_, rfl⟩ := takes
        exact ⟨writes, by simp [State.advance, State.atPc, State.withRegs],
          RegisterEffect.bindResults bound⟩
    · obtain ⟨_, run⟩ := prepend_next takes
      obtain ⟨w, member, effect⟩ := failed _ _ _ _ run stack
      exact ⟨w, List.mem_cons_of_mem _ member, effect⟩

private theorem execWait_on_successor (runtime : Runtime World) (s : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge)
    (handlers : ∀ h ∈ s.frame.handlers, h.target ∈ handlerTargets)
    (takes : execWait runtime s value timedOut resume = .next emitted after)
    (stack : after.stack = s.stack) :
    ∃ w, ((after.frame.point.pc = s.frame.point.pc + 1 ∧ w = []) ∨
        (∃ target, timedOut = some target ∧ after.frame.point.pc = target ∧ w = []) ∨
        (after.frame.point.pc = resume.target ∧ w = resume.arguments.map Prod.fst) ∨
        ((after.frame.point.pc, w) ∈ handlerSuccessors handlerTargets)) ∧
      RegisterEffect s.frame.regs after.frame.regs w := by
  unfold execWait at takes
  split at takes
  · rename_i trace mid waited
    have nextPc : s.advance.frame.point.pc = s.frame.point.pc + 1 := rfl
    split at takes
    · simp only [TracedStep.next.injEq] at takes
      obtain ⟨_, rfl⟩ := takes
      obtain ⟨member, effect⟩ := waitTimeout_on_successor runtime s _ value handlers waited stack
      refine ⟨[], ?_, effect⟩
      simp only [List.mem_cons, Prod.mk.injEq, and_true, nextPc] at member
      rcases member with same | same | inHandlers
      · exact .inl ⟨same, rfl⟩
      · exact .inl ⟨same, rfl⟩
      · exact .inr (.inr (.inr inHandlers))
    · have valid : (timeoutValue runtime value).isSome := by
        rename_i absent
        cases h : timeoutValue runtime value <;> simp_all
      obtain ⟨-, sameRegs, pc⟩ := waitTimeout_frame valid waited
      have midPc : mid.frame.point.pc = s.frame.point.pc + 1 := by
        rcases pc with h | h <;> exact h
      split at takes
      · simp only [TracedStep.next.injEq] at takes
        obtain ⟨_, rfl⟩ := takes
        have regs : (mid.atPc (timedOut.getD mid.frame.point.pc)).frame.regs = s.frame.regs := sameRegs
        refine ⟨[], ?_, regs ▸ RegisterEffect.nil _⟩
        cases timedOut with
        | none => exact .inl ⟨midPc, rfl⟩
        | some target => exact .inr (.inl ⟨target, rfl, rfl, rfl⟩)
      · obtain ⟨_, run⟩ := prepend_next takes
        obtain ⟨target, effect⟩ := execEdge_effect runtime mid resume run
        refine ⟨resume.arguments.map Prod.fst, .inr (.inr (.inl ⟨target, rfl⟩)), ?_⟩
        rw [← sameRegs]
        exact effect
  · rename_i other _
    cases other <;> simp_all

/-- A local step of an extended row follows one of its listed exits. -/
theorem execExt_on_successor (runtime : Runtime World) (program : Program) (s : State World)
    (body : ExtBlock)
    (notPeek : ∀ message flag, body ≠ .recvPeek message flag)
    (handlers : ∀ h ∈ s.frame.handlers, h.target ∈ handlerTargets)
    (takes : execExt runtime program s body = .next emitted after)
    (stack : after.stack = s.stack) :
    ∃ writes, (after.frame.point.pc, writes) ∈ extSuccessors s.frame.point.pc handlerTargets body ∧
      RegisterEffect s.frame.regs after.frame.regs writes := by
  cases body with
  | primitive op args writes failure =>
    simp only [execExt] at takes
    refine execExtPrimitive_on_successor runtime s op args writes _ _ ?_ takes stack
    intro process exc trace after run sameStack
    cases failure with
    | some target =>
      obtain ⟨pc, regs⟩ := jump_effect _ _ _ run
      exact ⟨[], by simp [pc], regs ▸ RegisterEffect.nil _⟩
    | none =>
      obtain ⟨member, effect⟩ := raise_on_handler (state := { s with process }) exc handlers run sameStack
      exact ⟨[], member, effect⟩
  | caughtPrimitive op args writes handler =>
    simp only [execExt] at takes
    refine execExtPrimitive_on_successor runtime s op args writes _ _ ?_ takes stack
    intro process exc trace after run _
    simp only [exceptionEdge, TracedStep.next.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact ⟨[], by simp [State.atPc], RegisterEffect.nil _⟩
  | caughtCall call handler =>
    rcases caughtCall_local takes stack with ⟨pc, outside, inside⟩ | ⟨pc, regs⟩
    · exact ⟨call.callWrites, by simp [extSuccessors, pc], ⟨outside, inside⟩⟩
    · exact ⟨[], by simp [extSuccessors, pc], regs ▸ RegisterEffect.nil _⟩
  | landing kind writes =>
    simp only [execExt] at takes
    split at takes
    · split at takes
      · split at takes
        · rename_i regs bound
          simp only [TracedStep.next.injEq] at takes
          obtain ⟨_, rfl⟩ := takes
          exact ⟨writes, by simp [extSuccessors, State.advance, State.atPc],
            RegisterEffect.bindResults bound⟩
        · cases takes
      · cases takes
    · cases takes
  | select kind operand cases fallback =>
    simp only [execExt] at takes
    split at takes
    · cases takes
    · rename_i value _
      obtain ⟨pc, effect⟩ := execEdge_effect runtime s _ takes
      refine ⟨_, ?_, effect⟩
      simp only [extSuccessors, List.mem_map, List.mem_cons]
      refine ⟨selectDestination kind value cases fallback, ?_, by rw [pc]⟩
      rcases selectDestination_mem kind value cases fallback with same | member
      · exact .inl same
      · exact .inr (List.mem_map.mp member)
  | recvPeek message flag =>
    -- An empty mailbox leaves `message` undefined (the runtime's non-value), which no
    -- register effect states; the function graph covers only the other rows.
    exact (notPeek message flag rfl).elim
  | recvWait duration timedOut resume =>
    simp only [execExt] at takes
    split at takes
    · obtain ⟨w, member, effect⟩ := execWait_on_successor runtime s _ (some timedOut) resume handlers takes stack
      refine ⟨w, ?_, effect⟩
      simp only [extSuccessors, List.mem_cons]
      rcases member with ⟨pc, rfl⟩ | ⟨target, found, pc, rfl⟩ | ⟨pc, rfl⟩ | inHandlers
      · exact .inl (by rw [pc])
      · cases found
        exact .inr (.inl (by rw [pc]))
      · exact .inr (.inr (.inl (by rw [pc])))
      · exact .inr (.inr (.inr inHandlers))
    · cases takes
  | recvWaitForever resume =>
    simp only [execExt] at takes
    obtain ⟨w, member, effect⟩ := execWait_on_successor runtime s _ none resume handlers takes stack
    refine ⟨w, ?_, effect⟩
    simp only [extSuccessors, List.mem_cons]
    rcases member with ⟨pc, rfl⟩ | ⟨target, found, pc, rfl⟩ | ⟨pc, rfl⟩ | inHandlers
    · exact .inl (by rw [pc])
    · cases found
    · exact .inr (.inl (by rw [pc]))
    · exact .inr (.inr inHandlers)
  | nifStart modOp funOp arityOp args writes boxed =>
    simp only [execExt] at takes
    rcases execNifStart_next takes with ⟨-, regs, bound, rfl⟩ | ⟨empty, _, _, _, call⟩
    · exact ⟨writes, by simp [extSuccessors, State.advance, State.atPc, State.withRegs],
        RegisterEffect.bindResults bound⟩
    · rcases nifCall_shrinks call with shorter | ⟨-, fewer⟩
      · rw [stack] at shorter; exact absurd shorter (Nat.lt_irrefl _)
      · rw [empty] at fewer; exact absurd fewer (Nat.not_lt_zero _)

/-- The graph reads the actual FullSSA block at each PC. Handler targets
describe the allowed active catch and try entries for the activation. -/
def FunctionCfg.ofProgram (program : Program) (modAtom entry limit : Nat)
    (handlers : List Nat) : FunctionCfg where
  modAtom := modAtom
  entry := entry
  limit := limit
  successors := fun pc =>
    match (program.blocks modAtom)[pc]? with
    | none => []
    | some (.prim body) => primitiveSuccessors pc handlers body
    | some (.control term) => controlSuccessors pc handlers term
    | some (.ext body) => extSuccessors pc handlers body

/-- Resume the caller's original definition walk after the callee returns.
The continuation edge records the slots written by the actual return. -/
theorem FunctionRun.resumeAtCall {runtime : Runtime World} {program : Program}
    {modAtom entry limit : Nat} {handlers : List Nat}
    {before after callee : State World}
    (run : FunctionRun (FunctionCfg.ofProgram program modAtom entry limit handlers)
      runtime program process args callers before)
    (lookup : (program.blocks modAtom)[before.frame.point.pc]? = some (.control term))
    (continuation : (before.frame.point.pc + 1, saved.workerDsts.getD [saved.dst]) ∈
      controlSuccessors before.frame.point.pc handlers term)
    (stack : callee.stack = saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (returned : returnValues callee values = .next trace after) :
    FunctionRun (FunctionCfg.ofProgram program modAtom entry limit handlers)
      runtime program process args callers after := by
  have point := congrArg Point.pc (returnValues_register_effect _ _ stack returned).1
  rw [frame] at point
  change after.frame.point.pc = before.frame.point.pc + 1 at point
  exact run.take (.resumed stack frame returned) (by
    simpa only [FunctionCfg.edge, FunctionCfg.ofProgram, lookup, point] using continuation)

/-- An exception from a callee resumes the caller's saved definition walk
at its handler. The unwind changes handler state but writes no registers. -/
theorem FunctionRun.resumeAtHandler {runtime : Runtime World} {program : Program}
    {modAtom entry limit : Nat} {handlers : List Nat}
    {before after callee : State World} {saved : Continuation} {handler : Handler}
    (run : FunctionRun (FunctionCfg.ofProgram program modAtom entry limit handlers)
      runtime program process args callers before)
    (lookup : (program.blocks modAtom)[before.frame.point.pc]? = some (.control term))
    (handlerEdge : (handler.target, []) ∈ controlSuccessors before.frame.point.pc handlers term)
    (stack : callee.stack = discarded ++ saved :: before.stack)
    (frame : saved.frame = before.advance.frame)
    (currentEmpty : callee.frame.handlers = [])
    (empty : ∀ frame ∈ discarded, frame.frame.handlers = [])
    (plain : ∀ frame ∈ discarded, frame.callHandler = none) (plainSaved : saved.callHandler = none)
    (installed : saved.frame.handlers = handler :: remaining)
    (raised : callee.raise exc = .next trace after) :
    FunctionRun (FunctionCfg.ofProgram program modAtom entry limit handlers)
      runtime program process args callers after := by
  have point := (resume_exception_effect stack frame currentEmpty empty plain plainSaved installed raised).2.1
  exact run.take (.exception stack frame currentEmpty empty plain plainSaved installed raised) (by
    simpa only [FunctionCfg.edge, FunctionCfg.ofProgram, lookup, point] using handlerEdge)

theorem FunctionCfg.ofProgram_step (runtime : Runtime World) (program : Program)
    (modAtom entry limit : Nat) (handlerTargets : List Nat)
    (current : before.currentModule = modAtom)
    (notPeek : ∀ message flag,
      (program.blocks modAtom)[before.frame.point.pc]? ≠ some (.ext (.recvPeek message flag)))
    (handlers : ∀ h ∈ before.frame.handlers, h.target ∈ handlerTargets)
    (takes : ssaLocalStep runtime program before = .next trace after) :
    ∃ writes, (FunctionCfg.ofProgram program modAtom entry limit handlerTargets).edge
        before.frame.point.pc after.frame.point.pc writes ∧
      RegisterEffect before.frame.regs after.frame.regs writes := by
  obtain ⟨actual, scope, stack, _⟩ := scopedStep_next.mp takes
  cases block : (program.blocks before.currentModule)[before.frame.point.pc]? with
  | none => simp [FullSsa.step, block] at actual
  | some instruction =>
    have lookup : (program.blocks modAtom)[before.frame.point.pc]? = some instruction :=
      current ▸ block
    cases instruction with
    | prim body =>
      simp only [FullSsa.step, block, FullSsa.exec] at actual
      simpa only [FunctionCfg.edge, FunctionCfg.ofProgram, lookup] using
        execPrim_on_successor runtime before body handlers actual stack.symm
    | control term =>
      simp only [FullSsa.step, block, FullSsa.exec] at actual
      simp only [ssaLocalPoint, block, Option.any_some] at scope
      simpa only [FunctionCfg.edge, FunctionCfg.ofProgram, lookup] using
        execTerm_on_successor runtime program before term scope handlers actual stack.symm
    | ext body =>
      simp only [FullSsa.step, block, FullSsa.exec] at actual
      simpa only [FunctionCfg.edge, FunctionCfg.ofProgram, lookup] using
        execExt_on_successor runtime program before body
          (fun message flag same => notPeek message flag (same ▸ lookup)) handlers actual stack.symm

private def stackSuffixResult (before : List Continuation) : TracedStep (State World) → Prop
  | .next _ after => ∃ discarded, before = discarded ++ after.stack
  | _ => True

private theorem stackSuffix_prepend (before : List Continuation) (trace : Trace)
    (result : TracedStep (State World)) :
    stackSuffixResult before (result.prepend trace) ↔ stackSuffixResult before result := by
  cases result <;> rfl

private theorem stackSuffix_raise (state : State World) (exception : Exception) :
    stackSuffixResult state.stack (state.raise exception) := by
  cases takes : state.raise exception with
  | next trace after => exact unwind_stack_suffix state.process exception state.frame state.stack takes
  | stuck | done | blocked => trivial

private theorem stackSuffix_jump (runtime : Runtime World) (state : State World) (pc : Nat) :
    stackSuffixResult state.stack (jump runtime state pc) := by
  unfold jump
  split
  · rw [State.charge]
    cases Spec.charge runtime.sliceReds state.process.reds 1
    exact ⟨[], rfl⟩
  · exact ⟨[], rfl⟩

private theorem stackSuffix_prim (runtime : Runtime World) (state : State World) (body : PrimBlock) :
    stackSuffixResult state.stack (execPrim runtime state body) := by
  unfold execPrim
  cases inputs : body.args.mapM (Operand.read state.frame.regs) with
  | none => trivial
  | some args =>
    simp only
    cases evaluates : body.op.eval runtime state.currentModule state.process args with
    | malformed => simp only [stackSuffixResult]
    | values results process trace =>
      simp only
      cases bound : bindResults state.frame.regs body.replacements results with
      | none => simp only [stackSuffixResult]
      | some regs =>
        simp only
        exact ⟨[], rfl⟩
    | failed exception process trace =>
      simp only
      rw [stackSuffix_prepend]
      let next := { state with process }
      cases body.failBlock with
      | none => exact stackSuffix_raise next exception
      | some target => exact stackSuffix_jump runtime next target

private theorem stackSuffix_edge (runtime : Runtime World) (state : State World) (edge : Edge) :
    stackSuffixResult state.stack (execEdge runtime state edge) := by
  unfold execEdge
  split
  · trivial
  · exact stackSuffix_jump runtime _ _

private theorem stackSuffix_popHandler (state : State World) (slot : Nat) (kind : HandlerKind) :
    stackSuffixResult state.stack (match state.frame.handlers with
    | handler :: rest =>
      if handler.slot == slot && handler.kind == kind then
        .next [] { state.advance with frame := { state.advance.frame with handlers := rest } }
      else .stuck
    | [] => .stuck) := by
  cases state.frame.handlers with
  | nil => trivial
  | cons handler rest =>
    by_cases installed : (handler.slot == slot && handler.kind == kind) = true
    · simp only [ite_eq_left installed]
      exact ⟨[], rfl⟩
    · simp only [ite_eq_right installed, stackSuffixResult]

private theorem stackSuffix_wait (runtime : Runtime World) (state : State World) (pc : Nat)
    (timeout : FullVal) : stackSuffixResult state.stack (waitTimeout runtime state pc timeout) := by
  unfold waitTimeout
  cases decoded : timeoutValue runtime timeout with
  | none => exact stackSuffix_raise state _
  | some duration =>
    simp only
    by_cases pending : state.process.mailbox.peek.isSome
    · simp only [ite_eq_left pending]
      exact stackSuffix_jump runtime state pc
    · simp only [ite_eq_right pending]
      by_cases immediate : duration = some 0
      · simp only [ite_eq_left immediate]
        exact ⟨[], rfl⟩
      · simp only [ite_eq_right immediate]
        cases waited : runtime.wait state.process.world state.process.pid duration with
        | mk outcome world =>
          simp only [waited]
          cases outcome with
          | arrived messages =>
            rw [stackSuffix_prepend]
            exact stackSuffix_jump runtime _ pc
          | timedOut =>
            by_cases finite : duration.isSome
            · simp only [ite_eq_left finite]
              exact ⟨[], rfl⟩
            · simp only [ite_eq_right finite, stackSuffixResult]
          | blocked => trivial

private theorem stackSuffix_control (runtime : Runtime World) (program : Program) (state : State World)
    (term : Term) (localPoint : ssaLocalBlock (.control term) = true) :
    stackSuffixResult state.stack (execTerm runtime program state term) := by
  cases term <;> try contradiction
  case branch pc => exact stackSuffix_jump runtime state pc
  case condBr condition yes no =>
    simp only [execTerm]
    split
    · exact stackSuffix_edge runtime state _
    · trivial
  case installHandler => exact ⟨[], rfl⟩
  case removeTry slot => exact stackSuffix_popHandler state slot .tryHandler
  case landingPad slot =>
    change stackSuffixResult state.stack (tryCase state slot)
    unfold tryCase
    split
    · split
      · exact ⟨[], rfl⟩
      · trivial
    · trivial
  case raiseTryClause =>
    simp only [execTerm]
    split
    · exact stackSuffix_raise state _
    · trivial
  case finishCatch slot =>
    change stackSuffixResult state.stack (catchEnd runtime state slot)
    unfold catchEnd
    split
    · split
      · exact ⟨[], rfl⟩
      · trivial
    · exact stackSuffix_popHandler state slot .catchHandler
  case throwException =>
    simp only [execTerm]
    split
    · exact stackSuffix_raise state _
    · trivial
  case recvWait pc timeout =>
    simp only [execTerm]
    split
    · exact stackSuffix_wait runtime state pc _
    · trivial
  case recvWaitForever pc =>
    simp only [execTerm]
    exact stackSuffix_wait runtime state pc _
  case checkReductions cost =>
    simp only [execTerm, State.charge]
    cases Spec.charge runtime.sliceReds state.process.reds cost
    exact ⟨[], rfl⟩

private theorem stackSuffix_execWait (runtime : Runtime World) (state : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) :
    stackSuffixResult state.stack (execWait runtime state value timedOut resume) := by
  have waited := stackSuffix_wait runtime state state.advance.frame.point.pc value
  unfold execWait
  revert waited
  cases FullMachine.waitTimeout runtime state state.advance.frame.point.pc value with
  | next trace mid =>
    rintro ⟨discarded, remains⟩
    simp only
    split
    · exact ⟨discarded, remains⟩
    · split
      · exact ⟨discarded, remains⟩
      · rw [stackSuffix_prepend]
        have edge := stackSuffix_edge runtime mid resume
        revert edge
        cases execEdge runtime mid resume with
        | next _ final =>
          rintro ⟨more, rest⟩
          exact ⟨discarded ++ more, by rw [remains, rest, List.append_assoc]⟩
        | _ => intro; trivial
  | _ => intro waited; exact waited

private theorem stackSuffix_ext (runtime : Runtime World) (program : Program) (state : State World)
    (body : ExtBlock) (localPoint : ssaLocalBlock (.ext body) = true) :
    stackSuffixResult state.stack (execExt runtime program state body) := by
  have primitive (op : ExtPrim) (args : List Operand) (writes : List Nat)
      (fail : State World → Exception → TracedStep (State World))
      (failed : ∀ process exc, stackSuffixResult state.stack (fail { state with process } exc)) :
      stackSuffixResult state.stack (execExtPrimitive runtime state op args writes fail) := by
    unfold execExtPrimitive
    split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · exact ⟨[], rfl⟩
      · rw [stackSuffix_prepend]
        exact failed _ _
  cases body with
  | caughtCall => simp [ssaLocalBlock, Spec.FullSsa.Block.isLocal] at localPoint
  | nifStart => simp [ssaLocalBlock, Spec.FullSsa.Block.isLocal] at localPoint
  | primitive op args writes failure =>
    simp only [execExt]
    refine primitive op args writes _ fun process exc => ?_
    cases failure with
    | some target => exact stackSuffix_jump runtime _ target
    | none => exact stackSuffix_raise _ exc
  | caughtPrimitive op args writes handler =>
    simp only [execExt]
    exact primitive op args writes _ fun _ _ => ⟨[], rfl⟩
  | landing kind writes =>
    simp only [execExt]
    split
    · split
      · split
        · exact ⟨[], rfl⟩
        · trivial
      · trivial
    · trivial
  | select kind operand cases fallback =>
    simp only [execExt]
    split
    · trivial
    · exact stackSuffix_edge runtime state _
  | recvPeek message flag => exact ⟨[], rfl⟩
  | recvWait duration timedOut resume =>
    simp only [execExt]
    split
    · exact stackSuffix_execWait runtime state _ _ resume
    · trivial
  | recvWaitForever resume =>
    simp only [execExt]
    exact stackSuffix_execWait runtime state _ _ resume

/-- A step at a non-call, non-return instruction can keep its continuation
stack or discard frames during exception propagation. -/
theorem fullStep_local_stack_suffix (runtime : Runtime World) (program : Program)
    (state : State World) (localPoint : ssaLocalPoint program state = true)
    (takes : step runtime program state = .next trace after) :
    ∃ discarded, state.stack = discarded ++ after.stack := by
  cases found : (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => simp [ssaLocalPoint, found] at localPoint
  | some block =>
    have suffix : stackSuffixResult state.stack (step runtime program state) := by
      simp only [step, found]
      cases block with
      | prim body => exact stackSuffix_prim runtime state body
      | control term =>
        exact stackSuffix_control runtime program state term (by simpa [ssaLocalPoint, found] using localPoint)
      | ext body =>
        exact stackSuffix_ext runtime program state body (by simpa [ssaLocalPoint, found] using localPoint)
    rw [takes] at suffix
    exact suffix

/-- A code interval and the argument slots supplied on entry. Logical
lambda captures occupy additional argument slots after the call arguments. -/
structure FunctionRegion where
  graph : FunctionCfg
  arity : Nat

def functionEntry (regions : List FunctionRegion) (modAtom pc arity : Nat) : Prop :=
  ∃ region ∈ regions, region.graph.modAtom = modAtom ∧ region.graph.entry = pc ∧
    region.arity = arity

def directCallee : Block → Option (Nat × Nat)
  | .control (.callDirect pc args _) | .control (.callWorker pc _ args _) |
    .control (.reenterLocal pc args) => some (pc, args.length)
  | _ => none

/-- Every way of starting a new activation enters a declared function.
Local calls target the beginning of a region in the current module.
Imported and closure calls resolve through the linked tables. -/
structure FunctionEntries (program : Program) (regions : List FunctionRegion) : Prop where
  exported : ∀ {m f arity pc}, program.exports m f arity = .function pc →
    functionEntry regions m pc arity
  closure : ∀ {m index entry}, program.funs m index = some entry →
    functionEntry regions m entry.pc (entry.signature.arity + entry.signature.captures)
  direct : ∀ {region m pc body target arity}, region ∈ regions → region.graph.modAtom = m →
    region.graph.contains pc → (program.blocks m)[pc]? = some body →
    directCallee body = some (target, arity) → functionEntry regions m target arity

/-- Starting an activation supplies the declared arguments and keeps the
caller stack. The resulting state starts the region's concrete dataflow walk. -/
def EnteredRegion (regions : List FunctionRegion) (runtime : Runtime World) (program : Program)
    (args : List FullVal) (state : State World) : Prop :=
  ∃ region ∈ regions, region.arity = args.length ∧ region.graph.entry = state.frame.point.pc ∧
    FunctionRun region.graph runtime program state.process args state.stack state

private theorem enteredRegion_atInitial {runtime : Runtime World} {program : Program}
    {point : Point} {process : Process World} {state : State World}
    (declared : functionEntry regions point.modAtom point.pc args.length)
    (initial : state = { State.initial point process args with stack := callers }) :
    EnteredRegion regions runtime program args state := by
  obtain ⟨region, member, sameModule, samePc, arity⟩ := declared
  cases point with
  | mk modAtom pc =>
    change region.graph.modAtom = modAtom at sameModule
    change region.graph.entry = pc at samePc
    subst modAtom
    subst pc
    subst state
    exact ⟨region, member, arity, rfl, .entry⟩

private theorem enteredRegion_of_enterCall {runtime : Runtime World} {program : Program}
    {point : Point}
    (declared : functionEntry regions point.modAtom point.pc args.length)
    (takes : enterCall before point args mode = .next trace after) :
    EnteredRegion regions runtime program args after := by
  simp only [enterCall, TracedStep.next.injEq] at takes
  obtain ⟨_, rfl⟩ := takes
  exact enteredRegion_atInitial declared rfl

theorem FunctionEntries.callDirect {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (region : FunctionRegion)
    (member : region ∈ regions) (moduleId : region.graph.modAtom = modAtom)
    (inside : region.graph.contains pc)
    (block : (program.blocks modAtom)[pc]? = some (.control (.callDirect target args mode))) :
    functionEntry regions modAtom target args.length :=
  entries.direct member moduleId inside block rfl

/-- Callee entry registers have only their argument definitions, including
when the callee is entered without pushing a continuation. -/
theorem enterCall_entryDefinitions (before : State World) (point : Point) (args : List FullVal)
    (mode : CallMode) (takes : enterCall before point args mode = .next trace after) :
    after.frame.point = point ∧ after.frame.handlers = [] ∧
      (ReachingDefs.entry args.length).Sound after.frame.regs := by
  simp only [enterCall, TracedStep.next.injEq] at takes
  obtain ⟨_, rfl⟩ := takes
  exact ⟨rfl, rfl, ReachingDefs.entry_sound point before.process args⟩

private theorem callLocal_enterCall (runtime : Runtime World) (before : State World)
    (pc : Nat) (args : List FullVal) (mode : CallMode)
    (takes : callLocal runtime before pc args mode = .next trace after) :
    enterCall (before.charge runtime 1).2 ⟨before.currentModule, pc⟩ args mode = .next [] after := by
  simp only [callLocal, enterCall, TracedStep.prepend, TracedStep.next.injEq] at takes
  exact congrArg (TracedStep.next []) takes.2

/-- A recognized direct call to a function starts a fresh dataflow walk
with the region's declared arity, even in tail position. -/
theorem FunctionEntries.callLocal_region {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (runtime : Runtime World) (before : State World)
    (region : FunctionRegion) (member : region ∈ regions)
    (inside : region.graph.contains before.frame.point.pc)
    (moduleId : region.graph.modAtom = before.currentModule)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? = some body)
    (direct : directCallee body = some (pc, args.length))
    (takes : callLocal runtime before pc args mode = .next trace after) :
    EnteredRegion regions runtime program args after := by
  have declared : functionEntry regions before.currentModule pc args.length :=
    entries.direct member moduleId inside lookup direct
  exact enteredRegion_of_enterCall declared (callLocal_enterCall runtime before pc args mode takes)

private theorem operands_read_length (regs : RegFile) (operands : List Operand)
    (reads : operands.mapM (Operand.read regs) = some values) :
    operands.length = values.length := by
  induction operands generalizing values with
  | nil => simpa using congrArg (Option.map List.length) reads
  | cons operand rest ih =>
    cases head : operand.read regs with
    | none => simp [List.mapM_cons, head] at reads
    | some value =>
      cases tail : rest.mapM (Operand.read regs) with
      | none => simp [List.mapM_cons, head, tail] at reads
      | some arguments =>
        simp [List.mapM_cons, head, tail] at reads
        subst values
        simp [ih tail]

theorem FunctionEntries.callWorker_region {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (runtime : Runtime World) (before : State World)
    (region : FunctionRegion) (member : region ∈ regions)
    (inside : region.graph.contains before.frame.point.pc)
    (moduleId : region.graph.modAtom = before.currentModule)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.callWorker pc reps operands mode)))
    (reads : operands.mapM (Operand.read before.frame.regs) = some values)
    (accepts : CallRep.acceptsAll reps values = true)
    (takes : execTerm runtime program before (.callWorker pc reps operands mode) = .next trace after) :
    EnteredRegion regions runtime program values after := by
  simp only [execTerm, reads, accepts, ite_true] at takes
  exact entries.callLocal_region runtime before region member inside moduleId lookup
    (by simp [directCallee, operands_read_length _ _ reads]) takes

theorem FunctionEntries.reenterLocal_region {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (runtime : Runtime World) (before : State World)
    (region : FunctionRegion) (member : region ∈ regions)
    (inside : region.graph.contains before.frame.point.pc)
    (moduleId : region.graph.modAtom = before.currentModule)
    (lookup : (program.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.reenterLocal pc operands)))
    (reads : operands.mapM (Operand.read before.frame.regs) = some values)
    (takes : execTerm runtime program before (.reenterLocal pc operands) = .next trace after) :
    EnteredRegion regions runtime program values after := by
  have declared : functionEntry regions before.currentModule pc values.length :=
    entries.direct member moduleId inside lookup (by simp [directCallee, operands_read_length _ _ reads])
  simp only [execTerm, reads, TracedStep.next.injEq] at takes
  obtain ⟨_, rfl⟩ := takes
  exact enteredRegion_atInitial declared rfl

/-- Loading an exported entry (`invokeResolved`, after any `erlang:apply` unwrapping) starts its region with exactly the arity
used to resolve the export. Builtin returns follow a different transition. -/
theorem FunctionEntries.invokeResolved_region {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (runtime : Runtime World) (before : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (resolved : program.exports modAtom funAtom args.length = .function pc)
    (takes : invokeResolved runtime program.exports before modAtom funAtom args mode = .next trace after) :
    EnteredRegion regions runtime program args after := by
  have entered : enterCall before ⟨modAtom, pc⟩ args mode = .next trace after := by
    simpa only [invokeResolved, resolved] using takes
  exact enteredRegion_of_enterCall (entries.exported resolved) entered

/-- Resolving a local closure by logical index adds its captures after
the ordinary arguments, including when the callee runs in another module. -/
theorem FunctionEntries.callClosure_region {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (runtime : Runtime World) (before : State World)
    (modAtom index arity : Nat) (args captures : List FullVal) (mode : CallMode)
    (resolved : program.funs modAtom index = some entry) (count : args.length = arity)
    (signature : entry.signature = ⟨arity, captures.length⟩)
    (takes : callFun runtime program.exports program.funs before
      (.fn (.local modAtom index arity) captures) args mode = .next trace after) :
    EnteredRegion regions runtime program (args ++ captures) after := by
  have entered : enterCall (before.charge runtime 1).2 ⟨modAtom, entry.pc⟩ (args ++ captures) mode =
      .next [] after := by
    simp only [callFun, count, ne_eq, not_true_eq_false, ite_false, resolved, signature,
      ite_true, enterCall, TracedStep.prepend, TracedStep.next.injEq] at takes
    exact congrArg (TracedStep.next []) takes.2
  apply enteredRegion_of_enterCall _ entered
  simpa only [signature, List.length_append, count] using entries.closure resolved

theorem FunctionEntries.exportedCall_region {program : Program} {regions : List FunctionRegion}
    (entries : FunctionEntries program regions) (runtime : Runtime World) (process : Process World)
    (call : ExportedCall) (found : call.entry program = some point) :
    EnteredRegion regions runtime program call.args (State.initial point process call.args) := by
  by_cases boxed : call.args.all (CallRep.accepts .term)
  · cases resolved : program.exports call.modAtom call.funAtom call.args.length with
    | function pc =>
      simp only [ExportedCall.entry, boxed, ite_true, resolved, Option.some.injEq] at found
      subst point
      exact enteredRegion_atInitial (entries.exported resolved) rfl
    | builtin | undefined => simp [ExportedCall.entry, boxed, resolved] at found
  · simp [ExportedCall.entry, boxed] at found

end BeamcProofs.Opt.FullPassSound
