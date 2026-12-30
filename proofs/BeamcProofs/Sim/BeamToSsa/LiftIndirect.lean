import BeamcProofs.Sim.BeamToSsa.LiftFunction
import BeamcProofs.Sim.BeamToSsa.LiftBranchTrace

namespace BeamcProofs.Sim.BeamToSsa.LiftIndirect

open Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- The common value-producing paths for closure creation and the ordinary
return of RAW_RAISE when its class is invalid. -/
inductive WriteResult : Spec.Prim → List FullVal → FullVal → Prop
  | closure (target : FunRef) (captures : List FullVal) :
      WriteResult (.makeFun target) captures (.fn target captures)
  | badClass (classValue reason stacktrace : FullVal)
      (invalid : ∀ cls, classValue ≠ .atom (Beam.classAtom cls)) :
      WriteResult .rawRaise [classValue, reason, stacktrace] (.atom atomBadarg)

theorem WriteResult.eval {op : Spec.Prim} {args : List FullVal} {result : FullVal}
    (write : WriteResult op args result) (runtime : Runtime World) (module : Nat) (process : Process World) :
    op.eval runtime module process args = .values [result] process [] := by
  cases write with
  | closure => rfl
  | badClass cls reason stacktrace invalid =>
    cases cls <;> try rfl
    case atom id =>
      change (match (if id = Beam.classAtom .error then some ExcClass.error
          else if id = Beam.classAtom .exit then some .exit
          else if id = Beam.classAtom .throw then some .throw else none) with
        | some cls => PrimOutcome.failed ⟨cls, reason, (unpackStacktrace stacktrace).2⟩ process []
        | none => PrimOutcome.values [.atom atomBadarg] process []) = _
      have excluded (cls : ExcClass) : id ≠ Beam.classAtom cls :=
        fun h => invalid cls (congrArg FullVal.atom h)
      rw [ite_eq_right (excluded .error), ite_eq_right (excluded .exit), ite_eq_right (excluded .throw)]

/-- The source and linked SSA read the same operands and write one result.
The prelude materializes operands, and an untaken exception edge can
remain attached to the target instruction. -/
structure WriteSite (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (program : LiftSsaExt.Program) (s t : State World)
    (sourceDst : Nat) (value : FullVal) (finish : Frame) : Prop where
  runs : ∃ (ready : State World) (setup : Trace) (targetDst : Nat)
      (op : Spec.Prim) (src : List FullBeam.Src) (operands : List FullSsa.Operand)
      (inputs : List FullVal) (body : LiftSsaExt.Block),
    LiftBranchTrace.Prefix runtime program t ready setup ∧
    source.fetch s.frame.point = some (.reference (.exec op src [sourceDst])) ∧
    program.fetch ready.frame.point = some body ∧
    (LiftSsaExt.PrimitiveBlock (.reference op) operands [targetDst] none body ∨
      ∃ edge, body = .caughtPrimitive (.reference op) operands [targetDst] edge) ∧
    src.mapM (FullBeam.Src.read s.frame.regs) = some inputs ∧
    operands.mapM (FullSsa.Operand.read ready.frame.regs) = some inputs ∧
    WriteResult op inputs value ∧
    finish = (ready.advance.withRegs (ready.frame.regs.write targetDst value)).frame

theorem WriteSite.step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {sourceDst : Nat}
    {value : FullVal} {finish : Frame}
    (site : WriteSite runtime source program s t sourceDst value finish) :
    LiftGuard.sourceStep runtime source s = .next [] (s.advance.withRegs (s.frame.regs.write sourceDst value)) ∧
    ∃ raw after, LiftBranchTrace.Prefix runtime program t after raw ∧ after.frame = finish ∧
      EmissionSpan (LiftSsaExt.step runtime program) t raw after := by
  obtain ⟨ready, setup, dst, op, src, operands, inputs, body, prelude, beam, ssa, kind,
    readSource, readTarget, write, frame⟩ := site.runs
  refine ⟨?_, setup, ready.advance.withRegs (ready.frame.regs.write dst value), ?_⟩
  · rw [LiftGuard.source_fetch_reference runtime source s beam]
    simp only [FullBeam.exec, readSource, write.eval runtime s.currentModule s.process]
    rfl
  · have evaluated : (LiftSsaExt.Primitive.reference op).eval runtime ready.currentModule ready.process inputs =
        .values [value] ready.process [] := write.eval _ _ _
    have one : LiftSsaExt.step runtime program ready =
        .next [] (ready.advance.withRegs (ready.frame.regs.write dst value)) := by
      rcases kind with ordinary | ⟨edge, rfl⟩
      · exact LiftSsaExt.primitive_success_step ssa ordinary readTarget evaluated rfl
      · exact LiftSsaExt.caught_primitive_success_step ssa readTarget evaluated rfl
    have result : LiftBranchTrace.Prefix runtime program ready
        (ready.advance.withRegs (ready.frame.regs.write dst value)) [] :=
      ⟨.next one (.refl _), rfl, rfl, by
        change ready.process = { ready.process with reds := ready.process.reds }
        cases ready.process
        rfl, rfl, rfl⟩
    refine ⟨by simpa only [List.append_nil] using prelude.append result, frame.symm, ?_⟩
    simpa only [List.append_nil] using
      EmissionSpan.before prelude.steps prelude.silent (.single one)

/-- The closure names of a module: every FunT entry whose label names a lifted function keeps its
FunT index (`FUNINDEX-TOP`: the source, the lifter's reference translation under `funIndexOf` and
the runtime all key closures by (module atom, FunT index)), so the canonical renaming is the
identity on them. -/
def closureNames (m : beamc_core.beam.BeamModule) (mc : ssa.program.ModCtx) :
    List (Nat × Nat) :=
  m.funs.val.filterMap fun row => do
    let id ← mc.label_func.val[row.label.val]?
    if id = BeamcCore.Lift.ssa.program.NONE then none else some (row.index.val, row.index.val)

theorem lookup_unique {names : List (Nat × Nat)} {index id : Nat}
    (unique : (names.map Prod.fst).Nodup) (known : (index, id) ∈ names) :
    names.lookup index = some id := by
  induction names with
  | nil => simp at known
  | cons head names ih =>
    obtain ⟨key, value⟩ := head
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp known with same | later
    · cases same
      simp
    · have distinct : key ≠ index := by
        intro equal
        exact unique.1 (equal ▸ List.mem_map.mpr ⟨(index, id), later, rfl⟩)
      simp [List.lookup, beq_eq_false_iff_ne.mpr distinct.symm, ih unique.2 later]

/-- An installed FunT entry (its label names a lifted function) keeps its FunT index. -/
theorem closure_name {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx}
    {row : beamc_core.beam.FunEntry} {id : U32}
    (member : row ∈ m.funs.val) (resolved : mc.label_func.val[row.label.val]? = some id)
    (valid : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (unique : ((closureNames m mc).map Prod.fst).Nodup) :
    (closureNames m mc).lookup row.index.val = some row.index.val := by
  apply lookup_unique unique
  apply List.mem_filterMap.mpr
  exact ⟨row, member, by simp [resolved, valid]⟩

/-- The only source continuation elided by closure tail-call folding is a
return of X0, optionally preceded by the decoded deallocation fallthrough. -/
def forwardingReturn (source : LiftGuard.SourceProgram) (point : Point) : Bool :=
  match source.fetch point with
  | some (.reference (.ret (.reg 0))) => true
  | some (.reference (.jump pc)) =>
    pc == point.pc + 1 &&
      match source.fetch { point with pc } with
      | some (.reference (.ret (.reg 0))) => true
      | _ => false
  | _ => false

/-- The forwarding continuation can only jump forward and return the
incoming value. It preserves the surrounding stack and process. -/
theorem forwarding_return_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {value : FullVal}
    (forwards : forwardingReturn source s.frame.point = true) (read : s.frame.regs 0 = some value) :
    ∃ ready, ProgramSimulation.Steps (LiftGuard.sourceStep runtime source) s [] ready ∧
      LiftGuard.sourceStep runtime source ready = returnValue s value := by
  unfold forwardingReturn at forwards
  split at forwards
  · rename_i fetched
    refine ⟨s, .refl _, ?_⟩
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, FullBeam.Src.read, read]
  · rename_i pc fetched
    have forward : pc = s.frame.point.pc + 1 := by
      have good := (Bool.and_eq_true_iff.mp forwards).1
      simpa using good
    subst pc
    let ready := s.atPc (s.frame.point.pc + 1)
    have ran : LiftGuard.sourceStep runtime source s = .next [] ready := by
      rw [LiftGuard.source_fetch_reference runtime source s fetched]
      simp [FullBeam.exec, jump, ready, show ¬ s.frame.point.pc + 1 ≤ s.frame.point.pc by omega]
    have exit := (Bool.and_eq_true_iff.mp forwards).2
    split at exit
    · rename_i atReturn
      refine ⟨ready, .next ran (.refl _), ?_⟩
      exact (LiftGuard.source_fetch_reference runtime source ready atReturn).trans (by
        simp only [FullBeam.exec, FullBeam.Src.read, ready, State.atPc, read, returnValue, returnValues])
    · contradiction
  · contradiction

/-- Use a tail call only at a selected compiled site with a demonstrably
forwarding source continuation. Ordinary mode under an active handler
preserves the source behavior for arbitrary source states. Compiled tail
closure sites require an empty handler stack. -/
def foldInstruction (source : LiftGuard.SourceProgram) (selected : Point → Bool)
    (point : Point) (ins : LiftGuard.SourceInstruction) : LiftGuard.SourceInstruction :=
  match ins with
  | .reference (.callFun fn args (.keep 0)) =>
    if selected point && forwardingReturn source { point with pc := point.pc + 1 }
      then .tailClosure fn args else ins
  | _ => ins

def foldClosureTails (selected : Point → Bool) (source : LiftGuard.SourceProgram) :
    LiftGuard.SourceProgram :=
  .extended source.tables fun m =>
    match source with
    | .reference p => (p.code m).mapIdx fun pc ins => foldInstruction source selected ⟨m, pc⟩ (.reference ins)
    | .extended _ code => (code m).mapIdx fun pc ins => foldInstruction source selected ⟨m, pc⟩ ins

theorem folded_fetch {source : LiftGuard.SourceProgram} {selected : Point → Bool}
    {atPoint : Point} {ins : LiftGuard.SourceInstruction}
    (fetched : source.fetch atPoint = some ins) :
    (foldClosureTails selected source).fetch atPoint =
      some (foldInstruction source selected atPoint ins) := by
  cases atPoint with
  | mk m pc =>
    cases source with
    | reference p =>
      obtain ⟨entry, atCode, rfl⟩ := Option.map_eq_some_iff.mp fetched
      simp [foldClosureTails, LiftGuard.SourceProgram.fetch, atCode]
    | extended tables code =>
      change (code m)[pc]? = _ at fetched
      simp [foldClosureTails, LiftGuard.SourceProgram.fetch, fetched]

theorem folded_closure_fetch {source : LiftGuard.SourceProgram} {selected : Point → Bool}
    {point : Point} {fn : FullBeam.Src} {args : List FullBeam.Src}
    (fetched : source.fetch point = some (.reference (.callFun fn args (.keep 0))))
    (enabled : selected point = true)
    (forwards : forwardingReturn source { point with pc := point.pc + 1 } = true) :
    (foldClosureTails selected source).fetch point = some (.tailClosure fn args) := by
  rw [folded_fetch fetched]
  simp [foldInstruction, enabled, forwards]

/-- The emitted MAKE_FUN3 primitive follows actual program linkage.
Free variables are read in the order of the emitted vector. -/
theorem make_fun_instruction {program : LiftSsaExt.Program} {core : ssa.SsaProgram}
    {f callee : ssa.SsaFunction} {base pc : Nat} {entry : List ssa.ValId}
    {dst : ssa.ValId} {id : ssa.FuncId} {free : alloc.vec.Vec ssa.ValId}
    {signature : FunSignature} {calleePc : Nat}
    (resolved : (CoreToFullSsa.programLink (funIndex := none) core).callee id = some (callee, pc))
    (signatureAt : (CoreToFullSsa.programLink (funIndex := none) core).funs callee.mod_atom.val id.val =
      some ⟨calleePc, signature⟩) (width : signature.captures = free.val.length) :
    program.lowerInstr (.ofProgram core) f base entry (.MakeFun dst id free) (CoreToFullSsa.programLink (funIndex := none) core) =
      some (.reference (.prim ⟨.makeFun (.local callee.mod_atom.val id.val signature.arity),
        free.val.map (CoreToFullSsa.operand entry), [CoreToFullSsa.slot entry dst], none⟩)) := by
  apply LiftSsaExt.Program.lower_reference
  · simp [CoreToFullSsa.instr, resolved, signatureAt, width]
    rfl
  · rfl

inductive Callee where
  | apply (module funName : FullVal)
  | closure (value : FullVal)

def Callee.call (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (values : List FullVal) (mode : CallMode) : Callee → TracedStep (State World)
  | .apply m f => FullMachine.apply runtime exports funs s m f values mode
  | .closure fn => callFun runtime exports funs s fn values mode

def Callee.events (callee : Callee) (values : List FullVal) : Trace :=
  match callee with
  | .apply (.atom m) (.atom f) => [.evApply m f values]
  | .closure (.fn target _) => [.evFunCall target values]
  | _ => []

/-- Inputs to the two reference call routines, tied to the fetched
instructions and paired argument values. The modes can differ on a fault. -/
inductive CallPair (source : LiftGuard.SourceProgram) (s t : State World) (values : List FullVal)
    (sourceMode targetMode : CallMode) : Callee → FullSsa.Term → Prop
  | applied {m f : FullVal} {modArg funArg : FullBeam.Src} {modOp funOp : FullSsa.Operand}
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} :
      source.fetch s.frame.point = some (.reference (.apply modArg funArg args sourceMode)) →
      modArg.read s.frame.regs = some m → funArg.read s.frame.regs = some f →
      modOp.read t.frame.regs = some m → funOp.read t.frame.regs = some f →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      CallPair source s t values sourceMode targetMode (.apply m f) (.callApply modOp funOp operands targetMode)
  | closure {fn : FullVal} {funArg : FullBeam.Src} {funOp : FullSsa.Operand}
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} :
      source.fetch s.frame.point = some (.reference (.callFun funArg args sourceMode)) →
      funArg.read s.frame.regs = some fn → funOp.read t.frame.regs = some fn →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      CallPair source s t values sourceMode targetMode (.closure fn) (.callClosure funOp operands targetMode)

  | foldedClosure {fn : FullVal} {funArg : FullBeam.Src} {funOp : FullSsa.Operand}
      {args : List FullBeam.Src} {operands : List FullSsa.Operand} :
      source.fetch s.frame.point = some (.tailClosure funArg args) → s.frame.handlers = [] →
      sourceMode = .tail →
      funArg.read s.frame.regs = some fn → funOp.read t.frame.regs = some fn →
      args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      operands.mapM (FullSsa.Operand.read t.frame.regs) = some values →
      CallPair source s t values sourceMode targetMode (.closure fn) (.callClosure funOp operands targetMode)

theorem CallPair.source_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t : State World} {values : List FullVal} {sourceMode targetMode : CallMode}
    {callee : Callee} {call : FullSsa.Term} (pair : CallPair source s t values sourceMode targetMode callee call) :
    LiftGuard.sourceStep runtime source s =
      callee.call runtime source.tables.exports source.tables.funs s values sourceMode := by
  cases pair with
  | applied fetched m f _ _ args _ =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, m, f, args, Callee.call]
  | closure fetched fn _ args _ =>
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, fn, args, Callee.call]

  | foldedClosure fetched clear mode fn _ args _ =>
    subst sourceMode
    rw [LiftGuard.source_fetch_tail_closure runtime source s fetched clear]
    simp only [FullBeam.exec, fn, args, Callee.call]

theorem CallPair.execute {source : LiftGuard.SourceProgram}
    {s t u : State World} {values : List FullVal} {sourceMode targetMode : CallMode}
    {callee : Callee} {call : FullSsa.Term} (pair : CallPair source s t values sourceMode targetMode callee call)
    (runtime : Runtime World) (tables : FullSsa.Program) (regs : u.frame.regs = t.frame.regs) :
    FullSsa.execTerm runtime tables u call =
      callee.call runtime tables.exports tables.funs u values targetMode := by
  cases pair with
  | applied _ _ _ m f _ args => simp only [FullSsa.execTerm, regs, m, f, args, Callee.call]
  | closure _ _ fn _ args | foldedClosure _ _ _ _ fn _ args =>
    simp only [FullSsa.execTerm, regs, fn, args, Callee.call]

theorem CallPair.target_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call))) :
    let raw := callee.call runtime program.tables.exports program.tables.funs t values targetMode
    LiftSsaExt.step runtime program t =
      match targetMode with
      | .tail => program.finishTailCall t (program.tailBuiltinReturns runtime t call) raw
      | _ => raw := by
  have run := pair.execute runtime program.tables (u := t) rfl
  rw [LiftSsaExt.step_of_fetch runtime program t fetched]
  cases pair <;> cases targetMode <;> simp only [LiftSsaExt.exec, FullSsa.exec, run]

/-- An indirect call that has resolved an exported MFA. This is shared
by compiled entries and synchronous BIFs. -/
inductive ExportTarget (values : List FullVal) : Callee → Nat → Nat → Prop
  | apply (m f : Nat) : ExportTarget values (.apply (.atom m) (.atom f)) m f
  | closure (m f : Nat) (captures : List FullVal) :
      ExportTarget values (.closure (.fn (.exported m f values.length) captures)) m f

theorem ExportTarget.execute {callee : Callee} {values : List FullVal} {m f : Nat}
    (target : ExportTarget values callee m f) (runtime : Runtime World)
    (exports : Exports) (funs : FunEntries) (s : State World) (mode : CallMode) :
    callee.call runtime exports funs s values mode =
      (((invokeExport runtime exports funs (s.charge runtime 1).2 m f values mode).prepend
        (callee.events values)).prepend (s.charge runtime 1).1) := by
  cases target <;> simp [Callee.call, Callee.events, FullMachine.apply, callFun]

theorem CallPair.export_site {source : LiftGuard.SourceProgram} {s t : State World}
    {values : List FullVal} {sourceMode targetMode : CallMode} {m f : Nat}
    {callee : Callee} {call : FullSsa.Term}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (target : ExportTarget values callee m f) :
    LiftSsaExt.ExportCallSite t.frame.regs m f values targetMode call (callee.events values) := by
  cases target
  · cases pair
    exact .applied _ _ _ (by assumption) (by assumption) (by assumption)
  · cases pair <;> exact .closure _ _ _ (by assumption) (by assumption)

inductive Outcome where
  | enter (point : Point) (args : List FullVal)
  | fault (exc : Exception)
  /-- `erlang:apply/2,3` unwrapped first (`unwrapApply`, `APPLY-VIA-CALLFUN`): the reductions and
  events of the unwrapped levels, then the unwrapped call's own outcome. -/
  | unwrapped (cost : Nat) (evs : Trace) (inner : Outcome)
  /-- An unwrapped call of a builtin `M:F(Args)` (the `invokeBif` request). -/
  | builtin (modAtom funAtom : Nat) (args : List FullVal)

/-- The step an outcome takes from the charged state. -/
def Outcome.exec (runtime : Runtime World) (s : State World) (mode : CallMode) :
    Outcome → TracedStep (State World)
  | .enter point args => enterCall s point args mode
  | .fault exc => s.raise exc
  | .unwrapped cost evs inner =>
    TracedStep.prepend (s.charge runtime cost).1 <| TracedStep.prepend evs <|
      inner.exec runtime (s.charge runtime cost).2 mode
  | .builtin m f args =>
    let (outcome, process, trace) := runtime.callBif s.process s.currentModule m f args
    let next := { s with process }
    TracedStep.prepend trace <| match outcome with
    | .returned val => returnCall next mode val
    | .raised exc => next.raise exc

@[simp] theorem Outcome.exec_enter (runtime : Runtime World) (s : State World) (mode : CallMode)
    (point : Point) (args : List FullVal) :
    (Outcome.enter point args).exec runtime s mode = enterCall s point args mode := rfl

@[simp] theorem Outcome.exec_fault (runtime : Runtime World) (s : State World) (mode : CallMode)
    (exc : Exception) : (Outcome.fault exc).exec runtime s mode = s.raise exc := rfl

/-- What `erlang:apply/2,3` resolves to after `unwrapApply`: the unwrapped call's export (a
function, a builtin, or undefined), a local fun (entered or a bad arity), or a raise, behind the
unwrapped levels' reductions `cost` and events `evs`. The same on both sides of a lift: it reads
only the runtime and the call's atoms and values. -/
inductive Unwraps (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (m f : Nat)
    (values : List FullVal) : Nat → Trace → Outcome → Prop
  | function {m' f' pc cost : Nat} {xs : List FullVal} {evs : Trace} :
      unwrapApply runtime m f values = .call m' f' xs evs cost → exports m' f' xs.length = .function pc →
      Unwraps runtime exports funs m f values cost evs (.enter ⟨m', pc⟩ xs)
  | builtin {m' f' cost : Nat} {xs : List FullVal} {evs : Trace} :
      unwrapApply runtime m f values = .call m' f' xs evs cost → exports m' f' xs.length = .builtin →
      Unwraps runtime exports funs m f values cost evs (.builtin m' f' xs)
  | undefined {m' f' cost : Nat} {xs : List FullVal} {evs : Trace} :
      unwrapApply runtime m f values = .call m' f' xs evs cost → exports m' f' xs.length = .undefined →
      Unwraps runtime exports funs m f values cost evs (.fault ⟨.error, .atom atomUndef, .nil⟩)
  | localEntry {funVal : FullVal} {m' index arity cost : Nat} {captures xs : List FullVal} {evs : Trace}
      {entry : LocalFunEntry} :
      unwrapApply runtime m f values = .localFun funVal m' index arity captures xs evs cost →
      xs.length = arity → funs m' index = some entry → entry.signature = ⟨arity, captures.length⟩ →
      Unwraps runtime exports funs m f values cost evs (.enter ⟨m', entry.pc⟩ (xs ++ captures))
  | localBadArity {funVal : FullVal} {m' index arity cost : Nat} {captures xs : List FullVal}
      {evs : Trace} :
      unwrapApply runtime m f values = .localFun funVal m' index arity captures xs evs cost →
      xs.length ≠ arity →
      Unwraps runtime exports funs m f values cost evs
        (.fault ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, xs.foldr FullVal.cons .nil]], .nil⟩)
  | raise {exc : Exception} {cost : Nat} {evs : Trace} :
      unwrapApply runtime m f values = .raise exc evs cost →
      Unwraps runtime exports funs m f values cost evs (.fault exc)
  /-- `apply(Fun, As)` of a local fun the image has no entry of its signature for
  (SAFEFROM-ORACLE-STUCK C4). -/
  | localUnresolved {funVal : FullVal} {m' index arity cost : Nat} {captures xs : List FullVal}
      {evs : Trace} :
      unwrapApply runtime m f values = .localFun funVal m' index arity captures xs evs cost →
      xs.length = arity → (∀ pc, funs m' index ≠ some ⟨pc, ⟨arity, captures.length⟩⟩) →
      Unwraps runtime exports funs m f values cost evs (.fault (unresolvedLocalExc runtime funVal m' xs captures))

/-- **`invokeExport` of `erlang:apply/2,3`** runs its unwrapped outcome behind the unwrapped
levels' charge and events. -/
theorem Unwraps.invokeExport {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {m f cost : Nat} {values : List FullVal} {evs : Trace} {inner : Outcome}
    (isApply : runtime.isApply m f values.length = true)
    (unwraps : Unwraps runtime exports funs m f values cost evs inner) (s : State World) (mode : CallMode) :
    FullMachine.invokeExport runtime exports funs s m f values mode =
      (Outcome.unwrapped cost evs inner).exec runtime s mode := by
  cases unwraps with
  | function unwrapped resolved | builtin unwrapped resolved | undefined unwrapped resolved =>
    simp only [FullMachine.invokeExport, isApply, ↓reduceIte, unwrapped, Outcome.exec]
    simp only [invokeResolved, resolved]
    try rfl
  | localEntry unwrapped arity resolved signature =>
    simp only [FullMachine.invokeExport, isApply, ↓reduceIte, unwrapped, Outcome.exec]
    simp only [enterLocalFun, arity, ne_eq, not_true_eq_false, ↓reduceIte, resolved, signature]
  | localBadArity unwrapped arity =>
    simp only [FullMachine.invokeExport, isApply, ↓reduceIte, unwrapped, Outcome.exec]
    simp only [enterLocalFun, arity, ne_eq, not_false_eq_true, ↓reduceIte]
  | raise unwrapped =>
    simp only [FullMachine.invokeExport, isApply, ↓reduceIte, unwrapped, Outcome.exec]
  | @localUnresolved funVal m' index arity' cost' captures xs evs' unwrapped arity missing =>
    simp only [FullMachine.invokeExport, isApply, ↓reduceIte, unwrapped, Outcome.exec]
    simp only [enterLocalFun, arity, ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · rename_i entry found
      have differ : entry.signature ≠ ⟨arity', captures.length⟩ := by
        intro same
        apply missing entry.pc
        rw [found]
        cases entry
        simp only at same
        rw [same]
      simp only [differ, ↓reduceIte]
    · rfl

/-- **Every `erlang:apply/2,3` unwraps**: `invokeExport` of an apply key has an `Unwraps`
outcome (an unresolved local fun raises, SAFEFROM-ORACLE-STUCK C4). -/
theorem Unwraps.cases (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (m f : Nat) (values : List FullVal) :
    ∃ cost evs inner, Unwraps runtime exports funs m f values cost evs inner := by
  cases unwrapped : unwrapApply runtime m f values with
  | call m' f' xs evs cost =>
    cases found : exports m' f' xs.length with
    | function pc => exact ⟨_, _, _, .function unwrapped found⟩
    | builtin => exact ⟨_, _, _, .builtin unwrapped found⟩
    | undefined => exact ⟨_, _, _, .undefined unwrapped found⟩
  | localFun funVal m' index arity captures xs evs cost =>
    by_cases arity' : xs.length = arity
    · by_cases resolved : ∃ pc, funs m' index = some ⟨pc, ⟨arity, captures.length⟩⟩
      · obtain ⟨pc, entryAt⟩ := resolved
        exact ⟨_, _, _, .localEntry unwrapped arity' entryAt rfl⟩
      · exact ⟨_, _, _, .localUnresolved unwrapped arity' fun pc found => resolved ⟨pc, found⟩⟩
    · exact ⟨_, _, _, .localBadArity unwrapped arity'⟩
  | raise exc evs cost => exact ⟨_, _, _, .raise unwrapped⟩

/-- Resolved code and immediate call faults. Signature checks retain the
original explicit-argument and captured-environment lengths. -/
inductive Resolution (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (values : List FullVal) :
    Callee → Outcome → Prop
  | applyEntry {m f pc : Nat} : runtime.isApply m f values.length = false → exports m f values.length = .function pc →
      Resolution runtime exports funs values (.apply (.atom m) (.atom f)) (.enter ⟨m, pc⟩ values)
  | localEntry {m index pc : Nat} {captures : List FullVal} :
      funs m index = some ⟨pc, ⟨values.length, captures.length⟩⟩ →
      Resolution runtime exports funs values (.closure (.fn (.local m index values.length) captures))
        (.enter ⟨m, pc⟩ (values ++ captures))
  | exportEntry {m f pc : Nat} {captures : List FullVal} : runtime.isApply m f values.length = false →
      exports m f values.length = .function pc →
      Resolution runtime exports funs values (.closure (.fn (.exported m f values.length) captures))
        (.enter ⟨m, pc⟩ values)
  | undefinedApply {m f : Nat} : runtime.isApply m f values.length = false → exports m f values.length = .undefined →
      Resolution runtime exports funs values (.apply (.atom m) (.atom f))
        (.fault ⟨.error, .atom atomUndef, .nil⟩)
  | undefinedClosure {m f : Nat} {captures : List FullVal} : runtime.isApply m f values.length = false → exports m f values.length = .undefined →
      Resolution runtime exports funs values (.closure (.fn (.exported m f values.length) captures))
        (.fault ⟨.error, .atom atomUndef, .nil⟩)
  | badApply {m f : FullVal} : (∀ a b, (m, f) ≠ (.atom a, .atom b)) →
      Resolution runtime exports funs values (.apply m f) (.fault badarg)
  | badFun {fn : FullVal} : (∀ target env, fn ≠ .fn target env) →
      Resolution runtime exports funs values (.closure fn) (.fault ⟨.error, .tuple [.atom atomBadfun, fn], .nil⟩)
  | badArity {target : FunRef} {captures : List FullVal} :
      (match target with
        | .local _ _ arity | .exported _ _ arity => values.length ≠ arity
        | .legacy _ => False) →
      Resolution runtime exports funs values (.closure (.fn target captures))
        (.fault ⟨.error, .tuple [.atom atomBadarity, .tuple [.fn target captures, values.foldr FullVal.cons .nil]], .nil⟩)
  /-- A local fun the image has no entry of its signature for (SAFEFROM-ORACLE-STUCK C4). -/
  | unresolvedLocal {m index : Nat} {captures : List FullVal} :
      (∀ pc, funs m index ≠ some ⟨pc, ⟨values.length, captures.length⟩⟩) →
      Resolution runtime exports funs values (.closure (.fn (.local m index values.length) captures))
        (.fault (unresolvedLocalExc runtime (.fn (.local m index values.length) captures) m values captures))
  /-- A legacy fun (SAFEFROM-ORACLE-STUCK C4). -/
  | legacyFun {old : Nat} {captures : List FullVal} :
      Resolution runtime exports funs values (.closure (.fn (.legacy old) captures))
        (.fault (legacyFunExc (.fn (.legacy old) captures)))
  /-- `apply(erlang, apply, Args)` (`APPLY-VIA-CALLFUN`): unwrapped first. -/
  | appliedUnwrap {m f cost : Nat} {evs : Trace} {inner : Outcome} :
      runtime.isApply m f values.length = true → Unwraps runtime exports funs m f values cost evs inner →
      Resolution runtime exports funs values (.apply (.atom m) (.atom f)) (.unwrapped cost evs inner)
  /-- A call of the exported fun `fun erlang:apply/2,3` (`APPLY-VIA-CALLFUN`): unwrapped first. -/
  | closureUnwrap {m f cost : Nat} {captures : List FullVal} {evs : Trace} {inner : Outcome} :
      runtime.isApply m f values.length = true → Unwraps runtime exports funs m f values cost evs inner →
      Resolution runtime exports funs values (.closure (.fn (.exported m f values.length) captures))
        (.unwrapped cost evs inner)

theorem Resolution.execute {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {callee : Callee} {values : List FullVal} {outcome : Outcome}
    (resolves : Resolution runtime exports funs values callee outcome) (s : State World) (mode : CallMode) :
    callee.call runtime exports funs s values mode =
      let charged := s.charge runtime 1
      ((outcome.exec runtime charged.2 mode).prepend (callee.events values)).prepend charged.1 := by
  have nil_prepend (step : TracedStep (State World)) : step.prepend [] = step := by cases step <;> rfl
  cases resolves with
  | applyEntry notApply resolved | exportEntry notApply resolved | undefinedApply notApply resolved
    | undefinedClosure notApply resolved =>
    simp [Callee.call, Callee.events, FullMachine.apply, callFun,
      invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved]
  | localEntry resolved => simp [Callee.call, Callee.events, callFun, resolved]
  | badApply invalid =>
    rename_i m f
    simp only [Callee.call, FullMachine.apply]
    cases m <;> simp [Callee.events, nil_prepend]
    cases f <;> simp [nil_prepend]
    exact (invalid _ _ rfl).elim
  | badFun invalid =>
    rename_i fn
    cases fn <;> simp [Callee.call, callFun, Callee.events, nil_prepend]
    exact (invalid _ _ rfl).elim
  | badArity mismatch =>
    rename_i target captures
    cases target <;> simp_all [Callee.call, Callee.events, callFun]
  | appliedUnwrap isApply unwraps =>
    simp only [Callee.call, Callee.events, FullMachine.apply]
    rw [unwraps.invokeExport isApply]
  | closureUnwrap isApply unwraps =>
    simp only [Callee.call, Callee.events, callFun, ↓reduceIte]
    rw [unwraps.invokeExport isApply]
  | unresolvedLocal missing =>
    rename_i m index captures
    simp only [Callee.call, Callee.events, callFun, ne_eq, not_true_eq_false, ↓reduceIte]
    split
    · rename_i entry found
      have differ : entry.signature ≠ ⟨values.length, captures.length⟩ := by
        intro same
        apply missing entry.pc
        rw [found]
        cases entry
        simp only at same
        rw [same]
      simp [differ, Outcome.exec]
    · simp [Outcome.exec]
  | legacyFun => simp [Callee.call, Callee.events, callFun, Outcome.exec]


/-- **The `apply` callee's resolution is the key's `invokeExport`** (`APPLY-CALLEE-AGREE`): on the
atoms `m`, `f`, an `apply` resolution is exactly what `invokeExport` of `m:f(values)` does from any
state, so a `callExt m f` (which has no `evApply`) runs the same outcome. -/
theorem Resolution.invokeExport_apply {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {values : List FullVal} {m f : Nat} {outcome : Outcome}
    (resolves : Resolution runtime exports funs values (.apply (.atom m) (.atom f)) outcome)
    (s : State World) (mode : CallMode) :
    FullMachine.invokeExport runtime exports funs s m f values mode = outcome.exec runtime s mode := by
  cases resolves with
  | applyEntry notApply resolved | undefinedApply notApply resolved =>
    simp [invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, resolved]
  | badApply invalid => exact (invalid _ _ rfl).elim
  | appliedUnwrap isApply unwraps => exact unwraps.invokeExport isApply s mode

theorem prepend_twice (left right : Trace) (result : TracedStep (State World)) :
    (result.prepend right).prepend left = result.prepend (left ++ right) := by
  cases result <;> simp [TracedStep.prepend, List.append_assoc]

def Callee.faultTrace (runtime : Runtime World) (s : State World)
    (callee : Callee) (args : List FullVal) : Trace :=
  (s.charge runtime 1).1 ++ callee.events args

theorem CallPair.source_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t : State World} {values : List FullVal} {sourceMode targetMode : CallMode}
    {callee : Callee} {call : FullSsa.Term} {exc : Exception}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fault : Resolution runtime source.tables.exports source.tables.funs values callee (.fault exc)) :
    LiftGuard.sourceStep runtime source s =
      ((s.charge runtime 1).2.raise exc).prepend (callee.faultTrace runtime s values) := by
  rw [pair.source_step, fault.execute]
  exact prepend_twice _ _ _

theorem CallPair.tailBuiltinReturns_of_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term} {exc : Exception}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fault : Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc)) :
    program.tailBuiltinReturns runtime t call = false := by
  revert pair
  cases fault <;> intro pair <;> cases pair <;> cases targetMode <;>
    simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns]
  all_goals (try (split <;> simp_all))

theorem CallPair.tailBuiltinReturns_of_unwrapped {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term} {cost : Nat} {evs : Trace}
    {inner : Outcome}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (unwrapped : Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs inner))
    (notBuiltin : ∀ m f args, inner ≠ .builtin m f args) :
    program.tailBuiltinReturns runtime t call = false := by
  revert pair
  cases unwrapped with
  | appliedUnwrap isApply unwraps | closureUnwrap isApply unwraps =>
    intro pair
    cases unwraps with
    | builtin => exact (notBuiltin _ _ _ rfl).elim
    | function unwrapped resolved | undefined unwrapped resolved =>
      cases pair <;> cases targetMode <;>
        simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns, LiftSsaExt.resolvedReturns]
    | localEntry unwrapped | localBadArity unwrapped | raise unwrapped | localUnresolved unwrapped =>
      cases pair <;> cases targetMode <;>
        simp_all [LiftSsaExt.Program.tailBuiltinReturns, LiftSsaExt.builtinReturns]

/-- **An unwrapped call runs as the reference call** on the target when it does not reach a builtin:
it does not return synchronously, so a tail call is left as it ran. -/
theorem CallPair.target_unwrapped {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term} {cost : Nat} {evs : Trace}
    {inner : Outcome}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (unwrapped : Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs inner))
    (notBuiltin : ∀ m f args, inner ≠ .builtin m f args) :
    LiftSsaExt.step runtime program t =
      callee.call runtime program.tables.exports program.tables.funs t values targetMode := by
  rw [pair.target_step fetched]
  cases targetMode <;> try rfl
  change program.finishTailCall t (program.tailBuiltinReturns runtime t call) _ = _
  rw [pair.tailBuiltinReturns_of_unwrapped unwrapped notBuiltin, LiftSsaExt.Program.finishTailCall_false]

theorem CallPair.target_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term} {exc : Exception}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (fault : Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc)) :
    LiftSsaExt.step runtime program t =
      ((t.charge runtime 1).2.raise exc).prepend (callee.faultTrace runtime t values) := by
  rw [pair.target_step fetched, fault.execute, prepend_twice]
  cases targetMode <;> try rfl
  change program.finishTailCall t (program.tailBuiltinReturns runtime t call)
    (((t.charge runtime 1).2.raise exc).prepend (callee.faultTrace runtime t values)) = _
  rw [pair.tailBuiltinReturns_of_fault fault, LiftSsaExt.Program.finishTailCall_false]

theorem CallPair.caught_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode : CallMode} {dst : Nat} {callee : Callee} {call : FullSsa.Term}
    {exc : Exception} {edge : LiftSsaExt.ExceptionTarget}
    (pair : CallPair source s t values sourceMode (.keep dst) callee call)
    (fetched : program.fetch t.frame.point = some (.caughtCall call edge))
    (clear : t.frame.handlers = [])
    (fault : Resolution runtime program.tables.exports program.tables.funs values callee (.fault exc)) :
    LiftSsaExt.step runtime program t =
      (LiftSsaExt.exceptionEdge runtime (t.charge runtime 1).2 edge.pc edge.handler exc).prepend
        (callee.faultTrace runtime t values) := by
  apply LiftSsaExt.caught_call_fault fetched clear
  intro u regs
  rw [pair.execute runtime program.tables regs, fault.execute, prepend_twice, Outcome.exec_fault]

/-- The source step of a call that both sides unwrap as `erlang:apply/2,3` into a raise. -/
theorem CallPair.source_unwrapped_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t : State World} {values : List FullVal} {sourceMode targetMode : CallMode}
    {callee : Callee} {call : FullSsa.Term} {exc : Exception} {cost : Nat} {evs : Trace}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fault : Resolution runtime source.tables.exports source.tables.funs values callee
      (.unwrapped cost evs (.fault exc))) :
    LiftGuard.sourceStep runtime source s =
      ((((s.charge runtime 1).2.charge runtime cost).2.raise exc).prepend
        ((s.charge runtime 1).1 ++ (callee.events values ++
          (((s.charge runtime 1).2.charge runtime cost).1 ++ evs)))) := by
  rw [pair.source_step, fault.execute]
  simp only [Outcome.exec, prepend_twice]

theorem CallPair.target_unwrapped_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term} {exc : Exception}
    {cost : Nat} {evs : Trace}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (fault : Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.fault exc))) :
    LiftSsaExt.step runtime program t =
      ((((t.charge runtime 1).2.charge runtime cost).2.raise exc).prepend
        ((t.charge runtime 1).1 ++ (callee.events values ++
          (((t.charge runtime 1).2.charge runtime cost).1 ++ evs)))) := by
  rw [pair.target_unwrapped fetched fault (fun _ _ _ h => nomatch h), fault.execute]
  simp only [Outcome.exec, prepend_twice]

theorem CallPair.caught_unwrapped_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode : CallMode} {dst : Nat} {callee : Callee} {call : FullSsa.Term}
    {exc : Exception} {edge : LiftSsaExt.ExceptionTarget} {cost : Nat} {evs : Trace}
    (pair : CallPair source s t values sourceMode (.keep dst) callee call)
    (fetched : program.fetch t.frame.point = some (.caughtCall call edge))
    (clear : t.frame.handlers = [])
    (fault : Resolution runtime program.tables.exports program.tables.funs values callee
      (.unwrapped cost evs (.fault exc))) :
    LiftSsaExt.step runtime program t =
      (LiftSsaExt.exceptionEdge runtime ((t.charge runtime 1).2.charge runtime cost).2 edge.pc
        edge.handler exc).prepend
        ((t.charge runtime 1).1 ++ (callee.events values ++
          (((t.charge runtime 1).2.charge runtime cost).1 ++ evs))) := by
  apply LiftSsaExt.caught_call_unwrapped_fault fetched clear
  intro u regs
  rw [pair.execute runtime program.tables regs, fault.execute]
  simp only [Outcome.exec, prepend_twice]

end BeamcProofs.Sim.BeamToSsa.LiftIndirect
