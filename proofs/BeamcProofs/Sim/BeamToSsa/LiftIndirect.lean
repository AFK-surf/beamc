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
    ∃ raw after, LiftBranchTrace.Prefix runtime program t after raw ∧ after.frame = finish := by
  obtain ⟨ready, setup, dst, op, src, operands, inputs, body, prelude, beam, ssa, kind,
    readSource, readTarget, write, frame⟩ := site.runs
  refine ⟨?_, setup, ready.advance.withRegs (ready.frame.regs.write dst value), ?_, frame.symm⟩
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
    simpa only [List.append_nil] using prelude.append result

/-- The lifter indexes closures by the canonical function ID of their entry
label. The independent source decoder initially uses the FunT index. -/
def closureNames (m : beamc_core.beam.BeamModule) (mc : ssa.program.ModCtx) :
    List (Nat × Nat) :=
  m.funs.val.filterMap fun row => do
    let id ← mc.label_func.val[row.label.val]?
    if id = BeamcCore.Lift.ssa.program.NONE then none else some (row.index.val, id.val)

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

/-- An installed FunT entry names the label-resolved function, even when
the original FunT index and the canonical ID are numerically different. -/
theorem closure_name {m : beamc_core.beam.BeamModule} {mc : ssa.program.ModCtx}
    {row : beamc_core.beam.FunEntry} {id : U32}
    (member : row ∈ m.funs.val) (resolved : mc.label_func.val[row.label.val]? = some id)
    (valid : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (unique : ((closureNames m mc).map Prod.fst).Nodup) :
    (closureNames m mc).lookup row.index.val = some id.val := by
  apply lookup_unique unique
  apply List.mem_filterMap.mpr
  exact ⟨row, member, by simp [resolved, valid]⟩

private def renameInstruction (names : List (Nat × Nat)) (modAtom : Nat) :
    FullBeam.Instr → LiftGuard.SourceInstruction
  | ins@(.exec (.makeFun (.local m index arity)) captures writes fail) =>
    if m = modAtom then
      match names.lookup index with
      | some id => .reference (.exec (.makeFun (.local m id arity)) captures writes fail)
      | none => .missingClosure
    else .reference ins
  | other => .reference other

/-- Project the source into the same closure-name namespace as the SSA
function table. Operand values and code offsets retain their old layout. -/
def canonicalSource (names : List (Nat × Nat)) (modAtom : Nat)
    (source : LiftGuard.SourceProgram) : LiftGuard.SourceProgram :=
  let original (id : Nat) :=
    names.findSome? fun (index, named) => if named = id then some index else none
  let tables : FullBeam.Program := { source.tables with
    funs := fun m id =>
      if m = modAtom then (original id).bind (source.tables.funs m) else source.tables.funs m id }
  .extended tables fun m =>
    match source with
    | .reference program => (program.code m).map (renameInstruction names modAtom)
    | .extended _ code =>
      (code m).map fun ins =>
        match ins with
        | .reference ordinary => renameInstruction names modAtom ordinary
        | other => other

theorem canonical_make_fun {source : LiftGuard.SourceProgram} {point : Point} {names : List (Nat × Nat)}
    {m index arity id : Nat} {args : List FullBeam.Src} {dst : Nat}
    (fetched : source.fetch point = some (.reference (.exec (.makeFun (.local m index arity)) args [dst])))
    (named : names.lookup index = some id) :
    (canonicalSource names m source).fetch point =
      some (.reference (.exec (.makeFun (.local m id arity)) args [dst])) := by
  cases source with
  | reference program =>
    obtain ⟨ins, atCode, eq⟩ := Option.map_eq_some_iff.mp fetched
    obtain rfl := LiftGuard.SourceInstruction.reference.inj eq
    simp [canonicalSource, LiftGuard.SourceProgram.fetch, renameInstruction, atCode, named]
  | extended tables code =>
    change (code point.modAtom)[point.pc]? = _ at fetched
    simp [canonicalSource, LiftGuard.SourceProgram.fetch, renameInstruction, fetched, named]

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
    (resolved : (CoreToFullSsa.programLink core).callee id = some (callee, pc))
    (signatureAt : (CoreToFullSsa.programLink core).funs callee.mod_atom.val id.val =
      some ⟨calleePc, signature⟩) (width : signature.captures = free.val.length) :
    program.lowerInstr core.atom_table.val f base entry (.MakeFun dst id free) (CoreToFullSsa.programLink core) =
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
  | .apply m f => FullMachine.apply runtime exports s m f values mode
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
      | .tail => program.finishTailCall t raw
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
      (((invokeExport runtime exports (s.charge runtime 1).2 m f values mode).prepend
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

/-- Resolved code and immediate call faults. Signature checks retain the
original explicit-argument and captured-environment lengths. -/
inductive Resolution (exports : Exports) (funs : FunEntries) (values : List FullVal) :
    Callee → Outcome → Prop
  | applyEntry {m f pc : Nat} : exports m f values.length = .function pc →
      Resolution exports funs values (.apply (.atom m) (.atom f)) (.enter ⟨m, pc⟩ values)
  | localEntry {m index pc : Nat} {captures : List FullVal} :
      funs m index = some ⟨pc, ⟨values.length, captures.length⟩⟩ →
      Resolution exports funs values (.closure (.fn (.local m index values.length) captures))
        (.enter ⟨m, pc⟩ (values ++ captures))
  | exportEntry {m f pc : Nat} {captures : List FullVal} :
      exports m f values.length = .function pc →
      Resolution exports funs values (.closure (.fn (.exported m f values.length) captures))
        (.enter ⟨m, pc⟩ values)
  | undefinedApply {m f : Nat} : exports m f values.length = .undefined →
      Resolution exports funs values (.apply (.atom m) (.atom f))
        (.fault ⟨.error, .atom atomUndef, .nil⟩)
  | undefinedClosure {m f : Nat} {captures : List FullVal} : exports m f values.length = .undefined →
      Resolution exports funs values (.closure (.fn (.exported m f values.length) captures))
        (.fault ⟨.error, .atom atomUndef, .nil⟩)
  | badApply {m f : FullVal} : (∀ a b, (m, f) ≠ (.atom a, .atom b)) →
      Resolution exports funs values (.apply m f) (.fault badarg)
  | badFun {fn : FullVal} : (∀ target env, fn ≠ .fn target env) →
      Resolution exports funs values (.closure fn) (.fault ⟨.error, .tuple [.atom atomBadfun, fn], .nil⟩)
  | badArity {target : FunRef} {captures : List FullVal} :
      (match target with
        | .local _ _ arity | .exported _ _ arity => values.length ≠ arity
        | .legacy _ => False) →
      Resolution exports funs values (.closure (.fn target captures))
        (.fault ⟨.error, .tuple [.atom atomBadarity, .tuple [.fn target captures, values.foldr FullVal.cons .nil]], .nil⟩)

theorem Resolution.execute {exports : Exports} {funs : FunEntries} {callee : Callee}
    {values : List FullVal} {outcome : Outcome}
    (resolves : Resolution exports funs values callee outcome)
    (runtime : Runtime World) (s : State World) (mode : CallMode) :
    callee.call runtime exports funs s values mode =
      let charged := s.charge runtime 1
      ((match outcome with
      | .enter point args => enterCall charged.2 point args mode
      | .fault exc => charged.2.raise exc).prepend (callee.events values)).prepend charged.1 := by
  have nil_prepend (step : TracedStep (State World)) : step.prepend [] = step := by cases step <;> rfl
  cases resolves with
  | applyEntry resolved | exportEntry resolved | undefinedApply resolved | undefinedClosure resolved =>
    simp [Callee.call, Callee.events, FullMachine.apply, callFun, invokeExport, resolved]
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
    (fault : Resolution source.tables.exports source.tables.funs values callee (.fault exc)) :
    LiftGuard.sourceStep runtime source s =
      ((s.charge runtime 1).2.raise exc).prepend (callee.faultTrace runtime s values) := by
  rw [pair.source_step, fault.execute]
  exact prepend_twice _ _ _

private theorem no_bif_return (runtime : Runtime World) (s : State World)
    (callee : Callee) (values : List FullVal) (caller : Option Nat) (m f : Nat) (args : List FullVal) (value : FullVal) :
    (callee.faultTrace runtime s values).getLast? ≠ some (.evBif caller m f args (.returned value)) := by
  intro last
  rcases List.mem_append.mp (List.mem_of_getLast? last) with charge | event
  · simp only [State.charge, Spec.charge] at charge
    split at charge <;> simp [yieldTrace] at charge
  · unfold Callee.events at event
    split at event <;> simp at event

theorem CallPair.target_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode targetMode : CallMode} {callee : Callee} {call : FullSsa.Term} {exc : Exception}
    (pair : CallPair source s t values sourceMode targetMode callee call)
    (fetched : program.fetch t.frame.point = some (.reference (.control call)))
    (fault : Resolution program.tables.exports program.tables.funs values callee (.fault exc)) :
    LiftSsaExt.step runtime program t =
      ((t.charge runtime 1).2.raise exc).prepend (callee.faultTrace runtime t values) := by
  rw [pair.target_step fetched, fault.execute, prepend_twice]
  cases targetMode <;> try rfl
  change program.finishTailCall t (((t.charge runtime 1).2.raise exc).prepend
    (callee.faultTrace runtime t values)) = _
  cases raised : (t.charge runtime 1).2.raise exc with
  | next events arrived =>
    have silent := LiftSsaExt.unwind_next_silent raised
    subst events
    simp only [TracedStep.prepend, List.append_nil]
    exact LiftSsaExt.Program.finishTailCall_of_no_bif_return _ _ _ _ (no_bif_return runtime t callee values)
  | done | blocked | stuck => rfl

theorem CallPair.caught_fault {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {s t : State World} {values : List FullVal}
    {sourceMode : CallMode} {dst : Nat} {callee : Callee} {call : FullSsa.Term}
    {exc : Exception} {edge : LiftSsaExt.ExceptionTarget}
    (pair : CallPair source s t values sourceMode (.keep dst) callee call)
    (fetched : program.fetch t.frame.point = some (.caughtCall call edge))
    (clear : t.frame.handlers = [])
    (fault : Resolution program.tables.exports program.tables.funs values callee (.fault exc)) :
    LiftSsaExt.step runtime program t =
      (LiftSsaExt.exceptionEdge runtime (t.charge runtime 1).2 edge.pc edge.handler exc).prepend
        (callee.faultTrace runtime t values) := by
  apply LiftSsaExt.caught_call_fault fetched clear
  intro u regs
  rw [pair.execute runtime program.tables regs, fault.execute, prepend_twice]

end BeamcProofs.Sim.BeamToSsa.LiftIndirect
