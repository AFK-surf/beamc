import BeamcProofs.Sim.BeamToSsa.LiftRenameMachine
import BeamcProofs.Sim.BeamToSsa.LiftReverse
import BeamcProofs.Sim.BeamToSsa.LiftInfiniteSteps

namespace BeamcProofs.Sim.BeamToSsa.LiftRename

open Spec FullMachine LiftGuard LiftSourceNames
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps Reachable)
open BeamcProofs.Opt.FullPassSound (ObservableTraceRefines observableTraces eraseInternalEvents)
open BeamcProofs.Spec.Mach (LTS)
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcCore.Lift.ssa.program (LiftPlan lift_prepare lift_program lift_planned lift_finish)

variable {World : Type} {worldMap : World → World}

/-- The production transformation leaves literal operands in place. A
literal that embeds a renamed identity needs a different code projection. -/
def LiteralFixed (rename : Rename) : FullBeam.Src → Prop
  | .reg _ => True
  | .lit v => value rename v = v

private theorem forall_cons {α : Type} {p : α → Prop} {a : α} {rest : List α} :
    List.Forall p (a :: rest) ↔ p a ∧ List.Forall p rest := by
  cases rest <;> simp

theorem read_renamed {rename : Rename} {src : FullBeam.Src} (fixed : LiteralFixed rename src)
    (registers : RegFile) :
    src.read (regs rename registers) = (src.read registers).map (value rename) := by
  cases src with
  | reg => rfl
  | lit => exact congrArg some fixed.symm

theorem read_args_renamed {rename : Rename} {src : List FullBeam.Src}
    (fixed : List.Forall (LiteralFixed rename) src) (registers : RegFile) :
    src.mapM (FullBeam.Src.read (regs rename registers)) =
      (src.mapM (FullBeam.Src.read registers)).map (values rename) := by
  induction src with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨head, tail⟩ := forall_cons.mp fixed
    simp only [List.mapM_cons, read_renamed head, ih tail]
    cases a.read registers <;> cases rest.mapM (FullBeam.Src.read registers) <;> rfl

def primOutcome (rename : Rename) (worldMap : World → World) : PrimOutcome World → PrimOutcome World
  | .values vals p ev => .values (values rename vals) (processWith rename worldMap p) (trace rename ev)
  | .failed exc p ev => .failed (exception rename exc) (processWith rename worldMap p) (trace rename ev)
  | .malformed => .malformed

/-- Selected primitives must commute with the value encoding. The
obligation concerns the actual call arguments and result, including its
runtime world update and events. BEAM term ordering can inspect a
closure's identity, so arbitrary ordering primitives need this check. -/
def PrimCompatible (rename : Rename) (runtime : Runtime World) (caller : Nat)
    (p : Process World) (args : List FullVal) (op mapped : Prim) (worldMap : World → World := id) : Prop :=
  mapped.eval runtime caller (processWith rename worldMap p) (values rename args) =
    primOutcome rename worldMap (op.eval runtime caller p args)

theorem PrimCompatible.make_fun {names : ModuleNames} (runtime : Runtime World)
    (caller : Nat) (p : Process World) (args : List FullVal) {m i id arity : Nat}
    (named : (names m).lookup i = some id) :
    PrimCompatible (forward names) runtime caller p args
      (.makeFun (.local m i arity)) (.makeFun (.local m id arity)) worldMap := by
  have mapped : funRef (forward names) (.local m i arity) = .local m id arity := by
    simp [funRef, forward, named]
  change PrimOutcome.values [.fn (.local m id arity) (values (forward names) args)]
    (processWith (forward names) worldMap p) [] = .values [.fn (funRef (forward names) (.local m i arity))
      (values (forward names) args)] (processWith (forward names) worldMap p) []
  rw [mapped]

theorem PrimCompatible.move (rename : Rename) (runtime : Runtime World)
    (caller : Nat) (p : Process World) (args : List FullVal) :
    PrimCompatible rename runtime caller p args .move .move worldMap := by
  cases args with
  | nil => rfl
  | cons first rest => cases rest <;> rfl

theorem PrimCompatible.make_tuple (rename : Rename) (runtime : Runtime World)
    (caller : Nat) (p : Process World) (args : List FullVal) :
    PrimCompatible rename runtime caller p args .makeTuple .makeTuple worldMap := rfl

theorem PrimCompatible.call_bif {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (p : Process World) (caller m f : Nat) (args : List FullVal) :
    PrimCompatible rename runtime caller p args (.callBif m f) (.callBif m f) worldMap := by
  have calls := call_bif_renamed compat p caller m f args
  let finish (reply : BifOutcome × Process World × Trace) : PrimOutcome World :=
    let (result, updated, emitted) := reply
    match result with
    | .returned v => .values [v] updated emitted
    | .raised exc => .failed exc updated emitted
  change finish (runtime.callBif (processWith rename worldMap p) caller m f (values rename args)) =
    primOutcome rename worldMap (finish (runtime.callBif p caller m f args))
  generalize runtime.callBif p caller m f args = reply at calls ⊢
  obtain ⟨result, updated, emitted⟩ := reply
  change runtime.callBif (processWith rename worldMap p) caller m f (values rename args) =
    (bifOutcome rename result, processWith rename worldMap updated, trace rename emitted) at calls
  rw [calls]
  cases result <;> rfl

theorem oversized_renamed (rename : Rename) (p : Process World) (args : List FullVal) :
    oversized (processWith rename worldMap p) (values rename args) = oversized p args := by
  unfold oversized
  rw [bitstring_size_args_renamed]
  rcases bitstringSizeArgs p args with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · rfl
  · cases first <;> first | rfl | simp [values, value]
  · cases first <;> rfl

theorem PrimCompatible.call_size_bif {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (p : Process World)
    (caller m f : Nat) (args : List FullVal) :
    PrimCompatible rename runtime caller p args (.callSizeBif m f) (.callSizeBif m f) worldMap := by
  unfold PrimCompatible
  rw [Prim.eval_callSizeBif, Prim.eval_callSizeBif, oversized_renamed]
  split
  · rfl
  · exact PrimCompatible.call_bif compat p caller m f args

theorem PrimCompatible.call_total_bif {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (p : Process World)
    (caller m f : Nat) (args : List FullVal) :
    PrimCompatible rename runtime caller p args (.callTotalBif m f) (.callTotalBif m f) worldMap := by
  have call := PrimCompatible.call_bif compat p caller m f args
  unfold PrimCompatible at call ⊢
  rw [Prim.eval_callTotalBif, Prim.eval_callTotalBif, call]
  cases (Prim.callBif m f).eval runtime caller p args <;> rfl

/-- Sending may expose the destination and message to the environment.
An allowed send preserves the world correspondence and translates its reply. -/
def SendCompatible (rename : Rename) (runtime : Runtime World)
    (WorldRelated : World → World → Prop := Eq) : Prop :=
  ∀ raw canonical, WorldRelated raw canonical → ∀ sender destination message,
    let left := runtime.send raw sender destination message
    let right := runtime.send canonical sender (value rename destination) (value rename message)
    right.1 = bifOutcome rename left.1 ∧ WorldRelated left.2 right.2

theorem PrimCompatible.send {rename : Rename} {runtime : Runtime World}
    (compat : SendCompatible rename runtime (fun raw canonical => worldMap raw = canonical))
    (p : Process World) (caller : Nat) (args : List FullVal) :
    PrimCompatible rename runtime caller p args .send .send worldMap := by
  cases args with
  | nil => rfl
  | cons destination rest =>
    cases rest with
    | nil => rfl
    | cons msg tail =>
      cases tail with
      | cons => rfl
      | nil =>
        let finish (u : Process World) (dest msg : FullVal) (reply : BifOutcome × World) : PrimOutcome World :=
          let (result, next) := reply
          match result with
          | .returned _ => .values [msg] { u with world := next } [.evSend u.pid dest msg]
          | .raised exc => .failed exc { u with world := next }
        change finish (processWith rename worldMap p) (value rename destination) (value rename msg)
            (runtime.send (worldMap p.world) p.pid (value rename destination) (value rename msg)) =
          primOutcome rename worldMap (finish p destination msg (runtime.send p.world p.pid destination msg))
        obtain ⟨result, update⟩ := compat p.world (worldMap p.world) rfl p.pid destination msg
        have sent : runtime.send (worldMap p.world) p.pid (value rename destination) (value rename msg) =
            let reply := runtime.send p.world p.pid destination msg
            (bifOutcome rename reply.1, worldMap reply.2) :=
          Prod.ext result update.symm
        rw [sent]
        generalize runtime.send p.world p.pid destination msg = reply
        obtain ⟨answer, world⟩ := reply
        cases answer <;> rfl

def referenceOperands : FullBeam.Instr → List FullBeam.Src
  | .exec _ args _ _ | .callLocal _ args _ | .callExt _ _ args _ => args
  | .ret arg | .tryCaseEnd arg | .waitTimeout _ arg => [arg]
  | .raise _ reason stacktrace => [reason, stacktrace]
  | .callFun fn args _ => fn :: args
  | .apply m f args _ => m :: f :: args
  | .nifStart _ _ args => args
  | _ => []

def sourceOperands : SourceInstruction → List FullBeam.Src
  | .reference ins => referenceOperands ins
  | .guard guard => [guard.subject]
  | .data op => op.args
  | .raise (.tagged _ operand) => [operand]
  | .select select => select.operand :: select.cases.map Prod.fst
  | .tailClosure fn args => fn :: args
  | _ => []

def siteOperation (names : ModuleNames) (runtime : Runtime World) (s : State World)
    (worldMap : World → World := id) :
    SourceInstruction → Prop
  | .reference (.exec op args _ _) =>
    ∃ canonical, canonicalPrimitive names op = some canonical ∧
      ∀ actual, args.mapM (FullBeam.Src.read s.frame.regs) = some actual →
        PrimCompatible (forward names) runtime s.currentModule s.process actual op canonical worldMap
  | .reference (.callFun fn _ _) | .tailClosure fn _ =>
    ∀ v, fn.read s.frame.regs = some v → CallableNamed names v ∧ ExportNotApply runtime v
  | .reference (.callExt m f args _) | .reference (.nifStart m f args) =>
    ∀ actual, args.mapM (FullBeam.Src.read s.frame.regs) = some actual → runtime.isApply m f actual.length = false
  | .reference (.apply mo fu args _) =>
    ∀ m f actual, mo.read s.frame.regs = some (.atom m) → fu.read s.frame.regs = some (.atom f) →
      args.mapM (FullBeam.Src.read s.frame.regs) = some actual → runtime.isApply m f actual.length = false
  | .select select =>
    ∀ v keys, select.operand.read s.frame.regs = some v → select.readCases s.frame.regs = some keys →
      ∀ key ∈ keys, LiftSsaExt.selectMatches select.kind v key.1 =
        LiftSsaExt.selectMatches select.kind (value (forward names) v) (value (forward names) key.1)
  | _ => True

structure SiteCondition (names : ModuleNames) (runtime : Runtime World) (s : State World)
    (ins : SourceInstruction) (worldMap : World → World := id) : Prop where
  literals : List.Forall (LiteralFixed (forward names)) (sourceOperands ins)
  operation : siteOperation names runtime s worldMap ins

/-- MAKE_FUN at the fetched instruction needs only its actual name lookup
and the literal check. Its evaluator compatibility is a theorem. -/
theorem SiteCondition.make_fun {names : ModuleNames} {runtime : Runtime World}
    {s : State World} {m i id arity : Nat} {args : List FullBeam.Src} {writes : List Nat}
    {fail : Option Nat} (named : (names m).lookup i = some id)
    (lits : List.Forall (LiteralFixed (forward names)) args) :
    SiteCondition names runtime s (.reference (.exec (.makeFun (.local m i arity)) args writes fail)) worldMap :=
  ⟨lits, ⟨.makeFun (.local m id arity), by simp [canonicalPrimitive, named],
    fun actual _ => PrimCompatible.make_fun runtime s.currentModule s.process actual named⟩⟩

/-- A register-only local closure call is admitted whenever the closure's
defining module has the actual FunT entry in its prepared name table. -/
theorem SiteCondition.call_named {names : ModuleNames} {runtime : Runtime World}
    {s : State World} {fn : Nat} {args : List FullBeam.Src} {mode : CallMode}
    {m i id arity : Nat} {captures : List FullVal}
    (read : s.frame.regs fn = some (.fn (.local m i arity) captures))
    (named : (names m).lookup i = some id)
    (lits : List.Forall (LiteralFixed (forward names)) args) :
    SiteCondition names runtime s (.reference (.callFun (.reg fn) args mode)) worldMap := by
  refine ⟨forall_cons.mpr ⟨trivial, lits⟩, ?_⟩
  intro v fetched
  change s.frame.regs fn = some v at fetched
  rw [read] at fetched
  cases fetched
  exact ⟨⟨id, named⟩, trivial⟩

def executeSource (runtime : Runtime World) (tables : FullBeam.Program) (s : State World) :
    SourceInstruction → TracedStep (State World)
  | .reference ins => FullBeam.exec runtime tables s ins
  | .guard guard => guard.step runtime s
  | .data op => op.step s
  | .select select => select.step runtime s
  | .raise op => op.step s
  | .missingClosure => .stuck
  | .tailClosure fn args => FullBeam.exec runtime tables s
      (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0))
  | .trim op => op.step s

theorem step_fetch (runtime : Runtime World) (source : SourceProgram) (s : State World) :
    sourceStep runtime source s =
      ((source.fetch s.frame.point).map (executeSource runtime source.tables s)).getD .stuck := by
  cases source with
  | reference p =>
    simp only [sourceStep, SourceProgram.tables, SourceProgram.fetch, FullBeam.step, State.currentModule]
    cases (p.code s.frame.point.modAtom)[s.frame.point.pc]? <;> rfl
  | extended p code =>
    simp only [sourceStep, SourceProgram.tables, SourceProgram.fetch, State.currentModule]
    cases fetched : (code s.frame.point.modAtom)[s.frame.point.pc]? with
    | none => rfl
    | some found => cases found <;> rfl

private theorem reference_primitive {names : ModuleNames} {runtime : Runtime World}
    {source : SourceProgram} {s : State World} {args : List FullBeam.Src} {writes : List Nat}
    {op mapped : Prim} {fail : Option Nat}
    (literals : List.Forall (LiteralFixed (forward names)) args)
    (evaluates : ∀ actual, args.mapM (FullBeam.Src.read s.frame.regs) = some actual →
      PrimCompatible (forward names) runtime s.currentModule s.process actual op mapped worldMap) :
    FullBeam.exec runtime (canonicalModules names source).tables (stateWith (forward names) worldMap s)
      (.exec mapped args writes fail) =
      outcomeWith (forward names) worldMap (FullBeam.exec runtime source.tables s (.exec op args writes fail)) := by
  let rename := forward names
  have reads := read_args_renamed literals s.frame.regs
  change args.mapM (FullBeam.Src.read (stateWith (forward names) worldMap s).frame.regs) = _ at reads
  simp only [FullBeam.exec, reads]
  cases input : args.mapM (FullBeam.Src.read s.frame.regs) with
  | none => rfl
  | some actual =>
    have stable := evaluates actual input
    change mapped.eval runtime _ _ _ = _ at stable
    rw [show (stateWith rename worldMap s).currentModule = s.currentModule from rfl]
    let finish (u : State World) (result : PrimOutcome World) : TracedStep (State World) :=
      match result with
      | .malformed => .stuck
      | .values result p tr =>
        match u.frame.regs.writeMany writes result with
        | none => .stuck
        | some written => .next tr { u.advance.withRegs written with process := p }
      | .failed exc p tr =>
        (match fail with
         | some target => jump runtime { u with process := p } target
         | none => ({ u with process := p } : State World).raise exc).prepend tr
    change finish (stateWith rename worldMap s) (mapped.eval runtime s.currentModule
      (processWith rename worldMap s.process) (values rename actual)) =
      outcomeWith rename worldMap (finish s (op.eval runtime s.currentModule s.process actual))
    rw [stable]
    cases op.eval runtime s.currentModule s.process actual with
    | malformed => rfl
    | values result p emitted =>
      change (match (regs rename s.frame.regs).writeMany writes (values rename result) with
        | none => TracedStep.stuck
        | some written =>
          .next (trace rename emitted) { (stateWith rename worldMap s).advance.withRegs written with process := processWith rename worldMap p }) = _
      rw [← regs_writeMany]
      simp only [finish]
      cases s.frame.regs.writeMany writes result <;> rfl
    | failed exc p emitted =>
      simp only [finish, primOutcome, prepend]
      cases fail with
      | none =>
        exact congrArg (TracedStep.prepend (trace rename emitted))
          (raise_renamed rename { s with process := p } exc)
      | some pc =>
        exact congrArg (TracedStep.prepend (trace rename emitted))
          (jump_renamed rename runtime { s with process := p } pc)

private theorem reference_closure {names : ModuleNames} {runtime : Runtime World}
    {source : SourceProgram} {s : State World} {fn : FullBeam.Src} {args : List FullBeam.Src} {mode : CallMode}
    (compatible : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (literals : List.Forall (LiteralFixed (forward names)) (fn :: args))
    (named : ∀ v, fn.read s.frame.regs = some v → CallableNamed names v ∧ ExportNotApply runtime v) :
    FullBeam.exec runtime (canonicalModules names source).tables (stateWith (forward names) worldMap s) (.callFun fn args mode) =
      outcomeWith (forward names) worldMap (FullBeam.exec runtime source.tables s (.callFun fn args mode)) := by
  obtain ⟨head, rest⟩ := forall_cons.mp literals
  have fnRead := read_renamed head s.frame.regs
  have argsRead := read_args_renamed rest s.frame.regs
  change fn.read (stateWith (forward names) worldMap s).frame.regs = _ at fnRead
  change args.mapM (FullBeam.Src.read (stateWith (forward names) worldMap s).frame.regs) = _ at argsRead
  simp only [FullBeam.exec, fnRead, argsRead]
  cases resolved : fn.read s.frame.regs <;> cases args.mapM (FullBeam.Src.read s.frame.regs)
  case some.some v args =>
    exact call_fun_renamed compatible source unique s v args mode (named v resolved).1 (named v resolved).2
  all_goals rfl

private theorem reference_step {names : ModuleNames} {runtime : Runtime World}
    {source : SourceProgram} {s : State World}
    (compatible : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    {ins : FullBeam.Instr} (site : SiteCondition names runtime s (.reference ins) worldMap) :
    executeSource runtime (canonicalModules names source).tables (stateWith (forward names) worldMap s)
      (canonicalInstruction names (.reference ins)) =
      outcomeWith (forward names) worldMap (executeSource runtime source.tables s (.reference ins)) := by
  let rename := forward names
  have readArg {src : FullBeam.Src} (lit : LiteralFixed rename src) :
      src.read (stateWith (forward names) worldMap s).frame.regs = (src.read s.frame.regs).map (value rename) :=
    read_renamed lit s.frame.regs
  have readArgs {src : List FullBeam.Src} (lit : List.Forall (LiteralFixed rename) src) :
      src.mapM (FullBeam.Src.read (stateWith (forward names) worldMap s).frame.regs) =
        (src.mapM (FullBeam.Src.read s.frame.regs)).map (values rename) :=
    read_args_renamed lit s.frame.regs
  cases ins with
  | exec op args writes fail =>
    obtain ⟨mapped, maps, evaluates⟩ := site.operation
    simp only [canonicalInstruction, maps, Option.map_some, Option.getD_some, executeSource]
    exact reference_primitive site.literals evaluates
  | jump pc => exact jump_renamed rename runtime s pc
  | tryEnter slot target => exact push_renamed rename s slot target .tryHandler
  | tryEnd slot => exact try_end_renamed rename s slot
  | tryCase slot => exact try_case_renamed rename s slot
  | catchEnter slot target => exact push_renamed rename s slot target .catchHandler
  | catchEnd slot => exact catch_end_renamed rename runtime s slot
  | tryCaseEnd arg =>
    have bound := readArg (forall_cons.mp site.literals).1
    simp only [canonicalInstruction, executeSource, FullBeam.exec, bound]
    cases arg.read s.frame.regs with
    | none => rfl
    | some v => exact raise_renamed rename s ⟨.error, .tuple [.atom runtime.tryClauseAtom, v], .nil⟩
  | raise cls reason stacktrace =>
    obtain ⟨a, b⟩ := forall_cons.mp site.literals
    have head := readArg a
    have tail := readArg (forall_cons.mp b).1
    simp only [canonicalInstruction, executeSource, FullBeam.exec, head, tail]
    cases reason.read s.frame.regs <;> cases stacktrace.read s.frame.regs
    case some.some v stk => exact raise_renamed rename s ⟨cls, v, stk⟩
    all_goals rfl
  | callLocal pc args mode =>
    have reads := readArgs (src := args) site.literals
    simp only [canonicalInstruction, executeSource, FullBeam.exec, reads]
    cases args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rfl
    | some actual => exact call_local_renamed rename runtime s pc actual mode
  | callExt m f args mode =>
    have reads := readArgs (src := args) site.literals
    simp only [canonicalInstruction, executeSource, FullBeam.exec, reads, canonical_exports]
    cases read : args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rfl
    | some actual =>
      exact call_ext_renamed compatible source.tables.exports _ _ s m f actual mode (site.operation actual read)
  | callFun fn args mode =>
    exact reference_closure compatible unique site.literals site.operation
  | apply module funName args mode =>
    obtain ⟨a, rest⟩ := forall_cons.mp site.literals
    obtain ⟨b, c⟩ := forall_cons.mp rest
    have modRead := readArg a
    have funRead := readArg b
    have argsRead := readArgs c
    simp only [canonicalInstruction, executeSource, FullBeam.exec, modRead, funRead, argsRead, canonical_exports]
    cases mr : module.read s.frame.regs <;> cases fr : funName.read s.frame.regs <;>
      cases ar : args.mapM (FullBeam.Src.read s.frame.regs)
    case some.some.some m f actual =>
      exact apply_renamed compatible source.tables.exports _ _ s m f actual mode
        (fun a b ea eb => site.operation a b actual (by rw [mr, ea]) (by rw [fr, eb]) ar)
    all_goals rfl
  | waitTimeout resume timeout =>
    have read := readArg (forall_cons.mp site.literals).1
    simp only [canonicalInstruction, executeSource, FullBeam.exec, read]
    cases timeout.read s.frame.regs with
    | none => rfl
    | some v => exact wait_renamed compatible s resume v
  | wait resume =>
    simp only [canonicalInstruction, executeSource, FullBeam.exec]
    exact wait_renamed compatible s resume (.atom runtime.infinityAtom)
  | nifStart m f args =>
    have reads := readArgs (src := args) site.literals
    have loaded : nifLoadedAt runtime (stateWith (forward names) worldMap s).process.world
        (.atom m) (.atom f) (.int args.length) =
        nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) := by
      simp only [stateWith, processWith, nifLoadedAt, compatible.nifLoaded_eq]
    have handlers : (stateWith (forward names) worldMap s).frame.handlers = s.frame.handlers := by
      simp [stateWith, frame]
    simp only [canonicalInstruction, executeSource, FullBeam.exec, reads, loaded, handlers, nifTarget]
    split
    · split
      · cases ar : args.mapM (FullBeam.Src.read s.frame.regs) with
        | none => rfl
        | some actual =>
          have := apply_renamed compatible nifExports nifFuns nifFuns s (.atom m) (.atom f) actual .tail
            (fun a b ea eb => by cases ea; cases eb; exact site.operation actual ar)
          simpa only [nifCall, value, Option.map] using this
      · rfl
    · simp only [outcomeWith, state_advance, trace, List.map_nil]
  | redsCheck cost =>
    simp only [canonicalInstruction, executeSource, FullBeam.exec, state_charge, outcomeWith, state_advance]
  | ret arg =>
    have read := readArg (forall_cons.mp site.literals).1
    simp only [canonicalInstruction, executeSource, FullBeam.exec, read]
    cases arg.read s.frame.regs with
    | none => rfl
    | some v => exact return_renamed rename s [v]

private theorem data_evaluate (rename : Rename) (op : SourceDataOp) (args : List FullVal) :
    op.eval (values rename args) = (op.eval args).map (values rename) := by
  cases op <;> cases args with
  | nil => rfl
  | cons head rest =>
    cases rest with
    | nil => first | rfl | (cases head <;> rfl)
    | cons second tail => cases tail <;> first | rfl | (cases head <;> rfl)

private theorem select_keys {rename : Rename} {registers : RegFile} {cases : List (FullBeam.Src × Nat)}
    (fixed : List.Forall (LiteralFixed rename) (cases.map Prod.fst)) :
    (cases.mapM fun ((key, pc) : FullBeam.Src × Nat) => (FullBeam.Src.read (regs rename registers) key).map (·, pc)) =
      (cases.mapM fun ((key, pc) : FullBeam.Src × Nat) => (FullBeam.Src.read registers key).map (·, pc)).map
        (List.map fun (v, pc) => (value rename v, pc)) := by
  induction cases with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, pc⟩ := head
    obtain ⟨literal, tail⟩ := forall_cons.mp fixed
    simp only [List.mapM_cons, read_renamed literal, ih tail]
    cases loaded : key.read registers <;>
      cases tailRead : rest.mapM (fun ((key, pc) : FullBeam.Src × Nat) => (FullBeam.Src.read registers key).map (·, pc)) <;> rfl

private theorem select_destination (rename : Rename) (kind : BeamcCore.Opt.ssa.SwitchKind)
    (v : FullVal) (keys : List (FullVal × Nat)) (fallback : Nat)
    (stable : ∀ key ∈ keys, LiftSsaExt.selectMatches kind v key.1 =
      LiftSsaExt.selectMatches kind (value rename v) (value rename key.1)) :
    LiftSsaExt.selectDestination kind (value rename v)
      (keys.map fun (key, pc) => (value rename key, pc)) fallback =
      LiftSsaExt.selectDestination kind v keys fallback := by
  induction keys with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, pc⟩ := head
    have same := stable _ List.mem_cons_self
    simp only [LiftSsaExt.selectDestination, List.map_cons, List.find?_cons, ← same]
    split
    · rfl
    · exact ih (fun item member => stable item (List.mem_cons_of_mem _ member))

theorem execute_renamed {names : ModuleNames} {runtime : Runtime World}
    {source : SourceProgram} {s : State World} {ins : SourceInstruction}
    (compatible : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (site : SiteCondition names runtime s ins worldMap) :
    executeSource runtime (canonicalModules names source).tables (stateWith (forward names) worldMap s)
      (canonicalInstruction names ins) =
      outcomeWith (forward names) worldMap (executeSource runtime source.tables s ins) := by
  let rename := forward names
  cases ins with
  | reference ins => exact reference_step compatible unique site
  | missingClosure => rfl
  | trim op =>
    have commute : ∀ r : RegFile, op.regs (regs (forward names) r) = regs (forward names) (op.regs r) := by
      intro r
      funext slot
      simp only [SourceTrim.regs, regs]
      split
      · split <;> rfl
      · rfl
    have shifted : ∀ f : Frame, op.shift (frame (forward names) f) = frame (forward names) (op.shift f) := by
      intro f
      obtain ⟨point, rs, handlers, caught⟩ := f
      cases caught with
      | none => simp only [SourceTrim.shift, frame, Option.map_none, commute]
      | some pair =>
        obtain ⟨handler, e⟩ := pair
        simp only [SourceTrim.shift, frame, Option.map_some, commute]
    show TracedStep.next [] { (stateWith (forward names) worldMap s).advance with
        frame := op.shift (stateWith (forward names) worldMap s).advance.frame } =
      outcomeWith (forward names) worldMap (.next [] { s.advance with frame := op.shift s.advance.frame })
    have advanced : (stateWith (forward names) worldMap s).advance.frame =
        frame (forward names) s.advance.frame := rfl
    rw [advanced, shifted]
    rfl
  | tailClosure fn args =>
    exact reference_closure compatible unique site.literals site.operation
  | guard guard =>
    have read := read_renamed (forall_cons.mp site.literals).1 s.frame.regs
    change guard.subject.read (stateWith (forward names) worldMap s).frame.regs = _ at read
    simp only [canonicalInstruction, executeSource, SourceGuard.step, read]
    cases guard.subject.read s.frame.regs with
    | none => rfl
    | some v =>
      have same : guard.guard.test (value (forward names) v) = guard.guard.test v := by
        cases guard.guard <;> cases v <;>
          simp [TypeGuard.test, TypeGuard.toTest, TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand, value]
      have sameDefined : guard.guard.defined (value (forward names) v) = guard.guard.defined v := by
        cases guard.guard <;> cases v <;>
          simp [TypeGuard.defined, TypeGuard.toTest, TypeTest.check, TypeTest.nonTermAnswer, FullVal.typeTestOperand, value]
      simp only [Option.map_some, same, sameDefined]
      split
      · split
        · rfl
        · exact jump_renamed rename runtime s guard.failure
      · rfl
  | raise op =>
    cases op with
    | atom tag => exact raise_renamed rename s ⟨.error, .atom tag, .nil⟩
    | tagged tag arg =>
      have read := read_renamed (forall_cons.mp site.literals).1 s.frame.regs
      change arg.read (stateWith (forward names) worldMap s).frame.regs = _ at read
      simp only [canonicalInstruction, executeSource, SourceRaise.step, SourceRaise.reason, read]
      cases arg.read s.frame.regs with
      | none => rfl
      | some v => exact raise_renamed rename s ⟨.error, .tuple [.atom tag, v], .nil⟩
  | select select =>
    obtain ⟨subject, keys⟩ := forall_cons.mp site.literals
    have read := read_renamed subject s.frame.regs
    have reads := select_keys (registers := s.frame.regs) keys
    change select.operand.read (stateWith (forward names) worldMap s).frame.regs = _ at read
    change select.readCases (stateWith (forward names) worldMap s).frame.regs =
      (select.readCases s.frame.regs).map (List.map fun (v, pc) => (value (forward names) v, pc)) at reads
    simp only [canonicalInstruction, executeSource, SourceSelect.step, read, reads]
    cases vRead : select.operand.read s.frame.regs <;> cases kRead : select.readCases s.frame.regs
    case some.some v candidates =>
      have same := select_destination (forward names) select.kind v candidates select.fallback (site.operation v candidates vRead kRead)
      simp only [Option.map_some, same]
      exact jump_renamed rename runtime s _
    all_goals rfl
  | data op =>
    have read := read_args_renamed (src := op.args) site.literals s.frame.regs
    change op.args.mapM (FullBeam.Src.read (stateWith (forward names) worldMap s).frame.regs) = _ at read
    simp only [canonicalInstruction, executeSource, SourceData.step, read]
    cases op.args.mapM (FullBeam.Src.read s.frame.regs) with
    | none => rfl
    | some args =>
      have evaluated := data_evaluate rename op.op args
      let finish (u : State World) (result : Option (List FullVal)) : TracedStep (State World) :=
        match result.bind (u.frame.regs.writeMany op.writes) with
        | some written => .next [] (u.advance.withRegs written)
        | none => .stuck
      change finish (stateWith rename worldMap s) (op.op.eval (values rename args)) =
        outcomeWith rename worldMap (finish s (op.op.eval args))
      rw [evaluated]
      cases op.op.eval args with
      | none => rfl
      | some results =>
        simp only [finish, Option.map_some, Option.bind]
        change (match (regs rename s.frame.regs).writeMany op.writes (values rename results) with
          | some written => TracedStep.next [] ((stateWith rename worldMap s).advance.withRegs written)
          | none => TracedStep.stuck) =
          outcomeWith rename worldMap (match s.frame.regs.writeMany op.writes results with
            | some written => TracedStep.next [] (s.advance.withRegs written)
            | none => TracedStep.stuck)
        rw [← regs_writeMany]
        cases s.frame.regs.writeMany op.writes results <;> rfl

theorem canonical_step {names : ModuleNames} {runtime : Runtime World} {source : SourceProgram}
    {s : State World} (compatible : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (site : ∀ ins, source.fetch s.frame.point = some ins → SiteCondition names runtime s ins worldMap) :
    sourceStep runtime (canonicalModules names source) (stateWith (forward names) worldMap s) =
      outcomeWith (forward names) worldMap (sourceStep runtime source s) := by
  rw [step_fetch, state_point, canonical_fetch, step_fetch runtime source]
  cases fetched : source.fetch s.frame.point with
  | none => rfl
  | some ins => exact execute_renamed compatible unique (site ins fetched)

/-- At a state in the partial bijection, the raw move determines the
canonical move. A registered successor is again in the same bijection. -/
theorem canonical_next_related {names : ModuleNames} {runtime : Runtime World} {source : SourceProgram}
    {s t next : State World} {emitted : Trace}
    (compatible : RuntimeCompatible (forward names) runtime)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (related : StatesRelated names s t)
    (site : ∀ ins, source.fetch s.frame.point = some ins → SiteCondition names runtime s ins)
    (stepped : sourceStep runtime source s = .next emitted next)
    (registered : StateNames names next) :
    ∃ t', sourceStep runtime (canonicalModules names source) t = .next (trace (forward names) emitted) t' ∧
      StatesRelated names next t' := by
  refine ⟨state (forward names) next, ?_, StatesRelated.of_registered unique registered⟩
  rw [← related.into, canonical_step (worldMap := id) compatible unique site, stepped]
  rfl

/-- The two observations are related by the forward encoding, including
their nested values and local closure identities. -/
def RenamedObservableRefines (names : ModuleNames) (canonical raw : Trace → Prop) : Prop :=
  ∀ events, observableTraces canonical events →
    ∃ original, observableTraces raw original ∧ trace (forward names) original = events

/-- Determinism and the actual fetch simulation preserve every finite
observation, in both directions and at the same fuel. -/
theorem canonical_run {names : ModuleNames} {runtime : Runtime World} {source : SourceProgram}
    {entry : State World} (compatible : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (covered : ∀ s, Reachable (sourceStep runtime source) entry s →
      ∀ ins, source.fetch s.frame.point = some ins → SiteCondition names runtime s ins worldMap)
    (fuel : Nat) (s : State World) (reached : Reachable (sourceStep runtime source) entry s) :
    (TracedStep.run (sourceStep runtime (canonicalModules names source)) fuel (stateWith (forward names) worldMap s)).1 =
      trace (forward names) (TracedStep.run (sourceStep runtime source) fuel s).1 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [TracedStep.run, canonical_step compatible unique (covered s reached), TracedStep.run]
    cases step : sourceStep runtime source s with
    | stuck | done | blocked => rfl
    | next emitted after =>
      have later : Reachable (sourceStep runtime source) entry after := by
        have tail : Steps (sourceStep runtime source) s emitted after := by
          simpa only [List.append_nil] using Steps.next step (.refl after)
        exact reached.extend tail
      simp only [outcomeWith, ih after later, trace, List.map_append]

theorem production_rename_traces {plan : LiftPlan} {link : Frontend.Linkage}
    {literals : Nat → List (Option FullVal)} {raw : SourceProgram} {names : ModuleNames}
    {runtime : Runtime World} {entry : State World}
    (projected : projectModules link plan literals = some (raw, names))
    (compatible : EncodingCompatible (forward names) runtime worldMap)
    (covered : ∀ s, Reachable (sourceStep runtime raw) entry s →
      ∀ ins, raw.fetch s.frame.point = some ins → SiteCondition names runtime s ins worldMap) :
    ∀ observed, observableTraces
      (fun events => ∃ fuel, (TracedStep.run
        (sourceStep runtime (canonicalModules names raw)) fuel (stateWith (forward names) worldMap entry)).1 = events) observed ↔
      ∃ original, observableTraces
        (fun events => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel entry).1 = events) original ∧
        trace (forward names) original = observed := by
  intro observed
  have runs := fun fuel => canonical_run compatible
    (fun m => (project_names_unambiguous projected m).2) covered fuel entry ⟨[], .refl _⟩
  constructor
  · rintro ⟨_, ⟨fuel, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨fuel, rfl⟩, rfl⟩, by rw [runs, trace_visible]⟩
  · rintro ⟨_, ⟨_, ⟨fuel, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨fuel, rfl⟩, by rw [runs, trace_visible]⟩

/-- Events free of local closure identities are invariant under every
renaming, so a namespace-relational refinement is strict on those traces. -/
def ClosureIdentityFree (emitted : Event) : Prop :=
  ∀ rename : Rename, event rename emitted = emitted

theorem closure_free_trace (rename : Rename) (events : Trace)
    (free : ∀ emitted ∈ events, ClosureIdentityFree emitted) : trace rename events = events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    simp only [trace, List.map_cons, free event List.mem_cons_self rename]
    exact congrArg (event :: ·) (ih (fun emitted member => free emitted (List.mem_cons_of_mem _ member)))

theorem RenamedObservableRefines.strict {names : ModuleNames} {canonical raw : Trace → Prop}
    (related : RenamedObservableRefines names canonical raw)
    (free : ∀ original, observableTraces raw original → ∀ emitted ∈ original, ClosureIdentityFree emitted) :
    ObservableTraceRefines canonical raw := by
  intro events inTarget
  obtain ⟨original, inSource, same⟩ := related events inTarget
  rw [closure_free_trace _ _ (free original inSource)] at same
  exact same ▸ inSource

/-- On a raw observation that contains no local closure identity, encoding
its events has no effect. Thus the finite trace bridge gives exact equality
when the observed interface uses only these events. -/
theorem exact_observations {names : ModuleNames} {canonical raw : Trace → Prop}
    (translate : ∀ events, observableTraces canonical events ↔
      ∃ original, observableTraces raw original ∧ trace (forward names) original = events)
    (free : ∀ original, observableTraces raw original → ∀ emitted ∈ original, ClosureIdentityFree emitted)
    (events : Trace) :
    observableTraces canonical events ↔ observableTraces raw events := by
  constructor
  · exact (RenamedObservableRefines.strict (fun events => (translate events).mp) free) events
  · intro observed
    exact (translate events).mpr ⟨events, observed, closure_free_trace _ _ (free events observed)⟩

/-- A nonidentity call from a named register operand gives a genuine
reachable target step. The argument and capture lists can contain further
closures. No global site condition is needed for this single step. -/
theorem named_closure_call {names : ModuleNames} {runtime : Runtime World}
    {source : SourceProgram} {s : State World} {reg m i id arity : Nat}
    {args : List FullBeam.Src} {actual captures : List FullVal} {entry : LocalFunEntry}
    {mode : CallMode}
    (runtimeLaw : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (atCall : source.fetch s.frame.point = some (.reference (.callFun (.reg reg) args mode)))
    (readFn : s.frame.regs reg = some (.fn (.local m i arity) captures))
    (readArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some actual)
    (fixed : List.Forall (LiteralFixed (forward names)) args)
    (lookup : (names m).lookup i = some id)
    (rawEntry : source.tables.funs m i = some entry)
    (arityOK : actual.length = arity) (signature : entry.signature = ⟨arity, captures.length⟩) :
    let after := enterCall (s.charge runtime 1).2 ⟨m, entry.pc⟩ (actual ++ captures) mode
    let original := (after.prepend [.evFunCall (.local m i arity) actual]).prepend (s.charge runtime 1).1
    sourceStep runtime source s = original ∧
      sourceStep runtime (canonicalModules names source) (stateWith (forward names) worldMap s) =
        outcomeWith (forward names) worldMap original := by
  intro after original
  have beam : sourceStep runtime source s = original := by
    rw [source_fetch_reference runtime source s atCall]
    simp [FullBeam.exec, FullBeam.Src.read, readFn, readArgs, callFun, arityOK,
      rawEntry, signature, after, original]
  refine ⟨beam, ?_⟩
  rw [canonical_step runtimeLaw unique ?_, beam]
  intro code fetched
  rw [atCall] at fetched
  cases fetched
  exact SiteCondition.call_named readFn lookup fixed

open LiftInfiniteSteps
open BeamcProofs.Opt.FullPassSound (InfiniteRun VisiblePrefix accumulated)

private theorem rename_accumulated (rename : Rename) (events : Nat → Trace) (n : Nat) :
    accumulated (fun i => trace rename (events i)) n = trace rename (accumulated events n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulated, ih, accumulated]; simp only [trace, List.map_append]

theorem visible_prefix_renamed (rename : Rename) (events : Nat → Trace) (visible : Trace) :
    VisiblePrefix (fun i => trace rename (events i)) visible ↔
      ∃ original, VisiblePrefix events original ∧ trace rename original = visible := by
  constructor
  · rintro ⟨n, suffix, seen⟩
    rw [rename_accumulated, trace_visible] at seen
    let raw := eraseInternalEvents (accumulated events n)
    refine ⟨raw.take visible.length, ⟨n, raw.drop visible.length, (List.take_append_drop _ _).symm⟩, ?_⟩
    change (raw.take visible.length).map (event rename) = visible
    rw [List.map_take]
    change (trace rename raw).take visible.length = visible
    rw [show trace rename raw = visible ++ suffix from seen]
    simp
  · rintro ⟨original, ⟨n, tail, seen⟩, rfl⟩
    refine ⟨n, trace rename tail, ?_⟩
    rw [rename_accumulated, trace_visible, seen]
    simp only [trace, List.map_append]

/-- Canonical execution does not hide a raw stop. An infinite canonical
run reconstructs an infinite raw run at the same instruction clock. -/
theorem canonical_infinite {names : ModuleNames} {runtime : Runtime World} {raw : SourceProgram}
    {entry : State World} {states : Nat → State World} {events : Nat → Trace}
    (compatible : EncodingCompatible (forward names) runtime worldMap)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (covered : ∀ s, Reachable (sourceStep runtime raw) entry s →
      ∀ ins, raw.fetch s.frame.point = some ins → SiteCondition names runtime s ins worldMap)
    (infinite : InfiniteRun (sourceStep runtime (canonicalModules names raw))
      (stateWith (forward names) worldMap entry) states events) :
    ∃ rawStates rawEvents, InfiniteRun (sourceStep runtime raw) entry rawStates rawEvents ∧
      ∀ visible, VisiblePrefix events visible ↔
        ∃ original, VisiblePrefix rawEvents original ∧ trace (forward names) original = visible := by
  let canonStep := sourceStep runtime (canonicalModules names raw)
  let ready (s : State World) :=
    Reachable (sourceStep runtime raw) entry s ∧ RunsForever canonStep (stateWith (forward names) worldMap s)
  have rawRun : RunsForever (sourceStep runtime raw) entry :=
    of_progress (ready := ready) ⟨⟨[], .refl _⟩, ⟨_, _, infinite⟩⟩ (by
      intro s ⟨reached, forever⟩
      obtain ⟨emitted, next, takes⟩ := forever.next
      have translated := canonical_step compatible unique (covered s reached)
      change canonStep _ = _ at translated
      rw [translated] at takes
      cases step : sourceStep runtime raw s with
      | stuck | done | blocked => rw [step] at takes; cases takes
      | next tr after =>
        refine ⟨tr, after, rfl, ?_, ?_⟩
        · apply reached.extend (trace := tr)
          simpa only [List.append_nil] using Steps.next step (.refl after)
        · apply forever.after
          rw [translated, step]
          rfl)
  obtain ⟨rawStates, rawEvents, initial, steps⟩ := rawRun
  have reached (i : Nat) : Reachable (sourceStep runtime raw) entry (rawStates i) := by
    induction i with
    | zero => exact initial.symm ▸ ⟨[], .refl _⟩
    | succ i ih =>
      apply ih.extend (trace := rawEvents i)
      simpa only [List.append_nil] using Steps.next (steps i) (.refl _)
  have lifted : InfiniteRun canonStep (stateWith (forward names) worldMap entry)
      (fun i => stateWith (forward names) worldMap (rawStates i)) (fun i => trace (forward names) (rawEvents i)) := by
    refine ⟨congrArg (stateWith (forward names) worldMap) initial, ?_⟩
    intro i
    change sourceStep runtime (canonicalModules names raw) _ = _
    rw [canonical_step compatible unique (covered (rawStates i) (reached i)), steps i]
    rfl
  have same := deterministic infinite lifted
  exact ⟨rawStates, rawEvents, ⟨initial, steps⟩, fun visible =>
    by simpa only [same] using visible_prefix_renamed (forward names) rawEvents visible⟩

/-- Link both production lifts to the originally decoded BEAM program.
Visible local closures are compared in the checked FunT/FuncId bijection. -/
theorem production_selected_native_refines_raw
    {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
    {reds : RedsBackend I.St} {costs} {target : LiftSsaExt.Program}
    {prog : BeamcCore.Lift.beam.BeamProgram} {plan : LiftPlan}
    {planned : alloc.vec.Vec ssa.SsaFunction} {locals : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode)}
    {seq parallel : ssa.SsaProgram} {external : Exports}
    [LiftMixed.ProgOf seq]
    {link : Frontend.Linkage} {literals : Nat → List (Option FullVal)} {raw : SourceProgram}
    {names : ModuleNames} {foldSites : Point → Bool}
    {layout : SsaToMach.FullTrace.Placement} {entry t : State World}
    (prepared : lift_prepare prog = ok (.Ok plan))
    (poolFits : plan.literals.val.length < 2 ^ 32)
    (sequential : lift_program prog = ok (.Ok seq))
    (finished : lift_finish plan planned locals = ok (.Ok parallel))
    (plannedLift : ∀ (i : Usize) f localLits,
      planned.val[i.val]? = some f → locals.val[i.val]? = some localLits →
        lift_planned plan i = ok (.Ok (f, localLits)))
    (projectedSSA : LiftSsaExt.program (funIndex := none) seq external = some target)
    (projectedSource : projectModules link plan literals = some (raw, names))
    (nativeSelection : EndToEnd.TraceSelection I abi runtime reds costs
      (SsaToMach.FullTrace.step runtime (LiftVertical.project target) layout))
    {native} (nativeInitial : nativeSelection.represents t native)
    (representable : LiftVertical.Representable target)
    (agreement : LiftMixed.StatesAgree seq target (stateWith (forward names) worldMap entry) t)
    (reverseCoverage : LiftReverse.Coverage seq runtime
      (LiftIndirect.foldClosureTails foldSites (canonicalModules names raw)) target (stateWith (forward names) worldMap entry))
    (compatible : EncodingCompatible (forward names) runtime worldMap)
    (covered : ∀ s, Reachable (sourceStep runtime raw) entry s →
      ∀ ins, raw.fetch s.frame.point = some ins → SiteCondition names runtime s ins worldMap) :
    seq = parallel ∧ LiftSsaExt.program (funIndex := none) parallel external = some target ∧
      RenamedObservableRefines names (EndToEnd.SelectedTrace nativeSelection.group nativeSelection.stops native)
        (fun events => ∃ fuel, (TracedStep.run (sourceStep runtime raw) fuel entry).1 = events) := by
  obtain ⟨same, linked, nativeRefines⟩ := LiftReverse.production_selected_native_refines_beam
    prepared poolFits sequential finished plannedLift projectedSSA projectedSource
    nativeSelection nativeInitial representable agreement reverseCoverage
  exact ⟨same, linked, fun events ran =>
    (production_rename_traces projectedSource compatible covered events).mp (nativeRefines events ran)⟩

end BeamcProofs.Sim.BeamToSsa.LiftRename
