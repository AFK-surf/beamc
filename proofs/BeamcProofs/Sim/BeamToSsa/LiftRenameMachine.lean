import BeamcProofs.Sim.BeamToSsa.LiftRenameValues

namespace BeamcProofs.Sim.BeamToSsa.LiftRename

open Spec FullMachine LiftSourceNames

variable {World : Type} {worldMap : World → World}

theorem regs_write (rename : Rename) (r : RegFile) (slot : Nat) (v : FullVal) :
    regs rename (r.write slot v) = (regs rename r).write slot (value rename v) := by
  funext queried
  by_cases found : slot = queried <;> simp [regs, RegFile.write, found]

theorem regs_writeMany (rename : Rename) (r : RegFile) (dsts : List Nat) (vs : List FullVal) :
    (r.writeMany dsts vs).map (regs rename) = (regs rename r).writeMany dsts (values rename vs) := by
  induction dsts generalizing r vs with
  | nil => cases vs <;> rfl
  | cons dst rest ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [RegFile.writeMany, values, ih, regs_write]

@[simp] theorem state_pc (rename : Rename) (s : State World) (pc : Nat) :
    stateWith rename worldMap (s.atPc pc) = (stateWith rename worldMap s).atPc pc := by cases s; rfl

@[simp] theorem state_advance (rename : Rename) (s : State World) :
    stateWith rename worldMap s.advance = (stateWith rename worldMap s).advance := by cases s; rfl

@[simp] theorem state_regs (rename : Rename) (s : State World) (r : RegFile) :
    stateWith rename worldMap (s.withRegs r) = (stateWith rename worldMap s).withRegs (regs rename r) := by cases s; rfl

@[simp] theorem state_process (rename : Rename) (s : State World) (p : Process World) :
    stateWith rename worldMap { s with process := p } = { stateWith rename worldMap s with process := processWith rename worldMap p } := rfl

@[simp] theorem state_module (rename : Rename) (s : State World) :
    (stateWith rename worldMap s).currentModule = s.currentModule := rfl

@[simp] theorem state_point (rename : Rename) (s : State World) :
    (stateWith rename worldMap s).frame.point = s.frame.point := rfl

private theorem yield_trace (rename : Rename) (slice budget cost : Nat) :
    trace rename (Spec.charge slice budget cost).1 = (Spec.charge slice budget cost).1 := by
  simp only [Spec.charge]
  split <;> rfl

theorem state_charge (rename : Rename) (s : State World) (runtime : Runtime World) (cost : Nat) :
    (stateWith rename worldMap s).charge runtime cost =
      (trace rename (s.charge runtime cost).1, stateWith rename worldMap (s.charge runtime cost).2) := by
  simp only [State.charge, yield_trace]
  rfl

theorem jump_renamed (rename : Rename) (runtime : Runtime World) (s : State World) (pc : Nat) :
    jump runtime (stateWith rename worldMap s) pc = outcomeWith rename worldMap (jump runtime s pc) := by
  have aligned : pc ≤ (stateWith rename worldMap s).frame.point.pc ↔ pc ≤ s.frame.point.pc := Iff.rfl
  simp only [jump, aligned, state_charge]
  split <;> rfl

private theorem unwind_renamed (rename : Rename) (p : Process World) (exc : Exception)
    (f : Frame) (stack : List Continuation) :
    unwind (processWith rename worldMap p) (exception rename exc) (frame rename f) (stack.map (continuation rename)) =
      outcomeWith rename worldMap (unwind p exc f stack) := by
  induction stack generalizing f with
  | nil =>
    rw [unwind.eq_def, unwind.eq_def]
    cases onFrame : f.handlers <;> simp [frame, onFrame, outcomeWith, stateWith, final, event, trace]
  | cons caller rest ih =>
    rw [unwind.eq_def, unwind.eq_def]
    cases onFrame : f.handlers with
    | nil =>
      cases edge : caller.callHandler with
      | none => simpa only [frame, onFrame, List.map_cons, continuation, edge] using ih caller.frame
      | some handler =>
        simp only [frame, onFrame, List.map_cons, continuation, edge, outcomeWith, stateWith]
        rfl
    | cons handler handlers =>
      simp only [frame, onFrame, outcomeWith, stateWith]
      rfl

theorem raise_renamed (rename : Rename) (s : State World) (exc : Exception) :
    (stateWith rename worldMap s).raise (exception rename exc) = outcomeWith rename worldMap (s.raise exc) :=
  unwind_renamed rename s.process exc s.frame s.stack

theorem enter_renamed (rename : Rename) (s : State World) (pt : Point)
    (args : List FullVal) (mode : CallMode) :
    enterCall (stateWith rename worldMap s) pt (values rename args) mode =
      outcomeWith rename worldMap (enterCall s pt args mode) := by
  have same : (fun slot => (values rename args)[slot]?) =
      regs rename (fun slot => args[slot]?) := by
    funext slot
    simp only [values_map, regs, List.getElem?_map]
  cases mode <;> simp only [enterCall, outcomeWith, trace, List.map_nil, List.map_cons, stateWith,
    frame, continuation, same]
  all_goals rfl

theorem return_renamed (rename : Rename) (s : State World) (vs : List FullVal) :
    returnValues (stateWith rename worldMap s) (values rename vs) = outcomeWith rename worldMap (returnValues s vs) := by
  cases saved : s.stack with
  | nil =>
    simp only [returnValues, stateWith, saved, List.map_nil]
    cases vs with
    | nil => rfl
    | cons v rest => cases rest <;> rfl
  | cons caller rest =>
    simp only [returnValues, stateWith, saved, List.map_cons, continuation, frame, ← regs_writeMany]
    cases written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) vs <;> rfl

local elab "returnCallOperation" : term => do
  Lean.mkConstWithLevelParams
    `BeamcProofs.Spec.FullMachine.returnCall

private theorem return_call_renamed (rename : Rename) (s : State World) (mode : CallMode) (v : FullVal) :
    returnCallOperation (stateWith rename worldMap s) mode (value rename v) =
      outcomeWith rename worldMap (returnCallOperation s mode v) := by
  cases mode with
  | tail => exact return_renamed rename s [v]
  | keep dst =>
    change TracedStep.next [] ((stateWith rename worldMap s).advance.withRegs ((regs rename s.frame.regs).write dst (value rename v))) = _
    rw [← regs_write, ← state_advance, ← state_regs]
    rfl
  | keepMany dsts =>
    cases dsts with
    | nil => rfl
    | cons dst rest =>
      cases rest with
      | nil =>
        change TracedStep.next [] ((stateWith rename worldMap s).advance.withRegs ((regs rename s.frame.regs).write dst (value rename v))) = _
        rw [← regs_write, ← state_advance, ← state_regs]
        rfl
      | cons => rfl

def waitOutcome (rename : Rename) : WaitOutcome → WaitOutcome
  | .arrived messages => .arrived (messages.map fun (priority, term) => (priority, value rename term))
  | .timedOut messages => .timedOut (messages.map fun (priority, term) => (priority, value rename term))
  | .blocked => .blocked

/-- Runtime interactions preserve the selected correspondence between worlds.
For example, a world may encode a process dictionary whose values carry local
closures. Equality recovers the shared-world contract. -/
structure RuntimeCompatible (rename : Rename) (runtime : Runtime World)
    (WorldRelated : World → World → Prop := Eq) : Prop where
  invoke : ∀ raw canonical, WorldRelated raw canonical → ∀ caller m f args,
    let left := runtime.invokeBif raw (BifRequest.at runtime.atoms caller m f args)
    let right := runtime.invokeBif canonical (BifRequest.at runtime.atoms caller m f (values rename args))
    right.1 = bifOutcome rename left.1 ∧ WorldRelated left.2 right.2
  wait : ∀ raw canonical, WorldRelated raw canonical → ∀ pid duration,
    let left := runtime.wait raw pid duration
    let right := runtime.wait canonical pid duration
    right.1 = waitOutcome rename left.1 ∧ WorldRelated left.2 right.2
  /-- The NIF table (`Runtime.nifLoaded`) reads related worlds alike. -/
  nifLoaded : ∀ raw canonical, WorldRelated raw canonical → ∀ m f a,
    runtime.nifLoaded canonical m f a = runtime.nifLoaded raw m f a
  /-- `is_map_key/2` compares keys, and a key may hold a local closure. `invoke` said this of the call while it
  was the oracle's; it is a value (`pureTyped`), so it is said of the value. It needs `rename` to be
  injective in each module: `forward` returns an unregistered index as it is, which can meet the image of a registered
  one, and then two closure keys become one. Empty for a runtime whose atoms do not name the BIF.
  Before a top theorem uses `canonical_run` with a runtime whose atoms name `is_map_key/2`, this field must be
  restricted to registered closures. -/
  mapKey : ∀ m f (args : List FullVal), pureTyped runtime.atomNames m f args.length = some .isMapKey →
    isMapKeyOutcome (values rename args) = bifOutcome rename (isMapKeyOutcome args)

/-- An executable world encoding supplies a functional world relation for
the deterministic source trace bridge. -/
abbrev EncodingCompatible (rename : Rename) (runtime : Runtime World)
    (worldMap : World → World := id) : Prop :=
  RuntimeCompatible rename runtime (fun raw canonical => worldMap raw = canonical)

theorem RuntimeCompatible.of_constant_waiting (rename : Rename) (runtime : Runtime World)
    (invoke : ∀ world req, runtime.invokeBif world req = (.returned .nil, world))
    (fetch : ∀ world pid, runtime.fetch world pid = ({}, world))
    (expired : ∀ world pid ms, runtime.expired world pid ms = false)
    (unnamed : runtime.atomNames = [] := by rfl) :
    RuntimeCompatible rename runtime := by
  have wait : ∀ world pid duration, runtime.wait world pid duration = (.blocked, world) := by
    intro world pid duration
    cases duration <;> simp [Runtime.wait, fetch, expired]
  constructor
  · intro raw canonical related caller m f args
    simp only [invoke, bifOutcome]
    exact ⟨by rfl, related⟩
  · intro raw canonical related pid duration
    simp only [wait, waitOutcome]
    exact ⟨trivial, related⟩
  · intro raw canonical related m f a
    rw [related]
  · intro m f args named
    simp [unnamed, pureTyped] at named

theorem EncodingCompatible.invoke_eq {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (world : World) (caller m f : Nat)
    (args : List FullVal) :
    runtime.invokeBif (worldMap world) (BifRequest.at runtime.atoms caller m f (values rename args)) =
      let original := runtime.invokeBif world (BifRequest.at runtime.atoms caller m f args)
      (bifOutcome rename original.1, worldMap original.2) := by
  obtain ⟨value, worlds⟩ := compat.invoke world (worldMap world) rfl caller m f args
  exact Prod.ext value worlds.symm

theorem EncodingCompatible.nifLoaded_eq {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (world : World) (m f a : Nat) :
    runtime.nifLoaded (worldMap world) m f a = runtime.nifLoaded world m f a :=
  compat.nifLoaded world (worldMap world) rfl m f a

theorem EncodingCompatible.wait_eq {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (world : World) (pid : EntityId) (duration : Option Nat) :
    runtime.wait (worldMap world) pid duration =
      let original := runtime.wait world pid duration
      (waitOutcome rename original.1, worldMap original.2) := by
  obtain ⟨result, worlds⟩ := compat.wait world (worldMap world) rfl pid duration
  exact Prod.ext result worlds.symm

private theorem bifError_rename (rename : Rename) (r : Nat) :
    bifOutcome rename (bifError r) = bifError r := by
  simp [bifOutcome, exception, bifError, value]

private theorem intOutcome_rename (rename : Rename) (n : Int) :
    bifOutcome rename (intOutcome n) = intOutcome n := by
  unfold intOutcome; split
  · simp [bifOutcome, value]
  · exact bifError_rename rename _

private theorem sqrtOfDouble_rename (rename : Rename) (bits : UInt64) :
    bifOutcome rename (sqrtOfDouble bits) = sqrtOfDouble bits := by
  unfold sqrtOfDouble
  split_ifs
  · simp [bifOutcome, value]
  · exact bifError_rename rename _

private theorem hdOutcome_rename (rename : Rename) (a : FullVal) :
    hdOutcome [value rename a] = bifOutcome rename (hdOutcome [a]) := by
  cases a <;> simp [hdOutcome, value, bifOutcome, exception, bifError]

private theorem tlOutcome_rename (rename : Rename) (a : FullVal) :
    tlOutcome [value rename a] = bifOutcome rename (tlOutcome [a]) := by
  cases a <;> simp [tlOutcome, value, bifOutcome, exception, bifError]

private theorem truncOutcome_rename (rename : Rename) (a : FullVal) :
    truncOutcome [value rename a] = bifOutcome rename (truncOutcome [a]) := by
  cases a <;> first
    | (simp [truncOutcome, value, intOutcome_rename]; done)
    | (simp only [truncOutcome, value]
       split_ifs
       · exact (intOutcome_rename rename _).symm
       · exact (bifError_rename rename _).symm)
    | (simp [truncOutcome, value, bifOutcome, exception, bifError]; done)

private theorem sqrtOutcome_rename (rename : Rename) (a : FullVal) :
    sqrtOutcome [value rename a] = bifOutcome rename (sqrtOutcome [a]) := by
  cases a
  case int n =>
    simp only [sqrtOutcome, numberDouble, value]
    cases integerFloatBits n with
    | none => exact (bifError_rename rename _).symm
    | some bits => exact (sqrtOfDouble_rename rename bits).symm
  case floatBits bits =>
    simp only [sqrtOutcome, numberDouble, value]
    exact (sqrtOfDouble_rename rename bits).symm
  all_goals simp [sqrtOutcome, numberDouble, value, bifOutcome, exception, bifError]

private theorem elementOutcome_tuple_rename (rename : Rename) (index : Int) (elems : List FullVal) :
    elementOutcome [.int index, .tuple (values rename elems)] =
      bifOutcome rename (elementOutcome [.int index, .tuple elems]) := by
  simp only [elementOutcome, values_map, List.getElem?_map]
  split_ifs
  · cases elems[(index - 1).toNat]? <;> simp [bifOutcome, exception, bifError, value]
  · simp [bifOutcome, exception, bifError, value]

set_option maxHeartbeats 1000000 in
private theorem elementOutcome_rename (rename : Rename) (a b : FullVal) :
    elementOutcome [value rename a, value rename b] = bifOutcome rename (elementOutcome [a, b]) := by
  cases a <;> cases b <;> simp only [value] <;> first
    | exact elementOutcome_tuple_rename rename _ _
    | (simp [elementOutcome, bifOutcome, exception, bifError, value]; done)

set_option maxHeartbeats 1000000 in
/-- A pure-BIF table outcome commutes with renaming: the table's BIFs read and build only
integers, sizes, floats and list/tuple structure, and their errors carry atoms. -/
theorem inlineBifOutcome_rename (rename : Rename) (b : BeamcCore.Opt.ssa.InlineBif)
    (args : List FullVal) :
    inlineBifOutcome b (values rename args) = bifOutcome rename (inlineBifOutcome b args) := by
  have hErr := bifError_rename rename
  have hInt := intOutcome_rename rename
  have hSize : ∀ n, bifOutcome rename (sizeOutcome n) = sizeOutcome n := by
    intro n; unfold sizeOutcome; split <;> simp [hInt, hErr]
  have hShift : ∀ x k, bifOutcome rename (shiftOutcome x k) = shiftOutcome x k := by
    intro x k; unfold shiftOutcome
    split_ifs <;> first | exact hErr _ | exact hInt _ | simp [bifOutcome, value]
  have hSqrt := sqrtOfDouble_rename rename
  have hRem : ∀ x y : Int, bifOutcome rename (if y = 0 then bifError atomBadarith else intOutcome (x.tmod y)) =
      (if y = 0 then bifError atomBadarith else intOutcome (x.tmod y)) := by
    intro x y; split <;> simp [hInt, hErr]
  have hDiv : ∀ x y : Int, bifOutcome rename (if y = 0 then bifError atomBadarith else intOutcome (x.tdiv y)) =
      (if y = 0 then bifError atomBadarith else intOutcome (x.tdiv y)) := by
    intro x y; split <;> simp [hInt, hErr]
  rw [values_map]
  cases b <;> simp only [inlineBifOutcome]
  all_goals
    rcases args with _ | ⟨a, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
  all_goals first
    | (simp only [List.map_cons, List.map_nil]
       first
         | exact elementOutcome_rename rename _ _
         | exact hdOutcome_rename rename _
         | exact tlOutcome_rename rename _
         | exact truncOutcome_rename rename _
         | exact sqrtOutcome_rename rename _)
    | (simp [elementOutcome, tupleSizeOutcome, hdOutcome, tlOutcome, byteSizeOutcome, bitSizeOutcome,
        sqrtOutcome, truncOutcome, intBinOutcome, bnotOutcome, hErr]; done)
    | (cases a <;> simp [elementOutcome, tupleSizeOutcome, hdOutcome, tlOutcome, byteSizeOutcome,
        bitSizeOutcome, sqrtOutcome, truncOutcome, bnotOutcome, numberDouble, value, values_map,
        hErr, hInt, hSize, hSqrt]; done)
    | (cases a <;> cases a2 <;> simp [elementOutcome, intBinOutcome, value, values_map, hErr, hInt,
        hShift, hRem, hDiv] <;> (try split) <;> simp_all [List.getElem?_map, bifOutcome]; done)

private theorem arithBifOutcome_rename (rename : Rename) (op : I64Op) (args : List FullVal) :
    arithBifOutcome op (values rename args) = bifOutcome rename (arithBifOutcome op args) := by
  have number : ∀ a, numberDouble (value rename a) = numberDouble a := by
    intro a; cases a <;> simp [numberDouble, value]
  have float : ∀ a b, mixedFloat op.floatOp (value rename a) (value rename b) = mixedFloat op.floatOp a b := by
    intro a b; simp only [mixedFloat, number]
  rw [values_map]
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  case cons.cons.nil =>
    simp only [List.map_cons, List.map_nil, arithBifOutcome]
    by_cases ints : ∃ x y, a = .int x ∧ b = .int y
    · obtain ⟨x, y, rfl, rfl⟩ := ints
      cases fits : intFits (op.eval x y) <;>
        simp only [value, mixedArithmetic, arithClass, fits, Bool.false_eq_true, ↓reduceIte] <;>
        simp [bifOutcome, exception, value]
    · have ints' : ¬ ∃ x y, value rename a = .int x ∧ value rename b = .int y := by
        rintro ⟨x, y, ha, hb⟩
        cases a <;> simp [value] at ha
        cases b <;> simp [value] at hb
        exact ints ⟨_, _, rfl, rfl⟩
      rw [mixedArithmetic_float ints', mixedArithmetic_float ints, float]
      cases h : mixedFloat op.floatOp a b with
      | none => simp [arithClass, bifOutcome, exception, value]
      | some v =>
        obtain ⟨⟨bits, rfl⟩, -⟩ := mixedFloat_some h
        simp [arithClass, bifOutcome, value]
  all_goals exact (bifError_rename rename _).symm

private theorem badmapError_rename (rename : Rename) (v : FullVal) :
    badmapError (value rename v) = bifOutcome rename (badmapError v) := by
  simp [badmapError, bifOutcome, exception, value, values]

private theorem bindings_length (rename : Rename) (entries : List (FullVal × FullVal)) :
    (bindings rename entries).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih => obtain ⟨k, v⟩ := entry; simp [bindings, ih]

private theorem mapSizeOutcome_rename (rename : Rename) (args : List FullVal) :
    mapSizeOutcome (values rename args) = bifOutcome rename (mapSizeOutcome args) := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact (bifError_rename rename _).symm
  · cases a <;> simp only [values]
    case map entries =>
      simp only [value, mapSizeOutcome, bindings_length, bifOutcome]
    all_goals exact badmapError_rename rename _
  · cases a <;> simp [mapSizeOutcome, values, value, bifOutcome, exception, bifError]

private theorem roundingOutcome_rename (rename : Rename) (rounding : BitVec 64 → Int) (args : List FullVal) :
    roundingOutcome rounding (values rename args) = bifOutcome rename (roundingOutcome rounding args) := by
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact (bifError_rename rename _).symm
  · cases a <;> simp only [values]
    case int n => rfl
    case floatBits bits =>
      simp only [value, roundingOutcome]
      split
      · rfl
      · exact (bifError_rename rename _).symm
    all_goals exact (bifError_rename rename _).symm
  · cases a <;> simp [roundingOutcome, values, value, bifOutcome, exception, bifError]

theorem bitstring_size_args_renamed (rename : Rename) (p : Process World) (args : List FullVal) :
    bitstringSizeArgs (processWith rename worldMap p) (values rename args) =
      values rename (bitstringSizeArgs p args) := by
  cases args with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | cons second rest => cases first <;> rfl
    | nil =>
      cases first <;> try rfl
      case matchCtx address =>
        simp only [values, value, bitstringSizeArgs, processWith]
        cases p.heap[address]? <;> rfl

theorem bif_args_renamed (rename : Rename) (runtime : Runtime World) (p : Process World) (m f : Nat)
    (args : List FullVal) :
    runtime.bifArgs (processWith rename worldMap p) m f (values rename args) =
      values rename (runtime.bifArgs p m f args) := by
  unfold Runtime.bifArgs
  rw [values_length]
  split
  · exact bitstring_size_args_renamed rename p args
  · exact bitstring_size_args_renamed rename p args
  · rfl

theorem call_bif_renamed {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (p : Process World) (caller m f : Nat) (args : List FullVal) :
    let (result, updated, emitted) := runtime.callBif p caller m f args
    runtime.callBif (processWith rename worldMap p) caller m f (values rename args) =
      (bifOutcome rename result, processWith rename worldMap updated, trace rename emitted) := by
  cases hp : pureBif runtime.atomNames m f args.length with
  | some b =>
    have hp' : pureBif runtime.atomNames m f (values rename args).length = some b := by
      rw [values_length]; exact hp
    rw [Runtime.callBif_pure hp, Runtime.callBif_pure hp']
    simp only [bif_args_renamed, inlineBifOutcome_rename, trace, List.map_nil]
  | none =>
    cases ha : pureArith runtime.atomNames m f args.length with
    | some op =>
      have ha' : pureArith runtime.atomNames m f (values rename args).length = some op := by
        rw [values_length]; exact ha
      rw [Runtime.callBif_arith ha, Runtime.callBif_arith ha']
      simp only [arithBifOutcome_rename, trace, List.map_nil]
    | none =>
    cases ht : pureTyped runtime.atomNames m f args.length with
    | some typed =>
      have ht' : pureTyped runtime.atomNames m f (values rename args).length = some typed := by
        rw [values_length]; exact ht
      rw [Runtime.callBif_typed ht, Runtime.callBif_typed ht']
      have outcome : typedBifOutcome typed (values rename args) = bifOutcome rename (typedBifOutcome typed args) := by
        cases typed
        · exact mapSizeOutcome_rename rename args
        · exact compat.mapKey m f args ht
        all_goals exact roundingOutcome_rename rename _ args
      simp only [outcome, trace, List.map_nil]
    | none =>
    have hp := pureOutcome_eq_none hp ha ht
    have hp' : pureOutcome runtime.atomNames m f (values rename args) = none :=
      pureOutcome_eq_none (by rw [values_length]; assumption) (by rw [values_length]; exact ha)
        (by rw [values_length]; exact ht)
    let before := BifRequest.at runtime.atoms caller m f args
    let after := BifRequest.at runtime.atoms caller m f (values rename args)
    rw [Runtime.callBif_oracle hp, Runtime.callBif_oracle hp']
    change (match runtime.invokeBif (worldMap p.world) after with
      | (answer, world) => (answer, { processWith rename worldMap p with world := world }, [after.event answer])) =
      (match runtime.invokeBif p.world before with
      | (answer, world) => (bifOutcome rename answer, processWith rename worldMap { p with world := world },
          trace rename [before.event answer]))
    rw [show runtime.invokeBif (worldMap p.world) after = _ from compat.invoke_eq p.world caller m f args]
    cases runtime.invokeBif p.world before
    simp [event, trace, BifRequest.event, BifRequest.at, before, after, processWith]

/-- A call that is not `erlang:apply/2,3` (which the runtime unwraps first, its arguments then
naming the callee) commutes with the renaming. -/
theorem invoke_export_renamed {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (exports : Exports) (funs funs' : FunEntries)
    (s : State World) (m f : Nat) (args : List FullVal) (mode : CallMode)
    (notApply : runtime.isApply m f args.length = false) :
    invokeExport runtime exports funs' (stateWith rename worldMap s) m f (values rename args) mode =
      outcomeWith rename worldMap (invokeExport runtime exports funs s m f args mode) := by
  rw [invokeExport_of_not_apply _ _ _ _ _ notApply,
    invokeExport_of_not_apply _ _ _ _ _ (by rw [values_length]; exact notApply)]
  simp only [invokeResolved, values_length, state_module]
  cases exports m f args.length with
  | function pc => exact enter_renamed rename s ⟨m, pc⟩ args mode
  | undefined => exact raise_renamed rename s ⟨.error, .atom atomUndef, .nil⟩
  | builtin =>
    have invoke := call_bif_renamed compat s.process s.currentModule m f args
    change runtime.callBif (processWith rename worldMap s.process) s.currentModule m f (values rename args) =
      (match runtime.callBif s.process s.currentModule m f args with
      | (result, updated, emitted) => (bifOutcome rename result, processWith rename worldMap updated, trace rename emitted)) at invoke
    change (let (answer, next, ev) := runtime.callBif (processWith rename worldMap s.process) s.currentModule m f (values rename args)
      (match answer with
       | .returned v => returnCallOperation { stateWith rename worldMap s with process := next } mode v
       | .raised e => ({ stateWith rename worldMap s with process := next } : State World).raise e).prepend ev) = _
    cases ran : runtime.callBif s.process s.currentModule m f args with
    | mk result rest =>
      obtain ⟨updated, emitted⟩ := rest
      rw [invoke, ran]
      simp only [prepend]
      cases result with
      | returned v =>
        exact congrArg (TracedStep.prepend (trace rename emitted))
          (return_call_renamed rename ({ s with process := updated }) mode v)
      | raised exc =>
        exact congrArg (TracedStep.prepend (trace rename emitted))
          (raise_renamed rename ({ s with process := updated }) exc)

theorem call_local_renamed (rename : Rename) (runtime : Runtime World) (s : State World)
    (pc : Nat) (args : List FullVal) (mode : CallMode) :
    callLocal runtime (stateWith rename worldMap s) pc (values rename args) mode =
      outcomeWith rename worldMap (callLocal runtime s pc args mode) := by
  simp only [callLocal, state_charge, prepend, state_module, enter_renamed]

theorem call_ext_renamed {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (exports : Exports) (funs funs' : FunEntries)
    (s : State World) (m f : Nat) (args : List FullVal) (mode : CallMode)
    (notApply : runtime.isApply m f args.length = false) :
    callExt runtime exports funs' (stateWith rename worldMap s) m f (values rename args) mode =
      outcomeWith rename worldMap (callExt runtime exports funs s m f args mode) := by
  simp only [callExt, state_charge, prepend, invoke_export_renamed compat exports funs funs' _ m f args mode notApply]

theorem apply_renamed {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (exports : Exports) (funs funs' : FunEntries)
    (s : State World) (m f : FullVal) (args : List FullVal) (mode : CallMode)
    (notApply : ∀ a b, m = .atom a → f = .atom b → runtime.isApply a b args.length = false) :
    apply runtime exports funs' (stateWith rename worldMap s) (value rename m) (value rename f) (values rename args) mode =
      outcomeWith rename worldMap (apply runtime exports funs s m f args mode) := by
  simp only [apply, state_charge, prepend]
  have bad : (stateWith rename worldMap (s.charge runtime 1).2).raise badarg =
      outcomeWith rename worldMap ((s.charge runtime 1).2.raise badarg) :=
    raise_renamed rename (s.charge runtime 1).2 badarg
  cases m
  all_goals try exact congrArg (TracedStep.prepend (trace rename (s.charge runtime 1).1)) bad
  case atom m =>
    cases f
    all_goals try exact congrArg (TracedStep.prepend (trace rename (s.charge runtime 1).1)) bad
    case atom f =>
      simp only [value, prepend, invoke_export_renamed compat exports funs funs' _ m f args mode
        (notApply m f rfl rfl)]
      rfl

/-- An exported closure value does not name `erlang:apply/2,3`, which the runtime unwraps. -/
def ExportNotApply (runtime : Runtime World) : FullVal → Prop
  | .fn (.exported m f n) _ => runtime.isApply m f n = false
  | _ => True

/-- Local closure values already carry registered names at call time. Only
the callable value needs this lookup. Captures and arguments are translated
recursively and stored in the same ABI slots. -/
def CallableNamed (names : ModuleNames) : FullVal → Prop
  | .fn (.local m i _) _ => ∃ id, (names m).lookup i = some id
  | _ => True

theorem call_fun_renamed {names : ModuleNames} {runtime : Runtime World}
    (compat : EncodingCompatible (forward names) runtime worldMap) (source : LiftGuard.SourceProgram)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (s : State World) (callee : FullVal) (args : List FullVal) (mode : CallMode)
    (named : CallableNamed names callee) (notApply : ExportNotApply runtime callee) :
    callFun runtime (canonicalModules names source).tables.exports
      (canonicalModules names source).tables.funs (stateWith (forward names) worldMap s)
      (value (forward names) callee) (values (forward names) args) mode =
      outcomeWith (forward names) worldMap (callFun runtime source.tables.exports source.tables.funs s callee args mode) := by
  let rename := forward names
  have badFun (fn : FullVal) :
      (stateWith rename worldMap (s.charge runtime 1).2).raise
        ⟨.error, .tuple [.atom atomBadfun, value rename fn], .nil⟩ =
      outcomeWith rename worldMap ((s.charge runtime 1).2.raise ⟨.error, .tuple [.atom atomBadfun, fn], .nil⟩) :=
    raise_renamed rename (s.charge runtime 1).2 ⟨.error, .tuple [.atom atomBadfun, fn], .nil⟩
  simp only [canonical_exports, callFun, state_charge, prepend]
  cases callee
  all_goals try exact congrArg (TracedStep.prepend (trace rename (s.charge runtime 1).1)) (badFun _)
  case fn ref captures =>
    simp only [value, values_length, prepend, trace, List.map_cons, List.map_nil, event]
    have arityFault (r : FunRef) :
        (stateWith rename worldMap (s.charge runtime 1).2).raise ⟨.error,
          .tuple [.atom atomBadarity, .tuple [.fn (funRef rename r) (values rename captures),
            (values rename args).foldr FullVal.cons .nil]], .nil⟩ =
        outcomeWith rename worldMap ((s.charge runtime 1).2.raise ⟨.error, .tuple [.atom atomBadarity,
          .tuple [.fn r captures, args.foldr FullVal.cons .nil]], .nil⟩) := by
      rw [← argList_value]
      exact raise_renamed rename (s.charge runtime 1).2 ⟨.error, .tuple [.atom atomBadarity,
        .tuple [.fn r captures, args.foldr FullVal.cons .nil]], .nil⟩
    cases ref with
    | legacy e =>
      have fault : (stateWith rename worldMap (s.charge runtime 1).2).raise
          ⟨.error, .tuple [.atom atomBadfun, .fn (funRef rename (.legacy e)) (values rename captures)], .nil⟩ =
          outcomeWith rename worldMap ((s.charge runtime 1).2.raise
            ⟨.error, .tuple [.atom atomBadfun, .fn (.legacy e) captures], .nil⟩) :=
        raise_renamed rename (s.charge runtime 1).2
          ⟨.error, .tuple [.atom atomBadfun, .fn (.legacy e) captures], .nil⟩
      simpa only [legacyFunExc, funRef, trace] using congrArg
        (fun step => (step.prepend [.evFunCall (funRef rename (.legacy e)) (values rename args)]).prepend
          (trace rename (s.charge runtime 1).1)) fault
    | exported m f arity =>
      simp only [funRef]
      split
      · rw [invoke_export_renamed compat _ _ _ _ _ _ _ _ (by rename_i fits; rwa [show args.length = arity by simpa [values_length] using fits])]
      · exact congrArg
          (fun step => (step.prepend [.evFunCall (.exported m f arity) (values rename args)]).prepend
            (trace rename (s.charge runtime 1).1)) (arityFault (.exported m f arity))
    | «local» m i arity =>
      obtain ⟨id, lookup⟩ := named
      have mapFun : forward names m i = id := by simp [forward, lookup]
      simp only [funRef, mapFun, canonical_fun_lookup lookup (unique m)]
      by_cases fits : args.length = arity
      · have good : ¬ args.length ≠ arity := fun wrong => wrong fits
        simp only [ite_eq_right good]
        have unres : (stateWith rename worldMap (s.charge runtime 1).2).raise
            (unresolvedLocalExc runtime (.fn (funRef rename (.local m i arity)) (values rename captures)) m
              (values rename args) (values rename captures)) =
            outcomeWith rename worldMap ((s.charge runtime 1).2.raise
              (unresolvedLocalExc runtime (.fn (.local m i arity) captures) m args captures)) := by
          unfold unresolvedLocalExc
          simp only [values_length]
          split
          · exact raise_renamed rename (s.charge runtime 1).2 ⟨.error, .atom atomSystemLimit, .nil⟩
          · split
            · exact raise_renamed rename (s.charge runtime 1).2
                ⟨.error, .tuple [.atom atomBadfun, .fn (.local m i arity) captures], .nil⟩
            · exact raise_renamed rename (s.charge runtime 1).2 ⟨.error, .atom atomUndef, .nil⟩
        have fault := congrArg
          (fun step => (step.prepend [.evFunCall (.local m id arity) (values (forward names) args)]).prepend
            (trace (forward names) (s.charge runtime 1).1)) unres
        cases found : source.tables.funs m i with
        | none => simpa only [rename, funRef, mapFun, trace] using fault
        | some row =>
          by_cases signature : row.signature = ⟨arity, captures.length⟩
          · simp only [ite_eq_left signature, ← values_append, enter_renamed]
          · simp only [ite_eq_right signature]
            simpa only [rename, funRef, mapFun, trace] using fault
      · have failed : args.length ≠ arity := fits
        simp only [ite_eq_left failed]
        have fault := arityFault (.local m i arity)
        simpa only [rename, funRef, mapFun, trace] using congrArg
          (fun step => (step.prepend [.evFunCall (.local m id arity) (values (forward names) args)]).prepend
            (trace (forward names) (s.charge runtime 1).1)) fault

theorem push_renamed (rename : Rename) (s : State World) (slot target : Nat) (kind : HandlerKind) :
    pushHandler (stateWith rename worldMap s) slot target kind = outcomeWith rename worldMap (pushHandler s slot target kind) := rfl

local elab "popHandlerOperation" : term => do
  Lean.mkConstWithLevelParams
    `BeamcProofs.Spec.FullMachine.popHandler

private theorem pop_renamed (rename : Rename) (s : State World) (slot : Nat) (kind : HandlerKind) :
    popHandlerOperation (stateWith rename worldMap s) slot kind = outcomeWith rename worldMap (popHandlerOperation s slot kind) := by
  let run (u : State World) : TracedStep (State World) :=
    match u.frame.handlers with
    | handler :: rest =>
      if handler.slot == slot && handler.kind == kind then
        .next [] { u.advance with frame := { u.advance.frame with handlers := rest } }
      else .stuck
    | [] => .stuck
  change run (stateWith rename worldMap s) = outcomeWith rename worldMap (run s)
  have handlers : (stateWith rename worldMap s).frame.handlers = s.frame.handlers := rfl
  unfold run
  rw [handlers]
  cases s.frame.handlers with
  | nil => rfl
  | cons handler rest =>
    by_cases agrees : (handler.slot == slot && handler.kind == kind) = true
    · simp only [ite_eq_left agrees]
      rfl
    · simp only [ite_eq_right agrees]
      rfl

theorem try_end_renamed (rename : Rename) (s : State World) (slot : Nat) :
    tryEnd (stateWith rename worldMap s) slot = outcomeWith rename worldMap (tryEnd s slot) :=
  pop_renamed rename s slot .tryHandler

theorem try_case_renamed (rename : Rename) (s : State World) (slot : Nat) :
    tryCase (stateWith rename worldMap s) slot = outcomeWith rename worldMap (tryCase s slot) := by
  cases caught : s.frame.caught with
  | none => simp [tryCase, stateWith, frame, caught, outcomeWith]
  | some caughtHandler =>
    obtain ⟨handler, exc⟩ := caughtHandler
    simp only [tryCase, stateWith, frame, caught, Option.map_some, exception]
    split
    · simp only [outcomeWith, trace, List.map_nil, stateWith, frame, regs_write]
      rfl
    · rfl

theorem catch_end_renamed (rename : Rename) (runtime : Runtime World) (s : State World) (slot : Nat) :
    catchEnd runtime (stateWith rename worldMap s) slot = outcomeWith rename worldMap (catchEnd runtime s slot) := by
  cases caught : s.frame.caught with
  | none =>
    have absent : (stateWith rename worldMap s).frame.caught = none := by simp [stateWith, frame, caught]
    simpa only [catchEnd, caught, absent] using pop_renamed rename s slot .catchHandler
  | some caughtHandler =>
    obtain ⟨handler, exc⟩ := caughtHandler
    simp only [catchEnd, stateWith, frame, caught, Option.map_some, exception]
    split
    · cases exc.cls <;>
        simp only [outcomeWith, trace, List.map_nil, stateWith, frame, regs_write] <;> rfl
    · rfl

private theorem mailbox_peek (rename : Rename) (mb : Mailbox) :
    (mailbox rename mb).peek = mb.peek.map (message rename) := by
  let high := fun m : Message => m.priority && decide (m.id ≥ mb.priorityCursor)
  let low := fun m : Message => !m.priority && decide (m.id ≥ mb.ordinaryCursor)
  change (((mb.messages.map (message rename)).find? high).orElse fun _ =>
    (mb.messages.map (message rename)).find? low) =
      (((mb.messages.find? high).orElse fun _ => mb.messages.find? low).map (message rename))
  have sameHigh : high ∘ message rename = high := rfl
  have sameLow : low ∘ message rename = low := rfl
  simp only [List.find?_map, sameHigh, sameLow]
  cases mb.messages.find? high <;> rfl

private theorem mailbox_enqueue (rename : Rename) (mb : Mailbox) (priority : Bool) (v : FullVal) :
    (mailbox rename mb).enqueue priority (value rename v) = mailbox rename (mb.enqueue priority v) := by
  cases priority <;> simp [Mailbox.enqueue, mailbox, message]

private theorem mailbox_arrivals (rename : Rename) (mb : Mailbox) (posted : List (Bool × FullVal)) :
    (posted.map fun (priority, term) => (priority, value rename term)).foldl
      (fun box (priority, term) => box.enqueue priority term) (mailbox rename mb) =
    mailbox rename (posted.foldl (fun box (priority, term) => box.enqueue priority term) mb) := by
  induction posted generalizing mb with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨priority, term⟩ := item
    simp only [List.map_cons, List.foldl_cons]
    rw [mailbox_enqueue]
    exact ih _


theorem wait_renamed {rename : Rename} {runtime : Runtime World}
    (compat : EncodingCompatible rename runtime worldMap) (s : State World) (resume : Nat) (timeout : FullVal) :
    waitTimeout runtime (stateWith rename worldMap s) resume (value rename timeout) =
      outcomeWith rename worldMap (waitTimeout runtime s resume timeout) := by
  have parsed : timeoutValue runtime (value rename timeout) = timeoutValue runtime timeout := by
    cases timeout <;> rfl
  simp only [waitTimeout, parsed]
  cases timeoutValue runtime timeout with
  | none =>
    exact raise_renamed rename { s with process := { s.process with mailbox := s.process.mailbox.reset } }
      ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩
  | some duration =>
    dsimp only
    by_cases noWait : duration = some 0
    · rw [ite_eq_left noWait, ite_eq_left noWait]
      rfl
    · rw [ite_eq_right noWait, ite_eq_right noWait]
      let resolve (u : State World) (reply : WaitOutcome × World) : TracedStep (State World) :=
        let (result, world) := reply
        let next := { u with process := { u.process with world } }
        match result with
        | .arrived messages =>
          let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg) u.process.mailbox
          (jump runtime { next with process := { next.process with mailbox } } resume).prepend [.evYield]
        | .timedOut messages => if duration.isSome then
            let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg) next.process.mailbox
            .next [.evYield] { next.advance with process := { next.process with mailbox := mailbox.reset } }
          else .blocked [.evYield] next
        | .blocked => .blocked [.evYield] next
      change resolve (stateWith rename worldMap s) (runtime.wait (worldMap s.process.world) s.process.pid duration) =
        outcomeWith rename worldMap (resolve s (runtime.wait s.process.world s.process.pid duration))
      rw [compat.wait_eq]
      generalize runtime.wait s.process.world s.process.pid duration = observed
      obtain ⟨result, world⟩ := observed
      cases result with
      | arrived messages =>
        simp only [resolve, waitOutcome, prepend]
        let enqueue (box : Mailbox) (pair : Bool × FullVal) := box.enqueue pair.1 pair.2
        let encoded := messages.map fun (priority, term) => (priority, value rename term)
        let sourceInbox := messages.foldl enqueue s.process.mailbox
        let targetInbox := encoded.foldl enqueue (mailbox rename s.process.mailbox)
        let nextSource : State World := { s with process := { s.process with
          world := world, mailbox := sourceInbox } }
        let nextTarget : State World := { stateWith rename worldMap s with
          process := { processWith rename worldMap s.process with world := worldMap world, mailbox := targetInbox } }
        change (jump runtime nextTarget resume).prepend [.evYield] = _
        have inbox : targetInbox = mailbox rename sourceInbox := mailbox_arrivals rename s.process.mailbox messages
        have next : nextTarget = stateWith rename worldMap nextSource := by
          change { stateWith rename worldMap s with
            process := { processWith rename worldMap s.process with world := worldMap world, mailbox := targetInbox } } = _
          rw [inbox]
          rfl
        rw [next]
        exact congrArg (TracedStep.prepend [.evYield]) (jump_renamed rename runtime nextSource resume)
      | timedOut messages =>
        simp only [resolve, waitOutcome]
        by_cases finite : duration.isSome = true
        · simp only [ite_eq_left finite]
          have inbox := mailbox_arrivals rename s.process.mailbox messages
          exact congrArg (fun box : Mailbox => TracedStep.next [.evYield]
            { (stateWith rename worldMap s).advance with process :=
              { processWith rename worldMap s.process with world := worldMap world, mailbox := box.reset } }) inbox
        · simp only [ite_eq_right finite]
          rfl
      | blocked => rfl

end BeamcProofs.Sim.BeamToSsa.LiftRename
