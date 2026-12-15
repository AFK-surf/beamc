import BeamcProofs.Sim.BeamToSsa.LiftSourceNames

namespace BeamcProofs.Sim.BeamToSsa.LiftRename

open Spec FullMachine LiftSourceNames

abbrev Rename := Nat → Nat → Nat

def forward (names : ModuleNames) : Rename := fun m i => ((names m).lookup i).getD i

def backward (names : ModuleNames) : Rename :=
  fun m id => (((names m).map Prod.swap).lookup id).getD id

theorem backward_forward {names : ModuleNames} {m i id : Nat}
    (named : (names m).lookup i = some id) (unique : ((names m).map Prod.snd).Nodup) :
    backward names m (forward names m i) = i := by
  simp [forward, backward, named, inverse_name named unique]

def funRef (rename : Rename) : FunRef → FunRef
  | .local m i arity => .local m (rename m i) arity
  | target => target

mutual

def value (rename : Rename) : FullVal → FullVal
  | .cons x xs => .cons (value rename x) (value rename xs)
  | .tuple fields => .tuple (values rename fields)
  | .map entries => .map (bindings rename entries)
  | .fn target env => .fn (funRef rename target) (values rename env)
  | .record m n visible data => .record m n visible (fields rename data)
  | .rawStacktrace cls trace => .rawStacktrace cls (value rename trace)
  | v => v

def values (rename : Rename) : List FullVal → List FullVal
  | [] => []
  | v :: rest => value rename v :: values rename rest

def bindings (rename : Rename) : List (FullVal × FullVal) → List (FullVal × FullVal)
  | [] => []
  | (key, v) :: rest => (value rename key, value rename v) :: bindings rename rest

def fields (rename : Rename) : List (Nat × FullVal) → List (Nat × FullVal)
  | [] => []
  | (key, v) :: rest => (key, value rename v) :: fields rename rest

end

theorem values_map (rename : Rename) (vs : List FullVal) :
    values rename vs = vs.map (value rename) := by
  induction vs <;> simp_all [values]

@[simp] theorem values_length (rename : Rename) (vs : List FullVal) :
    (values rename vs).length = vs.length := by rw [values_map, List.length_map]

theorem values_append (rename : Rename) (left right : List FullVal) :
    values rename (left ++ right) = values rename left ++ values rename right := by
  simp only [values_map, List.map_append]

theorem argList_value (rename : Rename) (vs : List FullVal) :
    value rename (vs.foldr FullVal.cons .nil) = (values rename vs).foldr FullVal.cons .nil := by
  induction vs <;> simp_all [values, value]

mutual

/-- A raw term belongs to the checked namespace when each local closure
uses a registered index, including inside captures and map keys. -/
def NamesInValue (names : ModuleNames) : FullVal → Prop
  | .cons x xs => NamesInValue names x ∧ NamesInValue names xs
  | .tuple vs => NamesInValues names vs
  | .map entries => NamesInBindings names entries
  | .fn (.local m i _) env => (∃ id, (names m).lookup i = some id) ∧ NamesInValues names env
  | .fn _ env => NamesInValues names env
  | .record _ _ _ data => NamesInFields names data
  | .rawStacktrace _ stk => NamesInValue names stk
  | _ => True

def NamesInValues (names : ModuleNames) : List FullVal → Prop
  | [] => True
  | v :: rest => NamesInValue names v ∧ NamesInValues names rest

def NamesInBindings (names : ModuleNames) : List (FullVal × FullVal) → Prop
  | [] => True
  | (key, v) :: rest => NamesInValue names key ∧ NamesInValue names v ∧ NamesInBindings names rest

def NamesInFields (names : ModuleNames) : List (Nat × FullVal) → Prop
  | [] => True
  | (_, v) :: rest => NamesInValue names v ∧ NamesInFields names rest

end

mutual

theorem value_roundtrip {names : ModuleNames} (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (v : FullVal) (named : NamesInValue names v) :
    value (backward names) (value (forward names) v) = v := by
  cases v with
  | cons x xs =>
    exact congrArg₂ FullVal.cons (value_roundtrip unique x named.1) (value_roundtrip unique xs named.2)
  | tuple vs => exact congrArg FullVal.tuple (values_roundtrip unique vs named)
  | map entries => exact congrArg FullVal.map (bindings_roundtrip unique entries named)
  | fn target env =>
    cases target with
    | legacy => exact congrArg (FullVal.fn _) (values_roundtrip unique env named)
    | exported => exact congrArg (FullVal.fn _) (values_roundtrip unique env named)
    | «local» m i arity =>
      obtain ⟨⟨id, found⟩, captures⟩ := named
      simp only [value, funRef, backward_forward found (unique m), values_roundtrip unique env captures]
  | record m n visible data => exact congrArg (FullVal.record m n visible) (fields_roundtrip unique data named)
  | rawStacktrace cls stk => exact congrArg (FullVal.rawStacktrace cls) (value_roundtrip unique stk named)
  | _ => rfl

theorem values_roundtrip {names : ModuleNames} (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (vs : List FullVal) (named : NamesInValues names vs) :
    values (backward names) (values (forward names) vs) = vs := by
  cases vs with
  | nil => rfl
  | cons head rest =>
    exact congrArg₂ List.cons (value_roundtrip unique head named.1) (values_roundtrip unique rest named.2)

theorem bindings_roundtrip {names : ModuleNames} (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (entries : List (FullVal × FullVal)) (named : NamesInBindings names entries) :
    bindings (backward names) (bindings (forward names) entries) = entries := by
  cases entries with
  | nil => rfl
  | cons row rest =>
    obtain ⟨key, result⟩ := row
    exact congrArg₂ List.cons (Prod.ext (value_roundtrip unique key named.1) (value_roundtrip unique result named.2.1))
      (bindings_roundtrip unique rest named.2.2)

theorem fields_roundtrip {names : ModuleNames} (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (data : List (Nat × FullVal)) (named : NamesInFields names data) :
    fields (backward names) (fields (forward names) data) = data := by
  cases data with
  | nil => rfl
  | cons row rest =>
    obtain ⟨key, result⟩ := row
    exact congrArg₂ List.cons (Prod.ext rfl (value_roundtrip unique result named.1))
      (fields_roundtrip unique rest named.2)

end

/-- The partial bijection on values in the checked namespace. A pair must
round-trip, so a mapped closure cannot alias an unregistered identity. -/
structure ValueRelated (names : ModuleNames) (raw canonical : FullVal) : Prop where
  into : value (forward names) raw = canonical
  back : value (backward names) canonical = raw

theorem ValueRelated.of_registered {names : ModuleNames} {v : FullVal}
    (unique : ∀ m, ((names m).map Prod.snd).Nodup) (named : NamesInValue names v) :
    ValueRelated names v (value (forward names) v) :=
  ⟨rfl, value_roundtrip unique v named⟩

theorem ValueRelated.unique_right {names : ModuleNames} {raw left right : FullVal}
    (a : ValueRelated names raw left) (b : ValueRelated names raw right) : left = right :=
  a.into.symm.trans b.into

theorem ValueRelated.unique_left {names : ModuleNames} {left right canonical : FullVal}
    (a : ValueRelated names left canonical) (b : ValueRelated names right canonical) : left = right :=
  a.back.symm.trans b.back

theorem ValueRelated.closure {names : ModuleNames} {m i id arity : Nat} {raw canonical : List FullVal}
    (named : (names m).lookup i = some id) (unique : ((names m).map Prod.snd).Nodup)
    (toValues : values (forward names) raw = canonical)
    (fromValues : values (backward names) canonical = raw) :
    ValueRelated names (.fn (.local m i arity) raw) (.fn (.local m id arity) canonical) := by
  exact ⟨by simp [value, funRef, forward, named, toValues],
    by simp [value, funRef, backward, inverse_name named unique, fromValues]⟩

def exception (rename : Rename) (e : Exception) : Exception :=
  ⟨e.cls, value rename e.reason, value rename e.stacktrace⟩

def bifOutcome (rename : Rename) : BifOutcome → BifOutcome
  | .returned v => .returned (value rename v)
  | .raised e => .raised (exception rename e)

def event (rename : Rename) : Event → Event
  | .evBif caller m f args received => .evBif caller m f (values rename args) (bifOutcome rename received)
  | .evApply m f args => .evApply m f (values rename args)
  | .evFunCall target args => .evFunCall (funRef rename target) (values rename args)
  | .evSend sender dest msg => .evSend sender (value rename dest) (value rename msg)
  | .evRecv recipient msg => .evRecv recipient (value rename msg)
  | .evExit e => .evExit (exception rename e)
  | .evReturn v => .evReturn (value rename v)
  | .evGcSafepoint words => .evGcSafepoint words
  | .evYield => .evYield

def trace (rename : Rename) (events : Trace) : Trace := events.map (event rename)

theorem trace_visible (rename : Rename) (events : Trace) :
    BeamcProofs.Opt.FullPassSound.eraseInternalEvents (trace rename events) =
      trace rename (BeamcProofs.Opt.FullPassSound.eraseInternalEvents events) := by
  induction events with
  | nil => rfl
  | cons emitted rest ih =>
    cases emitted <;> simp_all [trace, event, BeamcProofs.Opt.FullPassSound.eraseInternalEvents]

def regs (rename : Rename) (r : RegFile) : RegFile := fun slot => (r slot).map (value rename)

def frame (rename : Rename) (f : Frame) : Frame :=
  { f with regs := regs rename f.regs, caught := f.caught.map fun (handler, e) =>
      (handler, exception rename e) }

def continuation (rename : Rename) (c : Continuation) : Continuation :=
  { c with frame := frame rename c.frame }

def message (rename : Rename) (msg : Message) : Message := { msg with value := value rename msg.value }

def mailbox (rename : Rename) (mb : Mailbox) : Mailbox :=
  { mb with messages := mb.messages.map (message rename), peeked := mb.peeked.map (message rename) }

def processWith (rename : Rename) (worldMap : World → World) (p : Process World) : Process World :=
  { p with mailbox := mailbox rename p.mailbox, world := worldMap p.world }

abbrev process (rename : Rename) (p : Process World) : Process World := processWith rename id p

def stateWith (rename : Rename) (worldMap : World → World) (s : State World) : State World :=
  ⟨frame rename s.frame, s.stack.map (continuation rename), processWith rename worldMap s.process⟩

abbrev state (rename : Rename) (s : State World) : State World := stateWith rename id s

structure StatesRelated (names : ModuleNames) (raw canonical : State World) : Prop where
  into : state (forward names) raw = canonical
  back : state (backward names) canonical = raw

private def ExceptionNames (names : ModuleNames) (e : Exception) : Prop :=
  NamesInValue names e.reason ∧ NamesInValue names e.stacktrace

def FrameNames (names : ModuleNames) (f : Frame) : Prop :=
  (∀ slot v, f.regs slot = some v → NamesInValue names v) ∧
    (∀ handler e, f.caught = some (handler, e) → ExceptionNames names e)

def StateNames (names : ModuleNames) (s : State World) : Prop :=
  FrameNames names s.frame ∧
    (∀ saved ∈ s.stack, FrameNames names saved.frame) ∧
    (∀ msg ∈ s.process.mailbox.messages, NamesInValue names msg.value) ∧
    (∀ msg, s.process.mailbox.peeked = some msg → NamesInValue names msg.value)

private theorem exception_roundtrip {names : ModuleNames}
    (unique : ∀ m, ((names m).map Prod.snd).Nodup) (e : Exception) (named : ExceptionNames names e) :
    exception (backward names) (exception (forward names) e) = e := by
  obtain ⟨cls, reason, stk⟩ := e
  simp only [exception, value_roundtrip unique reason named.1, value_roundtrip unique stk named.2]

private theorem frame_roundtrip {names : ModuleNames}
    (unique : ∀ m, ((names m).map Prod.snd).Nodup) (f : Frame) (named : FrameNames names f) :
    frame (backward names) (frame (forward names) f) = f := by
  have registers : regs (backward names) (regs (forward names) f.regs) = f.regs := by
    funext slot
    cases read : f.regs slot with
    | none => simp only [regs, read, Option.map_none]
    | some v => simp only [regs, read, Option.map_some, value_roundtrip unique v (named.1 slot v read)]
  have caught : ((f.caught.map fun (h, e) => (h, exception (forward names) e)).map
      fun (h, e) => (h, exception (backward names) e)) = f.caught := by
    cases read : f.caught with
    | none => rfl
    | some pending =>
      obtain ⟨handler, e⟩ := pending
      simp only [Option.map_some, exception_roundtrip unique e (named.2 handler e read)]
  cases f
  simp only [frame, registers, caught]

private theorem map_restore {α : Type} {encode decode : α → α} (items : List α)
    (restore : ∀ item ∈ items, decode (encode item) = item) :
    (items.map encode).map decode = items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.map_cons, restore item List.mem_cons_self, ih (fun next member =>
      restore next (List.mem_cons_of_mem _ member))]

theorem StatesRelated.of_registered {names : ModuleNames} {s : State World}
    (unique : ∀ m, ((names m).map Prod.snd).Nodup) (named : StateNames names s) :
    StatesRelated names s (state (forward names) s) := by
  refine ⟨rfl, ?_⟩
  have stack : (s.stack.map (continuation (forward names))).map (continuation (backward names)) = s.stack :=
    map_restore _ (fun saved member => by
      cases saved
      simp only [continuation, frame_roundtrip unique _ (named.2.1 _ member)])
  have restoreMessage (msg : Message) (ok : NamesInValue names msg.value) :
      message (backward names) (message (forward names) msg) = msg := by
    cases msg
    simp only [message, value_roundtrip unique _ ok]
  have messages : (s.process.mailbox.messages.map (message (forward names))).map
      (message (backward names)) = s.process.mailbox.messages :=
    map_restore _ (fun msg member => restoreMessage msg (named.2.2.1 msg member))
  have peeked : (s.process.mailbox.peeked.map (message (forward names))).map
      (message (backward names)) = s.process.mailbox.peeked := by
    cases read : s.process.mailbox.peeked with
    | none => rfl
    | some msg => simp only [Option.map_some, restoreMessage msg (named.2.2.2 msg read)]
  have inbox : mailbox (backward names) (mailbox (forward names) s.process.mailbox) = s.process.mailbox := by
    simp only [mailbox, messages, peeked]
  have proc : process (backward names) (process (forward names) s.process) = s.process := by
    simp only [process, processWith, inbox, id_eq]
  cases s
  simp only [state, stateWith, frame_roundtrip unique _ named.1, stack, proc]

theorem StatesRelated.unique_left {names : ModuleNames} {raw other canonical : State World}
    (a : StatesRelated names raw canonical) (b : StatesRelated names other canonical) : raw = other :=
  a.back.symm.trans b.back

theorem StatesRelated.unique_right {names : ModuleNames} {raw canonical other : State World}
    (a : StatesRelated names raw canonical) (b : StatesRelated names raw other) : canonical = other :=
  a.into.symm.trans b.into

def final (rename : Rename) : Final → Final
  | .returned v => .returned (value rename v)
  | .exited e => .exited (exception rename e)

def outcomeWith (rename : Rename) (worldMap : World → World) : TracedStep (State World) → TracedStep (State World)
  | .next events s => .next (trace rename events) (stateWith rename worldMap s)
  | .done events result => .done (trace rename events) (final rename result)
  | .blocked events s => .blocked (trace rename events) (stateWith rename worldMap s)
  | .stuck => .stuck

abbrev outcome (rename : Rename) (step : TracedStep (State World)) : TracedStep (State World) :=
  outcomeWith rename id step

theorem prepend (rename : Rename) (events : Trace) (step : TracedStep (State World))
    {worldMap : World → World} :
    outcomeWith rename worldMap (step.prepend events) =
      (outcomeWith rename worldMap step).prepend (trace rename events) := by
  cases step <;> simp [TracedStep.prepend, outcomeWith, trace, List.map_append]

end BeamcProofs.Sim.BeamToSsa.LiftRename
