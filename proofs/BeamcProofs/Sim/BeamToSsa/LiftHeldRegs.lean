import BeamcProofs.Sim.BeamToSsa.LiftGuard

/-! # A register invariant of the source machine

`Held point regs` is any fact about a frame's registers at a program point. This file proves that a step of the
source machine keeps it in the running frame and in every saved caller, given what each instruction owes at its
own points (`Owes`): the points it falls through or jumps to, its handler, and the registers a call writes on
return. Handlers and function entries are entered with registers nothing is known about, so there the fact must
hold of any registers (`Free`). A frame with a caught exception stands at such a point until `try_case` or
`catch_end` takes the exception.

The proofs follow `FullMachine.plain_*`, operation by operation. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHeldRegs

open BeamcCore.Opt beamc_core Spec FullMachine

variable {World : Type} (Held : Point → RegFile → Prop)

/-- The fact holds at `point` whatever the registers are. -/
def Free (point : Point) : Prop := ∀ regs, Held point regs

/-- A saved caller: it resumes with the fact once the call's results are written, and its handlers are free. -/
structure SavedHeld (saved : Continuation) : Prop where
  clear : saved.frame.caught = none
  plain : saved.callHandler = none
  handlers : ∀ h ∈ saved.frame.handlers, Free Held ⟨saved.frame.point.modAtom, h.target⟩
  resumes : ∀ values regs, saved.frame.regs.writeMany (saved.workerDsts.getD [saved.dst]) values = some regs →
    Held saved.frame.point regs

/-- The frames around the running registers: free handlers, and every caller resumes with the fact. -/
structure Frames (s : State World) : Prop where
  handlers : ∀ h ∈ s.frame.handlers, Free Held ⟨s.frame.point.modAtom, h.target⟩
  stack : ∀ saved ∈ s.stack, SavedHeld Held saved

/-- `Frames` in a state with nothing caught. -/
structure Around (s : State World) : Prop extends Frames Held s where
  clear : s.frame.caught = none

/-- The invariant: the running frame's registers have the fact, and a pending exception stands at a free point. -/
structure StateHeld (s : State World) : Prop extends Frames Held s where
  regs : Held s.frame.point s.frame.regs
  caught : s.frame.caught ≠ none → Free Held s.frame.point

/-- A result whose continuing (or blocked, later resumed) state has the invariant. -/
def ResultHeld : TracedStep (State World) → Prop
  | .next _ t => StateHeld Held t
  | .blocked _ t => StateHeld Held t
  | _ => True

variable {Held}

theorem ResultHeld.prepend (trace : Trace) (result : TracedStep (State World)) :
    ResultHeld Held (result.prepend trace) ↔ ResultHeld Held result := by
  cases result <;> rfl

theorem Around.charge {s : State World} (around : Around Held s) (runtime : Runtime World) (cost : Nat) :
    Around Held (s.charge runtime cost).2 := by
  unfold State.charge
  split
  exact ⟨⟨around.handlers, around.stack⟩, around.clear⟩

theorem Around.process {s : State World} (around : Around Held s) (process : Process World) :
    Around Held { s with process } := ⟨⟨around.handlers, around.stack⟩, around.clear⟩

theorem charge_frame (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.frame = s.frame := by
  unfold State.charge
  split
  rfl

theorem held_unwind (process : Process World) (exc : Exception) (stack : List Continuation) :
    ∀ (frame : Frame), (∀ h ∈ frame.handlers, Free Held ⟨frame.point.modAtom, h.target⟩) →
      (∀ saved ∈ stack, SavedHeld Held saved) →
      ResultHeld Held (unwind process exc frame stack : TracedStep (State World)) := by
  induction stack with
  | nil =>
    intro frame handlers saved
    rw [unwind.eq_def]
    dsimp only
    split
    · rename_i handler rest shape
      refine ⟨⟨fun h member => handlers h ?_, saved⟩, handlers handler ?_ _, fun _ => handlers handler ?_⟩
      · rw [shape]; exact List.mem_cons_of_mem _ member
      · rw [shape]; exact List.mem_cons_self
      · rw [shape]; exact List.mem_cons_self
    · trivial
  | cons caller rest ih =>
    intro frame handlers saved
    rw [unwind.eq_def]
    dsimp only
    split
    · rename_i handler others shape
      refine ⟨⟨fun h member => handlers h ?_, saved⟩, handlers handler ?_ _, fun _ => handlers handler ?_⟩
      · rw [shape]; exact List.mem_cons_of_mem _ member
      · rw [shape]; exact List.mem_cons_self
      · rw [shape]; exact List.mem_cons_self
    · have first := saved caller List.mem_cons_self
      simp only [first.plain]
      exact ih caller.frame first.handlers fun k member => saved k (List.mem_cons_of_mem _ member)

theorem held_raise {s : State World} (around : Around Held s) (exc : Exception) :
    ResultHeld Held (s.raise exc) :=
  held_unwind s.process exc s.stack s.frame around.handlers around.stack

/-- A jump keeps the registers and a pending exception, whose point must be free again. -/
theorem held_jump_any {s : State World} (frames : Frames Held s) (runtime : Runtime World) {target : Nat}
    (held : Held ⟨s.frame.point.modAtom, target⟩ s.frame.regs)
    (caught : s.frame.caught ≠ none → Free Held ⟨s.frame.point.modAtom, target⟩) :
    ResultHeld Held (jump runtime s target) := by
  unfold jump
  split
  · split
    rename_i tr next charged
    have nextIs : next = (s.charge runtime 1).2 := by rw [charged]
    subst nextIs
    have frame := charge_frame runtime s 1
    have stack : (s.charge runtime 1).2.stack = s.stack := by
      unfold State.charge
      split
      rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro h member
      have free := frames.handlers h (by rw [← frame]; exact member)
      show Free Held ⟨(s.charge runtime 1).2.frame.point.modAtom, h.target⟩
      rw [frame]
      exact free
    · intro saved member
      exact frames.stack saved (by rw [← stack]; exact member)
    · show Held ⟨(s.charge runtime 1).2.frame.point.modAtom, target⟩ (s.charge runtime 1).2.frame.regs
      rw [frame]
      exact held
    · intro pending
      have pending : (s.charge runtime 1).2.frame.caught ≠ none := pending
      show Free Held ⟨(s.charge runtime 1).2.frame.point.modAtom, target⟩
      rw [frame] at pending ⊢
      exact caught pending
  · exact ⟨⟨frames.handlers, frames.stack⟩, held, caught⟩

theorem held_jump {s : State World} (around : Around Held s) (runtime : Runtime World) {target : Nat}
    (held : Held ⟨s.frame.point.modAtom, target⟩ s.frame.regs) : ResultHeld Held (jump runtime s target) :=
  held_jump_any around.toFrames runtime held fun pending => absurd around.clear pending

/-- The point after the running instruction. -/
def nextPoint (s : State World) : Point := ⟨s.frame.point.modAtom, s.frame.point.pc + 1⟩

theorem held_pushHandler {s : State World} (around : Around Held s) {slot target : Nat} {kind : HandlerKind}
    (free : Free Held ⟨s.frame.point.modAtom, target⟩) (held : Held (nextPoint s) s.frame.regs) :
    ResultHeld Held (pushHandler s slot target kind) := by
  refine ⟨⟨fun h member => ?_, around.stack⟩, held, fun pending => absurd around.clear pending⟩
  rcases List.mem_cons.mp member with rfl | old
  · exact free
  · exact around.handlers h old

theorem held_popHandler {s : State World} (around : Around Held s) {slot : Nat} {kind : HandlerKind}
    (held : Held (nextPoint s) s.frame.regs) : ResultHeld Held (popHandler s slot kind) := by
  unfold popHandler
  split
  · rename_i handler rest shape
    split
    · exact ⟨⟨fun h member => around.handlers h (by rw [shape]; exact List.mem_cons_of_mem _ member),
        around.stack⟩, held, fun pending => absurd around.clear pending⟩
    · trivial
  · trivial

theorem held_tryCase {s : State World} (frames : Frames Held s) {slot : Nat}
    (held : ∀ a b c, Held (nextPoint s) (((s.frame.regs.write 0 a).write 1 b).write 2 c)) :
    ResultHeld Held (tryCase s slot) := by
  unfold tryCase
  split
  · split
    · exact ⟨⟨frames.handlers, frames.stack⟩, held _ _ _, fun pending => (pending rfl).elim⟩
    · trivial
  · trivial

theorem held_catchEnd {s : State World} (frames : Frames Held s) (runtime : Runtime World) {slot : Nat}
    (held : Held (nextPoint s) s.frame.regs)
    (caught : s.frame.caught ≠ none → ∀ a, Held (nextPoint s) (s.frame.regs.write 0 a)) :
    ResultHeld Held (catchEnd runtime s slot) := by
  unfold catchEnd
  split
  · rename_i pending
    split
    · exact ⟨⟨frames.handlers, frames.stack⟩, caught (by rw [pending]; simp) _, fun pending => (pending rfl).elim⟩
    · trivial
  · rename_i clear
    exact held_popHandler ⟨frames, clear⟩ held

theorem held_returnValues {s : State World} (around : Around Held s) (values : List FullVal) :
    ResultHeld Held (returnValues s values) := by
  unfold returnValues
  split
  · split <;> trivial
  · rename_i caller rest shape
    have first := around.stack caller (by rw [shape]; exact List.mem_cons_self)
    split
    · rename_i regs written
      exact ⟨⟨first.handlers, fun k member => around.stack k (by rw [shape]; exact List.mem_cons_of_mem _ member)⟩,
        first.resumes values regs written, fun pending => absurd first.clear pending⟩
    · trivial

/-- What a call owes its own frame: with its results written, the fact holds after it. -/
def Returns (Held : Point → RegFile → Prop) (s : State World) (mode : CallMode) : Prop :=
  mode = .tail ∨ ∀ values regs, s.frame.regs.writeMany mode.writes values = some regs → Held (nextPoint s) regs

theorem Returns.charge {s : State World} {mode : CallMode} (returns : Returns Held s mode)
    (runtime : Runtime World) (cost : Nat) : Returns Held (s.charge runtime cost).2 mode := by
  unfold Returns nextPoint at *
  rw [charge_frame]
  exact returns

theorem held_enterCall {s : State World} (around : Around Held s) {point : Point} (args : List FullVal)
    {mode : CallMode} (returns : Returns Held s mode) (free : Free Held point) :
    ResultHeld Held (enterCall s point args mode) := by
  refine ⟨⟨fun h member => (by cases member), ?_⟩, free _, fun pending => (pending rfl).elim⟩
  cases mode with
  | tail => exact around.stack
  | keep dst =>
    intro k member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨around.clear, rfl, around.handlers, fun values regs written =>
        (returns.resolve_left (by simp)) values regs written⟩
    · exact around.stack k rest
  | keepMany dsts =>
    intro k member
    rcases List.mem_cons.mp member with rfl | rest
    · exact ⟨around.clear, rfl, around.handlers, fun values regs written =>
        (returns.resolve_left (by simp)) values regs written⟩
    · exact around.stack k rest

theorem held_callLocal {s : State World} (around : Around Held s) (runtime : Runtime World) {pc : Nat}
    (args : List FullVal) {mode : CallMode} (returns : Returns Held s mode)
    (free : Free Held ⟨s.frame.point.modAtom, pc⟩) : ResultHeld Held (callLocal runtime s pc args mode) := by
  unfold callLocal
  split
  rename_i tr next charged
  have nextIs : next = (s.charge runtime 1).2 := by rw [charged]
  subst nextIs
  rw [ResultHeld.prepend]
  refine held_enterCall (around.charge runtime 1) args (returns.charge runtime 1) ?_
  show Free Held ⟨(s.charge runtime 1).2.frame.point.modAtom, pc⟩
  rw [charge_frame]
  exact free

theorem held_returnCall {s : State World} (around : Around Held s) {mode : CallMode} (val : FullVal)
    (returns : Returns Held s mode) : ResultHeld Held (returnCall s mode val) := by
  unfold returnCall
  split
  · exact held_returnValues around [val]
  · exact ⟨⟨around.handlers, around.stack⟩, (returns.resolve_left (by simp)) [val] _ rfl,
      fun pending => absurd around.clear pending⟩
  · exact ⟨⟨around.handlers, around.stack⟩, (returns.resolve_left (by simp)) [val] _ rfl,
      fun pending => absurd around.clear pending⟩
  · trivial

/-- Every function the tables name is entered free. -/
structure TablesFree (Held : Point → RegFile → Prop) (exports : Exports) (funs : FunEntries) : Prop where
  exported : ∀ m f a pc, exports m f a = .function pc → Free Held ⟨m, pc⟩
  closures : ∀ m i entry, funs m i = some entry → Free Held ⟨m, entry.pc⟩

theorem nif_tables : TablesFree Held nifExports nifFuns :=
  ⟨fun _ _ _ _ run => Export.noConfusion run, fun _ _ _ run => by simp [nifFuns] at run⟩

variable {exports : Exports} {funs : FunEntries}

theorem held_invokeResolved {s : State World} (around : Around Held s) (tables : TablesFree Held exports funs)
    (runtime : Runtime World) (modAtom funAtom : Nat) (args : List FullVal) {mode : CallMode}
    (returns : Returns Held s mode) :
    ResultHeld Held (invokeResolved runtime exports s modAtom funAtom args mode) := by
  unfold invokeResolved
  split
  · rename_i pc found
    exact held_enterCall around args returns (tables.exported _ _ _ pc found)
  · split
    rename_i outcome process trace _
    rw [ResultHeld.prepend]
    have around' : Around Held { s with process } := around.process process
    split
    · exact held_returnCall around' _ returns
    · exact held_raise around' _
  · exact held_raise around _

theorem held_enterLocalFun {s : State World} (around : Around Held s) (tables : TablesFree Held exports funs)
    (runtime : Runtime World) (funVal : FullVal) (modAtom index arity : Nat) (captures args : List FullVal)
    {mode : CallMode} (returns : Returns Held s mode) :
    ResultHeld Held (enterLocalFun runtime funs s funVal modAtom index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact held_raise around _
  · split
    · rename_i entry found
      split
      · exact held_enterCall around _ returns (tables.closures _ _ entry found)
      · exact held_raise around _
    · exact held_raise around _

theorem held_invokeExport {s : State World} (around : Around Held s) (tables : TablesFree Held exports funs)
    (runtime : Runtime World) (modAtom funAtom : Nat) (args : List FullVal) {mode : CallMode}
    (returns : Returns Held s mode) :
    ResultHeld Held (invokeExport runtime exports funs s modAtom funAtom args mode) := by
  cases applied : runtime.isApply modAtom funAtom args.length with
  | false =>
    rw [invokeExport_of_not_apply runtime exports funs s mode applied]
    exact held_invokeResolved around tables runtime _ _ args returns
  | true =>
    rw [invokeExport_of_apply runtime exports funs s mode applied]
    split
    · rw [ResultHeld.prepend, ResultHeld.prepend]
      exact held_invokeResolved (around.charge runtime _) tables runtime _ _ _ (returns.charge runtime _)
    · rw [ResultHeld.prepend, ResultHeld.prepend]
      exact held_enterLocalFun (around.charge runtime _) tables runtime _ _ _ _ _ _ (returns.charge runtime _)
    · rw [ResultHeld.prepend, ResultHeld.prepend]
      exact held_raise (around.charge runtime _) _

theorem held_callExt {s : State World} (around : Around Held s) (tables : TablesFree Held exports funs)
    (runtime : Runtime World) (modAtom funAtom : Nat) (args : List FullVal) {mode : CallMode}
    (returns : Returns Held s mode) :
    ResultHeld Held (callExt runtime exports funs s modAtom funAtom args mode) := by
  unfold callExt
  split
  rename_i tr next charged
  have nextIs : next = (s.charge runtime 1).2 := by rw [charged]
  subst nextIs
  rw [ResultHeld.prepend]
  exact held_invokeExport (around.charge runtime 1) tables runtime _ _ args (returns.charge runtime 1)

theorem held_apply {s : State World} (around : Around Held s) (tables : TablesFree Held exports funs)
    (runtime : Runtime World) (modVal funVal : FullVal) (args : List FullVal) {mode : CallMode}
    (returns : Returns Held s mode) :
    ResultHeld Held (apply runtime exports funs s modVal funVal args mode) := by
  unfold apply
  split
  rename_i tr next charged
  have nextIs : next = (s.charge runtime 1).2 := by rw [charged]
  subst nextIs
  rw [ResultHeld.prepend]
  split
  · rw [ResultHeld.prepend]
    exact held_invokeExport (around.charge runtime 1) tables runtime _ _ args (returns.charge runtime 1)
  · exact held_raise (around.charge runtime 1) _

theorem held_callFun {s : State World} (around : Around Held s) (tables : TablesFree Held exports funs)
    (runtime : Runtime World) (funVal : FullVal) (args : List FullVal) {mode : CallMode}
    (returns : Returns Held s mode) : ResultHeld Held (callFun runtime exports funs s funVal args mode) := by
  unfold callFun
  split
  rename_i tr next charged
  have nextIs : next = (s.charge runtime 1).2 := by rw [charged]
  subst nextIs
  have around' := around.charge runtime 1
  have returns' := returns.charge runtime 1
  rw [ResultHeld.prepend]
  split
  · rw [ResultHeld.prepend]
    split
    · split
      · exact held_raise around' _
      · split
        · rename_i entry found
          split
          · exact held_enterCall around' _ returns' (tables.closures _ _ entry found)
          · exact held_raise around' _
        · exact held_raise around' _
    · split
      · exact held_invokeExport around' tables runtime _ _ args returns'
      · exact held_raise around' _
    · exact held_raise around' _
  · exact held_raise around' _

theorem timeoutValue_infinity (runtime : Runtime World) :
    timeoutValue runtime (.atom runtime.infinityAtom) = some none := by
  simp [timeoutValue]

/-- A wait keeps the fact; without a timeout it never falls through. A blocked wait stands where it is. -/
theorem held_waitTimeout {s : State World} (around : Around Held s) (here : Held s.frame.point s.frame.regs)
    (runtime : Runtime World) {resume : Nat}
    (timeout : FullVal) (held : timeoutValue runtime timeout ≠ some none → Held (nextPoint s) s.frame.regs)
    (resumed : Held ⟨s.frame.point.modAtom, resume⟩ s.frame.regs) :
    ResultHeld Held (waitTimeout runtime s resume timeout) := by
  have around' : ∀ process : Process World, Around Held { s with process } := around.process
  unfold waitTimeout
  split
  · exact held_raise (around' _) _
  · rename_i duration value
    split
    · rename_i zero
      have falls := held (by rw [value, zero]; simp)
      exact ⟨⟨around.handlers, around.stack⟩, falls, fun pending => absurd around.clear pending⟩
    · split
      split
      · rw [ResultHeld.prepend]
        exact held_jump (s := { s with process := _ }) (around' _) runtime resumed
      · split
        · rename_i finite
          have falls := held (by rw [value]; intro same; rw [Option.some.inj same] at finite; cases finite)
          exact ⟨⟨around.handlers, around.stack⟩, falls, fun pending => absurd around.clear pending⟩
        · exact ⟨⟨around.handlers, around.stack⟩, here, fun pending => absurd around.clear pending⟩
      · exact ⟨⟨around.handlers, around.stack⟩, here, fun pending => absurd around.clear pending⟩

/-! ## One instruction -/

/-- **What an instruction of the reference machine owes** at its own points, from registers with the fact. -/
def Owes (Held : Point → RegFile → Prop) (runtime : Runtime World) (s : State World) : FullBeam.Instr → Prop
  | .exec op args dsts fail =>
    (∀ values results process trace regs, args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      op.eval runtime s.currentModule s.process values = .values results process trace →
      s.frame.regs.writeMany dsts results = some regs → Held (nextPoint s) regs) ∧
    ∀ values exc process trace target, args.mapM (FullBeam.Src.read s.frame.regs) = some values →
      op.eval runtime s.currentModule s.process values = .failed exc process trace →
      fail = some target → Held ⟨s.frame.point.modAtom, target⟩ s.frame.regs
  | .jump target => Held ⟨s.frame.point.modAtom, target⟩ s.frame.regs
  | .tryEnter _ target | .catchEnter _ target =>
    Free Held ⟨s.frame.point.modAtom, target⟩ ∧ Held (nextPoint s) s.frame.regs
  | .tryEnd _ | .redsCheck _ | .nifStart _ _ _ => Held (nextPoint s) s.frame.regs
  | .tryCase _ => ∀ a b c, Held (nextPoint s) (((s.frame.regs.write 0 a).write 1 b).write 2 c)
  | .catchEnd _ => Held (nextPoint s) s.frame.regs ∧
    (s.frame.caught ≠ none → ∀ a, Held (nextPoint s) (s.frame.regs.write 0 a))
  | .tryCaseEnd _ | .raise _ _ _ | .ret _ => True
  | .callLocal target _ mode => Free Held ⟨s.frame.point.modAtom, target⟩ ∧ Returns Held s mode
  | .callExt _ _ _ mode | .callFun _ _ mode | .apply _ _ _ mode => Returns Held s mode
  | .waitTimeout resume _ =>
    Held (nextPoint s) s.frame.regs ∧ Held ⟨s.frame.point.modAtom, resume⟩ s.frame.regs
  | .wait resume => Held ⟨s.frame.point.modAtom, resume⟩ s.frame.regs

theorem held_exec {s : State World} (around : Around Held s) (here : Held s.frame.point s.frame.regs)
    (runtime : Runtime World) (p : FullBeam.Program)
    (tables : TablesFree Held p.exports p.funs) (ins : FullBeam.Instr) (owes : Owes Held runtime s ins) :
    ResultHeld Held (FullBeam.exec runtime p s ins) := by
  cases ins with
  | exec op args dsts fail =>
    simp only [FullBeam.exec]
    split
    · trivial
    · rename_i values read
      split
      · trivial
      · rename_i results process trace ran
        split
        · trivial
        · rename_i regs written
          exact ⟨⟨around.handlers, around.stack⟩, owes.1 values results process trace regs read ran written,
            fun pending => absurd around.clear pending⟩
      · rename_i exc process trace ran
        rw [ResultHeld.prepend]
        have around' : Around Held { s with process } := around.process process
        split
        · exact held_jump around' runtime (owes.2 values exc process trace _ read ran rfl)
        · exact held_raise around' _
  | jump target => exact held_jump around runtime owes
  | tryEnter slot target => exact held_pushHandler around owes.1 owes.2
  | tryEnd slot => exact held_popHandler around owes
  | tryCase slot => exact held_tryCase around.toFrames owes
  | tryCaseEnd arg =>
    simp only [FullBeam.exec]
    split
    · exact held_raise around _
    · trivial
  | catchEnter slot target => exact held_pushHandler around owes.1 owes.2
  | catchEnd slot => exact held_catchEnd around.toFrames runtime owes.1 owes.2
  | raise cls reason stacktrace =>
    simp only [FullBeam.exec]
    split
    · exact held_raise around _
    · trivial
  | callLocal target args mode =>
    simp only [FullBeam.exec]
    split
    · exact held_callLocal around runtime _ owes.2 owes.1
    · trivial
  | callExt modAtom funAtom args mode =>
    simp only [FullBeam.exec]
    split
    · exact held_callExt around tables runtime _ _ _ owes
    · trivial
  | callFun funArg args mode =>
    simp only [FullBeam.exec]
    split
    · exact held_callFun around tables runtime _ _ owes
    · trivial
  | apply modArg funArg args mode =>
    simp only [FullBeam.exec]
    split
    · exact held_apply around tables runtime _ _ _ owes
    · trivial
  | waitTimeout resume timeout =>
    simp only [FullBeam.exec]
    split
    · exact held_waitTimeout around here runtime _ (fun _ => owes.1) owes.2
    · trivial
  | wait resume =>
    exact held_waitTimeout around here runtime _ (fun finite => absurd (timeoutValue_infinity runtime) finite) owes
  | redsCheck cost =>
    simp only [FullBeam.exec]
    have frame := charge_frame runtime s cost
    refine ⟨⟨fun h member => around.handlers h (by rw [← frame]; exact member),
      (around.charge runtime cost).stack⟩, ?_, fun pending => absurd (around.charge runtime cost).clear pending⟩
    show Held ⟨(s.charge runtime cost).2.frame.point.modAtom, (s.charge runtime cost).2.frame.point.pc + 1⟩
      (s.charge runtime cost).2.frame.regs
    rw [frame]
    exact owes
  | ret val =>
    simp only [FullBeam.exec]
    split
    · exact held_returnValues around _
    · trivial
  | nifStart modAtom funAtom args =>
    simp only [FullBeam.exec]
    split
    · split
      · split
        · exact held_apply around nif_tables runtime _ _ _ (.inl rfl)
        · trivial
      · trivial
    · exact ⟨⟨around.handlers, around.stack⟩, owes, fun pending => absurd around.clear pending⟩

/-- **What a source instruction owes**, the extended ones included. -/
def SourceOwes (Held : Point → RegFile → Prop) (runtime : Runtime World) (s : State World) :
    LiftGuard.SourceInstruction → Prop
  | .reference ins => Owes Held runtime s ins
  | .guard ins =>
    (∀ value, ins.subject.read s.frame.regs = some value → ins.guard.test value = true →
      Held (nextPoint s) s.frame.regs) ∧ Held ⟨s.frame.point.modAtom, ins.failure⟩ s.frame.regs
  | .data ins => ∀ results regs, s.frame.regs.writeMany ins.writes results = some regs → Held (nextPoint s) regs
  | .select ins => ∀ value cases', ins.readCases s.frame.regs = some cases' →
      Held ⟨s.frame.point.modAtom, LiftSsaExt.selectDestination ins.kind value cases' ins.fallback⟩ s.frame.regs
  | .raise _ | .missingClosure => True
  | .tailClosure _ _ => Returns Held s (if s.frame.handlers.isEmpty then .tail else .keep 0)
  | .trim ins => Held (nextPoint s) (ins.regs s.frame.regs)

theorem trim_target (ins : LiftGuard.SourceTrim) (h : Handler) : (ins.handler h).target = h.target := by
  unfold LiftGuard.SourceTrim.handler
  split <;> rfl

/-- A step from a state with nothing caught. -/
theorem held_clear_step {s : State World} (around : Around Held s) (here : Held s.frame.point s.frame.regs)
    (runtime : Runtime World)
    (program : LiftGuard.SourceProgram) (tables : TablesFree Held program.tables.exports program.tables.funs)
    (owes : ∀ ins, program.fetch s.frame.point = some ins → SourceOwes Held runtime s ins) :
    ResultHeld Held (LiftGuard.sourceStep runtime program s) := by
  cases program with
  | reference old =>
    simp only [LiftGuard.sourceStep, FullBeam.step]
    split
    · trivial
    · rename_i ins found
      have found' : (old.code s.frame.point.modAtom)[s.frame.point.pc]? = some ins := found
      exact held_exec around here runtime old tables ins (owes (.reference ins) (by
        simp only [LiftGuard.SourceProgram.fetch, found', Option.map_some]))
  | extended table code =>
    cases found : (code s.currentModule)[s.frame.point.pc]? with
    | none =>
      simp only [LiftGuard.sourceStep, found]
      trivial
    | some ins =>
      have owed := owes ins found
      simp only [LiftGuard.sourceStep, found]
      cases ins with
      | reference ins => exact held_exec around here runtime table tables ins owed
      | guard ins =>
        simp only [LiftGuard.SourceGuard.step]
        split
        · trivial
        · rename_i value read
          split
          · split
            · rename_i passed
              exact ⟨⟨around.handlers, around.stack⟩, owed.1 value read passed,
                fun pending => absurd around.clear pending⟩
            · exact held_jump around runtime owed.2
          · trivial
      | data ins =>
        simp only [LiftGuard.SourceData.step]
        split
        · rename_i regs run
          obtain ⟨_, _, run⟩ := Option.bind_eq_some_iff.mp run
          obtain ⟨results, _, written⟩ := Option.bind_eq_some_iff.mp run
          exact ⟨⟨around.handlers, around.stack⟩, owed results regs written,
            fun pending => absurd around.clear pending⟩
        · trivial
      | select ins =>
        simp only [LiftGuard.SourceSelect.step]
        split
        · rename_i value cases' _ read
          exact held_jump around runtime (owed value cases' read)
        · trivial
      | raise ins =>
        simp only [LiftGuard.SourceRaise.step]
        split
        · exact held_raise around _
        · trivial
      | missingClosure => trivial
      | tailClosure fn args =>
        exact held_exec around here runtime table tables _ owed
      | trim ins =>
        have clear : (ins.shift s.advance.frame).caught = none := by
          show s.frame.caught.map _ = none
          rw [around.clear]
          rfl
        refine ⟨⟨fun h member => ?_, around.stack⟩, owed, fun pending => absurd clear pending⟩
        obtain ⟨old, inside, rfl⟩ := List.mem_map.mp member
        have free := around.handlers old inside
        rw [← trim_target ins old] at free
        exact free

/-- What runs while an exception is pending: the handler's label, then `try_case` or `catch_end`. -/
def Pending (Held : Point → RegFile → Prop) (m : Nat) (ins : LiftGuard.SourceInstruction) : Prop :=
  (∃ slot, ins = .reference (.tryCase slot) ∨ ins = .reference (.catchEnd slot)) ∨
    ∃ target, ins = .reference (.jump target) ∧ Free Held ⟨m, target⟩

/-- **A step of the source machine keeps the fact** in the running frame and in every saved caller. -/
theorem held_step {s : State World} (held : StateHeld Held s) (runtime : Runtime World)
    (program : LiftGuard.SourceProgram) (tables : TablesFree Held program.tables.exports program.tables.funs)
    (owes : ∀ ins, program.fetch s.frame.point = some ins → SourceOwes Held runtime s ins)
    (pending : s.frame.caught ≠ none → ∀ ins, program.fetch s.frame.point = some ins →
      Pending Held s.frame.point.modAtom ins) :
    ResultHeld Held (LiftGuard.sourceStep runtime program s) := by
  by_cases clear : s.frame.caught = none
  · exact held_clear_step ⟨held.toFrames, clear⟩ held.regs runtime program tables owes
  · -- the three instructions that run with a pending exception
    have exec : ∀ (p : FullBeam.Program) (ins : FullBeam.Instr), Owes Held runtime s ins →
        Pending Held s.frame.point.modAtom (.reference ins) → ResultHeld Held (FullBeam.exec runtime p s ins) := by
      intro p ins owed runs
      rcases runs with ⟨slot, same | same⟩ | ⟨target, same, free⟩
      · cases same
        exact held_tryCase held.toFrames owed
      · cases same
        exact held_catchEnd held.toFrames runtime owed.1 owed.2
      · cases same
        exact held_jump_any held.toFrames runtime owed fun _ => free
    cases program with
    | reference old =>
      simp only [LiftGuard.sourceStep, FullBeam.step]
      split
      · trivial
      · rename_i ins found
        have found' : (old.code s.frame.point.modAtom)[s.frame.point.pc]? = some ins := found
        have fetched : (LiftGuard.SourceProgram.reference old).fetch s.frame.point = some (.reference ins) := by
          simp only [LiftGuard.SourceProgram.fetch, found', Option.map_some]
        exact exec old ins (owes _ fetched) (pending clear _ fetched)
    | extended table code =>
      cases found : (code s.currentModule)[s.frame.point.pc]? with
      | none =>
        simp only [LiftGuard.sourceStep, found]
        trivial
      | some ins =>
        have owed := owes ins found
        have runs := pending clear ins found
        obtain ⟨ref, rfl⟩ : ∃ ref, ins = .reference ref := by
          rcases runs with ⟨slot, same | same⟩ | ⟨target, same, _⟩
          · exact ⟨_, same⟩
          · exact ⟨_, same⟩
          · exact ⟨_, same⟩
        simp only [LiftGuard.sourceStep, found]
        exact exec table ref owed runs

end BeamcProofs.Sim.BeamToSsa.LiftHeldRegs
