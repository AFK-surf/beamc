import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Refine.Resumable

/-!
# A caught exception stands only at its handler's head (`CAUGHT-AT-HEAD`)

The source machine sets `Frame.caught` in one place: an unwind landing on a handler
(`FullMachine.unwind`), at the handler's target, the label the `try` / `catch` names. The
reference front end lowers that label to `jump (pc + 1)` and, under the fragment check
(`Fragment.HandlerHeads`), the next instruction is the handler's `try_case` / `catch_end`, which
clears `caught` (or is stuck). So in every state a run reaches, a caught exception stands on its
handler's label or on the instruction right after it (`CaughtAt`), and a frame at any other
instruction has nothing caught (`uncaught_of_fetch`).

`CaughtInv` is the state invariant: the current frame's caught exception stands at its handler's
head, every active handler (of the current frame and of every saved caller) has a head
(`HeadAt`), and saved callers have nothing caught and no protected-call record. A program in which
every `try` / `catch` names a head (`PushesHeaded`) keeps it at every step (`step_inv`), and the
initial state has it (`initial_inv`), so every state of a resumable run has it (`segment_inv`).

This is the general statement behind the `uncaught` premises of `BsMatchDispatch`
(`MatchPiecePlacement.command_step` / `continuing`), of
`LiftB0BifCaught.bif_caught_site`; the G4 families prove theirs from a clean entry (`Top/LiftCleanEntry`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftCaughtAtHead

open Spec FullMachine LiftGuard

variable {World : Type}

/-- The head of a handler whose target is `target` in module `m`: the target holds the lowered
label `jump (target + 1)`, and the next instruction is a `try_case` or a `catch_end`. -/
def HeadAt (program : SourceProgram) (m target : Nat) : Prop :=
  program.fetch ⟨m, target⟩ = some (.reference (.jump (target + 1))) ∧
    ∃ slot, program.fetch ⟨m, target + 1⟩ = some (.reference (.tryCase slot)) ∨
      program.fetch ⟨m, target + 1⟩ = some (.reference (.catchEnd slot))

/-- Every `try` / `catch` of the program names a handler head in its own module. -/
def PushesHeaded (program : SourceProgram) : Prop :=
  ∀ (point : Point) (slot target : Nat),
    (program.fetch point = some (.reference (.tryEnter slot target)) ∨
      program.fetch point = some (.reference (.catchEnter slot target))) →
    HeadAt program point.modAtom target

/-- Every active handler of a frame has a head in the frame's module. -/
def FrameHeaded (program : SourceProgram) (frame : Frame) : Prop :=
  ∀ handler ∈ frame.handlers, HeadAt program frame.point.modAtom handler.target

/-- A caught exception stands on its handler's label or on the instruction after it. -/
def CaughtAt (program : SourceProgram) (frame : Frame) : Prop :=
  ∀ handler exc, frame.caught = some (handler, exc) →
    (frame.point.pc = handler.target ∨ frame.point.pc = handler.target + 1) ∧
      HeadAt program frame.point.modAtom handler.target

/-- A saved caller: nothing caught, no protected-call record, its handlers headed. -/
def SavedClear (program : SourceProgram) (saved : Continuation) : Prop :=
  saved.frame.caught = none ∧ saved.callHandler = none ∧ FrameHeaded program saved.frame

/-- **The `CAUGHT-AT-HEAD` state invariant.** -/
structure CaughtInv (program : SourceProgram) (s : State World) : Prop where
  handlers : FrameHeaded program s.frame
  caught : CaughtAt program s.frame
  saved : ∀ k ∈ s.stack, SavedClear program k

/-- A result whose continuing (or blocked, later resumed) state keeps the invariant. -/
def InvResult (program : SourceProgram) : TracedStep (State World) → Prop
  | .next _ t => CaughtInv program t
  | .blocked _ t => CaughtInv program t
  | _ => True

theorem InvResult.prepend (program : SourceProgram) (trace : Trace)
    (result : TracedStep (State World)) :
    InvResult program (result.prepend trace) ↔ InvResult program result := by
  cases result <;> rfl

/-! ### Moving the invariant -/

/-- A state with the same stack, module and handlers and nothing caught keeps the invariant. -/
theorem CaughtInv.keep {program : SourceProgram} {s t : State World} (inv : CaughtInv program s)
    (stack : t.stack = s.stack) (module : t.frame.point.modAtom = s.frame.point.modAtom)
    (handlers : ∀ h ∈ t.frame.handlers, h ∈ s.frame.handlers) (clear : t.frame.caught = none) :
    CaughtInv program t where
  handlers h member := module ▸ inv.handlers h (handlers h member)
  caught h exc caught := by rw [clear] at caught; cases caught
  saved k member := inv.saved k (stack ▸ member)

theorem CaughtInv.same {program : SourceProgram} {s t : State World} {trace : Trace}
    (inv : CaughtInv program s) (clear : s.frame.caught = none) (stack : t.stack = s.stack)
    (module : t.frame.point.modAtom = s.frame.point.modAtom)
    (handlers : t.frame.handlers = s.frame.handlers) (caught : t.frame.caught = s.frame.caught) :
    InvResult program (.next trace t) :=
  inv.keep stack module (fun h member => handlers ▸ member) (caught.trans clear)

theorem charge_parts (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.frame = s.frame ∧ (s.charge runtime cost).2.stack = s.stack := by
  unfold State.charge
  exact ⟨rfl, rfl⟩

theorem CaughtInv.charge {program : SourceProgram} {s : State World} (inv : CaughtInv program s)
    (runtime : Runtime World) (cost : Nat) : CaughtInv program (s.charge runtime cost).2 := by
  obtain ⟨frame, stack⟩ := charge_parts runtime s cost
  exact ⟨frame ▸ inv.handlers, frame ▸ inv.caught, stack ▸ inv.saved⟩

theorem CaughtInv.process {program : SourceProgram} {s : State World} (inv : CaughtInv program s)
    (process : Process World) : CaughtInv program { s with process } :=
  ⟨inv.handlers, inv.caught, inv.saved⟩

theorem jump_inv (runtime : Runtime World) {program : SourceProgram} (s : State World)
    (target : Nat) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (jump runtime s target) := by
  unfold jump
  split
  · exact (inv.charge runtime 1).same (by rw [(charge_parts runtime s 1).1]; exact clear)
      rfl rfl rfl rfl
  · exact inv.same clear rfl rfl rfl rfl

/-- **An unwind lands on a headed handler.** From a frame whose handlers are headed over a stack of
clear callers, the landing frame's caught exception stands on its handler's label, and the
remaining handlers and callers are unchanged. -/
theorem unwind_inv {program : SourceProgram} (process : Process World) (exc : Exception) :
    ∀ (stack : List Continuation) (frame : Frame), FrameHeaded program frame →
      (∀ k ∈ stack, SavedClear program k) →
      InvResult program (unwind process exc frame stack : TracedStep (State World)) := by
  intro stack
  induction stack with
  | nil =>
    intro frame headed _
    rw [unwind.eq_def]
    dsimp only
    split
    · rename_i handler handlers active
      refine ⟨fun h member => ?_, fun h e caught => ?_, fun k member => (by cases member)⟩
      · exact headed h (by rw [active]; exact List.mem_cons_of_mem _ member)
      · simp only [Option.some.injEq, Prod.mk.injEq] at caught
        obtain ⟨rfl, rfl⟩ := caught
        exact ⟨.inl rfl, headed _ (by rw [active]; exact List.mem_cons_self ..)⟩
    · trivial
  | cons caller rest ih =>
    intro frame headed saved
    rw [unwind.eq_def]
    dsimp only
    split
    · rename_i handler handlers active
      refine ⟨fun h member => ?_, fun h e caught => ?_, saved⟩
      · exact headed h (by rw [active]; exact List.mem_cons_of_mem _ member)
      · simp only [Option.some.injEq, Prod.mk.injEq] at caught
        obtain ⟨rfl, rfl⟩ := caught
        exact ⟨.inl rfl, headed _ (by rw [active]; exact List.mem_cons_self ..)⟩
    · obtain ⟨_, plain, callerHeaded⟩ := saved caller (List.mem_cons_self ..)
      simp only [plain]
      exact ih caller.frame callerHeaded fun k member => saved k (List.mem_cons_of_mem _ member)

theorem raise_inv {program : SourceProgram} (s : State World) (exc : Exception)
    (inv : CaughtInv program s) : InvResult program (s.raise exc) :=
  unwind_inv s.process exc s.stack s.frame inv.handlers inv.saved

theorem pushHandler_inv {program : SourceProgram} (s : State World) (slot target : Nat)
    (kind : HandlerKind) (inv : CaughtInv program s) (clear : s.frame.caught = none)
    (head : HeadAt program s.frame.point.modAtom target) :
    InvResult program (pushHandler s slot target kind) := by
  refine ⟨fun h member => ?_, fun h e caught => ?_, inv.saved⟩
  · rcases List.mem_cons.mp member with rfl | old
    · exact head
    · exact inv.handlers h old
  · change s.frame.caught = some (h, e) at caught
    rw [clear] at caught
    cases caught

theorem popHandler_inv {program : SourceProgram} (s : State World) (slot : Nat)
    (kind : HandlerKind) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (popHandler s slot kind) := by
  unfold popHandler
  split
  · rename_i handler rest active
    split
    · exact inv.keep rfl rfl (fun h member => by rw [active]; exact List.mem_cons_of_mem _ member)
        clear
    · trivial
  · trivial

/-- `try_case` / `catch_end` on the exception their handler caught clear it. -/
theorem tryCase_inv {program : SourceProgram} (s : State World) (slot : Nat)
    (inv : CaughtInv program s) : InvResult program (tryCase s slot) := by
  unfold tryCase
  split
  · split
    · exact inv.keep rfl rfl (fun h member => member) rfl
    · trivial
  · trivial

theorem catchEnd_inv (runtime : Runtime World) {program : SourceProgram} (s : State World)
    (slot : Nat) (inv : CaughtInv program s) : InvResult program (catchEnd runtime s slot) := by
  unfold catchEnd
  split
  · split
    · exact inv.keep rfl rfl (fun h member => member) rfl
    · trivial
  · rename_i none
    exact popHandler_inv s slot _ inv none

/-- A return resumes a clear caller. -/
theorem returnValues_inv {program : SourceProgram} (s : State World) (values : List FullVal)
    (inv : CaughtInv program s) : InvResult program (returnValues s values) := by
  unfold returnValues
  split
  · split <;> trivial
  · rename_i caller rest stackEq
    split
    · have saved : ∀ k ∈ caller :: rest, SavedClear program k := stackEq ▸ inv.saved
      obtain ⟨clear, _, headed⟩ := saved caller (List.mem_cons_self ..)
      refine ⟨headed, fun h e caught => ?_, fun k member => saved k (List.mem_cons_of_mem _ member)⟩
      change caller.frame.caught = some (h, e) at caught
      rw [clear] at caught
      cases caught
    · trivial

/-- A call opens a fresh frame and saves the caller, which has nothing caught. -/
theorem enterCall_inv {program : SourceProgram} (s : State World) (point : Point)
    (args : List FullVal) (mode : CallMode) (inv : CaughtInv program s)
    (clear : s.frame.caught = none) : InvResult program (enterCall s point args mode) := by
  have fresh (stack : List Continuation) (saved : ∀ k ∈ stack, SavedClear program k) :
      CaughtInv program (⟨⟨point, fun reg => args[reg]?, [], none⟩, stack, s.process⟩ : State World) :=
    ⟨fun h member => (by cases member), fun h e caught => (by cases caught), saved⟩
  have advanced : SavedClear program ⟨s.advance.frame, 0, none, none⟩ ∧
      ∀ dst workers, SavedClear program ⟨s.advance.frame, dst, workers, none⟩ :=
    ⟨⟨clear, rfl, inv.handlers⟩, fun _ _ => ⟨clear, rfl, inv.handlers⟩⟩
  cases mode with
  | tail => exact fresh s.stack inv.saved
  | keep dst =>
    exact fresh _ fun k member => by
      rcases List.mem_cons.mp member with rfl | rest
      · exact advanced.2 dst none
      · exact inv.saved k rest
  | keepMany dsts =>
    exact fresh _ fun k member => by
      rcases List.mem_cons.mp member with rfl | rest
      · exact advanced.2 0 (some dsts)
      · exact inv.saved k rest

theorem callLocal_inv (runtime : Runtime World) {program : SourceProgram} (s : State World)
    (pc : Nat) (args : List FullVal) (mode : CallMode) (inv : CaughtInv program s)
    (clear : s.frame.caught = none) : InvResult program (callLocal runtime s pc args mode) := by
  unfold callLocal
  rw [InvResult.prepend]
  exact enterCall_inv _ _ args mode (inv.charge runtime 1)
    (by rw [(charge_parts runtime s 1).1]; exact clear)

theorem returnCall_inv {program : SourceProgram} (s : State World) (mode : CallMode)
    (val : FullVal) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (returnCall s mode val) := by
  unfold returnCall
  split
  · exact returnValues_inv s [val] inv
  all_goals first
    | exact inv.same clear rfl rfl rfl rfl
    | trivial

theorem invokeResolved_inv (runtime : Runtime World) {program : SourceProgram}
    (exports : Exports) (s : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : CallMode) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (invokeResolved runtime exports s modAtom funAtom args mode) := by
  unfold invokeResolved
  split
  · exact enterCall_inv s _ args mode inv clear
  · split
    rw [InvResult.prepend]
    split
    · exact returnCall_inv _ mode _ (inv.process _) clear
    · exact raise_inv _ _ (inv.process _)
  · exact raise_inv s _ inv

theorem enterLocalFun_inv (runtime : Runtime World) {program : SourceProgram} (funs : FunEntries)
    (s : State World) (funVal : FullVal) (modAtom index arity : Nat) (captures args : List FullVal)
    (mode : CallMode) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (enterLocalFun runtime funs s funVal modAtom index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact raise_inv s _ inv
  · split
    · split
      · exact enterCall_inv s _ _ mode inv clear
      · exact raise_inv s _ inv
    · exact raise_inv s _ inv

theorem invokeExport_inv (runtime : Runtime World) {program : SourceProgram} (exports : Exports)
    (funs : FunEntries) (s : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : CallMode) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (invokeExport runtime exports funs s modAtom funAtom args mode) := by
  unfold invokeExport
  split
  · split
    all_goals first
      | trivial
      | (split
         rename_i tr next charged
         have parts := charge_parts runtime s ‹Nat›
         have inv' : CaughtInv program next := by
           have := inv.charge runtime ‹Nat›
           rw [charged] at this
           exact this
         have clear' : next.frame.caught = none := by
           have := parts.1
           rw [charged] at this
           rw [this]
           exact clear
         rw [InvResult.prepend, InvResult.prepend]
         first
           | exact invokeResolved_inv runtime exports next _ _ _ mode inv' clear'
           | exact enterLocalFun_inv runtime funs next _ _ _ _ _ _ mode inv' clear'
           | exact raise_inv next _ inv')
  · exact invokeResolved_inv runtime exports s _ _ args mode inv clear

theorem callExt_inv (runtime : Runtime World) {program : SourceProgram} (exports : Exports)
    (funs : FunEntries) (s : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : CallMode) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (callExt runtime exports funs s modAtom funAtom args mode) := by
  unfold callExt
  rw [InvResult.prepend]
  exact invokeExport_inv runtime exports funs _ modAtom funAtom args mode (inv.charge runtime 1)
    (by rw [(charge_parts runtime s 1).1]; exact clear)

theorem apply_inv (runtime : Runtime World) {program : SourceProgram} (exports : Exports)
    (funs : FunEntries) (s : State World) (modVal funVal : FullVal) (args : List FullVal)
    (mode : CallMode) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (apply runtime exports funs s modVal funVal args mode) := by
  unfold apply
  rw [InvResult.prepend]
  have inv' := inv.charge runtime 1
  have clear' : (s.charge runtime 1).2.frame.caught = none := by
    rw [(charge_parts runtime s 1).1]; exact clear
  split
  · rw [InvResult.prepend]
    exact invokeExport_inv runtime exports funs _ _ _ args mode inv' clear'
  · exact raise_inv _ _ inv'

theorem nifCall_inv (runtime : Runtime World) {program : SourceProgram} (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (inv : CaughtInv program s)
    (clear : s.frame.caught = none) : InvResult program (nifCall runtime s modAtom funAtom args) :=
  apply_inv runtime nifExports nifFuns s _ _ args .tail inv clear

theorem callFun_inv (runtime : Runtime World) {program : SourceProgram} (exports : Exports)
    (funs : FunEntries) (s : State World) (funVal : FullVal) (args : List FullVal)
    (mode : CallMode) (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (callFun runtime exports funs s funVal args mode) := by
  unfold callFun
  have inv' := inv.charge runtime 1
  have clear' : (s.charge runtime 1).2.frame.caught = none := by
    rw [(charge_parts runtime s 1).1]; exact clear
  rw [InvResult.prepend]
  split
  · rw [InvResult.prepend]
    split
    · split
      · exact raise_inv _ _ inv'
      · split
        · split
          · exact enterCall_inv _ _ _ mode inv' clear'
          · exact raise_inv _ _ inv'
        · exact raise_inv _ _ inv'
    · split
      · exact invokeExport_inv runtime exports funs _ _ _ args mode inv' clear'
      · exact raise_inv _ _ inv'
    · exact raise_inv _ _ inv'
  · exact raise_inv _ _ inv'

theorem waitTimeout_inv (runtime : Runtime World) {program : SourceProgram} (s : State World)
    (resume : Nat) (timeout : FullVal) (inv : CaughtInv program s)
    (clear : s.frame.caught = none) : InvResult program (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  split
  · exact raise_inv _ _ (inv.process _)
  · split
    · exact inv.same clear rfl rfl rfl rfl
    · split
      split
      · rw [InvResult.prepend]
        exact jump_inv runtime _ resume (inv.process _) clear
      · split
        · exact inv.same clear rfl rfl rfl rfl
        · exact inv.process _
      · exact inv.process _

/-! ### One step -/

/-- **A reference instruction with nothing caught keeps the invariant**; a `try` / `catch` at the
frame's point names a head (`PushesHeaded`). -/
theorem exec_inv (runtime : Runtime World) {program : SourceProgram} (pushes : PushesHeaded program)
    (p : FullBeam.Program) (s : State World) (ins : FullBeam.Instr)
    (fetched : program.fetch s.frame.point = some (.reference ins))
    (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (FullBeam.exec runtime p s ins) := by
  cases ins with
  | exec op args dsts fail =>
    simp only [FullBeam.exec]
    split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · exact inv.same clear rfl rfl rfl rfl
      · rw [InvResult.prepend]
        split
        · exact jump_inv runtime _ _ (inv.process _) clear
        · exact raise_inv _ _ (inv.process _)
  | jump pc => exact jump_inv runtime s pc inv clear
  | tryEnter slot target =>
    exact pushHandler_inv s slot target _ inv clear (pushes _ slot target (.inl fetched))
  | tryEnd slot => exact popHandler_inv s slot _ inv clear
  | tryCase slot => exact tryCase_inv s slot inv
  | tryCaseEnd arg =>
    simp only [FullBeam.exec]
    split
    · exact raise_inv s _ inv
    · trivial
  | catchEnter slot target =>
    exact pushHandler_inv s slot target _ inv clear (pushes _ slot target (.inr fetched))
  | catchEnd slot => exact catchEnd_inv runtime s slot inv
  | raise cls reason stacktrace =>
    simp only [FullBeam.exec]
    split
    · exact raise_inv s _ inv
    · trivial
  | callLocal target args mode =>
    simp only [FullBeam.exec]
    split
    · exact callLocal_inv runtime s target _ mode inv clear
    · trivial
  | callExt modAtom funAtom args mode =>
    simp only [FullBeam.exec]
    split
    · exact callExt_inv runtime p.exports p.funs s modAtom funAtom _ mode inv clear
    · trivial
  | callFun funArg args mode =>
    simp only [FullBeam.exec]
    split
    · exact callFun_inv runtime p.exports p.funs s _ _ mode inv clear
    · trivial
  | apply modArg funArg args mode =>
    simp only [FullBeam.exec]
    split
    · exact apply_inv runtime p.exports p.funs s _ _ _ mode inv clear
    · trivial
  | waitTimeout resume timeout =>
    simp only [FullBeam.exec]
    split
    · exact waitTimeout_inv runtime s resume _ inv clear
    · trivial
  | wait resume =>
    simp only [FullBeam.exec]
    exact waitTimeout_inv runtime s resume _ inv clear
  | redsCheck cost =>
    simp only [FullBeam.exec]
    exact (inv.charge runtime cost).same (by rw [(charge_parts runtime s cost).1]; exact clear)
      rfl rfl rfl rfl
  | ret arg =>
    simp only [FullBeam.exec]
    split
    · exact returnValues_inv s _ inv
    · trivial
  | nifStart modAtom funAtom args =>
    simp only [FullBeam.exec, nifTarget]
    split
    · split
      · split
        · exact nifCall_inv runtime s _ _ _ inv clear
        · trivial
      · trivial
    · exact inv.same clear rfl rfl rfl rfl

/-- The source step at a reference instruction is its `FullBEAM` execution. -/
theorem source_step_reference_at (runtime : Runtime World) (program : SourceProgram)
    (s : State World) {ins : FullBeam.Instr}
    (fetched : program.fetch s.frame.point = some (.reference ins)) :
    sourceStep runtime program s = FullBeam.exec runtime program.tables s ins := by
  cases program with
  | reference p =>
    simp only [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
    obtain ⟨actual, at_, same⟩ := fetched
    cases same
    simp only [sourceStep, FullBeam.step, SourceProgram.tables]
    change (match (p.code s.currentModule)[s.frame.point.pc]? with
      | none => (.stuck : TracedStep (State World)) | some ins => FullBeam.exec runtime p s ins) = _
    rw [show s.currentModule = s.frame.point.modAtom from rfl, at_]
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.reference ins) at fetched
    simp only [sourceStep, fetched, SourceProgram.tables]

/-- The trim shift keeps a frame's module, maps its handlers (keeping their targets) and keeps
an empty `caught` empty. -/
theorem trim_inv {program : SourceProgram} (instruction : SourceTrim) (s : State World)
    (inv : CaughtInv program s) (clear : s.frame.caught = none) :
    InvResult program (instruction.step s) := by
  refine ⟨fun h member => ?_, fun h e caught => ?_, inv.saved⟩
  · change h ∈ s.frame.handlers.map instruction.handler at member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    have target : (instruction.handler old).target = old.target := by
      unfold SourceTrim.handler
      split <;> rfl
    rw [target]
    exact inv.handlers old oldMember
  · change (s.frame.caught.map _) = some (h, e) at caught
    rw [clear] at caught
    cases caught

/-- **One source step keeps `CAUGHT-AT-HEAD`.** -/
theorem step_inv (runtime : Runtime World) {program : SourceProgram}
    (pushes : PushesHeaded program) (s : State World) (inv : CaughtInv program s) :
    InvResult program (sourceStep runtime program s) := by
  cases caught : s.frame.caught with
  | some pending =>
    obtain ⟨handler, exc⟩ := pending
    obtain ⟨at_, jumpAt, slot, landing⟩ := inv.caught handler exc caught
    rcases at_ with onLabel | onLanding
    · -- On the label: `jump (pc + 1)` moves on, keeping the caught exception.
      have fetched : program.fetch s.frame.point = some (.reference (.jump (handler.target + 1))) := by
        rw [show s.frame.point = ⟨s.frame.point.modAtom, handler.target⟩ by rw [← onLabel]]
        exact jumpAt
      rw [source_step_reference_at runtime program s fetched]
      simp only [FullBeam.exec, jump]
      rw [if_neg (by omega)]
      refine ⟨inv.handlers, fun h e caught' => ?_, inv.saved⟩
      change s.frame.caught = some (h, e) at caught'
      rw [caught] at caught'
      simp only [Option.some.injEq, Prod.mk.injEq] at caught'
      obtain ⟨rfl, rfl⟩ := caught'
      exact ⟨.inr rfl, jumpAt, slot, landing⟩
    · -- On the landing: `try_case` / `catch_end` clear it (or are stuck).
      have point : s.frame.point = ⟨s.frame.point.modAtom, handler.target + 1⟩ := by
        rw [← onLanding]
      rcases landing with tryAt | catchAt
      · rw [← point] at tryAt
        rw [source_step_reference_at runtime program s tryAt]
        exact tryCase_inv s slot inv
      · rw [← point] at catchAt
        rw [source_step_reference_at runtime program s catchAt]
        exact catchEnd_inv runtime s slot inv
  | none =>
    cases fetched : program.fetch s.frame.point with
    | none =>
      have : sourceStep runtime program s = .stuck := by
        cases program with
        | reference p =>
          simp only [SourceProgram.fetch, Option.map_eq_none_iff] at fetched
          simp only [sourceStep, FullBeam.step]
          change (match (p.code s.currentModule)[s.frame.point.pc]? with
            | none => (.stuck : TracedStep (State World)) | some ins => FullBeam.exec runtime p s ins) = _
          rw [show s.currentModule = s.frame.point.modAtom from rfl, fetched]
        | extended tables code =>
          change (code s.currentModule)[s.frame.point.pc]? = none at fetched
          simp only [sourceStep, fetched]
      rw [this]
      trivial
    | some instruction =>
      cases instruction with
      | reference ins =>
        rw [source_step_reference_at runtime program s fetched]
        exact exec_inv runtime pushes _ s ins fetched inv caught
      | guard instruction =>
        rw [source_fetch_guard runtime program s fetched]
        unfold SourceGuard.step
        split
        · trivial
        · split
          · split
            · exact inv.same caught rfl rfl rfl rfl
            · exact jump_inv runtime s _ inv caught
          · trivial
      | data instruction =>
        rw [source_fetch_data runtime program s fetched]
        unfold SourceData.step
        split
        · exact inv.same caught rfl rfl rfl rfl
        · trivial
      | select instruction =>
        rw [source_fetch_select runtime program s fetched]
        unfold SourceSelect.step
        split
        · exact jump_inv runtime s _ inv caught
        · trivial
      | raise instruction =>
        rw [source_fetch_raise runtime program s fetched]
        unfold SourceRaise.step
        split
        · exact raise_inv s _ inv
        · trivial
      | missingClosure =>
        have : sourceStep runtime program s = .stuck := by
          cases program with
          | reference p => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
          | extended tables code =>
            change (code s.currentModule)[s.frame.point.pc]? = some .missingClosure at fetched
            simp only [sourceStep, fetched]
        rw [this]
        trivial
      | tailClosure fn args =>
        have : sourceStep runtime program s = FullBeam.exec runtime program.tables s
            (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) := by
          cases program with
          | reference p => simp [SourceProgram.fetch, Option.map_eq_some_iff] at fetched
          | extended tables code =>
            change (code s.currentModule)[s.frame.point.pc]? = some (.tailClosure fn args) at fetched
            simp only [sourceStep, fetched, SourceProgram.tables]
        rw [this]
        simp only [FullBeam.exec]
        split
        · exact callFun_inv runtime _ _ s _ _ _ inv caught
        · trivial
      | trim instruction =>
        rw [source_fetch_trim runtime program s fetched]
        exact trim_inv instruction s inv caught

/-! ### Runs -/

/-- The initial state has no handler, nothing caught and no caller. -/
theorem initial_inv (program : SourceProgram) (point : Point) (process : Process World)
    (args : List FullVal) : CaughtInv program (State.initial point process args) :=
  ⟨fun h member => (by cases member), fun h e caught => (by cases caught),
    fun k member => (by cases member)⟩

/-- A continuing step of the resumed source (`resumeStep`: a blocked state resumes as is). -/
theorem resume_inv (runtime : Runtime World) {program : SourceProgram}
    (pushes : PushesHeaded program) {s t : State World} {trace : Trace}
    (inv : CaughtInv program s)
    (run : BeamcProofs.Top.resumeStep (sourceStep runtime program) s = .next trace t) :
    CaughtInv program t := by
  have result := step_inv runtime pushes s inv
  unfold BeamcProofs.Top.resumeStep at run
  split at run
  · rename_i stepped
    rw [stepped] at result
    cases run
    exact result
  · rename_i other notBlocked
    rw [run] at result
    exact result

/-- **Every state of a resumed source run keeps `CAUGHT-AT-HEAD`.** -/
theorem segment_inv (runtime : Runtime World) {program : SourceProgram}
    (pushes : PushesHeaded program) {start s : State World} {n : Nat} {trace : Trace}
    (inv : CaughtInv program start)
    (run : BeamcProofs.Opt.FullPassSound.Segment (BeamcProofs.Top.resumeStep (sourceStep runtime program)) start n trace s) :
    CaughtInv program s := by
  induction run with
  | nil => exact inv
  | cons step _ ih => exact ih (resume_inv runtime pushes inv step)

/-! ### Uses -/

/-- **Nothing is caught at an instruction that is neither a lowered label nor a landing.** A frame
at any source instruction other than a `jump`, a `try_case` or a `catch_end` has `caught = none`.
-/
theorem uncaught_of_fetch {program : SourceProgram} {s : State World} (inv : CaughtInv program s)
    {instruction : SourceInstruction} (fetched : program.fetch s.frame.point = some instruction)
    (notJump : ∀ pc, instruction ≠ .reference (.jump pc))
    (notLanding : ∀ slot, instruction ≠ .reference (.tryCase slot) ∧
      instruction ≠ .reference (.catchEnd slot)) :
    s.frame.caught = none := by
  cases caught : s.frame.caught with
  | none => rfl
  | some pending =>
    exfalso
    obtain ⟨handler, exc⟩ := pending
    obtain ⟨at_, jumpAt, slot, landing⟩ := inv.caught handler exc caught
    rcases at_ with onLabel | onLanding
    · have point : s.frame.point = ⟨s.frame.point.modAtom, handler.target⟩ := by rw [← onLabel]
      rw [point, jumpAt] at fetched
      exact notJump _ (Option.some.inj fetched).symm
    · have point : s.frame.point = ⟨s.frame.point.modAtom, handler.target + 1⟩ := by
        rw [← onLanding]
      rw [point] at fetched
      rcases landing with tryAt | catchAt
      · rw [tryAt] at fetched
        exact (notLanding slot).1 (Option.some.inj fetched).symm
      · rw [catchAt] at fetched
        exact (notLanding slot).2 (Option.some.inj fetched).symm

/-- Nothing is caught at a primitive (`FullBeam.Instr.exec`): every `bs_match` command, BIF and
record piece. -/
theorem uncaught_at_exec {program : SourceProgram} {s : State World} (inv : CaughtInv program s)
    {op : Prim} {args : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : program.fetch s.frame.point = some (.reference (.exec op args dsts fail))) :
    s.frame.caught = none :=
  uncaught_of_fetch inv fetched (fun _ same => (by cases same))
    (fun _ => ⟨fun same => (by cases same), fun same => (by cases same)⟩)

end BeamcProofs.Sim.BeamToSsa.LiftCaughtAtHead
