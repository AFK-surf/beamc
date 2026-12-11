import BeamcProofs.Opt.Extracted.RemoveUnreachable
import BeamcProofs.Sim.EndToEnd.LiftReceiveCanonical

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std BeamcCore.Opt Result
open Spec FullMachine
open BeamToSsa.LiftSsaExt
open BeamcProofs.Opt.Extracted

variable {World : Type}

/-- Both ends of one production function rewrite already have successful extended links. -/
structure ReceiveCompaction (source target : ssa.SsaFunction) (base : Nat)
    (before after : Program) : Prop where
  rewritten : opt.rewrite.remove_unreachable source = ok target
  changed : target ≠ source
  beforeLink : ∃ core external, program core external = some before ∧
    source ∈ core.functions.val ∧ CoreToFullSsa.ModuleFunctionAt core source base
  afterLink : ∃ core external, program core external = some after ∧
    target ∈ core.functions.val ∧ CoreToFullSsa.ModuleFunctionAt core target base

private theorem ReceiveCompaction.row {source target : ssa.SsaFunction} {base row index : Nat}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {old entry : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    (run : ReceiveCompaction source target base (.extended beforeTables beforeRows)
      (.extended afterTables afterRows))
    (entryAt : source.blocks.val.head? = some entry)
    (oldAt : source.blocks.val[row]? = some old)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (present : old.instrs.val[index]? = some instruction)
    (last : old.instrs.val.length = index + 1) :
    ∃ (layout : RemoveUnreachable.Layout source target) (dense : U32)
      (out newEntry : ssa.SsaBlock) (updated : ssa.SsaInstr),
      target.blocks.val[dense.val]? = some out ∧ target.blocks.val.head? = some newEntry ∧
      newEntry.params = entry.params ∧ target.mod_atom = source.mod_atom ∧
      target.val_types = source.val_types ∧ layout.ids.val[row]? = some dense ∧
      ssa.verify.remap_term old.term layout.ids.deref = ok out.term ∧
      ssa.verify.set_instr_edge instruction layout.ids.deref = ok updated ∧
      out.instrs.val[index]? = some updated ∧ out.instrs.val.length = index + 1 := by
  rcases RemoveUnreachable.production_layout run.rewritten with same | packed
  · exact (run.changed same).elim
  obtain ⟨layout⟩ := packed
  obtain ⟨dense, out, _, indexed, placed, _, _, body, term⟩ :=
    layout.retained oldAt (reachable layout.graph layout.graphRun)
  obtain ⟨width, rows⟩ := RemoveUnreachable.remapped_instruction_rows body
  obtain ⟨updated, atUpdated, rename⟩ := rows index instruction present
  rw [RemoveUnreachable.optimizer_remap_instruction] at rename
  obtain ⟨newEntry, atEntry, _, params⟩ := layout.entry (by rwa [List.head?_eq_getElem?] at entryAt)
  have sameModule := congrArg ssa.SsaFunction.mod_atom layout.shape
  have sameTypes := congrArg ssa.SsaFunction.val_types layout.shape
  exact ⟨layout, dense, out, newEntry, updated, placed, by rwa [List.head?_eq_getElem?],
    params, sameModule, sameTypes, indexed, term, rename, atUpdated, width.trans last⟩

/-- The same retained destination and arguments before and after reindexing. -/
structure CompactedReceiveEdge (beforePc afterPc : Nat) where
  before : FullSsa.Edge
  after : FullSsa.Edge
  bindings : after.arguments = before.arguments
  direction : after.target ≤ afterPc ↔ before.target ≤ beforePc

private theorem compacted_receive_edge {source target : ssa.SsaFunction} {base row index : Nat}
    {old out entry reached : ssa.SsaBlock} {dense dest : U32} {args : List ssa.ValId}
    (layout : RemoveUnreachable.Layout source target)
    (oldAt : source.blocks.val[row]? = some old) (reachable : Reaches layout.graph row)
    (denseAt : layout.ids.val[row]? = some dense) (outAt : target.blocks.val[dense.val]? = some out)
    (last : old.instrs.val.length = index + 1) (lastOut : out.instrs.val.length = index + 1)
    (destAt : source.blocks.val[dest.val]? = some reached)
    (inRange : dest < UScalar.cast .U32 source.blocks.len)
    (successor : BeamcProofs.Opt.FullPassSound.Gvn.blockSideExit old dest ∨
      dest ∈ Ssa.termTargets old.term)
    (arity : reached.params.val.length = args.length) :
    ∃ (newDest : U32) (edge : CompactedReceiveEdge
      (CoreToFullSsa.blockPc source base row + index + 1)
      (CoreToFullSsa.blockPc target base dense.val + index + 1)),
      layout.ids.val[dest.val]? = some newDest ∧
      CoreToFullSsa.edge source base entry.params.val dest args = some edge.before ∧
      CoreToFullSsa.edge target base entry.params.val newDest args = some edge.after ∧
      edge.after.target = CoreToFullSsa.blockPc target base newDest.val := by
  obtain ⟨site, output, mapped, placed, _, edges⟩ :=
    layout.control_site base entry.params.val oldAt reachable
  cases Option.some.inj (mapped.symm.trans denseAt)
  cases Option.some.inj (placed.symm.trans outAt)
  obtain ⟨newDest, before, after, atDest, left, right, binds, pc, direction⟩ :=
    edges dest reached args destAt (layout.edge_reachable oldAt reachable inRange successor) arity
  exact ⟨newDest, ⟨before, after, binds, by simpa only [last, lastOut, Nat.add_assoc] using direction⟩,
    atDest, left, right, pc⟩

/-- Relocate a completed transfer or a suspension while keeping its state and trace. -/
def relocateReceiveStep (nextPc waitPc : Nat) : TracedStep (State World) → TracedStep (State World)
  | .next trace state => .next trace (state.atPc nextPc)
  | .blocked trace state => .blocked trace (state.atPc waitPc)
  | other => other

/-- Execute the receive peek followed by its linked presence branch. -/
def execReceivePair (runtime : Runtime World) (p : Program) (state : State World) :
    TracedStep (State World) :=
  match step runtime p state with
  | .next trace next => (step runtime p next).prepend trace
  | other => other

private theorem compacted_receive_transfer (runtime : Runtime World) (state : State World)
    (pc suspendedPc : Nat) (edge : CompactedReceiveEdge state.frame.point.pc pc) (trace : Trace) :
    (FullSsa.execEdge runtime (state.atPc pc) edge.after).prepend trace =
      relocateReceiveStep edge.after.target suspendedPc
        ((FullSsa.execEdge runtime state edge.before).prepend trace) := by
  rw [LiftEdges.exec_remapped_edge runtime state pc edge.before edge.after edge.bindings edge.direction]
  cases old : FullSsa.execEdge runtime state edge.before with
  | next | stuck => rfl
  | done | blocked =>
    simp only [FullSsa.execEdge] at old
    split at old
    · cases old
    · simp only [jump] at old
      split at old <;> cases old

private theorem compacted_exec_wait (runtime : Runtime World) (before after : Program)
    (state : State World) (newPc : Nat) {value : FullVal} {ticks oldTimeout newTimeout : Option Nat}
    (valid : timeoutValue runtime value = some ticks)
    (edge : CompactedReceiveEdge (state.frame.point.pc + 1) (newPc + 1))
    (beforeResume : before.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge.before edge.before))))
    (afterResume : after.fetch (state.atPc newPc).advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) edge.after edge.after)))) :
    execWait runtime after (state.atPc newPc) value newTimeout =
      relocateReceiveStep
        (if waitExpires runtime state value then newTimeout.getD (newPc + 1) else edge.after.target)
        newPc (execWait runtime before state value oldTimeout) := by
  have transfer (next : State World) (atNext : next.frame.point.pc = state.frame.point.pc + 1)
      (trace : Trace) :
      (FullSsa.execEdge runtime (next.atPc (newPc + 1)) edge.after).prepend trace =
        relocateReceiveStep edge.after.target newPc ((FullSsa.execEdge runtime next edge.before).prepend trace) := by
    exact compacted_receive_transfer runtime next (newPc + 1) newPc
      ⟨edge.before, edge.after, edge.bindings, by rw [atNext]; exact edge.direction⟩ trace
  by_cases ready : (state.process.fetchSignals runtime).mailbox.peek.isSome
  · have expiry : waitExpires runtime state value = false := by
      cases ticks <;> simp [waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, valid, ready]
    have left : waitTimeout runtime state state.advance.frame.point.pc value =
        .next [] (state.fetchSignals runtime).advance := by
      simp [waitTimeout, waitTimeoutFetched, valid, ready, jump, State.atPc, State.advance]
    have right : waitTimeout runtime (state.atPc newPc) (state.atPc newPc).advance.frame.point.pc value =
        .next [] ((state.fetchSignals runtime).atPc newPc).advance := by
      simp [waitTimeout, waitTimeoutFetched, valid, ready, jump, State.atPc, State.advance]
    have sameExpiry : waitExpires runtime (state.atPc newPc) value = false := expiry
    change before.fetch (state.fetchSignals runtime).advance.frame.point = _ at beforeResume
    change after.fetch ((state.fetchSignals runtime).atPc newPc).advance.frame.point = _ at afterResume
    simp only [execWait, left, right, valid, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      expiry, sameExpiry, beforeResume, afterResume]
    exact transfer (state.fetchSignals runtime).advance rfl []
  · by_cases zero : ticks = some 0
    · subst ticks
      simp [execWait, waitTimeout, waitTimeoutFetched, waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, valid, ready, relocateReceiveStep, State.atPc, State.advance]
    · rcases wait : runtime.wait (state.process.fetchSignals runtime).world state.process.pid ticks with ⟨outcome, world⟩
      cases outcome with
      | blocked =>
        simp [execWait, waitTimeout, waitTimeoutFetched, valid, ready, zero, wait, relocateReceiveStep, State.atPc]
      | timedOut =>
        cases ticks <;>
          simp [execWait, waitTimeout, waitTimeoutFetched, valid, ready, zero, wait, waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched, relocateReceiveStep,
            State.atPc, State.advance]
      | arrived messages =>
        have expiry : waitExpires runtime state value = false := by
          cases ticks <;> simp_all [waitExpires, FullSsa.waitExpires, FullSsa.waitExpiresFetched]
        have left : waitTimeout runtime state state.advance.frame.point.pc value =
            .next [.evYield] (recvArrivedState (state.fetchSignals runtime) messages world) := by
          simp [waitTimeout, waitTimeoutFetched, valid, ready, zero, wait, jump, State.atPc, State.advance,
            recvArrivedState, TracedStep.prepend]
        have right : waitTimeout runtime (state.atPc newPc) (state.atPc newPc).advance.frame.point.pc value =
            .next [.evYield] (recvArrivedState ((state.fetchSignals runtime).atPc newPc) messages world) := by
          simp [waitTimeout, waitTimeoutFetched, valid, ready, zero, wait, jump, State.atPc, State.advance,
            recvArrivedState, TracedStep.prepend]
        have sameExpiry : waitExpires runtime (state.atPc newPc) value = false := expiry
        change before.fetch (recvArrivedState (state.fetchSignals runtime) messages world).frame.point = _ at beforeResume
        change after.fetch (recvArrivedState ((state.fetchSignals runtime).atPc newPc) messages world).frame.point = _ at afterResume
        simp only [execWait, left, right, valid, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          expiry, sameExpiry, beforeResume, afterResume]
        exact transfer (recvArrivedState (state.fetchSignals runtime) messages world) rfl [.evYield]

/-- A linked production LOOP_REC still records the same message and flag,
then takes the same presence arm with the same edge bindings and charge. -/
theorem remove_unreachable_linked_peek {source target : ssa.SsaFunction} {base row index : Nat}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {old entry yesBlock noBlock : ssa.SsaBlock} {message flag yes no : U32}
    {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (run : ReceiveCompaction source target base (.extended beforeTables beforeRows)
      (.extended afterTables afterRows))
    (entryAt : source.blocks.val.head? = some entry)
    (oldAt : source.blocks.val[row]? = some old)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (present : old.instrs.val[index]? = some (.RecvPeek message flag))
    (last : old.instrs.val.length = index + 1)
    (messageType : source.val_types.val[message.val]? = some .Term)
    (flagType : source.val_types.val[flag.val]? = some .Bool)
    (branch : old.term = .Branch flag yes yesArgs no noArgs)
    (yesAt : source.blocks.val[yes.val]? = some yesBlock)
    (yesInRange : yes < UScalar.cast .U32 source.blocks.len)
    (yesArity : yesBlock.params.val.length = yesArgs.val.length)
    (noAt : source.blocks.val[no.val]? = some noBlock)
    (noInRange : no < UScalar.cast .U32 source.blocks.len)
    (noArity : noBlock.params.val.length = noArgs.val.length) :
    ∃ (dense yesId noId : U32) (out : ssa.SsaBlock),
      target.blocks.val[dense.val]? = some out ∧
      out.term = .Branch flag yesId yesArgs noId noArgs ∧
      out.instrs.val[index]? = some (.RecvPeek message flag) ∧
      ∀ (runtime : Runtime World) (state : State World),
        state.frame.point = ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + index⟩ →
        let before := Program.extended beforeTables beforeRows
        let after := Program.extended afterTables afterRows
        let pc := CoreToFullSsa.blockPc target base dense.val + index
        let dest := if (state.process.fetchSignals runtime).mailbox.peek.isSome then yesId else noId
        execReceivePair runtime after (state.atPc pc) =
          relocateReceiveStep (CoreToFullSsa.blockPc target base dest.val) pc
            (execReceivePair runtime before state) := by
  obtain ⟨layout, dense, out, newEntry, updated, outAt, newHead, params, modAtom, types, indexed,
    renameTerm, renameInstr, atUpdated, lastOut⟩ := run.row entryAt oldAt reachable present last
  have live := reachable layout.graph layout.graphRun
  obtain ⟨yesId, yesEdge, yesMap, yesLeft, yesRight, yesPc⟩ := compacted_receive_edge
    (base := base) (entry := entry) layout oldAt live indexed outAt last lastOut yesAt yesInRange
    (.inr (by simp [branch, Ssa.termTargets])) yesArity
  obtain ⟨noId, noEdge, noMap, noLeft, noRight, noPc⟩ := compacted_receive_edge
    (base := base) (entry := entry) layout oldAt live indexed outAt last lastOut noAt noInRange
    (.inr (by simp [branch, Ssa.termTargets])) noArity
  rw [branch] at renameTerm
  obtain ⟨newYes, newNo, mapYes, mapNo, newTerm⟩ := LiftEdges.remap_branch renameTerm
  cases Option.some.inj ((show layout.ids.val[yes.val]? = some newYes by simpa using mapYes).symm.trans yesMap)
  cases Option.some.inj ((show layout.ids.val[no.val]? = some newNo by simpa using mapNo).symm.trans noMap)
  have sameInstr : .RecvPeek message flag = updated := Result.ok_injective renameInstr
  subst updated
  obtain ⟨core, exports, link, member, placed⟩ := run.beforeLink
  obtain ⟨core', exports', link', member', placed'⟩ := run.afterLink
  have ⟨oldPeek, oldBranch⟩ := linked_recv_peek link member placed entryAt oldAt present last
    messageType flagType branch yesLeft noLeft
  have ⟨newPeek, newBranch⟩ := linked_recv_peek (onMessage := yesEdge.after) (onEmpty := noEdge.after)
    link' member' placed' newHead outAt atUpdated lastOut
    (by rwa [types]) (by rwa [types]) newTerm (by rwa [params]) (by rwa [params])
  simp only [modAtom, params] at newPeek newBranch
  refine ⟨dense, yesId, noId, out, outAt, newTerm, atUpdated, ?_⟩
  dsimp only
  intro runtime state point
  let pc := CoreToFullSsa.blockPc target base dense.val + index
  let before := Program.extended beforeTables beforeRows
  let after := Program.extended afterTables afterRows
  let messageSlot := CoreToFullSsa.slot entry.params.val message
  let flagSlot := CoreToFullSsa.slot entry.params.val flag
  have distinct : messageSlot ≠ flagSlot := by
    intro eq
    have same : message = flag := CoreToFullSsa.slot_injective _ eq
    rw [same, flagType] at messageType
    cases messageType
  have peekBefore : before.fetch state.frame.point = some (.recvPeek messageSlot flagSlot) := by
    rwa [point]
  have branchBefore : before.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.param (flagSlot + 1)) yesEdge.before noEdge.before))) := by
    rw [State.advance, State.atPc, point]
    exact oldBranch
  have peekAfter : after.fetch (state.atPc pc).frame.point = some (.recvPeek messageSlot flagSlot) := by
    simpa [State.atPc, point, pc] using newPeek
  have branchAfter : after.fetch (state.atPc pc).advance.frame.point =
      some (.reference (.control (.condBr (.param (flagSlot + 1)) yesEdge.after noEdge.after))) := by
    simp only [State.advance, State.atPc, point]
    exact newBranch
  change execReceivePair runtime after (state.atPc pc) = _
  change _ = relocateReceiveStep _ pc (execReceivePair runtime before state)
  rw [execReceivePair, execReceivePair, recv_peek_step runtime before state peekBefore,
    recv_peek_step runtime after (state.atPc pc) peekAfter]
  simp only [
    recv_peek_branch runtime before (state.fetchSignals runtime) distinct branchBefore,
    recv_peek_branch runtime after ((state.atPc pc).fetchSignals runtime) distinct branchAfter]
  have samePeek : ((state.atPc pc).fetchSignals runtime).process.mailbox.peek.isSome =
      (state.fetchSignals runtime).process.mailbox.peek.isSome := rfl
  rw [samePeek]
  have preserve (edge : CompactedReceiveEdge (CoreToFullSsa.blockPc source base row + index + 1)
      (pc + 1)) :
      (FullSsa.execEdge runtime (recvPeekState ((state.atPc pc).fetchSignals runtime) messageSlot flagSlot) edge.after).prepend [] =
        relocateReceiveStep edge.after.target pc
          ((FullSsa.execEdge runtime (recvPeekState (state.fetchSignals runtime) messageSlot flagSlot) edge.before).prepend []) := by
    have same : recvPeekState ((state.atPc pc).fetchSignals runtime) messageSlot flagSlot =
        (recvPeekState (state.fetchSignals runtime) messageSlot flagSlot).atPc (pc + 1) := rfl
    rw [same]
    exact compacted_receive_transfer runtime _ (pc + 1) pc
      ⟨edge.before, edge.after, edge.bindings,
        by simpa only [recvPeekState, State.withRegs, State.advance, State.atPc, State.fetchSignals_frame, point] using edge.direction⟩ []
  cases hasMessage : (state.process.fetchSignals runtime).mailbox.peek.isSome
  · simpa [hasMessage, noPc, pc] using preserve noEdge
  · simpa [hasMessage, yesPc, pc] using preserve yesEdge

/-- The unbounded wait or a timed wait with its duration operand and timeout block. -/
def receiveWaitInstr : Option (ssa.ValId × U32) → ssa.SsaInstr
  | none => .RecvWait none none
  | some (duration, timeout) => .RecvWait (some duration) (some timeout)

/-- Read the duration at a receive site, using the runtime infinity atom for WAIT. -/
def receiveWaitValue (runtime : Runtime World) (entry : List ssa.ValId) (regs : RegFile) :
    Option (ssa.ValId × U32) → Option FullVal
  | none => some (.atom runtime.infinityAtom)
  | some (duration, _) => (CoreToFullSsa.operand entry duration).read regs

private theorem remap_wait {ids : Slice U32} {duration : ssa.ValId} {old : U32} {updated : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.RecvWait (some duration) (some old)) ids = ok updated) :
    ∃ new, ids.val[old.val]? = some new ∧ updated = .RecvWait (some duration) (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
  obtain ⟨new, read, result⟩ := (Ssa.bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := Ssa.sidx_ok _ _ _ read
  exact ⟨_, by simpa only [Ssa.cast_usize] using List.getElem?_eq_getElem inside,
    (Result.ok_injective result).symm⟩

/-- A linked production WAIT or WAIT_TIMEOUT keeps the ordinary resume edge,
including its live arguments, and relocates the optional timeout side exit.
For valid durations the steps agree on arrivals, expiry, and suspension. -/
theorem remove_unreachable_linked_wait {source target : ssa.SsaFunction} {base row index : Nat}
    {beforeTables afterTables : FullSsa.Program} {beforeRows afterRows : Nat → Array Block}
    {old entry resumeBlock : ssa.SsaBlock} {resume : U32} {args : alloc.vec.Vec ssa.ValId}
    (timed : Option (ssa.ValId × U32))
    (run : ReceiveCompaction source target base (.extended beforeTables beforeRows)
      (.extended afterTables afterRows))
    (entryAt : source.blocks.val.head? = some entry)
    (oldAt : source.blocks.val[row]? = some old)
    (reachable : ∀ graph, opt.cfg.all_succs source = ok graph → Reaches graph row)
    (present : old.instrs.val[index]? = some (receiveWaitInstr timed))
    (last : old.instrs.val.length = index + 1)
    (continues : old.term = .Jump resume args)
    (resumeAt : source.blocks.val[resume.val]? = some resumeBlock)
    (resumeInRange : resume < UScalar.cast .U32 source.blocks.len)
    (resumeArity : resumeBlock.params.val.length = args.val.length)
    (exitAt : ∀ duration dest, timed = some (duration, dest) →
      ∃ block, source.blocks.val[dest.val]? = some block ∧
        dest < UScalar.cast .U32 source.blocks.len ∧ block.params.val.length = 0) :
    ∃ (dense resumeId : U32) (timeoutId : Option U32) (out : ssa.SsaBlock),
      target.blocks.val[dense.val]? = some out ∧ out.term = .Jump resumeId args ∧
      out.instrs.val[index]? = some (receiveWaitInstr
        (timed.bind fun (duration, _) => timeoutId.map (duration, ·))) ∧
      (∀ (runtime : Runtime World) (state : State World) (value : FullVal) (ticks : Option Nat),
        state.frame.point = ⟨source.mod_atom.val, CoreToFullSsa.blockPc source base row + index⟩ →
        receiveWaitValue runtime entry.params.val state.frame.regs timed = some value →
        timeoutValue runtime value = some ticks →
        let before := Program.extended beforeTables beforeRows
        let after := Program.extended afterTables afterRows
        let pc := CoreToFullSsa.blockPc target base dense.val + index
        let nextPc := if waitExpires runtime state value then
          (timeoutId.map (fun id => CoreToFullSsa.blockPc target base id.val)).getD (pc + 1)
          else CoreToFullSsa.blockPc target base resumeId.val
        step runtime after (state.atPc pc) =
          relocateReceiveStep nextPc pc (step runtime before state)) := by
  obtain ⟨layout, dense, out, newEntry, updated, outAt, newHead, params, modAtom, _, indexed,
    renameTerm, renameInstr, atUpdated, lastOut⟩ := run.row entryAt oldAt reachable present last
  have live := reachable layout.graph layout.graphRun
  obtain ⟨resumeId, resumeEdge, resumeMap, resumeLeft, resumeRight, resumePc⟩ := compacted_receive_edge
    (base := base) (entry := entry) layout oldAt live indexed outAt last lastOut resumeAt resumeInRange
    (.inr (by simp [continues, Ssa.termTargets])) resumeArity
  rw [continues] at renameTerm
  obtain ⟨newResume, mapped, newTerm⟩ := LiftEdges.remap_jump renameTerm
  cases Option.some.inj ((show layout.ids.val[resume.val]? = some newResume by simpa using mapped).symm.trans resumeMap)
  let before := Program.extended beforeTables beforeRows
  let after := Program.extended afterTables afterRows
  let pc := CoreToFullSsa.blockPc target base dense.val + index
  let Form (f : ssa.SsaFunction) (i : ssa.SsaInstr) (b : Block) :=
    (i = .RecvWait none none ∧ b = .recvWaitForever) ∨
      ∃ duration timeout edge, i = .RecvWait (some duration) (some timeout) ∧
        CoreToFullSsa.edge f base entry.params.val timeout [] = some edge ∧
        b = .recvWait (CoreToFullSsa.operand entry.params.val duration) edge.target
  let Evaluates (body : Block) (p : Program) (expired : Option Nat) : Prop :=
    ∀ (runtime : Runtime World) (state : State World) (value : FullVal),
      receiveWaitValue runtime entry.params.val state.frame.regs timed = some value →
      exec runtime p state body = execWait runtime p state value expired
  have rows : ∃ (timeoutId : Option U32) (oldExit : Option Nat) (oldBody newBody : Block),
      updated = receiveWaitInstr (timed.bind fun (duration, _) => timeoutId.map (duration, ·)) ∧
      Form source (receiveWaitInstr timed) oldBody ∧ Form target updated newBody ∧
      Evaluates oldBody before oldExit ∧
      Evaluates newBody after (timeoutId.map (fun id => CoreToFullSsa.blockPc target base id.val)) := by
    cases timing : timed with
    | none =>
      rw [timing] at renameInstr
      have same : .RecvWait none none = updated := Result.ok_injective renameInstr
      refine ⟨none, none, .recvWaitForever, .recvWaitForever, by simpa [timing, receiveWaitInstr] using same.symm,
        .inl ⟨rfl, rfl⟩, .inl ⟨same.symm, rfl⟩, ?_, ?_⟩ <;>
        (intro runtime state value read
         have eq : .atom runtime.infinityAtom = value := Option.some.inj (by simpa [timing, receiveWaitValue] using read)
         subst value
         rfl)
    | some pair =>
      obtain ⟨duration, dest⟩ := pair
      rw [timing] at renameInstr present
      obtain ⟨exit, readExit, exitInRange, exitArity⟩ := exitAt duration dest timing
      have side : BeamcProofs.Opt.FullPassSound.Gvn.blockSideExit old dest :=
        ⟨_, List.mem_of_getElem? present, rfl⟩
      obtain ⟨timeoutId, timeoutEdge, timeoutMap, timeoutLeft, timeoutRight, timeoutPc⟩ :=
        compacted_receive_edge (base := base) (entry := entry) (args := []) layout oldAt live indexed outAt
          last lastOut readExit exitInRange (.inl side) exitArity
      obtain ⟨newTimeout, mapped, newInstr⟩ := remap_wait renameInstr
      cases Option.some.inj ((show layout.ids.val[dest.val]? = some newTimeout by simpa using mapped).symm.trans timeoutMap)
      let operand := CoreToFullSsa.operand entry.params.val duration
      refine ⟨some timeoutId, some timeoutEdge.before.target, .recvWait operand timeoutEdge.before.target,
        .recvWait operand timeoutEdge.after.target, by simpa [timing, receiveWaitInstr] using newInstr,
        .inr ⟨duration, dest, timeoutEdge.before, rfl, timeoutLeft, rfl⟩,
        .inr ⟨duration, timeoutId, timeoutEdge.after, newInstr, timeoutRight, rfl⟩, ?_, ?_⟩
      · intro runtime state value read
        have reads : operand.read state.frame.regs = some value := by
          simpa [timing, receiveWaitValue, operand] using read
        simp only [exec, reads]
      · intro runtime state value read
        have reads : operand.read state.frame.regs = some value := by
          simpa [timing, receiveWaitValue, operand] using read
        simp only [exec, reads, Option.map_some, timeoutPc]
  obtain ⟨timeoutId, oldExit, oldBody, newBody, shape, oldForm, newForm, oldExec, newExec⟩ := rows
  obtain ⟨core, exports, link, member, placed⟩ := run.beforeLink
  obtain ⟨core', exports', link', member', placed'⟩ := run.afterLink
  have ⟨oldWait, oldResume⟩ := linked_recv_wait link member placed entryAt oldAt present last
    continues resumeLeft oldForm
  have ⟨newWait, newResume⟩ := linked_recv_wait (body := newBody) (resumeEdge := resumeEdge.after)
    link' member' placed' newHead outAt atUpdated lastOut newTerm (by rwa [params]) (by rwa [params])
  simp only [modAtom] at newWait newResume
  refine ⟨dense, resumeId, timeoutId, out, outAt, newTerm, shape ▸ atUpdated, ?_⟩
  dsimp only
  intro runtime state value ticks point read valid
  have waitBefore : before.fetch state.frame.point = some oldBody := by rwa [point]
  have waitAfter : after.fetch (state.atPc pc).frame.point = some newBody := by
    simpa [State.atPc, point, pc] using newWait
  have resumeBefore : before.fetch state.advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge.before resumeEdge.before))) := by
    simpa only [State.advance, State.atPc, point] using oldResume
  have resumeAfter : after.fetch (state.atPc pc).advance.frame.point =
      some (.reference (.control (.condBr (.constant (.bool true)) resumeEdge.after resumeEdge.after))) := by
    simpa only [State.advance, State.atPc, point, pc] using newResume
  let aligned : CompactedReceiveEdge (state.frame.point.pc + 1) (pc + 1) :=
    ⟨resumeEdge.before, resumeEdge.after, resumeEdge.bindings, by rw [point]; exact resumeEdge.direction⟩
  change step runtime after (state.atPc pc) = _
  change _ = relocateReceiveStep _ pc (step runtime before state)
  rw [step_of_fetch runtime before state waitBefore, step_of_fetch runtime after (state.atPc pc) waitAfter,
    oldExec runtime state value read, newExec runtime (state.atPc pc) value read, ← resumePc]
  exact compacted_exec_wait runtime before after state pc valid aligned resumeBefore resumeAfter

end BeamcProofs.Sim.EndToEnd
