import BeamcProofs.Opt.FullPassSound.Fold.PeepholeNonlocal
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeEmptyChunks
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeScopedWrite
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeRpo
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeAliasDominance
import BeamcProofs.Opt.FullPassSound.Licm.CallPositions
import BeamcProofs.Opt.FullPassSound.Licm.RegisterAgreement
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeFreshPrefix

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc blockPc_pos slot slot_injective)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final} {source target : Program}
  {external : Exports} {coordinates : PeepholeCoordinates run} {runtime : Runtime World}

/-- The slots compared directly in the selected function are its original
retained slots. Alias representatives are compared using the scoped relation. -/
noncomputable def LinkedPeephole.omittedRegister
    (linked : LinkedPeephole run coordinates source target external) (physical : Nat) : Bool := by
  classical
  exact !decide (∃ id : ssa.ValId, id.val < run.original.val_types.val.length ∧
    slot linked.original.entry.params.val id = physical ∧ replacementId run.resolved id = id)

noncomputable def LinkedPeephole.maskAt
    (linked : LinkedPeephole run coordinates source target external) (entry : Point) : Nat → Bool :=
  if entry = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ then
    linked.omittedRegister else fun _ => false

theorem LinkedPeephole.omitted_alias
    (linked : LinkedPeephole run coordinates source target external) {id : ssa.ValId}
    (aliased : replacementId run.resolved id ≠ id) :
    linked.omittedRegister (slot linked.original.entry.params.val id) = true := by
  classical
  have hidden : ¬ ∃ other : ssa.ValId, other.val < run.original.val_types.val.length ∧
      slot linked.original.entry.params.val other = slot linked.original.entry.params.val id ∧
      replacementId run.resolved other = other := by
    rintro ⟨other, _, same, retained⟩
    cases CoreToFullSsa.slot_injective _ same
    exact aliased retained
  simp [LinkedPeephole.omittedRegister, hidden]

theorem LinkedPeephole.omitted_fresh
    (linked : LinkedPeephole run coordinates source target external) {id : ssa.ValId}
    (fresh : run.original.val_types.val.length ≤ id.val) :
    linked.omittedRegister (slot linked.original.entry.params.val id) = true := by
  classical
  have absent : ¬ ∃ other : ssa.ValId, other.val < run.original.val_types.val.length ∧
      slot linked.original.entry.params.val other = slot linked.original.entry.params.val id ∧
      replacementId run.resolved other = other := by
    rintro ⟨other, below, same, _⟩
    cases slot_injective _ same
    exact Nat.not_lt_of_ge fresh below
  simp [LinkedPeephole.omittedRegister, absent]

private theorem entry_scope {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {id : ssa.ValId}
    (scope : ReferenceValueInScope code id base) : id ∈ code.entry.params.val := by
  obtain ⟨writer, ⟨row, column, block, destinations, atRow, atColumn, member, pc⟩, dominated⟩ := scope
  have writerAtEntry : writer = base := dominated.elim (fun equal => equal) (fun avoids => False.elim (avoids .refl))
  rw [writerAtEntry] at pc
  have firstRow : row = 0 := by
    by_contra different
    have inside := (List.getElem?_eq_some_iff.mp atRow).1
    have later := blockPc_pos (base := base) (Nat.pos_of_ne_zero different) inside.le
    omega
  subst row
  have firstColumn : column = 0 := by
    simp [blockPc] at pc
    omega
  subst column
  change some block.params.val = some destinations at atColumn
  have first := code.entryRead
  rw [List.head?_eq_getElem?] at first
  have same := Option.some.inj (atRow.symm.trans first)
  cases same
  exact (Option.some.inj atColumn).symm ▸ member

theorem LinkedPeephole.entry_register_agreement
    (linked : LinkedPeephole run coordinates source target external)
    (entriesFixed : ∀ id ∈ linked.original.entry.params.val, replacementId run.resolved id = id)
    (process : Process World) (args : List FullVal) :
    let entry := ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩
    ScopedRegisterAgreement linked.original (replacementId run.resolved) entry.pc
      (State.initial entry process args).frame.regs
      (State.initial (coordinates.layout.point entry) process args).frame.regs := by
  dsimp only
  intro id scope
  rw [entriesFixed id (entry_scope scope)]
  rfl


def activationRegisters
    {state : State World} (active : ReplacementActivation run.replacement source target runtime state)
    (linked : LinkedPeephole run coordinates source target external) (registers : RegFile) : Prop :=
  active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
    ScopedRegisterAgreement linked.original (replacementId run.resolved)
      state.frame.point.pc state.frame.regs registers

def activationFresh {state : State World}
    (active : ReplacementActivation run.replacement source target runtime state)
    (linked : LinkedPeephole run coordinates source target external) (frame : Frame) : Prop :=
  active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ → PeepholeFreshFrame linked frame

theorem LinkedPeephole.entry_param_bounded (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (fits : instructionCount run.original.blocks.val < 2 ^ 32)
    {id : ssa.ValId} (member : id ∈ linked.original.entry.params.val) : id.val < run.original.val_types.val.length := by
  have atRow : run.original.blocks.val[0]? = some linked.original.entry := by
    simpa only [List.head?_eq_getElem?] using linked.original.entryRead
  have site : ReferenceWriteSite run.original run.replacement.referenceBase id run.replacement.referenceBase :=
    ⟨0, 0, linked.original.entry, linked.original.entry.params.val, atRow, rfl, member, rfl⟩
  exact Licm.reference_write_id_bound site verified fits

private theorem LinkedPeephole.initial_fresh_frame
    (linked : LinkedPeephole run coordinates source target external)
    (bounded : ∀ id ∈ linked.original.entry.params.val, id.val < run.original.val_types.val.length)
    (process : Process World) (args : List FullVal) :
    let point : Point := ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩
    PeepholeFreshFrame linked (State.initial (coordinates.layout.point point) process args).frame := by
  have atRow : run.original.blocks.val[0]? = some linked.original.entry := by
    simpa only [List.head?_eq_getElem?] using linked.original.entryRead
  have atStart := coordinates.address atRow (col := 0) (Nat.zero_le _)
  have pc : coordinates.layout run.original.mod_atom.val run.replacement.referenceBase = run.replacement.referenceBase := by
    simpa [blockPc, PeepholeCoordinates.column] using atStart
  change ScopedFreshIntegerRegisters linked.updated _ _ (coordinates.layout _ _) _
  rw [pc]
  apply ScopedFreshIntegerRegisters.entry
  simpa only [linked.entryParams] using bounded

/-- A saved call assigns fixed original slots. Other scoped values do
not read through the physical registers being assigned. -/
def CallWriteAliases (linked : LinkedPeephole run coordinates source target external)
    (pc : Nat) (writes : List Nat) : Prop :=
  (∀ reg ∈ writes, linked.omittedRegister reg = false) ∧
  (∀ id, slot linked.original.entry.params.val id ∈ writes → replacementId run.resolved id = id) ∧
  (∀ id, ReferenceValueInScope linked.original id pc →
    slot linked.original.entry.params.val (replacementId run.resolved id) ∈ writes →
    slot linked.original.entry.params.val id ∈ writes)

private theorem saving_call_has_no_failure {instruction : ssa.SsaInstr}
    (saves : Licm.SavingCallOpcode instruction) : BeamcProofs.Ssa.edgeOf instruction = none := by
  cases instruction
  case' CallDirect _ _ _ exit => cases exit
  case' CallBif _ _ _ _ exit => cases exit
  case' CallFun _ _ _ exit => cases exit
  case' CallApply _ _ _ _ exit => cases exit
  case' Prim _ op _ exit => cases op <;> cases exit
  all_goals cases saves
  all_goals rfl

/-- Exact retained call destinations keep their original physical slots.
The separation premise concerns only the other live representatives. -/
theorem LinkedPeephole.saving_call_writes
    (linked : LinkedPeephole run coordinates source target external)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {start : PeepholeRowState} {leading chunk : List ssa.SsaInstr}
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (site : PeepholeChunkAt input.literals.deref fi block.instrs 0#usize start column leading chunk)
    (entry : PeepholeRowEntry run row start) {call : Term} {mode : CallMode} {writes : List Nat}
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase
      linked.original.entry.params.val instruction linked.original.link = some (.control call))
    (modeAt : controlCallMode call = some mode) (written : callDestinations mode = some writes)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (separate : ∀ id, ReferenceValueInScope linked.original id
      (blockPc run.original run.replacement.referenceBase row.val + column) →
      slot linked.original.entry.params.val (replacementId run.resolved id) ∈ writes →
      slot linked.original.entry.params.val id ∈ writes) :
    CallWriteAliases linked (blockPc run.original run.replacement.referenceBase row.val + column) writes := by
  have saves := Licm.lowered_saving_call_opcode lowered modeAt
  have successors := lowered_instruction_transfer lowered (call_continuation modeAt written
    (blockPc run.original run.replacement.referenceBase row.val + column))
  have writtenSlots : writes = (verifierDestinations instruction).map (slot linked.original.entry.params.val) := by
    rcases successors with ⟨_, list⟩ | ⟨_, failure, _⟩
    · exact list
    · rw [saving_call_has_no_failure saves] at failure
      cases failure
  obtain ⟨opcode, cursor, after, located, reached, ran, _, _⟩ := site.origin
  cases Option.some.inj (located.symm.trans atInstruction)
  obtain ⟨staged, _, _, _, _, emitted⟩ := peephole_saving_call saves ran
  have nonempty : cursor.output ≠ after.output := by
    intro unchanged
    have width := congrArg List.length (unchanged ▸ emitted)
    simp only [List.length_append, List.length_cons, List.length_nil] at width
    omega
  have within := (List.getElem?_eq_some_iff.mp atInstruction).1
  have capacity := block.instrs.slice.property
  let index : Usize := UScalar.ofNatCore column (by scalar_tac)
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have fixed (id : ssa.ValId) (defines : id ∈ verifierDestinations instruction) :
      replacementId run.resolved id = id :=
    entry.retained_destination_fixed rowAt (indexAt.symm ▸ atInstruction) (indexAt.symm ▸ reached)
      ran nonempty verified codeFit tableFit defines
  refine ⟨?_, ?_, separate⟩
  · intro reg member
    rw [writtenSlots] at member
    obtain ⟨id, defines, rfl⟩ := List.mem_map.mp member
    have bounded := Licm.verified_destination_bounds verified codeFit
      (List.mem_of_getElem? rowAt) (List.mem_of_getElem? atInstruction) id defines
    classical
    have witness : ∃ candidate : ssa.ValId, candidate.val < run.original.val_types.val.length ∧
        slot linked.original.entry.params.val candidate = slot linked.original.entry.params.val id ∧
        replacementId run.resolved candidate = candidate := ⟨id, bounded, rfl, fixed id defines⟩
    simp [LinkedPeephole.omittedRegister, witness]
  · intro id member
    rw [writtenSlots] at member
    obtain ⟨actual, defines, same⟩ := List.mem_map.mp member
    exact fixed id (slot_injective _ same ▸ defines)

/-- A saved continuation carries the same activation and slot information
that was available at the original saving call. -/
inductive PeepholeCallers (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) : List (Nat → Bool) → List Continuation → List Continuation → Prop where
  | nil : PeepholeCallers linked runtime [] [] []
  | cons {before : State World} {sourceCaller targetCaller : Continuation}
      {masks : List (Nat → Bool)} {targets : List Continuation} {call : Term}
      (active : ReplacementActivation run.replacement source target runtime before)
      (reachable : ProgramReachable runtime source before)
      (registers : activationRegisters active linked targetCaller.frame.regs)
      (fresh : activationFresh active linked targetCaller.frame)
      (compared : RegistersAgree (linked.maskAt active.start) before.frame.regs targetCaller.frame.regs)
      (writes : targetCaller.workerDsts.getD [targetCaller.dst] =
        sourceCaller.workerDsts.getD [sourceCaller.dst])
      (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control call))
      (nonlocal : ssaLocalBlock (.control call) = false)
      (frame : sourceCaller.frame = before.advance.frame)
      (savedAt : (before.frame.point.pc + 1, sourceCaller.workerDsts.getD [sourceCaller.dst]) ∈
        controlSuccessors before.frame.point.pc [] call)
      (writeAliases : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
        CallWriteAliases linked before.frame.point.pc (sourceCaller.workerDsts.getD [sourceCaller.dst]))
      (saved : PeepholeCallers linked runtime masks before.stack targets) :
      PeepholeCallers linked runtime (linked.maskAt active.start :: masks)
        (sourceCaller :: before.stack) (targetCaller :: targets)

/-- At the start of a target chunk, both machines agree on the relocated
control state and the live source definitions, including aliased values. -/
def PairedPeephole (linked : LinkedPeephole run coordinates source target external)
    (runtime : Runtime World) (s t : State World) : Prop :=
  ∃ (active : ReplacementActivation run.replacement source target runtime s) (masks : List (Nat → Bool)),
    ProgramReachable runtime source s ∧
    PeepholeCallers linked runtime masks s.stack t.stack ∧
    StateAgreement coordinates.layout (linked.maskAt active.start) masks s t ∧
    activationRegisters active linked t.frame.regs ∧ activationFresh active linked t.frame

/-- Skip the consecutive source instructions erased at the actual
production chunk boundary, keeping the target stationary. -/
theorem PairedPeephole.skip_erased_prefix
    {linked : LinkedPeephole run coordinates source target external} {s t : State World}
    (paired : PairedPeephole linked runtime s t)
    {row column : Nat} {block : ssa.SsaBlock}
    (atRow : run.original.blocks.val[row]? = some block) (inside : column ≤ block.instrs.val.length)
    (moduleAt : s.currentModule = run.original.mod_atom.val)
    (position : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (stepErased : ∀ {state : State World} {index : Nat},
      PairedPeephole linked runtime state t →
      state.currentModule = run.original.mod_atom.val →
      state.frame.point.pc = blockPc run.original run.replacement.referenceBase row + index →
      (coordinates.chunks row)[index]? = some [] →
      ∃ after, step runtime source state = .next [] after ∧
        after.currentModule = state.currentModule ∧ after.frame.point.pc = state.frame.point.pc + 1 ∧
        PairedPeephole linked runtime after t) :
    ∃ count atChunk, Segment (step runtime source) s count [] atChunk ∧
      PairedPeephole linked runtime atChunk t ∧
      atChunk.currentModule = run.original.mod_atom.val ∧
      atChunk.frame.point.pc = blockPc run.original run.replacement.referenceBase row + (column + count) ∧
      column + count ≤ block.instrs.val.length ∧ PeepholePairedColumn coordinates row block (column + count) := by
  obtain ⟨count, atChunk, bounded, path, currentModule, related, following, _, ready⟩ :=
    coordinates.skip_empty (fun state => PairedPeephole linked runtime state t ∧
      state.currentModule = run.original.mod_atom.val) atRow inside ⟨paired, moduleAt⟩ position (by
        intro index state current located piece
        obtain ⟨after, step, sameModule, advances, related⟩ := stepErased current.1 current.2 located piece
        exact ⟨after, step, sameModule, advances, related, sameModule.trans current.2⟩)
  exact ⟨count, atChunk, path, related.1, currentModule.trans moduleAt, following, bounded, ready⟩

/-- Extend the actual activation history after a local step. A local
operation keeps each saved continuation and its agreement mask. -/
theorem PairedPeephole.take_local {linked : LinkedPeephole run coordinates source target external}
    {before after compared next : State World} {masks : List (Nat → Bool)} {trace : Trace}
    (active : ReplacementActivation run.replacement source target runtime before)
    (reachable : ProgramReachable runtime source before)
    (callers : PeepholeCallers linked runtime masks before.stack compared.stack)
    (taken : ssaLocalStep runtime source before = .next trace after)
    (targetStack : next.stack = compared.stack)
    (same : StateAgreement coordinates.layout (linked.maskAt active.start) masks after next)
    (registers : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
      ScopedRegisterAgreement linked.original (replacementId run.resolved) after.frame.point.pc
        after.frame.regs next.frame.regs)
    (fresh : activationFresh active linked next.frame) :
    PairedPeephole linked runtime after next := by
  have handlers := (empty_reference_handlers linked.sourceTranslation reachable).1
  obtain ⟨following, starts⟩ := active.localStep handlers taken
  obtain ⟨full, _, sourceStack, _⟩ := scopedStep_next.mp taken
  refine ⟨following, masks, .next reachable full, ?_, starts.symm ▸ same, ?_⟩
  · rwa [← sourceStack, targetStack]
  · exact ⟨fun selected => registers (starts.symm.trans selected), fun selected => fresh (starts.symm.trans selected)⟩

theorem PairedPeephole.at_export (linked : LinkedPeephole run coordinates source target external)
    (entriesFixed : ∀ id ∈ linked.original.entry.params.val, replacementId run.resolved id = id)
    (bounded : ∀ id ∈ linked.original.entry.params.val, id.val < run.original.val_types.val.length)
    (call : ExportedCall) (process : Process World) {point : Point}
    (valid : call.ValidFor source) (entry : call.entry source = some point) :
    PairedPeephole linked runtime (State.initial point process call.args)
      (State.initial (coordinates.layout.point point) process call.args) := by
  have inside : ReferenceEntry input point := by
    unfold ExportedCall.entry at entry
    split at entry
    · split at entry
      · rename_i pc found
        cases Option.some.inj entry
        exact linked_reference_function_entry linked.sourceTranslation linked.externalEntries found
      · cases entry
    · cases entry
  obtain ⟨active, starts⟩ := linked.initial_activation inside process call.args []
  refine ⟨active, [], .entry call process point valid entry, .nil,
    ⟨⟨rfl, RegistersAgree.refl _ _⟩, .nil, rfl⟩, ?_, ?_⟩
  · intro selected
    have same := starts.symm.trans selected
    subst point
    exact linked.entry_register_agreement entriesFixed process call.args
  · intro selected
    have same := starts.symm.trans selected
    subst point
    intro id value fresh fact available read
    exact linked.initial_fresh_frame bounded process call.args fresh fact available read


private theorem LinkedPeephole.enter_pair (linked : LinkedPeephole run coordinates source target external)
    (entriesFixed : ∀ id ∈ linked.original.entry.params.val, replacementId run.resolved id = id)
    (bounded : ∀ id ∈ linked.original.entry.params.val, id.val < run.original.val_types.val.length)
    {point : Point} (entry : ReferenceEntry input point) (process : Process World) (args : List FullVal)
    {sourceStack targetStack : List Continuation} {masks : List (Nat → Bool)}
    (callers : PeepholeCallers linked runtime masks sourceStack targetStack)
    (reachable : ProgramReachable runtime source { State.initial point process args with stack := sourceStack })
    (agreement : StateAgreement coordinates.layout (linked.maskAt point) masks
      { State.initial point process args with stack := sourceStack }
      { State.initial (coordinates.layout.point point) process args with stack := targetStack }) :
    PairedPeephole linked runtime
      { State.initial point process args with stack := sourceStack }
      { State.initial (coordinates.layout.point point) process args with stack := targetStack } := by
  obtain ⟨active, startAt⟩ := linked.initial_activation entry process args sourceStack
  refine ⟨active, masks, reachable, callers, startAt.symm ▸ agreement, ?_, ?_⟩
  · intro selected
    have same := startAt.symm.trans selected
    subst point
    exact linked.entry_register_agreement entriesFixed process args
  · intro selected
    have same := startAt.symm.trans selected
    subst point
    intro id value fresh fact available read
    exact linked.initial_fresh_frame bounded process args fresh fact available read

/-- A matched call entry restores the exact callee registers, and saving
calls retain the original caller's continuation and scoped slot agreement. -/
theorem PairedPeephole.enter_call
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    {active : ReplacementActivation run.replacement source target runtime before} {masks : List (Nat → Bool)}
    (entriesFixed : ∀ id ∈ linked.original.entry.params.val, replacementId run.resolved id = id)
    (bounded : ∀ id ∈ linked.original.entry.params.val, id.val < run.original.val_types.val.length)
    (reachable : ProgramReachable runtime source before)
    (callers : PeepholeCallers linked runtime masks before.stack compared.stack)
    (same : StateAgreement coordinates.layout (linked.maskAt active.start) masks before compared)
    (registers : activationRegisters active linked compared.frame.regs)
    {call : Term} {mode : CallMode}
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control call))
    (modeAt : controlCallMode call = some mode)
    (writeAliases : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
      CallWriteAliases linked before.frame.point.pc
        ((callDestinations mode).getD []))
    (savedFresh : (∃ writes, callDestinations mode = some writes) → activationFresh active linked compared.advance.frame)
    (process : Process World) {point : Point} (args : List FullVal) (entry : ReferenceEntry input point)
    {next targetNext : State World}
    (entered : enterCall {before with process} point args mode = .next [] next)
    (enteredTarget : enterCall {compared with process} (coordinates.layout.point point) args mode = .next [] targetNext)
    (after : StateAgreement coordinates.layout (linked.maskAt point)
      (savedMasks mode (linked.maskAt active.start) masks) next targetNext)
    (nextReachable : ProgramReachable runtime source next) :
    PairedPeephole linked runtime next targetNext := by
  cases mode with
  | tail =>
    cases (TracedStep.next.inj entered).2
    cases (TracedStep.next.inj enteredTarget).2
    exact linked.enter_pair entriesFixed bounded entry process args callers nextReachable after
  | keep dst =>
    cases (TracedStep.next.inj entered).2
    cases (TracedStep.next.inj enteredTarget).2
    have successor := call_continuation modeAt (dsts := [dst]) rfl before.frame.point.pc
    exact linked.enter_pair entriesFixed bounded entry process args
      (.cons active reachable registers (savedFresh ⟨_, rfl⟩) same.frame.registers rfl read (call_mode_nonlocal modeAt) rfl successor writeAliases callers) nextReachable after
  | keepMany dsts =>
    cases (TracedStep.next.inj entered).2
    cases (TracedStep.next.inj enteredTarget).2
    have successor := call_continuation modeAt (dsts := dsts) rfl before.frame.point.pc
    exact linked.enter_pair entriesFixed bounded entry process args
      (.cons active reachable registers (savedFresh ⟨_, rfl⟩) same.frame.registers rfl read (call_mode_nonlocal modeAt) rfl successor writeAliases callers) nextReachable after

/-- Matched returns reopen the exact suspended source activation and
restore its scoped reads through the result slots of the original call. -/
theorem PeepholeCallers.restore
    {linked : LinkedPeephole run coordinates source target external} {old new oldAfter newAfter : State World}
    {masks : List (Nat → Bool)} {mask : Nat → Bool} {trace : Trace} {values : List FullVal}
    (callers : PeepholeCallers linked runtime masks old.stack new.stack)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (returned : returnValues old values = .next trace oldAfter)
    (returnedTarget : returnValues new values = .next trace newAfter)
    (reachable : ProgramReachable runtime source oldAfter)
    (same : StateAgreement coordinates.layout (masks.head?.getD mask) masks.tail oldAfter newAfter) :
    PairedPeephole linked runtime oldAfter newAfter := by
  generalize oldStack : old.stack = savedSource at callers
  generalize targetStack : new.stack = savedTarget at callers
  cases callers with
  | nil =>
    simp only [returnValues, oldStack] at returned
    split at returned <;> cases returned
  | @cons before left right savedMasks frames call active _ registers fresh _ writes read nonlocal frame continuation aliases tail =>
    obtain ⟨resumed, entryAt⟩ := active.resume read nonlocal frame continuation oldStack returned
    have effectSource := returnValues_register_effect old values oldStack returned
    have effectTarget := returnValues_register_effect new values targetStack returnedTarget
    refine ⟨resumed, savedMasks, reachable, effectSource.2.1.symm ▸ effectTarget.2.1.symm ▸ tail,
      entryAt.symm ▸ same, ?_, ?_⟩
    swap
    · intro resumedAt id raw allocated integer available read
      have selected := entryAt.symm.trans resumedAt
      have prior : ReferenceValueInScope linked.updated id right.frame.point.pc :=
        (congrArg Point.pc effectTarget.1) ▸ available
      have unchanged : slot linked.updated.entry.params.val id ∉ right.workerDsts.getD [right.dst] := by
        rw [linked.entryParams, writes]
        intro present
        have omitted := linked.omitted_fresh allocated
        rw [(aliases selected).1 _ present] at omitted
        cases omitted
      rw [effectTarget.2.2.unchanged _ unchanged] at read
      exact fresh selected allocated integer prior read
    intro resumedAt
    have selected := entryAt.symm.trans resumedAt
    obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
    obtain ⟨_, walk, _⟩ := history.functionRun.reaching
    obtain ⟨point, atPc, _⟩ := Licm.ReferenceFunctionCode.projects_walk linked.original run.built rowsFit walk
    have moduleAt : before.currentModule = run.original.mod_atom.val := history.functionRun.inModule
    have nextPc : oldAfter.frame.point.pc = before.frame.point.pc + 1 :=
      (congrArg Point.pc effectSource.1).trans (congrArg (fun f : Frame => f.point.pc) frame)
    have cfgEdge : linked.original.cfg.edge (point.pc run.replacement.referenceBase) oldAfter.frame.point.pc
        (left.workerDsts.getD [left.dst]) := by
      rw [atPc, nextPc]
      have loaded : (source.blocks run.original.mod_atom.val)[before.frame.point.pc]? = some (.control call) := by
        rwa [← moduleAt]
      simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, loaded] using continuation
    have sourceWrites : RegisterEffect before.frame.regs oldAfter.frame.regs (left.workerDsts.getD [left.dst]) := by
      have savedRegs := congrArg Frame.regs frame
      change left.frame.regs = before.frame.regs at savedRegs
      rw [← savedRegs]
      exact effectSource.2.2
    have targetWrites := effectTarget.2.2
    rw [writes] at targetWrites
    obtain ⟨keep, fixed, separate⟩ := aliases selected
    refine ScopedRegisterAgreement.matched_writes rowsFit cfgEdge (?_ : ScopedRegisterAgreement _ _ _ _ _)
      sourceWrites targetWrites ?_ fixed ?_
    · rw [atPc]
      exact registers selected
    · intro slot inWrites
      have kept : linked.maskAt active.start slot = false := by
        rw [LinkedPeephole.maskAt, ite_eq_left selected]
        exact keep slot inWrites
      exact (same.frame.registers slot kept).symm
    · rw [atPc]
      exact fun id available _ overwritten => separate id available overwritten

/-- Return events and resumed states agree, including returns through
a call saved in the selected function. -/
theorem PeepholeCallers.match_return
    {linked : LinkedPeephole run coordinates source target external} {old new : State World}
    {masks : List (Nat → Bool)} {mask : Nat → Bool}
    (callers : PeepholeCallers linked runtime masks old.stack new.stack)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (same : StateAgreement coordinates.layout mask masks old new) (values : List FullVal) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (returnValues old values) (returnValues new values) := by
  refine (same.returnValues values).mapBoth ?_ ?_
  · intro trace after next returned returnedTarget paired reachable
    exact callers.restore rowsFit returned returnedTarget reachable paired
  · intro trace after next blocked _ _
    unfold returnValues at blocked
    split at blocked <;> (split at blocked <;> cases blocked)

/-- Each matched call keeps the relation across a callee entry, an
inline result, or a tail return through the previous caller. -/
theorem PeepholeCallers.call_post
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    {active : ReplacementActivation run.replacement source target runtime before}
    {masks : List (Nat → Bool)} {call : Term} {mode : CallMode}
    (callers : PeepholeCallers linked runtime masks before.stack compared.stack)
    (reachable : ProgramReachable runtime source before)
    (same : StateAgreement coordinates.layout (linked.maskAt active.start) masks before compared)
    (registers : activationRegisters active linked compared.frame.regs)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (entriesFixed : ∀ id ∈ linked.original.entry.params.val, replacementId run.resolved id = id)
    (bounded : ∀ id ∈ linked.original.entry.params.val, id.val < run.original.val_types.val.length)
    (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control call))
    (modeAt : controlCallMode call = some mode)
    (writeAliases : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
      CallWriteAliases linked before.frame.point.pc ((callDestinations mode).getD []))
    (savedFresh : (∃ writes, callDestinations mode = some writes) → activationFresh active linked compared.advance.frame) :
    CallPost coordinates.layout (linked.maskAt active.start) masks linked.maskAt (ReferenceEntry input)
      mode before compared (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t) := by
  constructor
  · intro process point args next targetNext allowed entered enteredTarget after reachableNext
    exact PairedPeephole.enter_call entriesFixed bounded reachable callers same registers read modeAt
      writeAliases savedFresh process args allowed entered enteredTarget after reachableNext
  · intro process dst value inlineSlot
    dsimp only
    intro after reachableNext
    let left : Continuation := ⟨before.advance.frame, dst, none, none⟩
    let right : Continuation := ⟨compared.advance.frame, dst, none, none⟩
    let s : State World := { before with process, stack := left :: before.stack }
    let t : State World := { compared with process, stack := right :: compared.stack }
    have destinations := inline_call_destination inlineSlot
    have safe : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
        CallWriteAliases linked before.frame.point.pc [dst] := by
      simpa only [destinations, Option.getD_some] using writeAliases
    have saved : PeepholeCallers linked runtime (linked.maskAt active.start :: masks) s.stack t.stack :=
      .cons active reachable registers (savedFresh ⟨_, destinations⟩) same.frame.registers rfl read
        (call_mode_nonlocal modeAt) rfl (call_continuation modeAt destinations _) safe callers
    have originalReturn : returnValues s [value] =
        .next [] ({before with process}.advance.withRegs (before.frame.regs.write dst value)) := rfl
    have targetReturn : returnValues t [value] =
        .next [] ({compared with process}.advance.withRegs (compared.frame.regs.write dst value)) := rfl
    exact saved.restore (mask := linked.maskAt active.start) rowsFit originalReturn targetReturn reachableNext after
  · intro process values next targetNext trace _ returned returnedTarget after reachableNext
    exact callers.restore (old := {before with process}) (new := {compared with process})
      rowsFit returned returnedTarget reachableNext after

theorem LinkedPeephole.exported_initial_pair
    (linked : LinkedPeephole run coordinates source target external)
    (verified : ssa.verify.verify_code run.original = .ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (call : ExportedCall) (process : Process World) {s t : Point}
    (valid : call.ValidFor source) (sourceEntry : call.entry source = some s)
    (targetEntry : call.entry target = some t) :
    PairedPeephole linked runtime (State.initial s process call.args) (State.initial t process call.args) := by
  have located := coordinates.layout.exportedCall_entry call linked.reference_tables.1
  rw [sourceEntry, targetEntry] at located
  have relocated : t = coordinates.layout.point s := Option.some.inj located
  rw [relocated]
  exact PairedPeephole.at_export linked
    (run.entry_alias_fixed linked.original.entryRead verified codeFit tableFit within)
    (fun id member => linked.entry_param_bounded verified codeFit member)
    call process valid sourceEntry

private theorem selected_at_source_pc {state : State World}
    (active : ReplacementActivation run.replacement source target runtime state)
    (moduleAt : state.currentModule = run.original.mod_atom.val)
    (start : run.replacement.referenceBase ≤ state.frame.point.pc)
    (stop : state.frame.point.pc < blockPc run.original run.replacement.referenceBase run.original.blocks.val.length) :
    active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ := by
  obtain ⟨original, updated, base, relocated, before, after, placed, resolvedBefore, resolvedAfter,
    sourceLink, targetLink, process, args, history⟩ := active
  have sameModule := history.functionRun.inModule.symm.trans moduleAt
  have within := history.functionRun.inFunction before.closed
  change base ≤ state.frame.point.pc ∧ state.frame.point.pc < base + before.compiled.size at within
  rw [← before.end_pc] at within
  cases placed with
  | otherModule different => exact (different sameModule).elim
  | before prior => omega
  | after _ later => exact (Nat.not_lt_of_ge (later.trans within.1) stop).elim
  | selected => rfl

theorem selected_at_coordinate {state : State World}
    (active : ReplacementActivation run.replacement source target runtime state)
    {row : U32} {column : Nat} {block : ssa.SsaBlock}
    (moduleAt : state.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block) (inside : column ≤ block.instrs.val.length)
    (pc : state.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ := by
  have lower : run.replacement.referenceBase ≤ state.frame.point.pc := by
    rw [pc, reference_blockPc_add_base]
    omega
  have upper : state.frame.point.pc < blockPc run.original run.replacement.referenceBase run.original.blocks.val.length := by
    rw [pc, RowCompaction.blockPc_rowOffset, RowCompaction.blockPc_rowOffset]
    have offset := Licm.offset_in_rows rowAt inside
    omega
  exact selected_at_source_pc active moduleAt lower upper

theorem ReplacementActivation.ne_selected_of_other
    {linked : LinkedPeephole run coordinates source target external} {state : State World}
    (active positioned : ReplacementActivation run.replacement source target runtime state)
    (away : positioned.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩) :
    active.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ := by
  intro selected
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  have inside := history.functionRun.inFunction linked.original.closed
  change run.replacement.referenceBase ≤ state.frame.point.pc ∧
    state.frame.point.pc < run.replacement.referenceBase + linked.original.compiled.size at inside
  rw [← linked.original.end_pc] at inside
  exact away (selected_at_source_pc positioned history.functionRun.inModule inside.1 inside.2)

/-- The paired source state at a selected instruction carries the active
function history needed to replay that particular production chunk. -/
theorem PairedPeephole.history_at {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block) (inside : column ≤ block.instrs.val.length)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ process args, ReferenceRun linked.original.cfg runtime source process args before.stack before := by
  obtain ⟨active, _, _, _, _, _⟩ := paired
  obtain ⟨process, args, _, history, _, _⟩ :=
    linked.selected_activation active (selected_at_coordinate active moduleAt rowAt inside pc)
  exact ⟨process, args, history⟩

private theorem LinkedPeephole.saved_fresh_continuation
    (linked : LinkedPeephole run coordinates source target external)
    {before compared : State World} {active : ReplacementActivation run.replacement source target runtime before}
    {masks : List (Nat → Bool)} (same : StateAgreement coordinates.layout (linked.maskAt active.start) masks before compared)
    (fresh : activationFresh active linked compared.frame)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {call : Term} {mode : CallMode} {snapshot : Slice ssa.ValId}
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (piece : (coordinates.chunks row.val)[column]? = some [staged])
    (remapped : opt.ir.instr_subst_uses instruction snapshot = ok staged)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.control call))
    (modeAt : controlCallMode call = some mode)
    (aliases : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
      CallWriteAliases linked before.frame.point.pc ((callDestinations mode).getD []))
    (keeps : ∃ writes, callDestinations mode = some writes) :
    activationFresh active linked compared.advance.frame := by
  intro selected
  obtain ⟨writes, destinations⟩ := keeps
  have saves := Licm.lowered_saving_call_opcode lowered modeAt
  obtain ⟨body, original, moved⟩ := linked.retained_call_instruction rowAt atInstruction piece remapped saves
  obtain ⟨actual, loaded, compiles⟩ := linked.original.instruction_at rowAt atInstruction
  have exactCall := (Option.some.inj (original.symm.trans loaded)).trans (Option.some.inj (compiles.symm.trans lowered))
  subst body
  obtain ⟨operation, rewritten, targetCall⟩ : ∃ targetCall,
      rewriteBlock (coordinates.layout run.original.mod_atom.val)
        (selectedOperandRewrite linked.original.entry.params.val run.resolved (some snapshot)) (.control call) =
        .control targetCall ∧ controlCallMode targetCall = some mode := by
    cases call <;> exact ⟨_, rfl, modeAt⟩
  obtain ⟨_, targetBlock, _, updated, _, _⟩ := (coordinates.row rowAt).code
  obtain ⟨_, stagedAt, _⟩ := coordinates.instruction_at rowAt updated piece
    (show ([staged] : List ssa.SsaInstr)[0]? = some staged from rfl)
  rw [Nat.add_zero] at stagedAt
  let whereAt : Licm.SourcePoint run.updated := ⟨row, targetBlock, updated,
    coordinates.column row.val column, (List.getElem?_eq_some_iff.mp stagedAt).1.le⟩
  have targetPc : compared.frame.point.pc = whereAt.pc run.replacement.referenceBase := by
    have mapped := congrArg Point.pc same.point
    change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at mapped
    rw [mapped, moduleAt, pc, coordinates.address rowAt (List.getElem?_eq_some_iff.mp atInstruction).1.le]
    rfl
  have address : whereAt.pc run.replacement.referenceBase = coordinates.layout run.original.mod_atom.val
      (blockPc run.original run.replacement.referenceBase row.val + column) :=
    (coordinates.address rowAt (List.getElem?_eq_some_iff.mp atInstruction).1.le).symm
  have targetRead : (target.blocks run.updated.mod_atom.val)[whereAt.pc run.replacement.referenceBase]? =
      some (.control operation) := by
    rw [linked.linked.moduleAtom, address, moved, rewritten]
  have edge : linked.updated.cfg.edge (whereAt.pc run.replacement.referenceBase)
      (whereAt.pc run.replacement.referenceBase + 1) writes := by
    simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, targetRead] using
      call_continuation targetCall destinations (whereAt.pc run.replacement.referenceBase)
  have keepsFresh : ∀ id : ssa.ValId, slot linked.updated.entry.params.val id ∈ writes →
      id.val < run.original.val_types.val.length := by
    intro id present
    by_contra outside
    have omitted := linked.omitted_fresh (Nat.le_of_not_gt outside)
    rw [linked.entryParams] at present
    have fixed := (aliases selected).1 (slot linked.original.entry.params.val id) (by simpa only [destinations, Option.getD_some] using present)
    rw [fixed] at omitted
    cases omitted
  have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ rowsFit
  have known : PeepholeFreshAt linked compared := fresh selected
  change ScopedFreshIntegerRegisters linked.updated _ _ compared.frame.point.pc compared.frame.regs at known
  rw [targetPc] at known
  change ScopedFreshIntegerRegisters linked.updated _ _ (compared.frame.point.pc + 1) compared.frame.regs
  rw [targetPc]
  intro id value allocated fact available read
  exact known.continuation targetRows edge keepsFresh allocated fact available read

/-- Replay an actual saving call at its production chunk, including its
callee entry and both ways the result can be assigned. -/
theorem PairedPeephole.replay_saving_call
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {call : Term} {mode : CallMode}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (atInstruction : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase
      linked.original.entry.params.val instruction linked.original.link = some (.control call))
    (modeAt : controlCallMode call = some mode)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (separate : ∀ id, ReferenceValueInScope linked.original id before.frame.point.pc →
      slot linked.original.entry.params.val (replacementId run.resolved id) ∈ (callDestinations mode).getD [] →
      slot linked.original.entry.params.val id ∈ (callDestinations mode).getD []) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have inside := (List.getElem?_eq_some_iff.mp atInstruction).1
  have selected := selected_at_coordinate active moduleAt rowAt inside.le pc
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  have existsChunk : column < (coordinates.chunks row.val).length := by
    rw [(coordinates.row rowAt).sourceWidth]
    exact inside
  let chunk := (coordinates.chunks row.val)[column]
  have piece : (coordinates.chunks row.val)[column]? = some chunk := List.getElem?_eq_getElem existsChunk
  obtain ⟨start, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inside.le piece pc
  have saves := Licm.lowered_saving_call_opcode lowered modeAt
  obtain ⟨opcode, cursor, after, found, reached, ran, prefixAt, outputAt⟩ := site.origin
  cases Option.some.inj (found.symm.trans atInstruction)
  obtain ⟨rewritten, remapped, _, _, _, output⟩ := peephole_saving_call saves ran
  rw [prefixAt, outputAt] at output
  have exactChunk : chunk = [rewritten] := List.append_cancel_left output
  have within := run.raw_substitution_within verified codeFit
  have aliases := entry.snapshot_resolves rowAt reached inside.le verified codeFit tableFit within fixed
  obtain ⟨body, loaded, translated⟩ := linked.original.instruction_at rowAt atInstruction
  have read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control call) := by
    rw [moduleAt, pc, loaded, Option.some.inj (translated.symm.trans lowered)]
  have safety : active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩ →
      CallWriteAliases linked before.frame.point.pc ((callDestinations mode).getD []) := by
    intro _
    cases destinations : callDestinations mode with
    | none => simp [CallWriteAliases]
    | some written =>
      rw [Option.getD_some, pc]
      exact linked.saving_call_writes rowAt atInstruction site entry lowered modeAt destinations verified
        codeFit tableFit (pc ▸ (by simpa only [destinations, Option.getD_some] using separate))
  have bounded (id : ssa.ValId) (member : id ∈ linked.original.entry.params.val) :=
    linked.entry_param_bounded verified codeFit member
  have post := callers.call_post reachable same registers.1 rowsFit
    (run.entry_alias_fixed linked.original.entryRead verified codeFit tableFit within) bounded read modeAt safety
    (linked.saved_fresh_continuation same registers.2 rowsFit moduleAt rowAt atInstruction pc
      (exactChunk ▸ piece) remapped lowered modeAt safety)
  exact (linked.retained_call_steps rowAt atInstruction (exactChunk ▸ piece) remapped lowered modeAt
    (call_mode_nonlocal modeAt) verified codeFit edgesFit reachable history pc same (registers.1 selected) aliases
    post (callers.match_return rowsFit same))

/-- A tail call in the edited function consumes the final terminator
snapshot and may either enter a callee or return through the saved stack. -/
theorem PairedPeephole.replay_tail
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {block : ssa.SsaBlock} {call : Term}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length)
    (lowered : CoreToFullSsa.term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some call)
    (modeAt : controlCallMode call = some .tail)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have selected := selected_at_coordinate active moduleAt rowAt (Nat.le_refl _) pc
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  obtain ⟨body, loaded, translated⟩ := linked.original.terminator_at rowAt
  have read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control call) := by
    rw [moduleAt, pc, loaded, Option.some.inj (translated.symm.trans lowered)]
  have within := run.raw_substitution_within verified codeFit
  have post := callers.call_post reachable same registers.1 rowsFit
    (run.entry_alias_fixed linked.original.entryRead verified codeFit tableFit within)
    (fun id member => linked.entry_param_bounded verified codeFit member) read modeAt
    (fun _ => by simp [CallWriteAliases, callDestinations]) (by rintro ⟨_, none⟩; cases none)
  exact linked.retained_tail_steps rowAt lowered modeAt verified codeFit edgesFit reachable history pc
    same (registers.1 selected) tableFit within fixed post (callers.match_return rowsFit same)

theorem PairedPeephole.replay_branch
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {block : ssa.SsaBlock} {condition : Operand} {yes no : Edge}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length)
    (lowered : CoreToFullSsa.term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link = some (.condBr condition yes no))
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (separate : ∀ {trace : Trace} {after : State World} {writes : List Nat},
      step runtime source before = .next trace after →
      (after.frame.point.pc, writes) ∈ controlSuccessors before.frame.point.pc [] (.condBr condition yes no) →
      ∀ id, ReferenceValueInScope linked.original id before.frame.point.pc →
        ReferenceValueInScope linked.original id after.frame.point.pc →
        slot linked.original.entry.params.val (replacementId run.resolved id) ∈ writes →
        slot linked.original.entry.params.val id ∈ writes) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have selected := selected_at_coordinate active moduleAt rowAt (Nat.le_refl _) pc
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  have within := run.raw_substitution_within verified codeFit
  obtain ⟨matched, effects⟩ := linked.retained_branch_steps rowAt lowered verified codeFit edgesFit history pc same
    (registers.1 selected) tableFit within fixed
  obtain ⟨blockTerm, loaded, translated⟩ := linked.original.terminator_at rowAt
  have read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control (.condBr condition yes no)) := by
    rw [moduleAt, pc, loaded, Option.some.inj (translated.symm.trans lowered)]
  have localPoint : ssaLocalPoint source before = true := by simp [ssaLocalPoint, read, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  refine matched.mapBoth ?_ ?_
  · intro trace after next ran ranTarget agreed _
    obtain ⟨writes, arm, sourceWrites, targetWrites, sourceStack, moduleSame, targetStack, targetEdge⟩ := effects ran ranTarget
    let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, block.instrs.val.length, Nat.le_refl _⟩
    have pointAt : point.pc run.replacement.referenceBase = before.frame.point.pc := pc.symm
    have edge : linked.original.cfg.edge (point.pc run.replacement.referenceBase) after.frame.point.pc writes := by
      rw [pointAt]
      have found := moduleAt ▸ read
      simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, found] using arm
    obtain ⟨destination, _, targetBlock, targetAt, _, assignments⟩ := lowered_terminator_transfer lowered arm
    have fixedWrites (id : ssa.ValId) (written : slot linked.original.entry.params.val id ∈ writes) :
        replacementId run.resolved id = id := by
      rw [assignments] at written
      obtain ⟨param, member, equality⟩ := List.mem_map.mp written
      have equal := slot_injective _ equality
      exact equal ▸ run.parameter_alias_fixed targetAt verified codeFit tableFit within param member
    have sameWrites (physical : Nat) (written : physical ∈ writes) :
        next.frame.regs physical = after.frame.regs physical := by
      have atParam := written
      rw [assignments] at atParam
      obtain ⟨id, member, rfl⟩ := List.mem_map.mp atParam
      obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ := BeamcProofs.Ssa.verify_dom_checks run.original verified
      have bounded := (Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered codeFit) collected).2
        id (List.mem_flatMap.mpr ⟨targetBlock, List.mem_of_getElem? targetAt, List.mem_append_left _ member⟩)
      have kept : linked.maskAt active.start (slot linked.original.entry.params.val id) = false := by
        classical
        simp [LinkedPeephole.maskAt, selected, LinkedPeephole.omittedRegister,
          show ∃ value : ssa.ValId, value.val < run.original.val_types.val.length ∧
            slot linked.original.entry.params.val value = slot linked.original.entry.params.val id ∧
            replacementId run.resolved value = value from ⟨id, bounded, rfl, fixedWrites id written⟩]
      exact (agreed.frame.registers _ kept).symm
    have scope := ScopedRegisterAgreement.matched_writes rowsFit edge (pointAt.symm ▸ registers.1 selected)
      sourceWrites targetWrites sameWrites fixedWrites (fun id available valid moved =>
        separate ran arm id (pointAt ▸ available) valid moved)
    refine PairedPeephole.take_local active reachable callers
      (scopedStep_next.mpr ⟨ran, localPoint, sourceStack, moduleSame⟩) targetStack agreed (fun _ => scope) ?_
    intro _
    obtain ⟨_, targetRow, _, targetRowAt, _, _⟩ := (coordinates.row rowAt).code
    let targetPoint : Licm.SourcePoint run.updated := ⟨row, targetRow, targetRowAt,
        targetRow.instrs.val.length, Nat.le_refl _⟩
    have targetPosition : compared.frame.point.pc = targetPoint.pc run.replacement.referenceBase := by
      have mapped := congrArg Point.pc same.point
      change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at mapped
      rw [mapped, moduleAt, pc, coordinates.terminator_address rowAt targetRowAt]
      rfl
    have known : PeepholeFreshAt linked compared := registers.2 selected
    change ScopedFreshIntegerRegisters linked.updated _ _ compared.frame.point.pc compared.frame.regs at known
    rw [targetPosition] at known targetEdge
    have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ rowsFit
    intro id value fresh fact available read
    refine known.no_fresh_writes targetRows targetEdge targetWrites ?_ fresh fact available read
    intro slotId written
    rw [linked.entryParams, assignments] at written
    obtain ⟨param, appears, exactSlot⟩ := List.mem_map.mp written
    obtain ⟨_, _, _, _, _, _, numbered, collected, _⟩ := BeamcProofs.Ssa.verify_dom_checks run.original verified
    exact (slot_injective _ exactSlot) ▸ (Gvn.collect_defs_layout (Gvn.verifier_definition_nodes_fit numbered codeFit) collected).2
      param (List.mem_flatMap.mpr ⟨targetBlock, List.mem_of_getElem? targetAt, List.mem_append_left _ appears⟩)
  · intro trace after next blocked _ _
    exact (Licm.reference_step_unblocked linked.sourceTranslation blocked).elim

/-- Writes to hidden fresh slots preserve both the active register relation
and the linked caller stack. Keep the PC anchored at the chunk start
until the retained terminal instruction is matched. -/
theorem PairedPeephole.with_hidden_prefix_regs
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {regs : RegFile} {writes : List Nat}
    (inSelected : ∀ active : ReplacementActivation run.replacement source target runtime before,
      active.start = ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩)
    (effect : RegisterEffect compared.frame.regs regs writes)
    (hidden : ∀ physical ∈ writes, linked.omittedRegister physical = true)
    (kept : ∀ id, ReferenceValueInScope linked.original id before.frame.point.pc →
      slot linked.original.entry.params.val (replacementId run.resolved id) ∉ writes)
    (fresh : PeepholeFreshAt linked (compared.withRegs regs)) :
    PairedPeephole linked runtime before (compared.withRegs regs) := by
  obtain ⟨active, masks, reachable, callers, same, scope⟩ := paired
  have visible : RegistersAgree (linked.maskAt active.start) before.frame.regs regs := by
    intro physical shown
    have untouched : physical ∉ writes := by
      intro changed
      have impossible := hidden physical changed
      simp only [LinkedPeephole.maskAt, ite_eq_left (inSelected active), impossible] at shown
      exact Bool.noConfusion shown
    exact (same.frame.registers physical shown).trans (effect.unchanged physical untouched).symm
  refine ⟨active, masks, reachable, callers, ?_, ?_, fun _ => fresh⟩
  · have adjusted := same.withRegs visible
    cases before
    exact adjusted
  · intro selected id available
    exact (effect.unchanged _ (kept id available)).trans (scope.1 selected id available)

/-- Replay the retained terminal instruction after zero or more hidden
writes, using the register agreement at the end of the prefix. -/
theorem PairedPeephole.replay_retained_at_end
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {primitive : PrimBlock} {leading : List ssa.SsaInstr}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim primitive))
    (piece : (coordinates.chunks row.val)[column]? = some (leading ++ [staged]))
    (failure : leading.length = 0 ∨ primitive.failBlock = none)
    {start cursor after : PeepholeRowState}
    (entry : PeepholeRowEntry run row start)
    (reached : PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor)
    (ran : opt.fold.peephole_instr cursor.fn cursor.facts fi input.literals.deref instruction
      cursor.origins cursor.output = ok (after.fn, after.facts, after.origins, after.output))
    (written : after.output.val = cursor.output.val ++ (leading ++ [staged]))
    (scan : opt.ir.instr_subst_uses instruction cursor.origins.subst.deref = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (typedAliases : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (dominates : AliasDefinitionsDominate linked.original (replacementId run.resolved))
    (prefixFresh : PeepholeFreshAt linked (compared.atPc (compared.frame.point.pc + leading.length))) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target (compared.atPc (compared.frame.point.pc + leading.length))) := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  have selected := selected_at_coordinate active moduleAt rowAt inside.le pc
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  have within := run.raw_substitution_within verified codeFit
  have aliases := entry.snapshot_resolves rowAt reached inside.le verified codeFit tableFit within fixed
  have last : (leading ++ [staged])[leading.length]? = some staged := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨matched, effects⟩ := linked.retained_primitive_at_end rowAt instructionAt piece last
    (by simp only [List.length_append, List.length_singleton]) failure scan types typedAliases lowered
    verified codeFit edgesFit reachable history pc same (registers.1 selected) aliases
  obtain ⟨body, loaded, translated⟩ := linked.original.instruction_at rowAt instructionAt
  have read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim primitive) := by
    rw [moduleAt, pc, loaded, Option.some.inj (translated.symm.trans lowered)]
  have localPoint : ssaLocalPoint source before = true := by simp [ssaLocalPoint, read, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  have nonempty : cursor.output ≠ after.output := by
    intro same
    have lengths := congrArg List.length (same ▸ written)
    simp only [List.length_append, List.length_singleton] at lengths
    omega
  have capacity := block.instrs.slice.property
  let index : Usize := UScalar.ofNatCore column
    (Nat.lt_of_lt_of_le inside (Nat.le_trans capacity (by simp only [Usize.max, Usize.numBits]; exact Nat.sub_le ..)))
  have indexAt : index.val = column := UScalar.ofNatCore_val_eq ..
  have fixedDestination (id : ssa.ValId) (defines : id ∈ verifierDestinations instruction) :
      replacementId run.resolved id = id :=
    entry.retained_destination_fixed rowAt (indexAt.symm ▸ instructionAt) (indexAt.symm ▸ reached)
      ran nonempty verified codeFit tableFit defines
  refine matched.mapBoth ?_ ?_
  · intro trace resumed next ranSource ranTarget agreed _
    obtain ⟨writes, successor, sourceWrites, targetWrites, sourceStack, moduleSame, targetStack, targetEdge⟩ :=
      effects ranSource ranTarget
    let point : Licm.SourcePoint run.original := ⟨row, block, rowAt, column, inside.le⟩
    have pointAt : point.pc run.replacement.referenceBase = before.frame.point.pc := pc.symm
    have edge : linked.original.cfg.edge (point.pc run.replacement.referenceBase) resumed.frame.point.pc writes := by
      rw [pointAt]
      have found := moduleAt ▸ read
      simpa only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, found] using successor
    have written : writes = [] ∨ writes = (verifierDestinations instruction).map (slot linked.original.entry.params.val) := by
      rcases lowered_instruction_transfer lowered successor with ⟨_, exactWrites⟩ | ⟨_, _, _, _, empty, _⟩
      · exact .inr exactWrites
      · exact .inl empty
    have defined {physical : Nat} (wasWritten : physical ∈ writes) :
        ∃ id, id ∈ verifierDestinations instruction ∧ slot linked.original.entry.params.val id = physical := by
      rcases written with empty | exactWrites
      · exact (List.not_mem_nil (empty ▸ wasWritten)).elim
      · rw [exactWrites] at wasWritten
        exact List.mem_map.mp wasWritten
    have fixedWrites (id : ssa.ValId) (wasWritten : slot linked.original.entry.params.val id ∈ writes) :
        replacementId run.resolved id = id := by
      obtain ⟨actual, defines, eq⟩ := defined wasWritten
      exact (slot_injective _ eq) ▸ fixedDestination actual defines
    have sameWrites (physical : Nat) (wasWritten : physical ∈ writes) :
        next.frame.regs physical = resumed.frame.regs physical := by
      obtain ⟨id, defines, rfl⟩ := defined wasWritten
      have bounded := Licm.verified_destination_bounds verified codeFit
        (List.mem_of_getElem? rowAt) (List.mem_of_getElem? instructionAt) id defines
      classical
      have existsId : ∃ value : ssa.ValId, value.val < run.original.val_types.val.length ∧
          slot linked.original.entry.params.val value = slot linked.original.entry.params.val id ∧
          replacementId run.resolved value = value := ⟨id, bounded, rfl, fixedDestination id defines⟩
      have kept : linked.maskAt active.start (slot linked.original.entry.params.val id) = false := by
        simp [LinkedPeephole.maskAt, selected, LinkedPeephole.omittedRegister, existsId]
      exact (agreed.frame.registers _ kept).symm
    have path := reference_history_path history
    rw [← pointAt] at path
    have scope := ScopedRegisterAgreement.matched_writes rowsFit edge (pointAt.symm ▸ registers.1 selected)
      sourceWrites targetWrites sameWrites fixedWrites (fun _ _ available overwritten =>
        reference_edge_separates_alias linked.original verified codeFit rowsFit point edge path available overwritten dominates)
    refine PairedPeephole.take_local active reachable callers
      (scopedStep_next.mpr ⟨ranSource, localPoint, sourceStack, moduleSame⟩) targetStack agreed (fun _ => scope) ?_
    intro _
    obtain ⟨_, targetBlock, _, targetAt, _, _⟩ := (coordinates.row rowAt).code
    obtain ⟨_, emittedAt, _⟩ := coordinates.instruction_at rowAt targetAt piece last
    let targetPoint : Licm.SourcePoint run.updated := ⟨row, targetBlock, targetAt,
        coordinates.column row.val column + leading.length, (List.getElem?_eq_some_iff.mp emittedAt).1.le⟩
    have targetPosition : compared.frame.point.pc + leading.length = targetPoint.pc run.replacement.referenceBase := by
      have mapped := congrArg Point.pc same.point
      change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at mapped
      rw [mapped, moduleAt, pc, coordinates.address rowAt inside.le, Nat.add_assoc]
      rfl
    change ScopedFreshIntegerRegisters linked.updated _ _ (compared.frame.point.pc + leading.length) compared.frame.regs at prefixFresh
    change linked.updated.cfg.edge (compared.frame.point.pc + leading.length) next.frame.point.pc writes at targetEdge
    rw [targetPosition] at prefixFresh targetEdge
    have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ rowsFit
    intro id value fresh fact available read
    refine prefixFresh.no_fresh_writes targetRows targetEdge targetWrites ?_ fresh fact available read
    intro slotId wasWritten
    rw [linked.entryParams] at wasWritten
    obtain ⟨actual, defines, exactSlot⟩ := defined wasWritten
    exact (slot_injective _ exactSlot) ▸ Licm.verified_destination_bounds verified codeFit (List.mem_of_getElem? rowAt)
      (List.mem_of_getElem? instructionAt) actual defines
  · intro trace after next blocked _ _
    exact (Licm.reference_step_unblocked linked.sourceTranslation blocked).elim

/-- A retained primitive with one emitted instruction uses the verified
source destinations on success and writes nothing on its failure edge. -/
theorem PairedPeephole.replay_retained_primitive
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction staged : ssa.SsaInstr}
    {primitive : PrimBlock}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (lowered : CoreToFullSsa.instr run.original run.replacement.referenceBase linked.original.entry.params.val
      instruction linked.original.link = some (.prim primitive))
    (piece : (coordinates.chunks row.val)[column]? = some [staged])
    (kept : ∀ {start cursor after : PeepholeRowState},
      PeepholeRowEntry run row start →
      PeepholeRow input.literals.deref fi block.instrs 0#usize start column cursor →
      opt.fold.peephole_instr cursor.fn cursor.facts fi input.literals.deref instruction
        cursor.origins cursor.output = ok (after.fn, after.facts, after.origins, after.output) →
      after.output.val = cursor.output.val ++ [staged] →
      opt.ir.instr_subst_uses instruction cursor.origins.subst.deref = ok staged)
    (types : ∀ id ∈ referenceTypeReads instruction, id.val < run.original.val_types.val.length)
    (typedAliases : ∀ id : ssa.ValId, run.updated.val_types.val[id.val]? =
      run.updated.val_types.val[(replacementId run.resolved id).val]?)
    (verified : ssa.verify.verify_code run.original = ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative)
    (dominates : AliasDefinitionsDominate linked.original (replacementId run.resolved)) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  have inside := (List.getElem?_eq_some_iff.mp instructionAt).1
  obtain ⟨_, _, history⟩ := paired.history_at moduleAt rowAt inside.le pc
  obtain ⟨_, entry, site⟩ := linked.visited_chunk history rowsFit rowAt inside.le piece pc
  obtain ⟨opcode, cursor, after, found, reached, ran, startAt, doneAt⟩ := site.origin
  cases Option.some.inj (found.symm.trans instructionAt)
  rw [← startAt] at doneAt
  have scan := kept entry reached ran doneAt
  have geometry : compared.atPc (compared.frame.point.pc + 0) = compared := by
    cases compared
    rfl
  have witness := paired
  obtain ⟨active, _, _, _, _, _, fresh⟩ := witness
  have known : PeepholeFreshAt linked compared := fresh (selected_at_coordinate active moduleAt rowAt (List.getElem?_eq_some_iff.mp instructionAt).1.le pc)
  simpa only [List.nil_append, List.length_nil, geometry] using
    paired.replay_retained_at_end (leading := []) moduleAt rowAt instructionAt pc lowered piece (.inl rfl)
      entry reached ran doneAt scan types typedAliases verified codeFit rowsFit edgesFit tableFit fixed dominates
      (by
        rw [List.length_nil, geometry]
        intro id value fresh fact available read
        exact known fresh fact available read)

/-- An unchanged activation uses the same call and return handling. Its
caller reads the same physical operands, so a saved frame needs no aliases. -/
theorem PairedPeephole.replay_unchanged_nonlocal
    {linked : LinkedPeephole run coordinates source target external} {before compared : State World}
    (paired : PairedPeephole linked runtime before compared)
    (positioned : ReplacementActivation run.replacement source target runtime before)
    (away : positioned.start ≠ ⟨run.original.mod_atom.val, run.replacement.referenceBase⟩)
    {call : Term} (read : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.control call))
    (nonlocal : ssaLocalBlock (.control call) = false)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (entriesFixed : ∀ id ∈ linked.original.entry.params.val, replacementId run.resolved id = id)
    (bounded : ∀ id ∈ linked.original.entry.params.val, id.val < run.original.val_types.val.length) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have different := ReplacementActivation.ne_selected_of_other (linked := linked) active positioned away
  obtain ⟨body, loaded, position⟩ := active.location
  cases Option.some.inj (loaded.symm.trans read)
  have targetPc : compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc :=
    congrArg Point.pc same.point
  have loadedTarget := linked.unchanged_code active different position
  have shape := reference_code_shape linked.sourceTranslation read
  have direct : DirectEntry input before.currentModule (.control call) := by
    have current : before.currentModule = active.originalFunction.mod_atom.val :=
      active.history.functionRun.inModule
    rw [current]
    exact position.direct_entry active.originalLink active.originalResolve
  have sourceHandlers := empty_reference_handlers linked.sourceTranslation reachable
  have targetHandlers := same.empty_handlers sourceHandlers
  have context (mode : CallMode) (modeAt : controlCallMode call = some mode) :
      MatchedCallContext coordinates.layout (linked.maskAt active.start) masks linked.maskAt
        (ReferenceEntry input) mode before compared
        (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t) := by
    refine ⟨same, ?_, sourceHandlers.1, targetHandlers.1, sourceHandlers.2, targetHandlers.2,
      callers.call_post reachable same registers.1 rowsFit entriesFixed bounded read modeAt
        (fun h => (different h).elim) (fun _ h => (different h).elim)⟩
    intro keeps
    obtain ⟨writes, saved⟩ : ∃ writes, callDestinations mode = some writes := by
      cases mode with
      | tail => exact (keeps rfl).elim
      | keep dst => exact ⟨[dst], rfl⟩
      | keepMany dsts => exact ⟨dsts, rfl⟩
    rw [targetPc]
    exact linked.unchanged_next active different (Licm.ReferenceInstructionAt.call_continuation_inside position modeAt saved)
  obtain ⟨exports, closures, _⟩ := linked.reference_tables
  rw [step, step, read, same.moduleAtom, targetPc, loadedTarget]
  exact reference_nonlocal_matches runtime shape nonlocal direct context exports closures
    (fun _ _ _ _ => linked_reference_function_entry linked.sourceTranslation linked.externalEntries)
    (fun _ _ _ => linked_reference_closure_entry linked.sourceTranslation)
    (callers.match_return rowsFit same) id (fun arg _ =>
      (same.frame.registers.read (operand := arg) (fun _ _ => by simp [LinkedPeephole.maskAt, different])).symm)

/-- A removed primitive advances the original activation and establishes the
new definition through its representative in the stationary target frame. -/
theorem PairedPeephole.erase_primitive
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {body : PrimBlock} {dst : ssa.ValId} {args : List FullVal} {value : FullVal}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some instruction)
    (destinations : verifierDestinations instruction = [dst])
    (piece : (coordinates.chunks row.val)[column]? = some [])
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column)
    (loaded : (source.blocks before.currentModule)[before.frame.point.pc]? = some (.prim body))
    (read : body.args.mapM (Operand.read before.frame.regs) = some args)
    (eval : body.op.eval runtime before.currentModule before.process args = .values [value] before.process [])
    (writes : body.replacements = [slot linked.original.entry.params.val dst])
    (removed : replacementId run.resolved dst ≠ dst)
    (savedValue : compared.frame.regs (slot linked.original.entry.params.val
      (replacementId run.resolved dst)) = some value) :
    ∃ after, step runtime source before = .next [] after ∧
      after.currentModule = before.currentModule ∧ after.frame.point.pc = before.frame.point.pc + 1 ∧
      PairedPeephole linked runtime after compared := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  have selected := selected_at_coordinate active moduleAt rowAt
    (List.getElem?_eq_some_iff.mp instructionAt).1.le pc
  have omitted : linked.maskAt active.start (slot linked.original.entry.params.val dst) = true := by
    rw [LinkedPeephole.maskAt, ite_eq_left selected]
    exact linked.omitted_alias removed
  obtain ⟨takes, agreement⟩ := coordinates.erased_primitive_step rowAt piece moduleAt pc loaded read eval
    writes omitted same
  let after := before.advance.withRegs (before.frame.regs.write (slot linked.original.entry.params.val dst) value)
  change step runtime source before = .next [] after at takes
  have localStep : ssaLocalStep runtime source before = .next [] after := by
    apply scopedStep_next.mpr
    exact ⟨takes, by simp [ssaLocalPoint, loaded, ssaLocalBlock, Spec.FullSsa.Block.isLocal], rfl, rfl⟩
  refine ⟨after, takes, rfl, rfl, PairedPeephole.take_local active reachable callers localStep rfl agreement ?_ registers.2⟩
  intro _
  have nextPc : after.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + (column + 1) := by
    change before.frame.point.pc + 1 = _
    rw [pc, Nat.add_assoc]
  have edge : linked.original.cfg.edge before.frame.point.pc after.frame.point.pc
      [slot linked.original.entry.params.val dst] := by
    change (before.frame.point.pc + 1, [slot linked.original.entry.params.val dst]) ∈
      (FunctionCfg.ofProgram source run.original.mod_atom.val _ _ []).successors before.frame.point.pc
    simp only [FunctionCfg.ofProgram, ← moduleAt, loaded, primitiveSuccessors, writes, List.mem_cons, eq_self, true_or]
  rw [nextPc] at edge
  rw [nextPc]
  exact ScopedRegisterAgreement.erased_write fits rowAt instructionAt destinations edge
    (registers.1 selected) savedValue

/-- At an actual selected return, both machines read the same saved
values and agree on the result of restoring the caller or finishing. -/
theorem PairedPeephole.replay_return
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {block : ssa.SsaBlock} {values : alloc.vec.Vec ssa.ValId}
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (isReturn : block.term = .Return values)
    (pc : before.frame.point.pc =
      blockPc run.original run.replacement.referenceBase row.val + block.instrs.val.length)
    (rowsFit : run.original.blocks.val.length < 2 ^ 32)
    (verified : ssa.verify.verify_code run.original = .ok 0#u8)
    (codeFit : instructionCount run.original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments run.original = .ok g → g.slist.val.length < 2 ^ 32)
    (tableFit : run.scanned.val_types.val.length ≤ 2 ^ 32)
    (within : run.rawSubstitution.val.length ≤ run.scanned.val_types.val.length)
    (fixed : ∀ (index : Nat) (representative : ssa.ValId), run.rawSubstitution.val[index]? = some representative →
      replacementId run.rawSubstitution.slice representative = representative) :
    MatchedMachineResult (fun s t => ProgramReachable runtime source s → PairedPeephole linked runtime s t)
      (step runtime source before) (step runtime target compared) := by
  obtain ⟨active, masks, _, callers, same, registers⟩ := paired
  have selected := selected_at_coordinate active moduleAt rowAt (Nat.le_refl _) pc
  obtain ⟨_, _, _, history, _, _⟩ := linked.selected_activation active selected
  have lowered : CoreToFullSsa.term run.original run.replacement.referenceBase linked.original.entry.params.val
      linked.original.resolve block.term linked.original.link =
        some (.retMany (values.val.map (CoreToFullSsa.operand linked.original.entry.params.val))) := by
    rw [isReturn]
    rfl
  obtain ⟨args, sourceExec, targetExec⟩ := linked.retained_return_execution rowAt lowered verified codeFit edgesFit
    history pc same (registers.1 selected) tableFit within fixed
  rw [sourceExec, targetExec]
  cases args with
  | none => exact .stuck
  | some values => exact callers.match_return rowsFit same values

/-- Matching retained reduction checks advance both activations and
preserve the scoped agreement because neither writes a register. -/
theorem PairedPeephole.replay_reductions
    {linked : LinkedPeephole run coordinates source target external}
    {before compared : State World} (paired : PairedPeephole linked runtime before compared)
    {row : U32} {column : Nat} {block : ssa.SsaBlock} {cost : U32}
    (fits : run.original.blocks.val.length < 2 ^ 32)
    (moduleAt : before.currentModule = run.original.mod_atom.val)
    (rowAt : run.original.blocks.val[row.val]? = some block)
    (instructionAt : block.instrs.val[column]? = some (.RedsCheck cost))
    (pc : before.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + column) :
    ∃ trace after next, step runtime source before = .next trace after ∧
      step runtime target compared = .next trace next ∧ PairedPeephole linked runtime after next := by
  obtain ⟨active, masks, reachable, callers, same, registers⟩ := paired
  obtain ⟨chunk, sourceCode, targetCode⟩ := linked.retained_reductions_code rowAt instructionAt
  have atSource : (source.blocks before.currentModule)[before.frame.point.pc]? =
      some (.control (.checkReductions cost.val)) := by rwa [moduleAt, pc]
  have atTarget : (target.blocks compared.currentModule)[compared.frame.point.pc]? =
      some (.control (.checkReductions cost.val)) := by
    have relocated := congrArg Point.pc same.point
    change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at relocated
    rwa [same.moduleAtom, relocated, moduleAt, pc]
  let charged := before.charge runtime cost.val
  let after := charged.2.advance
  let comparedCharge := compared.charge runtime cost.val
  let next := comparedCharge.2.advance
  have ran : step runtime source before = .next charged.1 after := by
    rw [step, atSource]
    rfl
  have ranTarget : step runtime target compared = .next comparedCharge.1 next := by
    rw [step, atTarget]
    rfl
  have matched := linked.retained_reductions_steps (runtime := runtime) rowAt instructionAt moduleAt pc same
  rw [ran, ranTarget] at matched
  have nextAgreement {first second : Trace} {s t : State World}
      (steps : StepAgreement coordinates.layout (linked.maskAt active.start) masks (.next first s) (.next second t)) :
      first = second ∧ StateAgreement coordinates.layout (linked.maskAt active.start) masks s t := by
    cases steps with
    | next agreement => exact ⟨rfl, agreement⟩
  obtain ⟨sameTrace, agreement⟩ := nextAgreement matched
  have localStep : ssaLocalStep runtime source before = .next charged.1 after := by
    apply scopedStep_next.mpr
    exact ⟨ran, by simp [ssaLocalPoint, atSource, ssaLocalBlock, Spec.FullSsa.Block.isLocal], rfl, rfl⟩
  refine ⟨charged.1, after, next, ran, sameTrace.symm ▸ ranTarget,
    PairedPeephole.take_local active reachable callers localStep rfl agreement ?_ ?_⟩
  swap
  · intro selected
    obtain ⟨_, targetBlock, _, targetAt, _, _⟩ := (coordinates.row rowAt).code
    obtain ⟨_, present, _⟩ := coordinates.instruction_at rowAt targetAt chunk
      (show ([.RedsCheck cost] : List ssa.SsaInstr)[0]? = some (.RedsCheck cost) from rfl)
    rw [Nat.add_zero] at present
    let targetPoint : Licm.SourcePoint run.updated := ⟨row, targetBlock, targetAt,
      coordinates.column row.val column, (List.getElem?_eq_some_iff.mp present).1.le⟩
    have targetPosition : compared.frame.point.pc = targetPoint.pc run.replacement.referenceBase := by
      have mapped := congrArg Point.pc same.point
      change compared.frame.point.pc = coordinates.layout before.currentModule before.frame.point.pc at mapped
      rw [mapped, moduleAt, pc, coordinates.address rowAt (List.getElem?_eq_some_iff.mp instructionAt).1.le]
      rfl
    have targetRead : (target.blocks run.updated.mod_atom.val)[compared.frame.point.pc]? =
        some (.control (.checkReductions cost.val)) := by
      rw [linked.linked.moduleAtom, ← moduleAt, ← same.moduleAtom]
      exact atTarget
    have targetEdge : linked.updated.cfg.edge (targetPoint.pc run.replacement.referenceBase) next.frame.point.pc [] := by
      rw [← targetPosition]
      change (compared.frame.point.pc + 1, []) ∈ _
      simp only [ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, targetRead, controlSuccessors]
      exact List.mem_cons_self
    have known : PeepholeFreshAt linked compared := registers.2 selected
    change ScopedFreshIntegerRegisters linked.updated _ _ compared.frame.point.pc compared.frame.regs at known
    rw [targetPosition] at known
    have targetRows : run.updated.blocks.val.length < 2 ^ 32 := run.function_frame.2.2.1.symm ▸ fits
    intro id value fresh fact available read
    exact known.no_fresh_writes targetRows targetEdge (.nil _) (by simp) fresh fact available read
  intro selected
  have nextPc : after.frame.point.pc = blockPc run.original run.replacement.referenceBase row.val + (column + 1) := by
    change before.frame.point.pc + 1 = _
    rw [pc, Nat.add_assoc]
  have edge : linked.original.cfg.edge before.frame.point.pc after.frame.point.pc [] := by
    change (before.frame.point.pc + 1, []) ∈
      (FunctionCfg.ofProgram source run.original.mod_atom.val _ _ []).successors before.frame.point.pc
    simp only [FunctionCfg.ofProgram, ← moduleAt, atSource, controlSuccessors, List.mem_cons, eq_self, true_or]
  rw [nextPc] at edge ⊢
  exact ScopedRegisterAgreement.no_write fits rowAt instructionAt rfl edge (registers.1 selected)

end BeamcProofs.Opt.FullPassSound.Fold
