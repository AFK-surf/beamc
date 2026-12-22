import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftRelocMore

namespace BeamcProofs.Sim.BeamToSsa.LiftBranchSites

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted
open LiftMixed LiftBranchTrace

def LinkedCase (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (original : ssa.SwitchCase) (edge : FullVal × FullSsa.Edge) : Prop :=
  edge.1 = LiftSsaExt.switchKey original.key ∧
    CoreToFullSsa.edge f base entry original.target original.args.val = some edge.2

/-- The linked terminator contains precisely the compacted cases and
default edge, with their ordered argument vectors passed to the real linker. -/
theorem linked_switch {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {external : Exports} {program : LiftSsaExt.Program} {base row : Nat} {block : ssa.SsaBlock}
    {id : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {defaultTarget : U32} {defaultArgs : alloc.vec.Vec ssa.ValId}
    (installed : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (atRow : f.blocks.val[row]? = some block)
    (switch : block.term = .Switch id kind cases defaultTarget defaultArgs) :
    ∃ (entry : ssa.SsaBlock) (edges : List (FullVal × FullSsa.Edge)) (fallback : FullSsa.Edge),
      f.blocks.val.head? = some entry ∧
      List.Forall₂ (LinkedCase f base entry.params.val) cases.val edges ∧
      CoreToFullSsa.edge f base entry.params.val defaultTarget defaultArgs.val = some fallback ∧
      program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + block.instrs.val.length⟩ =
        some (.select kind (CoreToFullSsa.operand entry.params.val id) edges fallback) := by
  obtain ⟨entry, tail, entryAt, lowered, fetched, _⟩ :=
    LiftSsaExt.linked_rows_at projected installed placed row block atRow
  rw [switch] at lowered
  simp only [LiftSsaExt.termBlock] at lowered
  obtain ⟨edges, table, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  obtain ⟨fallback, defaultAt, lowered⟩ := Option.bind_eq_some_iff.mp lowered
  refine ⟨entry, edges, fallback, entryAt, ?_, defaultAt, (Option.some.inj lowered).symm ▸ fetched⟩
  exact (List.mapM_eq_some_iff_forall₂.mp table).imp fun _ _ related => by
    obtain ⟨edge, lowered, pair⟩ := Option.map_eq_some_iff.mp related
    rw [← pair]
    exact ⟨rfl, lowered⟩

/-- Production compaction keeps the case keys, argument vectors, and
default argument vector on the linked table. This includes loop headers
inserted before the actual terminator PC. -/
theorem compacted_switch_site {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f)
    {external : Exports} {program : LiftSsaExt.Program} {base i : Nat} {original : ssa.SsaBlock}
    {id : ssa.ValId} {kind : ssa.SwitchKind} {cases : alloc.vec.Vec ssa.SwitchCase}
    {defaultTarget : U32} {args : alloc.vec.Vec ssa.ValId}
    (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (projected : LiftSsaExt.program (funIndex := funIndex) core external = some program)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    (atRow : lifted.emitted.blocks.val[i]? = some original)
    (reachable : LiftReachability.Reachable lifted.emitted.blocks i)
    (term : original.term = .Switch id kind cases defaultTarget args) :
    ∃ (ids : alloc.vec.Vec U32) (row defaultDense : U32) (block entry : ssa.SsaBlock)
        (updated : alloc.vec.Vec ssa.SwitchCase) (edges : List (FullVal × FullSsa.Edge))
        (fallback : FullSsa.Edge),
      f.blocks.val[row.val]? = some block ∧ f.blocks.val.head? = some entry ∧
      ids.val[defaultTarget.val]? = some defaultDense ∧
      CoreToFullSsa.edge f base entry.params.val defaultDense args.val = some fallback ∧
      updated.val.length = cases.val.length ∧
      (∀ (i : Nat) (c : ssa.SwitchCase), cases.val[i]? = some c → ∃ moved, updated.val[i]? = some moved ∧
        LiftEdges.RemappedCase (alloc.vec.Vec.deref ids) c moved) ∧
      List.Forall₂ (LinkedCase f base entry.params.val) updated.val edges ∧
      program.fetch ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row.val + block.instrs.val.length⟩ =
        some (.select kind (CoreToFullSsa.operand entry.params.val id) edges fallback) := by
  obtain ⟨_, ids, _, _, _, _, _, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits lifted.compaction
  obtain ⟨dense, moved, final, _, _, _, remapped, finalAt, _, _, finalTerm, _⟩ :=
    retained i original atRow reachable
  have rewriteTerm := remapped.2.2.2
  rw [term] at rewriteTerm
  obtain ⟨updated, defaultDense, shape, defaultAt, size, casesAt⟩ := LiftEdges.remap_switch rewriteTerm
  obtain ⟨entry, edges, fallback, head, linked, linkedDefault, fetched⟩ :=
    linked_switch lifted.installed placed projected finalAt (finalTerm.trans shape)
  exact ⟨ids, dense, defaultDense, final, entry, updated, edges, fallback, finalAt, head,
    by simpa only [BeamcProofs.Ssa.deref_val] using defaultAt, linkedDefault,
    size, casesAt, linked, fetched⟩

/-- A selected linked edge carries the successor's actual argument
bindings. Only the selected arm needs initialized operand registers. -/
theorem local_table {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program} {s t ready : State World}
    {site : FramePlacement core s.frame t.frame} {events : Trace}
    {instruction : LiftGuard.SourceSelect} {value : FullVal} {cases : List (FullVal × Nat)}
    {operand : FullSsa.Operand} {edges : List (FullVal × FullSsa.Edge)} {fallback : FullSsa.Edge}
    (setup : Prefix runtime program t ready events)
    (sourceAt : source.fetch s.frame.point = some (.select instruction))
    (subject : instruction.operand.read s.frame.regs = some value)
    (keys : instruction.readCases s.frame.regs = some cases)
    (targetAt : program.fetch ready.frame.point = some (.select instruction.kind operand edges fallback))
    (targetRead : operand.read ready.frame.regs = some value)
    {links : Nat → FullSsa.Edge → Prop}
    (paired : List.Forall₂ (fun a b => a.1 = b.1 ∧ links a.2 b.2) cases edges)
    (default : links instruction.fallback fallback)
    (successor : ∀ pc edge, links pc edge →
      ∃ writes, EdgeWrites ready edge writes ∧
        FrameSite core (s.atPc pc).frame ((writeEdge ready writes).atPc edge.target).frame) :
    LocalStepSite runtime source program s t site := by
  obtain ⟨writes, arguments, agrees⟩ := successor _ _ (select_paired paired default)
  exact .select sourceAt subject keys (.table setup targetAt targetRead
    (paired.imp fun _ _ pair => pair.1) arguments rfl) agrees

/-- A successful dispatch of either SELECT opcode produces the compact
table or the comparison loop followed by the resolved default jump. -/
theorem production_select_paths {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr}
    (found : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    (dispatch : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ value kind initial entries fallback args cases,
      kind = LiftLiteral.selectKind ins ∧
      (FnLift.terminate initial (.Switch value kind cases fallback args) = ok after ∨
        ∃ compared, FnLift.lift_select_fallback initial input value entries index = ok (.Ok (), compared) ∧
          FnLift.terminate compared (.Jump fallback args) = ok after) := by
  obtain ⟨selected, _⟩ := LiftLiteral.select_dispatch_parts found opcode dispatch
  obtain ⟨atInstruction, _, value, initial, _, entries, _, _, fallback, args, cases, _, atIndex,
    _, _, _, _, _, _, _, _, completed⟩ := LiftLiteral.lift_select_parts selected
  have same := Result.ok_injective (atIndex.symm.trans (LiftRegisters.indexed_of_getElem? _ _ _ found))
  subst atInstruction
  refine ⟨value, LiftLiteral.selectKind ins, initial, entries, fallback, args, cases, rfl, ?_⟩
  cases completed with
  | table terminate => exact .inl terminate
  | fallback compared terminate => exact .inr ⟨_, compared, terminate⟩

private theorem completed_raise {run : LiftLiteral.LiftResult Unit} {after : FnLift}
    (finished : LiftLiteral.continueLift run (fun _ next => ok (.Ok (), next)) = ok (.Ok (), after)) :
    run = ok (.Ok (), after) := by
  obtain ⟨⟨⟩, _, emitted, output⟩ := LiftLiteral.lift_continue_success finished
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective output)
  exact emitted

inductive FixedReason (state : FnLift) (input : LiftInput)
    (index : Usize) (ins : beam.BeamInstr) (tag : U32) : ssa.ValId → FnLift → Prop
  | atom {reason : ssa.ValId} {ready : FnLift} :
      FnLift.const_atom_g state tag = ok (reason, ready) →
      FixedReason state input index ins tag reason ready
  | tagged {arg : beam.BeamArg} {value atom reason : ssa.ValId}
      {readState atomState allocated ready : FnLift} :
      Slice.index_usize ins.args.deref 0#usize = ok arg →
      FnLift.read state input arg index = ok (.Ok value, readState) →
      FnLift.const_atom_g readState tag = ok (atom, atomState) →
      FnLift.new_val atomState .Term = ok (reason, allocated) →
      FnLift.emit allocated (.MakeTuple reason
        (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 2#usize [atom, value]))) false) = ok ready →
      FixedReason state input index ins tag reason ready

/-- Fixed-reason instructions share one production emitter. IF_END emits
an atom, and the four other arms construct a tagged two-field tuple. -/
theorem production_fixed_raise_paths {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beam.BeamInstr} {kind : LiftLiteral.RaiseKind}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = LiftLiteral.raiseOpcode kind)
    (dispatch : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ tag reason ready edge next,
      LiftLiteral.raiseTag input.extra kind = ok tag ∧ FixedReason state input index ins tag reason ready ∧
      FnLift.exc_edge ready input index = ok (.Ok edge, next) ∧
      match edge with
      | none => FnLift.terminate next (.Raise abi.EXC_ERROR reason) = ok after
      | some target =>
        ∃ raised, FnLift.prim0 next (.Raise abi.EXC_ERROR)
          (LiftGuard.singletonArgument reason) (some target) = ok raised ∧
          FnLift.terminate raised .Unreachable = ok after := by
  obtain ⟨emitted, _⟩ := LiftLiteral.raise_dispatch_parts found opcode dispatch
  unfold LiftLiteral.raiseBody at emitted
  obtain ⟨tag, tagAt, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp emitted
  cases kind with
  | ifEnd =>
    obtain ⟨⟨reason, ready⟩, atom, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
    obtain ⟨edge, next, lookedUp, finish⟩ :=
      LiftLiteral.raise_error_parts (completed_raise body)
    exact ⟨tag, reason, ready, edge, next, tagAt, .atom atom, lookedUp, finish⟩
  | badMatch | caseEnd | tryCaseEnd | badRecord =>
    obtain ⟨arg, indexed, body⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp body
    obtain ⟨_, _, _, _, reason, _, ready, read, atom, allocated, bundled, raised⟩ :=
      LiftLiteral.raise_tagged_parts (completed_raise body)
    obtain ⟨edge, next, lookedUp, finish⟩ := LiftLiteral.raise_error_parts raised
    exact ⟨tag, reason, ready, edge, next, tagAt, .tagged indexed read atom allocated bundled, lookedUp, finish⟩

/-- Operations that can carry a real compiled exception continuation. -/
inductive RaiseOp where
  | fixed
  | runtimeRaise (raw : Bool)

def RaiseOp.core : RaiseOp → ssa.PrimOp
  | .fixed => .Raise abi.EXC_ERROR
  | .runtimeRaise raw => if raw then .RawRaise else .ReRaise

def RaiseOp.model : RaiseOp → LiftSsaExt.Primitive
  | .fixed => .raise .error
  | .runtimeRaise raw => .reference (if raw then .rawRaise else .reRaise)

/-- The caught primitive is fetched from the installed block at its actual
instruction index, with the numbered handler edge and ordered SSA operands. -/
theorem linked_caught_raise {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {external : Exports} {tables : FullSsa.Program} {code : Nat → Array LiftSsaExt.Block}
    {base index row : Nat} {block landing : ssa.SsaBlock}
    {edge : ssa.BlockId} {args dsts : alloc.vec.Vec ssa.ValId}
    {handler : LiftSsaExt.ExceptionTarget} (op : RaiseOp)
    (installed : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (projected : LiftSsaExt.program (funIndex := none) core external = some (.extended tables code))
    (atRow : f.blocks.val[row]? = some block)
    (atIndex : block.instrs.val[index]? = some (.Prim dsts op.core args (some edge)))
    (atEdge : f.blocks.val[edge.val]? = some landing) (noParams : landing.params.val = [])
    (target : LiftSsaExt.exceptionTarget f base edge = some handler) :
    ∃ entry : ssa.SsaBlock, f.blocks.val.head? = some entry ∧
      (code f.mod_atom.val)[CoreToFullSsa.blockPc f base row + index]? =
        some (.caughtPrimitive op.model (args.val.map (CoreToFullSsa.operand entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot entry.params.val)) handler) := by
  obtain ⟨entry, _, head, _, _, linked⟩ := LiftSsaExt.linked_rows_at projected installed placed row block atRow
  obtain ⟨actual, lowering, fetched⟩ := linked index _ atIndex
  have expected : LiftSsaExt.instr (.ofProgram core) f base entry.params.val
      (.Prim dsts op.core args (some edge)) (CoreToFullSsa.programLink (funIndex := none) core) =
      some (.caughtPrimitive op.model (args.val.map (CoreToFullSsa.operand entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot entry.params.val)) handler) := by
    cases op with
    | fixed =>
      simpa only [RaiseOp.core, RaiseOp.model, abi.EXC_ERROR] using
        (LiftSsaExt.raise_instruction (names := .ofProgram core) (entry := entry.params.val)
          (link := CoreToFullSsa.programLink (funIndex := none) core) (args := args) (dsts := dsts) atEdge noParams target)
    | runtimeRaise raw => exact LiftSsaExt.runtime_raise_instruction raw atEdge noParams target
  change LiftSsaExt.instr _ _ _ _ _ _ = some actual at lowering
  rw [expected] at lowering
  exact ⟨entry, head, (Option.some.inj lowering).symm ▸ fetched⟩

end BeamcProofs.Sim.BeamToSsa.LiftBranchSites
