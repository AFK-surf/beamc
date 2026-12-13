import BeamcProofs.Top.LiftHopShared
import BeamcProofs.Sim.BeamToSsa.LiftRecvDecode
import BeamcProofs.Sim.BeamToSsa.LiftRecvTimed
import BeamcProofs.Sim.BeamToSsa.LiftRecvSend

/-!
# G4, `receive` family: site coverage

`receive_sites` closes `FamilySites .receive` (`Top/LiftHopGeneric.lean`): every continuing source
step at a receive-family instruction from a reachable agreeing pair is a `ContinuingSite`.
Same structure as #1267's `TrySites`.
-/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)
open private evalIndependent from BeamcProofs.Spec.FullPrim

/-! ## The receive-family instruction as decoded -/

theorem recvReference_of_family {i : FullBeam.Instr} (family : instrFamily (.reference i) = .receive) :
    LiftRecvDecode.recvReference i = true := by
  cases i with
  | exec op _ _ _ => cases op <;> simp_all [instrFamily, primFamily, LiftRecvDecode.recvReference, LiftRecvDecode.recvPrim]
  | _ => simp_all [instrFamily, LiftRecvDecode.recvReference]

private theorem fold_recv {source : LiftGuard.SourceProgram} {selected : Point → Bool} {point : Point}
    {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftIndirect.foldInstruction source selected point x) = .receive) :
    LiftIndirect.foldInstruction source selected point x = x := by
  revert family
  unfold LiftIndirect.foldInstruction
  split
  · split <;> simp [instrFamily]
  · intro _
    rfl

private theorem canonical_recv {names : LiftSourceNames.ModuleNames} {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftSourceNames.canonicalInstruction names x) = .receive) :
    LiftSourceNames.canonicalInstruction names x = x := by
  revert family
  unfold LiftSourceNames.canonicalInstruction
  split
  · rename_i op _ _ _
    cases op
    all_goals first
      | (simp [LiftSourceNames.canonicalPrimitive]; done)
      | skip
    rename_i funRef
    cases funRef
    all_goals first
      | (simp [LiftSourceNames.canonicalPrimitive]; done)
      | skip
    rename_i m index arity
    cases lookup : (names m).lookup index <;>
      simp [lookup, LiftSourceNames.canonicalPrimitive, instrFamily, primFamily]
  · intro _
    rfl

private theorem resolve_recv {table : Nat → Nat → Option RecordLayout} {x : LiftGuard.SourceInstruction}
    (family : instrFamily (LiftSourceNames.resolveRecords table x) = .receive) :
    LiftSourceNames.resolveRecords table x = x := by
  revert family
  unfold LiftSourceNames.resolveRecords
  split
  · simp [instrFamily, primFamily]
  · intro _
    rfl

/-- Record resolution, canonical closure names and the tail fold leave a receive-family instruction
unchanged. -/
theorem image_recv {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {first instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .receive) : first = instruction := by
  subst image
  have folded := fold_recv family
  rw [folded] at family ⊢
  have canonical := canonical_recv family
  rw [canonical] at family ⊢
  exact (resolve_recv family).symm
/-! ## Named inputs -/

/-- F-A `read_prefix`'s program-level inputs at every placed dispatch (`LiftRecv.ReadInputs`, the
subset of #1267's `DispatchReads` a receive member reads). -/
def PlacementRecvReads : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    ∀ {skip : Usize} {after : BeamcCore.Lift.ssa.lift.FnLift},
      BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
        ok (.Ok skip, after) →
      LiftRecv.ReadInputs site after

/-- `RECV-SEND-CAUGHT` (open row, owner C2; C3 ruling 12-12): a placed `send` (20) has no active
handler and no pending exception. E1's fragment check refuses `send` with an exception edge
fail-closed; (a′) (`erlang:send/2` reported as `evSend`, V5) closes the row. -/
def SendUncaught : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame)
    (ins : beamc_core.beam.BeamInstr),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 20 →
    s.handlers = [] ∧ s.caught = none

/-- `G4-TRY-PLACED-UNCAUGHT` (#1267): a placed pair has no pending exception. -/
def RecvPlacedUncaught : Prop :=
  ∀ {World : Type} (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (lifted : LiftSsaExt.Program)
    (s t : State World),
    LiftMixed.StatesAgree core lifted s t → LiftMixed.FrameSite core s.frame t.frame →
    s.frame.caught = none

/-- The X bank of a placed layout is below the source Y area (`RegistersAgree` maps X i to source
slot i and Y i to `1024 + i`). Proposed to Front C as a strengthening of `LayoutBelow`
(validated X operands < `MAX_REG`, `implicit_x` bounded by the validated arity). -/
def XBankSmall : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    site.state.lay.nx.val ≤ 1024

/-- At a pending handler landing or strictly inside a multi-piece lowering, the source instruction
is not in the receive family: a handler label and the piece after it are `jump` / `try`
(Front C `pendingLanding_label_family`, #1267 `PendingLandingFacts`); the second piece of
`loop_rec_end` is its `jump`, and the pieces of `bs_match` are binary (`PlacementPieces`). -/
def PendingNotReceive : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    Setting runtime core real lifted folded →
    (LiftMixed.PendingLanding s.frame t.frame ∨ LiftMixed.PendingPieces core s.frame t.frame) →
    folded.fetch s.frame.point = some instruction → instrFamily instruction ≠ .receive

/-- `LIFT-EDGE-PLACEMENT` (Front C, the two edges of `loop_rec`; the message branch, with
`dst := msg`, is C2's via `ReadDone`): from a placed pair at `loop_rec fail dst`, the edge of the
target's peek branch the mailbox selects writes its arguments and lands, through a landing prefix,
on a placement of the source after the step (the message written to `dst`, or at `fail`). -/
def RecvPeekLands : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded → LiftMixed.FrameSite core s.frame t.frame →
    ∀ dst fail, folded.fetch s.frame.point = some (.reference (.exec .loopRec [] [dst] (some fail))) →
    ∀ message flag (yes no : FullSsa.Edge), lifted.fetch t.frame.point = some (.recvPeek message flag) →
      lifted.fetch t.advance.frame.point = some (.reference (.control (.condBr (.param (flag + 1)) yes no))) →
      ∃ (values : List (Nat × FullVal)) (landing : Frame) (count : Nat),
        (if s.process.mailbox.peek.isSome then yes else no).arguments.mapM (fun (slot, v) =>
          (v.read (LiftRecv.peekRegs t.frame.regs message flag s.process.mailbox.peek)).map (slot, ·)) = some values ∧
        LiftMixed.LandingPrefixAt lifted ((t.withRegs (values.foldl (fun rs (slot, v) => rs.write slot v)
          (LiftRecv.peekRegs t.frame.regs message flag s.process.mailbox.peek))).atPc
          (if s.process.mailbox.peek.isSome then yes else no).target).frame landing count ∧
        (match s.process.mailbox.peek with
          | some msg => LiftMixed.FrameSite core (s.advance.withRegs (s.frame.regs.write dst msg.value)).frame landing
          | none => LiftMixed.FrameSite core (s.atPc fail).frame landing ∨
              LiftMixed.PendingBlockLabel core (s.atPc fail).frame landing)

/-- `LIFT-EDGE-PLACEMENT` (Front C, single-edge form for `wait` / `wait_timeout`): after a quiet
prefix from a placed pair at `wait resume` / `wait_timeout resume _`, the fused wait's `goto` edge
writes its arguments and lands, through a landing prefix, on a placement (or the pending label) of
the source at `resume`. -/
def RecvResumeLands : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded → LiftMixed.FrameSite core s.frame t.frame →
    ∀ resume, (folded.fetch s.frame.point = some (.reference (.wait resume)) ∨
      ∃ src, folded.fetch s.frame.point = some (.reference (.waitTimeout resume src))) →
    ∀ (r : State World) (ev : Trace) (edge : FullSsa.Edge), LiftBranchTrace.Prefix runtime lifted t r ev →
      lifted.fetch r.advance.frame.point = some (.reference (.control (.condBr (.constant (.bool true)) edge edge))) →
      ∃ writes landing count,
        edge.arguments.mapM (fun (slot, v) => (v.read r.frame.regs).map (slot, ·)) = some writes ∧
        LiftMixed.LandingPrefixAt lifted ((r.withRegs (writes.foldl (fun rs (slot, v) => rs.write slot v)
          r.frame.regs)).atPc edge.target).frame landing count ∧
        (LiftMixed.FrameSite core (s.atPc resume).frame landing ∨
          LiftMixed.PendingBlockLabel core (s.atPc resume).frame landing)

/-- `LIFT-EDGE-PLACEMENT` (Front C, the timeout block of `wait_timeout`): the fused wait's timeout
target is a placement of the source after `wait_timeout`. -/
def RecvExpiryLands : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World),
    Setting runtime core real lifted folded → LiftMixed.FrameSite core s.frame t.frame →
    ∀ resume src, folded.fetch s.frame.point = some (.reference (.waitTimeout resume src)) →
    ∀ (r : State World) (ev : Trace) (op : FullSsa.Operand) (target : Nat),
      LiftBranchTrace.Prefix runtime lifted t r ev → lifted.fetch r.frame.point = some (.recvWait op target) →
      LiftMixed.FrameSite core s.advance.frame (r.advance.atPc target).frame

/-- The named inputs of the receive family (G3b / F-A / E1 statements; `Top/LiftHopShared.lean`). -/
structure RecvOpen : Prop where
  inside : PlacementInsideAll
  inBlock : InBlock
  uniqueIds : UniqueIds
  placementFits : PlacementFits
  reads : PlacementRecvReads
  caughtKind : PlacementCaughtKind
  layoutWide : LayoutWide
  placedUncaught : RecvPlacedUncaught
  sendUncaught : SendUncaught
  xBankSmall : XBankSmall
  pendingNot : PendingNotReceive
  resumeLands : RecvResumeLands
  expiryLands : RecvExpiryLands
  peekLands : RecvPeekLands

private theorem opcode_of {ins : beamc_core.beam.BeamInstr} {n : Nat} {k : U16} (h : ins.opcode.val = n)
    (hk : k.val = n) : ins.opcode = k :=
  UScalar.eq_of_val_eq (h.trans hk.symm)

/-! ## The placed pair -/

/-- **A placed receive-family pair** (members whose site needs no new `LocalStepSite` constructor):
`timeout`, `remove_message`, the first piece of `loop_rec_end`. -/
theorem placed_receive (bridge : PlacementDecodes) (inputs : RecvOpen) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t s' : State World} {events : Trace} {instruction : LiftGuard.SourceInstruction}
    (fetched : folded.fetch s.frame.point = some instruction) (family : instrFamily instruction = .receive)
    (agree : LiftMixed.StatesAgree core lifted s t) (site : LiftMixed.FramePlacement core s.frame t.frame)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  have projected := setting.links
  have unique := inputs.uniqueIds core real
  have fits := inputs.placementFits runtime core real lifted folded _ _ setting site
  obtain ⟨ins, first, rest, bytecode, lowered, image⟩ :=
    bridge runtime core real lifted folded s t instruction setting site fetched
  have same := image_recv image family
  subst same
  obtain ⟨stop, stopAt, within⟩ := inputs.inside runtime core real lifted folded s t first setting site fetched
    (by rw [family]; decide)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  cases first with
  | reference i =>
    have tagged := recvReference_of_family family
    obtain ⟨decoded, shape⟩ := LiftRecvDecode.lowerSource_decoded lowered tagged
    generalize hop : ins.opcode.val = op at decoded shape
    generalize hargs : ins.args.val = args at decoded
    cases decoded with
    | timeout =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      exact ⟨none, .placed site (LiftRecv.recv_timeout_site site projected unique fits bytecode
        (opcode_of hop rfl) dispatch stopAt within offset agree.process fetched)⟩
    | remove =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
      cases evaluated : Prim.eval runtime s.currentModule s.process .removeMessage [] with
      | values results process left =>
        have empty : results = [] := by
          simp only [Prim.eval, evalIndependent] at evaluated
          split at evaluated <;> cases evaluated
          rfl
        subst empty
        exact ⟨none, .placed site (LiftRecv.remove_message_site site projected unique fits bytecode
          (opcode_of hop rfl) dispatch stopAt within offset agree.process fetched evaluated)⟩
      | malformed => simp [FullBeam.exec, evaluated] at moves
      | failed e p l =>
        exfalso
        simp only [Prim.eval, evalIndependent] at evaluated
        split at evaluated <;> cases evaluated
    | @markerBind m r x y xOf yOf =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      have step := moves
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at step
      cases vx : x.read s.frame.regs with
      | none => simp [FullBeam.exec, vx] at step
      | some xm =>
      cases vy : y.read s.frame.regs with
      | none => simp [FullBeam.exec, vx, vy] at step
      | some xr =>
      cases evaluated : Prim.eval runtime s.currentModule s.process .recvMarkerBind [xm, xr] with
      | values results process left =>
        have empty : results = [] := by
          cases xm <;> cases xr <;> simp only [Prim.eval, evalIndependent] at evaluated <;>
            (try split at evaluated) <;> cases evaluated <;> rfl
        subst empty
        exact ⟨none, .placed site (LiftRecv.marker_bind_site site projected unique fits bytecode
          (opcode_of hop rfl) dispatch stopAt within reads offset agree.process (by simp [hargs])
          (by simp [hargs]) xOf yOf fetched vx vy evaluated)⟩
      | malformed => simp [FullBeam.exec, vx, vy, evaluated] at step
      | failed e p l =>
        exfalso
        cases xm <;> cases xr <;> simp only [Prim.eval, evalIndependent] at evaluated <;>
          (try split at evaluated) <;> cases evaluated
    | @recvEnd l target targetOf =>
      exact ⟨none, .placed site (LiftRecv.recv_end_piece_site site projected unique fits bytecode
        (opcode_of hop rfl) hargs targetOf dispatch stopAt within agree.process fetched)⟩
    | @markerClear r x xOf =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      have step := moves
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at step
      cases vx : x.read s.frame.regs with
      | none => simp [FullBeam.exec, vx] at step
      | some xv =>
      cases evaluated : Prim.eval runtime s.currentModule s.process .recvMarkerClear [xv] with
      | values results process left =>
        have empty : results = [] := by
          cases xv <;> simp only [Prim.eval, evalIndependent] at evaluated <;>
            (try split at evaluated) <;> cases evaluated <;> rfl
        subst empty
        exact ⟨none, .placed site (LiftRecv.marker_alter_site site projected unique fits false bytecode
          (opcode_of hop rfl) dispatch stopAt within reads offset agree.process (by simp [hargs]) xOf
          fetched vx evaluated)⟩
      | malformed => simp [FullBeam.exec, vx, evaluated] at step
      | failed e p l =>
        exfalso
        cases xv <;> simp only [Prim.eval, evalIndependent] at evaluated <;>
          (try split at evaluated) <;> cases evaluated
    | @markerUse r x xOf =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      have step := moves
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at step
      cases vx : x.read s.frame.regs with
      | none => simp [FullBeam.exec, vx] at step
      | some xv =>
      cases evaluated : Prim.eval runtime s.currentModule s.process .recvMarkerUse [xv] with
      | values results process left =>
        have empty : results = [] := by
          cases xv <;> simp only [Prim.eval, evalIndependent] at evaluated <;>
            (try split at evaluated) <;> cases evaluated <;> rfl
        subst empty
        exact ⟨none, .placed site (LiftRecv.marker_alter_site site projected unique fits true bytecode
          (opcode_of hop rfl) dispatch stopAt within reads offset agree.process (by simp [hargs]) xOf
          fetched vx evaluated)⟩
      | malformed => simp [FullBeam.exec, vx, evaluated] at step
      | failed e p l =>
        exfalso
        cases xv <;> simp only [Prim.eval, evalIndependent] at evaluated <;>
          (try split at evaluated) <;> cases evaluated
    | send =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      obtain ⟨clear, uncaught⟩ := inputs.sendUncaught runtime core real lifted folded _ _ ins setting site bytecode hop
      have wide := inputs.layoutWide runtime core real lifted folded _ _ setting site
      have typesFit : site.state.val_types.val.length < 2 ^ 32 := by
        have := (BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.lift_instr_grows dispatch).values
        have := reads.valuesFit
        simp only [BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.count] at *
        omega
      have step := moves
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at step
      cases vpid : s.frame.regs 0 with
      | none => simp [FullBeam.exec, FullBeam.Src.read, vpid] at step
      | some pidV =>
      cases vmsg : s.frame.regs 1 with
      | none => simp [FullBeam.exec, FullBeam.Src.read, vpid, vmsg] at step
      | some msgV =>
      cases evaluated : Prim.eval runtime s.currentModule s.process .send [pidV, msgV] with
      | values results process left =>
        have same : results = [msgV] := by
          simp only [Prim.eval, evalIndependent] at evaluated
          split at evaluated <;> cases evaluated
          rfl
        subst same
        exact ⟨none, .placed site (LiftRecv.send_returned_site site projected unique fits bytecode
          (opcode_of hop rfl) dispatch stopAt within reads.below typesFit (by omega) offset agree.process
          clear uncaught fetched vpid vmsg evaluated)⟩
      | failed e process left =>
        exact ⟨none, LiftRecv.send_raised_site site projected unique fits bytecode (opcode_of hop rfl) dispatch
          stopAt within typesFit (by omega) agree.process clear uncaught fetched vpid vmsg evaluated⟩
      | malformed => simp [FullBeam.exec, FullBeam.Src.read, vpid, vmsg, evaluated] at step
    | @waitTimeout r d resume src resumeOf srcOf =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      have uncaught := inputs.placedUncaught core lifted s t agree ⟨site⟩
      have caughtKind := inputs.caughtKind runtime core real lifted folded _ _ setting site dispatch
      have step := moves
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at step
      cases value : src.read s.frame.regs with
      | none => simp [FullBeam.exec, value] at step
      | some x =>
      cases valid : timeoutValue runtime x with
      | none =>
        exact ⟨none, LiftRecv.wait_timeout_invalid_site site projected unique fits bytecode (opcode_of hop rfl)
          dispatch stopAt within reads (by simp [hargs]) srcOf value valid uncaught caughtKind fetched⟩
      | some duration =>
        exact ⟨none, .placed site (LiftRecv.wait_timeout_site site projected unique fits bytecode (opcode_of hop rfl)
          dispatch stopAt within reads (by simp [hargs]) srcOf value (by simp [valid]) caughtKind fetched
          (inputs.resumeLands runtime core real lifted folded s t setting ⟨site⟩ resume (.inr ⟨src, fetched⟩))
          (inputs.expiryLands runtime core real lifted folded s t setting ⟨site⟩ resume src fetched))⟩
    | @markerReserve d dst dstOf =>
      have single : rest = [] := shape.resolve_right (by omega)
      subst single
      have offset := inputs.inBlock runtime core real lifted folded s t ins _ setting site bytecode lowered
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      have typesFit : site.state.val_types.val.length < 2 ^ 32 := by
        have := (BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.lift_instr_grows dispatch).values
        have := reads.valuesFit
        simp only [BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.count] at *
        omega
      have step := moves
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at step
      cases evaluated : Prim.eval runtime s.currentModule s.process .recvMarkerReserve [] with
      | values results process left =>
        obtain ⟨result, rfl⟩ : ∃ result, results = [result] := by
          simp only [Prim.eval, evalIndependent] at evaluated
          cases evaluated
          exact ⟨_, rfl⟩
        exact ⟨none, .placed site (LiftRecv.marker_reserve_site site projected unique fits bytecode
          (opcode_of hop rfl) dispatch stopAt within reads.below typesFit
          (inputs.xBankSmall runtime core real lifted folded _ _ setting site) offset agree.process
          (by simp [hargs]) dstOf (reads.inRange ins d bytecode (by simp [hargs])) fetched evaluated)⟩
      | malformed => simp [FullBeam.exec, evaluated] at step
      | failed e p l =>
        exfalso
        simp only [Prim.eval, evalIndependent] at evaluated
        cases evaluated
    | @wait r resume resumeOf =>
      exact ⟨none, .placed site (LiftRecv.wait_site site projected unique fits bytecode (opcode_of hop rfl)
        dispatch stopAt within fetched (fun edge goto =>
          inputs.resumeLands runtime core real lifted folded s t setting ⟨site⟩ resume (.inl fetched) t []
            edge (LiftBranchTrace.Prefix.refl runtime lifted t) goto))⟩
    | @loopRec f d dst fail dstOf failOf =>
      have reads := inputs.reads runtime core real lifted folded _ _ setting site dispatch
      exact ⟨none, .placed site (LiftRecv.loop_rec_site site projected unique fits bytecode (opcode_of hop rfl)
        dispatch stopAt within reads.valuesFit reads.types fetched
        (inputs.peekLands runtime core real lifted folded s t setting ⟨site⟩ dst fail fetched))⟩
  | _ => simp [instrFamily] at family

/-- **`FamilySites .receive`.** A receive-family pair is a placement (every other branch of
`StatesAgree.active` fetches a `jump`, `try` or binary instruction), and a placed pair is a site. -/
theorem receive_sites (inputs : RecvOpen) : FamilySites .receive := by
  intro bridge pending World runtime core _ real lifted folded entry linkedEntry setting _ _ s t s' events
    instruction _ _ fetched family agree moves
  rcases agree.active with placed | landing | label | pieces
  · obtain ⟨site⟩ := placed
    exact placed_receive bridge inputs setting fetched family agree site moves
  · exact (inputs.pendingNot runtime core real lifted folded s t instruction setting (.inl landing) fetched
      family).elim
  · have := pendingBlockLabel_family pending setting label fetched
    rw [family] at this
    cases this
  · exact (inputs.pendingNot runtime core real lifted folded s t instruction setting (.inr pieces) fetched
      family).elim

end BeamcProofs.Top.LiftHopGeneric
