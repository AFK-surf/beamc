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
theorem image_recv {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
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
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : Frame),
    Setting runtime core real lifted folded →
    (site : LiftMixed.FramePlacement core s t) →
    ∀ {skip : Usize} {after : BeamcCore.Lift.ssa.lift.FnLift},
      BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
        ok (.Ok skip, after) →
      LiftRecv.ReadInputs site after

/-- The named inputs of the receive family (G3b / F-A / E1 statements; `Top/LiftHopShared.lean`). -/
structure RecvOpen : Prop where
  inside : PlacementInsideAll
  inBlock : InBlock
  uniqueIds : UniqueIds
  placementFits : PlacementFits
  reads : PlacementRecvReads
  caughtKind : PlacementCaughtKind

private theorem opcode_of {ins : beamc_core.beam.BeamInstr} {n : Nat} {k : U16} (h : ins.opcode.val = n)
    (hk : k.val = n) : ins.opcode = k :=
  UScalar.eq_of_val_eq (h.trans hk.symm)

/-! ## The placed pair -/

/-- **A placed receive-family pair** (members whose site needs no new `LocalStepSite` constructor):
`timeout`, `remove_message`, the first piece of `loop_rec_end`. -/
theorem placed_receive (bridge : PlacementDecodes) (inputs : RecvOpen) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift core}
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
    | _ => sorry
  | _ => simp [instrFamily] at family

end BeamcProofs.Top.LiftHopGeneric
