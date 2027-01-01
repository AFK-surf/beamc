import BeamcProofs.Sim.BeamToSsa.LiftTailDispatch
import BeamcProofs.Top.LiftClosureCallSites
import BeamcProofs.Top.LiftExternalCallSites
import BeamcProofs.Top.LiftNifSites

/-! # The family `call` from its opcodes (G4 and G5 `call`)

`call_family` and `call_family_stops` are `FamilySites .call` and `FamilyStops .call`: `return`, `make_fun3`, the local,
external, closure and `apply` calls, and `nif_start`.

An external or `apply` tail call is a site because the lifter refuses it with a handler open
(`LiftTailDispatch.tail_dispatch_empty`): the source would unwind to that handler, the target to the caller.
-/

namespace BeamcProofs.Top.LiftCallFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry caughtInv_reachable)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin Origin lowered_origin)
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Top.LiftCallSites
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

set_option maxHeartbeats 2000000

/-! ## A tail call has no handler open -/

/-- No handler is open in the source's frame at a placed tail call. -/
theorem tail_clear {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {op : Nat} {instruction : LiftGuard.SourceInstruction}
    (p : PlacedImage runtime core real lifted folded entry s t op instruction)
    (listed : op = 8 ∨ op = 78 ∨ op = 113) : s.frame.handlers = [] := by
  have opcode : p.ins.opcode = 5#u16 ∨ p.ins.opcode = 6#u16 ∨ p.ins.opcode = 8#u16 ∨ p.ins.opcode = 78#u16 ∨
      p.ins.opcode = 113#u16 := by
    have same := p.opcode
    rcases listed with rfl | rfl | rfl
    · exact .inr (.inr (.inl (UScalar.eq_of_val_eq (by simpa using same))))
    · exact .inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (by simpa using same)))))
    · exact .inr (.inr (.inr (.inr (UScalar.eq_of_val_eq (by simpa using same)))))
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  have none := LiftTailDispatch.tail_dispatch_empty p.found opcode dispatch
  have rows := p.site.handlers.1
  rw [p.uncaught, none, List.reverse_nil] at rows
  simpa using rows

/-! ## The opcodes -/

/-- The opcodes whose lowering starts with an instruction of the family `call`. -/
def callOpcodes : List Nat := [4, 5, 6, 7, 8, 19, 75, 78, 112, 113, 171, 178, 179]

/-- Every opcode of the family, its continuing steps. -/
theorem call_opcode_sites (op : Nat) (listed : op ∈ callOpcodes) : ImageSites op := by
  simp only [callOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact call_sites
  · exact call_last_sites
  · exact call_only_sites
  · exact LiftExternalCallSites.call_ext_sites
  · intro World runtime core _ real lifted folded entry s t s' events instruction p _
    exact ⟨none, LiftExternalCallSites.external_continues p (.inr (.inl rfl))
      (LiftExternalCallSites.tail_ext_site p (.inl rfl) (tail_clear p (.inl rfl)))⟩
  · exact ret_sites
  · exact LiftClosureCallSites.call_fun_sites
  · intro World runtime core _ real lifted folded entry s t s' events instruction p _
    exact ⟨none, LiftExternalCallSites.external_continues p (.inr (.inr rfl))
      (LiftExternalCallSites.tail_ext_site p (.inr rfl) (tail_clear p (.inr (.inl rfl))))⟩
  · exact LiftApplySites.apply_sites
  · intro World runtime core _ real lifted folded entry s t s' events instruction p _
    exact ⟨none, (LiftApplySites.apply_last_site p (tail_clear p (.inr (.inr rfl)))).1⟩
  · exact make_fun_sites
  · exact LiftClosureCallSites.call_fun2_sites
  · exact LiftNifSites.nif_start_sites

/-- Every opcode of the family, where a run ends. -/
theorem call_opcode_stops (op : Nat) (listed : op ∈ callOpcodes) : ImageStops op := by
  simp only [callOpcodes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact call_stops
  · exact call_last_stops
  · exact call_only_stops
  · exact LiftExternalCallSites.call_ext_stops
  · intro World runtime core _ real lifted folded entry s t instruction p noNext
    exact (LiftExternalCallSites.tail_ext_site p (.inl rfl) (tail_clear p (.inl rfl))).2 noNext
  · exact ret_stops
  · exact LiftClosureCallSites.call_fun_stops
  · intro World runtime core _ real lifted folded entry s t instruction p noNext
    exact (LiftExternalCallSites.tail_ext_site p (.inr rfl) (tail_clear p (.inr (.inl rfl)))).2 noNext
  · exact LiftApplySites.apply_stops
  · intro World runtime core _ real lifted folded entry s t instruction p noNext
    exact (LiftApplySites.apply_last_site p (tail_clear p (.inr (.inr rfl)))).2 noNext
  · exact make_fun_stops
  · exact LiftClosureCallSites.call_fun2_stops
  · exact LiftNifSites.nif_start_stops

/-! ## The placement -/

/-- An instruction of the family `call` is the image of one of the family. -/
theorem image_call {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .call) : instrFamily first = .call := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl => cases op <;> first | rfl | (subst image; cases family)
    | callFun fn args mode => rfl
    | _ => first | rfl | (subst image; cases family)
  | _ => first | rfl | (subst image; cases family)

/-- **How a placed instruction of the family `call` lowered**: from the reference front end, to one piece. -/
theorem call_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .call) :
    ∃ f, first = .reference f ∧ Frontend.lowerInstruction ctx pc ins = some [f] ∧ ins.opcode.val ∈ callOpcodes := by
  cases first with
  | reference f =>
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    have origin := lowered_origin low (first := f) rfl
    have listed : ins.opcode.val ∈ callOpcodes := by
      simp only [callOpcodes, List.mem_cons, List.not_mem_nil, or_false]
      cases f with
      | exec op a w fl =>
        cases op
        all_goals first
          | (exfalso; cases family; done)
          | (simp only [InstrOrigin, Origin] at origin; omega)
      | _ =>
        first
          | (exfalso; cases family; done)
          | (simp only [InstrOrigin] at origin; omega)
    have single : ins.opcode.val ≠ 24 ∧ ins.opcode.val ≠ 182 := by
      constructor <;> intro same <;> rw [same] at listed <;> revert listed <;> decide
    obtain ⟨rfl, -⟩ := LiftFrameFamily.single_of_lowered single low
    exact ⟨f, rfl, low, listed⟩
  | missingClosure =>
    exfalso
    unfold LiftGuard.lowerSource at lowered
    repeat' split at lowered
    all_goals first
      | (rename_i is _; cases is <;> cases Option.some.inj lowered; done)
      | cases Option.some.inj lowered
      | (simp at lowered; done)
  | tailClosure =>
    exfalso
    unfold LiftGuard.lowerSource at lowered
    repeat' split at lowered
    all_goals first
      | (rename_i is _; cases is <;> cases Option.some.inj lowered; done)
      | cases Option.some.inj lowered
      | (simp at lowered; done)
  | _ => cases family

/-- **A reachable instruction of the family `call` is placed.** -/
theorem call_placed {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (agree : StatesAgree core lifted s t) (fetched : folded.fetch s.frame.point = some instruction)
    (family : instrFamily instruction = .call) :
    ∃ op ∈ callOpcodes, Nonempty (PlacedImage runtime core real lifted folded entry s t op instruction) := by
  obtain ⟨uncaught, placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting (caughtInv_reachable setting clean reached) agree fetched
      (by rintro _ rfl; cases family) (fun _ => ⟨(by rintro rfl; cases family), (by rintro rfl; cases family)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain ⟨f, rfl, low, listed⟩ := call_lowered lowered (image_call image family)
    exact ⟨_, listed, ⟨⟨setting, shape, bifs, clean, exported, safe,
      LiftCleanEntry.reachableDrain_of_reachable reached,
      LiftCleanEntry.resumed_not_stuck safe reached, agree, uncaught, site, stop, stopAt,
      within, ins, found, rfl, f, low, image, fetched⟩⟩⟩
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · change primFamily op = .call at family
    rw [isPiece.binary] at family
    cases family

/-! ## The family -/

/-- **G4 for the `call` family.** -/
theorem call_family : FamilySites .call := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree moves
  obtain ⟨op, listed, ⟨placed⟩⟩ := call_placed setting shape bifs clean exported safe reached agree fetched family
  exact call_opcode_sites op listed runtime core real lifted folded entry s t s' events instruction placed moves

/-- **G5 for the `call` family.** -/
theorem call_family_stops : FamilyStops .call := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ fetched family agree noNext
  obtain ⟨op, listed, ⟨placed⟩⟩ := call_placed setting shape bifs clean exported safe reached agree fetched family
  exact call_opcode_stops op listed runtime core real lifted folded entry s t instruction placed noNext

/-- **A `ReachableDrain` instruction of the family `call` is placed.** -/
theorem call_placed_drain {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry s t : State World} {instruction : LiftGuard.SourceInstruction}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names) (clean : CleanEntry entry)
    (exported : TabledEntry folded entry) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (agree : StatesAgree core lifted s t) (fetched : folded.fetch s.frame.point = some instruction)
    (family : instrFamily instruction = .call) :
    ∃ op ∈ callOpcodes, Nonempty (PlacedImage runtime core real lifted folded entry s t op instruction) := by
  obtain ⟨uncaught, placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting
      (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) agree fetched
      (by rintro _ rfl; cases family) (fun _ => ⟨(by rintro rfl; cases family), (by rintro rfl; cases family)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain ⟨f, rfl, low, listed⟩ := call_lowered lowered (image_call image family)
    exact ⟨_, listed, ⟨⟨setting, shape, bifs, clean, exported, safe, reached, notStuck, agree, uncaught, site,
      stop, stopAt, within, ins, found, rfl, f, low, image, fetched⟩⟩⟩
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · change primFamily op = .call at family
    rw [isPiece.binary] at family
    cases family

/-- **G4 for the `call` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem call_family_drain : FamilySitesDrain .call := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree moves
  obtain ⟨op, listed, ⟨placed⟩⟩ :=
    call_placed_drain setting shape bifs clean exported safe reached notStuck agree fetched family
  exact call_opcode_sites op listed runtime core real lifted folded entry s t s' events instruction placed moves

/-- **G5 for the `call` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem call_family_stops_drain : FamilyStopsDrain .call := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t
    instruction reached _ notStuck fetched family agree noNext
  obtain ⟨op, listed, ⟨placed⟩⟩ :=
    call_placed_drain setting shape bifs clean exported safe reached notStuck agree fetched family
  exact call_opcode_stops op listed runtime core real lifted folded entry s t instruction placed noNext

end BeamcProofs.Top.LiftCallFamily
