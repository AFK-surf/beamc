import BeamcProofs.Top.LiftAllocateHeapSite
import BeamcProofs.Top.LiftM1InitYregs
import BeamcProofs.Top.LiftOpcodeStops

/-! # The frame instructions (G4 and G5 `frame`)

The family has three instructions the front end yields: the GC safepoint of `test_heap` (16) and `allocate_heap` (13),
the nil fill of `init_yregs` (172), and `trim` (136). No lowering yields the fourth, `redsCheck` (`LiftOpcodeOrigin`).
The bounds of the register areas come from the decoder (`DecoderFacts`), not from a narrow build.

A frame instruction never ends a run: it continues, or it is stuck.
-/

namespace BeamcProofs.Top.LiftFrameFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry caughtInv_reachable placed_layout resumed_not_stuck)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (lowered_origin)
open BeamcProofs.Top.LiftOpcodeSites (PlacedAt)
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

open private lowerBits lowerStructured lowerFrameAndTypes lowerFloat lowerBitsExtra lowerRecords lowerComparison
  lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

/-! ## The decoded instruction -/

/-- The only row of the front end for the opcodes 13 and 172 is the one of `lowerFrameAndTypes`. -/
theorem single_frame {ctx : Frontend.Context} {pc op : Nat} {args : List beam.BeamArg} (listed : op = 13 ∨ op = 172) :
    lowerSingle ctx pc op args = lowerFrameAndTypes ctx op args := by
  have comparison : lowerComparison ctx op args = none := by
    rcases listed with rfl | rfl <;> unfold lowerComparison <;> split <;> rfl
  have bits : lowerBits ctx op args = none := by
    rcases listed with rfl | rfl <;> unfold lowerBits <;> split <;> first | rfl | contradiction
  have structured : lowerStructured ctx op args = none := by
    rcases listed with rfl | rfl <;> unfold lowerStructured <;> split <;> first | rfl | contradiction
  have float : lowerFloat ctx op args = none := by
    rcases listed with rfl | rfl <;> unfold lowerFloat <;> split <;> first | rfl | contradiction
  have extra : lowerBitsExtra ctx op args = none := by
    rcases listed with rfl | rfl <;> unfold lowerBitsExtra <;> dsimp only <;> split <;> first | rfl | contradiction
  have records : lowerRecords ctx op args = none := by
    rcases listed with rfl | rfl <;> unfold lowerRecords <;> split <;> first | rfl | contradiction
  have chain : lowerSingle ctx pc op args = (lowerComparison ctx op args <|> lowerBits ctx op args <|>
      lowerStructured ctx op args <|> lowerFloat ctx op args <|> lowerBitsExtra ctx op args <|>
      lowerRecords ctx op args <|> lowerFrameAndTypes ctx op args) := by
    rcases listed with rfl | rfl <;> rfl
  rw [chain, comparison, bits, structured, float, extra, records]
  rfl

/-- A safepoint has no operands. -/
theorem single_safepoint {ctx : Frontend.Context} {pc op words : Nat} {args : List beam.BeamArg}
    {reads : List FullBeam.Src} {writes : List Nat} {fail : Option Nat} (listed : op = 13 ∨ op = 16)
    (single : lowerSingle ctx pc op args = some (.exec (.gcSafepoint words) reads writes fail)) :
    reads = [] ∧ writes = [] ∧ fail = none := by
  rcases listed with rfl | rfl
  · rw [single_frame (.inl rfl)] at single
    unfold lowerFrameAndTypes at single
    split at single
    all_goals first
      | contradiction
      | (obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp single
         cases Option.some.inj same
         exact ⟨rfl, rfl, rfl⟩)
  · simp only [lowerSingle] at single
    split at single
    · obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp single
      cases Option.some.inj same
      exact ⟨rfl, rfl, rfl⟩
    · cases single

/-- A list of slots `init_yregs` accepts is a list of plain Y registers. -/
theorem listed_registers : ∀ {items : List beam.BeamArg} {slots : List Nat},
    items.mapM Frontend.yRegister = some slots →
    ∃ ys : List U32, items = ys.map beam.BeamArg.YReg ∧ slots = ys.map (fun y => 1024 + y.val)
  | [], slots, read => ⟨[], rfl, (Option.some.inj read).symm⟩
  | item :: rest, slots, read => by
    rw [List.mapM_cons] at read
    obtain ⟨slot, one, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨more, others, read⟩ := Option.bind_eq_some_iff.mp read
    obtain rfl := Option.some.inj read
    obtain ⟨ys, rfl, rfl⟩ := listed_registers others
    cases item with
    | YReg y =>
      simp only [Frontend.yRegister] at one
      split at one
      · obtain rfl := Option.some.inj one
        exact ⟨y :: ys, rfl, rfl⟩
      · cases one
    | _ => cases one

/-- A nil fill comes from a list of plain Y registers. -/
theorem single_fill {ctx : Frontend.Context} {pc count : Nat} {args : List beam.BeamArg}
    {reads : List FullBeam.Src} {writes : List Nat} {fail : Option Nat}
    (single : lowerSingle ctx pc 172 args = some (.exec (.nilFill count) reads writes fail)) :
    reads = [] ∧ fail = none ∧ ∃ (items : alloc.vec.Vec beam.BeamArg) (ys : List U32), args = [.List items] ∧
      items.val = ys.map beam.BeamArg.YReg ∧ writes = ys.map (fun y => 1024 + y.val) ∧
      count = (ys.map (fun y => 1024 + y.val)).length := by
  rw [single_frame (.inr rfl)] at single
  unfold lowerFrameAndTypes at single
  split at single
  all_goals first
    | contradiction
    | (obtain ⟨slots, read, same⟩ := Option.bind_eq_some_iff.mp single
       obtain ⟨ys, listed, rfl⟩ := listed_registers read
       cases Option.some.inj same
       exact ⟨rfl, rfl, _, ys, rfl, listed, rfl, rfl⟩)

/-- Outside `loop_rec_end` (24) and `bs_match` (182) a lowering is one instruction. -/
theorem single_of_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {first : FullBeam.Instr}
    {rest : List FullBeam.Instr} (other : ins.opcode.val ≠ 24 ∧ ins.opcode.val ≠ 182)
    (low : Frontend.lowerInstruction ctx pc ins = some (first :: rest)) :
    rest = [] ∧ lowerSingle ctx pc ins.opcode.val ins.args.val = some first := by
  unfold Frontend.lowerInstruction at low
  split at low
  · rename_i same _
    exact absurd same other.1
  · rename_i same _
    exact absurd same other.2
  · obtain ⟨i, single, same⟩ := Option.map_eq_some_iff.mp low
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    exact ⟨rfl, single⟩

/-- A `trim` is decoded from opcode 136, alone in its lowering. -/
theorem trim_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {trim : LiftGuard.SourceTrim}
    {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (.trim trim :: rest)) :
    rest = [] ∧ ins.opcode.val = 136 ∧ ∃ count remaining : U64, ins.args.val = [.Unsigned count, .Unsigned remaining] ∧
      count.val + remaining.val ≤ 1024 ∧ trim = ⟨count.val, remaining.val⟩ := by
  unfold LiftGuard.lowerSource at lowered
  split at lowered
  · rename_i is _
    exfalso
    cases is <;> cases Option.some.inj lowered
  · split at lowered
    · cases Option.some.inj lowered
    · split at lowered
      · cases Option.some.inj lowered
      · split at lowered
        · cases Option.some.inj lowered
        · split at lowered
          · cases Option.some.inj lowered
          · obtain ⟨found, decoded, same⟩ := Option.map_eq_some_iff.mp lowered
            obtain ⟨head, rfl⟩ := List.cons.inj same
            obtain rfl := LiftGuard.SourceInstruction.trim.inj head
            unfold LiftGuard.decodeTrim at decoded
            split at decoded
            · rename_i count remaining opcode args
              split at decoded
              · rename_i small
                exact ⟨rfl, opcode, count, remaining, args, small, (Option.some.inj decoded).symm⟩
              · cases decoded
            · cases decoded

/-- The source image of an instruction of the family `frame` is itself. -/
theorem image_frame {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first instruction : LiftGuard.SourceInstruction} (image : SourceImage real point first instruction)
    (family : instrFamily instruction = .frame) : first = instruction := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none => rw [h] at image; subst image; cases family
        | some mapped =>
          rw [h] at image
          subst image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff, Option.some.injEq] at h
          all_goals first
            | (subst h; cases family; done)
            | (obtain ⟨_, _, rfl⟩ := h; cases family)
      all_goals first
        | exact image.symm
        | (exfalso; subst image; cases family)
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      subst image
      unfold LiftIndirect.foldInstruction at family
      split at family
      · split at family <;> cases family
      · cases family
    | _ => exact image.symm
  | _ => exact image.symm

/-! ## The sites -/

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}

/-- The Y area of a placed function is inside the register file. -/
theorem placed_ny {op : Nat} {instruction : LiftGuard.SourceInstruction}
    (p : PlacedAt runtime core real lifted folded entry s t op instruction) : p.site.state.lay.ny.val ≤ 1024 :=
  LayoutNarrow.placement_ny_le p.site fun _ _ atJ =>
    ⟨fun a arg => (DecoderFacts.decoded_keeps real p.inModule (List.mem_of_getElem? atJ) a arg).2,
      DecoderFacts.decoded_alloc real p.inModule (List.mem_of_getElem? atJ)⟩

/-- **A placed frame instruction is a continuing site.** -/
theorem frame_site {op : Nat} {instruction : LiftGuard.SourceInstruction}
    (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .frame) : ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨-, xNarrow, -⟩ := placed_layout p.setting p.shape.toPlainBytecode p.site
  have yNarrow := placed_ny p
  have offset := p.next
  have lowered := p.lowered
  have fetched := p.fetched
  cases instruction with
  | trim trim =>
    obtain ⟨none, opcode, count, remaining, args, small, rfl⟩ := trim_lowered lowered
    replace offset := offset none
    exact LiftM1Frames.trim_register_site p.site p.found opcode args fetched small yNarrow xNarrow p.stopAt p.within
      offset
  | reference f =>
    obtain ⟨more, low, none⟩ := float_lowered lowered
    have origin := lowered_origin low (first := f) rfl
    cases f with
    | redsCheck cost => exact origin.elim
    | exec prim reads writes fail =>
      cases prim
      case gcSafepoint words =>
        have listed : p.ins.opcode.val = 13 ∨ p.ins.opcode.val = 16 := origin
        obtain ⟨rfl, single⟩ := single_of_lowered (by omega) low
        obtain ⟨rfl, rfl, rfl⟩ := single_safepoint listed single
        replace offset := offset none
        rcases listed with opcode | opcode
        · exact LiftB0Heap.allocateHeap_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.found
            (UScalar.eq_of_val_eq opcode) fetched p.stopAt p.within offset
        · obtain ⟨width, step⟩ := LiftB0Heap.testHeap_local_step p.site p.setting.links (uniqueIds core real)
            p.site.lifted.rows p.found (UScalar.eq_of_val_eq opcode) p.stopAt p.within fetched offset
          exact ⟨width, .placed p.site step⟩
      case nilFill count =>
        have opcode : p.ins.opcode.val = 172 := origin
        obtain ⟨rfl, single⟩ := single_of_lowered (by omega) low
        rw [opcode] at single
        obtain ⟨rfl, rfl, items, ys, args, listed, rfl, rfl⟩ := single_fill single
        replace offset := offset none
        exact LiftM1InitYregs.init_yregs_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.found
          opcode args listed fetched
          (LiftM1InitYregs.init_yregs_ranges registersBelow p.setting p.site p.found args listed p.stopAt p.within)
          yNarrow xNarrow p.stopAt p.within offset
      all_goals cases family
    | _ => cases family
  | _ => cases family

/-! ## The family -/

/-- **G4 for the `frame` family.** -/
theorem frame_family : FamilySites .frame := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ fetched family agree _
  obtain ⟨uncaught, placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting (caughtInv_reachable setting clean reached) agree fetched
      (by rintro _ rfl; cases family) (fun _ => ⟨(by rintro rfl; cases family), (by rintro rfl; cases family)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain rfl := image_frame image family
    exact frame_site ⟨setting, shape, bifs, clean, exported, safe,
      LiftCleanEntry.reachableDrain_of_reachable reached,
      LiftCleanEntry.resumed_not_stuck safe reached, agree, uncaught, site, stop, stopAt, within,
      ins, found, rfl, rest, lowered, fetched⟩ family
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · change primFamily op = .frame at family
    rw [isPiece.binary] at family
    cases family

/-- A primitive that gives values or is malformed continues or is stuck. -/
theorem exec_runs_on {op : Prim} {reads : List FullBeam.Src} {writes : List Nat} {fail : Option Nat}
    (fetched : folded.fetch s.frame.point = some (.reference (.exec op reads writes fail)))
    (quiet : ∀ values, op.eval runtime s.currentModule s.process values = .malformed ∨
      ∃ results process trace, op.eval runtime s.currentModule s.process values = .values results process trace) :
    LiftGuard.sourceStep runtime folded s = .stuck ∨
      ∃ events s', LiftGuard.sourceStep runtime folded s = .next events s' := by
  rw [LiftGuard.source_fetch_reference runtime folded s fetched]
  simp only [FullBeam.exec]
  split
  · exact .inl rfl
  · rename_i values _
    rcases quiet values with malformed | ⟨results, process, trace, evaluated⟩
    · rw [malformed]
      exact .inl rfl
    · rw [evaluated]
      dsimp only
      split
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩

/-- **G5 for the `frame` family**: a frame instruction of a safe run always continues. -/
theorem frame_stops : FamilyStops .frame := by
  intro World runtime core _ real lifted folded entry linkedEntry _ _ _ _ _ safe _ s t instruction reached _
    fetched family _ noNext
  exfalso
  have runsOn : LiftGuard.sourceStep runtime folded s = .stuck ∨
      ∃ events s', LiftGuard.sourceStep runtime folded s = .next events s' := by
    cases instruction with
    | trim trim => exact .inr ⟨_, _, LiftGuard.source_fetch_trim runtime folded s fetched⟩
    | reference f =>
      cases f with
      | redsCheck cost =>
        exact .inr ⟨(s.charge runtime cost).1, (s.charge runtime cost).2.advance,
          LiftGuard.source_fetch_reference runtime folded s fetched⟩
      | exec op reads writes fail =>
        cases op
        case gcSafepoint words =>
          refine exec_runs_on fetched fun values => ?_
          cases values with
          | nil => exact .inr ⟨_, _, _, rfl⟩
          | cons _ _ => exact .inl rfl
        case nilFill count =>
          refine exec_runs_on fetched fun values => ?_
          cases values with
          | nil => exact .inr ⟨_, _, _, rfl⟩
          | cons _ _ => exact .inl rfl
        all_goals cases family
      | _ => cases family
    | _ => cases family
  rcases runsOn with stuck | ⟨events, s', next⟩
  · exact resumed_not_stuck safe reached stuck
  · exact noNext events s' next

/-- **G4 for the `frame` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem frame_family_drain : FamilySitesDrain .frame := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape bifs clean exported safe _ s t s'
    events instruction reached _ notStuck fetched family agree _
  obtain ⟨uncaught, placed | label | ⟨_, op, _, _, _, rfl, isPiece⟩⟩ :=
    LiftCleanEntry.placed_or_piece placementPieces setting
      (LiftCleanEntry.caughtInv_reachableDrain setting clean reached) agree fetched
      (by rintro _ rfl; cases family) (fun _ => ⟨(by rintro rfl; cases family), (by rintro rfl; cases family)⟩)
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
    obtain rfl := image_frame image family
    exact frame_site ⟨setting, shape, bifs, clean, exported, safe, reached, notStuck, agree, uncaught, site,
      stop, stopAt, within, ins, found, rfl, rest, lowered, fetched⟩ family
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    rw [family] at jumpFamily
    cases jumpFamily
  · change primFamily op = .frame at family
    rw [isPiece.binary] at family
    cases family

/-- **G5 for the `frame` family**, generalized to `ReachableDrain` + `notStuck`. -/
theorem frame_stops_drain : FamilyStopsDrain .frame := by
  intro World runtime core _ real lifted folded entry linkedEntry _ _ _ _ _ _ _ s t instruction _ _ notStuck
    fetched family _ noNext
  exfalso
  have runsOn : LiftGuard.sourceStep runtime folded s = .stuck ∨
      ∃ events s', LiftGuard.sourceStep runtime folded s = .next events s' := by
    cases instruction with
    | trim trim => exact .inr ⟨_, _, LiftGuard.source_fetch_trim runtime folded s fetched⟩
    | reference f =>
      cases f with
      | redsCheck cost =>
        exact .inr ⟨(s.charge runtime cost).1, (s.charge runtime cost).2.advance,
          LiftGuard.source_fetch_reference runtime folded s fetched⟩
      | exec op reads writes fail =>
        cases op
        case gcSafepoint words =>
          refine exec_runs_on fetched fun values => ?_
          cases values with
          | nil => exact .inr ⟨_, _, _, rfl⟩
          | cons _ _ => exact .inl rfl
        case nilFill count =>
          refine exec_runs_on fetched fun values => ?_
          cases values with
          | nil => exact .inr ⟨_, _, _, rfl⟩
          | cons _ _ => exact .inl rfl
        all_goals cases family
      | _ => cases family
    | _ => cases family
  rcases runsOn with stuck | ⟨events, s', next⟩
  · exact notStuck stuck
  · exact noNext events s' next

end BeamcProofs.Top.LiftFrameFamily
