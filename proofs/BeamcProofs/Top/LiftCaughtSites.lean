import BeamcProofs.Top.LiftHandlerLanding
import BeamcProofs.Top.LiftTryFamily
import BeamcProofs.Sim.BeamToSsa.LiftTryLandings

/-! # `try_case` and `catch_end` with a caught exception (G4 `try`)

The source stands just past its handler's label, the target at the row the exception edge names. `HandlerLands` leads
the target to the label's block; there the production dispatch of `try_case` (106) or `catch_end` (63) gives the next
placement. -/

namespace BeamcProofs.Top.LiftCaughtSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin lowered_origin)
open BeamcProofs.Top.LiftFrameFamily (single_of_lowered)
open BeamcProofs.Top.LiftHandlerSites (IsY landing_operand)
open BeamcProofs.Top.LiftReadPrefix (RegistersBelow)
open BeamcProofs.Top.LiftTryFamily (image_try)

set_option maxHeartbeats 2000000

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}

/-- **The bytecode of a placed instruction of the family**, when its opcode is known. -/
theorem placed_bytecode (setting : Setting runtime core real lifted folded) {s t : State World}
    (site : FramePlacement core s.frame t.frame) {instruction : FullBeam.Instr} {op : Nat}
    (fetched : folded.fetch s.frame.point = some (.reference instruction))
    (family : instrFamily (.reference instruction) = .try) (origin : ∀ n, InstrOrigin n instruction → n = op)
    (single : op ≠ 24 ∧ op ≠ 182) :
    ∃ (stop : Usize) (ins : beam.BeamInstr), site.state.bend.val[site.block.val]? = some stop ∧
      site.bytecode < stop ∧ site.lifted.input.m.code.val[site.bytecode.val]? = some ins ∧ ins.opcode.val = op ∧
      site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := by
  obtain ⟨ins, first, rest, found, lowered, image⟩ :=
    placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
  obtain ⟨stop, stopAt, within⟩ :=
    placementInsideAll runtime core real lifted folded s t _ setting site fetched (by rw [family]; decide)
  obtain rfl := image_try image family
  obtain ⟨more, low, none⟩ := float_lowered lowered
  have opcode : ins.opcode.val = op := origin _ (lowered_origin low (first := instruction) rfl)
  obtain ⟨rfl, -⟩ := single_of_lowered (by rw [opcode]; exact single) low
  rw [none] at lowered
  exact ⟨stop, ins, stopAt, within, found, opcode,
    inBlock runtime core real lifted folded s t ins _ setting site found lowered⟩

/-! ## The frames at a landing -/

/-- A frame that landed is its own landing. -/
theorem landing_self {f : Frame} {h : Handler} {hs : List Handler} {exc : Exception} (at_ : f.point.pc = h.target)
    (handlers : f.handlers = hs) (caught : f.caught = some (h, exc)) : LiftSsaExt.handlerLanding f h hs exc = f := by
  obtain ⟨⟨m, pc⟩, regs, handlers', caught'⟩ := f
  dsimp only at at_ handlers caught
  subst at_ handlers caught
  rfl

/-- A frame just past its handler's label is the step after its landing, whatever its registers. Both are taken before
the unwind (`caughtFrame`). -/
theorem landing_next {f : Frame} {h : Handler} {exc : Exception} (regs : RegFile) (at_ : f.point.pc = h.target + 1) :
    ({ caughtFrame (LiftSsaExt.handlerLanding f h f.handlers exc) h with
        point := { (LiftSsaExt.handlerLanding f h f.handlers exc).point with
          pc := (LiftSsaExt.handlerLanding f h f.handlers exc).point.pc + 1 }
        regs := regs } : Frame) = { caughtFrame f h with regs := regs } := by
  obtain ⟨⟨m, pc⟩, regs', handlers', caught'⟩ := f
  dsimp only at at_
  subst at_
  rfl

/-! ## The registers after `try_case` -/

/-- `new_val` adds one type. -/
theorem new_val_count {before after : FnLift} {ty : ssa.ValType} {id : ssa.ValId}
    (run : FnLift.new_val before ty = ok (id, after)) :
    after.val_types.val.length = before.val_types.val.length + 1 := by
  unfold FnLift.new_val at run
  obtain ⟨types, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have size := congrArg List.length (BeamcProofs.Ssa.push_ok _ _ _ pushed)
  rwa [List.length_append, List.length_singleton] at size

/-- **The registers after `try_case`**: X0 to X2 hold the class, the reason and the stack trace, no other X register has
a name, and the other banks keep theirs. -/
theorem try_case_registers {state after : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    {regs : alloc.vec.Vec (Option ssa.ValId)} {cls reason trace : ssa.ValId} {cleared : Nat} (v0 v1 v2 : FullVal)
    (agree : LiftFrame.RegistersAgree state entry source target) (sized : LiftFrame.RegistersSized state)
    (below : RegistersBelow state) (wide : 3 ≤ state.lay.nx.val) (lay : after.lay = state.lay)
    (dropped : ∀ i < state.lay.nx.val, regs.val[i]? = some none)
    (width : regs.val.length = state.regs.val.length)
    (kept : ∀ i, state.lay.nx.val ≤ i → regs.val[i]? = (state.regs.val.set cleared none)[i]?)
    (written : after.regs = ((regs.set 0#usize (some cls)).set 1#usize (some reason)).set 2#usize (some trace))
    (fresh : state.val_types.val.length ≤ cls.val) (next : cls.val < reason.val) (last : reason.val < trace.val) :
    LiftFrame.RegistersAgree after entry (((source.write 0 v0).write 1 v1).write 2 v2)
      (((target.write (CoreToFullSsa.slot entry cls) v0).write (CoreToFullSsa.slot entry reason) v1).write
        (CoreToFullSsa.slot entry trace) v2) := by
  have apart : ∀ a b : ssa.ValId, a.val ≠ b.val → CoreToFullSsa.slot entry a ≠ CoreToFullSsa.slot entry b :=
    fun a b ne same => ne (congrArg (·.val) (CoreToFullSsa.slot_injective entry same))
  have clsReason := apart cls reason (by omega)
  have clsTrace := apart cls trace (by omega)
  have reasonTrace := apart reason trace (by omega)
  have table : after.regs.val = ((regs.val.set 0 (some cls)).set 1 (some reason)).set 2 (some trace) := by
    rw [written]
    simp [alloc.vec.Vec.set_val_eq]
  have long : 3 ≤ regs.val.length := by
    rw [width, sized.1]
    omega
  -- the X bank
  have xs : ∀ i < state.lay.nx.val, ∀ id, after.regs.val[i]? = some (some id) →
      (i = 0 ∧ id = cls) ∨ (i = 1 ∧ id = reason) ∨ (i = 2 ∧ id = trace) := by
    intro i lt id bound
    rw [table] at bound
    rcases i with _ | _ | _ | i
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)] at bound
      exact .inl ⟨rfl, (Option.some.inj (Option.some.inj bound)).symm⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [List.length_set]; omega)] at bound
      exact .inr (.inl ⟨rfl, (Option.some.inj (Option.some.inj bound)).symm⟩)
    · rw [List.getElem?_set_self (by rw [List.length_set, List.length_set]; omega)] at bound
      exact .inr (.inr ⟨rfl, (Option.some.inj (Option.some.inj bound)).symm⟩)
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        dropped _ lt] at bound
      cases Option.some.inj bound
  -- the other banks
  have old : ∀ i, state.lay.nx.val ≤ i → ∀ id, after.regs.val[i]? = some (some id) →
      state.regs.val[i]? = some (some id) := by
    intro i le id bound
    rw [table, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      kept i le] at bound
    by_cases same : cleared = i
    · subst same
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp bound
      rw [List.length_set] at lt
      rw [List.getElem?_set_self lt] at bound
      cases Option.some.inj bound
    · rwa [List.getElem?_set_ne same] at bound
  have untouched : ∀ (i : Nat) (id : ssa.ValId), state.regs.val[i]? = some (some id) →
      (((target.write (CoreToFullSsa.slot entry cls) v0).write (CoreToFullSsa.slot entry reason) v1).write
        (CoreToFullSsa.slot entry trace) v2) (CoreToFullSsa.slot entry id) = target (CoreToFullSsa.slot entry id) := by
    intro i id bound
    have small := below i id bound
    have h0 := apart cls id (by omega)
    have h1 := apart reason id (by omega)
    have h2 := apart trace id (by omega)
    simp [RegFile.write, h0, h1, h2, h0.symm, h1.symm, h2.symm]
  have high : ∀ j, 3 ≤ j → (((source.write 0 v0).write 1 v1).write 2 v2) j = source j := by
    intro j le
    simp [RegFile.write, show (0 : Nat) ≠ j by omega, show (1 : Nat) ≠ j by omega, show (2 : Nat) ≠ j by omega,
      show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
  obtain ⟨_, ys, _, dys, fs, dfs⟩ := agree
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i lt id bound
    rw [lay] at lt
    rcases xs i lt id bound with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [RegFile.write, clsReason, clsTrace, reasonTrace, clsReason.symm, clsTrace.symm, reasonTrace.symm]
  · intro i lt id bound
    rw [lay] at lt bound
    have before := old _ (Nat.le_add_right _ _) id bound
    rw [untouched _ id before, high _ (by omega)]
    exact ys i lt id before
  · intro i lt id bound
    rw [lay] at lt
    rcases xs i lt id bound with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [RegFile.write]
  · intro i lt id bound
    rw [lay] at lt bound
    rw [high _ (by omega)]
    exact dys i lt id (old _ (Nat.le_add_right _ _) id bound)
  · intro i lt id bound
    rw [lay] at lt bound
    have before := old _ (by omega) id bound
    rw [untouched _ id before, high _ (by omega)]
    exact fs i lt id before
  · intro i lt id bound
    rw [lay] at lt bound
    rw [high _ (by omega)]
    exact dfs i lt id (old _ (by omega) id bound)

/-! ## The sites -/

variable {s t : State World}

/-- **`try_case` with a caught exception.** -/
theorem try_case_site (setting : Setting runtime core real lifted folded)
    {beam ssaHandler : Handler} {exc : Exception} {slot : Nat}
    (caught : s.frame.caught = some (beam, exc)) (targetCaught : t.frame.caught = some (ssaHandler, exc))
    (kind : beam.kind = ssaHandler.kind) (atNext : s.frame.point.pc = beam.target + 1)
    (targetPc : t.frame.point.pc = ssaHandler.target) (clear : t.frame.handlers = [])
    (lands : HandlerLands core lifted beam s.frame.handlers ssaHandler s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some (.reference (.tryCase slot)))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ContinuingSite runtime folded lifted core s t := by
  have takes : (beam.slot == slot && beam.kind == .tryHandler) = true := by
    by_contra other
    apply notStuck
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp only [FullBeam.exec, tryCase, caught]
    rw [if_neg other]
  obtain ⟨slotEq, isTry⟩ : beam.slot = slot ∧ beam.kind = .tryHandler := by simpa using takes
  obtain ⟨landing, path, pending⟩ := (lands exc).1 isTry
  rw [landing_self targetPc clear targetCaught] at path
  obtain ⟨site, -⟩ := pending
  let before : State World := { s with frame := caughtFrame s.frame beam }
  let quiet : State World := { t with frame := { landing with caught := none } }
  have site : FramePlacement core before.frame quiet.frame :=
    Eq.mp (congrArg (fun f => FramePlacement core f { landing with caught := none })
      (landing_next (f := s.frame) (exc := exc) s.frame.regs atNext)) site
  obtain ⟨stop, ins, stopAt, within, found, opcode, nextPc⟩ :=
    placed_bytecode setting (s := before) (t := quiet) site fetched rfl (op := 106)
      (fun _ origin => origin) (by decide)
  have opcode16 : ins.opcode = 106#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  have inModule := placement_module_mem setting site
  obtain ⟨a, y, args, isY⟩ := landing_operand real inModule (List.mem_of_getElem? found) (.inr opcode)
  have operand : ins.args.val[0]? = some a := by rw [args]; rfl
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, skipZero, _⟩ :=
    LiftFrame.try_case_dispatch_fields found opcode16 operand isY dispatch
  subst skipZero
  obtain ⟨_, dsts, cls, reason, trace, prefixRow, regs, cleared, _, _, emission, dstsVal, rowAt, rowInstrs, written,
    dropped, afterLay, width, _, kept, _, _, _, popped, first, second, allocated, poppedTypes, clsRun, reasonRun,
    traceRun, sameTypes⟩ := production_try_case_successor site found opcode16 operand isY dispatch stopAt within rfl
  -- the numbers of the three values
  have fitsAfter := (LiftB0Test.dispatch_bounds site site.lifted.rows stopAt within dispatch).2.2.2
  have fits : site.state.val_types.val.length < 2 ^ 32 :=
    site.lifted.values_fit (by rw [site.lifted.types]; exact (site.lifted.emitsIn_kept site.emission).1)
  have c1 := new_val_count clsRun
  have c2 := new_val_count reasonRun
  have c3 := new_val_count traceRun
  rw [poppedTypes] at c1
  have total : allocated.val_types.val.length < 2 ^ 32 := by
    rwa [sameTypes] at fitsAfter
  have clsVal := LiftExcEdge.new_val_number clsRun (by rw [poppedTypes]; exact fits)
  have reasonVal := LiftExcEdge.new_val_number reasonRun (by omega)
  have traceVal := LiftExcEdge.new_val_number traceRun (by omega)
  rw [poppedTypes] at clsVal
  -- the reader in the installed row
  have retained : ∀ row, after.blocks.val[site.current.val]? = some row →
      row.instrs.val <+: site.original.instrs.val := by
    intro row at_
    obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ at_
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    exact finalBody
  have readerAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none) := by
    obtain ⟨suffix, complete⟩ := retained _ rowAt
    rw [Nat.add_zero, ← complete, rowInstrs]
    simp
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨ids, updated, rowBody, step, _, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site setting.links
      (LiftSsaExt.module_function_at_of_callee unique site.linked) site.lifted.rows readerAt
  obtain rfl := LiftFloatSites.set_instr_edge_prim_none step
  rw [LiftSsaExt.Program.lower_landing (kind := .tryHandler) (dsts := dsts) lowered, dstsVal] at atCode
  have wide := (SharedRegisters.placement_layout site).1
  refine LiftTryLandings.try_landing site found opcode16 operand isY dispatch stopAt within path caught
    targetCaught kind slotEq isTry fetched (by simpa only [Nat.add_zero] using atCode) (regs := ((landing.regs.write
      (CoreToFullSsa.slot site.entry.params.val cls) (.atom (Beam.classAtom exc.cls))).write
      (CoreToFullSsa.slot site.entry.params.val reason) exc.reason).write
      (CoreToFullSsa.slot site.entry.params.val trace) (.rawStacktrace exc.cls exc.stacktrace)) ?_ nextPc retained ?_
  · simp [FullSsa.bindResults, LiftSsaExt.landingValues]
  · exact try_case_registers _ _ _ site.registers site.registerWidth
      (LiftReadPrefix.ReadDone.start (s := before) (t := quiet) site).below wide afterLay dropped
      width kept written (by omega) (by omega) (by omega)

/-- **`catch_end` with a caught exception.** -/
theorem catch_end_site (setting : Setting runtime core real lifted folded)
    {beam ssaHandler : Handler} {exc : Exception} {slot : Nat}
    (caught : s.frame.caught = some (beam, exc)) (targetCaught : t.frame.caught = some (ssaHandler, exc))
    (kind : beam.kind = ssaHandler.kind) (atNext : s.frame.point.pc = beam.target + 1)
    (targetPc : t.frame.point.pc = ssaHandler.target) (clear : t.frame.handlers = [])
    (lands : HandlerLands core lifted beam s.frame.handlers ssaHandler s.frame t.frame)
    (fetched : folded.fetch s.frame.point = some (.reference (.catchEnd slot)))
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ContinuingSite runtime folded lifted core s t := by
  have takes : (beam.slot == slot && beam.kind == .catchHandler) = true := by
    by_contra other
    apply notStuck
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp only [FullBeam.exec, catchEnd, caught]
    rw [if_neg other]
  obtain ⟨slotEq, isCatch⟩ : beam.slot = slot ∧ beam.kind = .catchHandler := by simpa using takes
  obtain ⟨landing, dst, edge, path, landRegs, reader, jump, rest⟩ := (lands exc).2 isCatch
  rw [landing_self targetPc clear targetCaught] at path
  obtain ⟨caughtValue, single⟩ : ∃ value, LiftSsaExt.landingValues runtime .catchHandler exc = [value] := ⟨_, rfl⟩
  obtain ⟨writes, resumed, arguments, tail, pending⟩ := rest caughtValue
  obtain ⟨site, -⟩ := pending
  have resumedFree : resumed.caught = none := site.handlers.2.2.2
  let u : State World := { s with frame := { caughtFrame s.frame beam with regs := s.frame.regs.write 0 caughtValue } }
  have site : FramePlacement core u.frame resumed :=
    Eq.mp (congrArg (fun f => FramePlacement core f resumed)
      (landing_next (f := s.frame) (exc := exc) (s.frame.regs.write 0 caughtValue) atNext)) site
  obtain ⟨stop, ins, stopAt, within, found, opcode, nextPc⟩ :=
    placed_bytecode setting (s := u) (t := ⟨resumed, t.stack, t.process⟩) site fetched rfl (op := 63)
      (fun _ origin => origin) (by decide)
  have opcode16 : ins.opcode = 63#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  have next := production_catch_end_site (source := s.frame) (value := caughtValue) site found opcode16 dispatch stopAt
    within nextPc
  refine .catchLanding (landing := landing) (resumed := resumed) (writes := writes) path caught
    targetCaught kind slotEq isCatch fetched reader jump ?_ ?_ ?_
  · intro value same
    obtain rfl := (List.cons.inj (single.symm.trans same)).1
    rw [landRegs]
    exact arguments
  · intro value same
    obtain rfl := (List.cons.inj (single.symm.trans same)).1
    rw [landRegs]
    have silent := tail none
    rwa [show ({ resumed with caught := none } : Frame) = resumed by
      obtain ⟨_, _, _, _⟩ := resumed
      cases resumedFree
      rfl] at silent
  · intro value same
    obtain rfl := (List.cons.inj (single.symm.trans same)).1
    exact next

/-! ## The family -/

/-- **`try_case` and `catch_end` continue where an exception is caught.** The pair is a landing, so the handler row
leads to the handler's label (`CaughtLanding`); `CAUGHT-AT-HEAD` puts the source just past that label. -/
theorem caught_sites : LiftTryFamily.CaughtSites := by
  intro World runtime core _ real lifted folded s t handler exc slot setting inv agree caught fetched notStuck
  have atNext : s.frame.point.pc = handler.target + 1 := by
    obtain ⟨here | next, head, -⟩ := inv.caught handler exc caught
    · exfalso
      have point : s.frame.point = ⟨s.frame.point.modAtom, handler.target⟩ := by rw [← here]
      rw [← point] at head
      rcases fetched with at_ | at_ <;> rw [at_] at head <;> cases head
    · exact next
  obtain ⟨⟨beam, ssaHandler, raised, sourceCaught, targetCaught, kind, -, targetPc, clear⟩, lands⟩ :=
    agree.caught_landing caught
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (sourceCaught.symm.trans caught))
  have meets := lands _ _ _ _ caught targetCaught
  rcases fetched with at_ | at_
  · exact ⟨none, try_case_site setting caught targetCaught kind atNext targetPc clear meets at_ notStuck⟩
  · exact ⟨none, catch_end_site setting caught targetCaught kind atNext targetPc clear meets at_ notStuck⟩

/-- **G4 for the `try` family.** -/
theorem try_family_sites : LiftFamilySites.FamilySites .try := LiftTryFamily.try_family caught_sites

end BeamcProofs.Top.LiftCaughtSites
