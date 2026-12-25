import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftCallSites
import BeamcProofs.Top.LiftNifLoaded
import BeamcProofs.Top.LiftHop.BsMatchGet

/-! # `nif_start` (179) at a placement (G4 and G5 `call`)

The stub's NIF is loaded or not, and a handler is open in the stub's frame or not:

* **no handler open**: the lifter's query. Loaded, both sides run the NIF's call, whatever handlers the callers have
  (`LiftNifLoaded.nif_loaded_placed`); not loaded, both fall through (`LiftNifStart.placed_unloaded`);
* **a handler open** (no compiled module has one there): the lifter emits only the marker `NifStart []`. Not loaded,
  the marker is a silent row (`marker_site`); loaded, the source is stuck (`FullBeam.exec`), so a safe run never is
  there.
-/

namespace BeamcProofs.Top.LiftNifSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCallSites
open private lowerSingle from BeamcProofs.Frontend.DecodeInstructions

set_option maxHeartbeats 2000000

/-! ## The marker of a stub with an open handler -/

/-- With a handler open, `lift_nif_start` emits the marker and nothing else. -/
theorem marker_run {state after : FnLift} {input : LiftInput} {idx : Usize}
    (run : FnLift.lift_nif_start state input idx = ok (.Ok (), after)) (opened : state.hstack.val ≠ []) :
    FnLift.prim0 state .NifStart (alloc.vec.Vec.new ssa.ValId) none = ok after := by
  unfold FnLift.lift_nif_start at run
  obtain ⟨i, -, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨marked, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact emitted
  · obtain ⟨empty, emptyRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have emptyFalse : empty = false := by
      unfold alloc.vec.Vec.is_empty at emptyRun
      have := Result.ok_injective emptyRun
      rw [← this]; simp [opened]
    subst emptyFalse
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨marked, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact emitted

/-- The marker lowers to a silent row. -/
theorem marker_lowered {core : ssa.SsaProgram} [ProgOf core] {program : LiftSsaExt.Program} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry
      (.Prim (alloc.vec.Vec.new ssa.ValId) .NifStart (alloc.vec.Vec.new ssa.ValId) none) link = some body) :
    body = .reference (.prim ⟨.discard, [.constant .nil], [], none⟩) := by
  cases program with
  | reference => cases lowered
  | extended => exact (Option.some.inj lowered).symm

section Sites

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
  {instruction : LiftGuard.SourceInstruction}

/-- **The marker at a placement**: both sides step once, silently, to the next instruction. -/
theorem marker_site (p : PlacedImage runtime core real lifted folded entry s t 179 instruction)
    (opened : p.site.state.hstack.val ≠ [])
    (sourceStep : LiftGuard.sourceStep runtime folded s = .next [] s.advance) :
    LocalStepSite runtime folded lifted s t p.site := by
  have opcode16 : p.ins.opcode = 179#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := LiftNifStart.dispatch_nif_start p.found opcode16 dispatch
  obtain ⟨nextRow, active, nextAt, appended, afterEq⟩ :=
    prim0_shape (marker_run run opened) p.site.active p.site.prefixAt
  obtain ⟨next, width, emission⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  obtain ⟨final, atFinal, _, ⟨rest, complete⟩⟩ := (p.site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
  have inOriginal : p.site.original.instrs.val[p.site.prefixRow.instrs.val.length + 0]? =
      some (.Prim (alloc.vec.Vec.new ssa.ValId) .NifStart (alloc.vec.Vec.new ssa.ValId) none) := by
    rw [← complete, appended, List.append_assoc]
    simp
  obtain ⟨body, lowered, fetched⟩ := p.site.fetch_data_instruction p.setting.links
    (LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked) p.site.lifted.rows inOriginal rfl
  obtain rfl := marker_lowered lowered
  have targetAt : lifted.fetch t.frame.point =
      some (.reference (.prim ⟨.discard, [.constant .nil], [], none⟩)) := by simpa using fetched
  have ran : LiftSsaExt.step runtime lifted t = .next [] t.advance := by
    rw [LiftSsaExt.step_of_fetch runtime lifted t targetAt]
    simp [LiftSsaExt.exec, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, State.withRegs, State.atPc]
  have steps : ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) t [] t.advance := .next ran (.refl _)
  have sourcePc : p.site.context.offsets[next.val]? = some s.advance.frame.point.pc := by
    rw [width, skipZero]
    simpa [State.advance, State.atPc] using p.next
  have destination : FrameSite core s.advance.frame t.advance.frame := by
    refine ⟨p.site.advance p.stopAt p.within dispatch width active nextAt sourcePc rfl
      (by simp [State.advance, State.atPc, appended]) ?_ ?_ ?_⟩
    · rw [afterEq]
      exact ⟨p.site.registers.1, p.site.registers.2, p.site.registers.3, p.site.registers.4, p.site.registers.5,
        p.site.registers.6⟩
    · rw [afterEq]
      exact p.site.registerWidth
    · rw [afterEq]
      exact p.site.handlers
  refine .quietAdvance sourceStep ⟨steps, rfl, rfl, ?_, rfl, rfl⟩ (.single ran) destination
  show t.process = { t.process with reds := t.process.reds }
  cases t.process; rfl

/-! ## `nif_start` -/

/-- `nif_start` has no operand. -/
theorem nif_start_operands {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr} {l : List FullBeam.Instr}
    (op : ins.opcode.val = 179) (lowered : Frontend.lowerInstruction ctx pc ins = some l) : ins.args.val = [] := by
  cases args : ins.args.val with
  | nil => rfl
  | cons head rest => simp [Frontend.lowerInstruction, op, args, lowerSingle] at lowered

/-- **`nif_start`** (179), both halves, loaded or not, with or without an open handler. -/
theorem nif_start_placed (p : PlacedImage runtime core real lifted folded entry s t 179 instruction) :
    (∀ events s', LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, ContinuingSite runtime folded lifted core s t width) ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  have opcode16 : p.ins.opcode = 179#u16 := UScalar.eq_of_val_eq (by simpa using p.opcode)
  have noArgs := nif_start_operands p.opcode p.lowered
  obtain ⟨m, f, args, same⟩ := lowered_nif_start p.opcode noArgs p.lowered
  have ref := p.lowered
  have image := p.image
  rw [(List.cons.inj same).1] at ref image
  have fetched := p.fetched
  rw [LiftF0Sites.image_nifStart image] at fetched
  -- the handlers of the frame are the lifter's
  have rows := p.site.handlers.1
  rw [p.uncaught] at rows
  simp only [Option.map_none, Option.toList_none, List.nil_append] at rows
  have unloadedStep (loadedSrc : nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) = false) :
      LiftGuard.sourceStep runtime folded s = .next [] s.advance := LiftNifStart.source_unloaded fetched loadedSrc
  by_cases noHandler : p.site.state.hstack.val = []
  · have sClear : s.frame.handlers = [] := by
      rw [noHandler, List.reverse_nil] at rows
      exact List.forall₂_nil_right_iff.mp rows
    have facts := LiftF0Sites.nif_start_site p.setting p.shape.modulesFit p.shape.ranges p.site p.found p.opcode
      noArgs ref p.stopAt p.within noHandler
    cases loadedSrc : nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) with
    | true =>
      have both := LiftNifLoaded.nif_loaded_placed p.setting p.agree p.site p.found opcode16 noArgs ref p.stopAt
        p.within noHandler sClear facts fetched loadedSrc p.notStuck
      exact ⟨fun _ _ _ => ⟨none, .nifLoaded fetched both.1⟩, both.2⟩
    | false =>
      have step := unloadedStep loadedSrc
      obtain ⟨mEq, fEq, lenEq, narrow, valsFit, rowsFit⟩ := facts
      have world : s.process.world = t.process.world := by
        have := congrArg (·.world) p.agree.process
        simpa using this
      have unloaded : nifLoadedAt runtime t.process.world (.atom p.site.lifted.input.mc.mod_atom.val)
          (.atom p.site.state.fi.fun_atom.val) (.int (p.site.state.fi.arity.val : Int)) = false := by
        rw [← world, ← mEq, ← fEq, ← lenEq]
        exact loadedSrc
      exact ⟨fun _ _ _ => ⟨none, .placed p.site (LiftNifStart.placed_unloaded p.site p.setting.links
          (uniqueIds core real) p.site.lifted.rows p.stopAt p.within p.found opcode16 narrow noHandler valsFit rowsFit
          step p.next unloaded)⟩,
        fun noNext => (noNext _ _ step).elim⟩
  · cases loadedSrc : nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) with
    | true =>
      have opened : s.frame.handlers ≠ [] := by
        intro clear
        rw [clear] at rows
        exact noHandler (List.reverse_eq_nil_iff.mp (List.forall₂_nil_left_iff.mp rows))
      refine (p.notStuck ?_).elim
      rw [LiftGuard.source_fetch_reference runtime folded s fetched]
      simp [FullBeam.exec, loadedSrc, opened]
    | false =>
      have step := unloadedStep loadedSrc
      exact ⟨fun _ _ _ => ⟨none, .placed p.site (marker_site p noHandler step)⟩,
        fun noNext => (noNext _ _ step).elim⟩

end Sites

/-! ## By opcode -/

/-- **`nif_start`** (179). -/
theorem nif_start_sites : ImageSites 179 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p moves
  exact (nif_start_placed p).1 _ _ moves

theorem nif_start_stops : ImageStops 179 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  exact (nif_start_placed p).2 noNext

end BeamcProofs.Top.LiftNifSites
