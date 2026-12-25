import BeamcProofs.Top.LiftAdmitPlacedNifSite
import BeamcProofs.Top.LiftNifCall
import BeamcProofs.Top.LiftHopF0Reference
import BeamcProofs.Top.LiftHopF0Layout
import BeamcProofs.Top.LiftHopF0EntrySetup
import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierGraph
import Batteries.Tactic.OpenPrivate

/-! **NIFSTART-PLACED (c): `nif_start` with its NIF loaded, at a placement** (`nifStartLoadedF0`).

A `-nifs` stub's `nif_start` (179) whose NIF is loaded runs the NIF on `x0 .. x(A-1)`
(`FullBeam.exec .nifStart`). The lifter emits the query `loaded = NifStart [M, F, A]` closing the
open row with `Branch loaded nif cont`, and the `nif` row's `TailCallApply M F x_args` passes the
lifter's `x_args` there (`lift.rs` `lift_nif_start`); the query row runs the loaded NIF's call on
those arguments (`CoreToFullSsa.nifArgs`). So:

* the stub's arguments the target row reads are the source's `x0 .. x(A-1)`: `nifArgs` finds the
  placed row (the function is SSA, `verify_function` accepted it: its query is the only definition
  of `loaded`, `nifArgs_placed`), and the `x_args` read the registers the placement relates
  (`LiftReachableFrames.collected_reads`);
* after the query's three constant moves, both sides run `nifCall` on the same values
  (`LiftNifCall`): a return to a caller, or a raise to a caller's handler, is `ContinuingSite.nifLoaded`;
  a return to an empty stack, or a raise nobody handles, is a stop site.
-/

namespace BeamcProofs.Top.LiftNifLoaded

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftF0Sites
open BeamcProofs.Opt.FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations verified_unique_destinations)
open BeamcCore.Lift.ssa.lift (FnLift)
open private callee from BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ## The stub's arguments of the placed query -/

/-- Every function of the real lift was accepted by `verify_function`, so each value is defined
once in it. -/
theorem lifted_unique {core : ssa.SsaProgram} (real : RealLift core) {fn : ssa.SsaFunction} {base : Nat}
    (linked : (CoreToFullSsa.programLink (funIndex := none) core).callee fn.id = some (fn, base)) :
    (fn.blocks.val.flatMap verifierBlockDefinitions).Nodup := by
  have indexed : core.functions.val[fn.id.val]? = some fn := by
    change callee core fn.id = _ at linked
    obtain ⟨g, atIndex, rest⟩ := Option.bind_eq_some_iff.mp linked
    split at rest
    · cases rest
    · obtain ⟨pc, _, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj rest)
      exact atIndex
  obtain ⟨_, _, _, functionsRun, _⟩ := LiftProgram.lift_program_tables real.lifts
  have number : (UScalar.cast .Usize fn.id).val = fn.id.val := BeamcProofs.Ssa.cast_usize fn.id
  obtain ⟨_, _, run, verified⟩ :=
    (LiftProgram.lift_program_functions_rows functionsRun).2 (UScalar.cast .Usize fn.id) fn (by rwa [number])
  exact verified_unique_destinations
    (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify (LiftHopGeneric.verify_code_of_function verified))
    (LiftFunction.instructions_fit_of_lift_function run)

/-- Two rows of a function defining one value are one row. -/
theorem same_row_of_defines {blocks : List ssa.SsaBlock} (nodup : (blocks.flatMap verifierBlockDefinitions).Nodup)
    {v : ssa.ValId} {a b : ssa.SsaBlock} (aIn : a ∈ blocks) (bIn : b ∈ blocks)
    (aDef : v ∈ verifierBlockDefinitions a) (bDef : v ∈ verifierBlockDefinitions b) : a = b := by
  obtain ⟨i, iIn, rfl⟩ := List.getElem_of_mem aIn
  obtain ⟨j, jIn, rfl⟩ := List.getElem_of_mem bIn
  have pairwise := (List.nodup_flatMap.mp nodup).2
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd bDef ((List.pairwise_iff_getElem.mp pairwise) i j iIn jIn lt aDef)
  · subst eq; rfl
  · exact absurd aDef ((List.pairwise_iff_getElem.mp pairwise) j i jIn iIn gt bDef)

/-- A row holding the query of `[loaded]` defines `loaded`. -/
theorem defines_of_holds {b : ssa.SsaBlock} {loaded : ssa.ValId}
    (holds : CoreToFullSsa.holdsNifQuery [loaded] b = true) : loaded ∈ verifierBlockDefinitions b := by
  simp only [CoreToFullSsa.holdsNifQuery, List.any_eq_true] at holds
  obtain ⟨i, mem, matched⟩ := holds
  simp only [CoreToFullSsa.isNifQuery] at matched
  simp only [verifierBlockDefinitions, List.mem_append, List.mem_flatMap]
  refine .inr ⟨i, mem, ?_⟩
  cases i <;> try simp at matched
  rename_i d op _ _
  cases op <;> simp at matched
  simp [verifierDestinations, matched]

/-- **`nifArgs` of a query in an SSA function**: the row holding it ends in `Branch` into a row ending
in `TailCallApply M F args`; `nifArgs` reads those `args`. -/
theorem nifArgs_of_rows {fn : ssa.SsaFunction} (nodup : (fn.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    {d : Nat} {row : ssa.SsaBlock} (rowAt : fn.blocks.val[d]? = some row)
    {dsts qargs : alloc.vec.Vec ssa.ValId} {loaded : ssa.ValId} (dstsEq : dsts.val = [loaded])
    (holds : ssa.SsaInstr.Prim dsts .NifStart qargs none ∈ row.instrs.val)
    {cond : ssa.ValId} {nif cont : U32} {yesArgs noArgs : alloc.vec.Vec ssa.ValId}
    (term : row.term = .Branch cond nif yesArgs cont noArgs)
    {nifRow : ssa.SsaBlock} (nifAt : fn.blocks.val[nif.val]? = some nifRow)
    {mv fv : ssa.ValId} {ids : alloc.vec.Vec ssa.ValId} (nifTerm : nifRow.term = .TailCallApply mv fv ids) :
    CoreToFullSsa.nifArgs fn [loaded] = some ids.val := by
  have rowIn : row ∈ fn.blocks.val := List.mem_of_getElem? rowAt
  have holdsRow : CoreToFullSsa.holdsNifQuery [loaded] row = true := by
    simp only [CoreToFullSsa.holdsNifQuery, List.any_eq_true]
    exact ⟨_, holds, by simp [CoreToFullSsa.isNifQuery, dstsEq]⟩
  have found : fn.blocks.val.find? (CoreToFullSsa.holdsNifQuery [loaded]) = some row := by
    cases first : fn.blocks.val.find? (CoreToFullSsa.holdsNifQuery [loaded]) with
    | none =>
      exact absurd holdsRow (by simpa using List.find?_eq_none.mp first row rowIn)
    | some b =>
      have bHolds := List.find?_some first
      have bIn := List.mem_of_find?_eq_some first
      rw [same_row_of_defines nodup bIn rowIn (defines_of_holds bHolds) (defines_of_holds holdsRow)]
  simp [CoreToFullSsa.nifArgs, found, term, nifAt, nifTerm]

theorem headerInstructions_mem {flag : Bool} {l : List ssa.SsaInstr} {x : ssa.SsaInstr} (h : x ∈ l) :
    x ∈ LiftCompaction.headerInstructions flag l := by
  unfold LiftCompaction.headerInstructions
  split
  · split <;> simp_all
  · exact h

/-- **The placed query's stub arguments** (`nifArgs` on the installed function): the `x_args` of the
`nif` row's `TailCallApply`, through compaction (which keeps the query and the `TailCallApply` and
renumbers the `Branch`'s rows). -/
theorem nifArgs_placed {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    (nodup : (site.fn.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {loaded mv fv : ssa.ValId} {nif cont : U32} {instrs : alloc.vec.Vec ssa.SsaInstr}
    {dsts qargs ids : alloc.vec.Vec ssa.ValId} (dstsEq : dsts.val = [loaded])
    (holds : ssa.SsaInstr.Prim dsts .NifStart qargs none ∈ instrs.val)
    (shape : site.original =
        { site.prefixRow with instrs, term := .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) })
    (nifRowAt : site.lifted.emitted.blocks.val[nif.val]? =
        some { LiftExcEdge.newRow nif with term := .TailCallApply mv fv ids }) :
    CoreToFullSsa.nifArgs site.fn [loaded] = some ids.val := by
  have rawTerm : site.original.term =
      .Branch loaded nif (alloc.vec.Vec.new _) cont (alloc.vec.Vec.new _) := by rw [shape]
  obtain ⟨visited, mapIds, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, mapped, final, header, _, rank, remap, finalAt, _, _, termAt, instructions⟩ :=
    retained _ _ site.originalAt site.reachable
  have inside := (List.getElem?_eq_some_iff.mp site.originalAt).1
  have denseEq : dense.val = site.dense.val := by
    rw [rank, site.rank]
    apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
    intro i
    exact (reachable i).trans (site.visitedRows i).symm
  rw [denseEq] at finalAt
  have keepTerm := remap.2.2.2
  rw [rawTerm] at keepTerm
  obtain ⟨newYes, newNo, yesIds, _, remapped⟩ := LiftEdges.remap_branch keepTerm
  have termEq : final.term =
      .Branch loaded newYes (alloc.vec.Vec.new ssa.ValId) newNo (alloc.vec.Vec.new ssa.ValId) :=
    termAt.trans remapped
  -- the `nif` row and its `TailCallApply`
  have nifReached := (site.branch_reached rawTerm).1
  obtain ⟨nifId, nifMoved, nifFinal, _, nifIds, _, nifRemap, nifFinalAt, _, _, nifTermAt, _⟩ :=
    retained _ _ nifRowAt nifReached
  have yesNumber : newYes = nifId := by
    rw [BeamcProofs.Ssa.deref_val] at yesIds
    exact Option.some.inj (yesIds.symm.trans nifIds)
  have nifKeep := nifRemap.2.2.2
  have movedTerm : nifMoved.term = .TailCallApply mv fv ids := by
    simp only [ssa.verify.remap_term] at nifKeep
    exact (Result.ok_injective nifKeep).symm
  -- the query survives compaction
  have queryIn : ssa.SsaInstr.Prim dsts .NifStart qargs none ∈ final.instrs.val := by
    obtain ⟨_, rows⟩ := LiftEdges.remap_instructions remap.2.2.1
    have origIn : ssa.SsaInstr.Prim dsts .NifStart qargs none ∈ site.original.instrs.val := by
      rw [shape]; exact holds
    obtain ⟨k, kAt⟩ := List.mem_iff_getElem?.mp origIn
    obtain ⟨updated, placed, moved⟩ := rows k _ kAt
    have same : updated = .Prim dsts .NifStart qargs none := by
      rcases moved.1 with ⟨_, eq⟩ | ⟨_, _, edge, _, _⟩
      · exact eq
      · simp [ssa.verify.instr_edge] at edge
    rw [instructions]
    apply headerInstructions_mem
    rw [← same]
    exact List.mem_of_getElem? placed
  rw [← yesNumber] at nifFinalAt
  exact nifArgs_of_rows nodup finalAt dstsEq queryIn termEq nifFinalAt (nifTermAt.trans movedTerm)

/-! ## The loaded `nif_start` at a placement -/

private theorem widen_back (id : Std.U32) : UScalar.cast .U32 (UScalar.cast .U64 id) = id := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  have widened : (UScalar.cast .U64 id).val = id.val := by simp
  rw [widened]
  exact Nat.mod_eq_of_lt (show id.val < 2 ^ 32 from id.bv.isLt)

/-- **NIFSTART-PLACED (c), `nif_start` with its NIF loaded**, where no handler is open. After the query's three
constant moves the target's `nifStart` row reads the stub's arguments the source reads (`nifArgs_placed`,
`collected_reads`) and both sides run the loaded NIF's call (`LiftNifCall`), whatever handlers the callers have. -/
theorem nif_loaded_placed {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : State World}
    (setting : Setting runtime core real lifted folded) (agree : StatesAgree core lifted s t)
    (site : FramePlacement core s.frame t.frame) {ins : beam.BeamInstr} {m f : Nat} {args : List FullBeam.Src}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode16 : ins.opcode = 179#u16)
    (noArgs : ins.args.val = [])
    (ref : Frontend.lowerInstruction site.context s.frame.point.pc ins = some [.nifStart m f args]) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (noHandler : site.state.hstack.val = []) (sClear : s.frame.handlers = [])
    (facts : m = site.lifted.input.mc.mod_atom.val ∧ f = site.state.fi.fun_atom.val ∧
      args.length = site.state.fi.arity.val ∧ site.state.fi.arity.val < 256 ∧
      site.state.val_types.val.length + 4 < 2 ^ 32 ∧ site.state.blocks.val.length + 2 < 2 ^ 32)
    (fetched : folded.fetch s.frame.point = some (.reference (.nifStart m f args)))
    (loadedSrc : nifLoadedAt runtime s.process.world (.atom m) (.atom f) (.int args.length) = true)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    (∀ trace s', LiftGuard.sourceStep runtime folded s = .next trace s' →
      ∃ raw t', ObservedSteps core runtime folded lifted s t trace raw s' t' ∧
        EmissionSpan (LiftSsaExt.step runtime lifted) t raw t' ∧ StatesAgree core lifted s' t') ∧
    ((∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
      LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)) := by
  obtain ⟨mEq, fEq, lenEq, narrow, valsFit, rowsFit⟩ := facts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, lenArity, regsArgs⟩ :=
    LiftNifStartSite.lowered_nif_start_at (by rw [opcode16]; rfl) noArgs ref
  have argsRegs : args = (List.range site.state.fi.arity.val).map FullBeam.Src.reg := by
    rw [regsArgs, ← lenArity, lenEq]
  subst mEq fEq
  -- the rows
  have fits := site.lifted.rows
  have bounded : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨run, _⟩ := LiftNifStart.dispatch_nif_start found opcode16 dispatch
  obtain ⟨ids, mv, fv, av, loaded, arity, dsts, qargs, nif, cont, instrs, xRun, arityVal, mvEq, fvEq, avEq,
    loadedEq, dstsEq, argsEq, instrsEq, _, _, _, typesEq, shape, nifRowAt, _, _, _⟩ :=
    LiftNifStart.placed_rows site stopAt within dispatch run narrow noHandler valsFit rowsFit bounded
  obtain ⟨types, _⟩ :=
    BeamcProofs.Top.LiftHopGeneric.dispatch_kept site.lifted site.emission site.active stopAt within dispatch
  have typeAt : ∀ (k : Nat) (ty : ssa.ValType), after.val_types.val[k]? = some ty →
      site.fn.val_types.val[k]? = some ty := by
    intro k ty h
    obtain ⟨rest, eq⟩ := types
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  have avTerm := typeAt av.val .Term (by rw [typesEq, avEq, mvEq]; simp)
  have loadedBool := typeAt loaded.val .Bool (by rw [typesEq, loadedEq, mvEq]; simp)
  have unique := uniqueIds core real
  obtain ⟨f0, f1, f2, f3⟩ :=
    LiftNifStart.placed_fetch site setting.links unique fits dstsEq argsEq instrsEq shape avTerm loadedBool
  -- the stub's arguments of the query row are the lifter's `x_args`
  have holds : ssa.SsaInstr.Prim dsts .NifStart qargs none ∈ instrs.val := by rw [instrsEq]; simp
  have nifFound := nifArgs_placed site (lifted_unique real site.linked) fits dstsEq holds shape nifRowAt
  rw [nifFound] at f3
  simp only [Option.getD_some] at f3
  -- the three constant moves
  let entryP := site.entry.params.val
  let mA : FullVal := .atom site.lifted.input.mc.mod_atom.val
  let fA : FullVal := .atom site.state.fi.fun_atom.val
  let aA : FullVal := .int arity.val
  let t1 := t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entryP mv) mA)
  let t2 := t1.advance.withRegs (t1.frame.regs.write (CoreToFullSsa.slot entryP fv) fA)
  let t3 := t2.advance.withRegs (t2.frame.regs.write (CoreToFullSsa.slot entryP av) aA)
  have step1 : LiftSsaExt.step runtime lifted t = .next [] t1 := LiftNifStart.move_step f0
  have step2 : LiftSsaExt.step runtime lifted t1 = .next [] t2 := LiftNifStart.move_step (by
    simpa [t1, State.advance, State.atPc, State.withRegs] using f1)
  have step3 : LiftSsaExt.step runtime lifted t2 = .next [] t3 := LiftNifStart.move_step (by
    simpa [t2, t1, State.advance, State.atPc, State.withRegs, Nat.add_assoc] using f2)
  have silentSteps : BeamcProofs.Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) t [] t3 :=
    .next step1 (.next step2 (.next step3 (.refl _)))
  have prelude : LiftBranchTrace.Prefix runtime lifted t t3 [] := by
    refine ⟨silentSteps, rfl, rfl, ?_, rfl, rfl⟩
    show t.process = { t.process with reds := t.process.reds }
    cases t.process; rfl
  have queryAt : lifted.fetch t3.frame.point = some (.reference (.ext (.nifStart
      (CoreToFullSsa.operand entryP mv) (CoreToFullSsa.operand entryP fv) (CoreToFullSsa.operand entryP av)
      (ids.val.map (CoreToFullSsa.operand entryP)) [CoreToFullSsa.slot entryP loaded] false))) := by
    simpa [t3, t2, t1, State.advance, State.atPc, State.withRegs, Nat.add_assoc] using f3
  -- the operands it reads
  have slotNe : ∀ a b : ssa.ValId, a.val ≠ b.val →
      CoreToFullSsa.slot entryP a ≠ CoreToFullSsa.slot entryP b :=
    fun a b ne same => ne (congrArg (·.val) (CoreToFullSsa.slot_injective _ same))
  have n1 := slotNe mv fv (by omega)
  have n2 := slotNe mv av (by omega)
  have n3 := slotNe fv av (by omega)
  have readM : (CoreToFullSsa.operand entryP mv).read t3.frame.regs = some mA := by
    simp [t3, t2, t1, State.advance, State.atPc, State.withRegs, CoreToFullSsa.operand,
      FullSsa.Operand.read, RegFile.write, n1, n2, n3, Ne.symm n1, Ne.symm n2, Ne.symm n3]
  have readF : (CoreToFullSsa.operand entryP fv).read t3.frame.regs = some fA := by
    simp [t3, t2, t1, State.advance, State.atPc, State.withRegs, CoreToFullSsa.operand,
      FullSsa.Operand.read, RegFile.write, n1, n2, n3, Ne.symm n1, Ne.symm n2, Ne.symm n3]
  have readA : (CoreToFullSsa.operand entryP av).read t3.frame.regs = some aA := by
    simp [t3, t2, t1, State.advance, State.atPc, State.withRegs, CoreToFullSsa.operand,
      FullSsa.Operand.read, RegFile.write, n1, n2, n3, Ne.symm n1, Ne.symm n2, Ne.symm n3]
  have below : LiftReadPrefix.RegistersBelow site.state := site.lifted.emitsIn_names site.emission
  have w1 := LiftNifStart.registers_write_unbound site.registers below (id := mv) (by omega) mA
  have w2 := LiftNifStart.registers_write_unbound w1 below (id := fv) (by omega) fA
  have w3 := LiftNifStart.registers_write_unbound w2 below (id := av) (by omega) aA
  have lay : site.state.fi.arity.val ≤ site.state.lay.nx.val := by
    obtain ⟨_, split, layout, splitFi, readyFi, layoutRun, siteLay⟩ := LiftHopGeneric.placement_lay site
    have same : split.fi = site.state.fi :=
      (splitFi.trans readyFi.symm).trans (LiftNifStartSite.placement_fi site).symm
    have wide := LiftHopGeneric.compute_layout_arity layoutRun (by rw [same]; omega)
    rw [siteLay, ← same]
    exact wide
  have collected := LiftReachableFrames.collected_args xRun
  rw [← widen_back site.state.fi.arity] at collected
  have widened : (UScalar.cast .U64 site.state.fi.arity).val = site.state.fi.arity.val := by simp
  have reads := LiftReachableFrames.collected_reads collected w3 (by rw [widened]; omega) (by rw [widened]; exact lay)
  rw [widened] at reads
  have targetArgs : (ids.val.map (CoreToFullSsa.operand entryP)).mapM (FullSsa.Operand.read t3.frame.regs) =
      args.mapM (FullBeam.Src.read s.frame.regs) := by
    rw [argsRegs]
    exact reads
  -- the NIF is loaded for the target's values too
  have world : s.process.world = t.process.world := by
    have := congrArg (·.world) agree.process
    simpa using this
  have loadedT : nifLoadedAt runtime t3.process.world mA fA aA = true := by
    show nifLoadedAt runtime t.process.world mA fA (.int arity.val) = true
    rw [← world, arityVal, ← lenEq]
    exact loadedSrc
  have targetClear : t3.frame.handlers = [] := site.handlers.2.1
  have sameModule : s.currentModule = t3.currentModule :=
    site.sourceMod.trans (site.functionMod.trans (congrArg Point.modAtom site.targetPc).symm)
  -- both steps
  have sourceStep : LiftGuard.sourceStep runtime folded s =
      match args.mapM (FullBeam.Src.read s.frame.regs) with
      | some values => nifCall runtime s site.lifted.input.mc.mod_atom.val site.state.fi.fun_atom.val values
      | none => .stuck := by
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    cases read : args.mapM (FullBeam.Src.read s.frame.regs) <;>
      simp [FullBeam.exec, loadedSrc, sClear, nifTarget, read]
  cases read : args.mapM (FullBeam.Src.read s.frame.regs) with
  | none => exact (notStuck (by rw [sourceStep, read])).elim
  | some values =>
    rw [read] at sourceStep targetArgs
    have ran : FullSsa.exec runtime lifted.tables t3 (.ext (.nifStart
        (CoreToFullSsa.operand entryP mv) (CoreToFullSsa.operand entryP fv) (CoreToFullSsa.operand entryP av)
        (ids.val.map (CoreToFullSsa.operand entryP)) [CoreToFullSsa.slot entryP loaded] false)) =
        nifCall runtime t3 site.lifted.input.mc.mod_atom.val site.state.fi.fun_atom.val values := by
      simp [FullSsa.exec, FullSsa.execExt, FullSsa.execNifStart, readM, readF, readA, loadedT, targetClear, nifTarget,
        targetArgs, mA, fA]
    have targetRun : LiftSsaExt.step runtime lifted t3 = lifted.finishTailCall t3
        (LiftSsaExt.builtinReturns runtime nifExports (t3.charge runtime 1).2 site.lifted.input.mc.mod_atom.val
          site.state.fi.fun_atom.val values)
        (nifCall runtime t3 site.lifted.input.mc.mod_atom.val site.state.fi.fun_atom.val values) := by
      rw [LiftSsaExt.step_of_fetch runtime lifted t3 queryAt]
      simp only [LiftSsaExt.exec, ran, LiftSsaExt.nifReturns, readM, readF, targetArgs, mA, fA]
    exact ⟨fun _ _ step => LiftNifCall.nif_loaded_continue sourceStep prelude targetRun agree sameModule sClear
        site.handlers.2.1 step,
      fun noNext => LiftNifCall.nif_loaded_stop sourceStep prelude targetRun agree sameModule sClear
        site.handlers.2.1 noNext notStuck⟩

/-- **`nif_start` with its NIF loaded, in F0**: `ContinuingSite.nifLoaded`, or a stop site. -/
theorem nifStartLoadedF0 : NifStartLoadedF0 := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers
    uncaught empty safe s t reached agree site ins m f args found op noArgs ref fetched loadedSrc
  have opcode16 : ins.opcode = 179#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
    (by rw [opcode16]; with_unfolding_all decide)
  have sClear := (f0Unhandled runtime core real lifted folded entry setting allowed noHandlers empty s reached).1
  have sUncaught : s.frame.caught = none := f0_uncaught setting allowed noHandlers uncaught empty reached
  have noHandler : site.state.hstack.val = [] := by
    have rows := site.handlers.1
    rw [sUncaught, sClear] at rows
    simp only [Option.map_none, Option.toList_none, List.append_nil, List.forall₂_nil_left_iff,
      List.reverse_eq_nil_iff] at rows
    exact rows
  have both := nif_loaded_placed setting agree site found opcode16 noArgs ref stopAt within noHandler sClear
    (nifStartSiteF0 runtime core real lifted folded s.frame t.frame ins m f args setting allowed tailBif site
      found op noArgs ref stop stopAt within noHandler) fetched loadedSrc (safe_not_stuck safe reached)
  exact ⟨fun _ _ _ => ⟨none, .nifLoaded fetched both.1⟩, both.2⟩

/-- **`nif_start` (179) at a placement, both branches proved** (NIFSTART-PLACED): unloaded
(`LiftNifStart.placed_unloaded`), loaded (`nifStartLoadedF0`), the site facts `nifStartSiteF0`. -/
theorem placed_nifStart_proved : PlacedOk LiftAdmit.specNifStart :=
  placed_nifStart nifStartLoadedF0 nifStartSiteF0

end BeamcProofs.Top.LiftNifLoaded
