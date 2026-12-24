import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftReadPrefix

/-! # One operand, then an operand list

The map tests and updates read the map, then the list of keys or changes. `head_list_reads` runs both reads on
the target: at most one silent `move` for each operand, after which every returned value holds its operand's
source value. -/

namespace BeamcProofs.Top.LiftReadPrefix

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

open private mapM_some_length mapM_some_getElem from BeamcProofs.Top.LiftReadPrefix

variable {funIndex : Option CoreToFullSsa.FunIndexTable} {World : Type}

set_option maxHeartbeats 1000000

/-- The two reads only grow the lifter's state. -/
theorem head_list_mono {st mid final : FnLift} {input : LiftInput} {arg : beam.BeamArg}
    {args : Slice beam.BeamArg} {v : ssa.ValId} {vs : alloc.vec.Vec ssa.ValId} {index : Usize} {current : U32}
    (headRun : FnLift.read st input arg index = ok (.Ok v, mid))
    (listRun : FnLift.read_list mid input args index = ok (.Ok vs, final))
    (active : st.cur = some current) : Mono current st mid ∧ Mono current mid final := by
  have headMono := read_mono headRun active
  simp only [FnLift.read_list] at listRun
  exact ⟨headMono, read_list_loop_mono _ _ _ _ _ _ _ _ _ _ (headMono.fields.2.2.1.trans active) listRun⟩

/-- **An operand, then a list of operands** (`FnLift.read`, then `FnLift.read_list`), at a bytecode start. -/
theorem head_list_reads {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {s t : State World}
    (site : FramePlacement core s.frame t.frame)
    {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {arg : beam.BeamArg} {args : Slice beam.BeamArg} {v : ssa.ValId} {vs : alloc.vec.Vec ssa.ValId}
    {mid final : FnLift}
    (headRun : FnLift.read site.state site.lifted.input arg site.bytecode = ok (.Ok v, mid))
    (listRun : FnLift.read_list mid site.lifted.input args site.bytecode = ok (.Ok vs, final))
    {src : FullBeam.Src} {x : FullVal} (headDecoded : site.context.src arg = some src)
    (headValue : src.read s.frame.regs = some x) (headRange : ArgInRange site.state arg)
    {srcs : List FullBeam.Src} {xs : List FullVal} (decoded : args.val.mapM site.context.src = some srcs)
    (values : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs)
    (inRange : ∀ a ∈ args.val, ArgInRange site.state a)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {row : ssa.SsaBlock} (rowAt : final.blocks.val[site.current.val]? = some row)
    (later : row.instrs.val <+: site.original.instrs.val)
    (typesPrefix : final.val_types.val <+: site.fn.val_types.val)
    (litsKept : final.new_lits.val <+: site.lifted.emitted.new_lits.val) :
    ∃ ready, Prefix runtime program t ready [] ∧ ReadDone site final row ready ∧
      ((v :: vs.val).map (CoreToFullSsa.operand site.entry.params.val)).mapM
        (FullSsa.Operand.read ready.frame.regs) = some (x :: xs) ∧
      ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
        ready.frame.regs (CoreToFullSsa.slot site.entry.params.val id) =
          t.frame.regs (CoreToFullSsa.slot site.entry.params.val id) := by
  obtain ⟨headMono, listMono⟩ := head_list_mono headRun listRun site.active
  obtain ⟨midRow, midRowAt, _⟩ := headMono.row _ site.prefixAt
  obtain ⟨finalRow, finalRowAt, midGrows⟩ := listMono.row _ midRowAt
  have sameRow : finalRow = row := Option.some.inj (finalRowAt.symm.trans rowAt)
  rw [sameRow] at midGrows
  have valuesFit : site.state.val_types.val.length < 2 ^ 32 := by
    have width := (headMono.types.trans (listMono.types.trans typesPrefix)).length_le
    rw [site.lifted.types] at width
    have := site.lifted.fits.1
    omega
  obtain ⟨u, headPath, headDone, headRead, grows⟩ := read_step (runtime := runtime) site projected unique fits
    (ReadDone.start site) headRun headDecoded headValue headRange linked (listMono.lits.trans litsKept) midRowAt
    (midGrows.trans later) (types_kept_of_prefix (listMono.types.trans typesPrefix)) site.lifted.fits.2 valuesFit
  have srcWidth := mapM_some_length decoded
  have xsWidth := mapM_some_length values
  have sources : ∀ (i : Nat) (a : beam.BeamArg), args.val[i]? = some a →
      ∃ sv y, site.context.src a = some sv ∧ sv.read s.frame.regs = some y ∧ xs[i]? = some y := by
    intro i a argAt
    obtain ⟨sv, srcAt, decodedAt⟩ := mapM_some_getElem decoded argAt
    obtain ⟨y, yAt, readAt⟩ := mapM_some_getElem values srcAt
    exact ⟨sv, y, decodedAt, readAt, yAt⟩
  simp only [FnLift.read_list] at listRun
  obtain ⟨ready, listPath, done, listRead, kept⟩ := read_list_loop_prefix (runtime := runtime) site projected
    unique fits args sources (by omega) inRange linked rowAt later typesPrefix litsKept _ mid midRow u
    (alloc.vec.Vec.with_capacity ssa.ValId (Slice.len args)) 0#usize rfl (by simp) headDone
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) listRun
  refine ⟨ready, headPath.append listPath, done, ?_, fun id small => ?_⟩
  · have held : (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x :=
      (kept v grows.named).trans headRead
    rw [List.map_cons, List.mapM_cons, held, listRead]
    rfl
  · exact (kept id (Nat.lt_of_lt_of_le small headMono.types.length_le)).trans (grows.kept id small)

end BeamcProofs.Top.LiftReadPrefix
