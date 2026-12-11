/-
**G4 site totality, `bif` family (F-B).** The rows the lifter emits for a source `bif` / `gc_bif`
instruction (`lift_bif`, `crates/beamc-core/src/ssa/lift.rs`) and where the linked program fetches
them. `ssa.lift.bif_instr dst m n args exc none` is `CallBif dst m n args exc`; its linked row is
* `exc = none`: `.reference (.control (.callImport m n operands (.keep slot)))` (`LocalStepSite.bifCall`);
* `exc = some e`, `e` a handler: `.caughtCall …` (`ContinuingSite.bifCaught`);
* `exc = some e`, `e` a fail-label trampoline: the `bifFailure` row (`LocalStepSite.bifFailure`).

Every lemma here takes the emission `bif_instr … none = ok instruction` as a premise: the row is
known to come from a source `bif` / `gc_bif` instruction, not inferred from its shape (C3's review of
#1255: an import call `call_ext` also emits `CallBif`).
-/
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok)

/-- The edge-free row of a non-arithmetic `bif`: the import call of the same builtin. -/
theorem bif_call_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {dst : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId}
    {instruction : ssa.SsaInstr}
    (emitted : ssa.lift.bif_instr dst m n args none none = ok instruction) :
    CoreToFullSsa.instr f base entry instruction link =
      some (.control (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry))
        (.keep (CoreToFullSsa.slot entry dst)))) ∧
      ssa.verify.instr_edge instruction = ok none := by
  simp only [ssa.lift.bif_instr] at emitted
  obtain rfl := (Result.ok_injective emitted).symm
  exact ⟨rfl, rfl⟩

/-- **Fetch of an edge-free `bif` row.** The `CallBif` the lifter emitted with no edge is fetched as
the import call of the same builtin at its real position in the linked program. -/
theorem LinkedLift.bif_call_site {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {external : Exports} {target : LiftSsaExt.Program}
    (projected : LiftSsaExt.program core external = some target)
    (fits : lifted.emitted.blocks.val.length < ssa.verify.NONE.val)
    {i offset : Nat} {original : ssa.SsaBlock} {instruction : ssa.SsaInstr}
    {dst : ssa.ValId} {m n : U32} {args : alloc.vec.Vec ssa.ValId}
    (row : lifted.emitted.blocks.val[i]? = some original)
    (reached : LiftReachability.Reachable lifted.emitted.blocks i)
    (read : original.instrs.val[offset]? = some instruction)
    (emitted : ssa.lift.bif_instr dst m n args none none = ok instruction) :
    ∃ (pc : Nat) (entry : List ssa.ValId), target.fetch ⟨f.mod_atom.val, pc⟩ = some (.reference
      (.control (.callImport m.val n.val (args.val.map (CoreToFullSsa.operand entry))
        (.keep (CoreToFullSsa.slot entry dst))))) := by
  have noException : ssa.verify.instr_edge instruction = ok none :=
    (bif_call_projection f 0 [] (CoreToFullSsa.programLink core) emitted).2
  obtain ⟨dense, final, shift, atRow, _, atIndex⟩ :=
    LiftCfgSim.compacted_instruction fits lifted.compaction row reached read noException
  obtain ⟨base, entry, _, _, _, _, atBody⟩ := LiftSsaExt.linked_row projected lifted.installed atRow
  obtain ⟨actual, translated, placed⟩ := atBody (offset + shift) instruction atIndex
  rw [LiftSsaExt.Program.lower_reference (target := target)
    (bif_call_projection f base entry.params.val (CoreToFullSsa.programLink core) emitted).1
    noException] at translated
  exact ⟨_, entry.params.val, (Option.some.inj translated).symm ▸ placed⟩

/-- Block compaction renames the edge of a `CallBif` through the dense-index table and keeps the
rest of the row. -/
theorem set_instr_edge_callBif {ids : Slice U32} {dst : ssa.ValId} {m n : U32}
    {args : alloc.vec.Vec ssa.ValId} {e : ssa.BlockId} {after : ssa.SsaInstr}
    (run : ssa.verify.set_instr_edge (.CallBif dst m n args (some e)) ids = ok after) :
    ∃ new, after = .CallBif dst m n args (some new) ∧ ids.val[e.val]? = some new := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at run
  obtain ⟨new, read, result⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := sidx_ok _ _ _ read
  exact ⟨_, (Result.ok_injective result).symm,
    by simpa only [cast_usize] using List.getElem?_eq_getElem inside⟩

/-- **The two evaluations of a fail-label `bif` row** (the premises of F-A's `fallibleValues` /
`fallibleJump`, #1268). The source evaluates `op`, which behaves as `.callBif m f` (`asBif`; `rfl` for
the bif family, `arith_bif_agree` for an `erlang:+ - *` with an edge); the `bifFailure` row evaluates
`.callBif m f`. Both call `Runtime.callBif` on the uncharged process of their side, so they give the
same outcome with the same event, and processes equal up to reductions. -/
theorem bif_prim_evals {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    {program : LiftSsaExt.Program} {s t : State World} {op : Prim} {m f : Nat} {args : List FullVal}
    {outcome : BifOutcome} {world : World}
    (agreement : StatesAgree core program s t) (sameModule : s.currentModule = t.currentModule)
    (asBif : Prim.eval runtime s.currentModule s.process op args =
      Prim.eval runtime s.currentModule s.process (.callBif m f) args)
    (invoked : runtime.invokeBif s.process.world (BifRequest.at runtime.atoms s.currentModule m f args) =
      (outcome, world)) :
    let event := (BifRequest.at runtime.atoms s.currentModule m f args).event outcome
    let sourceProcess : Process World := { s.process with world }
    let targetProcess : Process World := { t.process with world }
    (match outcome with
      | .returned value =>
        op.eval runtime s.currentModule s.process args = .values [value] sourceProcess [event] ∧
          Prim.eval runtime t.currentModule t.process (.callBif m f) args =
            .values [value] targetProcess [event]
      | .raised exc =>
        op.eval runtime s.currentModule s.process args = .failed exc sourceProcess [event] ∧
          Prim.eval runtime t.currentModule t.process (.callBif m f) args =
            .failed exc targetProcess [event]) ∧
    { sourceProcess with reds := 0 } = { targetProcess with reds := 0 } := by
  intro event sourceProcess targetProcess
  have worldEq : t.process.world = s.process.world := (congrArg Process.world agreement.process).symm
  have sourceCall : runtime.callBif s.process s.currentModule m f args =
      (outcome, sourceProcess, event) := by
    change (let (result, next) := runtime.invokeBif s.process.world
              (BifRequest.at runtime.atoms s.currentModule m f args)
            (result, { s.process with world := next },
              (BifRequest.at runtime.atoms s.currentModule m f args).event result)) = _
    rw [invoked]
  have targetCall : runtime.callBif t.process t.currentModule m f args =
      (outcome, targetProcess, event) := by
    change (let (result, next) := runtime.invokeBif t.process.world
              (BifRequest.at runtime.atoms t.currentModule m f args)
            (result, { t.process with world := next },
              (BifRequest.at runtime.atoms t.currentModule m f args).event result)) = _
    rw [worldEq, ← sameModule, invoked]
  refine ⟨?_, congrArg (fun (p : Process World) => { p with world }) agreement.process⟩
  cases outcome with
  | returned value =>
    exact ⟨by rw [asBif]; simp only [Prim.eval, sourceCall], by simp only [Prim.eval, targetCall]⟩
  | raised exc =>
    exact ⟨by rw [asBif]; simp only [Prim.eval, sourceCall], by simp only [Prim.eval, targetCall]⟩

end BeamcProofs.Sim.BeamToSsa.LiftMixed
