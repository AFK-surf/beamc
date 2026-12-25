import BeamcProofs.Sim.BeamToSsa.LiftLinkedSites

namespace BeamcProofs.Sim.BeamToSsa.LiftCatchLandings

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcCore.Lift.ssa.lift (FnLift)
open BeamcProofs.Opt.Extracted
open LiftMixed

variable {World : Type}

def catchValue (runtime : Runtime World) (exc : Exception) : FullVal :=
  (LiftSsaExt.landingValues runtime .catchHandler exc).headD .nil

private theorem catchValues (runtime : Runtime World) (exc : Exception) :
    LiftSsaExt.landingValues runtime .catchHandler exc = [catchValue runtime exc] := by
  rfl

private def afterHeader (body : ssa.SsaBlock) : Nat :=
  body.instrs.val.length - (LiftSsaExt.afterReductionHeader body.instrs.val).length

def resumedFrame (f : ssa.SsaFunction) (base : Nat) (pad : ssa.BlockId)
    (body : ssa.SsaBlock) (frame : Frame) (dst : Nat) (value : FullVal)
    (writes : List (Nat × FullVal)) : Frame :=
  ⟨⟨f.mod_atom.val, CoreToFullSsa.blockPc f base pad.val + afterHeader body⟩,
    writes.foldl (fun rs (slot, value) => rs.write slot value) (frame.regs.write dst value), frame.handlers, none⟩

/-- Link the emitted catch reader and trampoline at the function's physical
placement, then recover the successor from the production catch-end dispatch.
The site is the source frame before the unwind (`caughtFrame`). -/
theorem catch_landing {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {external : Exports} {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [BeamcProofs.Sim.BeamToSsa.LiftMixed.ProgOf core]
    {s t : State World} {f : ssa.SsaFunction} {base : Nat} {edge pad : ssa.BlockId}
    {row body entry : ssa.SsaBlock} {args dsts : alloc.vec.Vec ssa.ValId} {dst : ssa.ValId}
    {destination : FullSsa.Edge} {writes : List (Nat × FullVal)}
    {handler targetHandler : Handler} {exc : Exception} {slot : Nat}
    (projected : LiftSsaExt.program (funIndex := none) core external = some program)
    (member : f ∈ core.functions.val)
    (located : CoreToFullSsa.ModuleFunctionAt core f base)
    (rowAt : f.blocks.val[edge.val]? = some row)
    (bodyAt : f.blocks.val[pad.val]? = some body)
    (reader : LiftSsaExt.afterReductionHeader row.instrs.val =
      [.Prim dsts .CatchValue (alloc.vec.Vec.new ssa.ValId) none])
    (oneResult : dsts.val = [dst])
    (jump : row.term = .Jump pad args)
    (entryAt : f.blocks.val.head? = some entry)
    (edgeAt : CoreToFullSsa.edge f base entry.params.val pad args.val = some destination)
    (trampoline : t.frame.point = ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base edge.val⟩)
    (sourceCaught : s.frame.caught = some (handler, exc))
    (targetCaught : t.frame.caught = some (targetHandler, exc))
    (sameKind : handler.kind = targetHandler.kind)
    (slotEq : handler.slot = slot) (kind : handler.kind = .catchHandler)
    (sourceAt : source.fetch s.frame.point = some (.reference (.catchEnd slot)))
    (arguments : destination.arguments.mapM (fun (slot, operand) =>
      (operand.read (t.frame.regs.write (CoreToFullSsa.slot entry.params.val dst)
        (catchValue runtime exc))).map (slot, ·)) = some writes)
    (site : FramePlacement core
      { caughtFrame s.frame handler with regs := s.frame.regs.write 0 (catchValue runtime exc) }
      (resumedFrame f base pad body t.frame (CoreToFullSsa.slot entry.params.val dst)
        (catchValue runtime exc) writes))
    {ins : beam.BeamInstr} {after : FnLift} {skip stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = 63#u16)
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ContinuingSite runtime source program core s t := by
  obtain ⟨linkedEntry, linkedEdge, linkedHead, lowered, _, atReader, header, bodyShape, atBody⟩ :=
    linked_catch_landing_at projected member located rowAt bodyAt reader jump
  have sameEntry : linkedEntry = entry := Option.some.inj (linkedHead.symm.trans entryAt)
  subst linkedEntry
  have sameEdge : linkedEdge = destination := Option.some.inj (lowered.symm.trans edgeAt)
  subst linkedEdge
  obtain ⟨landing, path, fetched, jumped, sameRegs, sameModule⟩ := atReader t.frame trampoline
  rw [oneResult, List.map_singleton] at fetched
  obtain ⟨count, trace⟩ := path
  have sameHandlers := trace.frame_fields.1
  have targetModule : landing.point.modAtom = f.mod_atom.val :=
    sameModule.trans (congrArg Point.modAtom trampoline)
  have headerWidth : header.length = afterHeader body := by
    have width := congrArg List.length bodyShape
    rw [List.length_append] at width
    unfold afterHeader
    omega
  refine .catchLanding
    (resumed := resumedFrame f base pad body t.frame (CoreToFullSsa.slot entry.params.val dst)
      (catchValue runtime exc) writes)
    (writes := writes)
    ⟨count, trace⟩ sourceCaught targetCaught sameKind slotEq kind sourceAt fetched jumped ?_ ?_ ?_
  · intro value valueAt
    have sameValue := (List.cons.inj (valueAt.symm.trans (catchValues runtime exc))).1
    subst value
    rwa [sameRegs]
  · intro value valueAt
    have sameValue := (List.cons.inj (valueAt.symm.trans (catchValues runtime exc))).1
    subst value
    have reaches := atBody
      { landing with
        point := { landing.point with pc := destination.target }
        regs := writes.foldl (fun rs (slot, value) => rs.write slot value)
          (landing.regs.write (CoreToFullSsa.slot entry.params.val dst) (catchValue runtime exc))
        caught := none } (by simp [targetModule])
    simpa only [resumedFrame, headerWidth, sameRegs, sameHandlers] using reaches
  · intro value valueAt
    have sameValue := (List.cons.inj (valueAt.symm.trans (catchValues runtime exc))).1
    subst value
    exact production_catch_end_site site bytecode opcode dispatch stopAt within nextPc

end BeamcProofs.Sim.BeamToSsa.LiftCatchLandings
