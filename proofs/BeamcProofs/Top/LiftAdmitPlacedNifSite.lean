import BeamcProofs.Top.LiftAdmitPlacedNif
import BeamcProofs.Top.LiftNifStartSite
import BeamcProofs.Top.LiftFunAtoms
import BeamcProofs.Top.LiftAtomSite
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Top.LiftHopF0FrameLayout

/-! **`NifStartSiteF0`, proved** (NIFSTART-ADMIT's site facts). At a placed `nif_start` (179):

* the reference lowering reads the instruction's own index (`offsets_findIdx`) and the nearest
  `func_info` before it, which is the placed function's (`F0Function.infoOnly`: no other `func_info`
  in its range; the `nif_start` lies past the header, whose rows are a label, line annotations and
  the `func_info`); that `func_info`'s name operand is the lifter's `fi.fun_atom` through the atom map
  (`LiftFunAtoms.prepared_fun_atoms`, `LiftAtomSite.placement_atoms`), its arity the lifter's
  `fi.arity` (`func_info_operands`) and at most 255 (`lowerNifStart`'s `arguments`);
* the lifter's `fi` at the placement is the prepared one (`LiftNifStartSite.placement_fi`);
* the query's values and rows fit `u32` (`lift_nif_start_grows` against `LinkedLift.fits` / `rows`). -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- The facts of a placed `nif_start`, in a program whose modules are cut into functions by their scan (`ranges`). -/
theorem nif_start_site {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : Frame}
    {ins : beam.BeamInstr} {m f : Nat} {args : List FullBeam.Src} (setting : Setting runtime core real lifted folded)
    (few : real.beam.modules.val.length ≤ 2 ^ 32 - 1)
    (ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m)
    (site : FramePlacement core s t) (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 179) (noArgs : ins.args.val = [])
    (ref : Frontend.lowerInstruction site.context s.point.pc ins = some [.nifStart m f args]) {stop : Usize}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (noHandler : site.state.hstack.val = []) :
    m = site.lifted.input.mc.mod_atom.val ∧ f = site.state.fi.fun_atom.val ∧
      args.length = site.state.fi.arity.val ∧ site.state.fi.arity.val < 256 ∧
      site.state.val_types.val.length + 4 < 2 ^ 32 ∧ site.state.blocks.val.length + 2 < 2 ^ 32 := by
  have opcode16 : ins.opcode = 179#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨index, info, a0, funArg, arity, hindex, hinfo, hargs, hfun, hm, small, hlen, -⟩ :=
    LiftNifStartSite.lowered_nif_start_at op noArgs ref
  obtain ⟨modEq, offEq, atomEq, _⟩ := placement_module_pieces setting site
  -- the prepared row of the placed function
  obtain ⟨plan, fi0, prep, mem, atM, atMc, readyFi⟩ := site.lifted.origin _ setting.prog
  have planEq : plan = real.plan := by
    have h : BeamcCore.Lift.ssa.program.lift_prepare real.beam = ok (.Ok plan) := prep
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  have fiEq : site.state.fi = fi0 := (LiftNifStartSite.placement_fi site).trans readyFi
  -- the row's scan: its start is a label, its `func_info` a marker
  obtain ⟨mi, m', rows, fr, hf, atM', moduleIs, scanned, startIs, infoIs, endIs, -, localName, operands⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftFuncRows.prepared_rows prep fi0 mem
  have miSmall : mi < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atM').1
  have sameIndex : fi0.module.val = mi := by rw [moduleIs]; exact Nat.mod_eq_of_lt (by omega)
  rw [sameIndex, atM'] at atM
  cases Option.some.inj atM
  have marker := BeamcProofs.Sim.BeamToSsa.LiftScan.scanned_function_marker scanned (List.getElem_mem hf)
  rw [← infoIs] at marker
  have startLabel := ((BeamcProofs.Sim.BeamToSsa.LiftScan.scan_functions_sound scanned).2 _
    (List.getElem_mem hf)).2
  rw [← startIs] at startLabel
  -- the range of the function
  obtain ⟨rows', scanned', ok'⟩ := ranges _ (List.mem_of_getElem? atM')
  have same : rows = rows' := by
    rw [scanned] at scanned'
    have := Result.ok_injective scanned'
    cases this; rfl
  subst same
  obtain ⟨before, after, -, -, inside⟩ := ok' fr hf
  rw [← startIs, ← infoIs] at before
  rw [← infoIs, ← endIs] at after
  rw [← startIs, ← infoIs, ← endIs] at inside
  -- the placement in the function's range, past its header
  obtain ⟨low, high⟩ := placement_in_range site stopAt within
  rw [readyFi] at low high
  have atIns : site.lifted.input.m.code.val[site.bytecode.val]? = some ins := found
  have notStart : fi0.start.val ≠ site.bytecode.val := by
    intro same
    simp only [BeamcProofs.Sim.BeamToSsa.LiftScan.opcodeAt, same, atIns, Option.map_some,
      Option.some.injEq] at startLabel
    rw [opcode16] at startLabel
    have h := congrArg (fun x : U16 => x.val) startLabel
    simp [beam.opcodes.OP_LABEL] at h
  have notInfo : fi0.info_idx.val ≠ site.bytecode.val := by
    intro same
    simp only [BeamcProofs.Sim.BeamToSsa.LiftScan.opcodeAt, same, atIns, Option.map_some,
      Option.some.injEq] at marker
    rw [opcode16] at marker
    have h := congrArg (fun x : U16 => x.val) marker
    simp [beam.opcodes.OP_FUNC_INFO] at h
  have afterInfo : fi0.info_idx.val < site.bytecode.val := by
    by_contra before
    have inHead : fi0.start.val < site.bytecode.val ∧ site.bytecode.val < fi0.info_idx.val := by omega
    obtain ⟨here, atHere⟩ := List.getElem?_eq_some_iff.mp atIns
    have line := (inside site.bytecode.val here (by omega) (by omega)).2.2 inHead.1 inHead.2
    rw [atHere, opcode16] at line
    simp only [LiftF0Rows.LineOp] at line
    rcases line with h | h | h <;>
    · have h' := congrArg (fun x : U16 => x.val) h
      simp [beam.opcodes.OP_LINE, beam.opcodes.OP_EXECUTABLE_LINE, beam.opcodes.OP_DEBUG_LINE] at h'
  -- the index the lowering reads is the placement's, and the nearest `func_info` the row's
  have indexEq : index = site.bytecode.val := by
    have found' := LiftNifStartSite.offsets_findIdx site.lifted.input.m
      (by rw [← offEq]; exact site.sourcePc)
    rw [offEq] at hindex
    exact Option.some.inj (hindex.symm.trans found')
  subst indexEq
  have infoIn : fi0.info_idx.val < site.lifted.input.m.code.val.length := by
    have := (List.getElem?_eq_some_iff.mp atIns).1
    omega
  obtain ⟨k, kEq⟩ : ∃ k, site.bytecode.val = fi0.info_idx.val + 1 + k :=
    ⟨site.bytecode.val - fi0.info_idx.val - 1, by omega⟩
  have nearest := LiftNifStartSite.find_reverse_take site.lifted.input.m.code.val
    (fun x => decide (x.opcode.val = 2)) (k := k) infoIn
    (by have := (List.getElem?_eq_some_iff.mp atIns).1; omega)
    (by
      simp only [BeamcProofs.Sim.BeamToSsa.LiftScan.opcodeAt, List.getElem?_eq_getElem infoIn,
        Option.map_some, Option.some.injEq] at marker
      simp [marker, beam.opcodes.OP_FUNC_INFO])
    (by
      intro j hj past below
      have notMarker := (inside j hj (by omega) (by omega)).1
      by_contra is2
      simp only [decide_eq_false_iff_not, not_not] at is2
      have := notMarker (UScalar.eq_of_val_eq (by simpa using is2))
      omega)
  rw [kEq, modEq] at hinfo
  have infoEq : info = _ := Option.some.inj (hinfo.symm.trans nearest)
  -- the operands: name through the atom map, arity from `func_info_operands`
  obtain ⟨k', m'', atK, modK, ins0, x, ins0At, arg1, mapped⟩ :=
    LiftFunAtoms.prepared_fun_atoms prep fi0 mem
  have kSmall : k' < real.beam.modules.val.length := (List.getElem?_eq_some_iff.mp atK).1
  have kEq' : fi0.module.val = k' := by rw [modK]; exact Nat.mod_eq_of_lt (by omega)
  have mEq'' : m'' = site.lifted.input.m := by
    rw [← kEq', sameIndex, atM'] at atK
    exact (Option.some.inj atK).symm
  subst mEq''
  have atomOf := mapped site.lifted.input.mc (by rw [← kEq']; exact atMc)
  rw [List.getElem?_eq_getElem infoIn] at ins0At
  have ins0Eq := Option.some.inj ins0At
  have argsOf : info.args.val[1]? = some (.Atom x) := by
    rw [infoEq, ins0Eq]; exact arg1
  rw [hargs] at argsOf
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    beam.BeamArg.Atom.injEq] at argsOf
  have linked := LiftAtomSite.placement_atoms setting site atomOf
  rw [← argsOf] at linked
  have fVal : f = fi0.fun_atom.val := Option.some.inj (hfun.symm.trans linked)
  obtain ⟨insA, w, insAAt, _, arg2, arEq⟩ := BeamcProofs.Top.PrepareExports.func_info_operands_ok operands
  rw [List.getElem?_eq_getElem infoIn] at insAAt
  have insAEq := Option.some.inj insAAt
  have arityOf : info.args.val[2]? = some (.Unsigned w) := by rw [infoEq, insAEq]; exact arg2
  rw [hargs] at arityOf
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    beam.BeamArg.Unsigned.injEq] at arityOf
  have arityVal : fi0.arity.val = arity.val := by
    rw [arEq, ← arityOf]
    simp only [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  -- the widths: four values and two rows past the placement fit the linked lift
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨run, _⟩ := LiftNifStart.dispatch_nif_start found opcode16 dispatch
  have inside : site.current.val < site.state.blocks.val.length :=
    (List.getElem?_eq_some_iff.mp site.prefixAt).1
  obtain ⟨grownValues, grownRows⟩ := LiftNifStartSite.lift_nif_start_grows run
    (by rw [fiEq, arityVal]; omega) noHandler site.active inside
  obtain ⟨types, _⟩ :=
    BeamcProofs.Top.LiftHopGeneric.dispatch_kept site.lifted site.emission site.active stopAt within dispatch
  have typesLen := types.length_le
  have fnTypes : site.fn.val_types.val.length < 2 ^ 32 := by
    rw [site.lifted.types]; exact site.lifted.fits.1
  have rowsLe := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  have rowsFit := site.lifted.rows
  rw [BeamcProofs.Ssa.none_val] at rowsFit
  simp [U32.max, U32.numBits] at rowsFit
  refine ⟨hm.trans atomEq, fVal.trans (by rw [fiEq]), ?_, ?_, by omega, by omega⟩
  · rw [hlen, fiEq, arityVal]
  · rw [fiEq, arityVal]; omega

theorem nifStartSiteF0 : NifStartSiteF0 := by
  intro World runtime core _inst real lifted folded s t ins m f args setting _ tailBif site found op
    noArgs ref stop stopAt within noHandler
  obtain ⟨_, _, few, ranges⟩ := Narrow.check_narrow_ok tailBif.narrow
  exact nif_start_site setting few (fun m member => (ranges m member).1) site found op noArgs ref stopAt within
    noHandler

end BeamcProofs.Top.LiftF0Sites
