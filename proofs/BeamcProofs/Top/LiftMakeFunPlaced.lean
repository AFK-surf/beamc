import BeamcProofs.Top.LiftMakeFunRows
import BeamcProofs.Top.LiftAdmitPlaced
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftLiteralSite
import BeamcProofs.Top.NarrowLiterals

/-! **The closure inputs of the `placed` field on the narrow build** (`PlacedInputs.immediates`,
`PlacedInputs.makeFuns`). `MAKE-FUN-LINK` at a placement: the lifted `MakeFun` of a placed
`make_fun3` translates under the run's FunT index table to the closure of its FunT entry
(`LiftMakeFunLink.makeFun_linked`, its premises from the narrow check as in
`LiftMakeFunRows.callsMade_of_narrow`); `READ-IMM-LINK`: the placement's atoms
(`LiftAtomSite.constAtoms`) and literals (`LiftLiteralSite.placement_literals`, record-free by the
narrow check's literal scan). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Spec (Runtime)
open BeamcProofs.Spec.FullMachine (Frame)
open BeamcProofs.Top.LiftFunIndex (funIndexOf)

open private local_callee_row from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

set_option maxHeartbeats 1600000 in
/-- **`MAKE-FUN-LINK` from the program's tables**: a `MakeFun` of the function the label of a FunT entry
`fe` of module `k` names, capturing `fe.num_free` values, translates under the plan's FunT index
table to the closure of `fe`'s index. -/
theorem makeFun_instr_of_tabled {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (untabled : ∀ i (hi : i < beam.modules.val.length), DecodeProj.Untabled beam.modules.val i hi)
    (few : beam.modules.val.length ≤ 2 ^ 32 - 1) (ranges : ∀ m ∈ beam.modules.val, LiftFuncRows.FunctionRanges m)
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    {fe : beamc_core.beam.FunEntry} (entry : fe ∈ m.funs.val)
    {callee : BeamcCore.Opt.ssa.FuncId} (labelAt : mc.label_func.val[fe.label.val]? = some callee)
    (real : callee ≠ BeamcCore.Lift.ssa.program.NONE)
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entryParams : List BeamcCore.Opt.ssa.ValId}
    {d : BeamcCore.Opt.ssa.ValId} {free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (captures : free.val.length = fe.num_free.val) :
    CoreToFullSsa.instr f base entryParams (.MakeFun d callee free)
        (CoreToFullSsa.programLink core (some (funIndexOf plan))) =
      some (.prim ⟨.makeFun (.local mc.mod_atom.val fe.index.val (fe.arity.val - fe.num_free.val)),
        free.val.map (CoreToFullSsa.operand entryParams), [CoreToFullSsa.slot entryParams d], none⟩) := by
  have mMem := List.mem_of_getElem? atModule
  have hk := (List.getElem?_eq_some_iff.mp atModule).1
  have tab : DecodeProj.TablesNarrow m := by
    have := (untabled k hk).1
    rwa [(List.getElem?_eq_some_iff.mp atModule).2] at this
  have freeFits := tab.funFree fe entry
  obtain ⟨bytes, dm, decodedRun, rfl⟩ := decoded _ mMem
  obtain ⟨indicesDistinct, labelsDistinct⟩ := DecodeProj.funs_unique_of_decoded decodedRun
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨dv, labelsChecked⟩ : ∃ dv, beamc_core.beam.validate.check_labels dm = ok (.Ok dv) := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact ⟨dv, hl⟩
  have defsD := Frontend.check_labels_defs labelsChecked
  obtain ⟨fi, insF, w, i1, lab, insAt, fop, arg2, next, labelOf, lv, wv⟩ :=
    DecodeProj.funs_func_info_of_decoded decodedRun entry
  have labelOfStrip : beamc_core.beam.validate.label_of (stripReflection dm) i1 = ok (some lab) := by
    rw [← labelOf]; rfl
  obtain ⟨callee', g, calleeAt, _, row, same, module, boxed, params⟩ :=
    LiftFunTEntry.funT_entry_function lifts prepares (LiftFunctionCount.lift_program_ids_nodup lifts)
      atModule atMc (by omega) defsD (ranges _ mMem) insAt fop arg2 next labelOfStrip
      (by rw [wv]; exact fe.arity.hBounds)
  rw [lv, labelAt] at calleeAt
  obtain rfl := Option.some.inj calleeAt
  obtain ⟨plan', prepared', planProg, -, -⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared'
    exact (Std.core.result.Result.Ok.inj (Result.ok_injective h))
  have atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (stripReflection dm, mc) := by
    rw [List.getElem?_zip_eq_some, planProg]
    exact ⟨atModule, atMc⟩
  have first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val := by
    intro j lt m' mc' atJ sameAtom
    rw [List.getElem?_zip_eq_some, planProg] at atJ
    have := mod_atoms_distinct_of_tabled lifts prepares untabled atJ.1 atModule atJ.2 atMc sameAtom
    omega
  exact LiftMakeFunLink.makeFun_linked atK first labelsDistinct indicesDistinct
    (label_func_injective lifts prepares atMc) entry labelAt real row same (congrArg UScalar.val module)
    boxed (by rw [params, wv]) freeFits captures

set_option maxHeartbeats 1600000 in
/-- **`MAKE-FUN-LINK` at a placement**, from the program's tables. -/
theorem makeFun_linked_at {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {s t : Frame} (setting : Setting runtime core real lifted folded)
    (untabled : ∀ i (hi : i < real.beam.modules.val.length), DecodeProj.Untabled real.beam.modules.val i hi)
    (few : real.beam.modules.val.length ≤ 2 ^ 32 - 1)
    (ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m)
    (site : LiftMixed.FramePlacement core s t) {ins : beamc_core.beam.BeamInstr} {i : Std.U64}
    {dst : beamc_core.beam.BeamArg} {items : alloc.vec.Vec beamc_core.beam.BeamArg} {fe : beamc_core.beam.FunEntry}
    {callee : BeamcCore.Opt.ssa.FuncId} {d : BeamcCore.Opt.ssa.ValId} {vs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (op : ins.opcode.val = 171)
    (argsEq : ins.args.val = [.Unsigned i, dst, .List items])
    (feList : site.lifted.input.m.funs.val[(UScalar.cast .Usize i).val]? = some fe)
    (calleeRun : BeamcCore.Lift.ssa.lift.FnLift.local_callee site.state site.lifted.input fe.label site.bytecode =
      ok (.Ok callee))
    (vsLen : vs.val.length = items.val.length) :
    CoreToFullSsa.instr site.fn site.base site.entry.params.val (.MakeFun d callee vs)
        (CoreToFullSsa.programLink core real.funTable) =
      some (.prim ⟨.makeFun (.local site.context.modAtom fe.index.val (fe.arity.val - fe.num_free.val)),
        vs.val.map (CoreToFullSsa.operand site.entry.params.val),
        [CoreToFullSsa.slot site.entry.params.val d], none⟩) := by
  obtain ⟨-, -, ctxAtom, -⟩ := placement_module_pieces setting site
  obtain ⟨plan', info, prep', _, atM, atMc, -⟩ := site.lifted.origin _ setting.prog
  have planEq : plan' = real.plan := by
    have h : BeamcCore.Lift.ssa.program.lift_prepare real.beam = ok (.Ok plan') := prep'
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  change real.beam.modules.val[info.module.val]? = some site.lifted.input.m at atM
  obtain ⟨labelAt, realC⟩ := local_callee_row calleeRun
  have entry : fe ∈ site.lifted.input.m.funs.val := List.mem_of_getElem? feList
  -- the captured values are the FunT entry's
  have hk := (List.getElem?_eq_some_iff.mp atM).1
  have tab : DecodeProj.TablesNarrow site.lifted.input.m := by
    have := (untabled _ hk).1
    rwa [(List.getElem?_eq_some_iff.mp atM).2] at this
  obtain ⟨fe', fe'At, captured⟩ := tab.makeFunFits ins (List.mem_of_getElem? found) op i dst items argsEq
  have castEq : (UScalar.cast .Usize i).val = i.val := by
    have bound := (List.getElem?_eq_some_iff.mp fe'At).1
    have big : site.lifted.input.m.funs.val.length ≤ Usize.max := site.lifted.input.m.funs.property
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := Usize.max_def; scalar_tac)
  rw [castEq, fe'At] at feList
  obtain rfl := Option.some.inj feList
  have lowered := makeFun_instr_of_tabled (f := site.fn) (base := site.base)
    (entryParams := site.entry.params.val) (d := d) (free := vs)
    real.lifts real.prepares real.decoded untabled few ranges atM atMc entry
    labelAt realC (by rw [vsLen, captured])
  rw [ctxAtom]
  exact lowered

/-- **`MAKE-FUN-LINK` at a placement** on the narrow build. -/
theorem makeFunLinkedF0 : LiftF0Sites.MakeFunLinkedF0 := by
  intro World runtime core _ real lifted folded s t setting _ tailBif site ins i dst items fe callee d vs
    found op argsEq feList calleeRun vsLen
  obtain ⟨⟨-, -, few, ranges⟩, _, t', ht, tge, -⟩ := Narrow.check_narrow_ok' tailBif.narrow
  exact makeFun_linked_at setting (DecodeProj.first_untabled_module_ok ht tge) few
    (fun m member => (ranges m member).1) site found op argsEq feList calleeRun vsLen

/-- **`READ-IMM-LINK` on the narrow build.** -/
theorem immediatesF0 : LiftF0Sites.ImmediatesF0 := by
  intro World runtime core _ real lifted folded s t setting tailBif site
  exact ⟨LiftAtomSite.constAtoms runtime core real lifted folded s.frame t.frame setting site,
    fun i id v mapped resolved => LiftLiteralSite.placement_literals setting site
      (fun m hm bytes hb term dec => NarrowLiterals.recordFreeLiterals_of_narrow tailBif.narrow m hm bytes hb term dec)
      mapped resolved⟩

end BeamcProofs.Top.LiftHopGeneric
