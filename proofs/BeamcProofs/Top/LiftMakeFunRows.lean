import BeamcProofs.Top.LiftDirectTails
import BeamcProofs.Top.FunIndexTable
import BeamcProofs.Top.LiftFunTEntry
import BeamcProofs.Top.FunTablesDecoded
import BeamcProofs.Top.LiftAtomMap
import BeamcProofs.Sim.BeamToSsa.LiftNarrowRows

/-! # REFERENCE-MAKEFUN: every lifted `MakeFun` row is accepted under the plan's FunT index table

A `MakeFun` row of the lifter's output comes from a `make_fun3` of some module `k`
(`LiftF0Rows.lift_function_f0`, its `made` premise `CallsDirect`'s third conjunct): its callee is
the function the label of the FunT entry `fe = m.funs[i]` names (`local_callee`) and it captures one
value per element of the instruction's list operand, whose length is `fe.num_free`
(`TablesNarrow.makeFunFits`). `FunIndexTable.refInstr_makeFun_funIndexOf` then accepts the row
under `funIndexOf plan` given:

* the module's FunT labels and indices are distinct (`DecodeProj.funs_unique_of_decoded`);
* the label table names each function from one label at most (`labelInjective`: the function's plan
  row records the label after its `func_info`, `PrepareExports.prepared_export_rows`);
* the function `fe`'s label names is boxed, of module `k`'s atom, with `fe.arity` parameters
  (`LiftFunTEntry.funT_entry_function`, through `DecodeProj.funs_func_info_of_decoded`);
* no earlier module has `k`'s atom (`first`): the certified build's modules have distinct names
  (`DecodeProj.Untabled`, `first_untabled_module`), each module's atom is the global id of its name
  (`TablesNarrow.moduleAtom`, `NarrowFacts.prepared_mod_atoms`, `atomMap_linked_of`). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top.LiftFunIndex (funIndexOf)

open private local_callee_row from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

private theorem functions_fit'' {program : BeamcCore.Opt.ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) :
    program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

/-- The linkage whose names are the core's atom table. -/
private def coreLink (core : BeamcCore.Opt.ssa.SsaProgram) : Frontend.Linkage :=
  { names := core.atom_table.val, builtin := fun _ _ _ => false }

/-- **The certified build's modules have distinct atoms**: two modules with one atom have one name
(the atom is the global id of the module's atom 0, its name), and `first_untabled_module` refuses
two modules with one name. -/
theorem mod_atoms_distinct_of_tabled {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (untabled : ∀ i (hi : i < beam.modules.val.length), DecodeProj.Untabled beam.modules.val i hi)
    {i j : Nat} {m m' : beamc_core.beam.BeamModule} {mc mc' : BeamcCore.Opt.ssa.program.ModCtx}
    (atI : beam.modules.val[i]? = some m) (atJ : beam.modules.val[j]? = some m')
    (mcI : plan.ctx.mods.val[i]? = some mc) (mcJ : plan.ctx.mods.val[j]? = some mc')
    (same : mc.mod_atom.val = mc'.mod_atom.val) : i = j := by
  have hi := (List.getElem?_eq_some_iff.mp atI).1
  have hj := (List.getElem?_eq_some_iff.mp atJ).1
  have mEq : beam.modules.val[i] = m := (List.getElem?_eq_some_iff.mp atI).2
  have m'Eq : beam.modules.val[j] = m' := (List.getElem?_eq_some_iff.mp atJ).2
  -- each module's atom names its name
  have nameOf : ∀ {k : Nat} {mk : beamc_core.beam.BeamModule} {mck : BeamcCore.Opt.ssa.program.ModCtx}
      (hk : k < beam.modules.val.length), beam.modules.val[k]? = some mk → plan.ctx.mods.val[k]? = some mck →
      core.atom_table.val[mck.mod_atom.val]? = some mk.«name» := by
    intro k mk mck hk atK mcK
    have first := NarrowFacts.prepared_mod_atoms prepares mck (List.mem_of_getElem? mcK)
    have linked := atomMap_linked_of (link := coreLink core) lifts prepares rfl atK mcK first
    obtain ⟨text, textAt, nameAt⟩ := Frontend.atomId_resolves linked
    have tab := (untabled k hk).1
    have mkEq : beam.modules.val[k] = mk := (List.getElem?_eq_some_iff.mp atK).2
    rw [mkEq] at tab
    rw [tab.moduleAtom] at textAt
    obtain rfl := Option.some.inj textAt
    exact nameAt
  have ni := nameOf hi atI mcI
  have nj := nameOf hj atJ mcJ
  rw [same, nj] at ni
  have names : m'.«name» = m.«name» := Option.some.inj ni
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := (untabled i hi).2 j hj lt
    rw [mEq, m'Eq] at this
    exact this names
  · have := (untabled j hj).2 i hi gt
    rw [mEq, m'Eq] at this
    exact this names.symm

/-- `mod_atoms_distinct_of_tabled` in the certified build. -/
theorem mod_atoms_distinct {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {i j : Nat} {m m' : beamc_core.beam.BeamModule} {mc mc' : BeamcCore.Opt.ssa.program.ModCtx}
    (atI : beam.modules.val[i]? = some m) (atJ : beam.modules.val[j]? = some m')
    (mcI : plan.ctx.mods.val[i]? = some mc) (mcJ : plan.ctx.mods.val[j]? = some mc')
    (same : mc.mod_atom.val = mc'.mod_atom.val) : i = j := by
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
  exact mod_atoms_distinct_of_tabled lifts prepares (DecodeProj.first_untabled_module_ok ht tge) atI atJ mcI mcJ same

/-- **The label table names each function from one label at most**: the function's plan row
records the label after its `func_info` (`PrepareExports.Shaped`). -/
theorem label_func_injective {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    {k : Nat} {mc : BeamcCore.Opt.ssa.program.ModCtx} (mcK : plan.ctx.mods.val[k]? = some mc) :
    ∀ (l l' : Nat) (id : Std.U32), id ≠ BeamcCore.Lift.ssa.program.NONE →
      mc.label_func.val[l]? = some id → mc.label_func.val[l']? = some id → l = l' := by
  intro l l' id real at1 at2
  obtain ⟨shapedAll, -⟩ := PrepareExports.prepared_export_rows prepares
  obtain ⟨m, -, sh⟩ := shapedAll k mc mcK
  obtain ⟨j, info, fj, wrap, -, ins, x, w, ins1, a0, lab, -, -, -, -, -, -, nextAt, arg0, labNum, labV⟩ :=
    sh l id at1 real
  obtain ⟨j', info', fj', wrap', -, ins', x', w', ins1', a0', lab', -, -, -, -, -, -, nextAt', arg0', labNum',
    labV'⟩ := sh l' id at2 real
  obtain ⟨plan', prepared', -, functionsRun, -⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared'
    exact (Std.core.result.Result.Ok.inj (Result.ok_injective h))
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have fit := functions_fit'' (LiftFunctionCount.lift_program_ids_nodup lifts)
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jIn' := (List.getElem?_eq_some_iff.mp fj').1
  have jj : j = j' := by
    rw [Nat.mod_eq_of_lt (by omega)] at wrap
    rw [Nat.mod_eq_of_lt (by omega)] at wrap'
    omega
  subst jj
  rw [fj] at fj'
  obtain rfl := Option.some.inj fj'
  rw [nextAt] at nextAt'
  obtain rfl := Option.some.inj nextAt'
  rw [arg0] at arg0'
  obtain rfl := Option.some.inj arg0'
  rw [labNum] at labNum'
  obtain rfl := Result.ok_injective labNum'
  omega

/-- The made-condition of the reference translation: a `MakeFun` of `c` capturing `n` values is
accepted under the plan's FunT index table, in every function. -/
def MadeRef (core : BeamcCore.Opt.ssa.SsaProgram) (plan : BeamcCore.Lift.ssa.program.LiftPlan)
    (c : BeamcCore.Opt.ssa.FuncId) (n : Nat) : Prop :=
  ∀ (f : BeamcCore.Opt.ssa.SsaFunction) (d : BeamcCore.Opt.ssa.ValId) (free : alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
    free.val.length = n →
    CoreToFullSsa.RefInstr (CoreToFullSsa.programLink core (some (funIndexOf plan))) f (.MakeFun d c free)

set_option maxHeartbeats 1600000 in
/-- **Every `make_fun3` of a module the narrow check accepts meets `MadeRef`.** -/
theorem callsMade_of_narrow {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ()))
    {k : Nat} {m : beamc_core.beam.BeamModule} {mc : BeamcCore.Opt.ssa.program.ModCtx}
    (atModule : beam.modules.val[k]? = some m) (atMc : plan.ctx.mods.val[k]? = some mc)
    {input : BeamcCore.Lift.ssa.lift.LiftInput} (inputM : input.m = m) (inputMc : input.mc = mc) :
    LiftF0Rows.CallsDirect (fun _ _ => True) (MadeRef core plan) input := by
  refine ⟨by intros; trivial, by intros; trivial, ?_⟩
  intro ins mem op a0 i fe c st idx l at0 i0 feAt resolved at2
  intro f' d' free' len
  rw [inputM] at mem feAt
  obtain ⟨labelAt, real⟩ := local_callee_row resolved
  rw [inputMc] at labelAt
  have mMem := List.mem_of_getElem? atModule
  have hk := (List.getElem?_eq_some_iff.mp atModule).1
  obtain ⟨modules, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
  obtain ⟨_, _, t, ht, tge, -⟩ := Narrow.check_narrow_ok' narrow
  have tab : DecodeProj.TablesNarrow m := by
    have := (DecodeProj.first_untabled_module_ok ht tge k hk).1
    rwa [(List.getElem?_eq_some_iff.mp atModule).2] at this
  -- the instruction's shape
  obtain ⟨i', dst, l', argsEq, _⟩ :=
    (Narrow.narrow_instr_true ((modules m mMem).1 ins mem)).makeFun op
  rw [argsEq] at at0 at2
  simp only [List.getElem?_cons_zero, Option.some.injEq] at at0
  subst at0
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    beamc_core.beam.BeamArg.List.injEq] at at2
  subst at2
  simp only [BeamcCore.Lift.ssa.lift.uval] at i0
  obtain rfl : i' = i := Result.ok_injective i0
  obtain ⟨fe', fe'At, captured⟩ := tab.makeFunFits ins mem (by rw [op]; rfl) i' dst l' argsEq
  have castEq : (UScalar.cast .Usize i').val = i'.val := by
    have bound := (List.getElem?_eq_some_iff.mp fe'At).1
    have big : m.funs.val.length ≤ Usize.max := m.funs.property
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := Usize.max_def; scalar_tac)
  rw [castEq, fe'At] at feAt
  obtain rfl := Option.some.inj feAt
  have entry : fe' ∈ m.funs.val := List.mem_of_getElem? fe'At
  -- the decoded module
  obtain ⟨bytes, d, decodedRun, rfl⟩ := decoded _ mMem
  obtain ⟨indicesDistinct, labelsDistinct⟩ := DecodeProj.funs_unique_of_decoded decodedRun
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨dv, labelsChecked⟩ : ∃ dv, beamc_core.beam.validate.check_labels d = ok (.Ok dv) := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact ⟨dv, hl⟩
  have defsD := Frontend.check_labels_defs labelsChecked
  obtain ⟨fi, insF, w, i1, lab, insAt, fop, arg2, next, labelOf, lv, wv⟩ :=
    DecodeProj.funs_func_info_of_decoded decodedRun entry
  have labelOfStrip : beamc_core.beam.validate.label_of (stripReflection d) i1 = ok (some lab) := by
    rw [← labelOf]; rfl
  obtain ⟨callee, g, calleeAt, _, row, same, module, boxed, params⟩ :=
    LiftFunTEntry.funT_entry_function lifts prepares (LiftFunctionCount.lift_program_ids_nodup lifts)
      atModule atMc (by omega) defsD (ranges _ mMem).1 insAt fop arg2 next labelOfStrip
      (by rw [wv]; exact fe'.arity.hBounds)
  rw [lv, labelAt] at calleeAt
  obtain rfl := Option.some.inj calleeAt
  -- the module is the first with its atom
  obtain ⟨plan', prepared', planProg, -, -⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared'
    exact (Std.core.result.Result.Ok.inj (Result.ok_injective h))
  have atK : (plan.prog.modules.val.zip plan.ctx.mods.val)[k]? = some (stripReflection d, mc) := by
    rw [List.getElem?_zip_eq_some, planProg]
    exact ⟨atModule, atMc⟩
  have first : ∀ j < k, ∀ m' mc', (plan.prog.modules.val.zip plan.ctx.mods.val)[j]? = some (m', mc') →
      mc'.mod_atom.val ≠ mc.mod_atom.val := by
    intro j lt m' mc' atJ sameAtom
    rw [List.getElem?_zip_eq_some, planProg] at atJ
    have := mod_atoms_distinct lifts prepares narrow atJ.1 atModule atJ.2 atMc sameAtom
    omega
  exact FunIndexTable.refInstr_makeFun_funIndexOf atK first labelsDistinct indicesDistinct
    (label_func_injective lifts prepares atMc) entry labelAt real row same (congrArg UScalar.val module)
    boxed (by rw [params, wv]) (tab.funFree fe' entry) (by rw [len]; exact captured)

/-- **REFERENCE-MAKEFUN**: every lifted `MakeFun` row of a lift of decoded modules the narrow check
accepts is accepted under the plan's FunT index table. -/
theorem makeFunsLinked_of_lift {beam : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    MakeFunsLinked core (some (funIndexOf plan)) := by
  intro f member b bMember d id free inside
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; have := (List.getElem?_eq_some_iff.mp atI).1; scalar_tac)⟩
  obtain ⟨lits, _, run, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  obtain ⟨infoF, _, mcF, infoFAt, _, mcFAt, _, _, _⟩ := LiftFunction.lift_function_metadata run
  obtain ⟨modules, _, few, ranges⟩ := Narrow.check_narrow_ok narrow
  have rows := LiftF0Rows.lift_function_f0 (direct := fun _ _ => True) (made := MadeRef core plan)
    (LiftFuncRows.f0Function_of_ranges prepares
      (fun m mem ins insMem => Narrow.narrow_instr_true ((modules m mem).1 ins insMem))
      (fun m mem => (ranges m mem).1) few _)
    (fun info m mc atInfo atModule atMc => by
      rw [infoFAt] at atInfo
      obtain rfl := Option.some.inj atInfo
      rw [mcFAt] at atMc
      obtain rfl := Option.some.inj atMc
      exact callsMade_of_narrow lifts prepares decoded narrow atModule mcFAt rfl rfl) run
  have emit := (rows b bMember).1 _ inside
  simp only [LiftF0Compact.F0Emit] at emit
  exact emit f d free rfl

/-- Handler-tolerant **REFERENCE-MAKEFUN**: uses `LiftNarrowRows.lift_function_direct`, with no
`admitted_not_push` / `admitted_not_handler` / `f0Function_of_ranges` premise. -/
theorem makeFunsLinked_of_lift_narrow {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (narrow : BeamcCore.Lift.ssa.program.check_narrow beam core true = ok (.Ok ())) :
    MakeFunsLinked core (some (funIndexOf plan)) := by
  intro f member b bMember d id free inside
  obtain ⟨i, atI⟩ := List.getElem?_of_mem member
  obtain ⟨plan', prepared, _, lifted, _⟩ := LiftProgram.lift_program_tables lifts
  obtain rfl : plan = plan' := by
    have h := prepares.symm.trans prepared
    exact Std.core.result.Result.Ok.inj (Result.ok_injective h)
  obtain ⟨index, indexVal⟩ : ∃ index : Usize, index.val = i :=
    ⟨⟨BitVec.ofNat _ i⟩, by
      simp only [UScalar.val]; rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by have := core.functions.property; have := (List.getElem?_eq_some_iff.mp atI).1; scalar_tac)⟩
  obtain ⟨lits, _, run, _⟩ :=
    (LiftProgram.lift_program_functions_rows lifted).2 index f (by rw [indexVal]; exact atI)
  obtain ⟨infoF, _, mcF, infoFAt, _, mcFAt, _, _, _⟩ := LiftFunction.lift_function_metadata run
  obtain ⟨modules, _, _, _⟩ := Narrow.check_narrow_ok narrow
  have rows := LiftNarrowRows.lift_function_direct (direct := fun _ _ => True) (made := MadeRef core plan)
    (fun info m mc atInfo atModule atMc => by
      rw [infoFAt] at atInfo
      obtain rfl := Option.some.inj atInfo
      rw [mcFAt] at atMc
      obtain rfl := Option.some.inj atMc
      have cm := callsMade_of_narrow lifts prepares decoded narrow atModule mcFAt
        (input := ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, m, mcF, alloc.vec.Vec.deref lits⟩) rfl rfl
      refine ⟨cm.1, cm.2.1, fun ins insMem op => ⟨fun x at2 => ?_, cm.2.2 ins insMem op⟩⟩
      have mMem := List.mem_of_getElem? atModule
      obtain ⟨_, _, l, hshape, _⟩ :=
        (Narrow.narrow_instr_true ((modules m mMem).1 ins insMem)).makeFun op
      rw [hshape] at at2
      simp at at2
      exact ⟨l, at2.symm⟩)
    run
  have emit := (rows b bMember).1 _ inside
  simp only [LiftNarrowCall.DirectRow] at emit
  exact emit f d free rfl

end BeamcProofs.Top.LiftHopGeneric
