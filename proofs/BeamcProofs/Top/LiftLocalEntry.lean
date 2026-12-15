import BeamcProofs.Top.LiftFunTEntry
import BeamcProofs.Top.LiftMakeFunLink
import BeamcProofs.Top.LiftHopF0ExportEntry

/-! # The FunT entry of a lifted function (`CALLEE-ENTRY-INDIRECT`, local-closure branch)

The target's closure table, keyed by the FunT index table `funIndexOf plan` (`FUNINDEX-TOP`), has
an entry `(m, index)` for a function `id` only where `funIndexOf plan m id = (index, n)`
(`CoreToFullSsa.funs_some`): a FunT entry `fe` of the first module with atom `m` whose label the
module's `label_func` maps to `id`. That label is the entry label of a `func_info` of `fe`'s arity
(`DecodeProj.funs_func_info_of_decoded`, the named input `FunTDecodedF0`), so `id` is the lifted
function of that `func_info` (`LiftFunTEntry.funT_entry_function`) and its plan row is registered
from it (`PrepareExports.Shaped`): the row's arity is `fe.arity`, and the source PC of `fe`'s label
is the PC of the instruction after the row's `func_info` (`funEntry_info`, the facts
`calleeEntry_of_label` takes). -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftFunIndex (funIndexOf)

/-- **Named input (G4-bsmatch #1719, `DecodeProj.funs_func_info_of_decoded`).** Every FunT entry
of a decoded module names the entry label of a `func_info` of its arity, and the validator keeps
that arity at most 255 (`EntryTable`). -/
def FunTDecodedF0 : Prop :=
  ∀ (bytes : Slice U8) (m : beamc_core.beam.BeamModule),
    beamc_core.beam.decode_module bytes = ok (.Ok m) →
    ∀ fe ∈ m.funs.val, ∃ (i : Usize) (ins : beamc_core.beam.BeamInstr) (n : Std.U64) (i1 : Usize)
      (l : Std.U32),
      m.code.val[i.val]? = some ins ∧ ins.opcode = beamc_core.beam.opcodes.OP_FUNC_INFO ∧
      ins.args.val[2]? = some (.Unsigned n) ∧ i1.val = i.val + 1 ∧
      beamc_core.beam.validate.label_of m i1 = ok (some l) ∧ l.val = fe.label.val ∧
      n.val = fe.arity.val ∧ n.val ≤ 255

private theorem functions_fit' {program : BeamcCore.Opt.ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) :
    program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

private theorem zip_mem_at {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (mem : (a, b) ∈ xs.zip ys) : ∃ k, xs[k]? = some a ∧ ys[k]? = some b := by
  obtain ⟨k, hk, at'⟩ := List.getElem_of_mem mem
  refine ⟨k, ?_, ?_⟩
  · have := List.getElem?_eq_some_iff.mpr ⟨hk, at'⟩
    rw [List.getElem?_zip_eq_some] at this
    exact this.1
  · have := List.getElem?_eq_some_iff.mpr ⟨hk, at'⟩
    rw [List.getElem?_zip_eq_some] at this
    exact this.2

set_option maxHeartbeats 3000000 in
/-- **The FunT entry of a lifted function.** A function `id` that `funIndexOf` keys `(index, n)`
in module atom `m` has its plan row registered from the `func_info` whose label a FunT entry `fe`
of a module with atom `m` names: `fe` has that index and `n` captures, the row's arity is `fe`'s,
and the source PC of `fe`'s label is that of the instruction after the row's `func_info`, a
`label`. -/
theorem funEntry_info (labels : LabelsUniqueF0) (funsDecoded : FunTDecodedF0)
    {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core)
    (ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m)
    {m index n : Nat} {id : BeamcCore.Opt.ssa.FuncId} {info : BeamcCore.Opt.ssa.program.FuncInfo}
    (unique : (core.functions.val.map (·.id.val)).Nodup)
    (keyed : funIndexOf real.plan m id.val = some (index, n))
    (infoAt : real.plan.ctx.funcs.val[id.val]? = some info) :
    ∃ (mod : beamc_core.beam.BeamModule) (ctx : Frontend.Context) (fe : beamc_core.beam.FunEntry),
      real.beam.modules.val[info.module.val]? = some mod ∧
      Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val info.module.val) =
        some ctx ∧
      ctx.modAtom = m ∧ fe ∈ mod.funs.val ∧ fe.index.val = index ∧ fe.num_free.val = n ∧
      info.arity.val = fe.arity.val ∧ info.arity.val ≤ 255 ∧
      (∀ spc, ctx.pc fe.label.val = some spc → ctx.offsets[info.info_idx.val + 1]? = some spc) ∧
      info.info_idx.val + 1 < mod.code.val.length ∧
      ∃ ins : beamc_core.beam.BeamInstr, mod.code.val[info.info_idx.val + 1]? = some ins ∧
        ins.opcode = beamc_core.beam.opcodes.OP_LABEL := by
  -- the plan's tables
  obtain ⟨plan, prepared, planProg, functionsRun, _, _, _, _⟩ := LiftProgram.lift_program_tables real.lifts
  have planEq : plan = real.plan := by
    have h := prepared
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  -- the module and FunT entry `funIndexOf` finds
  simp only [funIndexOf, Option.bind_eq_bind] at keyed
  generalize hitM : List.find? _ (plan.prog.modules.val.zip plan.ctx.mods.val) = rm at keyed
  cases rm with
  | none => simp at keyed
  | some pair =>
  obtain ⟨mB, mcB⟩ := pair
  simp only [Option.bind_some] at keyed
  generalize hitF : List.find? _ mB.funs.val = rf at keyed
  cases rf with
  | none => simp at keyed
  | some fe =>
  simp only [Option.bind_some, pure, Option.some.injEq, Prod.mk.injEq] at keyed
  obtain ⟨indexEq, freeEq⟩ := keyed
  have mcAtom : mcB.mod_atom.val = m := by
    have := List.find?_some hitM
    simpa using this
  obtain ⟨k, mBAt, mcBAt⟩ := zip_mem_at (List.mem_of_find?_eq_some hitM)
  have feMem : fe ∈ mB.funs.val := List.mem_of_find?_eq_some hitF
  have feNamed : (mcB.label_func.val[fe.label.val]?).map (·.val) = some id.val := by
    have := List.find?_some hitF
    simpa using this
  rw [planProg] at mBAt
  -- the decoded module and its checks
  obtain ⟨bytes, d, decodedRun, rfl⟩ := real.decoded _ (List.mem_of_getElem? mBAt)
  have valid := Frontend.decode_module_validated decodedRun
  obtain ⟨dv, labelsChecked, uniq⟩ : ∃ dv, beamc_core.beam.validate.check_labels d = ok (.Ok dv) ∧
      ∀ (i j : Usize) (l : U32), beamc_core.beam.validate.label_of d i = ok (some l) →
        beamc_core.beam.validate.label_of d j = ok (some l) → i = j := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact ⟨dv, hl, labels d dv hl⟩
  -- `fe`'s label is the entry label of a `func_info` of its arity
  obtain ⟨i, ins, w, i1, l, insAt, op, arg2, next, labelOf, lv, wv, wSmall⟩ := funsDecoded bytes d decodedRun fe feMem
  have labelsStrip : beamc_core.beam.validate.check_labels (stripReflection d) = ok (.Ok dv) := by
    rw [← labelsChecked]; rfl
  have labelOfStrip : beamc_core.beam.validate.label_of (stripReflection d) i1 = ok (some l) := by
    rw [← labelOf]; rfl
  have kIn := (List.getElem?_eq_some_iff.mp mBAt).1
  have modFit := modules_fit real.projects
  rw [planProg] at modFit
  -- the lifted function of that `func_info` is `id`
  obtain ⟨callee, g, calleeAt, calleeNe, -, -, -, -, -⟩ :=
    LiftFunTEntry.funT_entry_function real.lifts real.prepares unique mBAt
      mcBAt (by omega) labelsStrip
      (ranges _ (List.mem_of_getElem? mBAt)) insAt op arg2 next labelOfStrip (by rw [wv]; exact fe.arity.hBounds)
  have calleeId : callee.val = id.val := by
    rw [lv, calleeAt] at feNamed
    exact Option.some.inj feNamed
  -- `id`'s plan row is registered from the `func_info` before `fe`'s label
  obtain ⟨shapedAll, -⟩ := PrepareExports.prepared_export_rows real.prepares
  obtain ⟨mB', mB'At, sh⟩ := shapedAll k mcB mcBAt
  rw [planProg, mBAt] at mB'At
  obtain rfl := Option.some.inj mB'At
  obtain ⟨j, info', fj, wrap, modEq, shape⟩ := sh l.val callee calleeAt calleeNe
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have fit := functions_fit' unique
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jEq : j = id.val := by rw [← calleeId, ← wrap, Nat.mod_eq_of_lt (by omega)]
  subst jEq
  rw [infoAt] at fj
  obtain rfl : info = info' := Option.some.inj fj
  have kv : info.module.val = k := by rw [modEq, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨ins', x, w', ins1, a0, lab, insAt', op', -, -, arg2', arityEq, nextAt, arg0, labNum, labV⟩ := shape
  have insAtD : d.code.val[info.info_idx.val]? = some ins' := insAt'
  have nextAtD : d.code.val[info.info_idx.val + 1]? = some ins1 := nextAt
  -- the row's `func_info` is the one at `i`
  obtain ⟨i1', l1, i1v, lab1⟩ := Frontend.validated_func_info_label valid insAtD op'
  obtain ⟨insL, u1, atL, opL, argL, l1Eq⟩ := label_of_some lab1
  rw [i1v, nextAtD] at atL
  obtain rfl : ins1 = insL := Option.some.inj atL
  rw [arg0] at argL
  obtain rfl : a0 = .Unsigned u1 := Option.some.inj argL
  have labEq : lab = l1 := by
    rw [l1Eq]
    simp only [BeamcCore.Lift.ssa.program.label_num] at labNum
    exact (Result.ok_injective labNum).symm
  have l1l : l1 = l := UScalar.eq_of_val_eq (by rw [← labEq, labV])
  subst l1l
  have sameI : i1' = i1 := uniq _ _ _ lab1 labelOf
  subst sameI
  have iIdx : i.val = info.info_idx.val := by omega
  rw [iIdx, insAtD] at insAt
  obtain rfl : ins' = ins := Option.some.inj insAt
  rw [arg2'] at arg2
  have ww : w' = w := by
    have := Option.some.inj arg2
    injection this
  subst ww
  have arity : info.arity.val = fe.arity.val := by
    rw [arityEq, UScalar.cast_val_eq, ← wv]
    exact Nat.mod_eq_of_lt (by rw [wv]; exact fe.arity.hBounds)
  -- the source module and its context
  obtain ⟨⟨atom, src, entries⟩, prep⟩ := prepared_of_projects real.projects (by rw [planProg]; exact kIn)
  unfold LiftSourceNames.preparedModule at prep
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨m', hm, mc', hmc, atom', ha, prep⟩ := prep
  rw [planProg, mBAt] at hm
  obtain rfl := Option.some.inj hm
  rw [mcBAt] at hmc
  obtain rfl := Option.some.inj hmc
  split at prep
  · cases prep
  rename_i named0
  simp only [ne_eq, Decidable.not_not] at named0
  subst named0
  obtain ⟨ctx, ctxRun, ctxAtom⟩ : ∃ ctx : Frontend.Context, Frontend.moduleContext real.link
      (stripReflection d) (moduleLiterals real.link real.beam.modules.val k) = some ctx ∧
      ctx.modAtom = mcB.mod_atom.val := by
    unfold Frontend.moduleContext
    rw [ha]
    exact ⟨_, rfl, rfl⟩
  refine ⟨stripReflection d, ctx, fe, by rw [kv]; exact mBAt, by rw [kv]; exact ctxRun,
    ctxAtom.trans mcAtom, feMem, indexEq, freeEq, arity, by omega, ?_, ?_, _, nextAtD, opL⟩
  · intro spc pcAt
    obtain ⟨index', insT, atT, labT, offT⟩ := Frontend.resolved_pc_is_label pcAt
    rw [moduleContext_module ctxRun] at atT
    obtain ⟨iT, lT, iTv, lTv, labTk⟩ := label_of_labelAt atT labT fe.label.hBounds
    have labTd : beamc_core.beam.validate.label_of d iT = ok (some lT) := by
      rw [← labTk]; unfold beamc_core.beam.validate.label_of; rfl
    have lTl : lT = l := UScalar.eq_of_val_eq (by rw [lTv, lv])
    subst lTl
    have same : iT = i1' := uniq _ _ _ labTd labelOf
    subst same
    have indexEq' : index' = info.info_idx.val + 1 := by omega
    subst indexEq'
    exact offT
  · have bound := Frontend.label_of_none_past lab1
    change info.info_idx.val + 1 < d.code.val.length
    omega

private theorem nodup_map_inj {α : Type} {f : α → Nat} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, nodup, a, b, ha, hb, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    obtain ⟨fresh, rest⟩ := nodup
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (fresh ⟨b, hb', same.symm⟩).elim
    · exact (fresh ⟨a, ha', same⟩).elim
    · exact nodup_map_inj rest ha' hb' same

/-- **The local-closure branch of `CALLEE-ENTRY-INDIRECT`, at one FunT index.** The target's
closure table keyed by `funIndexOf` (`FUNINDEX-TOP`) resolves `(m, index)` to the entry `tpc` of a
function `g` (`CoreToFullSsa.funs_some`); `g`'s plan row comes from the `func_info` of the FunT
entry `fe` with that index (`funEntry_info`). The source resolves `(m, index)` in a module with atom
`m` to the PC of a FunT entry with that index (`sourceAt`, `projectSource_fun`), which is `fe`
(FunT indices are distinct, `TablesInBounds.funIdsUnique`), so both sides enter `g`'s entry label
with `arity + free` values, `g`'s parameter count (`calleeEntry_of_label`). -/
theorem calleeEntry_local (labels : LabelsUniqueF0) (funsDecoded : FunTDecodedF0) (unique : UniqueIds)
    {World : Type} {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    (ranges : ∀ m ∈ real.beam.modules.val, LiftFuncRows.FunctionRanges m)
    (tables : ∀ k mod, real.beam.modules.val[k]? = some mod → Frontend.TablesInBounds mod)
    {m index spc tpc arity free : Nat}
    (targetHit : (Opt.Extracted.CoreToFullSsa.programLink core (some (funIndexOf real.plan))).funs m index =
      some ⟨tpc, ⟨arity, free⟩⟩)
    (sourceAt : ∀ (k : Nat) (mod : beamc_core.beam.BeamModule) (ctx : Frontend.Context),
      real.beam.modules.val[k]? = some mod →
      Frontend.moduleContext real.link mod (moduleLiterals real.link real.beam.modules.val k) = some ctx →
      ctx.modAtom = m → ∃ fe ∈ mod.funs.val, fe.index.val = index ∧ ctx.pc fe.label.val = some spc ∧
        arity = fe.arity.val - fe.num_free.val ∧ free = fe.num_free.val)
    (args : List FullVal) (width : args.length = arity + free) :
    LiftMixed.CalleeEntry core lifted ⟨⟨m, spc⟩, fun i => args[i]?, [], none⟩
      ⟨⟨m, tpc⟩, fun i => args[i]?, [], none⟩ := by
  obtain ⟨g, n, pc, -, gMod, keyed, nLe, -, calleeAt, entryEq⟩ :=
    BeamcProofs.Opt.Extracted.CoreToFullSsa.funs_some targetHit
  have calleeAt' : (Opt.Extracted.CoreToFullSsa.programLink core).callee g.id = some (g, pc) := calleeAt
  simp only [LocalFunEntry.mk.injEq, FunSignature.mk.injEq] at entryEq
  obtain ⟨rfl, rfl, rfl⟩ := entryEq
  obtain ⟨gAt, -, -⟩ := programLink_callee_parts calleeAt'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, info, infoAt, -, -⟩ := LiftMixed.real_linked_lift setting gAt
  obtain ⟨mod, ctx, fe, modAt, ctxRun, ctxAtom, feMem, feIndex, feFree, infoArity, small, pcOf, -,
    labelOp⟩ := funEntry_info labels funsDecoded real ranges (unique core real) keyed infoAt
  obtain ⟨fe', fe'Mem, fe'Index, pcAt, arityEq, freeEq⟩ := sourceAt _ mod ctx modAt ctxRun ctxAtom
  have inBounds := tables _ mod modAt
  obtain rfl : fe' = fe :=
    nodup_map_inj inBounds.funIdsUnique fe'Mem feMem (by rw [fe'Index, feIndex])
  have fits := (inBounds.funs fe feMem).2.2
  exact calleeEntry_of_label setting codeFits unique calleeAt' gMod infoAt modAt ctxRun
    (ctxAtom.trans gMod.symm) (pcOf spc pcAt) labelOp rfl (by omega) args (by rw [width, infoArity]; omega)

end BeamcProofs.Top.LiftHopGeneric
