import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports
import BeamcProofs.Top.LiftHopF0EntryAgree
import BeamcProofs.Top.LiftHopF0PrepareExports
import BeamcProofs.Top.LiftHopF0FuncInfoLabel
import BeamcProofs.Top.LiftHopF0Conformance
import BeamcProofs.Top.LiftHopF0SourceExport
import BeamcProofs.Frontend.DecodeSoundness

/-! **`EXPORT-ENTRY-F0` (Front C).** The linked export `(m, n, a) ↦ id` comes from an export row of
`lift_prepare`: an export `e` of module `k` whose label the module maps to `id`, registered from the
`func_info` before that label (`PrepareExports.prepared_export_rows`). The decoder's checks make that
`func_info` the one `e` names (labels are unique, the instruction after a `func_info` is a label,
`e` has its name and arity: `Frontend.validated_export_entry`), so `e`'s source key is `(n, a)` and
the source export resolves to `e`'s label PC (`projectSource_export`), the PC of the instruction
after the `func_info`. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- **Named input (C3, `READ-IMM-LINK`, `RealLift.atomMap_linked`).** A module-local atom resolves
through the source linkage to the id the lifter's atom map gives it. -/
def AtomMapLinkedF0 : Prop :=
  ∀ (core : BeamcCore.Opt.ssa.SsaProgram) (real : RealLift core) (mi : Nat) (m : beamc_core.beam.BeamModule)
    (mc : BeamcCore.Opt.ssa.program.ModCtx) (i : Nat) (g : U32),
    real.beam.modules.val[mi]? = some m → real.plan.ctx.mods.val[mi]? = some mc →
    mc.atom_map.val[i]? = some g → Frontend.atomId real.link m i = some g.val

/-- **Named input (E1, `Frontend.check_labels_label_of_unique`).** A module the label check accepts
defines each label once. -/
def LabelsUniqueF0 : Prop :=
  ∀ (m : beamc_core.beam.BeamModule) dv, beamc_core.beam.validate.check_labels m = ok (.Ok dv) →
    ∀ (i j : Usize) (l : U32), beamc_core.beam.validate.label_of m i = ok (some l) →
      beamc_core.beam.validate.label_of m j = ok (some l) → i = j

/-- A label `label_of` reads is the `Unsigned` operand of a `label` instruction. -/
theorem label_of_some {m : beamc_core.beam.BeamModule} {i : Usize} {l : U32}
    (h : beamc_core.beam.validate.label_of m i = ok (some l)) :
    ∃ ins u, m.code.val[i.val]? = some ins ∧ ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∧
      ins.args.val[0]? = some (.Unsigned u) ∧ l = UScalar.cast .U32 u := by
  unfold beamc_core.beam.validate.label_of at h
  dsimp only at h
  split at h
  · rename_i lt
    obtain ⟨bi, hbi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨biIn, biEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbi
    split at h
    · rename_i isLabel
      obtain ⟨e, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · cases Result.ok_injective h
      obtain ⟨ba, hba, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨baIn, baEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hba
      cases ba
      case Unsigned u =>
        simp only [lift, bind_ok] at h
        refine ⟨bi, u, by rw [biEq]; exact List.getElem?_eq_getElem biIn, isLabel,
          by rw [baEq]; exact List.getElem?_eq_getElem baIn, ?_⟩
        exact (Option.some.inj (Result.ok_injective h)).symm
      all_goals (dsimp only at h; cases Result.ok_injective h)
    · cases Result.ok_injective h
  · cases Result.ok_injective h

/-- A label instruction the reference tables find is one `label_of` reads. -/
theorem label_of_labelAt {m : beamc_core.beam.BeamModule} {k : Nat} {ins : beamc_core.beam.BeamInstr}
    {label : Nat} (insAt : m.code.val[k]? = some ins) (named : Frontend.labelAt ins = some label)
    (small : label < 2 ^ 32) :
    ∃ (i : Usize) (l : U32), i.val = k ∧ l.val = label ∧ beamc_core.beam.validate.label_of m i = ok (some l) := by
  have kIn : k < m.code.val.length := (List.getElem?_eq_some_iff.mp insAt).1
  obtain ⟨u, isOp, isArgs, rfl⟩ : ∃ u : U64, ins.opcode.val = 1 ∧ ins.args.val = [.Unsigned u] ∧ u.val = label := by
    unfold Frontend.labelAt at named
    split at named
    · rename_i u h1 h2
      exact ⟨u, h1, h2, Option.some.inj named⟩
    · cases named
  let i : Usize := UScalar.ofNatCore k (by have := m.code.property; scalar_tac)
  have iv : i.val = k := UScalar.ofNatCore_val_eq ..
  have op : ins.opcode = beamc_core.beam.opcodes.OP_LABEL := by
    apply UScalar.eq_of_val_eq
    rw [isOp]
    unfold beamc_core.beam.opcodes.OP_LABEL
    rfl
  refine ⟨i, UScalar.cast .U32 u, iv, ?_, ?_⟩
  · rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small
  · unfold beamc_core.beam.validate.label_of
    have lt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [iv, alloc.vec.Vec.len_val]; simpa [alloc.vec.Vec.length] using kIn
    have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamInstr) m.code i =
        ok ins := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, iv,
        insAt]
    have arg : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) ins.args
        0#usize = ok (.Unsigned u) := by
      simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, isArgs]
      rfl
    have hne : alloc.vec.Vec.is_empty ins.args = ok false := by
      simp [alloc.vec.Vec.is_empty, isArgs]
    simp only [lt, ↓reduceIte, idx, bind_ok, op, hne, Bool.false_eq_true, arg, lift]

private theorem mapM_source {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  have paired := List.mapM_eq_some_iff_forall₂.mp h
  clear h
  induction paired with
  | nil => cases mem
  | cons hxy _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, mx, fx⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ mx, fx⟩

/-- Distinct `u32` module atoms bound the number of projected modules. -/
theorem modules_fit {link : Frontend.Linkage} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {literals : Nat → List (Option FullVal)} {raw : LiftGuard.SourceProgram} {names : LiftSourceNames.ModuleNames}
    (projected : LiftSourceNames.projectModules link plan literals = some (raw, names)) :
    plan.prog.modules.val.length ≤ 2 ^ 32 := by
  unfold LiftSourceNames.projectModules at projected
  obtain ⟨rows, assembled, projected⟩ := Option.bind_eq_some_iff.mp projected
  split at projected
  · rename_i distinct
    have len : rows.length = plan.prog.modules.val.length := by
      simpa using (List.mapM_eq_some_iff_forall₂.mp assembled).length_eq.symm
    have small : ∀ row ∈ rows, row.1 < 2 ^ 32 := by
      intro row mem
      obtain ⟨i, _, run⟩ := mapM_source assembled mem
      unfold LiftSourceNames.preparedModule at run
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨_, _, mc, _, atom, _, run⟩ := run
      split at run
      · cases run
      rename_i same
      simp only [ne_eq, Decidable.not_not] at same
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨_, _, run⟩ := run
      split at run
      · obtain rfl := Option.some.inj run
        rw [same]; scalar_tac
      · cases run
    have within : rows.map Prod.fst ⊆ List.range (2 ^ 32) := fun x mem => by
      obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp mem
      exact List.mem_range.mpr (small row inRows)
    have := (distinct.subperm within).length_le
    simp at this
    omega
  · cases projected

/-- Distinct `u32` function IDs bound the number of functions. -/
private theorem functions_fit {program : BeamcCore.Opt.ssa.SsaProgram}
    (unique : (program.functions.val.map (fun f => f.id.val)).Nodup) : program.functions.val.length ≤ 2 ^ 32 := by
  have within : program.functions.val.map (fun f => f.id.val) ⊆ List.range (2 ^ 32) := by
    intro n member
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (by scalar_tac)
  simpa using (unique.subperm within).length_le

set_option maxHeartbeats 3000000 in
/-- **An export's function has the export's arity**, for any lifter output: the export rows keep
the arity in the key's low byte and register the function from its `func_info`, and
`validate_module` makes an export name a function entry of its arity. -/
theorem export_arity_of_lift (labels : LabelsUniqueF0) {beam : BeamcCore.Lift.beam.BeamProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} {plan : BeamcCore.Lift.ssa.program.LiftPlan}
    {mode : Std.U64} (lifts : BeamcCore.Lift.ssa.program.lift_program_mode beam mode = ok (.Ok core))
    (prepares : BeamcCore.Lift.ssa.program.lift_prepare beam = ok (.Ok plan))
    (decoded : ∀ m ∈ beam.modules.val, ∃ bytes d,
      beamc_core.beam.decode_module bytes = ok (.Ok d) ∧ m = stripReflection d)
    (few : beam.modules.val.length ≤ 2 ^ 32) (unique : (core.functions.val.map (·.id.val)).Nodup)
    {m n a : Nat} {id : BeamcCore.Opt.ssa.FuncId} {info : BeamcCore.Opt.ssa.program.FuncInfo}
    (hid : (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) core).exportId m n a = some id)
    (infoAt : plan.ctx.funcs.val[id.val]? = some info) : info.arity.val = a := by
  obtain ⟨plan', prepared, planProg, functionsRun, _, _, ⟨_, exportsRun, visibleRun⟩, _⟩ :=
    LiftProgram.lift_program_tables lifts
  have planEq : plan' = plan := by
    have h := prepared
    rw [prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  -- the linked export's production row, from an export `e` of module `k`
  obtain ⟨r, key, f, mcA, rowAt, fAt, mcAAt, mcAtom, fAtom, keyLow⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programLink_export_source_visible exportsRun visibleRun hid
  simp only [BeamcProofs.Ssa.deref_val] at rowAt fAt mcAAt
  rw [infoAt] at fAt
  obtain rfl : info = f := Option.some.inj fAt
  obtain ⟨shapedAll, rowsAll⟩ := PrepareExports.prepared_export_rows prepares
  obtain ⟨k, mB, mcB, mBAt, mcBAt, e, eMem, labelAt, idNe, low⟩ := rowsAll (key, id) (List.mem_of_getElem? rowAt)
  obtain ⟨mB', mB'At, sh⟩ := shapedAll k mcB mcBAt
  rw [mBAt] at mB'At
  obtain rfl : mB = mB' := Option.some.inj mB'At
  obtain ⟨j, info', fj, wrap, modEq, shape⟩ := sh e.label.val id labelAt idNe
  -- the row is `id`'s and the module is `k`
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have fit := functions_fit unique
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jEq : j = id.val := by rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  subst jEq
  rw [infoAt] at fj
  obtain rfl : info = info' := Option.some.inj fj
  have modFit := few
  rw [← planProg] at modFit
  have kIn := (List.getElem?_eq_some_iff.mp mBAt).1
  have kv : info.module.val = k := by rw [modEq, Nat.mod_eq_of_lt (by omega)]
  rw [kv, mcBAt] at mcAAt
  obtain rfl : mcB = mcA := Option.some.inj mcAAt
  -- the decoded module and its checks
  obtain ⟨bytes, d, decodedRun, rfl⟩ := decoded _ (List.mem_of_getElem? mBAt)
  have valid := Frontend.decode_module_validated decodedRun
  have uniq : ∀ (i j : Usize) (l : U32), beamc_core.beam.validate.label_of d i = ok (some l) →
      beamc_core.beam.validate.label_of d j = ok (some l) → i = j := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact labels d dv hl
  obtain ⟨ins, x, w, ins1, a0, lab, insAt, op, arg1, atomAt, arg2, arityEq, nextAt, arg0, labNum, labV⟩ := shape
  have insAt' : d.code.val[info.info_idx.val]? = some ins := insAt
  have nextAt' : d.code.val[info.info_idx.val + 1]? = some ins1 := nextAt
  -- the label after the `func_info`
  obtain ⟨i1, l1, i1v, lab1⟩ := Frontend.validated_func_info_label valid insAt' op
  obtain ⟨insL, u1, atL, opL, argL, l1Eq⟩ := label_of_some lab1
  rw [i1v, nextAt'] at atL
  obtain rfl : ins1 = insL := Option.some.inj atL
  rw [arg0] at argL
  obtain rfl : a0 = .Unsigned u1 := Option.some.inj argL
  have labEq : lab = l1 := by
    rw [l1Eq]
    simp only [BeamcCore.Lift.ssa.program.label_num] at labNum
    exact (Result.ok_injective labNum).symm
  -- the export's `func_info` is this one
  obtain ⟨i, ins', nn, j1, l2, at', _, argN, j1v, lab2, l2v, arityE, nameE⟩ :=
    Frontend.validated_export_entry valid uniq eMem
  have l2l1 : l2 = l1 := UScalar.eq_of_val_eq (by rw [l2v, ← labEq, labV])
  subst l2l1
  have j1i1 : j1 = i1 := uniq _ _ _ lab2 lab1
  subst j1i1
  have iIdx : i.val = info.info_idx.val := by omega
  rw [iIdx, insAt'] at at'
  obtain rfl : ins = ins' := Option.some.inj at'
  rw [arg2] at argN
  have wn : w = nn := by
    have := Option.some.inj argN
    injection this
  subst wn
  -- arity
  have aEq : a = e.arity.val := by
    rw [← keyLow, UScalar.cast_val_eq, low]
    exact Nat.mod_eq_of_lt e.arity.hBounds
  rw [arityEq, arityE, aEq]

set_option maxHeartbeats 3000000 in
/-- **`EXPORT-ENTRY-F0`**, from the atom-map and label-uniqueness inputs. -/
theorem exportEntryF0_of (atomMap : AtomMapLinkedF0) (labels : LabelsUniqueF0) : ExportEntryF0 := by
  intro core _ real m n a spc id info unique hid infoAt sourceExport
  -- the plan's tables
  obtain ⟨plan, prepared, planProg, functionsRun, _, _, ⟨_, exportsRun, visibleRun⟩, _⟩ := LiftProgram.lift_program_tables real.lifts
  have planEq : plan = real.plan := by
    have h := prepared
    rw [real.prepares] at h
    have e := Result.ok_injective h
    injection e with e
    exact e.symm
  subst planEq
  -- the linked export's production row, from an export `e` of module `k`
  obtain ⟨r, key, f, mcA, rowAt, fAt, mcAAt, mcAtom, fAtom, keyLow⟩ :=
    BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.programLink_export_source_visible exportsRun visibleRun hid
  simp only [BeamcProofs.Ssa.deref_val] at rowAt fAt mcAAt
  rw [infoAt] at fAt
  obtain rfl : info = f := Option.some.inj fAt
  obtain ⟨shapedAll, rowsAll⟩ := PrepareExports.prepared_export_rows real.prepares
  obtain ⟨k, mB, mcB, mBAt, mcBAt, e, eMem, labelAt, idNe, low⟩ := rowsAll (key, id) (List.mem_of_getElem? rowAt)
  obtain ⟨mB', mB'At, sh⟩ := shapedAll k mcB mcBAt
  rw [mBAt] at mB'At
  obtain rfl : mB = mB' := Option.some.inj mB'At
  obtain ⟨j, info', fj, wrap, modEq, shape⟩ := sh e.label.val id labelAt idNe
  -- the row is `id`'s and the module is `k`
  have lenEq := (LiftProgram.lift_program_functions_rows functionsRun).1
  have fit := functions_fit unique
  have jIn := (List.getElem?_eq_some_iff.mp fj).1
  have jEq : j = id.val := by rw [← wrap, Nat.mod_eq_of_lt (by omega)]
  subst jEq
  rw [infoAt] at fj
  obtain rfl : info = info' := Option.some.inj fj
  have modFit := modules_fit real.projects
  rw [planProg] at modFit
  have kIn := (List.getElem?_eq_some_iff.mp mBAt).1
  have kv : info.module.val = k := by rw [modEq, Nat.mod_eq_of_lt (by omega)]
  rw [kv, mcBAt] at mcAAt
  obtain rfl : mcB = mcA := Option.some.inj mcAAt
  -- the decoded module and its checks
  obtain ⟨bytes, d, decodedRun, rfl⟩ := real.decoded _ (List.mem_of_getElem? mBAt)
  have valid := Frontend.decode_module_validated decodedRun
  have uniq : ∀ (i j : Usize) (l : U32), beamc_core.beam.validate.label_of d i = ok (some l) →
      beamc_core.beam.validate.label_of d j = ok (some l) → i = j := by
    obtain ⟨_, hc⟩ := Frontend.validate_module_code valid
    obtain ⟨dv, hl, _⟩ := Frontend.check_code_instrs hc
    exact labels d dv hl
  obtain ⟨ins, x, w, ins1, a0, lab, insAt, op, arg1, atomAt, arg2, arityEq, nextAt, arg0, labNum, labV⟩ := shape
  have insAt' : d.code.val[info.info_idx.val]? = some ins := insAt
  have nextAt' : d.code.val[info.info_idx.val + 1]? = some ins1 := nextAt
  -- the label after the `func_info`
  obtain ⟨i1, l1, i1v, lab1⟩ := Frontend.validated_func_info_label valid insAt' op
  obtain ⟨insL, u1, atL, opL, argL, l1Eq⟩ := label_of_some lab1
  rw [i1v, nextAt'] at atL
  obtain rfl : ins1 = insL := Option.some.inj atL
  rw [arg0] at argL
  obtain rfl : a0 = .Unsigned u1 := Option.some.inj argL
  have labEq : lab = l1 := by
    rw [l1Eq]
    simp only [BeamcCore.Lift.ssa.program.label_num] at labNum
    exact (Result.ok_injective labNum).symm
  -- the export's `func_info` is this one
  obtain ⟨i, ins', nn, j1, l2, at', _, argN, j1v, lab2, l2v, arityE, nameE⟩ :=
    Frontend.validated_export_entry valid uniq eMem
  have l2l1 : l2 = l1 := UScalar.eq_of_val_eq (by rw [l2v, ← labEq, labV])
  subst l2l1
  have j1i1 : j1 = i1 := uniq _ _ _ lab2 lab1
  subst j1i1
  have iIdx : i.val = info.info_idx.val := by omega
  rw [iIdx, insAt'] at at'
  obtain rfl : ins = ins' := Option.some.inj at'
  rw [arg2] at argN
  have wn : w = nn := by
    have := Option.some.inj argN
    injection this
  subst wn
  -- arity
  have aEq : a = e.arity.val := by
    rw [← keyLow, UScalar.cast_val_eq, low]
    exact Nat.mod_eq_of_lt e.arity.hBounds
  have arity : info.arity.val = a := by rw [arityEq, arityE, aEq]
  -- name
  have named : Frontend.atomId real.link (stripReflection d) e.fun_atom.val = some n := by
    have linked := atomMap core real k _ mcB x.val info.fun_atom mBAt mcBAt atomAt
    rw [← fAtom]
    unfold Frontend.atomId at linked ⊢
    change d.atoms.val[e.fun_atom.val]?.bind _ = _
    change d.atoms.val[x.val]?.bind _ = _ at linked
    rw [← nameE x arg1]
    exact linked
  -- the source module, its context and its export table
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
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨src', srcProjected, prep⟩ := prep
  split at prep
  · rename_i nodup
    obtain ⟨-, rawExports, -, -⟩ := LiftSourceNames.project_module_at real.projects
      (by rw [planProg]; exact mBAt) mcBAt ha srcProjected nodup.1 nodup.2
    obtain ⟨ctx, ctxRun, ctxAtom⟩ : ∃ ctx : Frontend.Context, Frontend.moduleContext real.link
        (stripReflection d) (moduleLiterals real.link real.beam.modules.val k) = some ctx ∧
        ctx.modAtom = mcB.mod_atom.val := by
      unfold Frontend.moduleContext
      rw [ha]
      exact ⟨_, rfl, rfl⟩
    rw [RealLift.canonical, LiftSourceNames.canonical_exports, ← mcAtom, rawExports] at sourceExport
    split at sourceExport
    · split at sourceExport <;> cases sourceExport
    rw [← ctxAtom] at sourceExport
    have pcAt := projectSource_export srcProjected ctxRun sourceExport eMem named aEq.symm
    obtain ⟨index, insT, atT, labT, offT⟩ := Frontend.resolved_pc_is_label pcAt
    rw [moduleContext_module ctxRun] at atT
    obtain ⟨iT, lT, iTv, lTv, labTk⟩ := label_of_labelAt atT labT e.label.hBounds
    have labTd : beamc_core.beam.validate.label_of d iT = ok (some lT) := by
      rw [← labTk]; unfold beamc_core.beam.validate.label_of; rfl
    have lTl1 : lT = l2 := UScalar.eq_of_val_eq (by rw [lTv, l2v])
    subst lTl1
    have same : iT = j1 := uniq _ _ _ labTd lab1
    subst same
    have indexEq : index = info.info_idx.val + 1 := by omega
    subst indexEq
    have bound := Frontend.label_of_none_past lab1
    refine ⟨arity, stripReflection d, ctx, by rw [kv]; exact mBAt, by rw [kv]; exact ctxRun, ctxAtom.trans mcAtom, offT, ?_, _, nextAt', opL⟩
    change info.info_idx.val + 1 < d.code.val.length
    omega
  · cases prep

end BeamcProofs.Top.LiftHopGeneric
