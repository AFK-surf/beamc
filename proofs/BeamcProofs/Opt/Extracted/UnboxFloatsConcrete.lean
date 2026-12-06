/-
  Front A-21: Concrete Zero-Callback Bridge for `opt.unbox.unbox_floats` on `CoreToFullSsa.program`

  Constructively proves full-trace refinement (`Refines` + `InfiniteTraceRefinesAt` +
  `PreemptionCertificate`) directly from:
  - `opt.unbox.unbox_floats p fi facts = ok (count, q, next)`
  - `CoreToFullSsa.program p external = some source`
  - `CoreToFullSsa.program q external = some target`
  - purely static `UnboxFloatsProgramWf p fi`
  with ZERO manual `links` callback, ZERO manual `StageProgress`/`PairedStepProgress` callback,
  ZERO manual `PreemptionCertificate`, and ZERO `*Cbv` imports.
-/
import BeamcProofs.Opt.Extracted.UnboxRefinement
import BeamcProofs.Opt.Extracted.UnboxCertain
import BeamcProofs.Opt.Extracted.BsmProgramInstantiation
import BeamcProofs.Opt.Extracted.BsmAvailabilityChain
import BeamcProofs.Opt.FullPassSound.Dce.IncomingEdges
import BeamcProofs.Opt.FullPassSound.Dce.DefinitionSites
import BeamcProofs.Opt.FullPassSound.ExtractedPassFullTrace
import BeamcProofs.Opt.Interf.Base

namespace BeamcProofs.Opt.Extracted.Unbox

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok)
open ProgramSimulation ForwardRewrite LiftCfgSimulation
open InstDceFull (readArguments writeArguments)
open FullPassSound.Dce (IncomingEdges IncomingOrigin incomingAt production_incoming_edges
  referenceArms lists_reference_arm listed_reference_arm noSwitch
  production_definitions production_definition_origin production_destinations)
open FullPassSound.Gvn (verifierBlockDefinitions verifierDestinations)
open BeamcCore.Opt.InterfProofs (bmem contains_eq new_spec insert_spec clear_spec)

/-! ### 1. Purely static program well-formedness for `unbox_floats` -/

/-- Pure-Lean list of all operand `ValId`s read by an `SsaInstr` in `CoreToFullSsa.instr`. -/
def allInstrOperands : ssa.SsaInstr → List ssa.ValId
  | .BoxI64 _ src | .UnboxI64 _ src _ | .TupleGet _ src _ | .ConsHead _ src | .ConsTail _ src => [src]
  | .Add _ l r _ | .Sub _ l r _ | .Mul _ l r _ | .IntDiv _ l r _ | .IntRem _ l r _
  | .CmpEq _ l r | .CmpLt _ l r | .Send _ l r _ => [l, r]
  | .Prim _ _ args _ | .CallDirect _ _ args _ | .CallBif _ _ _ args _ | .MakeFun _ _ args
  | .MakeTuple _ args _ => args.val
  | .CallFun _ fn args _ => fn :: args.val
  | .CallApply _ m f args _ => m :: f :: args.val
  | _ => []

/-- Pure-Lean list of all operand `ValId`s read by an `SsaTerm` in `CoreToFullSsa.term`. -/
def allTermOperands : ssa.SsaTerm → List ssa.ValId
  | .Return vals | .Jump _ vals | .TailCallDirect _ vals | .TailCallBif _ _ vals => vals.val
  | .Branch c _ ys _ ns => c :: ys.val ++ ns.val
  | .TailCallFun fn vals => fn :: vals.val
  | .TailCallApply m f vals => m :: f :: vals.val
  | _ => []

/-- `v` is defined in `f` by a single-destination, single-argument `.FloatBox` instruction
`.Prim [v] .FloatBox [raw] none`. -/
def IsFloatBoxDef (f : ssa.SsaFunction) (v raw : ssa.ValId) : Prop :=
  ∃ (bv pv : Nat) (blkv : ssa.SsaBlock) (dsts args : Specret.Values),
    f.blocks.val[bv]? = some blkv ∧
    blkv.instrs.val[pv]? = some (.Prim dsts .FloatBox args none) ∧
    dsts.val = [v] ∧ args.val = [raw]

/-- Purely static SSA dominance/availability certificate for `FKind.Box raw` (`ShadowSource.reuse`)
in `f`. Constructible directly from `ssa.verify.verify_code f = ok 0#u8` (via
`BoxReuseDom.ofVerifyCode`) or trivially when `f` has no `.FloatBox` instructions
(`BoxReuseDom.ofNoFloatBox`). -/
structure BoxReuseDom (f : ssa.SsaFunction) : Type where
  reach : Nat → Nat → Prop
  avail : Nat → Nat → ssa.ValId → Prop
  reach_entry : reach 0 0
  reach_step_instr : ∀ b pos blk ins,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    reach b pos → reach b (pos + 1)
  reach_step_jump : ∀ b blk dst dstBlk args,
    f.blocks.val[b]? = some blk → Bsm.TermJumpEdge blk.term dst args →
    f.blocks.val[dst.val]? = some dstBlk →
    reach b blk.instrs.val.length → reach dst.val 0
  reach_step_fail : ∀ b pos blk ins fb fbBlk,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    Bsm.InstrFailBlock ins fb → f.blocks.val[fb.val]? = some fbBlk →
    reach b pos → reach fb.val 0
  box_ne_raw : ∀ v raw, IsFloatBoxDef f v raw → v ≠ raw
  entry_no_box : ∀ v raw, IsFloatBoxDef f v raw → ¬ avail 0 0 v
  box_raw_not_param_at_avail : ∀ b blk v raw,
    f.blocks.val[b]? = some blk → reach b 0 →
    IsFloatBoxDef f v raw → avail b 0 v → raw ∉ blk.params.val
  step_instr : ∀ b pos blk ins v raw,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    reach b pos → IsFloatBoxDef f v raw → avail b (pos + 1) v →
    v ∈ verifierDestinations ins ∨ (avail b pos v ∧ raw ∉ verifierDestinations ins)
  step_jump : ∀ b blk dst dstBlk args v raw,
    f.blocks.val[b]? = some blk → Bsm.TermJumpEdge blk.term dst args →
    f.blocks.val[dst.val]? = some dstBlk →
    reach b blk.instrs.val.length → IsFloatBoxDef f v raw → avail dst.val 0 v →
    avail b blk.instrs.val.length v
  step_fail : ∀ b pos blk ins fb fbBlk v raw,
    f.blocks.val[b]? = some blk → blk.instrs.val[pos]? = some ins →
    Bsm.InstrFailBlock ins fb → f.blocks.val[fb.val]? = some fbBlk →
    reach b pos → IsFloatBoxDef f v raw → avail fb.val 0 v →
    avail b pos v
  term_arg_avail : ∀ b blk dst args v raw,
    f.blocks.val[b]? = some blk → Bsm.TermJumpEdge blk.term dst args →
    reach b blk.instrs.val.length → v ∈ args → IsFloatBoxDef f v raw →
    avail b blk.instrs.val.length v

/-- Trivial `BoxReuseDom` when `f` has no pre-existing `.FloatBox` instructions. -/
def BoxReuseDom.ofNoFloatBox {f : ssa.SsaFunction}
    (hno : ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val,
      match ins with | .Prim _ .FloatBox _ none => False | _ => True) :
    BoxReuseDom f where
  reach _ _ := True
  avail _ _ _ := False
  reach_entry := trivial
  reach_step_instr _ _ _ _ _ _ _ := trivial
  reach_step_jump _ _ _ _ _ _ _ _ _ := trivial
  reach_step_fail _ _ _ _ _ _ _ _ _ _ _ := trivial
  box_ne_raw v raw hbox := by
    obtain ⟨_, _, blk, _, _, hblk, hins, _, _⟩ := hbox
    exact False.elim (hno blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins))
  entry_no_box _ _ _ h := h
  box_raw_not_param_at_avail _ _ _ _ _ _ _ h := False.elim h
  step_instr _ _ _ _ _ _ _ _ _ _ h := False.elim h
  step_jump _ _ _ _ _ _ _ _ _ _ _ _ h := False.elim h
  step_fail _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := False.elim h
  term_arg_avail _ _ _ _ _ _ _ _ _ _ hbox := by
    obtain ⟨_, _, blk, _, _, hblk, hins, _, _⟩ := hbox
    exact False.elim (hno blk (List.mem_of_getElem? hblk) _ (List.mem_of_getElem? hins))

/-- Purely static well-formedness of `p` at function `fi` under `external` needed to lift
`opt.unbox.unbox_floats` on `CoreToFullSsa.program` with zero semantic callbacks. -/
structure UnboxFloatsProgramWf (p : ssa.SsaProgram) (fi : Usize) (external : Exports) : Prop where
  idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i
  entryParamLenEq : ∀ f eb, p.functions.val[fi.val]? = some f →
    f.blocks.val[0]? = some eb → f.param_types.val.length = eb.params.val.length
  exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink p).exportId m n a = some id →
    id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length
  externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ n a pc, external f.mod_atom.val n a ≠ .function pc
  blocksBound : ∀ f, p.functions.val[fi.val]? = some f → f.blocks.val.length < 2 ^ 32
  instrsBound : ∀ f, p.functions.val[fi.val]? = some f → ∀ b ∈ f.blocks.val, b.instrs.val.length < 2 ^ 32
  valTypesBound : ∀ f, p.functions.val[fi.val]? = some f → f.val_types.val.length < 2 ^ 31
  defsUnique : ∀ f, p.functions.val[fi.val]? = some f →
    (f.blocks.val.flatMap verifierBlockDefinitions).Nodup
  defsInBounds : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ val ∈ f.blocks.val.flatMap verifierBlockDefinitions, val.val < f.val_types.val.length
  usesInBounds : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val, ∀ u ∈ allInstrOperands ins, u.val < f.val_types.val.length) ∧
      (∀ u ∈ allTermOperands blk.term, u.val < f.val_types.val.length)
  /-- SSA dominance/availability certificate for reusing pre-existing `.FloatBox` raw operands
  (`FKind.Box raw` / `ShadowSource.reuse`), discharged directly from `ssa.verify.verify_code`
  (or trivially via `BoxReuseDom.ofNoFloatBox`). -/
  boxReuseDom : ∀ f, p.functions.val[fi.val]? = some f → Nonempty (BoxReuseDom f)

/-! ### 2. Structural properties of `Unbox.Rewrite` & `CoreToFullSsa.program_replaceFunction_info` -/

section Structural

theorem shadows_invariants {fi : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {before after : Specret.Functions} {facts updated : opt.facts.Facts} {seed table : Specret.Values}
    {n : Nat} {orig : ssa.SsaFunction}
    (horig : before.val[fi.val]? = some orig)
    (hnLe : n ≤ orig.val_types.val.length)
    (hvtBound : orig.val_types.val.length < 2 ^ 31)
    (hseedLen : seed.val.length = orig.val_types.val.length)
    (hsh : Shadows fi kinds cf before facts seed n after updated table) :
    ∃ grown : ssa.SsaFunction,
      after.val = before.val.set fi.val grown ∧
      after.val[fi.val]? = some grown ∧
      grown = { orig with val_types := grown.val_types } ∧
      orig.val_types.val.length ≤ grown.val_types.val.length ∧
      grown.val_types.val.length ≤ orig.val_types.val.length + n ∧
      grown.val_types.val.take orig.val_types.val.length = orig.val_types.val ∧
      table.val.length = orig.val_types.val.length ∧
      (∀ i < n, ∀ iU : Usize, iU.val = i →
        opt.util.BitSet.contains cf iU = ok true →
        ∀ raw, kinds.val[i]? = some (.Box raw) → table.val[i]? = some raw) ∧
      (∀ i < n, ∀ iU : Usize, iU.val = i →
        opt.util.BitSet.contains cf iU = ok true →
        (∀ raw, kinds.val[i]? ≠ some (.Box raw)) →
        ∃ raw, table.val[i]? = some raw ∧
          orig.val_types.val.length ≤ raw.val ∧
          raw.val < grown.val_types.val.length ∧
          grown.val_types.val[raw.val]? = some .F64) ∧
      (∀ i j, i < n → j < n → i ≠ j →
        ∀ iU jU : Usize, iU.val = i → jU.val = j →
        opt.util.BitSet.contains cf iU = ok true →
        opt.util.BitSet.contains cf jU = ok true →
        (∀ raw, kinds.val[i]? ≠ some (.Box raw)) →
        (∀ raw, kinds.val[j]? ≠ some (.Box raw)) →
        ∀ r1 r2, table.val[i]? = some r1 → table.val[j]? = some r2 → r1 ≠ r2) := by
  induction hsh with
  | initial =>
    have hlt : fi.val < before.val.length := (List.getElem?_eq_some_iff.mp horig).1
    refine ⟨orig, ?_, horig, rfl, Nat.le_refl _, by omega, by simp, hseedLen, ?_, ?_, ?_⟩
    · have h1 := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans horig)
      rw [← h1, List.set_getElem_self hlt]
    · intro i hi; omega
    · intro i hi; omega
    · intro i _ hi; omega
  | @advance idx curFs fCur nextFs curTbl fNext nextTbl hprev hentry ih =>
    obtain ⟨gCur, hcurEq, hcurAt, hgCurMeta, hgLen, hgMax, hgTake, htblLen, hbox, hraw, hinj⟩ :=
      ih (by omega)
    cases hentry with
    | skip hfalse =>
      refine ⟨gCur, hcurEq, hcurAt, hgCurMeta, hgLen, by omega, hgTake, htblLen, ?_, ?_, ?_⟩
      · intro i hi iU hiU hcf raw hki
        by_cases hlt : i < idx.val
        · exact hbox i hlt iU hiU hcf raw hki
        · have heq : iU = idx := UScalar.eq_of_val_eq (by omega)
          subst heq; rw [hfalse] at hcf; cases Result.ok_injective hcf
      · intro i hi iU hiU hcf hnb
        by_cases hlt : i < idx.val
        · exact hraw i hlt iU hiU hcf hnb
        · have heq : iU = idx := UScalar.eq_of_val_eq (by omega)
          subst heq; rw [hfalse] at hcf; cases Result.ok_injective hcf
      · intro i j hi hj hne iU jU hiU hjU hcfi hcfj hnbi hnbj r1 r2 hr1 hr2
        have hilt : i < idx.val := by
          by_contra hge
          have heq : iU = idx := UScalar.eq_of_val_eq (by omega)
          subst heq; rw [hfalse] at hcfi; cases Result.ok_injective hcfi
        have hjlt : j < idx.val := by
          by_contra hge
          have heq : jU = idx := UScalar.eq_of_val_eq (by omega)
          subst heq; rw [hfalse] at hcfj; cases Result.ok_injective hcfj
        exact hinj i j hilt hjlt hne iU jU hiU hjU hcfi hcfj hnbi hnbj r1 r2 hr1 hr2
    | @use kind raw _ _ _ hcfIdx hkind hsrc hnextEq hnextAt =>
      match hsrc with
      | .reuse hboxEq =>
        have htblNextLen : nextTbl.val.length = orig.val_types.val.length := by
          rw [hnextEq, List.length_set, htblLen]
        refine ⟨gCur, hcurEq, hcurAt, hgCurMeta, hgLen, by omega, hgTake, htblNextLen, ?_, ?_, ?_⟩
        · intro i hi iU hiU hcf raw' hki
          by_cases hlt : i < idx.val
          · rw [hnextEq, List.getElem?_set_ne (by omega)]
            exact hbox i hlt iU hiU hcf raw' hki
          · have hieq : i = idx.val := by omega
            subst hieq
            have hkeq : opt.unbox.FKind.Box raw = opt.unbox.FKind.Box raw' :=
              Option.some.inj ((hboxEq ▸ hkind).symm.trans hki)
            cases hkeq
            exact hnextAt
        · intro i hi iU hiU hcf hnb
          by_cases hlt : i < idx.val
          · obtain ⟨r, hrAt, hrLo, hrHi, hrTy⟩ := hraw i hlt iU hiU hcf hnb
            exact ⟨r, by rw [hnextEq, List.getElem?_set_ne (by omega)]; exact hrAt, hrLo, hrHi, hrTy⟩
          · have hieq : i = idx.val := by omega
            subst hieq
            exact False.elim (hnb raw (hboxEq ▸ hkind))
        · intro i j hi hj hne iU jU hiU hjU hcfi hcfj hnbi hnbj r1 r2 hr1 hr2
          have hilt : i < idx.val := by
            by_contra hge
            have hieq : i = idx.val := by omega
            subst hieq; exact hnbi raw (hboxEq ▸ hkind)
          have hjlt : j < idx.val := by
            by_contra hge
            have hjeq : j = idx.val := by omega
            subst hjeq; exact hnbj raw (hboxEq ▸ hkind)
          rw [hnextEq, List.getElem?_set_ne (by omega)] at hr1 hr2
          exact hinj i j hilt hjlt hne iU jU hiU hjU hcfi hcfj hnbi hnbj r1 r2 hr1 hr2
      | .allocate (original := curOrig) (grown := gNext) hnotBox hcurOrigAt hnewVal hnextFsEq =>
        have hcurOrigEq : curOrig = gCur := Option.some.inj (hcurOrigAt.symm.trans hcurAt)
        rw [hcurOrigEq] at hnewVal
        obtain ⟨hrawEq, hvtAppend, hgNextMeta⟩ := allocate_float hnewVal
        have hltFi : fi.val < before.val.length := (List.getElem?_eq_some_iff.mp horig).1
        have hnextFsSet : nextFs.val = before.val.set fi.val gNext := by
          rw [hnextFsEq, hcurEq, List.set_set]
        have hnextFsAt : nextFs.val[fi.val]? = some gNext := by
          rw [hnextFsSet, List.getElem?_set_self hltFi]
        have hgNextOrig : gNext = { orig with val_types := gNext.val_types } := by
          rw [hgNextMeta, hgCurMeta]
        have hvtLen : gNext.val_types.val.length = gCur.val_types.val.length + 1 := by
          simp [hvtAppend]
        have hgCurLt32 : gCur.val_types.val.length < 2 ^ 32 := by omega
        have hrawVal : raw.val = gCur.val_types.val.length := by
          rw [hrawEq]
          simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hgCurLt32
        have htakeNext : gNext.val_types.val.take orig.val_types.val.length = orig.val_types.val := by
          rw [hvtAppend, List.take_append_of_le_length hgLen, hgTake]
        have htblNextLen : nextTbl.val.length = orig.val_types.val.length := by
          rw [hnextEq, List.length_set, htblLen]
        refine ⟨gNext, hnextFsSet, hnextFsAt, hgNextOrig, by omega, by omega, htakeNext,
          htblNextLen, ?_, ?_, ?_⟩
        · intro i hi iU hiU hcf raw' hki
          by_cases hlt : i < idx.val
          · rw [hnextEq, List.getElem?_set_ne (by omega)]
            exact hbox i hlt iU hiU hcf raw' hki
          · have hieq : i = idx.val := by omega
            subst hieq
            exact False.elim (hnotBox raw' (Option.some.inj (hkind.symm.trans hki)))
        · intro i hi iU hiU hcf hnb
          by_cases hlt : i < idx.val
          · obtain ⟨r, hrAt, hrLo, hrHi, hrTy⟩ := hraw i hlt iU hiU hcf hnb
            refine ⟨r, ?_, hrLo, by omega, ?_⟩
            · rw [hnextEq, List.getElem?_set_ne (by omega)]; exact hrAt
            · rw [hvtAppend, List.getElem?_append_left hrHi]; exact hrTy
          · have hieq : i = idx.val := by omega
            subst hieq
            refine ⟨raw, hnextAt, by omega, by omega, ?_⟩
            rw [hvtAppend, List.getElem?_append_right (by omega)]
            simp [hrawVal]
        · intro i j hi hj hne iU jU hiU hjU hcfi hcfj hnbi hnbj r1 r2 hr1 hr2
          by_cases hilt : i < idx.val
          · by_cases hjlt : j < idx.val
            · rw [hnextEq, List.getElem?_set_ne (by omega)] at hr1 hr2
              exact hinj i j hilt hjlt hne iU jU hiU hjU hcfi hcfj hnbi hnbj r1 r2 hr1 hr2
            · have hjeq : j = idx.val := by omega
              subst hjeq
              rw [hnextEq, List.getElem?_set_ne (by omega)] at hr1
              have hr2Eq : r2 = raw := Option.some.inj (hr2.symm.trans hnextAt)
              obtain ⟨r1', hr1', _, hr1Hi, _⟩ := hraw i hilt iU hiU hcfi hnbi
              have hr1Eq : r1 = r1' := Option.some.inj (hr1.symm.trans hr1')
              intro heq; subst heq; subst hr1Eq; subst hr2Eq; omega
          · have hieq : i = idx.val := by omega
            subst hieq
            have hjlt : j < idx.val := by omega
            rw [hnextEq, List.getElem?_set_ne (by omega)] at hr2
            have hr1Eq : r1 = raw := Option.some.inj (hr1.symm.trans hnextAt)
            obtain ⟨r2', hr2', _, hr2Hi, _⟩ := hraw j hjlt jU hjU hcfj hnbj
            have hr2Eq : r2 = r2' := Option.some.inj (hr2.symm.trans hr2')
            intro heq; subst heq; subst hr1Eq; subst hr2Eq; omega

private theorem makeFun_filter_boxes {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow old : Specret.Values} {k : Nat} {params : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (hpar : Parameters n kinds cf shadow old k params boxes) :
    (boxes.filterMap fun | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) = [] := by
  induction hpar with
  | initial => rfl
  | append _ _ hstep ih =>
    rw [List.filterMap_append, ih, List.nil_append]
    cases hstep with
    | keep => rfl
    | replace => rfl

private theorem makeFun_filter_instrs {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old : Specret.Instructions} {boxes : List ssa.SsaInstr}
    {k : Nat} {out : List ssa.SsaInstr}
    (hboxes : (boxes.filterMap fun | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) = [])
    (hinstrs : InstructionsRewritten n kinds cf shadow old boxes k out) :
    (out.filterMap fun | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
      ((old.val.take k).filterMap fun | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) := by
  induction hinstrs with
  | initial => simp [hboxes]
  | @append i cur src emitted _ hsrc hstep ih =>
    rw [List.take_add_one, hsrc, Option.toList_some, List.filterMap_append, List.filterMap_append, ih]
    congr 1
    cases hstep with
    | copied => rfl
    | literal => simp [List.filterMap]

private theorem blockRewrite_makeFun_eq {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old new : ssa.SsaBlock}
    (hbr : BlockRewrite n kinds cf shadow old new) :
    (new.instrs.val.filterMap fun | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
      (old.instrs.val.filterMap fun | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) := by
  have h := makeFun_filter_instrs (makeFun_filter_boxes hbr.parameters) hbr.code
  simpa [List.take_length] using h

private theorem sweep_len {edit : ssa.SsaBlock → ssa.SsaBlock → Prop} {source : Specret.Blocks}
    {n : Nat} {rows : List ssa.SsaBlock} (hsw : Sweep edit source n rows) :
    rows.length = source.val.length := by
  induction hsw with
  | initial => rfl
  | advance _ _ _ ih => simp [ih]

private theorem edit_makeFun_eq {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    (edit : Unbox.Rewrite p q fi facts updated count)
    (hgBlocks : edit.grown.blocks = edit.original.blocks) :
    let after := { edit.grown with blocks := edit.remapped }
    (after.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
    (edit.original.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) := by
  have hsw1 := rewrite_block_sweep edit.blocks
  have hsw2 := terminator_sweep edit.edges
  have hlen1 : edit.rewritten.val.length = edit.grown.blocks.val.length := sweep_len hsw1
  have hlen2 : edit.remapped.val.length = edit.rewritten.val.length := sweep_len hsw2
  dsimp only
  have hmapEq : (edit.remapped.val.map fun b => b.instrs.val.filterMap fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
    (edit.original.blocks.val.map fun b => b.instrs.val.filterMap fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) := by
    apply List.ext_getElem
    · simp [hlen2, hlen1, hgBlocks]
    · intro i hi1 hi2
      simp only [List.getElem_map]
      have hi1' : i < edit.remapped.val.length := by simpa [List.length_map] using hi1
      have hi2' : i < edit.original.blocks.val.length := by simpa [List.length_map] using hi2
      have hiG : i < edit.grown.blocks.val.length := by rw [hgBlocks]; exact hi2'
      obtain ⟨oldB, _, newB, holdAt, _, hnewAt, ⟨hbr⟩, ⟨htr⟩⟩ := edit.block_layout hiG
      have hnewEq : edit.remapped.val[i]'hi1' = newB :=
        Option.some.inj ((List.getElem?_eq_getElem hi1').symm.trans hnewAt)
      have holdEq : edit.original.blocks.val[i]'hi2' = oldB := by
        rw [hgBlocks] at holdAt
        exact Option.some.inj ((List.getElem?_eq_getElem hi2').symm.trans holdAt)
      rw [hnewEq, holdEq, htr.code]
      exact blockRewrite_makeFun_eq hbr
  change (edit.remapped.val.map _).flatten = (edit.original.blocks.val.map _).flatten
  rw [hmapEq]

/-- Constructive `CoreToFullSsa.ProgramReplaceInfo` for any nontrivial `Unbox.Rewrite`. -/
theorem edit_replace_info {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    {external : Exports} {source target : Program}
    (edit : Unbox.Rewrite p q fi facts updated count)
    (hpwf : UnboxFloatsProgramWf p fi external)
    (hsrc : CoreToFullSsa.program p external = some source)
    (htgt : CoreToFullSsa.program q external = some target) :
    Nonempty (CoreToFullSsa.ProgramReplaceInfo p q fi edit.original
      { edit.grown with blocks := edit.remapped } external source target) := by
  obtain ⟨seeds', hseeds', hseedsVal⟩ := BeamcCore.Opt.NothrowProofs.resize_ok
    ssa.ValId.Insts.CoreCloneClone (alloc.vec.Vec.new ssa.ValId)
    edit.original.val_types.len core.num.U32.MAX rfl
  have hseedsEq : edit.seeds = seeds' := Result.ok_injective (edit.initialized.symm.trans hseeds')
  have hseedLen : edit.seeds.val.length = edit.original.val_types.val.length := by
    rw [hseedsEq, hseedsVal, BeamcCore.Opt.NothrowProofs.resize_new_val]; simp
  obtain ⟨gCur, hcurEq, hcurAt, hgMeta, _, _, _, _, _, _, _⟩ :=
    shadows_invariants edit.originalAt (Nat.le_refl _)
      (hpwf.valTypesBound edit.original edit.originalAt) hseedLen
      (allocate_shadows edit.shadows)
  have hgEq : edit.grown = gCur := Option.some.inj (edit.grownAt.symm.trans hcurAt)
  subst hgEq
  have hqEq : q = { p with functions := p.functions.set fi { edit.grown with blocks := edit.remapped } } := by
    refine edit.tables.trans ?_
    congr 1
    apply alloc.vec.Vec.ext
    rw [edit.installed, hcurEq, List.set_set, alloc.vec.Vec.set_val_eq]
  have hid : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).id = edit.original.id := by
    have h := congrArg ssa.SsaFunction.id hgMeta; exact h
  have hmod : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).mod_atom = edit.original.mod_atom := by
    have h := congrArg ssa.SsaFunction.mod_atom hgMeta; exact h
  have hconv : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).conv = edit.original.conv := by
    have h := congrArg ssa.SsaFunction.conv hgMeta; exact h
  have hpt : ({ edit.grown with blocks := edit.remapped } : ssa.SsaFunction).param_types = edit.original.param_types := by
    have h := congrArg ssa.SsaFunction.param_types hgMeta; exact h
  have hgBlocks : edit.grown.blocks = edit.original.blocks := by
    have h := congrArg ssa.SsaFunction.blocks hgMeta; exact h
  have hcapFn := edit_makeFun_eq edit hgBlocks
  exact CoreToFullSsa.program_replaceFunction_info edit.originalAt hqEq hid hmod hconv hpt hcapFn
    hpwf.idMatchesIndex hsrc htgt

/-! ### 2B. Classification, Masks, Entry Block, and Exact Instruction Position Map -/

private def mkU32 (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩

private theorem mkU32_val {n : Nat} (h : n < 2 ^ 32) : (mkU32 n).val = n := by
  change (BitVec.ofNat 32 n).toNat = n
  simp; omega

private theorem kind_ne_no (kind : opt.unbox.FKind) :
    core.cmp.PartialEq.ne.trait_default opt.unbox.FKind.Insts.CoreCmpPartialEqFKind kind .No =
      ok (match kind with | .No => false | _ => true) := by
  cases kind <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      opt.unbox.FKind.Insts.CoreCmpPartialEqFKind.eq, opt.unbox.FKind.read_discriminant]

/-- Every value remaining in `cf` after `float_kinds` has `v < val_types.len` and `kinds[v] ≠ .No`. -/
theorem classification_known_props {f : ssa.SsaFunction} {lits : Slice ssa.LitNode}
    {kinds : Kinds} {cf : opt.util.BitSet}
    (hcls : Classification f lits kinds cf) :
    ∀ (i : Nat), bmem cf i = true →
      i < f.val_types.val.length ∧ ∃ k, kinds.val[i]? = some k ∧ k ≠ .No := by
  -- Step 1: blankSet has all bits false
  obtain ⟨blank', hblank', hblankFalse⟩ := new_spec f.val_types.len
  have hblankEq : hcls.blank = blank' := Result.ok_injective (hcls.blankSet.symm.trans hblank')
  -- Step 2: seeding (`float_kinds_loop1`) only inserts `v < val_types.len` with `kinds[v] ≠ .No`
  have hseeded : ∀ i, bmem hcls.seeded i = true →
      i < f.val_types.val.length ∧ ∃ k, kinds.val[i]? = some k ∧ k ≠ .No := by
    have hrun := hcls.seeding
    unfold opt.unbox.float_kinds_loop1 at hrun
    refine loop_partial _
      (fun (_, s) => ∀ i, bmem s i = true →
        i < f.val_types.val.length ∧ ∃ k, kinds.val[i]? = some k ∧ k ≠ .No)
      (fun (_, s) => ∀ i, bmem s i = true →
        i < f.val_types.val.length ∧ ∃ k, kinds.val[i]? = some k ∧ k ≠ .No)
      ?_ _ (fun i hi => by rw [hblankEq, hblankFalse] at hi; cases hi) _ hrun
    rintro ⟨idx, cur⟩ hinv
    constructor
    · rintro ⟨_, out⟩ hstop
      simp only [opt.unbox.float_kinds_loop1.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · cases Result.ok_injective hstop; exact hinv
    · rintro ⟨nextIdx, nextSet⟩ hstep
      simp only [opt.unbox.float_kinds_loop1.body] at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨k, hkRead, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        rw [kind_ne_no, bind_ok] at hstep
        obtain ⟨cf1, hcf1, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        cases k with
        | No =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcf1
          cases Result.ok_injective hcf1
          exact hinv
        | _ =>
          simp only [↓reduceIte] at hcf1
          obtain ⟨⟨_, cf2⟩, hins, hcf1⟩ := (bind_eq_ok _ _ _).mp hcf1
          cases Result.ok_injective hcf1
          obtain ⟨cf2', hins', hmem⟩ := insert_spec cur idx
          have hpair := Prod.mk.inj (Result.ok_injective (hins.symm.trans hins'))
          cases hpair.2
          intro i hi
          rw [hmem] at hi
          by_cases heq : i = idx.val
          · subst heq
            exact ⟨by simpa using hlt, _, Specret.read_row hkRead, by intro h; cases h⟩
          · simp only [heq, decide_false, Bool.or_false] at hi
            exact hinv i hi
      · cases Result.ok_injective hstep
  -- Step 3: pruning (`float_kinds_loop2`) only calls `BitSet.clear`, so `cf ⊆ seeded`
  have hprune_inner : ∀ {s0 s1 : opt.util.BitSet} {v0 v1 : Usize} {c0 c1 : Bool},
      opt.unbox.float_kinds_loop2_loop0 f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types
        f.ret_types f.blocks f.val_types f.val_types.len hcls.defs hcls.edges kinds v0 s0 c0 =
        ok (v1, s1, c1) →
      ∀ i, bmem s1 i = true → bmem s0 i = true := by
    intro s0 s1 v0 v1 c0 c1 hrun
    unfold opt.unbox.float_kinds_loop2_loop0 at hrun
    refine loop_partial _
      (fun (_, cur, _) => ∀ i, bmem cur i = true →
        bmem s0 i = true)
      (fun (_, cur, _) => ∀ i, bmem cur i = true →
        bmem s0 i = true)
      ?_ _ (fun _ h => h) _ hrun
    rintro ⟨idx, cur, chg⟩ hsub
    constructor
    · rintro ⟨_, out, _⟩ hstop
      simp only [opt.unbox.float_kinds_loop2_loop0.body, lift, bind_ok] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · cases Result.ok_injective hstop; exact hsub
    · rintro ⟨_, nxt, _⟩ hstep
      simp only [opt.unbox.float_kinds_loop2_loop0.body, lift, bind_ok] at hstep
      split at hstep
      · obtain ⟨member, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases member <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        · obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep; exact hsub
        · obtain ⟨kind, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          rw [kind_param_eq, bind_ok] at hstep
          cases kind <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          all_goals try solve
            | obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
              cases Result.ok_injective hstep; exact hsub
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨okay, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨⟨_, _⟩, hpacked, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨_, _, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          cases okay <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpacked
          · obtain ⟨cleared, hclr, hpacked⟩ := (bind_eq_ok _ _ _).mp hpacked
            cases (Prod.mk.inj (Result.ok_injective hpacked)).1
            obtain ⟨cleared', hclr', hclrMem⟩ := clear_spec cur idx
            cases Result.ok_injective (hclr.symm.trans hclr')
            intro i hi
            rw [hclrMem] at hi
            exact hsub i (Bool.and_eq_true_iff.mp hi).1
          · cases (Prod.mk.inj (Result.ok_injective hpacked)).1
            exact hsub
      · cases Result.ok_injective hstep
  have hpruned : ∀ i, bmem cf i = true →
      bmem hcls.seeded i = true := by
    have hrun := hcls.pruning
    unfold opt.unbox.float_kinds_loop2 at hrun
    refine loop_partial _
      (fun (_, cur, _) => ∀ i, bmem cur i = true →
        bmem hcls.seeded i = true)
      (fun cur => ∀ i, bmem cur i = true →
        bmem hcls.seeded i = true)
      ?_ _ (fun _ h => h) _ hrun
    rintro ⟨_, cur, chg⟩ hsub
    constructor
    · intro out hstop
      simp only [opt.unbox.float_kinds_loop2.body] at hstop
      cases chg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstop
      · cases Result.ok_injective hstop; exact hsub
      · simp [bind_eq_ok] at hstop
    · rintro ⟨_, nxt, _⟩ hstep
      simp only [opt.unbox.float_kinds_loop2.body] at hstep
      cases chg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      · cases Result.ok_injective hstep
      · obtain ⟨⟨_, _, _⟩, hinner, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        intro i hi
        exact hsub i (hprune_inner hinner i hi)
  intro i hi
  exact hseeded i (hpruned i hi)

/-- `Parameters` preserves parameter list length and gives exact positional correspondence. -/
theorem parameters_props {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow old : Specret.Values} {k : Nat} {params : List ssa.ValId} {boxes : List ssa.SsaInstr}
    (hpar : Parameters n kinds cf shadow old k params boxes) :
    params.length = k ∧
    (∀ j < k, ∃ src raw emitted, old.val[j]? = some src ∧ params[j]? = some raw ∧
      Parameter n kinds cf shadow src raw emitted) ∧
    (∀ ins ∈ boxes, ∃ src raw dsts args,
      ins = .Prim dsts .FloatBox args none ∧
      IsPhi n kinds cf src ∧ shadow.val[src.val]? = some raw ∧
      dsts.val = [src] ∧ args.val = [raw] ∧ src ∈ old.val.take k) := by
  induction hpar with
  | initial =>
    refine ⟨rfl, fun j hj => by omega, fun ins hins => by simp at hins⟩
  | @append i ps code src raw emitted _ hsrcAt hparam ih =>
    obtain ⟨hlen, hpos, hbox⟩ := ih
    refine ⟨by simp [hlen], ?_, ?_⟩
    · intro j hj
      by_cases hlt : j < i
      · obtain ⟨s', r', e', hs', hr', hp'⟩ := hpos j hlt
        exact ⟨s', r', e', hs', by rw [List.getElem?_append_left (by omega)]; exact hr', hp'⟩
      · have hjeq : j = i := by omega
        subst hjeq
        refine ⟨src, raw, emitted, hsrcAt, ?_, hparam⟩
        rw [List.getElem?_append_right (by omega)]
        simp [hlen]
    · intro ins hins
      rcases List.mem_append.mp hins with h1 | h2
      · obtain ⟨s', r', d', a', heq, hphi, hsh, hd, ha, hmem⟩ := hbox ins h1
        refine ⟨s', r', d', a', heq, hphi, hsh, hd, ha, ?_⟩
        rw [List.take_add_one, hsrcAt, Option.toList_some]
        exact List.mem_append_left _ hmem
      · cases hparam with
        | keep => simp at h2
        | replace hphi hsh hd ha =>
          simp only [List.mem_singleton] at h2
          refine ⟨src, _, _, _, h2, hphi, hsh, hd, ha, ?_⟩
          rw [List.take_add_one, hsrcAt, Option.toList_some]
          exact List.mem_append_right _ List.mem_cons_self

/-- Helper: under `defsUnique` + `defsInBounds` + `valTypesBound`, any block's param count is `< 2^31`. -/
theorem block_params_len_lt {f : ssa.SsaFunction} {blk : ssa.SsaBlock}
    (huniq : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (hbounds : ∀ val ∈ f.blocks.val.flatMap verifierBlockDefinitions, val.val < f.val_types.val.length)
    (hvt : f.val_types.val.length < 2 ^ 31)
    (hblk : blk ∈ f.blocks.val) :
    blk.params.val.length < 2 ^ 31 := by
  have hnodupBlk : (verifierBlockDefinitions blk).Nodup :=
    (List.nodup_flatMap.mp huniq).1 blk hblk
  have hnodup : blk.params.val.Nodup := (List.nodup_append.mp hnodupBlk).1
  have hmapNodup : (blk.params.val.map (fun v => v.val)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro a _ b _ hab; exact UScalar.eq_of_val_eq hab
  have hsub : (blk.params.val.map (fun v => v.val)).toFinset ⊆ Finset.range f.val_types.val.length := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_range.mpr (hbounds v (List.mem_flatMap.mpr ⟨blk, hblk, List.mem_append_left _ hv⟩))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hmapNodup, List.length_map, Finset.card_range] at hcard
  omega

/-- Entry block 0 has NO `IsPhi` parameters (`KindOrigin.parameter` requires `block ≠ 0#u32`),
so `br0.boxes.val = []` and `newBlk0.params.val = oldBlk0.params.val`. -/
theorem entry_block_unchanged {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32} {external : Exports}
    (edit : Unbox.Rewrite p q fi facts updated count)
    (hpwf : UnboxFloatsProgramWf p fi external)
    {old0 new0 : ssa.SsaBlock}
    (hold0 : edit.original.blocks.val[0]? = some old0)
    (_hnew0 : edit.remapped.val[0]? = some new0)
    {mid0 : ssa.SsaBlock}
    (hbr0 : BlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow old0 mid0)
    (htr0 : TerminatorRewrite edit.masks edit.shadow mid0 new0) :
    hbr0.boxes.val = [] ∧ new0.params.val = old0.params.val := by
  obtain ⟨hcls⟩ := production_kinds edit.classified
  have hdefsEq : hcls.defs = edit.defs := Result.ok_injective (hcls.defined.symm.trans edit.definitions)
  have hpd := production_definitions (hpwf.defsUnique edit.original edit.originalAt)
    (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions
  have hnoPhi0 : ∀ (k : Nat) (src : ssa.ValId), old0.params.val[k]? = some src →
      ¬ IsPhi edit.original.val_types.len edit.kinds edit.certain src := by
    intro k src hsrc hphi
    have horig := hcls.origin src.val .Param hphi.2.2
    cases horig with
    | instruction _ _ _ _ hio => cases hio
    | @parameter blk pos _ _ hdefAt hne0 _ _ _ =>
      rw [hdefsEq] at hdefAt
      have hplen := block_params_len_lt (hpwf.defsUnique edit.original edit.originalAt)
        (hpwf.defsInBounds edit.original edit.originalAt)
        (hpwf.valTypesBound edit.original edit.originalAt) (List.mem_of_getElem? hold0)
      have hkLt : k < 2 ^ 32 := by
        have := (List.getElem?_eq_some_iff.mp hsrc).1; omega
      let kU : U32 := mkU32 k
      have hkU : kU.val = k := mkU32_val hkLt
      have hparamDef := hpd.param (row := 0#u32) (index := kU) hold0 (hkU ▸ hsrc)
      have heq := Option.some.inj (hdefAt.symm.trans hparamDef)
      have hblkEq : blk = 0#u32 := by injection heq
      exact hne0 hblkEq
  have hboxesNil : ∀ {m : Nat} {ps : List ssa.ValId} {bs : List ssa.SsaInstr},
      Parameters edit.original.val_types.len edit.kinds edit.certain edit.shadow old0.params m ps bs →
      bs = [] ∧ ps = old0.params.val.take m := by
    intro m ps bs hpar
    induction hpar with
    | initial => exact ⟨rfl, rfl⟩
    | @append i ps' code src raw emitted _ hsrcAt hparam ih =>
      obtain ⟨hbs, hps⟩ := ih
      cases hparam with
      | keep =>
        rw [List.take_add_one, hsrcAt, Option.toList_some, hps, hbs]
        exact ⟨rfl, rfl⟩
      | replace hphi =>
        exact False.elim (hnoPhi0 i src hsrcAt hphi)
  obtain ⟨hboxes, hps⟩ := hboxesNil hbr0.parameters
  rw [List.take_length] at hps
  exact ⟨hboxes, by rw [htr0.params, hps]⟩

/-- Exact characterization of `edit.masks`: `masks.val.length = orig.blocks.val.length`,
each `masks[b]` has length `oldBlk.params.val.length`, and `masks[b][k] = some true` iff
`oldBlk.params[k] = some v` with `IsPhi ... v`. -/
theorem masks_spec {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32} {external : Exports}
    (edit : Unbox.Rewrite p q fi facts updated count)
    (hpwf : UnboxFloatsProgramWf p fi external)
    (hgBlocks : edit.grown.blocks = edit.original.blocks) :
    edit.masks.val.length = edit.original.blocks.val.length ∧
    ∀ (b : Nat) (oldBlk : ssa.SsaBlock), edit.original.blocks.val[b]? = some oldBlk →
      ∃ mask, edit.masks.val[b]? = some mask ∧
        mask.val.length = oldBlk.params.val.length ∧
        ∀ (k : Nat), mask.val[k]? = some true ↔
          ∃ v, oldBlk.params.val[k]? = some v ∧
            IsPhi edit.original.val_types.len edit.kinds edit.certain v := by
  have hsw1 := rewrite_block_sweep edit.blocks
  have hlenRew : edit.rewritten.val.length = edit.original.blocks.val.length := by
    rw [sweep_len hsw1, hgBlocks]
  have hrewParamsLen : ∀ (b : Nat) (oldBlk rewBlk : ssa.SsaBlock),
      edit.original.blocks.val[b]? = some oldBlk →
      edit.rewritten.val[b]? = some rewBlk →
      rewBlk.params.val.length = oldBlk.params.val.length := by
    intro b oldBlk rewBlk hold hrew
    have hbLt : b < edit.grown.blocks.val.length := by
      rw [hgBlocks]; exact (List.getElem?_eq_some_iff.mp hold).1
    have hrow := hsw1.at_row b
    rw [ite_eq_left hbLt] at hrow
    obtain ⟨o', r', ho', hr', ⟨hbr⟩⟩ := hrow
    rw [hgBlocks] at ho'
    cases Option.some.inj (ho'.symm.trans hold)
    cases Option.some.inj (hr'.symm.trans hrew)
    exact (parameters_props hbr.parameters).1
  -- Step 1: `edit.clearMasks` (`unbox_floats_loop3`) initializes all-false masks of matching lengths
  have hblank : edit.blankMasks.val.length = edit.original.blocks.val.length ∧
      ∀ (b : Nat) (oldBlk : ssa.SsaBlock), edit.original.blocks.val[b]? = some oldBlk →
        ∃ mask, edit.blankMasks.val[b]? = some mask ∧
          mask.val = List.replicate oldBlk.params.val.length false := by
    have hrun := edit.clearMasks
    unfold opt.unbox.unbox_floats_loop3 at hrun
    have hnb : edit.grown.blocks.len.val = edit.original.blocks.val.length := by
      rw [alloc.vec.Vec.len_val, hgBlocks]
    refine loop_partial _
      (fun (curB, curM) => curB.val ≤ edit.original.blocks.val.length ∧
        curM.val.length = curB.val ∧
        ∀ (b : Nat) (oldBlk : ssa.SsaBlock), b < curB.val → edit.original.blocks.val[b]? = some oldBlk →
          ∃ mask, curM.val[b]? = some mask ∧
            mask.val = List.replicate oldBlk.params.val.length false)
      (fun resM => resM.val.length = edit.original.blocks.val.length ∧
        ∀ (b : Nat) (oldBlk : ssa.SsaBlock), edit.original.blocks.val[b]? = some oldBlk →
          ∃ mask, resM.val[b]? = some mask ∧
            mask.val = List.replicate oldBlk.params.val.length false)
      ?_ _ ⟨Nat.zero_le _, rfl, fun _ _ h => by simp at h⟩ _ hrun
    rintro ⟨curB, curM⟩ ⟨hle, hmlen, hinv⟩
    constructor
    · intro out hstop
      simp only [opt.unbox.unbox_floats_loop3.body] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · rename_i hge
        cases Result.ok_injective hstop
        have hcurEq : curB.val = edit.original.blocks.val.length := by
          have : ¬ curB.val < edit.grown.blocks.len.val := by simpa using hge
          omega
        refine ⟨by omega, fun b oldBlk hold => ?_⟩
        exact hinv b oldBlk (by have := (List.getElem?_eq_some_iff.mp hold).1; omega) hold
    · rintro ⟨nextB, nextM⟩ hstep
      simp only [opt.unbox.unbox_floats_loop3.body] at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨sb, hsb, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨m, hm, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨masks1, hpush, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        have hincVal := add1_ok _ _ hinc
        have hpushVal := push_ok _ _ _ hpush
        obtain ⟨m', hm', hmVal⟩ := BeamcCore.Opt.NothrowProofs.resize_ok core.clone.CloneBool
          (alloc.vec.Vec.new Bool) sb.params.len false rfl
        have hmEq : m = m' := Result.ok_injective (hm.symm.trans hm')
        have hmRep : m.val = List.replicate sb.params.val.length false := by
          rw [hmEq, hmVal, BeamcCore.Opt.NothrowProofs.resize_new_val]; simp
        have hltOrig : curB.val < edit.original.blocks.val.length := by
          have : curB.val < edit.grown.blocks.len.val := by simpa using hlt
          omega
        refine ⟨by omega, by simp [hpushVal, hmlen, hincVal], ?_⟩
        intro b oldBlk hbLt hold
        by_cases hprev : b < curB.val
        · obtain ⟨mask, hmaskAt, hmaskRep⟩ := hinv b oldBlk hprev hold
          exact ⟨mask, by rw [hpushVal, List.getElem?_append_left (by omega)]; exact hmaskAt, hmaskRep⟩
        · have hbeq : b = curB.val := by omega
          subst hbeq
          have hsbAt := Specret.read_row hsb
          have hplen := hrewParamsLen curB.val oldBlk sb hold hsbAt
          refine ⟨m, ?_, hplen ▸ hmRep⟩
          rw [hpushVal, List.getElem?_append_right (by omega)]
          simp [hmlen]
      · cases Result.ok_injective hstep
  -- Step 2: `edit.selectMasks` (`unbox_floats_loop4`) sets `masks[b][k] = true` for each `v < nv0` with `IsPhi`
  have hpd := production_definitions (hpwf.defsUnique edit.original edit.originalAt)
    (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions
  have hrun4 := edit.selectMasks
  unfold opt.unbox.unbox_floats_loop4 at hrun4
  refine loop_partial _
    (fun (curV, curM) => curV.val ≤ edit.original.val_types.val.length ∧
      curM.val.length = edit.original.blocks.val.length ∧
      ∀ (b : Nat) (oldBlk : ssa.SsaBlock), edit.original.blocks.val[b]? = some oldBlk →
        ∃ mask, curM.val[b]? = some mask ∧
          mask.val.length = oldBlk.params.val.length ∧
          ∀ (k : Nat), mask.val[k]? = some true ↔
            ∃ v, oldBlk.params.val[k]? = some v ∧ v.val < curV.val ∧
              IsPhi edit.original.val_types.len edit.kinds edit.certain v)
    (fun resM => resM.val.length = edit.original.blocks.val.length ∧
      ∀ (b : Nat) (oldBlk : ssa.SsaBlock), edit.original.blocks.val[b]? = some oldBlk →
        ∃ mask, resM.val[b]? = some mask ∧
          mask.val.length = oldBlk.params.val.length ∧
          ∀ (k : Nat), mask.val[k]? = some true ↔
            ∃ v, oldBlk.params.val[k]? = some v ∧
              IsPhi edit.original.val_types.len edit.kinds edit.certain v)
    ?_ _ ?_ _ hrun4
  · rintro ⟨curV, curM⟩ ⟨hle, hmlen, hinv⟩
    constructor
    · intro out hstop
      simp only [opt.unbox.unbox_floats_loop4.body, lift, bind_ok] at hstop
      split at hstop
      · simp [bind_eq_ok] at hstop
      · rename_i hge
        cases Result.ok_injective hstop
        have hcurEq : curV.val = edit.original.val_types.val.length := by
          have : ¬ curV.val < edit.original.val_types.len.val := by
            intro hlt; exact hge (by simpa only [UScalar.lt_equiv] using hlt)
          simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; omega
        refine ⟨hmlen, fun b oldBlk hold => ?_⟩
        obtain ⟨mask, hmaskAt, hmaskLen, hiff⟩ := hinv b oldBlk hold
        refine ⟨mask, hmaskAt, hmaskLen, fun k => ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨v, hv, _, hphi⟩; exact ⟨v, hv, hphi⟩
        · rintro ⟨v, hv, hphi⟩
          have hvLt : v.val < edit.original.val_types.val.length := by
            have := hphi.1; simpa only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val] using this
          exact ⟨v, hv, by omega, hphi⟩
    · rintro ⟨nextV, nextM⟩ hstep
      simp only [opt.unbox.unbox_floats_loop4.body, lift, bind_ok] at hstep
      split at hstep
      · rename_i hlt
        obtain ⟨mem, hmem, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨masks1, hupd, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        obtain ⟨_, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
        cases Result.ok_injective hstep
        have hincVal := add1_ok _ _ hinc
        have hcurLt : curV.val < edit.original.val_types.val.length := by
          simpa only [UScalar.lt_equiv, alloc.vec.Vec.len_val] using hlt
        -- Helper when `nextM = curM` and `curV` is NOT a param phi
        have hunchanged (hM : nextM = curM)
            (hnotPhi : ∀ (b : Nat) (oldBlk : ssa.SsaBlock) (k : Nat) (v : ssa.ValId),
              edit.original.blocks.val[b]? = some oldBlk →
              oldBlk.params.val[k]? = some v → v.val = curV.val →
              ¬ IsPhi edit.original.val_types.len edit.kinds edit.certain v) :
            nextV.val ≤ edit.original.val_types.val.length ∧
            nextM.val.length = edit.original.blocks.val.length ∧
            ∀ (b : Nat) (oldBlk : ssa.SsaBlock), edit.original.blocks.val[b]? = some oldBlk →
              ∃ mask, nextM.val[b]? = some mask ∧
                mask.val.length = oldBlk.params.val.length ∧
                ∀ (k : Nat), mask.val[k]? = some true ↔
                  ∃ v, oldBlk.params.val[k]? = some v ∧ v.val < nextV.val ∧
                    IsPhi edit.original.val_types.len edit.kinds edit.certain v := by
          subst hM
          refine ⟨by omega, hmlen, fun b oldBlk hold => ?_⟩
          obtain ⟨mask, hmaskAt, hmaskLen, hiff⟩ := hinv b oldBlk hold
          refine ⟨mask, hmaskAt, hmaskLen, fun k => ?_⟩
          rw [hiff]
          constructor
          · rintro ⟨v, hv, hvLt, hphi⟩; exact ⟨v, hv, by omega, hphi⟩
          · rintro ⟨v, hv, hvLt, hphi⟩
            have hne : v.val ≠ curV.val := fun heq => hnotPhi b oldBlk k v hold hv heq hphi
            exact ⟨v, hv, by omega, hphi⟩
        cases mem <;> simp only [Bool.false_eq_true, ↓reduceIte] at hupd
        · exact hunchanged (Result.ok_injective hupd).symm fun _ _ _ v _ _ hvEq hphi => by
            have hcast : UScalar.cast .Usize v = curV := UScalar.eq_of_val_eq (by simpa using hvEq)
            have := hphi.2.1; rw [hcast, hmem] at this; cases Result.ok_injective this
        · obtain ⟨fk, hfk, hupd⟩ := (bind_eq_ok _ _ _).mp hupd
          rw [kind_param_eq, bind_ok] at hupd
          cases fk <;> simp only [Bool.false_eq_true, ↓reduceIte] at hupd
          all_goals try solve
            | exact hunchanged (Result.ok_injective hupd).symm fun _ _ _ v _ _ hvEq hphi => by
                have hkAt := Specret.read_row hfk
                rw [← hvEq, hphi.2.2] at hkAt; cases hkAt
          obtain ⟨ds, hds, hupd⟩ := (bind_eq_ok _ _ _).mp hupd
          cases ds with
          | Undef | Instr _ _ | Multi =>
            exact hunchanged (Result.ok_injective hupd).symm fun b oldBlk k v hold hv hvEq _ => by
              have hblksLt := hpwf.blocksBound edit.original edit.originalAt
              have hbLt : b < 2 ^ 32 := by
                have := (List.getElem?_eq_some_iff.mp hold).1; omega
              have hkLt : k < 2 ^ 32 := by
                have hplen := block_params_len_lt (hpwf.defsUnique edit.original edit.originalAt)
                  (hpwf.defsInBounds edit.original edit.originalAt)
                  (hpwf.valTypesBound edit.original edit.originalAt) (List.mem_of_getElem? hold)
                have := (List.getElem?_eq_some_iff.mp hv).1; omega
              let bU : U32 := mkU32 b
              let kU : U32 := mkU32 k
              have hbU : bU.val = b := mkU32_val hbLt
              have hkU : kU.val = k := mkU32_val hkLt
              have hdefV := hpd.param (row := bU) (index := kU) (hbU ▸ hold) (hkU ▸ hv)
              have hdsAt := Specret.read_row hds
              rw [← hvEq, hdefV] at hdsAt; cases hdsAt
          | Param blk idx =>
            obtain ⟨⟨m, back⟩, hmOpen, hupd⟩ := (bind_eq_ok _ _ _).mp hupd
            obtain ⟨hmAt, rfl⟩ := Specret.open_row hmOpen
            rw [cast_usize] at hmAt
            have hvt := hpwf.valTypesBound edit.original edit.originalAt
            let curU32 : ssa.ValId := mkU32 curV.val
            have hcurU32Val : curU32.val = curV.val := mkU32_val (by omega)
            have hdsAt : edit.defs.val[curU32.val]? = some (.Param blk idx) := by
              rw [hcurU32Val]; exact Specret.read_row hds
            obtain ⟨rowNat, rowBlk, hrowAt, hrowCases⟩ :=
              production_definition_origin (hpwf.defsUnique edit.original edit.originalAt)
                (hpwf.defsInBounds edit.original edit.originalAt) edit.definitions hdsAt (by intro h; cases h)
            rcases hrowCases with ⟨posNat, hposAt, _⟩ | ⟨_, _, _, _, hsiteEq⟩
            · have hblksLt := hpwf.blocksBound edit.original edit.originalAt
              have hrowLt : rowNat < 2 ^ 32 := by
                have := (List.getElem?_eq_some_iff.mp hrowAt).1; omega
              have hposLt : posNat < 2 ^ 32 := by
                have hplen := block_params_len_lt (hpwf.defsUnique edit.original edit.originalAt)
                  (hpwf.defsInBounds edit.original edit.originalAt) hvt (List.mem_of_getElem? hrowAt)
                have := (List.getElem?_eq_some_iff.mp hposAt).1; omega
              have hrowU : (mkU32 rowNat).val = rowNat := mkU32_val hrowLt
              have hposU : (mkU32 posNat).val = posNat := mkU32_val hposLt
              have hdefOrig := hpd.param (row := mkU32 rowNat) (index := mkU32 posNat)
                (hrowU ▸ hrowAt) (hposU ▸ hposAt)
              have hpairDef := Option.some.inj (hdsAt.symm.trans hdefOrig)
              have hblkEq : blk = mkU32 rowNat := by injection hpairDef
              have hidxEq : idx = mkU32 posNat := by injection hpairDef
              subst hblkEq; subst hidxEq
              obtain ⟨m', hmAt', hmLen, hmIff⟩ := hinv rowNat rowBlk hrowAt
              rw [hrowU] at hmAt
              have hmEq : m = m' := Option.some.inj (hmAt.symm.trans hmAt')
              subst hmEq
              have hidxLt : UScalar.cast .Usize (mkU32 posNat) < m.len := by
                have h1 := (List.getElem?_eq_some_iff.mp hposAt).1
                simp only [UScalar.lt_equiv, cast_usize, alloc.vec.Vec.len_val, hposU, hmLen]; exact h1
              change (if UScalar.cast .Usize (mkU32 posNat) < m.len then _ else _) = _ at hupd
              rw [ite_eq_left hidxLt] at hupd
              obtain ⟨⟨_, back1⟩, hmOpen1, hupd⟩ := (bind_eq_ok _ _ _).mp hupd
              obtain ⟨_, rfl⟩ := Specret.open_row hmOpen1
              cases Result.ok_injective hupd
              have hphiCur : IsPhi edit.original.val_types.len edit.kinds edit.certain curU32 := by
                refine ⟨by simpa [hcurU32Val] using hlt, ?_, ?_⟩
                · have hc : UScalar.cast .Usize curU32 = curV := UScalar.eq_of_val_eq (by simp [hcurU32Val])
                  rw [hc]; exact hmem
                · rw [hcurU32Val]; exact Specret.read_row hfk
              refine ⟨by omega, by simp [alloc.vec.Vec.set_val_eq, hmlen], ?_⟩
              intro b oldBlk hold
              by_cases hbEq : b = rowNat
              · subst hbEq
                cases Option.some.inj (hrowAt.symm.trans hold)
                refine ⟨m.set (UScalar.cast .Usize (mkU32 posNat)) true, ?_, ?_, ?_⟩
                · rw [alloc.vec.Vec.set_val_eq, cast_usize, hrowU,
                    List.getElem?_set_self (by have := (List.getElem?_eq_some_iff.mp hold).1; omega)]
                · simp [alloc.vec.Vec.set_val_eq, hmLen]
                · intro k
                  rw [alloc.vec.Vec.set_val_eq, cast_usize, hposU]
                  by_cases hkEq : k = posNat
                  · subst hkEq
                    rw [List.getElem?_set_self (by have := (List.getElem?_eq_some_iff.mp hposAt).1; omega)]
                    exact ⟨fun _ => ⟨curU32, hposAt, by omega, hphiCur⟩, fun _ => rfl⟩
                  · rw [List.getElem?_set_ne (Ne.symm hkEq), hmIff k]
                    constructor
                    · rintro ⟨v, hv, hvLt, hphi⟩; exact ⟨v, hv, by omega, hphi⟩
                    · rintro ⟨v, hv, hvLt, hphi⟩
                      have hne : v.val ≠ curV.val := by
                        intro heq
                        have hvEq : v = curU32 := UScalar.eq_of_val_eq (by omega)
                        subst hvEq
                        have hnodup : rowBlk.params.val.Nodup := by
                          have hall := hpwf.defsUnique edit.original edit.originalAt
                          have hsub := List.nodup_flatMap.mp hall |>.1 rowBlk (List.mem_of_getElem? hrowAt)
                          exact (List.nodup_append.mp hsub).1
                        have h1 := (List.getElem?_eq_some_iff.mp hv).1
                        have h2 := (List.getElem?_eq_some_iff.mp hposAt).1
                        have heqG : rowBlk.params.val[k]'h1 = rowBlk.params.val[posNat]'h2 :=
                          Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans (hv.trans hposAt.symm) |>.trans (List.getElem?_eq_getElem h2))
                        exact hkEq ((List.Nodup.getElem_inj_iff hnodup).mp heqG)
                      exact ⟨v, hv, by omega, hphi⟩
              · obtain ⟨mask, hmaskAt, hmaskLen, hiff⟩ := hinv b oldBlk hold
                refine ⟨mask, ?_, hmaskLen, ?_⟩
                · rw [alloc.vec.Vec.set_val_eq, cast_usize, hrowU, List.getElem?_set_ne (Ne.symm hbEq)]
                  exact hmaskAt
                · intro k
                  rw [hiff]
                  constructor
                  · rintro ⟨v, hv, hvLt, hphi⟩; exact ⟨v, hv, by omega, hphi⟩
                  · rintro ⟨v, hv, hvLt, hphi⟩
                    have hne : v.val ≠ curV.val := by
                      intro heq
                      have hvEq : v = curU32 := UScalar.eq_of_val_eq (by omega)
                      subst hvEq
                      -- `curU32` is defined at `(rowNat, posNat)`, so cannot also be at `(b, k)` when `b ≠ rowNat`
                      have hbLt : b < 2 ^ 32 := by
                        have := (List.getElem?_eq_some_iff.mp hold).1; omega
                      have hkLt : k < 2 ^ 32 := by
                        have hplen := block_params_len_lt (hpwf.defsUnique edit.original edit.originalAt)
                          (hpwf.defsInBounds edit.original edit.originalAt) hvt (List.mem_of_getElem? hold)
                        have := (List.getElem?_eq_some_iff.mp hv).1; omega
                      let bU : U32 := mkU32 b
                      let kU : U32 := mkU32 k
                      have hbU : bU.val = b := mkU32_val hbLt
                      have hkU : kU.val = k := mkU32_val hkLt
                      have hdefV := hpd.param (row := bU) (index := kU) (hbU ▸ hold) (hkU ▸ hv)
                      have heqDef := Option.some.inj (hdsAt.symm.trans hdefV)
                      have hbUeq : mkU32 rowNat = bU := by injection heqDef
                      have hvalEq : (mkU32 rowNat).val = bU.val := congrArg UScalar.val hbUeq
                      rw [hrowU, hbU] at hvalEq
                      exact hbEq hvalEq.symm
                    exact ⟨v, hv, by omega, hphi⟩
            · cases hsiteEq
      · cases Result.ok_injective hstep
  · refine ⟨Nat.zero_le _, hblank.1, fun b oldBlk hold => ?_⟩
    obtain ⟨mask, hmaskAt, hmaskRep⟩ := hblank.2 b oldBlk hold
    refine ⟨mask, hmaskAt, by simp [hmaskRep], fun k => ?_⟩
    rw [hmaskRep, List.getElem?_replicate]
    constructor
    · intro h; split at h <;> cases h
    · rintro ⟨_, _, hlt, _⟩; simp at hlt

/-- Strengthened `Instruction` that also records on `.copied` that `source` did NOT trigger `.literal`. -/
inductive ExactInstruction (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet)
    (shadow : Specret.Values) (source : ssa.SsaInstr) : List ssa.SsaInstr → Prop where
  | copied :
      (∃ defs, opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) = ok defs) →
      (∀ defs result bits,
        opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) = ok defs →
        defs.len = 1#usize → defs.val[0]? = some result →
        UScalar.cast .Usize result < n →
        opt.util.BitSet.contains cf (UScalar.cast .Usize result) = ok true →
        kinds.val[result.val]? = some (.Lit bits) → False) →
      ExactInstruction n kinds cf shadow source [source]
  | literal {result raw bits} {defs : Specret.Values} :
      opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) = ok defs →
      defs.len = 1#usize → defs.val[0]? = some result →
      UScalar.cast .Usize result < n →
      opt.util.BitSet.contains cf (UScalar.cast .Usize result) = ok true →
      kinds.val[result.val]? = some (.Lit bits) →
      shadow.val[result.val]? = some raw →
      ExactInstruction n kinds cf shadow source [source, .ConstFloatBits raw bits]

inductive ExactInstructionsRewritten (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet)
    (shadow : Specret.Values) (old : Specret.Instructions) (boxes : List ssa.SsaInstr) :
    Nat → List ssa.SsaInstr → Prop where
  | initial : ExactInstructionsRewritten n kinds cf shadow old boxes 0 boxes
  | append {i out source emitted} :
      ExactInstructionsRewritten n kinds cf shadow old boxes i out →
      old.val[i]? = some source →
      ExactInstruction n kinds cf shadow source emitted →
      ExactInstructionsRewritten n kinds cf shadow old boxes (i + 1) (out ++ emitted)

private theorem exact_instruction_row {n i j : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old before after : Specret.Instructions}
    (run : opt.unbox.unbox_floats_loop2_loop1.body n kinds cf shadow old before i = ok (.cont (after, j))) :
    j.val = i.val + 1 ∧ ∃ source emitted, old.val[i.val]? = some source ∧
      ExactInstruction n kinds cf shadow source emitted ∧ after.val = before.val ++ emitted := by
  simp only [opt.unbox.unbox_floats_loop2_loop1.body, MergeBlocks.clone_instr, lift, bind_ok] at run
  split at run
  · obtain ⟨source, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨copied, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨defs, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, edit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨add1_ok _ _ inc, source, ?_⟩
    have keep (hnot : ∀ defs' result bits,
        opt.ir.instr_defs source (alloc.vec.Vec.new ssa.ValId) = ok defs' →
        defs'.len = 1#usize → defs'.val[0]? = some result →
        UScalar.cast .Usize result < n →
        opt.util.BitSet.contains cf (UScalar.cast .Usize result) = ok true →
        kinds.val[result.val]? = some (.Lit bits) → False)
        (same : ok copied = ok after) :
        ∃ emitted, old.val[i.val]? = some source ∧
          ExactInstruction n kinds cf shadow source emitted ∧ after.val = before.val ++ emitted := by
      cases Result.ok_injective same
      exact ⟨[source], Specret.read_row read, .copied ⟨defs, defined⟩ hnot, push_ok _ _ _ pushed⟩
    split at edit
    · rename_i one
      obtain ⟨result, indexed, edit⟩ := (bind_eq_ok _ _ _).mp edit
      split at edit
      · rename_i bounded
        obtain ⟨known, member, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases known <;> simp only [Bool.false_eq_true, ↓reduceIte] at edit
        · exact keep (fun defs' res' _ hdef' _ h0' _ hcf' _ => by
            cases Result.ok_injective (defined.symm.trans hdef')
            cases Option.some.inj ((Specret.read_row indexed).symm.trans h0')
            rw [member] at hcf'; cases Result.ok_injective hcf') edit
        obtain ⟨kind, classified, edit⟩ := (bind_eq_ok _ _ _).mp edit
        cases kind
        all_goals try solve
          | exact keep (fun defs' res' _ hdef' _ h0' _ _ hkind' => by
              cases Result.ok_injective (defined.symm.trans hdef')
              cases Option.some.inj ((Specret.read_row indexed).symm.trans h0')
              have h1 := Specret.read_row classified
              rw [cast_usize, hkind'] at h1; cases h1) edit
        obtain ⟨raw, shadowRead, emitted⟩ := (bind_eq_ok _ _ _).mp edit
        refine ⟨_, Specret.read_row read, .literal defined one (Specret.read_row indexed) bounded member
          (by simpa only [cast_usize] using Specret.read_row classified)
          (by simpa only [cast_usize] using Specret.read_row shadowRead), ?_⟩
        rw [push_ok _ _ _ emitted, push_ok _ _ _ pushed, List.append_assoc]
        rfl
      · rename_i unbounded
        exact keep (fun defs' res' _ hdef' _ h0' hlt' _ _ => by
          cases Result.ok_injective (defined.symm.trans hdef')
          cases Option.some.inj ((Specret.read_row indexed).symm.trans h0')
          exact unbounded hlt') edit
    · rename_i notOne
      exact keep (fun defs' _ _ hdef' hone' _ _ _ _ => by
        cases Result.ok_injective (defined.symm.trans hdef')
        exact notOne hone') edit
  · cases Result.ok_injective run

private theorem exact_rewrite_instructions {n : Usize} {kinds : Kinds} {cf : opt.util.BitSet}
    {shadow : Specret.Values} {old boxes out : Specret.Instructions}
    (run : opt.unbox.unbox_floats_loop2_loop1 n kinds cf shadow old boxes 0#usize = ok out) :
    ExactInstructionsRewritten n kinds cf shadow old boxes.val old.val.length out.val := by
  unfold opt.unbox.unbox_floats_loop2_loop1 at run
  refine loop_partial _ (fun (code, i) => i.val ≤ old.val.length ∧
      ExactInstructionsRewritten n kinds cf shadow old boxes.val i.val code.val)
    (fun code => ExactInstructionsRewritten n kinds cf shadow old boxes.val old.val.length code.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ run
  rintro ⟨code, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.unbox.unbox_floats_loop2_loop1.body, MergeBlocks.clone_instr, lift, bind_ok] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = old.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨next, j⟩ step
    obtain ⟨inc, _, _, read, shape, written⟩ := exact_instruction_row step
    have inside := (List.getElem?_eq_some_iff.mp read).1
    refine ⟨by omega, ?_⟩
    rw [inc, written]
    exact .append prior read shape

/-- Exact `BlockRewrite` with `ExactInstructionsRewritten`. -/
structure ExactBlockRewrite (n : Usize) (kinds : Kinds) (cf : opt.util.BitSet)
    (shadow : Specret.Values) (old new : ssa.SsaBlock) where
  boxes : Specret.Instructions
  parameters : Parameters n kinds cf shadow old.params old.params.val.length new.params.val boxes.val
  code : ExactInstructionsRewritten n kinds cf shadow old.instrs boxes.val old.instrs.val.length new.instrs.val
  label : new.id = old.id
  term : new.term = old.term

theorem exact_block_sweep {p q : ssa.SsaProgram} {fi : Usize}
    {facts updated : opt.facts.Facts} {count : U32}
    (edit : Unbox.Rewrite p q fi facts updated count) :
    Sweep (fun old new => Nonempty (ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow old new))
      edit.grown.blocks edit.grown.blocks.val.length edit.rewritten.val := by
  let edited := fun old new =>
    Nonempty (ExactBlockRewrite edit.original.val_types.len edit.kinds edit.certain edit.shadow old new)
  have hrun := edit.blocks
  unfold opt.unbox.unbox_floats_loop2 at hrun
  refine loop_partial _ (fun (rows, _, i) => i.val ≤ edit.grown.blocks.val.length ∧
      Sweep edited edit.grown.blocks i.val rows.val)
    (fun (rows, _) => Sweep edited edit.grown.blocks edit.grown.blocks.val.length rows.val)
    ?_ _ ⟨Nat.zero_le _, .initial⟩ _ hrun
  rintro ⟨rows, num, i⟩ ⟨within, prior⟩
  constructor
  · rintro ⟨out, result⟩ stop
    simp only [opt.unbox.unbox_floats_loop2.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i outside
      cases Result.ok_injective stop
      have complete : i.val = edit.grown.blocks.val.length := le_antisymm within (by simpa using outside)
      exact complete ▸ prior
  · rintro ⟨out, result, j⟩ step
    have hstep' := step
    simp only [opt.unbox.unbox_floats_loop2.body, core.mem.replace, MergeBlocks.clone_vals, bind_ok] at step
    split at step
    · obtain ⟨⟨old, _⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cleared, read, step⟩ := (bind_eq_ok _ _ _).mp step
      have same := Option.some.inj ((Specret.read_row read).symm.trans (Specret.written_row opened))
      subst cleared
      obtain ⟨⟨_, boxes, params⟩, picked, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨row, _⟩, opened₂, step⟩ := (bind_eq_ok _ _ _).mp step
      have same := Option.some.inj ((Specret.open_row opened₂).1.symm.trans (Specret.written_row opened))
      subst row
      obtain ⟨code, rewritten, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨row, _⟩, opened₃, step⟩ := (bind_eq_ok _ _ _).mp step
      have same := Option.some.inj ((Specret.open_row opened₃).1.symm.trans (Specret.written_row opened₂))
      subst row
      obtain ⟨_, inc, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have hinc := add1_ok _ _ inc
      have horig := (Specret.open_row opened).1
      have hinside : i.val < edit.grown.blocks.val.length := by
        by_contra hge
        have hstop : ¬ i < edit.grown.blocks.len := by simpa using hge
        simp [opt.unbox.unbox_floats_loop2.body, hstop] at hstep'
      obtain ⟨_, rfl⟩ := Specret.open_row opened
      obtain ⟨_, rfl⟩ := Specret.open_row opened₂
      obtain ⟨_, rfl⟩ := Specret.open_row opened₃
      refine ⟨by omega, ?_⟩
      rw [hinc]
      simp only [alloc.vec.Vec.set_val_eq, List.set_set]
      exact .advance prior horig ⟨⟨boxes, rewrite_parameters picked, exact_rewrite_instructions rewritten, rfl, rfl⟩⟩
    · cases Result.ok_injective step

end Structural

end BeamcProofs.Opt.Extracted.Unbox
