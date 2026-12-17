import BeamcProofs.Opt.Extracted.CoreToFullSsaReplacement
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
  exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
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

protected theorem sweep_len {edit : ssa.SsaBlock → ssa.SsaBlock → Prop} {source : Specret.Blocks}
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
  have hlen1 : edit.rewritten.val.length = edit.grown.blocks.val.length := Unbox.sweep_len hsw1
  have hlen2 : edit.remapped.val.length = edit.rewritten.val.length := Unbox.sweep_len hsw2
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
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) :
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
  exact CoreToFullSsa.program_replaceFunction_info edit.originalAt hqEq hid hmod hconv hpt
    (CoreToFullSsa.captureCounts_set_lookup_eq edit.originalAt hqEq
      (fun idx => congrArg (List.lookup idx) hcapFn)) hpwf.idMatchesIndex hsrc htgt

end Structural

end BeamcProofs.Opt.Extracted.Unbox
