import BeamcProofs.Opt.Extracted.BsmZeroCallback
import BeamcProofs.Opt.Extracted.BsmSoleUse
import BeamcProofs.Opt.Extracted.FactOperands

/-!
# Front A-13: Constructive `HoistFuncProjection`, `HoistExtProgramLayout`, & `HoistFuncStaticLayout`

This module constructively discharges the static side of Carbon #469 P2-2 directly from a production
`edit : Hoist before after facts next fi h` witness, `CoreToFullSsa.program`, `FailureRegion`,
`RewriteSubst`, and minimal pure-`before` SSA well-formedness (`HoistBeforeSsaWf`), keeping
**0 Rust edits / 0 `BeamcCore/**` edits / 0 `*Cbv` transitive dependencies**:

1. **Section 1 — Structural Preservation of `Hoist`**:
   - `emitted_struct`, `edgeRewrites_struct`, `hoist_struct` (metadata, `val_types` monotonicity,
     block count, block parameters, and header-prefix preservation),
   - `hoist_rest_alias` (via `RewriteSubst.apply_subst_rows` + `resolve_subst_idempotent`
     + `edit.substitution_slots`),
   - `hoist_failBlk_of_function` (derives `failBlkAt` and `failNoParams` directly from `CoreToFullSsa.function`),
   - `hoist_failure_reads_any` (derives `opt.bsm.reads_any before b edit.block.params.deref = ok false`
     for every `FailureReachable` block directly from `edit.failureCheck` + `clean_failure_region`).
2. **Section 2 — Constructive `HoistFuncProjection` & `HoistExtProgramLayout`**:
   - `hoistStatic_funcProjection`: derives `HoistFuncProjection source target edit` directly from
     `edit` + `CoreToFullSsa.function` + placement;
   - `hoistStatic_extProgramLayout`: derives `HoistExtProgramLayout source target edit` from
     `hoistStatic_funcProjection` + `hoist_rest_alias` + external program relocation witnesses.
3. **Section 3 — Failure-Region Disjointness, `EdgeRewrites` Block Classification, & Substitution Lemmas**:
   - `hoist_failure_instr_no_hdrParam` & `hoist_failure_term_no_hdrParam` (via `reads_any_sound`),
   - `edgeRewrites_classify` & `hoist_insertedHeader_eq` (exact classification of every block as
     plain predecessor with `Emitted` witness or untouched).
4. **Section 4 — Constructive `HoistFuncStaticLayout` & End-to-End Theorems**:
   - `HoistLinkCompat`, `HoistBeforeSsaWf`, `hoistStatic_layout`, `hoistStatic_wholeFunctionLink`,
     `hoistStatic_toLinked`, `hoistStatic_refines`, and `hoistStatic_semantic_refinement_ext`.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Lean Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok add1_ok)
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

local macro "bridge " field:ident : term =>
  pure (mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId)))

local macro "unfold_bridge " field:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident)

local macro "unfold_bridge_at " field:ident " at " h:ident : tactic =>
  let actual := mkIdent (mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (`BeamcProofs.Opt.Extracted.CoreToFullSsa ++ field.getId))
  `(tactic| unfold $actual:ident at $h:ident)

variable {World : Type}

/-! ### 1. Structural Preservation of `Hoist` (Zero External Assumptions) -/

/-- Each `Emitted` step preserves all function-header metadata, block count, block parameters,
monotonically extends `val_types` by appending `.Term`, and allocates `fresh` at `before.val_types.val.length`. -/
theorem emitted_struct {fi : Usize} {exit pred arm : U32} {position : Usize}
    {f g : ssa.SsaFunction} {fx gx : opt.facts.Facts} {input : ssa.ValId}
    (em : Emitted fi exit pred arm position f g fx gx input) :
    g.id = f.id ∧
    g.mod_atom = f.mod_atom ∧
    g.fun_atom = f.fun_atom ∧
    g.arity = f.arity ∧
    g.conv = f.conv ∧
    g.param_types = f.param_types ∧
    g.ret_types = f.ret_types ∧
    g.val_types.val = f.val_types.val ++ [.Term] ∧
    (f.val_types.val.length < 2 ^ 32 → em.fresh.val = f.val_types.val.length) ∧
    g.blocks.val.length = f.blocks.val.length ∧
    (∀ (b : Nat) (blk : ssa.SsaBlock), f.blocks.val[b]? = some blk →
      ∃ blk' : ssa.SsaBlock, g.blocks.val[b]? = some blk' ∧ blk'.params = blk.params ∧
        ∀ k < blk.instrs.val.length, blk'.instrs.val[k]? = blk.instrs.val[k]?) := by
  have hrun := em.allocated
  simp only [opt.rewrite.new_val, lift, bind_ok] at hrun
  obtain ⟨types, pushed, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  obtain ⟨_, _, hrun⟩ := (bind_eq_ok _ _ _).mp hrun
  have hres := Result.ok_injective hrun
  have hfreshEq : em.fresh = UScalar.cast .U32 f.val_types.len :=
    (congrArg (fun o : ssa.ValId × ssa.SsaFunction × opt.facts.Facts => o.1) hres).symm
  have hgrownEq : em.grown = { f with val_types := types } :=
    (congrArg (fun o : ssa.ValId × ssa.SsaFunction × opt.facts.Facts => o.2.1) hres).symm
  have hvtEq : em.grown.val_types.val = f.val_types.val ++ [.Term] := by
    rw [hgrownEq]; exact push_ok _ _ _ pushed
  have hfreshVal : f.val_types.val.length < 2 ^ 32 → em.fresh.val = f.val_types.val.length := by
    intro hbound
    rw [hfreshEq]
    have hlen : f.val_types.len.val = f.val_types.val.length := rfl
    have hlt : f.val_types.len.val < 2 ^ 32 := by rw [hlen]; exact hbound
    rw [← hlen]
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hlt
  have hfinal := em.final
  have hblkGrown : em.grown.blocks = f.blocks := by rw [hgrownEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfreshVal, ?_, ?_⟩
  · rw [hfinal, hgrownEq]
  · rw [hfinal, hgrownEq]
  · rw [hfinal, hgrownEq]
  · rw [hfinal, hgrownEq]
  · rw [hfinal, hgrownEq]
  · rw [hfinal, hgrownEq]
  · rw [hfinal, hgrownEq]
  · rw [hfinal]; exact hvtEq
  · rw [hfinal, alloc.vec.Vec.set_val_eq, List.length_set, em.written,
      alloc.vec.Vec.set_val_eq, List.length_set, hblkGrown]
  · intro b blk hblk
    have hlt : b < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hblk).1
    by_cases hEq : b = em.atPred.val
    · subst hEq
      have horigEq : em.original = blk := Option.some.inj (em.row.symm.trans (hblkGrown ▸ hblk))
      have hplaced := em.placed
      rw [← em.predIndex] at hplaced
      refine ⟨_, hplaced, by simp [horigEq], fun k hk => ?_⟩
      simp only [em.appended, horigEq]
      rw [List.getElem?_append_left hk]
    · have hget : g.blocks.val[b]? = some blk := by
        rw [hfinal, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hEq),
          em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hEq), hblkGrown, hblk]
      exact ⟨blk, hget, rfl, fun _ _ => rfl⟩

theorem edgeRewrites_struct {fi : Usize} {exit : U32} {p : Usize} {marks : Contexts} {es : Incoming}
    {f0 : ssa.SsaFunction} {fx0 : opt.facts.Facts} {n : Nat} {fn : ssa.SsaFunction} {fxn : opt.facts.Facts}
    (rew : EdgeRewrites fi exit p marks es f0 fx0 n fn fxn) :
    fn.id = f0.id ∧
    fn.mod_atom = f0.mod_atom ∧
    fn.fun_atom = f0.fun_atom ∧
    fn.arity = f0.arity ∧
    fn.conv = f0.conv ∧
    fn.param_types = f0.param_types ∧
    fn.ret_types = f0.ret_types ∧
    f0.val_types.val.length ≤ fn.val_types.val.length ∧
    (∀ (v : Nat) (ty : ssa.ValType), f0.val_types.val[v]? = some ty → fn.val_types.val[v]? = some ty) ∧
    fn.blocks.val.length = f0.blocks.val.length ∧
    (∀ (b : Nat) (blk : ssa.SsaBlock), f0.blocks.val[b]? = some blk →
      ∃ blk' : ssa.SsaBlock, fn.blocks.val[b]? = some blk' ∧ blk'.params = blk.params ∧
        ∀ k < blk.instrs.val.length, blk'.instrs.val[k]? = blk.instrs.val[k]?) := by
  induction rew with
  | start =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ h => h, rfl,
      fun _ blk h => ⟨blk, h, rfl, fun _ _ => rfl⟩⟩
  | advance _ _ step ih =>
    cases step with
    | existing _ _ => exact ih
    | insert _ _ hem =>
      obtain ⟨em⟩ := hem
      obtain ⟨hid, hmod, hfun, har, hconv, hpt, hrt, hvt, _, hblen, hblks⟩ := emitted_struct em
      obtain ⟨ihId, ihMod, ihFun, ihAr, ihConv, ihPt, ihRt, ihVtLen, ihVt, ihBlen, ihBlks⟩ := ih
      refine ⟨hid.trans ihId, hmod.trans ihMod, hfun.trans ihFun, har.trans ihAr,
        hconv.trans ihConv, hpt.trans ihPt, hrt.trans ihRt, ?_, ?_, hblen.trans ihBlen, ?_⟩
      · rw [hvt, List.length_append, List.length_singleton]; omega
      · intro v ty hv
        have hv1 := ihVt v ty hv
        have hlt : v < _ := (List.getElem?_eq_some_iff.mp hv1).1
        rw [hvt, List.getElem?_append_left hlt]
        exact hv1
      · intro b blk hblk
        obtain ⟨blk1, hblk1, hpar1, hins1⟩ := ihBlks b blk hblk
        obtain ⟨blk2, hblk2, hpar2, hins2⟩ := hblks b blk1 hblk1
        refine ⟨blk2, hblk2, hpar2.trans hpar1, fun k hk => ?_⟩
        have hk1 : k < blk1.instrs.val.length := by
          have := hins1 k hk
          rw [List.getElem?_eq_getElem hk] at this
          exact (List.getElem?_eq_some_iff.mp this).1
        exact (hins2 k hk1).trans (hins1 k hk)

theorem edgeRewrites_val_types_len_le {fi : Usize} {exit : U32} {p : Usize} {marks : Contexts} {es : Incoming}
    {f0 : ssa.SsaFunction} {fx0 : opt.facts.Facts} {n : Nat} {fn : ssa.SsaFunction} {fxn : opt.facts.Facts}
    (rew : EdgeRewrites fi exit p marks es f0 fx0 n fn fxn) :
    fn.val_types.val.length ≤ f0.val_types.val.length + n := by
  induction rew with
  | start => simp
  | advance _ _ step ih =>
    cases step with
    | existing _ _ => omega
    | insert _ _ hem =>
      obtain ⟨em⟩ := hem
      have hvt := (emitted_struct em).2.2.2.2.2.2.2.1
      rw [hvt, List.length_append, List.length_singleton]
      omega

theorem hoist_val_types_len_le {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) :
    after.val_types.val.length ≤ before.val_types.val.length + edit.incoming.val.length ∧
    edit.substitution.val.length ≤ before.val_types.val.length + edit.incoming.val.length := by
  have hlenIns : edit.inserted.val_types.val.length ≤ before.val_types.val.length + edit.incoming.val.length :=
    edgeRewrites_val_types_len_le edit.emitted
  have hvt1 := congrArg (fun f : ssa.SsaFunction => f.val_types) (RewriteSubst.apply_subst_rows edit.substituted).2.1
  have hvt2 := congrArg (fun f : ssa.SsaFunction => f.val_types) edit.preparedEq
  have hvtAfter : after.val_types = edit.inserted.val_types := hvt1.trans hvt2
  have hsubLen : edit.substitution.val.length = edit.inserted.val_types.val.length := by
    have hrun := edit.identity
    unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at hrun
    have hloop : ∀ (cur : Specret.Values) (k : Usize),
        cur.val.length = k.val → k.val ≤ edit.inserted.val_types.val.length →
        ∀ out, opt.rewrite.identity_subst_loop edit.inserted.val_types.len cur k = ok out →
          out.val.length = edit.inserted.val_types.val.length := by
      intro cur k hck hkle out hloopRun
      unfold opt.rewrite.identity_subst_loop at hloopRun
      refine loop_partial _
        (fun st : Specret.Values × Usize =>
          st.1.val.length = st.2.val ∧ st.2.val ≤ edit.inserted.val_types.val.length)
        (fun res => res.val.length = edit.inserted.val_types.val.length)
        ?_ (cur, k) ⟨hck, hkle⟩ out hloopRun
      rintro ⟨v, i⟩ ⟨hvi, hile⟩
      dsimp only at hvi hile
      constructor
      · intro res hstop
        simp only [opt.rewrite.identity_subst_loop.body] at hstop
        split at hstop
        · simp [bind_eq_ok] at hstop
        · rename_i hge
          cases Result.ok_injective hstop
          have hge' : edit.inserted.val_types.val.length ≤ i.val := by scalar_tac
          omega
      · rintro ⟨nv, ni⟩ hstep
        simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at hstep
        split at hstep
        · rename_i hlt
          obtain ⟨v1, hpush, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          obtain ⟨i1, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
          cases Result.ok_injective hstep
          have hlt' : i.val < edit.inserted.val_types.val.length := by scalar_tac
          rw [push_ok _ _ _ hpush, List.length_append, List.length_singleton, add1_ok _ _ hinc]
          exact ⟨by omega, by omega⟩
        · cases Result.ok_injective hstep
    exact hloop (alloc.vec.Vec.new ssa.ValId) 0#usize rfl (Nat.zero_le _) edit.substitution hrun
  exact ⟨hvtAfter ▸ hlenIns, hsubLen ▸ hlenIns⟩

/-- Full metadata, value-type monotonicity, block count, block parameter, and header-prefix
preservation for any production `edit : Hoist before after facts next fi h`. -/
theorem hoist_struct {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) :
    after.id = before.id ∧
    after.mod_atom = before.mod_atom ∧
    after.fun_atom = before.fun_atom ∧
    after.arity = before.arity ∧
    after.conv = before.conv ∧
    after.param_types = before.param_types ∧
    after.ret_types = before.ret_types ∧
    before.val_types.val.length ≤ after.val_types.val.length ∧
    (∀ (v : ssa.ValId) ty, before.val_types.val[v.val]? = some ty → after.val_types.val[v.val]? = some ty) ∧
    after.blocks.val.length = before.blocks.val.length ∧
    (∀ (b : Nat) (blkS : ssa.SsaBlock), before.blocks.val[b]? = some blkS →
      ∃ blkT, after.blocks.val[b]? = some blkT ∧ blkT.params = blkS.params) ∧
    (∀ k < edit.index.val, edit.insertedHeader.instrs.val[k]? = edit.block.instrs.val[k]?) := by
  obtain ⟨hid, hmod, hfun, har, hconv, hpt, hrt, hvtLen, hvt, hblen, hblks⟩ :=
    edgeRewrites_struct edit.emitted
  obtain ⟨_, hsubstMeta, hsubstLen, hsubstRows⟩ := RewriteSubst.apply_subst_rows edit.substituted
  have hprepMeta : edit.prepared.id = edit.inserted.id ∧
      edit.prepared.mod_atom = edit.inserted.mod_atom ∧
      edit.prepared.fun_atom = edit.inserted.fun_atom ∧
      edit.prepared.arity = edit.inserted.arity ∧
      edit.prepared.conv = edit.inserted.conv ∧
      edit.prepared.param_types = edit.inserted.param_types ∧
      edit.prepared.ret_types = edit.inserted.ret_types ∧
      edit.prepared.val_types = edit.inserted.val_types := by
    rw [edit.preparedEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hprepBlen : edit.prepared.blocks.val.length = edit.inserted.blocks.val.length := by
    rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.length_set, edit.clearHeader,
      alloc.vec.Vec.set_val_eq, List.length_set]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsubstMeta]; exact hprepMeta.1.trans hid
  · rw [hsubstMeta]; exact hprepMeta.2.1.trans hmod
  · rw [hsubstMeta]; exact hprepMeta.2.2.1.trans hfun
  · rw [hsubstMeta]; exact hprepMeta.2.2.2.1.trans har
  · rw [hsubstMeta]; exact hprepMeta.2.2.2.2.1.trans hconv
  · rw [hsubstMeta]; exact hprepMeta.2.2.2.2.2.1.trans hpt
  · rw [hsubstMeta]; exact hprepMeta.2.2.2.2.2.2.1.trans hrt
  · rw [hsubstMeta, hprepMeta.2.2.2.2.2.2.2]; exact hvtLen
  · intro v ty hv; rw [hsubstMeta, hprepMeta.2.2.2.2.2.2.2]; exact hvt v.val ty hv
  · exact hsubstLen.symm.trans (hprepBlen.trans hblen)
  · intro b blkS hblkS
    obtain ⟨blkIns, hblkIns, hparIns, _⟩ := hblks b blkS hblkS
    by_cases hbh : b = h.val
    · subst hbh
      have hclrLt : h.val < edit.cleared.val.length := (List.getElem?_eq_some_iff.mp edit.reopened).1
      have hprepH : edit.prepared.blocks.val[h.val]? = some { edit.emptyHeader with instrs := edit.trimmed } := by
        rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hclrLt]
      obtain ⟨blkT, hblkT, _, hparT, _, _⟩ := hsubstRows h.val _ hprepH
      have hempty : edit.emptyHeader = { edit.insertedHeader with instrs := alloc.vec.Vec.new ssa.SsaInstr } := by
        have hre := edit.reopened
        have hinsLt : h.val < edit.inserted.blocks.val.length :=
          (List.getElem?_eq_some_iff.mp edit.beforeRemoval).1
        rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hinsLt] at hre
        exact (Option.some.inj hre).symm
      have hinsEq : edit.insertedHeader = blkIns :=
        Option.some.inj (edit.beforeRemoval.symm.trans hblkIns)
      refine ⟨blkT, hblkT, ?_⟩
      rw [hparT, hempty, hinsEq]
      exact hparIns
    · have hprepB : edit.prepared.blocks.val[b]? = some blkIns := by
        rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh),
          edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh), hblkIns]
      obtain ⟨blkT, hblkT, _, hparT, _, _⟩ := hsubstRows b blkIns hprepB
      exact ⟨blkT, hblkT, hparT.trans hparIns⟩
  · intro k hk
    obtain ⟨blkIns, hblkIns, _, hinsEq⟩ := hblks h.val edit.block edit.atHeader
    have hinsHeader : edit.insertedHeader = blkIns :=
      Option.some.inj (edit.beforeRemoval.symm.trans hblkIns)
    have hidxLt : edit.index.val < edit.block.instrs.val.length :=
      (List.getElem?_eq_some_iff.mp edit.start).1
    rw [hinsHeader]
    exact hinsEq k (Nat.lt_trans hk hidxLt)

private theorem resolve_path_fixed {s : Slice ssa.ValId} {n steps : Usize} {start finish : ssa.ValId}
    (hfixed : ∀ target, s.val[start.val]? = some target → target = start)
    (run : opt.rewrite.resolve_subst_loop0_loop0 s n start steps = ok finish) :
    finish = start := by
  unfold opt.rewrite.resolve_subst_loop0_loop0 at run
  refine loop_partial _ (fun state : ssa.ValId × Usize => state.1 = start)
    (fun result => result = start) ?_ (start, steps) rfl finish run
  rintro ⟨current, used⟩ hcur
  dsimp only at hcur
  subst current
  have stepCase : ∀ result, opt.rewrite.resolve_subst_loop0_loop0.body s n start used = ok result →
      match result with
      | .done value => value = start
      | .cont (value, _) => value = start := by
    intro result step
    simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨allowed, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases allowed <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
      · cases Result.ok_injective step; rfl
      · split at step
        · obtain ⟨replacement, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          obtain ⟨_, readAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
          have entry : s.val[(UScalar.cast .Usize start).val]? = some replacement := by simp [readAt]
          rw [cast_usize] at entry
          exact hfixed replacement entry
        · cases Result.ok_injective step; rfl
    · cases Result.ok_injective step; rfl
  exact ⟨fun x h => stepCase (.done x) h, fun x h => stepCase (.cont x) h⟩

private theorem resolve_subst_idempotent {table resolved : Slice ssa.ValId}
    (hidem : ∀ (i : Nat) (x : ssa.ValId), table.val[i]? = some x →
      ∀ y, table.val[x.val]? = some y → y = x)
    (run : opt.rewrite.resolve_subst table = ok resolved) :
    resolved = table := by
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  refine loop_partial _ (fun state : Slice ssa.ValId × Usize => state.1 = table)
    (fun result => result = table) ?_ _ rfl resolved run
  rintro ⟨current, i⟩ hcur
  dsimp only at hcur
  subst current
  constructor
  · intro result stopped
    simp only [opt.rewrite.resolve_subst_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped; rfl
  · intro next advance
    simp only [opt.rewrite.resolve_subst_loop0.body] at advance
    split at advance
    · obtain ⟨start, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨finish, follow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨updated, update, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨inside, selected⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      have hstartAt : table.val[i.val]? = some start := by
        rw [List.getElem?_eq_getElem inside, selected]
      have hfinEq : finish = start :=
        resolve_path_fixed (hidem i.val start hstartAt) follow
      obtain ⟨newTable, stored, set⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.update_spec table i finish inside)
      have sameTable : updated = table.set i finish :=
        (Result.ok_injective (update.symm.trans stored)).trans set
      rw [sameTable, hfinEq]
      dsimp only
      have hval : (table.set i start).val = table.val := by
        rw [Slice.set_val_eq]
        simp [selected]
      ext : 1
      exact hval
    · cases Result.ok_injective advance

/-- Constructively derives `edit.rest = (edit.substitution.set (UScalar.cast .Usize edit.result) edit.parameter).slice`,
whence `edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter` and
`∀ id ≠ edit.result, edit.rest.val[id.val]?.getD id = id` (requires only `edit.parameter ≠ edit.result`
and `edit.substitution.val.length ≤ U32.max`). -/
theorem hoist_rest_alias {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hparamNeRes : edit.parameter ≠ edit.result)
    (hsubBound : edit.substitution.val.length < 2 ^ 32) :
    edit.rest.val[edit.result.val]?.getD edit.result = edit.parameter ∧
    ∀ id, id ≠ edit.result → edit.rest.val[id.val]?.getD id = id := by
  obtain ⟨hresolve, _⟩ := RewriteSubst.apply_subst_rows edit.substituted
  obtain ⟨hresSlot, hotherSlot⟩ := edit.substitution_slots
  let tbl := edit.substitution.set (UScalar.cast .Usize edit.result) edit.parameter
  have hidem : ∀ (i : Nat) (x : ssa.ValId), tbl.slice.val[i]? = some x →
      ∀ y, tbl.slice.val[x.val]? = some y → y = x := by
    intro i x hx y hy
    have hlt : i < edit.substitution.val.length := by
      have h1 := (List.getElem?_eq_some_iff.mp hx).1
      have h2 : tbl.slice.val.length = edit.substitution.val.length := by
        change tbl.val.length = edit.substitution.val.length
        simp [tbl, alloc.vec.Vec.set_val_eq]
      omega
    have hxNeRes : x ≠ edit.result := by
      by_cases hi : i = edit.result.val
      · subst hi
        have hEq : x = edit.parameter := Option.some.inj (hx.symm.trans hresSlot)
        exact hEq ▸ hparamNeRes
      · have hslot : tbl.val[i]? = edit.substitution.val[i]? := by
          simp only [tbl, alloc.vec.Vec.set_val_eq, cast_usize]
          exact List.getElem?_set_ne (Ne.symm hi)
        have hx' : edit.substitution.val[i]? = some x := hslot.symm.trans hx
        have hiU32 : i < 2 ^ 32 := Nat.lt_trans hlt hsubBound
        let iId : ssa.ValId := UScalar.ofNatCore i hiU32
        have hiVal : iId.val = i := rfl
        have hxId : x = iId :=
          FullPassSound.Gvn.production_initial_alias_lookup edit.identity (source := iId) (by simpa [hiVal] using hx')
        intro hEq
        exact hi (hiVal.symm.trans (congrArg UScalar.val (hxId.symm.trans hEq)))
    exact hotherSlot x y hxNeRes hy
  have hrestEq : edit.rest = tbl.slice := resolve_subst_idempotent hidem hresolve
  rw [hrestEq]
  refine ⟨?_, ?_⟩
  · change tbl.val[edit.result.val]?.getD edit.result = edit.parameter
    rw [hresSlot]; rfl
  · intro id hne
    change tbl.val[id.val]?.getD id = id
    cases hget : tbl.val[id.val]? with
    | none => rfl
    | some rep => exact hotherSlot id rep hne hget

private theorem list_mapM_mem {α β : Type} (encode : α → Option β)
    {rows : List α} {output : List β} (run : rows.mapM encode = some output)
    {row : α} (member : row ∈ rows) : ∃ word, encode row = some word := by
  induction rows generalizing output with
  | nil => simp at member
  | cons first tail ih =>
    cases head : encode first with
    | none => simp [List.mapM_cons, head] at run
    | some word =>
      cases rest : tail.mapM encode with
      | none => simp [List.mapM_cons, head, rest] at run
      | some tailWords =>
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨word, head⟩
        · exact ih rest later

/-- Directly derives `failBlk` and `failBlk.params.val = []` from `CoreToFullSsa.function before ... = some arrS`
(since `edit.block.instrs[edit.index]` is `.BsStartMatch ... (some edit.fail)`, whose `CoreToFullSsa.continuation`
only succeeds when `failBlk.params.val = []`!). -/
theorem hoist_failBlk_of_function {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore : Nat} {localBefore : ssa.FuncId → Option Nat} {linkBefore : CoreToFullSsa.Link}
    {arrS : Array Block}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS) :
    ∃ failBlk, before.blocks.val[edit.fail.val]? = some failBlk ∧ failBlk.params.val = [] := by
  unfold CoreToFullSsa.function at hfuncS
  cases hentry : before.blocks.val.head? with
  | none => rw [hentry] at hfuncS; cases hfuncS
  | some entryBlk =>
    simp only [hentry] at hfuncS
    cases hblks : before.blocks.val.mapM (fun b =>
        CoreToFullSsa.block before baseBefore entryBlk.params.val localBefore b linkBefore) with
    | none => simp [hblks] at hfuncS
    | some _ =>
      have hmemBlk : edit.block ∈ before.blocks.val := List.mem_of_getElem? edit.atHeader
      obtain ⟨_, hblkRun⟩ := list_mapM_mem _ hblks hmemBlk
      unfold CoreToFullSsa.block at hblkRun
      cases hinsM : edit.block.instrs.val.mapM (fun ins =>
          CoreToFullSsa.instr before baseBefore entryBlk.params.val ins linkBefore) with
      | none => simp [hinsM] at hblkRun
      | some _ =>
        have hmemStart : (.Prim edit.dsts .BsStartMatch edit.args (some edit.fail)) ∈ edit.block.instrs.val :=
          List.mem_of_getElem? edit.start
        obtain ⟨_, hinsRun⟩ := list_mapM_mem _ hinsM hmemStart
        unfold CoreToFullSsa.instr at hinsRun
        simp only [CoreToFullSsa.prim] at hinsRun
        unfold_bridge_at continuation at hinsRun
        cases hfailAt : before.blocks.val[edit.fail.val]? with
        | none =>
          simp [hfailAt] at hinsRun
        | some failBlk =>
          cases hpar : failBlk.params.val with
          | nil => exact ⟨failBlk, rfl, hpar⟩
          | cons _ _ =>
            simp [hfailAt, hpar] at hinsRun

/-- Directly derives `opt.bsm.reads_any before b edit.block.params.deref = ok false` (and thus
`NoRead edit.block.params.deref all` from `reads_any_sound`) for EVERY `FailureReachable` block `b`,
with ZERO external assumptions! -/
theorem hoist_failure_reads_any {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) {b : Usize}
    (hreach : FailureReachable before h (UScalar.cast .Usize edit.fail) b) :
    opt.bsm.reads_any before b edit.block.params.deref = ok false := by
  obtain ⟨reg⟩ := clean_failure_region edit.failureCheck
  exact reg.clean hreach

/-! ### 2. Constructive `HoistFuncProjection` & `HoistExtProgramLayout` -/

/-- **Constructive `HoistFuncProjection` (`hoistStatic_funcProjection`):**
Builds `HoistFuncProjection source target edit` directly from `edit : Hoist`, `CoreToFullSsa.function`,
and placement at `before.mod_atom.val` — deriving `entryS`, `entryT`, `failBlkAt`, `failNoParams`,
`mapRes`, `valTypesMono`, `blkParamsEq`, and `headerPrefixInstrEq` with ZERO redundant hypotheses! -/
noncomputable def hoistStatic_funcProjection {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {baseBefore baseAfter : Nat}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {arrS arrT : Array Block}
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size),
      (source.blocks before.mod_atom.val)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size),
      (target.blocks before.mod_atom.val)[baseAfter + off]? = some (arrT[off]'hoff))
    (hlitEq : ∀ id, linkAfter.literal id = linkBefore.literal id)
    (hparamNeRes : edit.parameter ≠ edit.result)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32) :
    HoistFuncProjection source target edit := by
  have hentryS_ex : ∃ entryBlkS, before.blocks.val.head? = some entryBlkS := by
    unfold CoreToFullSsa.function at hfuncS
    cases h0 : before.blocks.val.head? with
    | none => rw [h0] at hfuncS; cases hfuncS
    | some e => exact ⟨e, rfl⟩
  have hentryT_ex : ∃ entryBlkT, after.blocks.val.head? = some entryBlkT := by
    unfold CoreToFullSsa.function at hfuncT
    cases h0 : after.blocks.val.head? with
    | none => rw [h0] at hfuncT; cases hfuncT
    | some e => exact ⟨e, rfl⟩
  have hfail_ex := hoist_failBlk_of_function edit hfuncS
  have hstruct := hoist_struct edit
  have hsubBound : edit.substitution.val.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (hoist_val_types_len_le edit).2 hvtBound
  have halias := hoist_rest_alias edit hparamNeRes hsubBound
  exact {
    modAtom := before.mod_atom.val
    modAtomEq := rfl
    baseBefore := baseBefore
    baseAfter := baseAfter
    localBefore := localBefore
    localAfter := localAfter
    linkBefore := linkBefore
    linkAfter := linkAfter
    arrS := arrS
    arrT := arrT
    entryBlkS := Classical.choose hentryS_ex
    entryBlkT := Classical.choose hentryT_ex
    failBlk := Classical.choose hfail_ex
    funcS := hfuncS
    funcT := hfuncT
    placedS := hplacedS
    placedT := hplacedT
    entryS := Classical.choose_spec hentryS_ex
    entryT := Classical.choose_spec hentryT_ex
    failBlkAt := (Classical.choose_spec hfail_ex).1
    failNoParams := (Classical.choose_spec hfail_ex).2
    mapRes := halias.1
    valTypesMono := hstruct.2.2.2.2.2.2.2.2.1
    literalEq := hlitEq
    blkParamsEq := fun dst dstBlkS hdstS => hstruct.2.2.2.2.2.2.2.2.2.2.1 dst.val dstBlkS hdstS
    headerPrefixInstrEq := hstruct.2.2.2.2.2.2.2.2.2.2.2
  }

/-- **Constructive `HoistExtProgramLayout` Builder (`hoistStatic_extProgramLayout`):**
Constructively instantiates `HoistExtProgramLayout` from `hoistStatic_funcProjection` +
`hoist_rest_alias` + the natural program-level export/closure/block relocation witnesses
(automatically eliminating `proj` and `restOther`!). -/
noncomputable def hoistStatic_extProgramLayout {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {sourceCore targetCore : ssa.SsaProgram} {external : Exports}
    {baseBefore baseAfter : Nat}
    {localBefore localAfter : ssa.FuncId → Option Nat}
    {linkBefore linkAfter : CoreToFullSsa.Link}
    {arrS arrT : Array Block}
    (hsrcFn : sourceCore.functions.val[fi.val]? = some before)
    (htgtFn : targetCore.functions.val[fi.val]? = some after)
    (hsrcProj : CoreToFullSsa.program sourceCore external = some source)
    (htgtProj : CoreToFullSsa.program targetCore external = some target)
    (hfuncS : CoreToFullSsa.function before baseBefore localBefore linkBefore = some arrS)
    (hfuncT : CoreToFullSsa.function after baseAfter localAfter linkAfter = some arrT)
    (hplacedS : ∀ off (hoff : off < arrS.size),
      (source.blocks before.mod_atom.val)[baseBefore + off]? = some (arrS[off]'hoff))
    (hplacedT : ∀ off (hoff : off < arrT.size),
      (target.blocks before.mod_atom.val)[baseAfter + off]? = some (arrT[off]'hoff))
    (hlitEq : ∀ id, linkAfter.literal id = linkBefore.literal id)
    (hparamNeRes : edit.parameter ≠ edit.result)
    (hvtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32)
    (hresNotInEntry : ∀ entryBlkS, before.blocks.val.head? = some entryBlkS → edit.result ∉ entryBlkS.params.val)
    (hparamNotInEntry : ∀ entryBlkS, before.blocks.val.head? = some entryBlkS → edit.parameter ∉ entryBlkS.params.val)
    (hexportsRel : ∀ entryBlkS, before.blocks.val.head? = some entryBlkS → ∀ (m n a : Nat),
      (source.exports m n a = .builtin ↔ target.exports m n a = .builtin) ∧
      (source.exports m n a = .undefined ↔ target.exports m n a = .undefined) ∧
      (∀ sp, source.exports m n a = .function sp →
        ∃ tp, target.exports m n a = .function tp ∧
          HoistCallTargetRel before.mod_atom.val baseBefore baseAfter
            arrS.size arrT.size entryBlkS.params.val.length m sp tp a) ∧
      (∀ tp, target.exports m n a = .function tp → ∃ sp, source.exports m n a = .function sp))
    (hfunsRel : ∀ entryBlkS, before.blocks.val.head? = some entryBlkS →
      ∀ (m idx : Nat) (te : LocalFunEntry),
        target.funs m idx = some te →
        ∃ se : LocalFunEntry,
          source.funs m idx = some se ∧
          se.signature = te.signature ∧
          HoistCallTargetRel before.mod_atom.val baseBefore baseAfter
            arrS.size arrT.size entryBlkS.params.val.length
            m se.pc te.pc (te.signature.arity + te.signature.captures))
    (hextBlockRel : ∀ entryBlkS, before.blocks.val.head? = some entryBlkS →
      ∀ (pS pT : Point),
        (hoistExtRelocation before.mod_atom.val baseBefore baseAfter arrS.size arrT.size).points pS pT →
        (target.blocks pT.modAtom)[pT.pc]? = none ∨
        ∃ blkS blkT,
          (source.blocks pS.modAtom)[pS.pc]? = some blkS ∧
          (target.blocks pT.modAtom)[pT.pc]? = some blkT ∧
          HoistRelocatedBlock before.mod_atom.val baseBefore baseAfter
            arrS.size arrT.size entryBlkS.params.val.length pS pT blkS blkT) :
    HoistExtProgramLayout source target edit :=
  let proj := hoistStatic_funcProjection edit hfuncS hfuncT hplacedS hplacedT hlitEq hparamNeRes hvtBound
  { sourceCore := sourceCore
    targetCore := targetCore
    sourceFunction := hsrcFn
    targetFunction := htgtFn
    external := external
    sourceProjection := hsrcProj
    targetProjection := htgtProj
    proj := proj
    restOther := (hoist_rest_alias edit hparamNeRes
      (Nat.lt_of_le_of_lt (hoist_val_types_len_le edit).2 hvtBound)).2
    resNotInEntry := hresNotInEntry proj.entryBlkS proj.entryS
    paramNotInEntry := hparamNotInEntry proj.entryBlkS proj.entryS
    exportsRel := hexportsRel proj.entryBlkS proj.entryS
    funsRel := hfunsRel proj.entryBlkS proj.entryS
    extBlockRel := hextBlockRel proj.entryBlkS proj.entryS }

/-! ### 3. Failure-Region Use Disjointness, `EdgeRewrites` Classification, & Substitution Lemmas -/

/-- `opt.ir.instr_uses ins acc` appends the exact same values to `acc` as `opt.ir.instr_uses ins (Vec.new)`. -/
private theorem instr_uses_append {ins : ssa.SsaInstr} {acc out us : Specret.Values}
    (hacc : opt.ir.instr_uses ins acc = ok out)
    (hnew : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us) :
    out.val = acc.val ++ us.val := by
  cases ins <;> simp only [opt.ir.instr_uses] at hacc hnew
  all_goals try solve | (
    cases Result.ok_injective hacc; cases Result.ok_injective hnew
    simp [alloc.vec.Vec.new])
  all_goals try solve | (
    rw [push_ok _ _ _ hacc, push_ok _ _ _ hnew]; simp [alloc.vec.Vec.new])
  all_goals try solve | (
    obtain ⟨_, h1, h2⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, g2⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [push_ok _ _ _ h2, push_ok _ _ _ h1, push_ok _ _ _ g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new])
  all_goals try solve | (
    rw [FactOperands.append_uses hacc, FactOperands.append_uses hnew]
    simp [alloc.vec.Vec.new])
  case CallApply =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, hnew⟩ := (bind_eq_ok _ _ _).mp hnew
    obtain ⟨_, g2, g3⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [FactOperands.append_uses h3, push_ok _ _ _ h2, push_ok _ _ _ h1,
      FactOperands.append_uses g3, push_ok _ _ _ g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new]
  case RecvWait timeout _ =>
    cases timeout with
    | none =>
      cases Result.ok_injective hacc; cases Result.ok_injective hnew
      simp [alloc.vec.Vec.new]
    | some _ =>
      rw [push_ok _ _ _ hacc, push_ok _ _ _ hnew]; simp [alloc.vec.Vec.new]
  case CallFun =>
    obtain ⟨_, h1, h2⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, g2⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [FactOperands.append_uses h2, push_ok _ _ _ h1,
      FactOperands.append_uses g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new]

/-- Every element of `acc` is preserved as a prefix by `opt.ir.instr_uses ins acc`. -/
private theorem instr_uses_prefix {ins : ssa.SsaInstr} {acc out : Specret.Values}
    (hacc : opt.ir.instr_uses ins acc = ok out) :
    ∀ u ∈ acc.val, u ∈ out.val := by
  intro u hu
  cases ins <;> simp only [opt.ir.instr_uses] at hacc
  all_goals try solve | (cases Result.ok_injective hacc; exact hu)
  all_goals try solve | (rw [push_ok _ _ _ hacc]; exact List.mem_append_left _ hu)
  all_goals try solve | (
    obtain ⟨_, h1, h2⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [push_ok _ _ _ h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ hu))
  all_goals try solve | (rw [FactOperands.append_uses hacc]; exact List.mem_append_left _ hu)
  case CallApply =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [FactOperands.append_uses h3, push_ok _ _ _ h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))
  case RecvWait timeout _ =>
    cases timeout with
    | none => cases Result.ok_injective hacc; exact hu
    | some _ => rw [push_ok _ _ _ hacc]; exact List.mem_append_left _ hu
  case CallFun =>
    obtain ⟨_, h1, h2⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [FactOperands.append_uses h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ hu)

private theorem term_uses_loop_append {cases : alloc.vec.Vec ssa.SwitchCase}
    {acc out : Specret.Values}
    (hrun : opt.ir.term_uses_loop cases acc 0#usize = ok out) :
    out.val = acc.val ++ cases.val.flatMap (·.args.val) := by
  let expected := acc.val ++ cases.val.flatMap (·.args.val)
  unfold opt.ir.term_uses_loop at hrun
  refine loop_partial _
    (fun st : Specret.Values × Usize =>
      st.1.val ++ (cases.val.drop st.2.val).flatMap (·.args.val) = expected)
    (fun res => res.val = expected) ?_ _ (by simp [expected]) _ hrun
  rintro ⟨cur, k⟩ hinv
  constructor
  · intro res hstop
    simp only [opt.ir.term_uses_loop.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : cases.val.length ≤ k.val := by simpa using hge
      simpa only [List.drop_eq_nil_of_le hlen, List.flatMap_nil, List.append_nil] using hinv
  · intro nxt hstep
    simp only [opt.ir.term_uses_loop.body] at hstep
    split at hstep
    · simp only [bind_eq_ok] at hstep
      obtain ⟨sc, hread, pushed, hpush, nk, hinc, hstep⟩ := hstep
      cases Result.ok_injective hstep
      obtain ⟨inside, hsc⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hread
      change pushed.val ++ (cases.val.drop nk.val).flatMap (·.args.val) = expected
      rw [FactOperands.append_uses hpush, BeamcProofs.Ssa.deref_val, add1_ok _ _ hinc, List.append_assoc]
      rw [List.drop_eq_getElem_cons inside, ← hsc] at hinv
      exact hinv
    · cases Result.ok_injective hstep

/-- `opt.ir.term_uses tm acc` appends the exact same values to `acc` as `opt.ir.term_uses tm (Vec.new)`. -/
private theorem term_uses_append {tm : ssa.SsaTerm} {acc out us : Specret.Values}
    (hacc : opt.ir.term_uses tm acc = ok out)
    (hnew : opt.ir.term_uses tm (alloc.vec.Vec.new ssa.ValId) = ok us) :
    out.val = acc.val ++ us.val := by
  cases tm <;> simp only [opt.ir.term_uses] at hacc hnew
  all_goals try (
    cases Result.ok_injective hacc; cases Result.ok_injective hnew
    simp [alloc.vec.Vec.new])
  all_goals try (
    rw [push_ok _ _ _ hacc, push_ok _ _ _ hnew]; simp [alloc.vec.Vec.new])
  all_goals try (
    rw [FactOperands.append_uses hacc, FactOperands.append_uses hnew]
    simp [alloc.vec.Vec.new])
  case Branch =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, hnew⟩ := (bind_eq_ok _ _ _).mp hnew
    obtain ⟨_, g2, g3⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [FactOperands.append_uses h3, FactOperands.append_uses h2, push_ok _ _ _ h1,
      FactOperands.append_uses g3, FactOperands.append_uses g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new]
  case Switch =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, hnew⟩ := (bind_eq_ok _ _ _).mp hnew
    obtain ⟨_, g2, g3⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [FactOperands.append_uses h3, term_uses_loop_append h2, push_ok _ _ _ h1,
      FactOperands.append_uses g3, term_uses_loop_append g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new]
  case TailCallApply =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, hnew⟩ := (bind_eq_ok _ _ _).mp hnew
    obtain ⟨_, g2, g3⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [FactOperands.append_uses h3, push_ok _ _ _ h2, push_ok _ _ _ h1,
      FactOperands.append_uses g3, push_ok _ _ _ g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new]
  case TailCallFun =>
    obtain ⟨_, h1, h2⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, g1, g2⟩ := (bind_eq_ok _ _ _).mp hnew
    rw [FactOperands.append_uses h2, push_ok _ _ _ h1,
      FactOperands.append_uses g2, push_ok _ _ _ g1]
    simp [alloc.vec.Vec.new]

/-- Every element of `acc` is preserved in `opt.ir.term_uses tm acc`. -/
private theorem term_uses_prefix {tm : ssa.SsaTerm} {acc out : Specret.Values}
    (hacc : opt.ir.term_uses tm acc = ok out) :
    ∀ u ∈ acc.val, u ∈ out.val := by
  intro u hu
  cases tm <;> simp only [opt.ir.term_uses] at hacc
  all_goals try (cases Result.ok_injective hacc; exact hu)
  all_goals try (rw [push_ok _ _ _ hacc]; exact List.mem_append_left _ hu)
  all_goals try (rw [FactOperands.append_uses hacc]; exact List.mem_append_left _ hu)
  case Branch =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [FactOperands.append_uses h3, FactOperands.append_uses h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))
  case Switch =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [FactOperands.append_uses h3, term_uses_loop_append h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))
  case TailCallApply =>
    obtain ⟨_, h1, hacc⟩ := (bind_eq_ok _ _ _).mp hacc
    obtain ⟨_, h2, h3⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [FactOperands.append_uses h3, push_ok _ _ _ h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu))
  case TailCallFun =>
    obtain ⟨_, h1, h2⟩ := (bind_eq_ok _ _ _).mp hacc
    rw [FactOperands.append_uses h2, push_ok _ _ _ h1]
    exact List.mem_append_left _ (List.mem_append_left _ hu)

/-- `reads_any_loop0` collects the uses of every instruction in `blk.instrs`. -/
private theorem reads_any_loop0_subset {blk : ssa.SsaBlock} {tm : ssa.SsaTerm} {uses : Specret.Values}
    (hrun : opt.bsm.reads_any_loop0 blk (alloc.vec.Vec.new ssa.ValId) 0#usize = ok (tm, uses)) :
    ∀ (row : Nat) (ins : ssa.SsaInstr) (us : Specret.Values),
      blk.instrs.val[row]? = some ins →
      opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
      ∀ u ∈ us.val, u ∈ uses.val := by
  unfold opt.bsm.reads_any_loop0 at hrun
  refine loop_partial _
    (fun st : Specret.Values × Usize =>
      ∀ (row : Nat) (ins : ssa.SsaInstr) (us : Specret.Values),
        row < st.2.val → blk.instrs.val[row]? = some ins →
        opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
        ∀ u ∈ us.val, u ∈ st.1.val)
    (fun res =>
      ∀ (row : Nat) (ins : ssa.SsaInstr) (us : Specret.Values),
        blk.instrs.val[row]? = some ins →
        opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us →
        ∀ u ∈ us.val, u ∈ res.2.val)
    ?_ _ (fun _ _ _ h => absurd h (Nat.not_lt_zero _)) _ hrun
  rintro ⟨cur, k⟩ hinv
  constructor
  · intro res hstop
    simp only [opt.bsm.reads_any_loop0.body] at hstop
    split at hstop
    · simp [bind_eq_ok] at hstop
    · rename_i hge
      cases Result.ok_injective hstop
      have hlen : blk.instrs.val.length ≤ k.val := by scalar_tac
      intro row ins us hrow hus u hu
      have hlt : row < blk.instrs.val.length := (List.getElem?_eq_some_iff.mp hrow).1
      exact hinv row ins us (by dsimp only; omega) hrow hus u hu
  · rintro ⟨nxt, nk⟩ hstep
    simp only [opt.bsm.reads_any_loop0.body] at hstep
    split at hstep
    · obtain ⟨si, hread, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨us1, hiu, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      obtain ⟨k1, hinc, hstep⟩ := (bind_eq_ok _ _ _).mp hstep
      cases Result.ok_injective hstep
      have hsi : blk.instrs.val[k.val]? = some si := Specret.read_row hread
      have hincVal : nk.val = k.val + 1 := add1_ok _ _ hinc
      intro row ins us hlt hrow hus u hu
      dsimp only at hlt
      by_cases hprev : row < k.val
      · exact instr_uses_prefix hiu u (hinv row ins us hprev hrow hus u hu)
      · have hEq : row = k.val := by omega
        subst hEq
        cases Option.some.inj (hsi.symm.trans hrow)
        rw [instr_uses_append hiu hus]
        exact List.mem_append_right _ hu
    · cases Result.ok_injective hstep

/-- For any `FailureReachable` block `bU`, NO instruction in `blkS` reads any header parameter. -/
theorem hoist_failure_instr_no_hdrParam {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {bU : Usize} {blkS : ssa.SsaBlock} {row : Nat} {ins : ssa.SsaInstr} {us : Specret.Values}
    (hreach : FailureReachable before h (UScalar.cast .Usize edit.fail) bU)
    (hblkS : before.blocks.val[bU.val]? = some blkS)
    (hins : blkS.instrs.val[row]? = some ins)
    (hus : opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us) :
    ∀ u ∈ us.val, u ∉ edit.block.params.val := by
  obtain ⟨blk', uses, all, hblk', hloop, hterm, hnoRead⟩ :=
    reads_any_sound (hoist_failure_reads_any edit hreach)
  cases Option.some.inj (hblkS.symm.trans hblk')
  intro u hu
  have huInUses : u ∈ uses.val := reads_any_loop0_subset hloop row ins us hins hus u hu
  have huInAll : u ∈ all.val := term_uses_prefix hterm u huInUses
  simpa [BeamcProofs.Ssa.deref_val] using hnoRead u huInAll

/-- For any `FailureReachable` block `bU`, the terminator of `blkS` reads NO header parameter. -/
theorem hoist_failure_term_no_hdrParam {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    {bU : Usize} {blkS : ssa.SsaBlock} {us : Specret.Values}
    (hreach : FailureReachable before h (UScalar.cast .Usize edit.fail) bU)
    (hblkS : before.blocks.val[bU.val]? = some blkS)
    (hus : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us) :
    ∀ u ∈ us.val, u ∉ edit.block.params.val := by
  obtain ⟨blk', uses, all, hblk', _, hterm, hnoRead⟩ :=
    reads_any_sound (hoist_failure_reads_any edit hreach)
  cases Option.some.inj (hblkS.symm.trans hblk')
  intro u hu
  have huInAll : u ∈ all.val := by
    rw [term_uses_append hterm hus]
    exact List.mem_append_right _ hu
  simpa [BeamcProofs.Ssa.deref_val] using hnoRead u huInAll

/-- Removing index `idx < xs.length` via `zipIdx.filter (·.2 != idx) |>.map Prod.fst` yields
a list of length `xs.length - 1` whose `(row - 1)`-th element for `idx < row` is `xs[row]`. -/
private theorem zipIdx_filter_remove {α : Type} (xs : List α) (idx : Nat) (hidx : idx < xs.length) :
    ((xs.zipIdx.filter (fun p => p.2 != idx)).map Prod.fst).length = xs.length - 1 ∧
    ∀ row, idx < row →
      ((xs.zipIdx.filter (fun p => p.2 != idx)).map Prod.fst)[row - 1]? = xs[row]? := by
  have haux : ∀ (l : List α) (off : Nat),
      (off ≤ idx → idx < off + l.length →
        ((l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst).length = l.length - 1 ∧
        ∀ row, idx < off + row →
          ((l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst)[row - 1]? = l[row]?) ∧
      (idx < off →
        ((l.zipIdx off |>.filter (fun p => p.2 != idx)).map Prod.fst) = l) := by
    intro l
    induction l with
    | nil =>
      intro off
      refine ⟨fun h1 h2 => by simp at h2; omega, fun _ => rfl⟩
    | cons a t ih =>
      intro off
      have ⟨ihIn, ihAfter⟩ := ih (off + 1)
      refine ⟨fun hle hlt => ?_, fun hgt => ?_⟩
      · by_cases heq : off = idx
        · subst heq
          have hstep : (((a :: t).zipIdx off).filter (fun p => p.2 != off)).map Prod.fst = t := by
            simp [List.zipIdx_cons, ihAfter (Nat.lt_succ_self off)]
          rw [hstep]
          refine ⟨by simp, fun row hrow => ?_⟩
          cases row with
          | zero => omega
          | succ r => simp
        · have hne : (off != idx) = true := bne_iff_ne.mpr heq
          have hstep : (((a :: t).zipIdx off).filter (fun p => p.2 != idx)).map Prod.fst =
              a :: ((t.zipIdx (off + 1)).filter (fun p => p.2 != idx)).map Prod.fst := by
            simp [List.zipIdx_cons, hne]
          rw [hstep]
          have hle' : off + 1 ≤ idx := by omega
          have hlt' : idx < off + 1 + t.length := by simp at hlt; omega
          obtain ⟨hlenT, hgetT⟩ := ihIn hle' hlt'
          refine ⟨by simp [hlenT]; omega, fun row hrow => ?_⟩
          cases row with
          | zero => omega
          | succ r =>
            have hrPos : 0 < r := by omega
            have hsub : r + 1 - 1 = (r - 1) + 1 := by omega
            rw [hsub, List.getElem?_cons_succ, List.getElem?_cons_succ]
            exact hgetT r (by omega)
      · have hne : (off != idx) = true := bne_iff_ne.mpr (by omega)
        simp [List.zipIdx_cons, hne, ihAfter (by omega)]
  simpa using (haux xs 0).1 (Nat.zero_le _) (by simpa using hidx)

/-- Substituting a single-argument `.Prim` instruction yields `.Prim` with `[renamedInput]`. -/
private theorem instr_subst_uses_prim_single {dsts args : Specret.Values} {op : ssa.PrimOp}
    {fail : Option ssa.BlockId} {rest : Slice ssa.ValId} {ins' : ssa.SsaInstr} {a : ssa.ValId}
    (hsub : opt.ir.instr_subst_uses (.Prim dsts op args fail) rest = ok ins')
    (hargs : args.val = [a]) :
    ∃ finalArgs a',
      ins' = .Prim dsts op finalArgs fail ∧
      finalArgs.val = [a'] ∧
      opt.ir.r a rest = ok a' := by
  simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub
  obtain ⟨s1, hrall, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
  cases Result.ok_injective hsub
  have hs1 : s1.val = [rest.val[a.val]?.getD a] := by
    rw [RewriteSubst.operand_rows hrall]
    change args.val.map (fun id => rest.val[id.val]?.getD id) = _
    rw [hargs]; rfl
  refine ⟨_, rest.val[a.val]?.getD a, rfl, ?_, RewriteSubst.lookup rest a⟩
  exact hs1

/-- `opt.rewrite.edge_arg` depends only on `f.blocks.val[pred.val]?`. -/
private theorem edge_arg_congr {f1 f2 : ssa.SsaFunction} {pred arm : U32} {p : Usize}
    {blk : ssa.SsaBlock}
    (h1 : f1.blocks.val[pred.val]? = some blk)
    (h2 : f2.blocks.val[pred.val]? = some blk) :
    opt.rewrite.edge_arg f1 pred arm p = opt.rewrite.edge_arg f2 pred arm p := by
  simp only [opt.rewrite.edge_arg, lift, bind_ok]
  have hlt1 : (UScalar.cast .Usize pred : Usize).val < f1.blocks.val.length := by
    simpa [cast_usize] using (List.getElem?_eq_some_iff.mp h1).1
  have hlt2 : (UScalar.cast .Usize pred : Usize).val < f2.blocks.val.length := by
    simpa [cast_usize] using (List.getElem?_eq_some_iff.mp h2).1
  obtain ⟨r1, hr1, hr1v⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.index_usize_spec f1.blocks (UScalar.cast .Usize pred) hlt1)
  obtain ⟨r2, hr2, hr2v⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
    (alloc.vec.Vec.index_usize_spec f2.blocks (UScalar.cast .Usize pred) hlt2)
  have h1' : f1.blocks.val[pred.val]? = some r1 := by
    simpa [cast_usize] using Specret.read_row hr1
  have h2' : f2.blocks.val[pred.val]? = some r2 := by
    simpa [cast_usize] using Specret.read_row hr2
  have hrEq : r1 = r2 := Option.some.inj ((h1'.symm.trans h1).trans (h2.symm.trans h2'))
  change Std.bind (f1.blocks.index_usize (UScalar.cast .Usize pred)) _ =
    Std.bind (f2.blocks.index_usize (UScalar.cast .Usize pred)) _
  rw [hr1, hr2, hrEq]

/-- On a `.Jump` terminator, `opt.rewrite.edge_arg` only succeeds for `arm = opt.ir.ARM_JUMP`
and returns `args.val[p.val]?`. -/
private theorem edge_arg_jump {f : ssa.SsaFunction} {pred arm : U32} {p : Usize}
    {row : ssa.SsaBlock} {target : ssa.BlockId} {args : Specret.Values} {v : ssa.ValId}
    (hblk : f.blocks.val[pred.val]? = some row)
    (hterm : row.term = .Jump target args)
    (he : opt.rewrite.edge_arg f pred arm p = ok (some v)) :
    arm = opt.ir.ARM_JUMP ∧ args.val[p.val]? = some v := by
  simp only [opt.rewrite.edge_arg, lift, bind_ok] at he
  obtain ⟨blk, hread, he⟩ := (bind_eq_ok _ _ _).mp he
  have hblkRead : f.blocks.val[pred.val]? = some blk := by
    simpa [cast_usize] using Specret.read_row hread
  have hblkEq : blk = row := Option.some.inj (hblkRead.symm.trans hblk)
  subst hblkEq
  rw [hterm] at he
  obtain ⟨margs, harm, he⟩ := (bind_eq_ok _ _ _).mp he
  unfold opt.ir.arm_args at harm
  by_cases harmEq : arm = opt.ir.ARM_JUMP
  · simp only [harmEq, ↓reduceIte] at harm
    cases Result.ok_injective harm
    simp only at he
    split at he
    · obtain ⟨r, hidx, he⟩ := (bind_eq_ok _ _ _).mp he
      cases Option.some.inj (Result.ok_injective he)
      obtain ⟨inside, hval⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
      exact ⟨harmEq, by rw [List.getElem?_eq_getElem inside, hval]⟩
    · cases Result.ok_injective he
  · simp only [harmEq, ↓reduceIte] at harm
    cases Result.ok_injective harm
    cases Result.ok_injective he

/-- **Exact Block Classification across `EdgeRewrites` (`edgeRewrites_classify`):**
Every block `b < before.blocks.val.length` with `before.blocks.val[b]? = some blkS` is EITHER
untouched (`edit.inserted.blocks.val[b]? = some blkS`) with EVERY incoming edge to `h` from `b`
carrying a context-marked value (`IsContext edit.marks v`), OR modified by a unique `.insert` step
(giving a `PlainPredecessor`, its `Emitted` witness, and the exact resulting block in `edit.inserted`). -/
theorem edgeRewrites_classify {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hplainUnique : ∀ (i j : Nat) (p1 a1 p2 a2 : U32),
      edit.incoming.val[i]? = some (p1, a1) →
      edit.incoming.val[j]? = some (p2, a2) →
      p1.val = p2.val → a1 = opt.ir.ARM_JUMP → a2 = opt.ir.ARM_JUMP → i = j) :
    ∀ (b : Nat) (blkS : ssa.SsaBlock), before.blocks.val[b]? = some blkS →
      (edit.inserted.blocks.val[b]? = some blkS ∧
        ∀ (j : Nat) (p a : U32), edit.incoming.val[j]? = some (p, a) → p.val = b →
          ∃ v, opt.rewrite.edge_arg before p a edit.position = ok (some v) ∧ IsContext edit.marks v) ∨
      ∃ (predU32 : U32) (input : ssa.ValId) (curBefore curAfter : ssa.SsaFunction)
        (curFacts curNext : opt.facts.Facts)
        (em : Emitted fi edit.fail predU32 opt.ir.ARM_JUMP edit.position curBefore curAfter curFacts curNext input),
        predU32.val = b ∧
        (predU32, opt.ir.ARM_JUMP) ∈ edit.incoming.val ∧
        opt.rewrite.edge_arg before predU32 opt.ir.ARM_JUMP edit.position = ok (some input) ∧
        PlainPredecessor before h predU32 ∧
        em.original = blkS ∧
        before.val_types.val.length ≤ curBefore.val_types.val.length ∧
        curBefore.val_types.val.length < edit.inserted.val_types.val.length ∧
        edit.inserted.blocks.val[b]? = some { blkS with instrs := em.instructions, term := em.term } := by
  have hgen : ∀ {n : Nat} {fn : ssa.SsaFunction} {fxn : opt.facts.Facts},
      EdgeRewrites fi edit.fail edit.position edit.marks edit.incoming before facts n fn fxn →
      ∀ (b : Nat) (blkS : ssa.SsaBlock), before.blocks.val[b]? = some blkS →
        (fn.blocks.val[b]? = some blkS ∧
          ∀ j p a, j < n → edit.incoming.val[j]? = some (p, a) → p.val = b →
            ∃ v, opt.rewrite.edge_arg before p a edit.position = ok (some v) ∧ IsContext edit.marks v) ∨
        ∃ (idx : Nat) (predU32 : U32) (input : ssa.ValId) (curBefore curAfter : ssa.SsaFunction)
          (curFacts curNext : opt.facts.Facts)
          (em : Emitted fi edit.fail predU32 opt.ir.ARM_JUMP edit.position curBefore curAfter curFacts curNext input),
          idx < n ∧
          edit.incoming.val[idx]? = some (predU32, opt.ir.ARM_JUMP) ∧
          predU32.val = b ∧
          opt.rewrite.edge_arg before predU32 opt.ir.ARM_JUMP edit.position = ok (some input) ∧
          PlainPredecessor before h predU32 ∧
          em.original = blkS ∧
          before.val_types.val.length ≤ curBefore.val_types.val.length ∧
          curBefore.val_types.val.length < fn.val_types.val.length ∧
          fn.blocks.val[b]? = some { blkS with instrs := em.instructions, term := em.term } := by
    intro n fn fxn rew
    induction rew with
    | start =>
      intro b blkS hblkS
      exact .inl ⟨hblkS, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | @advance k pred arm fcur fnext fxcur fxnext hprev hinc hstep ih =>
      intro b blkS hblkS
      cases hstep with
      | existing hargCur hmarkTrue =>
        rcases ih b blkS hblkS with ⟨hcur, hno⟩ | ⟨idx, predU32, inp, cB, cA, cF, cN, em, hidx, hincIdx, hpeq, hea, hpp, horig, hvt1, hvt2, hbl⟩
        · left
          refine ⟨hcur, fun j p a hj hjp hpb => ?_⟩
          by_cases hjk : j < k
          · exact hno j p a hjk hjp hpb
          · have hEq : j = k := by omega
            subst j
            cases Option.some.inj (hinc.symm.trans hjp)
            obtain ⟨v, hv, _⟩ := edit.accepted k pred arm hinc
            have hvEq := edge_arg_congr (arm := arm) (p := edit.position) (hpb ▸ hcur) (hpb ▸ hblkS)
            rw [hvEq, hv] at hargCur
            cases Result.ok_injective hargCur
            exact ⟨v, hv, hmarkTrue⟩
        · right
          exact ⟨idx, predU32, inp, cB, cA, cF, cN, em, Nat.lt_succ_of_lt hidx, hincIdx, hpeq, hea, hpp, horig, hvt1, hvt2, hbl⟩
      | insert hargCur hmarkFalse hem =>
        obtain ⟨em⟩ := hem
        have hstructEm := emitted_struct em
        have hvtGrows : fcur.val_types.val.length < fnext.val_types.val.length := by
          rw [hstructEm.2.2.2.2.2.2.2.1, List.length_append, List.length_singleton]; omega
        by_cases hpb : pred.val = b
        · -- Step `k` modifies block `b`! First show `b` was untouched before step `k`.
          rcases ih b blkS hblkS with ⟨hcur, _⟩ | ⟨idx, predU32, inp, cB, cA, cF, cN, emPrev, hidx, hincIdx, hpeq, _, hpp, horigPrev, _, _, hbl⟩
          · have hargBefore := (edge_arg_congr (arm := arm) (p := edit.position) (hpb ▸ hcur) (hpb ▸ hblkS)).symm.trans hargCur
            obtain ⟨v0, hv0, hfeas⟩ := edit.accepted k pred arm hinc
            cases Result.ok_injective (hv0.symm.trans hargBefore)
            have hpp : PlainPredecessor before h pred := by
              rcases hfeas with hctx | hpp
              · change edit.marks.val[v0.val]? = some false at hmarkFalse
                change edit.marks.val[v0.val]? = some true at hctx
                rw [hctx] at hmarkFalse; cases hmarkFalse
              · exact hpp
            have ⟨_, row0, tgt0, args0, hrow0, hterm0⟩ := hpp
            have harmEq : arm = opt.ir.ARM_JUMP := (edge_arg_jump hrow0 hterm0 hv0).1
            subst harmEq
            have horigEq : em.original = blkS := by
              have hgrow := em.allocation.1
              have hrowEm := em.row
              rw [em.predIndex, hpb, hgrow] at hrowEm
              exact Option.some.inj (hrowEm.symm.trans hcur)
            have hplaced := em.placed
            rw [hpb, horigEq] at hplaced
            have hvtLe : before.val_types.val.length ≤ fcur.val_types.val.length :=
              (edgeRewrites_struct hprev).2.2.2.2.2.2.2.1
            right
            exact ⟨k, pred, _, fcur, fnext, fxcur, fxnext, em, Nat.lt_succ_self k, hinc, hpb, hv0, hpp, horigEq,
              hvtLe, hvtGrows, hplaced⟩
          · -- Contradiction: `b` was already modified at `idx < k` with `ARM_JUMP`, so `pred` cannot be inserted again!
            obtain ⟨_, row0, tgt0, args0, hrow0, hterm0⟩ := hpp
            have hrowB : before.blocks.val[b]? = some row0 := hpeq ▸ hrow0
            have hrowEq : row0 = blkS := Option.some.inj (hrowB.symm.trans hblkS)
            subst row0
            obtain ⟨v0, hv0, _⟩ := edit.accepted k pred arm hinc
            have harmEq : arm = opt.ir.ARM_JUMP :=
              (edge_arg_jump (hpb ▸ hblkS) hterm0 hv0).1
            have hEqIdx : idx = k := hplainUnique idx k predU32 opt.ir.ARM_JUMP pred arm hincIdx hinc (hpeq.trans hpb.symm) rfl harmEq
            omega
        · -- `pred.val ≠ b`: block `b` is untouched by step `k`!
          have hkeep : fnext.blocks.val[b]? = fcur.blocks.val[b]? := by
            have hgrow := em.allocation.1
            rw [em.final, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by rw [em.predIndex]; exact hpb),
              em.written, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by rw [em.predIndex]; exact hpb), hgrow]
          rcases ih b blkS hblkS with ⟨hcur, hno⟩ | ⟨idx, predU32, inp, cB, cA, cF, cN, emPrev, hidx, hincIdx, hpeq, hea, hpp, horig, hvt1, hvt2, hbl⟩
          · left
            refine ⟨hkeep.trans hcur, fun j p a hj hjp hpEq => ?_⟩
            by_cases hjk : j < k
            · exact hno j p a hjk hjp hpEq
            · have hEq : j = k := by omega
              subst hEq
              cases Option.some.inj (hinc.symm.trans hjp)
              exact absurd hpEq hpb
          · right
            exact ⟨idx, predU32, inp, cB, cA, cF, cN, emPrev, Nat.lt_succ_of_lt hidx, hincIdx, hpeq, hea, hpp, horig,
              hvt1, Nat.lt_trans hvt2 hvtGrows, hkeep.trans hbl⟩
  intro b blkS hblkS
  rcases hgen edit.emitted b blkS hblkS with ⟨h1, hctxAll⟩ | ⟨_, predU32, inp, cB, cA, cF, cN, em, _, hincIdx, hpeq, hea, hpp, horig, hvt1, hvt2, hbl⟩
  · exact .inl ⟨h1, fun j p a hjp hpb => hctxAll j p a (List.getElem?_eq_some_iff.mp hjp).1 hjp hpb⟩
  · exact .inr ⟨predU32, inp, cB, cA, cF, cN, em, hpeq, List.mem_of_getElem? hincIdx, hea, hpp, horig, hvt1, hvt2, hbl⟩

/-- The header block `h` is NEVER modified by `edit.emitted` (since every `PlainPredecessor` has `pred ≠ h`). -/
theorem hoist_insertedHeader_eq {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h)
    (hplainUnique : ∀ (i j : Nat) (p1 a1 p2 a2 : U32),
      edit.incoming.val[i]? = some (p1, a1) →
      edit.incoming.val[j]? = some (p2, a2) →
      p1.val = p2.val → a1 = opt.ir.ARM_JUMP → a2 = opt.ir.ARM_JUMP → i = j) :
    edit.insertedHeader = edit.block := by
  rcases edgeRewrites_classify edit hplainUnique h.val edit.block edit.atHeader with
    ⟨hkeep, _⟩ | ⟨predU32, _, _, _, _, _, _, hpeq, _, _, hpp, _, _, _, _⟩
  · exact Option.some.inj (edit.beforeRemoval.symm.trans hkeep)
  · exact absurd hpeq hpp.1

/-- Value defined by a `.prim`-projected instruction in `CoreToFullSsa.instr`. -/
def InstrDefVal (ins : ssa.SsaInstr) (d : ssa.ValId) : Prop :=
  match ins with
  | .ConstSmall dst _ => d = dst
  | .ConstAtom dst _ => d = dst
  | .ConstNil dst => d = dst
  | .ConstLiteral dst _ => d = dst
  | .ConstFloatBits dst _ => d = dst
  | .BoxI64 dst _ => d = dst
  | .UnboxI64 dst _ _ => d = dst
  | .Add dst _ _ _ => d = dst
  | .Sub dst _ _ _ => d = dst
  | .Mul dst _ _ _ => d = dst
  | .IntDiv dst _ _ _ => d = dst
  | .IntRem dst _ _ _ => d = dst
  | .CmpEq dst _ _ => d = dst
  | .CmpLt dst _ _ => d = dst
  | .Prim dsts _ _ _ => d ∈ dsts.val
  | .MakeFun dst _ _ => d = dst
  | .MakeTuple dst _ _ => d = dst
  | .TupleGet dst _ _ => d = dst
  | .ConsHead dst _ => d = dst
  | .ConsTail dst _ => d = dst
  | .Send dst _ _ _ => d = dst
  | _ => False

/-- Fail-block target of a `.prim`-projected instruction in `CoreToFullSsa.instr`. -/
def InstrFailBlock (ins : ssa.SsaInstr) (fb : ssa.BlockId) : Prop :=
  match ins with
  | .UnboxI64 _ _ fail => fb = fail
  | .Add _ _ _ (some fail) => fb = fail
  | .Sub _ _ _ (some fail) => fb = fail
  | .Mul _ _ _ (some fail) => fb = fail
  | .IntDiv _ _ _ fail => fb = fail
  | .IntRem _ _ _ fail => fb = fail
  | .Prim _ _ _ (some fail) => fb = fail
  | _ => False

/-! ### 4. Constructive `HoistFuncStaticLayout` & End-to-End Theorems (`hoistStatic_*`) -/

/-- Pure link-table correspondence for single-function replacement (`sourceCore` → `targetCore`)
in `CoreToFullSsa.program`: every callee preserves its signature/calling-convention metadata,
same-module call targets satisfy `HoistCallTargetRel`, and export/closure tables agree. -/
structure HoistLinkCompat {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) : Prop where
  calleeRel : ∀ (id : ssa.FuncId) (fS : ssa.SsaFunction) (pcS : Nat),
    lay.proj.linkBefore.callee id = some (fS, pcS) →
    ∃ fT pcT,
      lay.proj.linkAfter.callee id = some (fT, pcT) ∧
      fT.mod_atom = fS.mod_atom ∧
      fT.fun_atom = fS.fun_atom ∧
      fT.conv = fS.conv ∧
      fT.param_types = fS.param_types ∧
      fT.ret_types = fS.ret_types ∧
      (fS.mod_atom.val = lay.proj.modAtom →
        HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
          lay.proj.modAtom pcS pcT fS.param_types.val.length)
  calleeNone : ∀ id, lay.proj.linkBefore.callee id = none → lay.proj.linkAfter.callee id = none
  exportIdEq : ∀ m n a, lay.proj.linkAfter.exportId m n a = lay.proj.linkBefore.exportId m n a
  funsSigEq : ∀ m id feS, lay.proj.linkBefore.funs m id = some feS →
    ∃ feT, lay.proj.linkAfter.funs m id = some feT ∧ feT.signature = feS.signature
  localRel : ∀ (id : ssa.FuncId) (pcS argsLen : Nat),
    lay.proj.linkBefore.callee id = none →
    lay.proj.localBefore id = some pcS →
    ∃ pcT, lay.proj.localAfter id = some pcT ∧
      HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
        lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
        lay.proj.modAtom pcS pcT argsLen

/-- **Minimal Pure-`before` SSA/CFG Well-Formedness (`HoistBeforeSsaWf`):**
100% pure properties of the input function `before` (and its `in_edges` snapshot `edit.incoming`) —
ZERO `after` fields, ZERO `Emitted` fields, ZERO `CoreToFullSsa` fields, ZERO per-step callbacks,
ZERO redundant `SoleUseAtStart` or `in_edges` properties (all derived constructively!).
Every field is satisfiable by any real verified SSA function. -/
structure HoistBeforeSsaWf {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) : Prop where
  blocksBound : before.blocks.val.length < 2 ^ 32
  vtBound : before.val_types.val.length + edit.incoming.val.length < 2 ^ 32
  resNotParam : edit.result ∉ edit.block.params.val
  resInBounds : edit.result.val < before.val_types.val.length
  paramInBounds : edit.parameter.val < before.val_types.val.length
  resParamTypeEq : before.val_types.val[edit.result.val]? = before.val_types.val[edit.parameter.val]?
  usesInBounds : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
    (∀ ins ∈ blk.instrs.val, ∃ us, opt.ir.instr_uses ins (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ us.val, u.val < before.val_types.val.length) ∧
    (∃ us, opt.ir.term_uses blk.term (alloc.vec.Vec.new ssa.ValId) = ok us ∧
      ∀ u ∈ us.val, u.val < before.val_types.val.length)
  defsDistinctFromStart : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
    (b ≠ h.val → ∀ d ∈ blk.params.val, d ≠ edit.result ∧ d ≠ edit.parameter) ∧
    (∀ (row : Nat) (ins : ssa.SsaInstr), blk.instrs.val[row]? = some ins →
      (b = h.val → edit.index.val < row) →
      (∀ d, InstrDefVal ins d → d ≠ edit.result ∧ d ≠ edit.parameter) ∧
      (∀ dsts, InstrDests ins dsts → ∀ d ∈ dsts, d ≠ edit.result ∧ d ≠ edit.parameter))
  cfgSuccsComplete : ∀ (bU : Usize) (blk : ssa.SsaBlock), before.blocks.val[bU.val]? = some blk →
    (∀ (dst : ssa.BlockId) (args : List ssa.ValId), TermJumpEdge blk.term dst args →
      ∃ succ, opt.cfg.block_succs before bU = ok succ ∧ dst ∈ succ.val) ∧
    (∀ (ins : ssa.SsaInstr) (fb : ssa.BlockId), ins ∈ blk.instrs.val → InstrFailBlock ins fb →
      ∃ succ, opt.cfg.block_succs before bU = ok succ ∧ fb ∈ succ.val)

/-- Extract `CoreToFullSsa.instr` and `CoreToFullSsa.term` projections for any block in `f`
directly from `CoreToFullSsa.function f base localEntry link = some arr`. -/
theorem core_block_projections {f : ssa.SsaFunction} {base : Nat}
    {localEntry : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {arr : Array Block}
    {entryBlk blk : ssa.SsaBlock}
    (hfunc : CoreToFullSsa.function f base localEntry link = some arr)
    (hentry : f.blocks.val.head? = some entryBlk)
    (hmem : blk ∈ f.blocks.val) :
    (∀ ins ∈ blk.instrs.val, ∃ w, CoreToFullSsa.instr f base entryBlk.params.val ins link = some w) ∧
    (∃ tm, CoreToFullSsa.term f base entryBlk.params.val localEntry blk.term link = some tm) := by
  unfold CoreToFullSsa.function at hfunc
  simp only [hentry] at hfunc
  cases hblks : f.blocks.val.mapM (fun b => CoreToFullSsa.block f base entryBlk.params.val localEntry b link) with
  | none => simp [hblks] at hfunc
  | some _ =>
    obtain ⟨_, hblkRun⟩ := list_mapM_mem _ hblks hmem
    unfold CoreToFullSsa.block at hblkRun
    cases hinsM : blk.instrs.val.mapM (fun i => CoreToFullSsa.instr f base entryBlk.params.val i link) with
    | none => simp [hinsM] at hblkRun
    | some _ =>
      cases hterm : CoreToFullSsa.term f base entryBlk.params.val localEntry blk.term link with
      | none => simp [hinsM, hterm] at hblkRun
      | some tm =>
        exact ⟨fun ins hins => list_mapM_mem _ hinsM hins, ⟨tm, rfl⟩⟩

/-- Every block of `before` has `Dce.noSwitch blk.term`, derived directly from `lay.proj.funcS`
(since `CoreToFullSsa.term` rejects `.Switch`). -/
theorem hoist_noSwitch_of_func {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) :
    ∀ blk ∈ before.blocks.val, Dce.noSwitch blk.term := by
  intro blk hmem
  obtain ⟨tm, htm⟩ := (core_block_projections lay.proj.funcS lay.proj.entryS hmem).2
  cases hterm : blk.term with
  | Switch _ _ _ _ _ => rw [hterm] at htm; simp [CoreToFullSsa.term] at htm
  | _ => trivial

/-- Constructively derives `incomingPlainUnique` directly from `edit.predecessorScan`, `edit.atIncoming`,
`lay.proj.funcS`, and `hwf.blocksBound` via `Dce.production_incoming_edges` (Carbon #476 P3-2). -/
theorem hoist_incoming_plain_unique {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit) :
    ∀ (i j : Nat) (p1 a1 p2 a2 : U32),
      edit.incoming.val[i]? = some (p1, a1) →
      edit.incoming.val[j]? = some (p2, a2) →
      p1.val = p2.val → a1 = opt.ir.ARM_JUMP → a2 = opt.ir.ARM_JUMP → i = j := by
  have hnodup : edit.incoming.val.Nodup := by
    have hprod := Dce.production_incoming_edges (Nat.le_of_lt hwf.blocksBound)
      (hoist_noSwitch_of_func lay) edit.predecessorScan
    have hnd := hprod.2.1 h.val
    simpa [Dce.incomingAt, edit.atIncoming] using hnd
  intro i j p1 a1 p2 a2 hi hj hp ha1 ha2
  have hlti : i < edit.incoming.val.length := (List.getElem?_eq_some_iff.mp hi).1
  have hltj : j < edit.incoming.val.length := (List.getElem?_eq_some_iff.mp hj).1
  have hpi : edit.incoming.val[i]'hlti = (p1, a1) := Option.some.inj ((List.getElem?_eq_getElem hlti).symm.trans hi)
  have hpj : edit.incoming.val[j]'hltj = (p2, a2) := Option.some.inj ((List.getElem?_eq_getElem hltj).symm.trans hj)
  have hEqPair : (p1, a1) = (p2, a2) := Prod.ext (UScalar.eq_of_val_eq hp) (ha1.trans ha2.symm)
  exact (List.Nodup.getElem_inj_iff hnodup).mp (hpi.trans (hEqPair.trans hpj.symm))

/-- Constructively derives `incomingJumpTarget` directly from `edit.predecessorScan`, `edit.atIncoming`,
`lay.proj.funcS`, and `hwf.blocksBound` via `Dce.production_incoming_edges` (Carbon #476 P3-2). -/
theorem hoist_incoming_jump_target {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit) :
    ∀ (pred arm : U32) (row : ssa.SsaBlock) (target : ssa.BlockId) (args : Specret.Values),
      (pred, arm) ∈ edit.incoming.val →
      before.blocks.val[pred.val]? = some row →
      row.term = .Jump target args →
      target = UScalar.cast .U32 h := by
  intro pred arm row target args hmem hrow htm
  have hprod := Dce.production_incoming_edges (Nat.le_of_lt hwf.blocksBound)
    (hoist_noSwitch_of_func lay) edit.predecessorScan
  have hmemAt : (pred, arm) ∈ Dce.incomingAt edit.edges h.val := by
    simpa [Dce.incomingAt, edit.atIncoming] using hmem
  obtain ⟨_, _, blk', target0, hblk', htgt0, hlist⟩ := (hprod.2.2 h.val (pred, arm)).mp hmemAt
  cases Option.some.inj (hrow.symm.trans hblk')
  rw [htm] at hlist
  obtain ⟨args', href⟩ := (Dce.lists_reference_arm (by trivial)).mp hlist
  simp only [Dce.referenceArms, List.mem_singleton, Prod.mk.injEq] at href
  have htgtVal : target.val = h.val := href.2.1.symm ▸ htgt0
  have hhLt : h.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp edit.atHeader).1
  have hhU32 : h.val < 2 ^ 32 := Nat.lt_trans hhLt hwf.blocksBound
  have hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val := by
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hhU32
  exact UScalar.eq_of_val_eq (htgtVal.trans hhCast.symm)

/-- Under `edit.rest`, `after.val_types` agrees with `before.val_types` on every substituted value `x`
(because `edit.result` maps to `edit.parameter` of equal type, and every other `x` is fixed). -/
private theorem hoist_valueType_subst {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit) (x : ssa.ValId) {ty : ssa.ValType}
    (hty : before.val_types.val[x.val]? = some ty) :
    after.val_types.val[(edit.rest.val[x.val]?.getD x).val]? = some ty := by
  by_cases hx : x = edit.result
  · subst hx
    rw [lay.proj.mapRes]
    apply lay.proj.valTypesMono
    rw [← hwf.resParamTypeEq]
    exact hty
  · rw [lay.restOther x hx]
    exact lay.proj.valTypesMono x ty hty

/-- Matching fail-block continuations across `before` and `after` (defined outside `hoist_continuation_match`
so `hcontS`/`hcontT` are not generalized as match discriminants). -/
private def FailBlockMatch {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) (bU : Usize)
    (eS eT : Option Nat) : Prop :=
  match eS, eT with
  | some pS, some pT =>
    ∃ (fb : Usize),
      (∃ failBlk, before.blocks.val[fb.val]? = some failBlk) ∧
      fb.val ≠ h.val ∧
      (FailureReachable before h (UScalar.cast .Usize edit.fail) bU →
        FailureReachable before h (UScalar.cast .Usize edit.fail) fb) ∧
      pS = CoreToFullSsa.blockPc before lay.proj.baseBefore fb.val ∧
      pT = CoreToFullSsa.blockPc after lay.proj.baseAfter fb.val
  | none, none => True
  | _, _ => False

/-- Helper: `CoreToFullSsa.continuation` returns `some (some (blockPc f base fb.val))` on `some fb`
and `some none` on `none`, preserving `fb` across `before` and `after`. -/
private theorem hoist_continuation_match {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    {bU : Usize} {blkS : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hwf : HoistBeforeSsaWf edit)
    (hblkS : before.blocks.val[bU.val]? = some blkS)
    (hinsMem : ins ∈ blkS.instrs.val)
    {fail : Option ssa.BlockId}
    (hfailPred : ∀ fb, fail = some fb → InstrFailBlock ins fb)
    {eS eT : Option Nat}
    (hcontS : (bridge continuation) before lay.proj.baseBefore fail = some eS)
    (hcontT : (bridge continuation) after lay.proj.baseAfter fail = some eT) :
    FailBlockMatch lay bU eS eT := by
  cases fail with
  | none =>
    unfold_bridge_at continuation at hcontS
    unfold_bridge_at continuation at hcontT
    cases hcontS; cases hcontT; trivial
  | some fb =>
    unfold_bridge_at continuation at hcontS
    unfold_bridge_at continuation at hcontT
    dsimp only at hcontS hcontT
    cases hfbS : before.blocks.val[fb.val]? with
    | none => simp [hfbS] at hcontS
    | some fbBlkS =>
      cases hEmpty : fbBlkS.params.val with
      | cons _ _ => simp [hfbS, hEmpty] at hcontS
      | nil =>
        simp [hfbS, hEmpty] at hcontS
        subst eS
        cases hfbT : after.blocks.val[fb.val]? with
        | none => simp [hfbT] at hcontT
        | some fbBlkT =>
          cases hEmptyT : fbBlkT.params.val with
          | cons _ _ => simp [hfbT, hEmptyT] at hcontT
          | nil =>
            simp [hfbT, hEmptyT] at hcontT
            subst eT
            have hneH : (UScalar.cast .Usize fb : Usize) ≠ h := by
              intro hEq
              have hcastFb : fb.val = h.val := by
                have := congrArg UScalar.val hEq
                simpa [cast_usize] using this
              have hblkEq : fbBlkS = edit.block := Option.some.inj ((hcastFb ▸ hfbS).symm.trans edit.atHeader)
              obtain ⟨hposAt, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
              simp only [BeamcProofs.Ssa.deref_val, ← hblkEq, hEmpty] at hposAt
              simp at hposAt
            have hneHVal : (UScalar.cast .Usize fb : Usize).val ≠ h.val :=
              fun hEq => hneH (UScalar.eq_of_val_eq hEq)
            refine ⟨UScalar.cast .Usize fb, ⟨fbBlkS, by simpa [cast_usize] using hfbS⟩,
              hneHVal, fun hreach => ?_, by simp, by simp⟩
            obtain ⟨succ, hsucc, hmem⟩ := (hwf.cfgSuccsComplete bU blkS hblkS).2 ins fb hinsMem (hfailPred fb rfl)
            exact FailureReachable.next hreach hsucc hmem hneH

/-- Helper: `CoreToFullSsa.directCall` compatibility across `before` and `after` for both
`.keepMany` (retained `CallDirect`) and `.tail` (`TailCallDirect`). -/
private theorem hoist_directCall_compat {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    {callee : ssa.FuncId} {argsS argsT : List ssa.ValId} {modeS modeT : CallMode}
    {tS tT : FullSsa.Term}
    (hlen : argsT.length = argsS.length)
    (hmode : (modeS = .tail ∧ modeT = .tail) ∨
      ∃ dsts : List ssa.ValId,
        modeS = .keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val)) ∧
        modeT = .keepMany (dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val)))
    (hdcS : (bridge directCall) before.mod_atom.val lay.proj.entryBlkS.params.val lay.proj.linkBefore callee argsS modeS = some tS)
    (hdcT : (bridge directCall) after.mod_atom.val lay.proj.entryBlkT.params.val lay.proj.linkAfter callee argsT modeT = some tT) :
    ((∃ pcS pcT,
        tS = .callDirect pcS (argsS.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) modeS ∧
        tT = .callDirect pcT (argsT.map (CoreToFullSsa.operand lay.proj.entryBlkT.params.val)) modeT ∧
        HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
          lay.proj.modAtom pcS pcT argsS.length) ∨
     (∃ pcS pcT params,
        tS = .callWorker pcS params (argsS.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) modeS ∧
        tT = .callWorker pcT params (argsT.map (CoreToFullSsa.operand lay.proj.entryBlkT.params.val)) modeT ∧
        HoistCallTargetRel lay.proj.modAtom lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.arrS.size lay.proj.arrT.size lay.proj.entryBlkS.params.val.length
          lay.proj.modAtom pcS pcT argsS.length) ∨
     (∃ modAtom funAtom,
        tS = .callImport modAtom funAtom (argsS.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) modeS ∧
        tT = .callImport modAtom funAtom (argsT.map (CoreToFullSsa.operand lay.proj.entryBlkT.params.val)) modeT)) := by
  have hmodEq : after.mod_atom.val = before.mod_atom.val :=
    congrArg UScalar.val (hoist_struct edit).2.1
  unfold_bridge_at directCall at hdcS
  unfold_bridge_at directCall at hdcT
  cases hcalS : lay.proj.linkBefore.callee callee with
  | none => simp [hcalS] at hdcS
  | some pS =>
    rcases pS with ⟨fS, pcS⟩
    obtain ⟨fT, pcT, hcalT, hmodF, hfunF, hconvF, hptF, hrtF, hrelF⟩ := hlink.calleeRel callee fS pcS hcalS
    simp only [hcalS] at hdcS
    simp only [hcalT] at hdcT
    dsimp only [Bind.bind, Option.bind] at hdcS hdcT
    by_cases hneLen : fS.param_types.val.length ≠ argsS.length
    · simp [hneLen] at hdcS
    · have hEqLen : fS.param_types.val.length = argsS.length := Classical.not_not.mp hneLen
      have hneLenT : ¬ fT.param_types.val.length ≠ argsT.length := by rw [hptF, hlen]; exact hneLen
      simp only [hneLen, ↓reduceIte] at hdcS
      simp only [hneLenT, ↓reduceIte] at hdcT
      -- Discharge `returnsMatch` by splitting on `hmode` directly so `hdcS`/`hdcT` simplify cleanly
      have hrmRed :
          (match fS.conv with
            | .Boxed =>
              if fS.mod_atom.val = before.mod_atom.val then
                some (.callDirect pcS (argsS.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) modeS)
              else if lay.proj.linkBefore.exportId fS.mod_atom.val fS.fun_atom.val argsS.length = some callee then
                some (.callImport fS.mod_atom.val fS.fun_atom.val (argsS.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) modeS)
              else none
            | .UnboxedWorker =>
              if fS.mod_atom.val ≠ before.mod_atom.val then none
              else do
                let params ← fS.param_types.val.mapM (bridge callRep)
                return .callWorker pcS params (argsS.map (CoreToFullSsa.operand lay.proj.entryBlkS.params.val)) modeS) = some tS ∧
          (match fT.conv with
            | .Boxed =>
              if fT.mod_atom.val = after.mod_atom.val then
                some (.callDirect pcT (argsT.map (CoreToFullSsa.operand lay.proj.entryBlkT.params.val)) modeT)
              else if lay.proj.linkAfter.exportId fT.mod_atom.val fT.fun_atom.val argsT.length = some callee then
                some (.callImport fT.mod_atom.val fT.fun_atom.val (argsT.map (CoreToFullSsa.operand lay.proj.entryBlkT.params.val)) modeT)
              else none
            | .UnboxedWorker =>
              if fT.mod_atom.val ≠ after.mod_atom.val then none
              else do
                let params ← fT.param_types.val.mapM (bridge callRep)
                return .callWorker pcT params (argsT.map (CoreToFullSsa.operand lay.proj.entryBlkT.params.val)) modeT) = some tT := by
        rcases hmode with ⟨rfl, rfl⟩ | ⟨dsts, rfl, rfl⟩
        · exact ⟨hdcS, hdcT⟩
        · simp only [List.length_map] at hdcS hdcT
          cases hb : (fS.ret_types.val.length == dsts.length) with
          | false => simp [hb] at hdcS
          | true =>
            simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdcS
            have hbT : (fT.ret_types.val.length == dsts.length) = true := by rw [hrtF]; exact hb
            simp only [hbT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdcT
            exact ⟨hdcS, hdcT⟩
      obtain ⟨hdcS, hdcT⟩ := hrmRed
      cases hconv : fS.conv with
      | Boxed =>
        have hconvT : fT.conv = .Boxed := hconvF.trans hconv
        simp only [hconv] at hdcS
        simp only [hconvT, hmodF, hfunF, hmodEq] at hdcT
        by_cases hsame : fS.mod_atom.val = before.mod_atom.val
        · simp only [hsame, ↓reduceIte] at hdcS hdcT
          cases hdcS; cases hdcT
          left
          refine ⟨pcS, pcT, rfl, rfl, ?_⟩
          rw [← hEqLen]
          exact hrelF (hsame.trans lay.proj.modAtomEq.symm)
        · simp only [hsame, ↓reduceIte, hlink.exportIdEq, hlen] at hdcS hdcT
          by_cases hexp : lay.proj.linkBefore.exportId fS.mod_atom.val fS.fun_atom.val argsS.length = some callee
          · simp only [hexp, ↓reduceIte] at hdcS hdcT
            cases hdcS; cases hdcT
            exact .inr (.inr ⟨fS.mod_atom.val, fS.fun_atom.val, rfl, rfl⟩)
          · simp [hexp] at hdcS
      | UnboxedWorker =>
        have hconvT : fT.conv = .UnboxedWorker := hconvF.trans hconv
        simp only [hconv] at hdcS
        simp only [hconvT, hmodF, hptF, hmodEq] at hdcT
        by_cases hneMod : fS.mod_atom.val ≠ before.mod_atom.val
        · simp [hneMod] at hdcS
        · have hsame : fS.mod_atom.val = before.mod_atom.val := Classical.not_not.mp hneMod
          simp only [hneMod, ↓reduceIte] at hdcS hdcT
          cases hreps : fS.param_types.val.mapM (bridge callRep) with
          | none => simp [hreps] at hdcS
          | some params =>
            simp [hreps] at hdcS
            simp [hreps] at hdcT
            subst tS tT
            right; left
            refine ⟨pcS, pcT, params, rfl, rfl, ?_⟩
            rw [← hEqLen]
            exact hrelF (hsame.trans lay.proj.modAtomEq.symm)

/-- Helper: `after.val_types` only appends `.Term` entries beyond `before.val_types`,
so `isI64` on any value `dst` is invariant between `before` and `after`. -/
private theorem hoist_isI64_eq {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit) (dst : ssa.ValId) :
    (bridge isI64) before dst = (bridge isI64) after dst := by
  unfold_bridge isI64
  unfold_bridge valueType
  cases hvt : before.val_types.val[dst.val]? with
  | some ty => rw [lay.proj.valTypesMono dst ty hvt]
  | none =>
    have hnotI64 : after.val_types.val[dst.val]? ≠ some .I64 := by
      intro hI64
      have hge : before.val_types.val.length ≤ dst.val := List.getElem?_eq_none_iff.mp hvt
      have htermOnly : ∀ {n : Nat} {fn : ssa.SsaFunction} {fxn : opt.facts.Facts},
          EdgeRewrites fi edit.fail edit.position edit.marks edit.incoming before facts n fn fxn →
          ∀ k, before.val_types.val.length ≤ k → fn.val_types.val[k]? ≠ some .I64 := by
        intro n fn fxn rew; induction rew with
        | start => intro k hk; rw [List.getElem?_eq_none hk]; simp
        | @advance _ _ _ fcur _ _ _ _ _ step ih =>
          cases step with
          | existing _ _ => exact ih
          | insert _ _ hem =>
            obtain ⟨em⟩ := hem; have hvtEm := (emitted_struct em).2.2.2.2.2.2.2.1
            intro k hk; rw [hvtEm]
            by_cases hlt : k < fcur.val_types.val.length
            · rw [List.getElem?_append_left hlt]; exact ih k hk
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
              cases k - fcur.val_types.val.length <;> simp
      have h1 := congrArg (fun f : ssa.SsaFunction => f.val_types) (RewriteSubst.apply_subst_rows edit.substituted).2.1
      have h2 := congrArg (fun f : ssa.SsaFunction => f.val_types) edit.preparedEq
      have hprepVt : after.val_types = edit.inserted.val_types := h1.trans h2
      rw [hprepVt] at hI64
      exact htermOnly edit.emitted dst.val hge hI64
    cases hvtT : after.val_types.val[dst.val]? with
    | none => rfl
    | some ty => cases ty <;> first | rfl | exact absurd hvtT hnotI64

/-- **Constructive `HoistRetainedInstrStatic` (`hoist_instr_subst_static`):**
Derives `HoistRetainedInstrStatic lay bU row ins ins'` for ANY retained instruction `(bU, row)`
from `opt.ir.instr_subst_uses`, `CoreToFullSsa.function`, `HoistLinkCompat`, and `HoistBeforeSsaWf`. -/
private theorem hoist_instr_subst_static {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    {bU : Usize} {blkS : ssa.SsaBlock} {row : Nat} {ins ins' : ssa.SsaInstr}
    (hblkS : before.blocks.val[bU.val]? = some blkS)
    (hinsAt : blkS.instrs.val[row]? = some ins)
    (hnotStart : bU.val = h.val → edit.index.val < row)
    (hsub : opt.ir.instr_subst_uses ins edit.rest = ok ins')
    {wS wT : Block}
    (hprojS : CoreToFullSsa.instr before lay.proj.baseBefore lay.proj.entryBlkS.params.val ins lay.proj.linkBefore = some wS)
    (hprojT : CoreToFullSsa.instr after lay.proj.baseAfter lay.proj.entryBlkT.params.val ins' lay.proj.linkAfter = some wT) :
    HoistRetainedInstrStatic lay bU row ins ins' := by
  have hinsMem : ins ∈ blkS.instrs.val := List.mem_of_getElem? hinsAt
  obtain ⟨us, hus, husBnd⟩ := (hwf.usesInBounds bU.val blkS hblkS).1 ins hinsMem
  have husesNonExempt : ∀ (inFail : Bool),
      (inFail = true → FailureReachable before h (UScalar.cast .Usize edit.fail) bU) →
      ∀ u ∈ us.val, u ≠ edit.parameter → ¬ HoistExemptBy before edit inFail u := by
    intro inFail hreach u hu hneP hex
    cases inFail with
    | false =>
      rcases hex with rfl | hge
      · exact hneP rfl
      · exact absurd (husBnd u hu) (Nat.not_lt_of_ge hge)
    | true =>
      rcases hex with (rfl | hge) | hmemP
      · exact hneP rfl
      · exact absurd (husBnd u hu) (Nat.not_lt_of_ge hge)
      · exact hoist_failure_instr_no_hdrParam edit (hreach rfl) hblkS hinsAt hus u hu hmemP
  have hdefs := (hwf.defsDistinctFromStart bU.val blkS hblkS).2 row ins hinsAt hnotStart
  have hvtOfDef : ∀ (d : ssa.ValId) (ty : ssa.ValType), before.val_types.val[d.val]? = some ty → after.val_types.val[d.val]? = some ty :=
    lay.proj.valTypesMono
  have hprimSingleDst : ∀ (dst : ssa.ValId), InstrDefVal ins dst →
      ∀ (dsts : List ssa.ValId),
        [CoreToFullSsa.slot lay.proj.entryBlkS.params.val dst] =
          dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) →
        [CoreToFullSsa.slot lay.proj.entryBlkT.params.val dst] =
          dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) →
        ∀ d ∈ dsts, d ≠ edit.result ∧ d ≠ edit.parameter := by
    intro dst hdef dsts hmapS _ d hd
    cases dsts with
    | nil => simp at hmapS
    | cons d0 rest =>
      cases rest with
      | cons _ _ => simp at hmapS
      | nil =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmapS
        have hd0 : d0 = dst := CoreToFullSsa.slot_injective _ hmapS.symm
        rcases List.mem_singleton.mp hd with rfl
        exact hd0 ▸ hdefs.1 dst hdef
  have hprimNoDst : ∀ (dsts : List ssa.ValId),
      [] = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val) →
      [] = dsts.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val) →
      ∀ d ∈ dsts, d ≠ edit.result ∧ d ≠ edit.parameter := by
    intro dsts hmapS _ d hd
    cases dsts with
    | nil => cases hd
    | cons _ _ => simp at hmapS
  cases ins with
  | ConstSmall dst n =>
    simp only [opt.ir.instr_subst_uses] at hsub
    cases Result.ok_injective hsub
    have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at smallValue at hprojS
    unfold_bridge_at smallValue at hprojT
    unfold_bridge_at valueType at hprojS
    unfold_bridge_at valueType at hprojT
    unfold_bridge_at operation at hprojS
    unfold_bridge_at operation at hprojT
    cases hvt : before.val_types.val[dst.val]? with
    | none => simp [hvt] at hprojS
    | some ty =>
      have hvtT := hvtOfDef dst ty hvt
      simp only [hvt] at hprojS; simp only [hvtT] at hprojT
      cases ty <;> simp at hprojS hprojT
      · subst wS wT
        exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
          (hprimSingleDst dst rfl) trivial
      · subst wS wT
        exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
          (hprimSingleDst dst rfl) trivial
      · by_cases hn0 : n.val = 0
        · simp only [hn0, ↓reduceIte] at hprojS hprojT
          dsimp only [Bind.bind, Option.bind] at hprojS hprojT
          cases hprojS; cases hprojT
          exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
            (hprimSingleDst dst rfl) trivial
        · by_cases hn1 : n.val = 1
          · simp only [hn1, ↓reduceIte] at hprojS hprojT
            dsimp only [Bind.bind, Option.bind] at hprojS hprojT
            cases hprojS; cases hprojT
            exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
              (hprimSingleDst dst rfl) trivial
          · simp [hn0, hn1] at hprojS
  | ConstAtom dst atom =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | ConstNil dst =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | ConstLiteral dst id =>
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at valueType at hprojS; unfold_bridge_at valueType at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hvt : before.val_types.val[dst.val]? with
    | none => simp [hvt] at hprojS
    | some ty =>
      cases ty <;> simp [hvt] at hprojS
      have hvtT := hvtOfDef dst .Term hvt
      simp only [hvtT, lay.proj.literalEq] at hprojT
      cases hlit : lay.proj.linkBefore.literal id.val with
      | none => simp [hlit] at hprojS
      | some v =>
        simp only [hlit] at hprojS hprojT; cases hprojS; cases hprojT
        exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
          (hprimSingleDst dst rfl) trivial
  | ConstFloatBits dst bits =>
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at valueType at hprojS; unfold_bridge_at valueType at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hvt : before.val_types.val[dst.val]? with
    | none => simp [hvt] at hprojS
    | some ty =>
      have hvtT := hvtOfDef dst ty hvt
      simp only [hvt] at hprojS; simp only [hvtT] at hprojT
      cases ty <;> simp at hprojS hprojT
      · subst wS wT
        exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
          (hprimSingleDst dst rfl) trivial
      · subst wS wT
        exact .prim hus (by simp [opt.ir.instr_subst_uses]) hprojS0 hprojT0 rfl husesNonExempt
          (hprimSingleDst dst rfl) trivial
  | BoxI64 dst src =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | UnboxI64 dst src fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hcS : (bridge continuation) before lay.proj.baseBefore (some fail) with
    | none => simp [hcS] at hprojS
    | some eS =>
      cases hcT : (bridge continuation) after lay.proj.baseAfter (some fail) with
      | none => simp [hcT] at hprojT
      | some eT =>
        simp only [hcS] at hprojS; simp only [hcT] at hprojT
        dsimp only [Bind.bind, Option.bind] at hprojS hprojT
        cases hprojS; cases hprojT
        exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl)
          (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => Option.some.inj hEq |>.symm) hcS hcT)
  | Add dst lhs rhs fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at arith at hprojS; unfold_bridge_at arith at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hcS : (bridge continuation) before lay.proj.baseBefore fail with
    | none => simp [hcS] at hprojS
    | some eS =>
      cases hcT : (bridge continuation) after lay.proj.baseAfter fail with
      | none => simp [hcT] at hprojT
      | some eT =>
        simp only [hcS] at hprojS; simp only [hcT] at hprojT
        dsimp only [Bind.bind, Option.bind] at hprojS hprojT
        cases hprojS; cases hprojT
        exact .prim hus hsub0 hprojS0 hprojT0
          (by rw [hoist_isI64_eq lay dst]) husesNonExempt (hprimSingleDst dst rfl)
          (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => by subst hEq; rfl) hcS hcT)
  | Sub dst lhs rhs fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at arith at hprojS; unfold_bridge_at arith at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hcS : (bridge continuation) before lay.proj.baseBefore fail with
    | none => simp [hcS] at hprojS
    | some eS =>
      cases hcT : (bridge continuation) after lay.proj.baseAfter fail with
      | none => simp [hcT] at hprojT
      | some eT =>
        simp only [hcS] at hprojS; simp only [hcT] at hprojT
        dsimp only [Bind.bind, Option.bind] at hprojS hprojT
        cases hprojS; cases hprojT
        exact .prim hus hsub0 hprojS0 hprojT0
          (by rw [hoist_isI64_eq lay dst]) husesNonExempt (hprimSingleDst dst rfl)
          (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => by subst hEq; rfl) hcS hcT)
  | Mul dst lhs rhs fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at arith at hprojS; unfold_bridge_at arith at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hcS : (bridge continuation) before lay.proj.baseBefore fail with
    | none => simp [hcS] at hprojS
    | some eS =>
      cases hcT : (bridge continuation) after lay.proj.baseAfter fail with
      | none => simp [hcT] at hprojT
      | some eT =>
        simp only [hcS] at hprojS; simp only [hcT] at hprojT
        dsimp only [Bind.bind, Option.bind] at hprojS hprojT
        cases hprojS; cases hprojT
        exact .prim hus hsub0 hprojS0 hprojT0
          (by rw [hoist_isI64_eq lay dst]) husesNonExempt (hprimSingleDst dst rfl)
          (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => by subst hEq; rfl) hcS hcT)
  | IntDiv dst lhs rhs fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at divide at hprojS; unfold_bridge_at divide at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    unfold_bridge_at valueType at hprojS; unfold_bridge_at valueType at hprojT
    cases hdS : before.val_types.val[dst.val]? with
    | none => simp [hdS] at hprojS
    | some td =>
      cases hlS : before.val_types.val[lhs.val]? with
      | none => simp [hdS, hlS] at hprojS
      | some tl =>
        cases hrS : before.val_types.val[rhs.val]? with
        | none => simp [hdS, hlS, hrS] at hprojS
        | some tr =>
          have hdT := hvtOfDef dst td hdS
          have hlT := hoist_valueType_subst lay hwf lhs hlS
          have hrT := hoist_valueType_subst lay hwf rhs hrS
          simp only [hdS, hlS, hrS] at hprojS
          simp only [hdT, hlT, hrT] at hprojT
          cases hcS : (bridge continuation) before lay.proj.baseBefore (some fail) with
          | none => cases td <;> cases tl <;> cases tr <;> simp [hcS] at hprojS
          | some eS =>
            cases hcT : (bridge continuation) after lay.proj.baseAfter (some fail) with
            | none => cases td <;> cases tl <;> cases tr <;> simp [hcT] at hprojT
            | some eT =>
              cases td <;> cases tl <;> cases tr <;> simp [hcS] at hprojS <;> simp [hcT] at hprojT
              all_goals (
                subst wS wT
                exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl)
                  (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => (Option.some.inj hEq).symm) hcS hcT))
  | IntRem dst lhs rhs fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at divide at hprojS; unfold_bridge_at divide at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    unfold_bridge_at valueType at hprojS; unfold_bridge_at valueType at hprojT
    cases hdS : before.val_types.val[dst.val]? with
    | none => simp [hdS] at hprojS
    | some td =>
      cases hlS : before.val_types.val[lhs.val]? with
      | none => simp [hdS, hlS] at hprojS
      | some tl =>
        cases hrS : before.val_types.val[rhs.val]? with
        | none => simp [hdS, hlS, hrS] at hprojS
        | some tr =>
          have hdT := hvtOfDef dst td hdS
          have hlT := hoist_valueType_subst lay hwf lhs hlS
          have hrT := hoist_valueType_subst lay hwf rhs hrS
          simp only [hdS, hlS, hrS] at hprojS
          simp only [hdT, hlT, hrT] at hprojT
          cases hcS : (bridge continuation) before lay.proj.baseBefore (some fail) with
          | none => cases td <;> cases tl <;> cases tr <;> simp [hcS] at hprojS
          | some eS =>
            cases hcT : (bridge continuation) after lay.proj.baseAfter (some fail) with
            | none => cases td <;> cases tl <;> cases tr <;> simp [hcT] at hprojT
            | some eT =>
              cases td <;> cases tl <;> cases tr <;> simp [hcS] at hprojS <;> simp [hcT] at hprojT
              all_goals (
                subst wS wT
                exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl)
                  (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => (Option.some.inj hEq).symm) hcS hcT))
  | CmpEq dst lhs rhs =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at isI64 at hprojS; unfold_bridge_at isI64 at hprojT
    unfold_bridge_at valueType at hprojS; unfold_bridge_at valueType at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hlS : before.val_types.val[lhs.val]? with
    | none => simp [hlS] at hprojS
    | some tl =>
      cases hrS : before.val_types.val[rhs.val]? with
      | none => simp [hlS, hrS] at hprojS
      | some tr =>
        cases hdS : before.val_types.val[dst.val]? with
        | none => cases tl <;> cases tr <;> simp [hlS, hrS, hdS, CoreToFullSsa.intComparison] at hprojS
        | some td =>
          have hlT := hoist_valueType_subst lay hwf lhs hlS
          have hrT := hoist_valueType_subst lay hwf rhs hrS
          have hdT := hvtOfDef dst td hdS
          simp only [hlS, hrS, hdS] at hprojS
          simp only [hlT, hrT, hdT] at hprojT
          cases tl <;> cases tr <;> cases td <;> simp [CoreToFullSsa.intComparison] at hprojS hprojT
          all_goals (
            subst wS wT
            exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial)
  | CmpLt dst lhs rhs =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at isI64 at hprojS; unfold_bridge_at isI64 at hprojT
    unfold_bridge_at valueType at hprojS; unfold_bridge_at valueType at hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hlS : before.val_types.val[lhs.val]? with
    | none => simp [hlS] at hprojS
    | some tl =>
      cases hrS : before.val_types.val[rhs.val]? with
      | none => simp [hlS, hrS] at hprojS
      | some tr =>
        cases hdS : before.val_types.val[dst.val]? with
        | none => cases tl <;> cases tr <;> simp [hlS, hrS, hdS, CoreToFullSsa.intComparison] at hprojS
        | some td =>
          have hlT := hoist_valueType_subst lay hwf lhs hlS
          have hrT := hoist_valueType_subst lay hwf rhs hrS
          have hdT := hvtOfDef dst td hdS
          simp only [hlS, hrS, hdS] at hprojS
          simp only [hlT, hrT, hdT] at hprojT
          cases tl <;> cases tr <;> cases td <;> simp [CoreToFullSsa.intComparison] at hprojS hprojT
          all_goals (
            subst wS wT
            exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial)
  | MakeTuple dst elems b =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub
    obtain ⟨s1, _, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | TupleGet dst src index =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | MakeCons _ _ _ => simp [CoreToFullSsa.instr] at hprojS
  | ConsHead dst src =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | ConsTail dst src =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | CallDirect dsts callee args fail =>
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hprojS
    | none =>
      have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub
      obtain ⟨s1, hrall, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
      cases Result.ok_injective hsub
      have hs1Len : s1.val.length = args.val.length := by
        rw [RewriteSubst.operand_rows hrall]; exact List.length_map _
      simp only [CoreToFullSsa.instr] at hprojS hprojT
      cases hdcS : (bridge directCall) before.mod_atom.val lay.proj.entryBlkS.params.val lay.proj.linkBefore
          callee args.val (.keepMany (dsts.val.map (CoreToFullSsa.slot lay.proj.entryBlkS.params.val))) with
      | none => simp [hdcS] at hprojS
      | some ctS =>
        cases hdcT : (bridge directCall) after.mod_atom.val lay.proj.entryBlkT.params.val lay.proj.linkAfter
            callee s1.val (.keepMany (dsts.val.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val))) with
        | none =>
          change ((bridge directCall) after.mod_atom.val lay.proj.entryBlkT.params.val lay.proj.linkAfter
            callee s1.val (.keepMany (dsts.val.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val)))).map Block.control = some wT at hprojT
          simp [hdcT] at hprojT
        | some ctT =>
          change ((bridge directCall) after.mod_atom.val lay.proj.entryBlkT.params.val lay.proj.linkAfter
            callee s1.val (.keepMany (dsts.val.map (CoreToFullSsa.slot lay.proj.entryBlkT.params.val)))).map Block.control = some wT at hprojT
          simp only [hdcS, Option.map_some] at hprojS
          simp only [hdcT, Option.map_some] at hprojT
          cases hprojS; cases hprojT
          have hcompat := hoist_directCall_compat lay hlink hs1Len (.inr ⟨dsts.val, rfl, rfl⟩) hdcS hdcT
          refine .control hus hsub0 hprojS0 hprojT0 husesNonExempt ?_ hdefs.2 ?_
          · intro dsts' callee' args' s1' hEq1 hEq2
            cases hEq1; cases hEq2
            rcases hcompat with ⟨pcS, pcT, h1, h2, _⟩ | ⟨pcS, pcT, params, h1, h2, _⟩ | ⟨m, fn, h1, h2⟩
            · exact .inl ⟨pcS, pcT, h1, h2⟩
            · exact .inr (.inl ⟨pcS, pcT, params, h1, h2⟩)
            · exact .inr (.inr ⟨m, fn, h1, h2⟩)
          · intro pcS pcT dsts' argsS argsT hcases
            rcases hcompat with ⟨pcS0, pcT0, h1, h2, hrel⟩ | ⟨pcS0, pcT0, params0, h1, h2, hrel⟩ | ⟨m, fn, h1, h2⟩
            · rcases hcases with ⟨h1', h2'⟩ | ⟨_, h1', _⟩
              · rw [h1] at h1'; rw [h2] at h2'
                injection h1' with hpc1 hargs1 _
                injection h2' with hpc2 _ _
                subst hpc1 hpc2 hargs1
                simpa [List.length_map] using hrel
              · rw [h1] at h1'; cases h1'
            · rcases hcases with ⟨h1', _⟩ | ⟨_, h1', h2'⟩
              · rw [h1] at h1'; cases h1'
              · rw [h1] at h1'; rw [h2] at h2'
                injection h1' with hpc1 _ hargs1 _
                injection h2' with hpc2 _ _ _
                subst hpc1 hpc2 hargs1
                simpa [List.length_map] using hrel
            · rcases hcases with ⟨h1', _⟩ | ⟨_, h1', _⟩ <;> (rw [h1] at h1'; cases h1')
  | CallBif dst modAtom funAtom args fail =>
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hprojS
    | none =>
      have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub
      obtain ⟨s1, _, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
      cases Result.ok_injective hsub
      simp only [CoreToFullSsa.instr] at hprojS hprojT
      cases hprojS; cases hprojT
      refine .control hus hsub0 hprojS0 hprojT0 husesNonExempt (fun _ _ _ _ h => by cases h) hdefs.2 ?_
      intro _ _ _ _ _ hcases; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
  | CallApply dst modVal funVal args fail =>
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hprojS
    | none =>
      have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, RewriteSubst.lookup, lift, bind_ok] at hsub
      obtain ⟨s1, _, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
      cases Result.ok_injective hsub
      simp only [CoreToFullSsa.instr] at hprojS hprojT
      cases hprojS; cases hprojT
      refine .control hus hsub0 hprojS0 hprojT0 husesNonExempt (fun _ _ _ _ h => by cases h) hdefs.2 ?_
      intro _ _ _ _ _ hcases; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
  | Send dst pid msg b =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, RewriteSubst.lookup, bind_ok] at hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt (hprimSingleDst dst rfl) trivial
  | RecvPeek _ _ => simp [CoreToFullSsa.instr] at hprojS
  | RecvWait _ _ => simp [CoreToFullSsa.instr] at hprojS
  | RecvRemove =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT; cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt hprimNoDst trivial
  | RedsCheck cost =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT; cases hprojS; cases hprojT
    refine .control hus hsub0 hprojS0 hprojT0 husesNonExempt (fun _ _ _ _ h => by cases h) hdefs.2 ?_
    intro _ _ _ _ _ hcases; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
  | HeapCheck words =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT; cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt hprimNoDst trivial
  | Line n =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses] at hsub; cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT; cases hprojS; cases hprojT
    exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt hprimNoDst trivial
  | MakeFun dst id free =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub
    obtain ⟨s1, hrall, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    have hs1Len : s1.val.length = free.val.length := by
      rw [RewriteSubst.operand_rows hrall]; exact List.length_map _
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    unfold_bridge_at operation at hprojS; unfold_bridge_at operation at hprojT
    cases hcalS : lay.proj.linkBefore.callee id with
    | none => simp [hcalS] at hprojS
    | some pS =>
      rcases pS with ⟨fS, pcS⟩
      obtain ⟨fT, pcT, hcalT, hmodF, _, _, _, _, _⟩ := hlink.calleeRel id fS pcS hcalS
      rw [hcalS] at hprojS; dsimp only [Bind.bind, Option.bind] at hprojS
      rw [hcalT] at hprojT; dsimp only [Bind.bind, Option.bind] at hprojT
      cases hfunS : lay.proj.linkBefore.funs fS.mod_atom.val id.val with
      | none => simp [hfunS] at hprojS
      | some feS =>
        obtain ⟨feT, hfunT, hsigEq⟩ := hlink.funsSigEq fS.mod_atom.val id.val feS hfunS
        rw [hfunS] at hprojS; dsimp only [Bind.bind, Option.bind] at hprojS
        rw [hmodF, hfunT] at hprojT; dsimp only [Bind.bind, Option.bind] at hprojT
        rw [hsigEq] at hprojT
        by_cases hcap : feS.signature.captures = free.val.length
        · have hcapT : feS.signature.captures = ({ slice := s1 } : alloc.vec.Vec ssa.ValId).val.length := by
            change feS.signature.captures = s1.val.length; omega
          simp only [hcap, ↓reduceIte] at hprojS
          simp only [hcapT, ↓reduceIte] at hprojT
          cases hprojS; cases hprojT
          exact .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt
            (hprimSingleDst dst rfl) trivial
        · simp [hcap] at hprojS
  | CallFun dst funId args fail =>
    cases fail with
    | some _ => simp [CoreToFullSsa.instr] at hprojS
    | none =>
      have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
      simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, RewriteSubst.lookup, lift, bind_ok] at hsub
      obtain ⟨s1, _, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
      cases Result.ok_injective hsub
      simp only [CoreToFullSsa.instr] at hprojS hprojT
      cases hprojS; cases hprojT
      refine .control hus hsub0 hprojS0 hprojT0 husesNonExempt (fun _ _ _ _ h => by cases h) hdefs.2 ?_
      intro _ _ _ _ _ hcases; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
  | Prim dsts op args fail =>
    have hsub0 := hsub; have hprojS0 := hprojS; have hprojT0 := hprojT
    simp only [opt.ir.instr_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub
    obtain ⟨s1, _, hsub⟩ := (bind_eq_ok _ _ _).mp hsub
    cases Result.ok_injective hsub
    simp only [CoreToFullSsa.instr] at hprojS hprojT
    cases op with
    | Bif idx modAtom funAtom =>
      cases fail with
      | some _ => simp [CoreToFullSsa.prim] at hprojS
      | none =>
        cases hdsts : dsts.val with
        | nil => simp [hdsts] at hprojS
        | cons d0 rest =>
          cases rest with
          | cons _ _ => simp [hdsts] at hprojS
          | nil =>
            simp only [hdsts] at hprojS hprojT
            cases hprojS; cases hprojT
            refine .control hus hsub0 hprojS0 hprojT0 husesNonExempt (fun _ _ _ _ h => by cases h) hdefs.2 ?_
            intro _ _ _ _ _ hcases; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
    | _ =>
      cases hop : CoreToFullSsa.prim _ with
      | none => rw [hop] at hprojS; cases hprojS
      | some p =>
        rw [hop] at hprojS hprojT
        dsimp only [Bind.bind, Option.bind] at hprojS hprojT
        cases hcS : (bridge continuation) before lay.proj.baseBefore fail with
        | none => simp [hcS] at hprojS
        | some eS =>
          cases hcT : (bridge continuation) after lay.proj.baseAfter fail with
          | none => simp [hcT] at hprojT
          | some eT =>
            simp only [hcS] at hprojS; simp only [hcT] at hprojT
            cases hprojS; cases hprojT
            refine .prim hus hsub0 hprojS0 hprojT0 rfl husesNonExempt ?_
              (hoist_continuation_match lay hwf hblkS hinsMem (fun fb hEq => by subst hEq; rfl) hcS hcT)
            intro dsts' hmapS _ d hd
            have hdstsEq : dsts' = dsts.val := by
              have hlenEq : dsts.val.length = dsts'.length := by
                have := congrArg List.length hmapS; simpa using this
              apply List.ext_getElem (by omega)
              intro i hi1 hi2
              have hgi := congrArg (fun l => l[i]?) hmapS
              simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
                Option.map_some, Option.some.injEq] at hgi
              exact (CoreToFullSsa.slot_injective _ hgi).symm
            exact hdefs.1 d (by change d ∈ dsts.val; rw [← hdstsEq]; exact hd)

/-- **Constructive `HoistRetainedTermStatic` (`hoist_term_subst_static`):**
Derives `HoistRetainedTermStatic lay bU blkS blkT` for ANY non-plain-predecessor block `bU`. -/
private noncomputable def hoist_term_subst_static {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    {bU : Usize} {blkS blkT : ssa.SsaBlock}
    (hblkS : before.blocks.val[bU.val]? = some blkS)
    (hblkT : after.blocks.val[bU.val]? = some blkT)
    (hrowLen : (if bU.val = h.val ∧ edit.index.val < blkS.instrs.val.length then
      blkS.instrs.val.length - 1 else blkS.instrs.val.length) = blkT.instrs.val.length)
    (hsub : opt.ir.term_subst_uses blkS.term edit.rest = ok blkT.term) :
    HoistRetainedTermStatic lay bU blkS blkT := by
  have husEx := (hwf.usesInBounds bU.val blkS hblkS).2
  have hprojSEx := (core_block_projections lay.proj.funcS lay.proj.entryS (List.mem_of_getElem? hblkS)).2
  have hprojTEx := (core_block_projections lay.proj.funcT lay.proj.entryT (List.mem_of_getElem? hblkT)).2
  let us := Classical.choose husEx
  have hus : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us := (Classical.choose_spec husEx).1
  have husBnd : ∀ u ∈ us.val, u.val < before.val_types.val.length := (Classical.choose_spec husEx).2
  let ftS := Classical.choose hprojSEx
  have hftS : CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blkS.term lay.proj.linkBefore = some ftS :=
    Classical.choose_spec hprojSEx
  let ftT := Classical.choose hprojTEx
  have hftT : CoreToFullSsa.term after lay.proj.baseAfter lay.proj.entryBlkT.params.val lay.proj.localAfter blkT.term lay.proj.linkAfter = some ftT :=
    Classical.choose_spec hprojTEx
  refine {
    rowLenEq := hrowLen
    us := us
    ftS := ftS
    ftT := ftT
    uses := hus
    subst := hsub
    projS := hftS
    projT := hftT
    usesNonExempt := by
      intro inFail hreach u hu hneP hex
      cases inFail with
      | false =>
        rcases hex with rfl | hge
        · exact hneP rfl
        · exact absurd (husBnd u hu) (Nat.not_lt_of_ge hge)
      | true =>
        rcases hex with (rfl | hge) | hmemP
        · exact hneP rfl
        · exact absurd (husBnd u hu) (Nat.not_lt_of_ge hge)
        · exact hoist_failure_term_no_hdrParam edit (hreach rfl) hblkS hus u hu hmemP
    directCompat := by
      intro callee args s1 htmS htmT
      have hsub' := hsub
      rw [htmS, htmT] at hsub'
      simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub'
      obtain ⟨s1', hrall, hsub'⟩ := (bind_eq_ok _ _ _).mp hsub'
      cases Result.ok_injective hsub'
      have hs1Len : s1.val.length = args.val.length := by rw [RewriteSubst.operand_rows hrall]; exact List.length_map _
      have hftS' := hftS; have hftT' := hftT
      rw [htmS] at hftS'; rw [htmT] at hftT'
      simp only [CoreToFullSsa.term] at hftS' hftT'
      cases hcalS : lay.proj.linkBefore.callee callee with
      | some pS =>
        rcases pS with ⟨fS, pcS⟩
        obtain ⟨fT, pcT, hcalT, _⟩ := hlink.calleeRel callee fS pcS hcalS
        simp only [hcalS] at hftS'; simp only [hcalT] at hftT'
        rcases hoist_directCall_compat lay hlink hs1Len (.inl ⟨rfl, rfl⟩) hftS' hftT' with
          ⟨p1, p2, h1, h2, _⟩ | ⟨p1, p2, ps, h1, h2, _⟩ | ⟨m, fn, h1, h2⟩
        · exact .inl ⟨p1, p2, h1, h2⟩
        · exact .inr (.inl ⟨p1, p2, ps, h1, h2⟩)
        · exact .inr (.inr ⟨m, fn, h1, h2⟩)
      | none =>
        have hcalT := hlink.calleeNone callee hcalS
        simp only [hcalS] at hftS'; simp only [hcalT] at hftT'
        cases hlocS : lay.proj.localBefore callee with
        | none => simp [hlocS] at hftS'
        | some pcS =>
          obtain ⟨pcT, hlocT, _⟩ := hlink.localRel callee pcS args.val.length hcalS hlocS
          simp only [hlocS, Option.map_some] at hftS'
          simp only [hlocT, Option.map_some] at hftT'
          exact .inl ⟨pcS, pcT, (Option.some.inj hftS').symm, (Option.some.inj hftT').symm⟩
    jumpEdgeStatic := by
      intro dst args dstBlkS hedge hdstS
      refine ⟨fun _ _ => (hwf.cfgSuccsComplete bU blkS hblkS).1 dst args hedge, cast_usize dst, ?_⟩
      intro hne
      exact (hwf.defsDistinctFromStart dst.val dstBlkS hdstS).1 hne
    tailLocalTarget := by
      intro pcS pcT argsS argsT hcases
      have hsub' := hsub
      cases htm : blkS.term with
      | TailCallDirect callee args =>
        rw [htm] at hsub' hftS
        simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at hsub'
        obtain ⟨s1', hrall, hsub'⟩ := (bind_eq_ok _ _ _).mp hsub'
        have htmT : blkT.term = .TailCallDirect callee { slice := s1' } := (Result.ok_injective hsub').symm
        rw [htmT] at hftT
        have hs1Len : s1'.val.length = args.val.length := by rw [RewriteSubst.operand_rows hrall]; exact List.length_map _
        simp only [CoreToFullSsa.term] at hftS hftT
        cases hcalS : lay.proj.linkBefore.callee callee with
        | some pS =>
          rcases pS with ⟨fS, pcS0⟩
          obtain ⟨fT, pcT0, hcalT, _⟩ := hlink.calleeRel callee fS pcS0 hcalS
          simp only [hcalS] at hftS; simp only [hcalT] at hftT
          rcases hoist_directCall_compat lay hlink hs1Len (.inl ⟨rfl, rfl⟩) hftS hftT with
            ⟨p1, p2, h1, h2, hrel⟩ | ⟨p1, p2, ps, h1, h2, hrel⟩ | ⟨_, _, h1, _⟩
          · rcases hcases with ⟨h1', h2'⟩ | ⟨_, h1', _⟩
            · rw [h1] at h1'; rw [h2] at h2'; cases h1'; cases h2'
              simpa [List.length_map] using hrel
            · rw [h1] at h1'; cases h1'
          · rcases hcases with ⟨h1', _⟩ | ⟨_, h1', h2'⟩
            · rw [h1] at h1'; cases h1'
            · rw [h1] at h1'; rw [h2] at h2'; cases h1'; cases h2'
              simpa [List.length_map] using hrel
          · rcases hcases with ⟨h1', _⟩ | ⟨_, h1', _⟩ <;> (rw [h1] at h1'; cases h1')
        | none =>
          have hcalT := hlink.calleeNone callee hcalS
          simp only [hcalS] at hftS; simp only [hcalT] at hftT
          cases hlocS : lay.proj.localBefore callee with
          | none => simp [hlocS] at hftS
          | some pcS0 =>
            obtain ⟨pcT0, hlocT, hrel⟩ := hlink.localRel callee pcS0 args.val.length hcalS hlocS
            simp only [hlocS, Option.map_some] at hftS
            simp only [hlocT, Option.map_some] at hftT
            have h1Eq := (Option.some.inj hftS).symm
            have h2Eq := (Option.some.inj hftT).symm
            rcases hcases with ⟨h1', h2'⟩ | ⟨_, h1', _⟩
            · rw [h1Eq] at h1'; rw [h2Eq] at h2'; cases h1'; cases h2'
              simpa [List.length_map] using hrel
            · rw [h1Eq] at h1'; cases h1'
      | Return _ => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | Jump dst args =>
        rw [htm] at hftS; simp only [CoreToFullSsa.term] at hftS
        cases he : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val dst args.val with
        | none => simp [he] at hftS
        | some e =>
          simp [he] at hftS
          rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | Branch cond yes ys no ns =>
        rw [htm] at hftS; simp only [CoreToFullSsa.term] at hftS
        cases he1 : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val yes ys.val with
        | none => simp [he1] at hftS
        | some e1 =>
          cases he2 : CoreToFullSsa.edge before lay.proj.baseBefore lay.proj.entryBlkS.params.val no ns.val with
          | none => simp [he1, he2] at hftS
          | some e2 =>
            simp [he1, he2] at hftS
            rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | TailCallBif _ _ _ => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | TailCallFun _ _ => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | TailCallApply _ _ _ => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | Unreachable => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS; rcases hcases with ⟨h1, _⟩ | ⟨_, h1, _⟩ <;> (rw [← hftS] at h1; cases h1)
      | Raise _ _ => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS
      | Switch _ _ _ _ _ => rw [htm] at hftS; simp [CoreToFullSsa.term] at hftS
  }

private structure HoistPlainPredData {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (b : Nat) where
  blkS : ssa.SsaBlock
  predU32 : U32
  input : ssa.ValId
  curBefore : ssa.SsaFunction
  curAfter : ssa.SsaFunction
  curFacts : opt.facts.Facts
  curNext : opt.facts.Facts
  em : Emitted fi edit.fail predU32 opt.ir.ARM_JUMP edit.position curBefore curAfter curFacts curNext input
  blkSAt : before.blocks.val[b]? = some blkS
  predEq : predU32.val = b
  incMem : (predU32, opt.ir.ARM_JUMP) ∈ edit.incoming.val
  eaInput : opt.rewrite.edge_arg before predU32 opt.ir.ARM_JUMP edit.position = ok (some input)
  pp : PlainPredecessor before h predU32
  origEq : em.original = blkS
  vtGe : before.val_types.val.length ≤ curBefore.val_types.val.length
  vtLt : curBefore.val_types.val.length < edit.inserted.val_types.val.length
  insBlk : edit.inserted.blocks.val[b]? = some { blkS with instrs := em.instructions, term := em.term }

private def HoistPlainPredWitness {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) (b : Nat) : Prop :=
  Nonempty (HoistPlainPredData edit b)

private noncomputable def hoistStatic_plainPred_of_data {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit) {b : Nat} (d : HoistPlainPredData edit b) :
    HoistPlainPredStatic lay b := by
  let blkS := d.blkS
  let predU32 := d.predU32
  let input := d.input
  let curBefore := d.curBefore
  let curAfter := d.curAfter
  let curFacts := d.curFacts
  let curNext := d.curNext
  let em := d.em
  have hblkS := d.blkSAt
  have hpredEq := d.predEq
  have hincMem := d.incMem
  have heaInput := d.eaInput
  have hpp := d.pp
  have horigEq := d.origEq
  have hvtGe := d.vtGe
  have hvtLt := d.vtLt
  have hinsBlk := d.insBlk
  have hhLt : h.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp edit.atHeader).1
  have hhU32 : h.val < 2 ^ 32 := Nat.lt_trans hhLt hwf.blocksBound
  have hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val := by
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hhU32
  have hsubstRows := (RewriteSubst.apply_subst_rows edit.substituted).2.2.2
  have hvt1 := congrArg (fun f : ssa.SsaFunction => f.val_types) (RewriteSubst.apply_subst_rows edit.substituted).2.1
  have hvt2 := congrArg (fun f : ssa.SsaFunction => f.val_types) edit.preparedEq
  have hprepVtEq : after.val_types = edit.inserted.val_types := hvt1.trans hvt2
  have hneH : b ≠ h.val := hpredEq ▸ hpp.1
  have hprepBlk : edit.prepared.blocks.val[b]? = some { blkS with instrs := em.instructions, term := em.term } := by
    rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hneH),
      edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hneH), hinsBlk]
  have hsubstB := hsubstRows b _ hprepBlk
  let blkT := Classical.choose hsubstB
  have hblkTAt : after.blocks.val[b]? = some blkT := (Classical.choose_spec hsubstB).1
  have hrowT := (Classical.choose_spec hsubstB).2
  have htermJumpEx : ∃ target args, blkS.term = .Jump target args := by
    obtain ⟨_, row0, target, args, hrow0, htm0⟩ := hpp
    have hEq : row0 = blkS := Option.some.inj ((hpredEq ▸ hrow0).symm.trans hblkS)
    exact ⟨target, args, hEq ▸ htm0⟩
  let target := Classical.choose htermJumpEx
  let args := Classical.choose (Classical.choose_spec htermJumpEx)
  have htermS0 : blkS.term = .Jump target args := Classical.choose_spec (Classical.choose_spec htermJumpEx)
  have htgtEq : target = UScalar.cast .U32 h :=
    hoist_incoming_jump_target lay hwf predU32 opt.ir.ARM_JUMP blkS target args hincMem (hpredEq ▸ hblkS) htermS0
  have htermS : blkS.term = .Jump (UScalar.cast .U32 h) args := htgtEq ▸ htermS0
  have horigTerm : em.original.term = .Jump (UScalar.cast .U32 h) args :=
    (congrArg ssa.SsaBlock.term horigEq).trans htermS
  have hja := em.jump_argument horigTerm
  have hemTerm : em.term = .Jump (UScalar.cast .U32 h) (args.set edit.position em.fresh) := by
    obtain ⟨r', hr', htr', _⟩ := hja
    have hpl := em.placed
    rw [horigEq] at hpl
    have hrEq : r' = { blkS with instrs := em.instructions, term := em.term } :=
      Option.some.inj (hr'.symm.trans hpl)
    exact (congrArg ssa.SsaBlock.term hrEq).symm.trans htr'
  have hrowInstrs : blkT.instrs.val.length = em.instructions.val.length ∧
      ∀ (k : Nat) (ins0 : ssa.SsaInstr), em.instructions.val[k]? = some ins0 →
        ∃ ins1, blkT.instrs.val[k]? = some ins1 ∧ opt.ir.instr_subst_uses ins0 edit.rest = ok ins1 := by
    obtain ⟨_, _, hri, _⟩ := hrowT
    refine ⟨hri.1.symm, fun k ins0 hk => ?_⟩
    exact hri.2 k ins0 hk
  have hlenApp : em.instructions.val.length = blkS.instrs.val.length + 1 := by
    rw [em.appended, horigEq, List.length_append, List.length_singleton]
  have hstartAt : em.instructions.val[blkS.instrs.val.length]? =
      some (.Prim em.dsts .BsStartMatch em.args (some edit.fail)) := by
    rw [em.appended, horigEq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hsubStart := hrowInstrs.2 blkS.instrs.val.length _ hstartAt
  have hprimEx : ∃ finalArgs renamedInput,
      blkT.instrs.val[em.original.instrs.val.length]? =
        some (.Prim em.dsts .BsStartMatch finalArgs (some edit.fail)) ∧
      finalArgs.val = [renamedInput] ∧
      opt.ir.r input edit.rest = ok renamedInput := by
    obtain ⟨ins1, hins1, hsub1⟩ := hsubStart
    obtain ⟨fA, rI, hinsEq, hfA, hrI⟩ := instr_subst_uses_prim_single hsub1 em.argument
    exact ⟨fA, rI, by rw [horigEq, hins1, hinsEq], hfA, hrI⟩
  let finalArgs := Classical.choose hprimEx
  let renamedInput := Classical.choose (Classical.choose_spec hprimEx)
  have ⟨hactual, hfinalArg, hargSub⟩ := Classical.choose_spec (Classical.choose_spec hprimEx)
  have husEx := (hwf.usesInBounds b blkS hblkS).2
  let us := Classical.choose husEx
  have hus : opt.ir.term_uses blkS.term (alloc.vec.Vec.new ssa.ValId) = ok us := (Classical.choose_spec husEx).1
  have husBnd : ∀ u ∈ us.val, u.val < before.val_types.val.length := (Classical.choose_spec husEx).2
  have husEqArgs : us.val = args.val := by
    have hus' := hus; rw [htermS] at hus'
    exact FactOperands.args_uses hus'
  have hprojSEx := (core_block_projections lay.proj.funcS lay.proj.entryS (List.mem_of_getElem? hblkS)).2
  have hprojTEx := (core_block_projections lay.proj.funcT lay.proj.entryT (List.mem_of_getElem? hblkTAt)).2
  let ftS := Classical.choose hprojSEx
  have hftS : CoreToFullSsa.term before lay.proj.baseBefore lay.proj.entryBlkS.params.val lay.proj.localBefore blkS.term lay.proj.linkBefore = some ftS :=
    Classical.choose_spec hprojSEx
  let ftT := Classical.choose hprojTEx
  have hftT : CoreToFullSsa.term after lay.proj.baseAfter lay.proj.entryBlkT.params.val lay.proj.localAfter blkT.term lay.proj.linkAfter = some ftT :=
    Classical.choose_spec hprojTEx
  have hlenArgs : edit.block.params.val.length = args.val.length := by
    have hftS' := hftS
    rw [htermS] at hftS'
    simp only [CoreToFullSsa.term, CoreToFullSsa.edge, hhCast, edit.atHeader] at hftS'
    by_cases hlen : edit.block.params.val.length = args.val.length
    · exact hlen
    · simp [hlen] at hftS'
  have hpidxLt : edit.position.val < args.val.length := by
    obtain ⟨_, _, _, hmemA⟩ := hja
    have hlt := (List.getElem?_eq_some_iff.mp hmemA).1
    simpa [alloc.vec.Vec.set_val_eq] using hlt
  have hblkPred : before.blocks.val[predU32.val]? = some blkS := by rw [hpredEq]; exact hblkS
  have horigAt : args.val[edit.position.val]? = some input :=
    (edge_arg_jump hblkPred htermS heaInput).2
  have hfreshVal : em.fresh.val = curBefore.val_types.val.length :=
    (emitted_struct em).2.2.2.2.2.2.2.2.1 (by
      have hle := (hoist_val_types_len_le edit).1
      have hbd := hwf.vtBound
      rw [← hprepVtEq] at hvtLt
      omega)
  have hfreshGe : before.val_types.val.length ≤ em.fresh.val := hfreshVal ▸ hvtGe
  exact {
    predU32 := predU32
    predEq := hpredEq
    neHeader := hneH
    arm := opt.ir.ARM_JUMP
    input := input
    original := curBefore
    inserted := curAfter
    oldFacts := curFacts
    newFacts := curNext
    emitted := em
    blkS := blkS
    blkT := blkT
    finalArgs := finalArgs
    renamedInput := renamedInput
    args := args
    argsRewritten := args.set edit.position em.fresh
    tm' := blkT.term
    us := us
    ftS := ftS
    ftT := ftT
    blkSAt := hblkS
    blkTAt := hblkTAt
    origLenEq := congrArg (fun x : ssa.SsaBlock => x.instrs.val.length) horigEq
    targetLenEq := hrowInstrs.1.trans hlenApp
    finalArgument := hfinalArg
    actual := hactual
    argument := hargSub
    inputNeParam := by
      intro hEq
      have hmemUs : edit.parameter ∈ us.val := by
        rw [husEqArgs, ← hEq]; exact List.mem_of_getElem? horigAt
      exact (hsole b blkS hblkS).1 us hus hmemUs
    inputInBounds := husBnd input (by rw [husEqArgs]; exact List.mem_of_getElem? horigAt)
    inputNotHdrParam := by
      intro hreach
      have hbUVal : (UScalar.cast .Usize predU32 : Usize).val = b := by rw [cast_usize, hpredEq]
      exact hoist_failure_term_no_hdrParam edit (hreach _ hbUVal) (hbUVal.symm ▸ hblkS) hus input
        (by rw [husEqArgs]; exact List.mem_of_getElem? horigAt)
    check := hpp
    emittedDstsEq := em.destination
    freshGeBefore := hfreshGe
    freshNeParam := fun hEq => by have := hwf.paramInBounds; rw [← hEq] at this; omega
    freshNeRes := fun hEq => by have := hwf.resInBounds; rw [← hEq] at this; omega
    termS := htermS
    termT := rfl
    uses := hus
    lenArgs := hlenArgs
    lenRew := by simp [alloc.vec.Vec.set_val_eq]
    otherRew := fun j hj => by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hj)]
    pidxLt := hpidxLt
    origAt := horigAt
    nmAt := by rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hpidxLt]
    subst := by
      obtain ⟨_, _, _, hst⟩ := hrowT
      rw [← hemTerm]
      exact hst
    projS := hftS
    projT := hftT
    usesNonExempt := by
      intro inFail hreach u hu hneP hex
      cases inFail with
      | false =>
        rcases hex with rfl | hge
        · exact hneP rfl
        · exact absurd (husBnd u hu) (Nat.not_lt_of_ge hge)
      | true =>
        rcases hex with (rfl | hge) | hmemP
        · exact hneP rfl
        · exact absurd (husBnd u hu) (Nat.not_lt_of_ge hge)
        · have hbUVal : (UScalar.cast .Usize predU32 : Usize).val = b := by rw [cast_usize, hpredEq]
          exact hoist_failure_term_no_hdrParam edit (hreach rfl _ hbUVal) (hbUVal.symm ▸ hblkS) hus u hu hmemP
  }

private noncomputable def hoistStatic_plainPred {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit) (b : Nat) :
    Option (HoistPlainPredStatic lay b) :=
  @dite _ (HoistPlainPredWitness edit b) (Classical.propDecidable _)
    (fun hEx => some (hoistStatic_plainPred_of_data hsole lay hwf (Classical.choice hEx)))
    (fun _ => none)

private theorem hoistStatic_plainPred_not_witness {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hwf : HoistBeforeSsaWf edit) {b : Nat}
    (hnone : hoistStatic_plainPred hsole lay hwf b = none) :
    ¬ HoistPlainPredWitness edit b := by
  intro hw
  unfold hoistStatic_plainPred at hnone
  simp only [hw, ↓reduceDIte] at hnone
  cases hnone

/-- **Constructive `HoistFuncStaticLayout` (`hoistStatic_layout`):**
Completely eliminates the external `HoistFuncStaticLayout` assumption by constructing
`plainPreds` and `blocks` directly from `edit : Hoist`, `SoleUseAtStart`, `HoistExtProgramLayout`,
`HoistLinkCompat`, and pure-`before` `HoistBeforeSsaWf`! -/
noncomputable def hoistStatic_layout {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit) :
    HoistFuncStaticLayout lay := by
  have hhLt : h.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp edit.atHeader).1
  have hhU32 : h.val < 2 ^ 32 := Nat.lt_trans hhLt hwf.blocksBound
  have hhCast : (UScalar.cast .U32 h : ssa.BlockId).val = h.val := by
    simpa [UScalar.size, UScalarTy.numBits] using Nat.mod_eq_of_lt hhU32
  have hplainUnique := hoist_incoming_plain_unique lay hwf
  have hinsHdrEq : edit.insertedHeader = edit.block :=
    hoist_insertedHeader_eq edit hplainUnique
  obtain ⟨_, _, _, hsubstRows⟩ := RewriteSubst.apply_subst_rows edit.substituted
  refine {
    failCast := cast_usize edit.fail
    hCast := hhCast
    resNotParam := hwf.resNotParam
    plainPreds := hoistStatic_plainPred hsole lay hwf
    blocks := fun b hb => by
      have hbU32 : b < 2 ^ 32 := Nat.lt_trans hb hwf.blocksBound
      let bU32 : U32 := UScalar.ofNatCore b hbU32
      let bU : Usize := UScalar.cast .Usize bU32
      have hbUEq : bU.val = b := by rw [cast_usize]; rfl
      let blkS := before.blocks.val[b]'hb
      have hblkS : before.blocks.val[b]? = some blkS := List.getElem?_eq_getElem hb
      have hblkTEx := (hoist_struct edit).2.2.2.2.2.2.2.2.2.2.1 b blkS hblkS
      let blkT := Classical.choose hblkTEx
      have hblkT : after.blocks.val[b]? = some blkT := (Classical.choose_spec hblkTEx).1
      -- Derive row-by-row relation between `blkS.instrs` and `blkT.instrs`
      have hblkPrep : ∀ (row : Nat) (hrowS : row < blkS.instrs.val.length),
          (b = h.val → edit.index.val < row) →
          ∃ (hrowT : (if b = h.val ∧ edit.index.val < row then row - 1 else row) < blkT.instrs.val.length),
            opt.ir.instr_subst_uses (blkS.instrs.val[row]'hrowS) edit.rest =
              ok (blkT.instrs.val[if b = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT) := by
        intro row hrowS hnotStart
        by_cases hbh : b = h.val
        · subst hbh
          have hgt : edit.index.val < row := hnotStart rfl
          have hblkEq : blkS = edit.block := Option.some.inj (hblkS.symm.trans edit.atHeader)
          have hclrLt : h.val < edit.cleared.val.length := (List.getElem?_eq_some_iff.mp edit.reopened).1
          have hprepH : edit.prepared.blocks.val[h.val]? = some { edit.emptyHeader with instrs := edit.trimmed } := by
            rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hclrLt]
          obtain ⟨blkT', hblkT', _, _, hri, _⟩ := hsubstRows h.val _ hprepH
          have hblkTEq : blkT' = blkT := Option.some.inj (hblkT'.symm.trans hblkT)
          subst blkT'
          have hidxLt : edit.index.val < edit.block.instrs.val.length :=
            (List.getElem?_eq_some_iff.mp edit.start).1
          have hzip := zipIdx_filter_remove edit.block.instrs.val edit.index.val hidxLt
          have htrimAt : edit.trimmed.val[row - 1]? = some (blkS.instrs.val[row]'hrowS) := by
            rw [edit.removed, hinsHdrEq, hzip.2 row hgt, ← hblkEq, List.getElem?_eq_getElem hrowS]
          obtain ⟨insT, hinsT, hsubIns⟩ := hri.2 (row - 1) _ htrimAt
          have hltT : row - 1 < blkT.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsT).1
          refine ⟨by simp [hgt, hltT], ?_⟩
          have hgetEq : blkT.instrs.val[row - 1]'hltT = insT := by
            rw [List.getElem?_eq_getElem hltT] at hinsT; exact Option.some.inj hinsT
          simpa [hgt, hgetEq] using hsubIns
        · obtain ⟨blkIns, hblkIns, _, hinsEq⟩ := (edgeRewrites_struct edit.emitted).2.2.2.2.2.2.2.2.2.2 b blkS hblkS
          have hprepB : edit.prepared.blocks.val[b]? = some blkIns := by
            rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh),
              edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh), hblkIns]
          obtain ⟨blkT', hblkT', _, _, hri, _⟩ := hsubstRows b blkIns hprepB
          have hblkTEq : blkT' = blkT := Option.some.inj (hblkT'.symm.trans hblkT)
          subst blkT'
          have hinsAt : blkIns.instrs.val[row]? = some (blkS.instrs.val[row]'hrowS) := by
            rw [hinsEq row hrowS, List.getElem?_eq_getElem hrowS]
          obtain ⟨insT, hinsT, hsubIns⟩ := hri.2 row _ hinsAt
          have hltT : row < blkT.instrs.val.length := (List.getElem?_eq_some_iff.mp hinsT).1
          refine ⟨by simp [hbh, hltT], ?_⟩
          have hgetEq : blkT.instrs.val[row]'hltT = insT := by
            rw [List.getElem?_eq_getElem hltT] at hinsT; exact Option.some.inj hinsT
          simpa [hbh, hgetEq] using hsubIns
      exact {
        bU := bU
        bUEq := hbUEq
        blkS := blkS
        blkT := blkT
        blkSAt := hblkS
        blkTAt := hblkT
        onInstr := fun row hrowS hnotStart => by
          obtain ⟨hrowT, hsubIns⟩ := hblkPrep row hrowS hnotStart
          have hmemS : blkS.instrs.val[row]'hrowS ∈ blkS.instrs.val := List.getElem_mem hrowS
          have hmemT : blkT.instrs.val[if b = h.val ∧ edit.index.val < row then row - 1 else row]'hrowT ∈ blkT.instrs.val :=
            List.getElem_mem hrowT
          obtain ⟨wS, hwS⟩ := (core_block_projections lay.proj.funcS lay.proj.entryS (List.mem_of_getElem? hblkS)).1 _ hmemS
          obtain ⟨wT, hwT⟩ := (core_block_projections lay.proj.funcT lay.proj.entryT (List.mem_of_getElem? hblkT)).1 _ hmemT
          exact ⟨hrowT, hoist_instr_subst_static lay hlink hwf (hbUEq.symm ▸ hblkS)
            (List.getElem?_eq_getElem hrowS) (by rw [hbUEq]; exact hnotStart) hsubIns hwS hwT⟩
        onTerm := fun hnotPlain => by
          have hkeepIns : edit.inserted.blocks.val[b]? = some blkS := by
            rcases edgeRewrites_classify edit hplainUnique b blkS hblkS with
              ⟨hkeep, _⟩ | ⟨pU, inp, cB, cA, cF, cN, em, hpEq, hincM, hea, hpp, horig, hvt1, hvt2, hinsB⟩
            · exact hkeep
            · exact absurd ⟨⟨blkS, pU, inp, cB, cA, cF, cN, em, hblkS, hpEq, hincM, hea, hpp, horig, hvt1, hvt2, hinsB⟩⟩
                (hoistStatic_plainPred_not_witness hsole lay hwf hnotPlain)
          have htermData :
              (if bU.val = h.val ∧ edit.index.val < blkS.instrs.val.length then
                blkS.instrs.val.length - 1 else blkS.instrs.val.length) = blkT.instrs.val.length ∧
              opt.ir.term_subst_uses blkS.term edit.rest = ok blkT.term := by
            by_cases hbh : b = h.val
            · subst hbh
              have hblkEq : blkS = edit.block := Option.some.inj (hblkS.symm.trans edit.atHeader)
              have hidxLt : edit.index.val < blkS.instrs.val.length := by
                rw [hblkEq]; exact (List.getElem?_eq_some_iff.mp edit.start).1
              have hclrLt : h.val < edit.cleared.val.length := (List.getElem?_eq_some_iff.mp edit.reopened).1
              have hprepH : edit.prepared.blocks.val[h.val]? = some { edit.emptyHeader with instrs := edit.trimmed } := by
                rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hclrLt]
              obtain ⟨blkT', hblkT', _, _, hri, hrt⟩ := hsubstRows h.val _ hprepH
              have hblkTEq : blkT' = blkT := Option.some.inj (hblkT'.symm.trans hblkT)
              subst blkT'
              have hemptyTerm : edit.emptyHeader.term = blkS.term := by
                have hre := edit.reopened
                have hinsLt : h.val < edit.inserted.blocks.val.length :=
                  (List.getElem?_eq_some_iff.mp edit.beforeRemoval).1
                rw [edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hinsLt] at hre
                have h1 := congrArg ssa.SsaBlock.term (Option.some.inj hre).symm
                simpa [hinsHdrEq, hblkEq] using h1
              refine ⟨?_, by simpa [hemptyTerm] using hrt⟩
              simp only [hbUEq, hidxLt, and_self, ↓reduceIte]
              rw [← hri.1, edit.removed, hinsHdrEq, ← hblkEq]
              exact (zipIdx_filter_remove blkS.instrs.val edit.index.val hidxLt).1.symm
            · have hprepB : edit.prepared.blocks.val[b]? = some blkS := by
                rw [edit.preparedEq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh),
                  edit.clearHeader, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hbh), hkeepIns]
              obtain ⟨blkT', hblkT', _, _, hri, hrt⟩ := hsubstRows b blkS hprepB
              have hblkTEq : blkT' = blkT := Option.some.inj (hblkT'.symm.trans hblkT)
              subst blkT'
              refine ⟨?_, hrt⟩
              simp only [hbUEq, hbh, false_and, ↓reduceIte]
              exact hri.1
          exact hoist_term_subst_static lay hlink hwf (hbUEq.symm ▸ hblkS) (hbUEq.symm ▸ hblkT)
            htermData.1 htermData.2
      }
  }

/-- **Public Non-Plain-Predecessor Characterization (`hoistStatic_layout_plainPred_none`, Carbon #476 P2-1):**
Whenever `(hoistStatic_layout hsole lay hlink hwf).plainPreds b = none`, block `b` was untouched by
`edit.emitted` AND every incoming edge to header `h` from `b` (across all terminator arms) carries
a context-marked value (`IsContext edit.marks v`). -/
theorem hoistStatic_layout_plainPred_none {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    {b : Nat} {blkS : ssa.SsaBlock}
    (hblkS : before.blocks.val[b]? = some blkS)
    (hnone : (hoistStatic_layout hsole lay hlink hwf).plainPreds b = none) :
    edit.inserted.blocks.val[b]? = some blkS ∧
    ∀ (j : Nat) (p a : U32), edit.incoming.val[j]? = some (p, a) → p.val = b →
      ∃ v, opt.rewrite.edge_arg before p a edit.position = ok (some v) ∧ IsContext edit.marks v := by
  have hplainUnique := hoist_incoming_plain_unique lay hwf
  rcases edgeRewrites_classify edit hplainUnique b blkS hblkS with
    hkeep | ⟨pU, inp, cB, cA, cF, cN, em, hpEq, hincM, hea, hpp, horig, hvt1, hvt2, hinsB⟩
  · exact hkeep
  · exact absurd ⟨⟨blkS, pU, inp, cB, cA, cF, cN, em, hblkS, hpEq, hincM, hea, hpp, horig, hvt1, hvt2, hinsB⟩⟩
      (hoistStatic_plainPred_not_witness hsole lay hwf hnone)

/-- **End-to-End Whole-Function Link (`hoistStatic_wholeFunctionLink`):**
Derives `WholeFunctionLink` with ZERO external `HoistFuncStaticLayout` assumption! -/
noncomputable def hoistStatic_wholeFunctionLink {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay (hoistStatic_layout hsole lay hlink hwf))
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    WholeFunctionLink runtime source target s₀ t₀ edit hsole :=
  hoistZero_wholeFunctionLink hsole lay (hoistStatic_layout hsole lay hlink hwf) inv hentry

/-- **End-to-End `Linked` Certificate (`hoistStatic_toLinked`):**
Eliminates `HoistFuncStaticLayout` completely from `Linked`! -/
noncomputable def hoistStatic_toLinked {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay (hoistStatic_layout hsole lay hlink hwf))
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    Linked runtime source target s₀ t₀ edit :=
  hoistZero_toLinked hsole lay (hoistStatic_layout hsole lay hlink hwf) inv hentry

/-- **End-to-End Refinement (`hoistStatic_refines`):**
Full `Refines runtime source target s₀ t₀` with ZERO `HoistFuncStaticLayout` assumption! -/
theorem hoistStatic_refines {runtime : Runtime World} {source target : Program}
    {s₀ t₀ : State World}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (lay : HoistExtProgramLayout source target edit)
    (hlink : HoistLinkCompat lay)
    (hwf : HoistBeforeSsaWf edit)
    (inv : HoistReachableInvariants runtime s₀ t₀ lay (hoistStatic_layout hsole lay hlink hwf))
    (hentry : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout s₀ t₀) :
    Refines runtime source target s₀ t₀ :=
  hoistZero_refines hsole lay (hoistStatic_layout hsole lay hlink hwf) inv hentry

/-- **End-to-End Multi-Edit Loop Semantic Refinement (`hoistStatic_semantic_refinement_ext`):**
Lifts the entire `BsmExt.opt.bsm.hoist_starts` loop on general `CoreToFullSsa.program` with ZERO
external `HoistFuncStaticLayout` assumption and ZERO duplicate `SoleUseAtStart` passing (Carbon #476 P3-3)! -/
theorem hoistStatic_semantic_refinement_ext (runtime : Runtime World)
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (evidence : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h)
      (hsole : SoleUseAtStart f h edit.index edit.parameter),
      HasContextEdge f edit.position edit.marks edit.incoming →
      ∃ (lay : HoistExtProgramLayout (program f) (program g) edit)
        (hlink : HoistLinkCompat lay)
        (hwf : HoistBeforeSsaWf edit),
        HoistReachableInvariants runtime (entry f) (entry g) lay (hoistStatic_layout hsole lay hlink hwf) ∧
        HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
          lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
          (entry f) (entry g)) :
    Refines runtime (program before) (program after) (entry before) (entry after) :=
  hoistZero_semantic_refinement_ext runtime run program entry fun edit hsole hctx => by
    obtain ⟨lay, hlink, hwf, inv, hentry⟩ := evidence edit hsole hctx
    exact ⟨lay, hoistStatic_layout hsole lay hlink hwf, inv, hentry⟩

end BeamcProofs.Opt.Extracted.Bsm
