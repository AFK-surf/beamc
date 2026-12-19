import BeamcProofs.Opt.Extracted.CoreToFullSsaInstructionRelocation
import BeamcProofs.Opt.Extracted.CoreToFullSsaReplacement
import BeamcProofs.Opt.Extracted.BsmReachableInvariants
import BeamcProofs.Opt.Extracted.PipelineFunction

/-!
# Front A-15: Concrete `CoreToFullSsa.program` Single-Function Replacement Instantiation

This module constructively instantiates `HoistExtProgramLayout`, `HoistLinkCompat`, initial
`SourceReachableInv`, and initial `HoistStateRel` directly on the concrete single-function
replacement `CoreToFullSsa.program (Pipeline.replaceFunction p fi after) external` (with
**0 Rust / 0 `BeamcCore/**` / 0 `Sim/BeamToSsa/**` / 0 `*Cbv` / 0 private reflection macros**):

1. `hoist_makeFun_captures_eq`: proves that a `Hoist` edit preserves the `.MakeFun` capture-count
   table identically (`emitted` only inserts `.BsStartMatch`, `clearHeader` only removes
   `.BsStartMatch`, and `apply_subst` preserves `.MakeFun` target ID and free-variable count).
2. `hoistRelocatedBlock_of_coreInstr`: proves `HoistRelocatedBlock` for every instruction emitted
   by `CoreToFullSsa.instr` in any unchanged external function, via `CoreToFullSsa.instr_relocate_info`.
3. `HoistProgramWf` & `hoistProgram_layout` / `hoistProgram_linkCompat`: constructively derives
   `HoistExtProgramLayout` and `HoistLinkCompat` directly from `CoreToFullSsa.program_replaceFunction_info`,
   `hoist_struct`, `hoist_rest_alias`, and `hoist_failBlk_of_function`.
4. `hoistProgram_initial_rel` & `hoistConcrete_wholeFunctionLink` / `hoistConcrete_toLinked` /
   `hoistConcrete_refines`: discharges initial `SourceReachableInv` and `HoistStateRel` for any
   `ExportedCall` (both when calling `fi` directly and when calling an external function), yielding
   end-to-end `Linked` and `Refines` on `CoreToFullSsa.program` with ZERO `HoistExtProgramLayout`,
   ZERO `HoistLinkCompat`, ZERO `HoistFuncStaticLayout`, ZERO `HoistReachableInvariants`, and ZERO
   initial-state relation hypotheses.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation ForwardRewrite UnrollSimulation

variable {World : Type}

/-! ### 1. `.MakeFun` Capture-Count Invariance Under `Hoist` -/

private def instrCapture : ssa.SsaInstr → Option (Nat × Nat)
  | .MakeFun _ id free => some (id.val, free.val.length)
  | _ => none

private theorem instr_subst_uses_capture {table : Slice ssa.ValId} {old new : ssa.SsaInstr}
    (h : opt.ir.instr_subst_uses old table = ok new) :
    instrCapture new = instrCapture old := by
  cases old with
  | MakeFun dst id free =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at h
    obtain ⟨s1, hs1, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective hok
    have hlen : ((alloc.vec.Vec.deref_mut free).2 s1).val.length = free.val.length := by
      have hrows := RewriteSubst.operand_rows hs1
      simp only [alloc.vec.Vec.deref_mut, Slice.val, alloc.vec.Vec.val] at hrows ⊢
      have := congrArg List.length hrows
      simpa using this
    simp only [instrCapture, Option.some.injEq, Prod.mk.injEq, true_and]
    exact hlen
  | RecvWait timeout _ =>
    cases timeout with
    | none => simp only [opt.ir.instr_subst_uses] at h; cases Result.ok_injective h; rfl
    | some _ =>
      simp only [opt.ir.instr_subst_uses] at h
      obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h; rfl
  | _ =>
    simp only [opt.ir.instr_subst_uses, lift, bind_ok] at h
    first
    | (cases Result.ok_injective h; rfl)
    | (obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
       first
       | (cases Result.ok_injective h; rfl)
       | (obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          first
          | (cases Result.ok_injective h; rfl)
          | (obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
             cases Result.ok_injective h; rfl)))

private theorem list_filterMap_instrCapture_of_subst {table : Slice ssa.ValId}
    {xs ys : List ssa.SsaInstr}
    (hlen : xs.length = ys.length)
    (hrow : ∀ (i : Nat) a, xs[i]? = some a → ∃ b, ys[i]? = some b ∧ opt.ir.instr_subst_uses a table = ok b) :
    ys.filterMap instrCapture = xs.filterMap instrCapture := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yrest =>
      obtain ⟨y', hy', hsub⟩ := hrow 0 x rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy'
      subst y'
      have htail : yrest.filterMap instrCapture = rest.filterMap instrCapture :=
        ih (Nat.succ.inj hlen) (fun i a ha => hrow (i + 1) a ha)
      simp only [List.filterMap_cons, instr_subst_uses_capture hsub, htail]

private theorem blocks_captures_of_subst {table : Slice ssa.ValId}
    {xs ys : List ssa.SsaBlock}
    (hlen : xs.length = ys.length)
    (hrow : ∀ (i : Nat) b, xs[i]? = some b → ∃ b', ys[i]? = some b' ∧ RewriteSubst.Block table b b') :
    (ys.flatMap fun b => b.instrs.val.filterMap instrCapture) =
    (xs.flatMap fun b => b.instrs.val.filterMap instrCapture) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yrest =>
      obtain ⟨y', hy', hblk⟩ := hrow 0 x rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy'
      subst y'
      have hhead : y.instrs.val.filterMap instrCapture = x.instrs.val.filterMap instrCapture :=
        list_filterMap_instrCapture_of_subst hblk.2.2.1.1 hblk.2.2.1.2
      have htail := ih (Nat.succ.inj hlen) (fun i b hb => hrow (i + 1) b hb)
      simp only [List.flatMap_cons, hhead, htail]

private theorem list_filterMap_set_eq {α β : Type} (f : α → List β) {xs : List α} {i : Nat}
    {a b : α} (hat : xs[i]? = some a) (heq : f b = f a) :
    (xs.set i b).flatMap f = xs.flatMap f := by
  induction xs generalizing i with
  | nil => simp at hat
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst a; simp [List.set_cons_zero, heq]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      simp [List.set_cons_succ, ih hat]

private theorem emitted_captures_eq {fi : Usize} {exit pred arm : U32} {position : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {input : ssa.ValId}
    (em : Emitted fi exit pred arm position before after facts next input) :
    (after.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) =
    (before.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) := by
  have hgrown : em.grown.blocks = before.blocks := em.allocation.1
  have hrow : before.blocks.val[em.atPred.val]? = some em.original := by
    simpa [hgrown] using em.row
  have hinside : em.atPred.val < before.blocks.val.length := (List.getElem?_eq_some_iff.mp hrow).1
  have hupdated : em.updated = { em.original with instrs := em.instructions } := by
    have h1 := em.reopened
    rw [em.written, hgrown, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hinside] at h1
    exact (Option.some.inj h1).symm
  have hafterBlks : after.blocks.val =
      before.blocks.val.set em.atPred.val { em.original with instrs := em.instructions, term := em.term } := by
    rw [congrArg ssa.SsaFunction.blocks em.final, alloc.vec.Vec.set_val_eq, em.written, hgrown,
      alloc.vec.Vec.set_val_eq, List.set_set, hupdated]
  have hinsEq : em.instructions.val.filterMap instrCapture =
      em.original.instrs.val.filterMap instrCapture := by
    rw [em.appended, List.filterMap_append]
    simp [instrCapture]
  rw [hafterBlks]
  exact list_filterMap_set_eq (fun b => b.instrs.val.filterMap instrCapture)
    (b := { em.original with instrs := em.instructions, term := em.term }) hrow hinsEq

private theorem edgeRewrites_captures_eq {fi : Usize} {exit : U32} {p : Usize}
    {marks : Contexts} {es : Incoming} {f0 fn : ssa.SsaFunction} {fx0 fxn : opt.facts.Facts} {k : Nat}
    (er : EdgeRewrites fi exit p marks es f0 fx0 k fn fxn) :
    (fn.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) =
    (f0.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) := by
  induction er with
  | start => rfl
  | advance _ _ step ih =>
    cases step with
    | existing _ _ => exact ih
    | insert _ _ h =>
      obtain ⟨em⟩ := h
      exact (emitted_captures_eq em).trans ih

private theorem edgeRewrites_instr_preserved {fi : Usize} {exit : U32} {p : Usize}
    {marks : Contexts} {es : Incoming} {f0 fn : ssa.SsaFunction} {fx0 fxn : opt.facts.Facts} {k : Nat}
    (er : EdgeRewrites fi exit p marks es f0 fx0 k fn fxn)
    {b idx : Nat} {blk0 : ssa.SsaBlock} {ins : ssa.SsaInstr}
    (hb0 : f0.blocks.val[b]? = some blk0)
    (hi0 : blk0.instrs.val[idx]? = some ins) :
    ∃ blkn, fn.blocks.val[b]? = some blkn ∧ blkn.instrs.val[idx]? = some ins := by
  induction er with
  | start => exact ⟨blk0, hb0, hi0⟩
  | advance _ _ step ih =>
    obtain ⟨blkPrev, hbPrev, hiPrev⟩ := ih
    cases step with
    | existing _ _ => exact ⟨blkPrev, hbPrev, hiPrev⟩
    | insert _ _ h =>
      obtain ⟨em⟩ := h
      have hgrown := em.allocation.1
      have hrow := em.row
      rw [hgrown] at hrow
      have hinside := (List.getElem?_eq_some_iff.mp hrow).1
      have hupdated : em.updated = { em.original with instrs := em.instructions } := by
        have h1 := em.reopened
        rw [em.written, hgrown, alloc.vec.Vec.set_val_eq, List.getElem?_set_self hinside] at h1
        exact (Option.some.inj h1).symm
      have hnextBlks := congrArg ssa.SsaFunction.blocks em.final
      rw [em.written, hgrown] at hnextBlks
      have hnextVal := congrArg alloc.vec.Vec.val hnextBlks
      rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set, hupdated] at hnextVal
      by_cases heq : em.atPred.val = b
      · have hblkEq : blkPrev = em.original := Option.some.inj (hbPrev.symm.trans (heq ▸ hrow))
        subst hblkEq
        refine ⟨{ em.original with instrs := em.instructions, term := em.term }, ?_, ?_⟩
        · rw [hnextVal, ← heq, List.getElem?_set_self hinside]
        · rw [em.appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hiPrev).1]
          exact hiPrev
      · refine ⟨blkPrev, ?_, hiPrev⟩
        rw [hnextVal, List.getElem?_set_ne heq]
        exact hbPrev

private theorem zipIdx_filter_gt {α : Type} (xs : List α) (off k : Nat) (hk : k < off) :
    ((xs.zipIdx off).filter (fun (_, i) => i != k)).map Prod.fst = xs := by
  induction xs generalizing off with
  | nil => rfl
  | cons x rest ih =>
    have hne : (off != k) = true := by simp only [bne_iff_ne, ne_eq]; omega
    simp only [List.zipIdx_cons, List.filter_cons, hne, ↓reduceIte, List.map_cons, ih (off + 1) (by omega)]

private theorem zipIdx_filter_filterMap_none {α β : Type} (f : α → Option β) (xs : List α) (off idx : Nat)
    {a : α} (hat : xs[idx]? = some a) (hnone : f a = none) :
    (((xs.zipIdx off).filter (fun (_, i) => i != off + idx)).map Prod.fst).filterMap f = xs.filterMap f := by
  induction xs generalizing off idx with
  | nil => simp at hat
  | cons x rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hat
      subst a
      simp only [List.zipIdx_cons, List.filter_cons, Nat.add_zero, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, hnone]
      rw [zipIdx_filter_gt rest (off + 1) off (by omega)]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hat
      have hne : (off != off + (j + 1)) = true := by simp only [bne_iff_ne, ne_eq]; omega
      have hshift : off + (j + 1) = (off + 1) + j := by omega
      simp only [List.zipIdx_cons, List.filter_cons, hne, ↓reduceIte, List.map_cons,
        List.filterMap_cons]
      rw [hshift, ih (off + 1) j hat]

/-- Every `Hoist` edit preserves the `.MakeFun` capture-count list identically. -/
theorem hoist_makeFun_captures_eq {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi h : Usize}
    (edit : Hoist before after facts next fi h) :
    (after.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) =
    (before.blocks.val.flatMap fun b => b.instrs.val.filterMap fun
      | .MakeFun _ id free => some (id.val, free.val.length) | _ => none) := by
  change (after.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) =
    (before.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture)
  obtain ⟨_, _, hsubLen, hsubRows⟩ := RewriteSubst.apply_subst_rows edit.substituted
  have h1 : (after.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) =
      (edit.prepared.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) :=
    blocks_captures_of_subst hsubLen hsubRows
  have h2 : (edit.prepared.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) =
      (edit.inserted.blocks.val.flatMap fun b => b.instrs.val.filterMap instrCapture) := by
    rw [edit.preparedEq]
    have hinside := (List.getElem?_eq_some_iff.mp edit.beforeRemoval).1
    have hprepBlks : (edit.cleared.set h { edit.emptyHeader with instrs := edit.trimmed }).val =
        edit.inserted.blocks.val.set h.val { edit.emptyHeader with instrs := edit.trimmed } := by
      rw [alloc.vec.Vec.set_val_eq, edit.clearHeader, alloc.vec.Vec.set_val_eq, List.set_set]
    obtain ⟨blkIns, hblkIns, hatStart⟩ :=
      edgeRewrites_instr_preserved edit.emitted edit.atHeader edit.start
    have hblkEq : blkIns = edit.insertedHeader := Option.some.inj (hblkIns.symm.trans edit.beforeRemoval)
    subst hblkEq
    have hhdrCap : edit.trimmed.val.filterMap instrCapture =
        edit.insertedHeader.instrs.val.filterMap instrCapture := by
      rw [edit.removed]
      simpa only [Nat.zero_add] using
        zipIdx_filter_filterMap_none instrCapture edit.insertedHeader.instrs.val 0 edit.index.val hatStart rfl
    rw [hprepBlks]
    exact list_filterMap_set_eq (fun b => b.instrs.val.filterMap instrCapture)
      (b := { edit.emptyHeader with instrs := edit.trimmed }) edit.beforeRemoval hhdrCap
  exact h1.trans (h2.trans (edgeRewrites_captures_eq edit.emitted))

/-! ### 2. External Instruction Relocation (`hoistRelocatedBlock_of_coreInstr`) -/

/-- Constructive `HoistRelocatedBlock` for every instruction emitted by `CoreToFullSsa.instr`
in an unchanged external function `g` placed at `(baseS, baseT)`. -/
theorem hoistRelocatedBlock_of_coreInstr
    {modAtom baseBefore baseAfter lenBefore lenAfter entryLen : Nat}
    {g : ssa.SsaFunction} {baseS baseT lenF : Nat}
    {entry : List ssa.ValId} {linkS linkT : CoreToFullSsa.Link}
    {pS pT : Point} {ins : ssa.SsaInstr} {blkS blkT : Block}
    (hmodS : pS.modAtom = g.mod_atom.val)
    (hmodT : pT.modAtom = g.mod_atom.val)
    (hbase : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      ⟨g.mod_atom.val, baseS⟩ ⟨g.mod_atom.val, baseT⟩)
    (hdisj : g.mod_atom.val = modAtom → baseS < baseBefore → baseS + lenF ≤ baseBefore)
    (hnext : (hoistExtRelocation modAtom baseBefore baseAfter lenBefore lenAfter).points
      ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩)
    (hblkBounds : ∀ dst : ssa.BlockId, g.blocks.val[dst.val]?.isSome = true →
      CoreToFullSsa.blockPc g 0 dst.val < lenF)
    (hprojS : CoreToFullSsa.instr g baseS entry ins linkS = some blkS)
    (hprojT : CoreToFullSsa.instr g baseT entry ins linkT = some blkT)
    (hlit : ∀ id, linkT.literal id = linkS.literal id)
    (hcallee : ∀ id fS pcS, linkS.callee id = some (fS, pcS) →
      ∃ fT pcT, linkT.callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = g.mod_atom.val →
          HoistCallTargetRel modAtom baseBefore baseAfter lenBefore lenAfter entryLen
            g.mod_atom.val pcS pcT fS.param_types.val.length))
    (hexp : ∀ m n a, linkT.exportId m n a = linkS.exportId m n a)
    (hfuns : ∀ m idx feS, linkS.funs m idx = some feS →
      ∃ feT, linkT.funs m idx = some feT ∧ feT.signature = feS.signature)
    (hkey : linkT.funIndex = linkS.funIndex := by rfl) :
    HoistRelocatedBlock modAtom baseBefore baseAfter lenBefore lenAfter entryLen pS pT blkS blkT := by
  have hvalidOf : ∀ op, ((∃ v, op = .constant v) ∨ (∃ n, op = .param (n + 1))) → ValidExtOperand op := by
    intro op h
    rcases h with ⟨v, rfl⟩ | ⟨n, rfl⟩
    · trivial
    · trivial
  rcases CoreToFullSsa.instr_relocate_info
      (Rel := HoistCallTargetRel modAtom baseBefore baseAfter lenBefore lenAfter entryLen)
      hprojS hprojT hlit hcallee hexp hfuns hkey with
    ⟨pbS, pbT, rfl, rfl, hop, hargs, hrepl, hvalid, hfail⟩ |
    ⟨cost, rfl, rfl⟩ |
    ⟨sp, tp, reps, args, mode, rfl, rfl, hnt, hvalid, hrel⟩ |
    ⟨m, n, args, mode, rfl, rfl, hnt, hvalid⟩ |
    ⟨fv, args, mode, rfl, rfl, hnt, ⟨nFv, rfl⟩, hvalid⟩ |
    ⟨mv, fv, args, mode, rfl, rfl, hnt, ⟨nMv, rfl⟩, ⟨nFv, rfl⟩, hvalid⟩
  · refine HoistRelocatedBlock.prim hop hargs hrepl
      (fun op hop' => hvalidOf op (hvalid op (hargs ▸ hop'))) hnext ?_
    cases hfs : pbS.failBlock with
    | none =>
      cases hft : pbT.failBlock with
      | none => trivial
      | some _ => simp only [hfs, hft] at hfail
    | some _ =>
      cases hft : pbT.failBlock with
      | none => simp only [hfs, hft] at hfail
      | some _ =>
        simp only [hfs, hft] at hfail
        obtain ⟨fb, hfbSome, rfl, rfl⟩ := hfail
        rw [hmodS, hmodT, blockPc_eq_add_zero g baseS fb.val, blockPc_eq_add_zero g baseT fb.val]
        exact hoistExtRelocation_points_offset hbase hdisj (hblkBounds fb hfbSome)
  · exact HoistRelocatedBlock.checkReductions cost hnext
  · have hloc := HoistRelocatedBlock.localCall
      (modAtom := modAtom) (baseBefore := baseBefore) (baseAfter := baseAfter)
      (lenBefore := lenBefore) (lenAfter := lenAfter) (entryLen := entryLen)
      (pS := pS) (pT := pT) sp tp reps args mode
      (fun op hop => hvalidOf op (Or.inr (hvalid op hop))) (fun _ => hnext) (hmodS ▸ hrel)
    cases reps <;> exact hloc
  · exact HoistRelocatedBlock.importCall m n args mode
      (fun op hop => hvalidOf op (Or.inr (hvalid op hop))) (fun _ => hnext)
  · exact HoistRelocatedBlock.closureCall (.param (nFv + 1)) args mode
      trivial (fun op hop => hvalidOf op (Or.inr (hvalid op hop))) (fun _ => hnext)
  · exact HoistRelocatedBlock.applyCall (.param (nMv + 1)) (.param (nFv + 1)) args mode
      trivial trivial
      (fun op hop => hvalidOf op (Or.inr (hvalid op hop))) (fun _ => hnext)

/-! ### 3. Pure-Static Program Well-Formedness (`HoistProgramWf`) & Concrete `HoistExtProgramLayout` -/

/-- Minimal, purely static program-level well-formedness bundle for single-function BSM hoisting
at index `fi` in `p : ssa.SsaProgram` under external resolver `external : Exports`:
1. `idMatchesIndex`: every function's `id.val` matches its index in `p.functions.val`;
2. `entryParamLenEq`: `before.param_types.val.length` matches its entry block's parameter count;
3. `exportArityFi`: any export in `p.exports` targeting `fi` has arity equal to `before.param_types.val.length`;
4. `externalNoMod`: `external` does not define `.function pc` inside `before.mod_atom.val` (it only
   resolves BIFs and modules outside `before`'s module);
5. `headerNonEntry`: `0 < h.val` (enforced by `hoist_starts`, which starts scanning from block 1). -/
structure HoistProgramWf (p : ssa.SsaProgram) (fi h : Usize) (before : ssa.SsaFunction)
    (external : Exports) : Prop where
  idMatchesIndex : ∀ (i : Nat) (f : ssa.SsaFunction), p.functions.val[i]? = some f → f.id.val = i
  entryParamLenEq : ∀ eb, before.blocks.val.head? = some eb →
    before.param_types.val.length = eb.params.val.length
  exportArityFi : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
    id.val = fi.val → a = before.param_types.val.length
  externalNoMod : ∀ m n a pc, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = none →
    external m n a = .function pc → m ≠ before.mod_atom.val
  headerNonEntry : 0 < h.val

private theorem block_len_of_coreBlock {g : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {loc : ssa.FuncId → Option Nat} {blk : ssa.SsaBlock}
    {link : CoreToFullSsa.Link} {out : List Block}
    (h : CoreToFullSsa.block g base entry loc blk link = some out) :
    out.length = blk.instrs.val.length + 1 := by
  unfold CoreToFullSsa.block at h
  obtain ⟨body, hbody, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨last, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have hlen : ∀ (xs : List ssa.SsaInstr) (ys : List Block),
      xs.mapM (fun ins => CoreToFullSsa.instr g base entry ins link) = some ys → ys.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro ys h; cases Option.some.inj h; rfl
    | cons x rest ih =>
      intro ys h
      simp only [List.mapM_cons] at h
      obtain ⟨y, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨yrest, hyr, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [ih yrest hyr]
  simp [hlen blk.instrs.val body hbody]

private theorem flatten_take_row_lt {g : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {loc : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link}
    (xs : List ssa.SsaBlock) (proj : List (List Block))
    (hmap : xs.mapM (fun b => CoreToFullSsa.block g base entry loc b link) = some proj)
    {b row : Nat} {blk : ssa.SsaBlock} (hblk : xs[b]? = some blk)
    (hrow : row ≤ blk.instrs.val.length) :
    (xs.take b).foldl (fun acc x => acc + x.instrs.val.length + 1) 0 + row < proj.flatten.length := by
  have hfoldShift : ∀ (l : List ssa.SsaBlock) (a : Nat),
      l.foldl (fun acc x => acc + x.instrs.val.length + 1) a =
      a + l.foldl (fun acc x => acc + x.instrs.val.length + 1) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + x.instrs.val.length + 1), ih (x.instrs.val.length + 1)]
      omega
  induction xs generalizing proj b with
  | nil => simp at hblk
  | cons x rest ih =>
    simp only [List.mapM_cons] at hmap
    obtain ⟨px, hpx, hmap⟩ := Option.bind_eq_some_iff.mp hmap
    obtain ⟨prest, hprest, hmap⟩ := Option.bind_eq_some_iff.mp hmap
    cases Option.some.inj hmap
    have hpxLen := block_len_of_coreBlock hpx
    cases b with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hblk
      subst blk
      simp only [List.take_zero, List.foldl_nil, Nat.zero_add, List.flatten_cons, List.length_append]
      omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hblk
      have hrec := ih prest hprest hblk
      simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add, List.flatten_cons, List.length_append]
      rw [hfoldShift (rest.take j) (x.instrs.val.length + 1)]
      omega

private theorem blockPc_row_lt_size {g : ssa.SsaFunction} {base : Nat} {loc : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function g base loc link = some arr)
    {b row : Nat} {blk : ssa.SsaBlock} (hblk : g.blocks.val[b]? = some blk)
    (hrow : row ≤ blk.instrs.val.length) :
    CoreToFullSsa.blockPc g 0 b + row < arr.size := by
  unfold CoreToFullSsa.function at hfunc
  obtain ⟨eb, _, hfunc⟩ := Option.bind_eq_some_iff.mp hfunc
  obtain ⟨proj, hmap, hfunc⟩ := Option.bind_eq_some_iff.mp hfunc
  cases Option.some.inj hfunc
  simpa [CoreToFullSsa.blockPc] using flatten_take_row_lt g.blocks.val proj hmap hblk hrow

private theorem blockPc_lt_of_isSome {g : ssa.SsaFunction} {base : Nat} {loc : ssa.FuncId → Option Nat}
    {link : CoreToFullSsa.Link} {arr : Array Block}
    (hfunc : CoreToFullSsa.function g base loc link = some arr)
    {dst : ssa.BlockId} (hsome : g.blocks.val[dst.val]?.isSome = true) :
    CoreToFullSsa.blockPc g 0 dst.val < arr.size := by
  obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hsome
  have h := blockPc_row_lt_size hfunc hblk (Nat.zero_le _)
  omega

/-- Constructive `HoistExtProgramLayout` + `HoistLinkCompat` directly from
`CoreToFullSsa.program p external = some source` and
`CoreToFullSsa.program (Pipeline.replaceFunction p fi after) external = some target`! -/
noncomputable def hoistProgram_layout_and_link {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (edit : Hoist before after facts next fi h)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target)
    (hpwf : HoistProgramWf p fi h before external)
    (hwf : HoistBeforeSsaWf edit) :
    Σ' (lay : HoistExtProgramLayout source target edit),
      HoistLinkCompat lay ∧
      (∀ (call : ExportedCall), call.modAtom = lay.proj.modAtom →
        source.exports call.modAtom call.funAtom call.args.length = .function lay.proj.baseBefore →
        call.args.length = lay.proj.entryBlkS.params.val.length) ∧
      Nonempty (Σ' (hrep : CoreToFullSsa.ProgramReplaceInfo p (Pipeline.replaceFunction p fi after)
        fi before after external source target),
        lay.proj.baseBefore = hrep.baseBefore ∧ lay.proj.arrS.size = hrep.arrS.size ∧
        lay.proj.linkBefore = CoreToFullSsa.programLink (funIndex := none) p ∧ lay.proj.localBefore = (fun _ => none)) := by
  let q := Pipeline.replaceFunction p fi after
  obtain ⟨hid, hmod, hfun, har, hconv, hpt, hrt, _, hvtMono, _, hblksEq, hhdrEq⟩ := hoist_struct edit
  have hcapFn := hoist_makeFun_captures_eq edit
  have hrepNonempty : Nonempty (CoreToFullSsa.ProgramReplaceInfo p q fi before after external source target) :=
    CoreToFullSsa.program_replaceFunction_info hpAt rfl hid hmod hconv hpt
      (CoreToFullSsa.captureCounts_set_lookup_eq hpAt rfl
        (fun idx => congrArg (List.lookup idx) hcapFn)) hpwf.idMatchesIndex hsrc htgt
  let rep := Classical.choice hrepNonempty
  have hqAt : q.functions.val[fi.val]? = some after := by
    simp only [q, Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hpAt).1]
  -- Extract entry blocks of `before` and `after`
  have hentrySEx : ∃ eb, before.blocks.val.head? = some eb := by
    have hf := rep.funcS
    unfold CoreToFullSsa.function at hf
    cases h0 : before.blocks.val.head? with
    | none => rw [h0] at hf; cases hf
    | some eb => exact ⟨eb, rfl⟩
  let entryBlkS := Classical.choose hentrySEx
  have hentryS : before.blocks.val.head? = some entryBlkS := Classical.choose_spec hentrySEx
  have hentryS0 : before.blocks.val[0]? = some entryBlkS := by
    simpa [List.head?_eq_getElem?] using hentryS
  have hentryTEx : ∃ eb, after.blocks.val.head? = some eb := by
    have hf := rep.funcT
    unfold CoreToFullSsa.function at hf
    cases h0 : after.blocks.val.head? with
    | none => rw [h0] at hf; cases hf
    | some eb => exact ⟨eb, rfl⟩
  let entryBlkT := Classical.choose hentryTEx
  have hentryT : after.blocks.val.head? = some entryBlkT := Classical.choose_spec hentryTEx
  have hfailEx := hoist_failBlk_of_function edit rep.funcS
  let failBlk := Classical.choose hfailEx
  have hfailSpec := Classical.choose_spec hfailEx
  -- Alias table & entry-disjointness from `HoistBeforeSsaWf` + `0 < h.val`
  have hparamNeRes : edit.parameter ≠ edit.result := by
    obtain ⟨hposAt, _⟩ := last_parameter_shape edit.sourceSlot edit.slotPresent
    simp only [BeamcProofs.Ssa.deref_val] at hposAt
    intro hEq
    exact hwf.resNotParam (hEq ▸ List.mem_of_getElem? hposAt)
  have hsubBound : edit.substitution.val.length < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (hoist_val_types_len_le edit).2 hwf.vtBound
  obtain ⟨hmapRes, hrestOther⟩ := hoist_rest_alias edit hparamNeRes hsubBound
  have h0NeH : (0 : Nat) ≠ h.val := Nat.ne_of_lt hpwf.headerNonEntry
  have hresNotInEntry : edit.result ∉ entryBlkS.params.val := fun hm =>
    ((hwf.defsDistinctFromStart 0 entryBlkS hentryS0).1 h0NeH edit.result hm).1 rfl
  have hparamNotInEntry : edit.parameter ∉ entryBlkS.params.val := fun hm =>
    ((hwf.defsDistinctFromStart 0 entryBlkS hentryS0).1 h0NeH edit.parameter hm).2 rfl
  have hentryLenEq : before.param_types.val.length = entryBlkS.params.val.length :=
    hpwf.entryParamLenEq entryBlkS hentryS
  -- Helper: `HoistCallTargetRel` for `calleeRel`
  have hcalleeCompat : ∀ (id : ssa.FuncId) (fS : ssa.SsaFunction) (pcS : Nat),
      (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS) →
      ∃ fT pcT,
        (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT) ∧
        fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
        fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
        (fS.mod_atom.val = before.mod_atom.val →
          HoistCallTargetRel before.mod_atom.val rep.baseBefore rep.baseBefore
            rep.arrS.size rep.arrT.size entryBlkS.params.val.length
            before.mod_atom.val pcS pcT fS.param_types.val.length) := by
    intro id fS pcS hcS
    rcases rep.calleeRel id fS pcS hcS with
      ⟨_, rfl, rfl, hcT⟩ | ⟨_, hdisj, hcT⟩
    · refine ⟨after, rep.baseBefore, hcT, hmod, hfun, hconv, hpt, hrt, fun _ => ?_⟩
      exact Or.inl ⟨rfl, rfl, rfl, le_of_eq hentryLenEq⟩
    · refine ⟨fS, _, hcT, rfl, rfl, rfl, rfl, rfl, fun hm => ?_⟩
      right
      have hpts := hoistExtRelocation_points_reloc
        (modAtom := before.mod_atom.val) (baseBefore := rep.baseBefore) (baseAfter := rep.baseBefore)
        (lenBefore := rep.arrS.size) (lenAfter := rep.arrT.size) before.mod_atom.val pcS (fun _ => hdisj hm)
      simpa only [hm, hoistRelocPc] using hpts
  -- Build `HoistFuncProjection`
  let proj : HoistFuncProjection source target edit := {
    modAtom := before.mod_atom.val
    modAtomEq := rfl
    baseBefore := rep.baseBefore
    baseAfter := rep.baseBefore
    localBefore := fun _ => none
    localAfter := fun _ => none
    linkBefore := CoreToFullSsa.programLink (funIndex := none) p
    linkAfter := CoreToFullSsa.programLink (funIndex := none) q
    arrS := rep.arrS
    arrT := rep.arrT
    entryBlkS := entryBlkS
    entryBlkT := entryBlkT
    failBlk := failBlk
    funcS := rep.funcS
    funcT := rep.funcT
    placedS := rep.placedS
    placedT := rep.placedT
    entryS := hentryS
    entryT := hentryT
    failBlkAt := hfailSpec.1
    failNoParams := hfailSpec.2
    mapRes := hmapRes
    valTypesMono := hvtMono
    literalEq := rep.literalEq
    blkParamsEq := fun dst blkS h => hblksEq dst.val blkS h
    headerPrefixInstrEq := hhdrEq
  }
  -- Build `HoistExtProgramLayout`
  let lay : HoistExtProgramLayout source target edit := {
    sourceCore := p
    targetCore := q
    sourceFunction := hpAt
    targetFunction := hqAt
    external := external
    sourceProjection := hsrc
    targetProjection := htgt
    proj := proj
    restOther := hrestOther
    resNotInEntry := hresNotInEntry
    paramNotInEntry := hparamNotInEntry
    exportsRel := fun m n a => by
      cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a with
      | none =>
        obtain ⟨hS, hT⟩ := rep.exportsEqExternal m n a heid
        rw [hS, hT]
        refine ⟨Iff.rfl, Iff.rfl, fun sp hsp => ⟨sp, hsp, ?_⟩, fun tp htp => ⟨tp, htp⟩⟩
        right
        have hne := hpwf.externalNoMod m n a sp heid hsp
        exact ⟨rfl, Or.inl ⟨hne, rfl⟩⟩
      | some id =>
        obtain ⟨⟨hnbS, hnbT⟩, hundef, hfnS, hfnT⟩ := rep.exportsInternal m n a id heid
        refine ⟨⟨fun h => absurd h hnbS, fun h => absurd h hnbT⟩, hundef, fun sp hsp => ?_, hfnT⟩
        obtain ⟨tp, htp, hrel⟩ := hfnS sp hsp
        refine ⟨tp, htp, ?_⟩
        rcases hrel with ⟨rfl, rfl, rfl, hfi⟩ | ⟨hdisj, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, le_of_eq ((hpwf.exportArityFi _ n a id heid hfi).trans hentryLenEq)⟩
        · right
          have hpts := hoistExtRelocation_points_reloc
            (modAtom := before.mod_atom.val) (baseBefore := rep.baseBefore) (baseAfter := rep.baseBefore)
            (lenBefore := rep.arrS.size) (lenAfter := rep.arrT.size) m sp hdisj
          simpa only [hoistRelocPc] using hpts
    funsRel := fun m idx te hte => by
      obtain ⟨se, hse, hsig, hrel⟩ := rep.funsRelT m idx te hte
      refine ⟨se, hse, hsig, ?_⟩
      rcases hrel with ⟨rfl, hpcS, hpcT, _, hsum⟩ | ⟨hdisj, hpcT⟩
      · exact Or.inl ⟨rfl, hpcS, hpcT, le_of_eq (hsum.trans hentryLenEq)⟩
      · right
        have hpts := hoistExtRelocation_points_reloc
          (modAtom := before.mod_atom.val) (baseBefore := rep.baseBefore) (baseAfter := rep.baseBefore)
          (lenBefore := rep.arrS.size) (lenAfter := rep.arrT.size) m se.pc hdisj
        simpa only [hoistRelocPc, ← hpcT] using hpts
    funsRelSrc := fun m idx se hse => by
      obtain ⟨te, hte, hsig, _⟩ := rep.funsRelS m idx se hse
      exact ⟨te, hte, hsig⟩
    extBlockRel := fun pS pT hp => by
      have hmodEq : pS.modAtom = pT.modAtom := hp.1
      have hpcT : pT.pc = hoistRelocPc before.mod_atom.val rep.baseBefore rep.baseBefore
          rep.arrS.size rep.arrT.size pS.modAtom pS.pc := hoistExtRelocation_pc_eq hp
      have hout : pS.modAtom = before.mod_atom.val →
          pS.pc < rep.baseBefore ∨ rep.baseBefore + rep.arrS.size ≤ pS.pc := by
        intro hm
        rcases hp.2 with ⟨hne, _⟩ | ⟨_, hlt, _⟩ | ⟨_, hge, _, _⟩
        · exact absurd hm hne
        · exact Or.inl hlt
        · exact Or.inr hge
      rcases rep.extBlockAt pS.modAtom pS.pc pT.pc hout (by simpa only [hoistRelocPc] using hpcT) with
        hnone | ⟨g, baseS, baseT, off, arrGS, arrGT, hoff, hsize, hgMod, hpcS, hpcTEq, hdisjLt, hdisjGe,
          hbaseT, hfuncGS, hfuncGT, hsrcAt, htgtAt⟩
      · left; rw [← hmodEq]; exact hnone.2
      · right
        refine ⟨arrGS[off]'(hsize.symm ▸ hoff), arrGT[off]'hoff, hsrcAt, hmodEq ▸ htgtAt, ?_⟩
        -- Decode `off` inside `g` to `(b, blk, row)`!
        obtain ⟨b, blk, row, hblk, hrowLe, hpcOff⟩ :=
          decodePc_of_function hfuncGT (by omega : baseT ≤ baseT + off) (by omega)
        have hoffEq : off = CoreToFullSsa.blockPc g 0 b + row := by
          rw [blockPc_eq_add_zero g baseT b] at hpcOff; omega
        have hentG : ∃ eb, g.blocks.val.head? = some eb := by
          have hf := hfuncGS; unfold CoreToFullSsa.function at hf
          cases h0 : g.blocks.val.head? with
          | none => rw [h0] at hf; cases hf
          | some eb => exact ⟨eb, rfl⟩
        obtain ⟨entryG, hentryG⟩ := hentG
        have hbasePts : (hoistExtRelocation before.mod_atom.val rep.baseBefore rep.baseBefore
            rep.arrS.size rep.arrT.size).points ⟨g.mod_atom.val, baseS⟩ ⟨g.mod_atom.val, baseT⟩ := by
          have hbaseOut : g.mod_atom.val = before.mod_atom.val →
              baseS < rep.baseBefore ∨ rep.baseBefore + rep.arrS.size ≤ baseS := by
            intro hm
            by_cases hlt : baseS < rep.baseBefore
            · exact Or.inl hlt
            · exact Or.inr (hdisjGe (hgMod.symm.trans hm) hlt)
          have hpts := hoistExtRelocation_points_reloc
            (modAtom := before.mod_atom.val) (baseBefore := rep.baseBefore) (baseAfter := rep.baseBefore)
            (lenBefore := rep.arrS.size) (lenAfter := rep.arrT.size) g.mod_atom.val baseS hbaseOut
          have hbaseT' : baseT = (if g.mod_atom.val = before.mod_atom.val then
              if baseS < rep.baseBefore then baseS
              else rep.baseBefore + rep.arrT.size + (baseS - (rep.baseBefore + rep.arrS.size))
            else baseS) := by simpa only [hgMod] using hbaseT
          simpa only [hoistRelocPc, ← hbaseT'] using hpts
        have hdisjG : g.mod_atom.val = before.mod_atom.val →
            baseS < rep.baseBefore → baseS + arrGS.size ≤ rep.baseBefore :=
          fun hm hlt => hdisjLt (hgMod.symm.trans hm) hlt
        have hblkBoundsG : ∀ dst : ssa.BlockId, g.blocks.val[dst.val]?.isSome = true →
            CoreToFullSsa.blockPc g 0 dst.val < arrGS.size :=
          fun dst hsome => blockPc_lt_of_isSome hfuncGS hsome
        have hcalleeG : ∀ id fS pcS0, (CoreToFullSsa.programLink (funIndex := none) p).callee id = some (fS, pcS0) →
            ∃ fT pcT0, (CoreToFullSsa.programLink (funIndex := none) q).callee id = some (fT, pcT0) ∧
              fT.mod_atom = fS.mod_atom ∧ fT.fun_atom = fS.fun_atom ∧
              fT.conv = fS.conv ∧ fT.param_types = fS.param_types ∧ fT.ret_types = fS.ret_types ∧
              (fS.mod_atom.val = g.mod_atom.val →
                HoistCallTargetRel before.mod_atom.val rep.baseBefore rep.baseBefore
                  rep.arrS.size rep.arrT.size entryBlkS.params.val.length
                  g.mod_atom.val pcS0 pcT0 fS.param_types.val.length) := by
          intro id fS pcS0 hcS
          rcases rep.calleeRel id fS pcS0 hcS with
            ⟨_, rfl, rfl, hcT⟩ | ⟨_, hdisjC, hcT⟩
          · refine ⟨after, rep.baseBefore, hcT, hmod, hfun, hconv, hpt, hrt, fun hm => ?_⟩
            exact Or.inl ⟨hm.symm, rfl, rfl, le_of_eq hentryLenEq⟩
          · refine ⟨fS, _, hcT, rfl, rfl, rfl, rfl, rfl, fun hm => ?_⟩
            right
            have hpts := hoistExtRelocation_points_reloc
              (modAtom := before.mod_atom.val) (baseBefore := rep.baseBefore) (baseAfter := rep.baseBefore)
              (lenBefore := rep.arrS.size) (lenAfter := rep.arrT.size) g.mod_atom.val pcS0 (fun h0 => hdisjC (hm.trans h0))
            simpa only [hm, hoistRelocPc] using hpts
        let dummyProc : Process Unit := {
          pid := ⟨0, 0, 0, 0⟩, reds := 0, heap := #[], mailbox := {}, world := ()
        }
        let mkPad (arr : Array Block) (base : Nat) : Program := {
          blocks := fun _ => Array.replicate base (.control (.ret (.param 0))) ++ arr
          atomTable := []
          funs := fun _ _ => none
          exports := fun _ _ _ => .undefined
        }
        have hpadProg : ∀ (arr : Array Block) (base : Nat) (m : Nat) (o : Nat) (ho : o < arr.size),
            ((mkPad arr base).blocks m)[base + o]? = some (arr[o]'ho) := by
          intro arr base m o ho
          have hszP : (Array.replicate base (Block.control (.ret (.param 0)))).size = base := by simp
          have hltP : base + o < (Array.replicate base (Block.control (.ret (.param 0))) ++ arr).size := by
            rw [Array.size_append, hszP]; omega
          change (Array.replicate base (Block.control (.ret (.param 0))) ++ arr)[base + o]? = some (arr[o]'ho)
          rw [Array.getElem?_eq_getElem hltP, Array.getElem_append_right (by omega)]
          congr 1; simp [hszP]
        let stS : State Unit := State.initial ⟨g.mod_atom.val, baseS + off⟩ dummyProc []
        let stT : State Unit := State.initial ⟨g.mod_atom.val, baseT + off⟩ dummyProc []
        have hpcSOff : stS.frame.point.pc = CoreToFullSsa.blockPc g baseS b + row := by
          change baseS + off = CoreToFullSsa.blockPc g baseS b + row
          rw [blockPc_eq_add_zero g baseS b]; omega
        have hpcTOff : stT.frame.point.pc = CoreToFullSsa.blockPc g baseT b + row := by
          change baseT + off = CoreToFullSsa.blockPc g baseT b + row
          rw [blockPc_eq_add_zero g baseT b]; omega
        by_cases hrowLt : row < blk.instrs.val.length
        · -- Instruction row in `g`!
          have hcodeS := codeAt_instr_of_function (program := mkPad arrGS baseS) (s := stS)
            hfuncGS (fun o ho => hpadProg arrGS baseS stS.currentModule o ho) hentryG hblk hrowLt hpcSOff
          have hcodeT := codeAt_instr_of_function (program := mkPad arrGT baseT) (s := stT)
            hfuncGT (fun o ho => hpadProg arrGT baseT stT.currentModule o ho) hentryG hblk hrowLt hpcTOff
          have hprojS : CoreToFullSsa.instr g baseS entryG.params.val (blk.instrs.val[row]'hrowLt) (CoreToFullSsa.programLink (funIndex := none) p) =
              some (arrGS[off]'(hsize.symm ▸ hoff)) := by
            have h1 := hpadProg arrGS baseS stS.currentModule off (hsize.symm ▸ hoff)
            have h2 : CoreToFullSsa.codeAt (mkPad arrGS baseS) stS = some (arrGS[off]'(hsize.symm ▸ hoff)) := by
              simpa only [CoreToFullSsa.codeAt, stS, State.initial, State.currentModule] using h1
            exact hcodeS.symm.trans h2
          have hprojT : CoreToFullSsa.instr g baseT entryG.params.val (blk.instrs.val[row]'hrowLt) (CoreToFullSsa.programLink (funIndex := none) q) =
              some (arrGT[off]'hoff) := by
            have h1 := hpadProg arrGT baseT stT.currentModule off hoff
            have h2 : CoreToFullSsa.codeAt (mkPad arrGT baseT) stT = some (arrGT[off]'hoff) := by
              simpa only [CoreToFullSsa.codeAt, stT, State.initial, State.currentModule] using h1
            exact hcodeT.symm.trans h2
          have hoffSucc : off + 1 < arrGS.size := by
            have hrange := blockPc_row_lt_size hfuncGS hblk (Nat.succ_le_of_lt hrowLt)
            omega
          have hnextPts : (hoistExtRelocation before.mod_atom.val rep.baseBefore rep.baseBefore
              rep.arrS.size rep.arrT.size).points ⟨pS.modAtom, pS.pc + 1⟩ ⟨pT.modAtom, pT.pc + 1⟩ := by
            have h1 := hoistExtRelocation_points_offset hbasePts hdisjG hoffSucc
            simpa only [hgMod, hmodEq, hpcS, hpcTEq, Nat.add_assoc] using h1
          exact hoistRelocatedBlock_of_coreInstr (hmodS := hgMod.symm) (hmodT := (hmodEq.symm.trans hgMod.symm))
            hbasePts hdisjG hnextPts hblkBoundsG hprojS hprojT rep.literalEq hcalleeG rep.exportIdEq
            (fun m idx feS hfeS => by
              rw [← rep.funsTables.1] at hfeS
              obtain ⟨feT, hfeT, hsig, _⟩ := rep.funsRelS m idx feS hfeS
              exact ⟨feT, by rw [← rep.funsTables.2]; exact hfeT, hsig⟩)
        · -- Terminator row in `g`!
          have hrowEq : row = blk.instrs.val.length := Nat.le_antisymm hrowLe (Nat.not_lt.mp hrowLt)
          subst hrowEq
          have hcodeS := codeAt_term_of_function (program := mkPad arrGS baseS) (s := stS)
            hfuncGS (fun o ho => hpadProg arrGS baseS stS.currentModule o ho) hentryG hblk hpcSOff
          have hcodeT := codeAt_term_of_function (program := mkPad arrGT baseT) (s := stT)
            hfuncGT (fun o ho => hpadProg arrGT baseT stT.currentModule o ho) hentryG hblk hpcTOff
          have h1S := hpadProg arrGS baseS stS.currentModule off (hsize.symm ▸ hoff)
          have h1T := hpadProg arrGT baseT stT.currentModule off hoff
          simp only [CoreToFullSsa.codeAt, stS, State.initial] at hcodeS
          simp only [CoreToFullSsa.codeAt, stT, State.initial] at hcodeT
          rw [h1S] at hcodeS
          rw [h1T] at hcodeT
          cases htS : CoreToFullSsa.term g baseS entryG.params.val (fun _ => none) blk.term (CoreToFullSsa.programLink (funIndex := none) p) with
          | none => simp [htS] at hcodeS
          | some ftS =>
            cases htT : CoreToFullSsa.term g baseT entryG.params.val (fun _ => none) blk.term (CoreToFullSsa.programLink (funIndex := none) q) with
            | none => simp [htT] at hcodeT
            | some ftT =>
              simp only [htS, Option.map_some, Option.some.injEq] at hcodeS
              simp only [htT, Option.map_some, Option.some.injEq] at hcodeT
              rw [hcodeS, hcodeT]
              refine hoistRelocatedBlock_of_coreTerm (hmodS := hgMod.symm)
                (hmodT := hmodEq.symm.trans hgMod.symm) hbasePts hdisjG hblkBoundsG htS htT ?_
              intro callee args htm
              rw [htm] at htS htT
              simp only [CoreToFullSsa.term] at htS htT
              cases hlcS : (CoreToFullSsa.programLink (funIndex := none) p).callee callee with
              | none => simp [hlcS] at htS
              | some p0 =>
                obtain ⟨fT, pcT0, hlcT, _, _, _, _, _, _⟩ := hcalleeG callee p0.1 p0.2 hlcS
                simp only [hlcS] at htS
                simp only [hlcT] at htT
                rcases CoreToFullSsa.directCall_relocate_info
                    (Rel := HoistCallTargetRel before.mod_atom.val rep.baseBefore rep.baseBefore
                      rep.arrS.size rep.arrT.size entryBlkS.params.val.length)
                    htS htT hcalleeG rep.exportIdEq with
                  ⟨sp, tp, reps, rfl, rfl, hrel⟩ | ⟨cm, cn, rfl, rfl⟩
                · left; refine ⟨sp, tp, reps, ?_, ?_, hrel⟩
                  · cases reps <;> rfl
                  · cases reps <;> rfl
                · right; exact ⟨cm, cn, rfl, rfl⟩
  }
  refine ⟨lay, {
    calleeRel := hcalleeCompat
    calleeNone := rep.calleeNone
    exportIdEq := rep.exportIdEq
    funsSigEq := fun m idx feS hfeS => by
      rw [← rep.funsTables.1] at hfeS
      obtain ⟨feT, hfeT, hsig, _⟩ := rep.funsRelS m idx feS hfeS
      exact ⟨feT, by rw [← rep.funsTables.2]; exact hfeT, hsig⟩
    localRel := fun _ _ _ _ h => by cases h
  }, fun call hmod hexp => by
    have harrPos : 0 < rep.arrS.size := by
      have h0 := blockPc_row_lt_size rep.funcS hentryS0 (Nat.zero_le _)
      omega
    cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
    | none =>
      exfalso
      obtain ⟨hS, _⟩ := rep.exportsEqExternal call.modAtom call.funAtom call.args.length heid
      exact hpwf.externalNoMod _ _ _ _ heid (hS.symm.trans hexp) hmod
    | some id =>
      obtain ⟨_, _, hfnS, _⟩ := rep.exportsInternal call.modAtom call.funAtom call.args.length id heid
      obtain ⟨_, _, hrel⟩ := hfnS rep.baseBefore hexp
      rcases hrel with ⟨_, _, _, hfi⟩ | ⟨hdisj, _⟩
      · exact (hpwf.exportArityFi _ _ _ id heid hfi).trans hentryLenEq
      · exfalso
        have h1 := hdisj hmod
        omega, ⟨⟨rep, rfl, rfl, rfl, rfl⟩⟩⟩

/-! ### 4. Initial-State `SourceReachableInv` + `HoistStateRel` & Concrete End-to-End Theorems -/

/-- For any `ExportedCall` with `call.entry source = some sPt` and `call.entry target = some tPt`,
constructively builds BOTH `SourceReachableInv` and `HoistStateRel` at
`(State.initial sPt process call.args, State.initial tPt process call.args)`. -/
theorem hoistProgram_initial_rel {runtime : Runtime World} {source target : Program}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts} {fi h : Usize}
    {edit : Hoist before after facts next fi h}
    (lay : HoistExtProgramLayout source target edit)
    (hswf : HoistSourceStaticWf runtime lay)
    (call : ExportedCall) (process : Process World) {sPt tPt : Point}
    (hs : call.entry source = some sPt) (ht : call.entry target = some tPt)
    (harity : call.modAtom = lay.proj.modAtom →
      source.exports call.modAtom call.funAtom call.args.length = .function lay.proj.baseBefore →
      call.args.length = lay.proj.entryBlkS.params.val.length) :
    SourceReachableInv lay hswf.avail (State.initial sPt process call.args) ∧
    HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
      lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
      (State.initial sPt process call.args) (State.initial tPt process call.args) := by
  unfold ExportedCall.entry at hs ht
  split at hs
  · rename_i hall
    simp only [hall, ↓reduceIte] at ht
    cases hexpS : source.exports call.modAtom call.funAtom call.args.length with
    | builtin => simp [hexpS] at hs
    | undefined => simp [hexpS] at hs
    | function sp =>
      simp only [hexpS, Option.some.injEq] at hs
      subst sPt
      obtain ⟨tp, hexpT, hrel⟩ := (lay.exportsRel call.modAtom call.funAtom call.args.length).2.2.1 sp hexpS
      simp only [hexpT, Option.some.injEq] at ht
      subst tPt
      rcases hrel with ⟨hmod, rfl, rfl, hlen⟩ | hpts
      · -- Direct exported call into `fi`!
        have hlenEq : call.args.length = lay.proj.entryBlkS.params.val.length := harity hmod hexpS
        have hinitInv : SourceReachableInv lay hswf.avail
            (State.initial ⟨call.modAtom, lay.proj.baseBefore⟩ process call.args) := by
          rw [hmod]
          exact sourceReachableInv_entry_optimized lay hswf hlenEq
        have hinitRel : HoistStateRel edit lay.proj.baseBefore lay.proj.baseAfter
            lay.proj.entryBlkS.params.val lay.proj.entryBlkT.params.val lay.extLayout
            (State.initial ⟨call.modAtom, lay.proj.baseBefore⟩ process call.args)
            (State.initial ⟨call.modAtom, lay.proj.baseAfter⟩ process call.args) := by
          rw [hmod]
          exact hoistProgram_entry_optimized lay hlen rfl
        exact ⟨hinitInv, hinitRel⟩
      · -- Exported call into an external function!
        have hnotIn : ¬ InFuncPc lay ⟨call.modAtom, sp⟩ := by
          intro ⟨hmod, hge, hlt⟩
          rcases hpts.2 with ⟨hne, _⟩ | ⟨_, hltB, _⟩ | ⟨_, hgeB, _, _⟩
          · exact hne hmod
          · omega
          · omega
        have hinitInv : SourceReachableInv lay hswf.avail (State.initial ⟨call.modAtom, sp⟩ process call.args) :=
          sourceReachableInv_entry_external lay hswf.avail hnotIn rfl rfl
        have hinitRel := hoistProgram_entry_external lay hpts (procS := process) (procT := process) (args := call.args) rfl
        exact ⟨hinitInv, hinitRel⟩
  · cases hs

/-- **Concrete Single-Edit `Linked` Certificate on `CoreToFullSsa.program` (`hoistConcrete_toLinked`):**
Eliminates `HoistExtProgramLayout`, `HoistLinkCompat`, `HoistFuncStaticLayout`, `HoistReachableInvariants`,
`SourceReachableInv`, and `HoistStateRel` completely for any concrete single-function `Hoist` edit! -/
noncomputable def hoistConcrete_toLinked {runtime : Runtime World}
    {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target)
    (hpwf : HoistProgramWf p fi h before external)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : ∀ lay : HoistExtProgramLayout source target edit, HoistSourceStaticWf runtime lay)
    (call : ExportedCall) (process : Process World) {sPt tPt : Point}
    (hs : call.entry source = some sPt) (ht : call.entry target = some tPt) :
    Linked runtime source target
      (State.initial sPt process call.args) (State.initial tPt process call.args) edit :=
  let ⟨lay, hlink, harity, _⟩ := hoistProgram_layout_and_link hpAt edit hsrc htgt hpwf hwf
  let hswfLay := hswf lay
  let ⟨hinit, hentry⟩ := hoistProgram_initial_rel lay hswfLay call process hs ht (harity call)
  hoistClosed_toLinked hsole lay hlink hwf hswfLay hinit hentry

/-- **Concrete Single-Edit `Refines` on `CoreToFullSsa.program` (`hoistConcrete_refines`).** -/
theorem hoistConcrete_refines {runtime : Runtime World}
    {p : ssa.SsaProgram} {fi h : Usize}
    {before after : ssa.SsaFunction} {facts next : opt.facts.Facts}
    {external : Exports} {source target : Program}
    (hpAt : p.functions.val[fi.val]? = some before)
    (edit : Hoist before after facts next fi h)
    (hsole : SoleUseAtStart before h edit.index edit.parameter)
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target)
    (hpwf : HoistProgramWf p fi h before external)
    (hwf : HoistBeforeSsaWf edit)
    (hswf : ∀ lay : HoistExtProgramLayout source target edit, HoistSourceStaticWf runtime lay)
    (call : ExportedCall) (process : Process World) {sPt tPt : Point}
    (hs : call.entry source = some sPt) (ht : call.entry target = some tPt) :
    Refines runtime source target
      (State.initial sPt process call.args) (State.initial tPt process call.args) :=
  (hoistConcrete_toLinked hpAt edit hsole hsrc htgt hpwf hwf hswf call process hs ht).refines

/-! ### 5. Reachable Chain & Non-Entry Header Loop Refinement (`HoistChain`, `semantic_refinement_ext_chain`) -/

/-- Reachability closure of functions visited along a `BsmExt.opt.bsm.hoist_starts` run starting
from `f₀` at function index `fi`. Every step records a real accepted `Hoist` rewrite at a non-entry
header `0 < h.val` with `SoleUseAtStart` and `HasContextEdge`. -/
inductive HoistChain (f₀ : ssa.SsaFunction) (fi : Usize) : ssa.SsaFunction → Prop where
  | refl : HoistChain f₀ fi f₀
  | step {f g : ssa.SsaFunction} {fx gx : opt.facts.Facts} {h : Usize} :
      HoistChain f₀ fi f →
      0 < h.val →
      (edit : Hoist f g fx gx fi h) →
      SoleUseAtStart f h edit.index edit.parameter →
      HasContextEdge f edit.position edit.marks edit.incoming →
      HoistChain f₀ fi g

/-- Loop-invariant version of `semantic_refinement_ext` for `BsmExt.opt.bsm.hoist_starts`:
carries `1 ≤ h.val` (since `hoist_starts` starts scanning at `1#usize`) and `HoistChain before fi f`
through `hoist_starts_loop`, so callers only ever need to supply projections and well-formedness
witnesses on functions actually reachable from `before` and on non-entry headers `0 < h.val`. -/
theorem semantic_refinement_ext_chain (runtime : Runtime World) {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (program : ssa.SsaFunction → Program) (entry : ssa.SsaFunction → State World)
    (link : ∀ {f g fx gx h} (edit : Hoist f g fx gx fi h),
      HoistChain before fi f →
      0 < h.val →
      SoleUseAtStart f h edit.index edit.parameter →
      HasContextEdge f edit.position edit.marks edit.incoming →
      Nonempty (Linked runtime (program f) (program g) (entry f) (entry g) edit)) :
    HoistChain before fi after ∧
    Refines runtime (program before) (program after) (entry before) (entry after) := by
  unfold BsmExt.opt.bsm.hoist_starts at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, pass, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold BsmExt.opt.bsm.hoist_starts_loop at pass
  refine loop_partial _ (fun (f, _, _, h) =>
      1 ≤ h.val ∧ HoistChain before fi f ∧
      Refines runtime (program before) (program f) (entry before) (entry f))
    (fun (id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt, _, _) =>
      let f : ssa.SsaFunction := ⟨id, modAtom, funAtom, arity, conv, pt, rt, blocks, vt⟩
      HoistChain before fi f ∧
      Refines runtime (program before) (program f) (entry before) (entry f))
    ?_ _ ⟨by decide, .refl, ⟨fun _ h => h, fun fuel events _ h => ⟨fuel, events, h, rfl⟩⟩⟩ _ pass
  rintro ⟨f, fx, n, h⟩ ⟨hge1, hchain, prior⟩
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _⟩ stop
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at stop
    split at stop
    · simp [BeamcProofs.Ssa.bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact ⟨hchain, prior⟩
  · rintro ⟨g, gx, count, j⟩ step
    simp only [BsmExt.opt.bsm.hoist_starts_loop.body] at step
    split at step
    · obtain ⟨⟨changed, _, _⟩, edit, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨j', hj', step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have hjGe1 : 1 ≤ j.val := by
        have := BeamcProofs.Ssa.add1_ok h j hj'
        omega
      rcases hoist_one_ext edit with ⟨_, rfl, _⟩ | ⟨_, _, out, hsole, hctx⟩
      · exact ⟨hjGe1, hchain, prior⟩
      · have hpos : 0 < h.val := by omega
        obtain ⟨linked⟩ := link out hchain hpos hsole hctx
        exact ⟨hjGe1, .step hchain hpos out hsole hctx, prior.trans linked.refines⟩
    · cases Result.ok_injective step

end BeamcProofs.Opt.Extracted.Bsm
