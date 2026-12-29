import BeamcProofs.Opt.EscapeCommon
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.FullPassSound.Fold.BranchPrune

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)

/-- A valid entry recorded in `known` by `fold_dom_branches_loop1`:
the condition `cond` is branched on at block `kp` with distinct targets,
and `karm` is the non-entry sole-predecessor target of the `truth` arm. -/
def DomBranchKnown (f : ssa.SsaFunction) (preds : alloc.vec.Vec U32)
    (entry : ssa.ValId × Usize × Usize × Bool) : Prop :=
  let (cond, kp, karm, truth) := entry
  ∃ (pBlk : ssa.SsaBlock) (pThen pElse : ssa.BlockId) (pTargs pEargs : alloc.vec.Vec ssa.ValId),
    f.blocks.val[kp.val]? = some pBlk ∧
    pBlk.term = .Branch cond pThen pTargs pElse pEargs ∧
    pThen ≠ pElse ∧
    karm.val = (if truth then pThen.val else pElse.val) ∧
    karm.val ≠ 0 ∧
    karm.val < f.blocks.val.length ∧
    preds.val[karm.val]? = some 1#u32

/-- Each block's terminator after `fold_dom_branches` is either unchanged
or a branch folded to the arm dictated by a dominating single-predecessor arm. -/
inductive DomBranchChange (f : ssa.SsaFunction) (b : Usize) (oldTerm : ssa.SsaTerm) :
    ssa.SsaTerm → Prop where
  | unchanged : DomBranchChange f b oldTerm oldTerm
  | folded {g : opt.cfg.Cfg} {preds : alloc.vec.Vec U32}
      {cond : ssa.ValId} {thenBb elseBb : ssa.BlockId}
      {thenArgs elseArgs : alloc.vec.Vec ssa.ValId}
      {kp karm : Usize} {truth : Bool} :
      opt.cfg.build f = ok g →
      opt.rewrite.pred_counts f = ok preds →
      DomBranchKnown f preds (cond, kp, karm, truth) →
      kp ≠ b →
      opt.cfg.Cfg.dominates g karm b = ok true →
      oldTerm = .Branch cond thenBb thenArgs elseBb elseArgs →
      DomBranchChange f b oldTerm
        (if truth then .Jump thenBb thenArgs else .Jump elseBb elseArgs)

private theorem branch_cond_some {t : ssa.SsaTerm} {cond : ssa.ValId}
    (h : opt.fold.branch_cond t = ok (some cond)) :
    ∃ tb ta eb ea, t = .Branch cond tb ta eb ea := by
  cases t with
  | Branch c tb ta eb ea =>
    simp only [opt.fold.branch_cond] at h
    cases Option.some.inj (Result.ok_injective h)
    exact ⟨tb, ta, eb, ea, rfl⟩
  | _ =>
    simp only [opt.fold.branch_cond] at h
    cases Result.ok_injective h

private theorem branch_targets_some {t : ssa.SsaTerm} {cond : ssa.ValId} {tb eb : ssa.BlockId}
    (h : opt.fold.branch_targets t = ok (some (cond, tb, eb))) :
    ∃ ta ea, t = .Branch cond tb ta eb ea := by
  cases t with
  | Branch c tb' ta eb' ea =>
    simp only [opt.fold.branch_targets] at h
    have eq := Option.some.inj (Result.ok_injective h)
    obtain ⟨rfl, eq2⟩ := Prod.mk.inj eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq2
    exact ⟨ta, ea, rfl⟩
  | _ =>
    simp only [opt.fold.branch_targets] at h
    cases Result.ok_injective h

private theorem fold_branch_term_branch (cond : ssa.ValId) (tb eb : ssa.BlockId)
    (ta ea : alloc.vec.Vec ssa.ValId) (truth : Bool) :
    opt.fold.fold_branch_term (.Branch cond tb ta eb ea) truth =
      ok (if truth then .Jump tb ta else .Jump eb ea) := by
  cases truth <;> simp only [opt.fold.fold_branch_term, ite_true, Bool.false_eq_true, ite_false]
  · rw [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl) ea, bind_ok]
  · rw [clone_vector ssa.ValId.Insts.CoreCloneClone (fun _ => rfl) ta, bind_ok]

private theorem fold_dom_branches_loop1_known {f : ssa.SsaFunction} {nv : Usize}
    {bcount : alloc.vec.Vec U32} {g : opt.cfg.Cfg} {preds : alloc.vec.Vec U32}
    {known out : alloc.vec.Vec (ssa.ValId × Usize × Usize × Bool)} {start : Usize}
    (inv0 : ∀ e ∈ known.val, DomBranchKnown f preds e)
    (run : opt.fold.fold_dom_branches_loop1 f.blocks nv f.blocks.len bcount start g preds known =
      ok out) :
    ∀ e ∈ out.val, DomBranchKnown f preds e := by
  unfold opt.fold.fold_dom_branches_loop1 at run
  refine Extracted.loop_partial _
    (fun state => ∀ e ∈ state.2.val, DomBranchKnown f preds e)
    (fun result => ∀ e ∈ result.val, DomBranchKnown f preds e)
    ?_ _ inv0 _ run
  rintro ⟨b, cur⟩ inv
  constructor
  · intro result done
    change opt.fold.fold_dom_branches_loop1.body f.blocks nv f.blocks.len bcount g preds b cur =
      ok (.done result) at done
    unfold opt.fold.fold_dom_branches_loop1.body at done
    by_cases hlt : b < f.blocks.len
    · simp only [ite_eq_left hlt, bind_eq_ok] at done
      obtain ⟨_, _, _, _, _, _, hcont⟩ := done
      cases Result.ok_injective hcont
    · simp only [ite_eq_right hlt] at done
      cases Result.ok_injective done
      exact inv
  · rintro ⟨nextB, nextCur⟩ step
    change opt.fold.fold_dom_branches_loop1.body f.blocks nv f.blocks.len bcount g preds b cur =
      ok (.cont (nextB, nextCur)) at step
    unfold opt.fold.fold_dom_branches_loop1.body at step
    by_cases hlt : b < f.blocks.len
    swap
    · simp only [ite_eq_right hlt] at step
      cases Result.ok_injective step
    simp only [ite_eq_left hlt] at step
    rw [bind_eq_ok] at step
    obtain ⟨reach, _, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨known1, buildKnown, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨_, _, step⟩ := step
    cases (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).2
    cases reach
    · cases Result.ok_injective buildKnown
      exact inv
    · simp only [ite_true] at buildKnown
      rw [bind_eq_ok] at buildKnown
      obtain ⟨sb, readSb, buildKnown⟩ := buildKnown
      obtain ⟨bBound, sbEq⟩ := vidx_ok _ _ _ readSb
      have atB : f.blocks.val[b.val]? = some sb :=
        List.getElem?_eq_some_iff.mpr ⟨bBound, sbEq.symm⟩
      rw [bind_eq_ok] at buildKnown
      obtain ⟨ot, targets, buildKnown⟩ := buildKnown
      cases ot with
      | none =>
        cases Result.ok_injective buildKnown
        exact inv
      | some triple =>
        rcases triple with ⟨cond, thenBb, elseBb⟩
        obtain ⟨ta, ea, termEq⟩ := branch_targets_some targets
        simp only [lift, bind_ok] at buildKnown
        change (if UScalar.cast .Usize cond < nv then _ else _) = ok nextCur at buildKnown
        split at buildKnown
        swap
        · cases Result.ok_injective buildKnown; exact inv
        rw [bind_eq_ok] at buildKnown
        obtain ⟨cnt, _, buildKnown⟩ := buildKnown
        split at buildKnown
        swap
        · cases Result.ok_injective buildKnown; exact inv
        split at buildKnown
        swap
        · cases Result.ok_injective buildKnown; exact inv
        rename_i hne
        have hneBb : thenBb ≠ elseBb := by simpa using hne
        rw [bind_eq_ok] at buildKnown
        obtain ⟨known2, pushThen, pushElse⟩ := buildKnown
        have inv2 : ∀ e ∈ known2.val, DomBranchKnown f preds e := by
          split at pushThen
          swap
          · cases Result.ok_injective pushThen; exact inv
          rename_i tbNe0
          split at pushThen
          swap
          · cases Result.ok_injective pushThen; exact inv
          rename_i tbLt
          rw [bind_eq_ok] at pushThen
          obtain ⟨p1, readP1, pushThen⟩ := pushThen
          split at pushThen
          swap
          · cases Result.ok_injective pushThen; exact inv
          rename_i p1Eq
          have pushed := push_ok _ _ _ pushThen
          intro e he
          rw [pushed, List.mem_append, List.mem_singleton] at he
          rcases he with old | rfl
          · exact inv e old
          · obtain ⟨p1B, p1V⟩ := vidx_ok _ _ _ readP1
            have tbVal : (UScalar.cast .Usize thenBb).val = thenBb.val :=
              BeamcProofs.Ssa.cast_usize thenBb
            refine ⟨sb, thenBb, elseBb, ta, ea, atB, termEq, hneBb, by simp [tbVal], ?_, ?_, ?_⟩
            · intro hz
              have h : UScalar.cast .Usize thenBb ≠ 0#usize := by simpa using tbNe0
              exact h (UScalar.eq_of_val_eq (by simpa [tbVal] using hz))
            · exact tbLt
            · exact List.getElem?_eq_some_iff.mpr ⟨p1B, by rw [← p1V, p1Eq]⟩
        split at pushElse
        swap
        · cases Result.ok_injective pushElse; exact inv2
        rename_i ebNe0
        split at pushElse
        swap
        · cases Result.ok_injective pushElse; exact inv2
        rename_i ebLt
        rw [bind_eq_ok] at pushElse
        obtain ⟨p1, readP1, pushElse⟩ := pushElse
        split at pushElse
        swap
        · cases Result.ok_injective pushElse; exact inv2
        rename_i p1Eq
        have pushed := push_ok _ _ _ pushElse
        intro e he
        rw [pushed, List.mem_append, List.mem_singleton] at he
        rcases he with old | rfl
        · exact inv2 e old
        · obtain ⟨p1B, p1V⟩ := vidx_ok _ _ _ readP1
          have ebVal : (UScalar.cast .Usize elseBb).val = elseBb.val :=
            BeamcProofs.Ssa.cast_usize elseBb
          refine ⟨sb, thenBb, elseBb, ta, ea, atB, termEq, hneBb, by simp [ebVal], ?_, ?_, ?_⟩
          · intro hz
            have h : UScalar.cast .Usize elseBb ≠ 0#usize := by simpa using ebNe0
            exact h (UScalar.eq_of_val_eq (by simpa [ebVal] using hz))
          · exact ebLt
          · exact List.getElem?_eq_some_iff.mpr ⟨p1B, by rw [← p1V, p1Eq]⟩

private theorem fold_dom_branches_loop2_loop0_spec {b : Usize} {g : opt.cfg.Cfg}
    {known : alloc.vec.Vec (ssa.ValId × Usize × Usize × Bool)} {cond : ssa.ValId} {truth : Bool}
    (run : opt.fold.fold_dom_branches_loop2_loop0 b g known cond none 0#usize = ok (some truth)) :
    ∃ kp karm, (cond, kp, karm, truth) ∈ known.val ∧ kp ≠ b ∧
      opt.cfg.Cfg.dominates g karm b = ok true := by
  let Valid (d : Option Bool) : Prop :=
    ∀ t, d = some t → ∃ kp karm, (cond, kp, karm, t) ∈ known.val ∧ kp ≠ b ∧
      opt.cfg.Cfg.dominates g karm b = ok true
  unfold opt.fold.fold_dom_branches_loop2_loop0 at run
  have h := Extracted.loop_partial _
    (fun state => Valid state.1)
    Valid
    ?_ _ (fun _ h => by cases h) _ run
  exact h truth rfl
  rintro ⟨decided, k⟩ inv
  constructor
  · intro result done
    change opt.fold.fold_dom_branches_loop2_loop0.body b g known cond decided k =
      ok (.done result) at done
    unfold opt.fold.fold_dom_branches_loop2_loop0.body at done
    simp only [letFun] at done
    split at done
    · split at done
      · simp [bind_eq_ok] at done
      · cases Result.ok_injective done; exact inv
    · cases Result.ok_injective done; exact inv
  · rintro ⟨decided1, k1⟩ step
    change opt.fold.fold_dom_branches_loop2_loop0.body b g known cond decided k =
      ok (.cont (decided1, k1)) at step
    unfold opt.fold.fold_dom_branches_loop2_loop0.body at step
    simp only [letFun] at step
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step
    obtain ⟨⟨kc, kp, karm, ktruth⟩, readK, step⟩ := step
    change Std.bind (ssa.ValId.Insts.CoreCmpPartialEqValId.eq kc cond) _ = _ at step
    rw [bind_eq_ok] at step
    obtain ⟨eqCond, condEq, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨d1, setD, step⟩ := step
    rw [bind_eq_ok] at step
    obtain ⟨_, _, step⟩ := step
    cases (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).1
    obtain ⟨kBound, kVal⟩ := vidx_ok _ _ _ readK
    have memK : (kc, kp, karm, ktruth) ∈ known.val := by
      rw [kVal]
      exact List.getElem_mem kBound
    cases eqCond
    · cases Result.ok_injective setD; exact inv
    · simp only [ite_true] at setD
      have kcEq : kc = cond := by
        simp only [ssa.ValId.Insts.CoreCmpPartialEqValId.eq] at condEq
        exact of_decide_eq_true (Result.ok_injective condEq)
      subst kcEq
      split at setD
      swap
      · cases Result.ok_injective setD; exact inv
      rename_i kpNe
      rw [bind_eq_ok] at setD
      obtain ⟨dom, domRun, setD⟩ := setD
      cases dom
      · cases Result.ok_injective setD; exact inv
      · cases Result.ok_injective setD
        intro t ht
        cases Option.some.inj ht
        exact ⟨kp, karm, memK, by simpa using kpNe, domRun⟩

/-- Complete structural specification of `opt.fold.fold_dom_branches`:
header, value types, block count, and every block's `id`, `params`, `instrs`
are preserved; only terminators may be folded via `DomBranchChange`. -/
theorem fold_dom_branches_spec {f finalFn : ssa.SsaFunction} {folded : U32}
    (run : opt.fold.fold_dom_branches f = ok (folded, finalFn)) :
    { finalFn with blocks := f.blocks } = f ∧
    finalFn.blocks.val.length = f.blocks.val.length ∧
    ∀ {b : Usize} {old : ssa.SsaBlock}, f.blocks.val[b.val]? = some old →
      ∃ new, finalFn.blocks.val[b.val]? = some new ∧
        new.id = old.id ∧ new.params = old.params ∧ new.instrs = old.instrs ∧
        DomBranchChange f b old.term new.term := by
  unfold opt.fold.fold_dom_branches at run
  rw [bind_eq_ok] at run
  obtain ⟨bcount, _, run⟩ := run
  rw [bind_eq_ok] at run
  obtain ⟨⟨bcount1, anyMulti⟩, _, run⟩ := run
  change (if anyMulti = true then _ else _) = ok (folded, finalFn) at run
  cases anyMulti
  · simp only [Bool.false_eq_true, ite_false] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, fun h => ⟨_, h, rfl, rfl, rfl, .unchanged⟩⟩
  · simp only [ite_true] at run
    rw [bind_eq_ok] at run
    obtain ⟨g, builtG, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨preds, countedPreds, run⟩ := run
    rw [bind_eq_ok] at run
    obtain ⟨known, builtKnown, run⟩ := run
    have allKnown := fold_dom_branches_loop1_known (by intro e he; cases he) builtKnown
    rw [bind_eq_ok] at run
    obtain ⟨empty, _, run⟩ := run
    cases empty
    swap
    · simp only [ite_true] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, fun h => ⟨_, h, rfl, rfl, rfl, .unchanged⟩⟩
    simp only [Bool.false_eq_true, ite_false] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨v, count⟩, loop2, run⟩ := run
    change ok (count, { f with blocks := v }) = ok (folded, finalFn) at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨rfl, ?_⟩
    let Inv (blocks : alloc.vec.Vec ssa.SsaBlock) (cursor : Usize) : Prop :=
      blocks.val.length = f.blocks.val.length ∧
      (∀ (i : Usize) (old : ssa.SsaBlock), f.blocks.val[i.val]? = some old →
        if i.val < cursor.val then
          ∃ new, blocks.val[i.val]? = some new ∧
            new.id = old.id ∧ new.params = old.params ∧ new.instrs = old.instrs ∧
            DomBranchChange f i old.term new.term
        else
          blocks.val[i.val]? = some old)
    unfold opt.fold.fold_dom_branches_loop2 at loop2
    have finished := Extracted.loop_partial _
      (fun state => Inv state.1 state.2.1)
      (fun result => result.1.val.length = f.blocks.val.length ∧
        ∀ {b : Usize} {old : ssa.SsaBlock}, f.blocks.val[b.val]? = some old →
          ∃ new, result.1.val[b.val]? = some new ∧
            new.id = old.id ∧ new.params = old.params ∧ new.instrs = old.instrs ∧
            DomBranchChange f b old.term new.term)
      ?_ _ ⟨rfl, fun i old h => by simp [h]⟩ _ loop2
    · exact finished
    · rintro ⟨cur, b, acc⟩ ⟨lenEq, rowsInv⟩
      constructor
      · intro result done
        change opt.fold.fold_dom_branches_loop2.body f.blocks.len g known cur b acc =
          ok (.done result) at done
        unfold opt.fold.fold_dom_branches_loop2.body at done
        by_cases hlt : b < f.blocks.len
        · simp only [ite_eq_left hlt, bind_eq_ok] at done
          obtain ⟨reach, _, done⟩ := done
          cases reach
          · simp only [Bool.false_eq_true, ite_false, bind_eq_ok] at done
            obtain ⟨_, _, done⟩ := done
            cases Result.ok_injective done
          · simp only [ite_true, bind_eq_ok] at done
            obtain ⟨_, _, _, _, done⟩ := done
            split at done
            · simp [bind_eq_ok] at done
            · simp [bind_eq_ok] at done
        · simp only [ite_eq_right hlt] at done
          cases Result.ok_injective done
          refine ⟨lenEq, ?_⟩
          intro i old atI
          have iLt : i.val < b.val := by
            have h1 := (List.getElem?_eq_some_iff.mp atI).1
            change ¬ b.val < f.blocks.val.length at hlt
            omega
          have h := rowsInv i old atI
          simpa [iLt] using h
      · rintro ⟨nextCur, nextB, nextAcc⟩ step
        change opt.fold.fold_dom_branches_loop2.body f.blocks.len g known cur b acc =
          ok (.cont (nextCur, nextB, nextAcc)) at step
        unfold opt.fold.fold_dom_branches_loop2.body at step
        by_cases hlt : b < f.blocks.len
        swap
        · simp only [ite_eq_right hlt] at step
          cases Result.ok_injective step
        simp only [ite_eq_left hlt] at step
        rw [bind_eq_ok] at step
        obtain ⟨reach, _, step⟩ := step
        have bStep (hinc : b + 1#usize = ok nextB) :
            nextB.val = b.val + 1 := add1_ok _ _ hinc
        have unchangedNext (hinc : b + 1#usize = ok nextB) : Inv cur nextB := by
          have hb := bStep hinc
          refine ⟨lenEq, fun i old atI => ?_⟩
          have prev := rowsInv i old atI
          by_cases hltI : i.val < b.val
          · have hltN : i.val < nextB.val := by omega
            simpa [hltI, hltN] using prev
          · by_cases heq : i.val = b.val
            · have hltN : i.val < nextB.val := by omega
              simp only [hltI, ↓reduceIte] at prev
              simp only [hltN, ↓reduceIte]
              exact ⟨old, prev, rfl, rfl, rfl, .unchanged⟩
            · have hnotN : ¬ i.val < nextB.val := by omega
              simp only [hltI, ↓reduceIte] at prev
              simpa [hnotN] using prev
        cases reach
        · simp only [Bool.false_eq_true, ite_false] at step
          rw [bind_eq_ok] at step
          obtain ⟨b2, inc, step⟩ := step
          have eq := ControlFlow.cont.inj (Result.ok_injective step)
          obtain ⟨rfl, eq2⟩ := Prod.mk.inj eq
          obtain ⟨rfl, _⟩ := Prod.mk.inj eq2
          exact unchangedNext inc
        · simp only [ite_true] at step
          rw [bind_eq_ok] at step
          obtain ⟨sb, readSb, step⟩ := step
          rw [bind_eq_ok] at step
          obtain ⟨oc, readCond, step⟩ := step
          cases oc with
          | none =>
            rw [bind_eq_ok] at step
            obtain ⟨b2, inc, step⟩ := step
            have eq := ControlFlow.cont.inj (Result.ok_injective step)
            obtain ⟨rfl, eq2⟩ := Prod.mk.inj eq
            obtain ⟨rfl, _⟩ := Prod.mk.inj eq2
            exact unchangedNext inc
          | some cond =>
            rw [bind_eq_ok] at step
            obtain ⟨decided, findDecided, step⟩ := step
            rw [bind_eq_ok] at step
            obtain ⟨⟨v1, f1⟩, applyDecided, step⟩ := step
            change Std.bind _ _ = _ at step
            rw [bind_eq_ok] at step
            obtain ⟨b2, inc, step⟩ := step
            have eq := ControlFlow.cont.inj (Result.ok_injective step)
            obtain ⟨rfl, eq2⟩ := Prod.mk.inj eq
            obtain ⟨rfl, _⟩ := Prod.mk.inj eq2
            cases decided with
            | none =>
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective applyDecided)
              exact unchangedNext inc
            | some truth =>
              obtain ⟨kp, karm, memKnown, kpNe, domOk⟩ :=
                fold_dom_branches_loop2_loop0_spec findDecided
              have knownProp := allKnown _ memKnown
              rw [bind_eq_ok] at applyDecided
              obtain ⟨sb1, readSb1, applyDecided⟩ := applyDecided
              rw [bind_eq_ok] at applyDecided
              obtain ⟨repl, foldTerm, applyDecided⟩ := applyDecided
              rw [bind_eq_ok] at applyDecided
              obtain ⟨⟨sb2, putBack⟩, mutSb2, applyDecided⟩ := applyDecided
              obtain ⟨bInCur, sb2Eq, rfl⟩ := vidx_mut_ok _ _ _ _ mutSb2
              change Std.bind _ _ = _ at applyDecided
              rw [bind_eq_ok] at applyDecided
              obtain ⟨_, _, applyDecided⟩ := applyDecided
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective applyDecided)
              have bInF : b.val < f.blocks.val.length := hlt
              have origAtB : f.blocks.val[b.val]? = some (f.blocks.val[b.val]'bInF) :=
                List.getElem?_eq_getElem bInF
              have curAtB : cur.val[b.val]? = some (f.blocks.val[b.val]'bInF) := by
                have h := rowsInv b _ origAtB
                simpa using h
              obtain ⟨_, sbEq⟩ := vidx_ok _ _ _ readSb
              obtain ⟨_, sb1Eq⟩ := vidx_ok _ _ _ readSb1
              have sbIsOrig : sb = f.blocks.val[b.val]'bInF := by
                have := Option.some.inj ((List.getElem?_eq_getElem bInCur).symm.trans curAtB)
                exact sbEq.trans this
              have sb1IsOrig : sb1 = f.blocks.val[b.val]'bInF := by
                have := Option.some.inj ((List.getElem?_eq_getElem bInCur).symm.trans curAtB)
                exact sb1Eq.trans this
              have sb2IsOrig : sb2 = f.blocks.val[b.val]'bInF := by
                have := Option.some.inj ((List.getElem?_eq_getElem bInCur).symm.trans curAtB)
                exact sb2Eq.trans this
              rw [sbIsOrig] at readCond
              obtain ⟨tb, ta, eb, ea, termEq⟩ := branch_cond_some readCond
              rw [sb1IsOrig, termEq, fold_branch_term_branch] at foldTerm
              have replEq := Result.ok_injective foldTerm
              have hb := bStep inc
              refine ⟨by simpa [alloc.vec.Vec.set_val_eq] using lenEq, fun i old atI => ?_⟩
              have prev := rowsInv i old atI
              by_cases hltI : i.val < b.val
              · have hltN : i.val < b2.val := by omega
                have hneI : b.val ≠ i.val := by omega
                simp only [hltI, ↓reduceIte] at prev
                simp only [hltN, ↓reduceIte]
                obtain ⟨new, atNew, rest⟩ := prev
                refine ⟨new, ?_, rest⟩
                rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hneI]
                exact atNew
              · by_cases heq : i.val = b.val
                · have hltN : i.val < b2.val := by omega
                  have iEqB : i = b := UScalar.eq_of_val_eq heq
                  subst iEqB
                  have oldEq : old = f.blocks.val[i.val]'bInF :=
                    Option.some.inj (atI.symm.trans origAtB)
                  subst oldEq
                  simp only [hltN, ↓reduceIte]
                  refine ⟨{ sb2 with term := repl }, ?_, ?_, ?_, ?_, ?_⟩
                  · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self bInCur]
                  · simp [sb2IsOrig]
                  · simp [sb2IsOrig]
                  · simp [sb2IsOrig]
                  · rw [← replEq]
                    exact .folded builtG countedPreds knownProp kpNe domOk termEq
                · have hnotN : ¬ i.val < b2.val := by omega
                  have hneI : b.val ≠ i.val := by omega
                  simp only [hltI, ↓reduceIte] at prev
                  simp only [hnotN, ↓reduceIte]
                  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hneI]
                  exact prev

end BeamcProofs.Opt.FullPassSound.Fold
