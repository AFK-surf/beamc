import BeamcProofs.Opt.Extracted.TrivialPhisSteps
import BeamcProofs.Opt.Extracted.ForwardStage
import BeamcProofs.Opt.Extracted.DceStage
import BeamcProofs.Opt.Preserve.SubstFacts
import BeamcProofs.Opt.Preserve.DceFacts
import BeamcProofs.Opt.Preserve.MergeDom
import BeamcProofs.Opt.Preserve.GvnDom
import BeamcProofs.Opt.FullPassSound.Gvn.ReachIndex
import BeamcProofs.Opt.FullPassSound.Shared.PassComposition

/-
  Soundness and verification-preservation of `opt.rewrite.eliminate_trivial_phis`.

  Each non-trivial iteration of `eliminate_trivial_phis` builds a substitution table
  mapping selected block parameters `pv` (of reachable non-entry blocks `b ≥ 1` with
  `preds[b] == edges[b].len`, so no side-exit enters `b`) to a unique non-self
  incoming value `x` whose type matches `pv` and whose defining block `def_b ≠ b`
  dominates `b`. It then runs `apply_subst` followed by `dce`.

  Because every incoming edge to `b` is a normal terminator arm passing either `pv`
  or `x`, the first visit to `b` on any path (in the verifier segment graph or in the
  reference CFG) must come from an edge passing `x`, establishing both:
  1. `VerifiedFacts` and `RowsFit` preservation (`subst_preserves` + `dce_preserves`),
  2. `ReferenceValueAlias` (via `ReferenceValueAlias.of_write` and run-length induction),
     giving `ScopedAliases` -> `apply_subst` replay (`ForwardStage` with `drop := false`)
     composed with `Dce` replay -> `ReplayCertified` / `ProductionOptStageR`.
-/

namespace BeamcProofs.Opt.Extracted.TrivialPhis

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.FullPassSound.Dce
open BeamcProofs.Opt.Preserve
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open BeamcProofs.Opt.Extracted.MergeBlocksPreds (pred_counts_hits blockTargets exitTargets armTargets)
open BeamcProofs.Opt.Extracted.MergeBlocksEntry (walk_inside walk_of_run read_names read_at write_at write_outside ReachableScope AbsorbedParam)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok add1_ok cast_usize SsaDefSite blockBase build_segments_sound segOffset segOffset_mono segEdgeCount SegmentWalk)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

theorem eliminate_trivial_phis_frame {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize}
    {n : U32} (run : opt.rewrite.eliminate_trivial_phis f fx fi = ok (n, out)) :
    { out with blocks := f.blocks } = f :=
  (production_steps run).frame

/-! ### 3. Scan invariant -/

/-- Each non-identity entry `pv ↦ x` written by the trivial-phi scan. -/
def TrivialPhiEntry (f : ssa.SsaFunction) (g : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : IncomingEdges) (preds : alloc.vec.Vec U32) (pv x : ssa.ValId) : Prop :=
  x = pv ∨
  ∃ (b k : Usize) (blkB : ssa.SsaBlock) (es : alloc.vec.Vec (U32 × U32)) (pCount : U32)
    (ds : opt.cfg.DefSite) (defB : Usize),
    1 ≤ b.val ∧
    f.blocks.val[b.val]? = some blkB ∧
    blkB.params.val[k.val]? = some pv ∧
    opt.cfg.Cfg.reachable g b = ok true ∧
    edges.val[b.val]? = some es ∧
    2 ≤ es.val.length ∧
    preds.val[b.val]? = some pCount ∧
    pCount.val = es.val.length ∧
    (∀ e ∈ es.val, ∃ a, opt.rewrite.edge_arg f e.1 e.2 k = ok (some a) ∧ (a = pv ∨ a = x)) ∧
    (∃ e ∈ es.val, opt.rewrite.edge_arg f e.1 e.2 k = ok (some x)) ∧
    x.val < f.val_types.val.length ∧
    pv.val < f.val_types.val.length ∧
    f.val_types.val[x.val]? = f.val_types.val[pv.val]? ∧
    defs.val[x.val]? = some ds ∧
    ((∃ blk p, ds = .Param blk p ∧ defB.val = blk.val) ∨
     (∃ blk i, ds = .Instr blk i ∧ defB.val = blk.val)) ∧
    defB.val ≠ b.val ∧
    opt.cfg.Cfg.dominates g defB b = ok true

private theorem loop3_spec (f : ssa.SsaFunction) {es : alloc.vec.Vec (U32 × U32)} {k : Usize}
    {pv x : ssa.ValId}
    (run : opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0_loop0
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      es k pv none true 0#usize = ok (some x, true)) :
    (∀ e ∈ es.val, ∃ a, opt.rewrite.edge_arg f e.1 e.2 k = ok (some a) ∧ (a = pv ∨ a = x)) ∧
    (∃ e ∈ es.val, opt.rewrite.edge_arg f e.1 e.2 k = ok (some x)) := by
  let Inv (st : Option ssa.ValId × Bool × Usize) : Prop :=
    st.2.1 = true →
      (∀ j, j < st.2.2.val → ∀ e, es.val[j]? = some e →
        ∃ a, opt.rewrite.edge_arg f e.1 e.2 k = ok (some a) ∧
          (a = pv ∨ ∃ u, st.1 = some u ∧ a = u)) ∧
      (∀ u, st.1 = some u → ∃ e ∈ es.val, opt.rewrite.edge_arg f e.1 e.2 k = ok (some u))
  let Post (res : Option ssa.ValId × Bool) : Prop :=
    res.2 = true →
      (∀ e ∈ es.val, ∃ a, opt.rewrite.edge_arg f e.1 e.2 k = ok (some a) ∧
        (a = pv ∨ ∃ u, res.1 = some u ∧ a = u)) ∧
      (∀ u, res.1 = some u → ∃ e ∈ es.val, opt.rewrite.edge_arg f e.1 e.2 k = ok (some u))
  unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0_loop0 at run
  have h := Extracted.loop_partial _ Inv Post ?_ _
    (fun _ => ⟨fun j hj => by simp at hj, fun _ hu => by cases hu⟩) _ run
  · obtain ⟨hall, hsome⟩ := h rfl
    refine ⟨fun e he => ?_, hsome x rfl⟩
    obtain ⟨a, harg, hcase⟩ := hall e he
    rcases hcase with hEq | ⟨u, hu, hEq⟩
    · exact ⟨a, harg, .inl hEq⟩
    · cases Option.some.inj hu
      exact ⟨a, harg, .inr hEq⟩
  · rintro ⟨uniq, ok1, idx⟩ inv
    constructor
    · intro res done
      change opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0_loop0.body
        f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
        es k pv uniq ok1 idx = ok (.done res) at done
      unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0_loop0.body at done
      dsimp only at done
      split at done
      · rename_i hok
        split at done
        · simp [bind_eq_ok] at done
        · rename_i hge
          cases Result.ok_injective done
          intro _
          refine ⟨fun e he => ?_, (inv hok).2⟩
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
          have jLt : j < idx.val := by
            have h1 := (List.getElem?_eq_some_iff.mp hj).1
            have h2 : es.val.length ≤ idx.val := Nat.le_of_not_gt (by simpa using hge)
            omega
          exact (inv hok).1 j jLt e hj
      · rename_i hnot
        cases Result.ok_injective done
        intro htrue
        exact absurd htrue hnot
    · rintro ⟨uniq1, ok2, idx1⟩ step
      change opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0_loop0.body
        f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
        es k pv uniq ok1 idx = ok (.cont (uniq1, ok2, idx1)) at step
      unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0_loop0.body at step
      dsimp only at step
      split at step
      swap
      · cases Result.ok_injective step
      rename_i hok
      split at step
      swap
      · cases Result.ok_injective step
      rename_i hlt
      rw [bind_eq_ok] at step; obtain ⟨⟨p, arm⟩, readE, step⟩ := step
      change Std.bind (opt.rewrite.edge_arg _ p arm k) _ = _ at step
      rw [bind_eq_ok] at step; obtain ⟨o, edgeRun, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨⟨uNext, okNext⟩, upd, step⟩ := step
      change Std.bind (idx + 1#usize) _ = _ at step
      rw [bind_eq_ok] at step; obtain ⟨idxNext, bumped, step⟩ := step
      have hStep := ControlFlow.cont.inj (Result.ok_injective step)
      rcases Prod.mk.inj hStep with ⟨rfl, hStep2⟩
      rcases Prod.mk.inj hStep2 with ⟨rfl, rfl⟩
      obtain ⟨eIn, eVal⟩ := vidx_ok _ _ _ readE
      have eMem : (p, arm) ∈ es.val := by
        rw [eVal]; exact List.getElem_mem eIn
      have idxNextVal := add1_ok _ _ bumped
      intro okNextTrue
      have fEq : ssa.SsaFunction.mk f.id f.mod_atom f.fun_atom f.arity f.conv
          f.param_types f.ret_types f.blocks f.val_types = f := by
        cases f; rfl
      rw [fEq] at edgeRun
      cases o with
      | none =>
        cases Result.ok_injective upd
        cases okNextTrue
      | some a =>
        rw [bind_eq_ok] at upd
        obtain ⟨nePv, nePvRun, upd⟩ := upd
        cases nePv with
        | false =>
          cases Result.ok_injective upd
          have aEqPv : a = pv := by
            simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
              ssa.ValId.Insts.CoreCmpPartialEqValId, ssa.ValId.Insts.CoreCmpPartialEqValId.eq] at nePvRun
            exact nePvRun
          refine ⟨fun j jLt e atJ => ?_, (inv hok).2⟩
          by_cases hje : j < idx.val
          · exact (inv hok).1 j hje e atJ
          · have hjeq : j = idx.val := by rw [idxNextVal] at jLt; omega
            subst hjeq
            have eEq : e = (p, arm) := by
              have h1 := List.getElem?_eq_getElem eIn
              rw [← eVal] at h1
              exact Option.some.inj (atJ.symm.trans h1)
            subst eEq
            exact ⟨a, edgeRun, .inl aEqPv⟩
        | true =>
          simp only [ite_true] at upd
          rw [bind_eq_ok] at upd
          obtain ⟨⟨vi, b1⟩, updInner, upd⟩ := upd
          change ok (some vi, b1) = ok (uNext, okNext) at upd
          cases Result.ok_injective upd
          cases uniq with
          | none =>
            cases Result.ok_injective updInner
            refine ⟨fun j jLt e atJ => ?_, fun u hu => ?_⟩
            · by_cases hje : j < idx.val
              · obtain ⟨a', harg', hcase'⟩ := (inv hok).1 j hje e atJ
                rcases hcase' with hEq | ⟨_, hnone, _⟩
                · exact ⟨a', harg', .inl hEq⟩
                · cases hnone
              · have hjeq : j = idx.val := by rw [idxNextVal] at jLt; omega
                subst hjeq
                have eEq : e = (p, arm) := by
                  have h1 := List.getElem?_eq_getElem eIn
                  rw [← eVal] at h1
                  exact Option.some.inj (atJ.symm.trans h1)
                subst eEq
                exact ⟨a, edgeRun, .inr ⟨a, rfl, rfl⟩⟩
            · cases Option.some.inj hu
              exact ⟨(p, arm), eMem, edgeRun⟩
          | some u =>
            rw [bind_eq_ok] at updInner
            obtain ⟨neU, neURun, updInner⟩ := updInner
            rw [bind_eq_ok] at updInner
            obtain ⟨b3, b3Run, updInner⟩ := updInner
            cases Result.ok_injective updInner
            cases neU with
            | true =>
              simp only [ite_true] at b3Run
              cases Result.ok_injective b3Run
              cases okNextTrue
            | false =>
              simp only [Bool.false_eq_true, ite_false] at b3Run
              cases Result.ok_injective b3Run
              have aEqU : a = vi := by
                simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                  ssa.ValId.Insts.CoreCmpPartialEqValId, ssa.ValId.Insts.CoreCmpPartialEqValId.eq] at neURun
                exact neURun.symm
              refine ⟨fun j jLt e atJ => ?_, (inv hok).2⟩
              by_cases hje : j < idx.val
              · exact (inv hok).1 j hje e atJ
              · have hjeq : j = idx.val := by rw [idxNextVal] at jLt; omega
                subst hjeq
                have eEq : e = (p, arm) := by
                  have h1 := List.getElem?_eq_getElem eIn
                  rw [← eVal] at h1
                  exact Option.some.inj (atJ.symm.trans h1)
                subst eEq
                exact ⟨a, edgeRun, .inr ⟨vi, rfl, aEqU⟩⟩

private def TableSound (f : ssa.SsaFunction) (g : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : IncomingEdges) (preds : alloc.vec.Vec U32) (subst : alloc.vec.Vec ssa.ValId) : Prop :=
  subst.val.length = f.val_types.val.length ∧
  ∀ (v w : ssa.ValId), subst.val[v.val]? = some w → TrivialPhiEntry f g defs edges preds v w

private theorem ite_elim {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  by_cases hc : c
  · exact .inl ⟨hc, by simpa [hc] using h⟩
  · exact .inr ⟨hc, by simpa [hc] using h⟩

private theorem loop2_sound (f : ssa.SsaFunction) (fx : opt.facts.Facts) (fi : Usize)
    (g : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : IncomingEdges) (preds : alloc.vec.Vec U32)
    {b : Usize} {blkB : ssa.SsaBlock} {es : alloc.vec.Vec (U32 × U32)} {pCount : U32}
    {subst subst1 : alloc.vec.Vec ssa.ValId} {changed changed1 : U32}
    (bGe1 : 1 ≤ b.val)
    (atB : f.blocks.val[b.val]? = some blkB)
    (reachB : opt.cfg.Cfg.reachable g b = ok true)
    (atEs : edges.val[b.val]? = some es)
    (esGe2 : 2 ≤ es.val.length)
    (atPreds : preds.val[b.val]? = some pCount)
    (predEq : pCount.val = es.val.length)
    (prior : TableSound f g defs edges preds subst)
    (run : opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      fx fi g defs subst changed b es 0#usize = ok (subst1, changed1)) :
    TableSound f g defs edges preds subst1 := by
  unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (st : alloc.vec.Vec ssa.ValId × U32 × Usize) => TableSound f g defs edges preds st.1)
    (fun (res : alloc.vec.Vec ssa.ValId × U32) => TableSound f g defs edges preds res.1) ?_ _ prior _ run
  rintro ⟨cur, ch, k⟩ inv
  constructor
  · intro res done
    change opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0.body
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      fx fi g defs b es cur ch k = ok (.done res) at done
    unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0.body at done
    rw [bind_eq_ok] at done; obtain ⟨sb, _, done⟩ := done
    dsimp only at done
    split at done
    · simp [bind_eq_ok] at done
    · cases Result.ok_injective done; exact inv
  · rintro ⟨nextSub, nextCh, nextK⟩ step
    change opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0.body
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      fx fi g defs b es cur ch k = ok (.cont (nextSub, nextCh, nextK)) at step
    unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0_loop0.body at step
    rw [bind_eq_ok] at step; obtain ⟨sb, readSb, step⟩ := step
    dsimp only at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step; obtain ⟨pv, readPv, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨⟨uniq, ok1⟩, scanEdges, step⟩ := step
    change Std.bind (if ok1 then _ else _) _ = _ at step
    rw [bind_eq_ok] at step; obtain ⟨⟨sub1, ch1⟩, upd, step⟩ := step
    change Std.bind (k + 1#usize) _ = _ at step
    rw [bind_eq_ok] at step; obtain ⟨k1, _, step⟩ := step
    cases (Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))).1
    obtain ⟨bIn, sbVal⟩ := vidx_ok _ _ _ readSb
    have sbEq : sb = blkB := by
      have h1 := List.getElem?_eq_getElem bIn
      rw [← sbVal] at h1
      exact Option.some.inj (h1.symm.trans atB)
    rw [sbEq] at readPv
    obtain ⟨kIn, pvVal⟩ := vidx_ok _ _ _ readPv
    have pvAt : blkB.params.val[k.val]? = some pv :=
      List.getElem?_eq_some_iff.mpr ⟨kIn, pvVal.symm⟩
    cases ok1 with
    | false =>
      cases Result.ok_injective upd; exact inv
    | true =>
      simp only [ite_true] at upd
      cases uniq with
      | none => cases Result.ok_injective upd; exact inv
      | some x =>
        simp only [lift, bind_ok] at upd
        rcases ite_elim upd with ⟨xiLt, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rcases ite_elim upd with ⟨piLt, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rw [bind_eq_ok] at upd; obtain ⟨vtX, readVtX, upd⟩ := upd
        rw [bind_eq_ok] at upd; obtain ⟨vtP, readVtP, upd⟩ := upd
        rw [bind_eq_ok] at upd; obtain ⟨tyEq, tyEqRun, upd⟩ := upd
        rcases ite_elim upd with ⟨htyEq, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rw [htyEq] at tyEqRun
        rw [bind_eq_ok] at upd; obtain ⟨vfX, _, upd⟩ := upd
        rw [bind_eq_ok] at upd; obtain ⟨vfP, _, upd⟩ := upd
        rw [bind_eq_ok] at upd; obtain ⟨leqOk, _, upd⟩ := upd
        rcases ite_elim upd with ⟨_, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rw [bind_eq_ok] at upd; obtain ⟨ds, readDs, upd⟩ := upd
        rw [bind_eq_ok] at upd; obtain ⟨defB, defBRun, upd⟩ := upd
        rcases ite_elim upd with ⟨defNotMax, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rcases ite_elim upd with ⟨defNeB, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rw [bind_eq_ok] at upd; obtain ⟨domOk, domRun, upd⟩ := upd
        rcases ite_elim upd with ⟨hdomOk, upd⟩ | ⟨_, upd⟩
        swap; · cases Result.ok_injective upd; exact inv
        rw [hdomOk] at domRun
        rw [bind_eq_ok] at upd; obtain ⟨isBs, _, upd⟩ := upd
        rcases ite_elim upd with ⟨_, upd⟩ | ⟨_, upd⟩
        · cases Result.ok_injective upd; exact inv
        ·
              rw [bind_eq_ok] at upd; obtain ⟨⟨_, save⟩, readMut, upd⟩ := upd
              change Std.bind (ch + 1#u32) _ = _ at upd
              rw [bind_eq_ok] at upd; obtain ⟨_, _, upd⟩ := upd
              cases (Prod.mk.inj (Result.ok_injective upd)).1
              obtain ⟨piIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ readMut
              have piVal : (UScalar.cast .Usize pv).val = pv.val := cast_usize pv
              have xiVal : (UScalar.cast .Usize x).val = x.val := cast_usize x
              refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact inv.1, fun v w atV => ?_⟩
              rw [alloc.vec.Vec.set_val_eq, piVal] at atV
              by_cases hv : v.val = pv.val
              · have vEqPv : v = pv := UScalar.eq_of_val_eq hv
                subst v
                rw [List.getElem?_set_self (by simpa [piVal] using piIn)] at atV
                cases Option.some.inj atV
                have xLt' : x.val < f.val_types.val.length := by
                  simpa [xiVal] using xiLt
                have pLt' : pv.val < f.val_types.val.length := by
                  simpa [piVal] using piLt
                obtain ⟨_, vtXVal⟩ := vidx_ok _ _ _ readVtX
                obtain ⟨_, vtPVal⟩ := vidx_ok _ _ _ readVtP
                have vtEq : vtX = vtP := by
                  simp only [ssa.ValType.Insts.CoreCmpPartialEqValType.eq] at tyEqRun
                  have hdisc := of_decide_eq_true (Result.ok_injective tyEqRun)
                  cases vtX <;> cases vtP <;> simp [ssa.ValType.read_discriminant] at hdisc ⊢
                have tySame : f.val_types.val[x.val]? = f.val_types.val[pv.val]? := by
                  rw [List.getElem?_eq_getElem xLt', List.getElem?_eq_getElem pLt']
                  have h1 : f.val_types.val[x.val] = vtX := by simpa [xiVal] using vtXVal.symm
                  have h2 : f.val_types.val[pv.val] = vtP := by simpa [piVal] using vtPVal.symm
                  rw [h1, h2, vtEq]
                obtain ⟨dsIn, dsVal⟩ := vidx_ok _ _ _ readDs
                have dsAt : defs.val[x.val]? = some ds := by
                  have h := List.getElem?_eq_getElem dsIn
                  rw [← dsVal] at h
                  simpa [xiVal] using h
                have defShape : (∃ blk p, ds = .Param blk p ∧ defB.val = blk.val) ∨
                    (∃ blk i, ds = .Instr blk i ∧ defB.val = blk.val) := by
                  have hneMax : defB ≠ core.num.Usize.MAX := by simpa using defNotMax
                  cases ds with
                  | Undef =>
                    cases Result.ok_injective defBRun
                    exact absurd rfl hneMax
                  | Multi =>
                    cases Result.ok_injective defBRun
                    exact absurd rfl hneMax
                  | Param blk p =>
                    cases Result.ok_injective defBRun
                    exact .inl ⟨blk, p, rfl, cast_usize blk⟩
                  | Instr blk i =>
                    cases Result.ok_injective defBRun
                    exact .inr ⟨blk, i, rfl, cast_usize blk⟩
                have defNe : defB.val ≠ b.val := fun eq => by
                  have hne : defB ≠ b := by simpa using defNeB
                  exact hne (UScalar.eq_of_val_eq eq)
                have ⟨hallE, hsomeE⟩ := loop3_spec f scanEdges
                exact .inr ⟨b, k, blkB, es, pCount, ds, defB, bGe1, atB, pvAt, reachB, atEs, esGe2,
                  atPreds, predEq, hallE, hsomeE, xLt', pLt', tySame, dsAt, defShape,
                  defNe, domRun⟩
              · rw [List.getElem?_set_ne (Ne.symm hv)] at atV
                exact inv.2 v w atV

private theorem loop1_sound (f : ssa.SsaFunction) (fx : opt.facts.Facts) (fi : Usize)
    (g : opt.cfg.Cfg) (defs : alloc.vec.Vec opt.cfg.DefSite)
    (edges : IncomingEdges) (preds : alloc.vec.Vec U32)
    {subst0 subst1 : alloc.vec.Vec ssa.ValId} {changed : U32}
    (prior : TableSound f g defs edges preds subst0)
    (run : opt.rewrite.eliminate_trivial_phis_loop0_loop0
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      fx fi g defs edges preds subst0 0#u32 1#usize = ok (subst1, changed)) :
    TableSound f g defs edges preds subst1 := by
  unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0 at run
  refine Extracted.loop_partial _
    (fun (st : alloc.vec.Vec ssa.ValId × U32 × Usize) => 1 ≤ st.2.2.val ∧ TableSound f g defs edges preds st.1)
    (fun (res : alloc.vec.Vec ssa.ValId × U32) => TableSound f g defs edges preds res.1)
    ?_ _ ⟨by simp, prior⟩ _ run
  rintro ⟨cur, ch, b⟩ ⟨bGe1, inv⟩
  constructor
  · intro res done
    change opt.rewrite.eliminate_trivial_phis_loop0_loop0.body
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      fx fi g defs edges preds cur ch b = ok (.done res) at done
    unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0.body at done
    dsimp only at done
    split at done
    · simp [bind_eq_ok] at done
      obtain ⟨_, _, _, _, _, _, hdone⟩ := done
      split at hdone
      · simp [bind_eq_ok] at hdone
        obtain ⟨_, _, _, _, hdone⟩ := hdone
        split at hdone <;> simp [bind_eq_ok] at hdone
      · simp [bind_eq_ok] at hdone
    · cases Result.ok_injective done; exact inv
  · rintro ⟨nextSub, nextCh, nextB⟩ step
    change opt.rewrite.eliminate_trivial_phis_loop0_loop0.body
      f.id f.mod_atom f.fun_atom f.arity f.conv f.param_types f.ret_types f.blocks f.val_types
      fx fi g defs edges preds cur ch b = ok (.cont (nextSub, nextCh, nextB)) at step
    unfold opt.rewrite.eliminate_trivial_phis_loop0_loop0.body at step
    dsimp only at step
    split at step
    swap
    · cases Result.ok_injective step
    rw [bind_eq_ok] at step; obtain ⟨reachOk, reachRun, step⟩ := step
    cases reachOk with
    | false =>
      simp only [Bool.false_eq_true, ite_false] at step
      rw [bind_eq_ok] at step; obtain ⟨b2, bumped, step⟩ := step
      have hStep := ControlFlow.cont.inj (Result.ok_injective step)
      rcases Prod.mk.inj hStep with ⟨rfl, hStep2⟩
      rcases Prod.mk.inj hStep2 with ⟨_, rfl⟩
      exact ⟨by dsimp only at bGe1 ⊢; rw [add1_ok _ _ bumped]; omega, inv⟩
    | true =>
      simp only [ite_true] at step
      rw [bind_eq_ok] at step; obtain ⟨sb, readSb, step⟩ := step
      rw [bind_eq_ok] at step; obtain ⟨isEmp, _, step⟩ := step
      cases isEmp with
      | true =>
        simp only [ite_true] at step
        rw [bind_eq_ok] at step; obtain ⟨b3, bumped, step⟩ := step
        have hStep := ControlFlow.cont.inj (Result.ok_injective step)
        rcases Prod.mk.inj hStep with ⟨rfl, hStep2⟩
        rcases Prod.mk.inj hStep2 with ⟨_, rfl⟩
        exact ⟨by dsimp only at bGe1 ⊢; rw [add1_ok _ _ bumped]; omega, inv⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at step
        rw [bind_eq_ok] at step; obtain ⟨es, readEs, step⟩ := step
        split at step
        · rename_i esGe2
          rw [bind_eq_ok] at step; obtain ⟨pCount, readPreds, step⟩ := step
          simp only [lift, bind_ok] at step
          split at step
          · rename_i predEq
            rw [bind_eq_ok] at step; obtain ⟨⟨sub1, ch1⟩, runInner, step⟩ := step
            change Std.bind (b + 1#usize) _ = _ at step
            rw [bind_eq_ok] at step; obtain ⟨b3, bumped, step⟩ := step
            have hStep := ControlFlow.cont.inj (Result.ok_injective step)
            rcases Prod.mk.inj hStep with ⟨rfl, hStep2⟩
            rcases Prod.mk.inj hStep2 with ⟨_, rfl⟩
            obtain ⟨bIn, sbVal⟩ := vidx_ok _ _ _ readSb
            obtain ⟨esIn, esVal⟩ := vidx_ok _ _ _ readEs
            obtain ⟨pIn, pVal⟩ := vidx_ok _ _ _ readPreds
            have pEq : pCount.val = es.val.length := by
              have h := congrArg UScalar.val predEq
              simpa [cast_usize] using h
            exact ⟨by dsimp only at bGe1 ⊢; rw [add1_ok _ _ bumped]; omega,
              loop2_sound f fx fi g defs edges preds bGe1
                (List.getElem?_eq_some_iff.mpr ⟨bIn, sbVal.symm⟩) reachRun
                (List.getElem?_eq_some_iff.mpr ⟨esIn, esVal.symm⟩)
                (by simpa using esGe2)
                (List.getElem?_eq_some_iff.mpr ⟨pIn, pVal.symm⟩) pEq inv runInner⟩
          · rw [bind_eq_ok] at step; obtain ⟨b3, bumped, step⟩ := step
            have hStep := ControlFlow.cont.inj (Result.ok_injective step)
            rcases Prod.mk.inj hStep with ⟨rfl, hStep2⟩
            rcases Prod.mk.inj hStep2 with ⟨_, rfl⟩
            exact ⟨by dsimp only at bGe1 ⊢; rw [add1_ok _ _ bumped]; omega, inv⟩
        · rw [bind_eq_ok] at step; obtain ⟨b3, bumped, step⟩ := step
          have hStep := ControlFlow.cont.inj (Result.ok_injective step)
          rcases Prod.mk.inj hStep with ⟨rfl, hStep2⟩
          rcases Prod.mk.inj hStep2 with ⟨_, rfl⟩
          exact ⟨by dsimp only at bGe1 ⊢; rw [add1_ok _ _ bumped]; omega, inv⟩

private theorem identity_table {count : Usize} {table : alloc.vec.Vec ssa.ValId}
    (created : opt.rewrite.identity_subst count = ok table) :
    table.val.length = count.val ∧
      ∀ i, i < count.val → ∀ w, table.val[i]? = some w → w.val = i % 2 ^ 32 := by
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at created
  refine Extracted.loop_partial _
    (fun (st : alloc.vec.Vec ssa.ValId × Usize) =>
      st.1.val.length = st.2.val ∧ st.2.val ≤ count.val ∧
      ∀ i, i < st.2.val → ∀ w, st.1.val[i]? = some w → w.val = i % 2 ^ 32)
    (fun out => out.val.length = count.val ∧
      ∀ i, i < count.val → ∀ w, out.val[i]? = some w → w.val = i % 2 ^ 32)
    ?_ _ ⟨by simp [alloc.vec.Vec.with_capacity], Nat.zero_le _, fun _ h => by simp at h⟩ _ created
  rintro ⟨cur, idx⟩ ⟨hlen, hle, hent⟩
  dsimp only at hlen hle hent
  constructor
  · intro res done
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i hge
      cases ControlFlow.done.inj (Result.ok_injective done)
      have heq : idx.val = count.val := by
        have hnot : ¬ idx.val < count.val := by simpa using hge
        omega
      rw [heq] at hlen hent
      exact ⟨hlen, hent⟩
  · rintro ⟨next, idx1⟩ step
    simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
    split at step
    swap; · cases Result.ok_injective step
    rename_i hlt
    rw [bind_eq_ok] at step; obtain ⟨pushed, hpush, step⟩ := step
    rw [bind_eq_ok] at step; obtain ⟨inc, hinc, step⟩ := step
    have hcont := ControlFlow.cont.inj (Result.ok_injective step)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcont
    have hincVal := add1_ok _ _ hinc
    have hlt' : idx.val < count.val := by simpa using hlt
    refine ⟨by rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]; simp [hlen, hincVal], by rw [hincVal]; omega,
      fun i hi w atI => ?_⟩
    rw [BeamcProofs.Ssa.push_ok _ _ _ hpush, List.getElem?_append] at atI
    split at atI
    · rename_i hiOld
      exact hent i (by omega) w atI
    · rename_i hiNew
      have hiEq : i = idx.val := by rw [hincVal] at hi; omega
      subst hiEq
      rw [hlen, Nat.sub_self, List.getElem?_singleton] at atI
      simp only [↓reduceIte, Option.some.injEq] at atI
      subst atI
      rw [UScalar.cast_val_eq]
      rfl

/-- Every entry of `s.subst1` satisfies `TrivialPhiEntry`. -/
theorem Step.table_sound {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize}
    (s : Step f fx fi out) :
    TableSound f s.g s.defs s.edges s.preds s.subst1 := by
  obtain ⟨idLen, idEnt⟩ := identity_table s.idSubst
  have init : TableSound f s.g s.defs s.edges s.preds s.subst0 := by
    refine ⟨by simpa using idLen, fun v w atV => .inl ?_⟩
    have hv := (List.getElem?_eq_some_iff.mp atV).1
    have hlt : v.val < f.val_types.val.length := by simpa [idLen] using hv
    have eq := idEnt v.val (by simpa using hlt) w atV
    have vMod : v.val % 2 ^ 32 = v.val := Nat.mod_eq_of_lt v.bv.isLt
    exact UScalar.eq_of_val_eq (eq.trans vMod)
  exact loop1_sound f fx fi s.g s.defs s.edges s.preds init s.scanned

/-! ### 4. Incoming edges completeness and no side-exit into trivial-phi blocks -/

private theorem in_edges_empty_scratch {before after : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : alloc.vec.Vec.resize (BuiltinClone (U32 × ssa.BlockId)) before 0#usize
      (0#u32, 0#u32) = ok after) :
    after = alloc.vec.Vec.new _ := by
  have spec := alloc.vec.Vec.resize_spec (BuiltinClone (U32 × ssa.BlockId)) before
    0#usize (0#u32, 0#u32) rfl
  rw [run] at spec
  apply alloc.vec.Vec.ext
  simpa [List.resize] using ((WP.spec_ok after).mp spec)

private theorem in_edges_loop0_spec {v : alloc.vec.Vec ssa.SsaBlock} {e out : IncomingEdges}
    {b : Usize}
    (hinit : e.val.length = b.val ∧ b.val ≤ v.val.length ∧ ∀ x ∈ e.val, x.val = [])
    (run : opt.rewrite.in_edges_loop0 v e b = ok out) :
    out.val.length = v.val.length ∧ ∀ c (hc : c < out.val.length), (out.val[c]'hc).val = [] := by
  unfold opt.rewrite.in_edges_loop0 at run
  have h := Extracted.loop_partial _
    (fun (st : IncomingEdges × Usize) =>
      st.1.val.length = st.2.val ∧ st.2.val ≤ v.val.length ∧ ∀ x ∈ st.1.val, x.val = [])
    (fun res => res.val.length = v.val.length ∧ ∀ x ∈ res.val, x.val = [])
    ?_ (e, b) hinit out run
  · exact ⟨h.1, fun c hc => h.2 _ (List.getElem_mem hc)⟩
  · rintro ⟨cur, i⟩ ⟨hlen, hle, hemp⟩
    dsimp only at hlen hle hemp
    constructor
    · intro res done
      simp only [opt.rewrite.in_edges_loop0.body] at done
      split at done
      · simp [bind_eq_ok] at done
      · rename_i hge
        cases Result.ok_injective done
        have heq : i.val = v.val.length := by
          have hnot : ¬ i.val < v.val.length := by simpa using hge
          omega
        exact ⟨hlen.trans heq, hemp⟩
    · rintro ⟨next, j⟩ step
      simp only [opt.rewrite.in_edges_loop0.body] at step
      split at step
      swap; · cases Result.ok_injective step
      rename_i hlt
      obtain ⟨pushed, hpush, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j', hj', step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have hjVal := add1_ok _ _ hj'
      have hlt' : i.val < v.val.length := by simpa using hlt
      refine ⟨by rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]; simp [hlen, hjVal], by rw [hjVal]; omega, fun x hx => ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ hpush] at hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact hemp x h1
      · rw [List.mem_singleton] at h1; subst h1; rfl

private theorem in_edges_loop1_loop0_spec {e out : IncomingEdges} {p : Usize}
    {arms : alloc.vec.Vec (U32 × ssa.BlockId)}
    (run : opt.rewrite.in_edges_loop1_loop0 e p arms 0#usize = ok out) :
    out.val.length = e.val.length ∧
    (∀ c (hc : c < out.val.length) (hc0 : c < e.val.length),
      (out.val[c]'hc).val.length = (e.val[c]'hc0).val.length + (arms.val.map (·.2.val)).count c ∧
      ∀ x ∈ (e.val[c]'hc0).val, x ∈ (out.val[c]'hc).val) ∧
    (∀ a ∈ arms.val, ∀ (ht : a.2.val < out.val.length),
      (UScalar.cast .U32 p, a.1) ∈ (out.val[a.2.val]'ht).val) := by
  let Inv (st : IncomingEdges × Usize) : Prop :=
    st.1.val.length = e.val.length ∧
    (∀ c (hc : c < st.1.val.length) (hc0 : c < e.val.length),
      (st.1.val[c]'hc).val.length =
        (e.val[c]'hc0).val.length + ((arms.val.take st.2.val).map (·.2.val)).count c ∧
      ∀ x ∈ (e.val[c]'hc0).val, x ∈ (st.1.val[c]'hc).val) ∧
    (∀ j (hj : j < st.2.val) (hja : j < arms.val.length)
      (ht : (arms.val[j]'hja).2.val < st.1.val.length),
      (UScalar.cast .U32 p, (arms.val[j]'hja).1) ∈ (st.1.val[(arms.val[j]'hja).2.val]'ht).val)
  let Post (res : IncomingEdges) : Prop :=
    res.val.length = e.val.length ∧
    (∀ c (hc : c < res.val.length) (hc0 : c < e.val.length),
      (res.val[c]'hc).val.length = (e.val[c]'hc0).val.length + (arms.val.map (·.2.val)).count c ∧
      ∀ x ∈ (e.val[c]'hc0).val, x ∈ (res.val[c]'hc).val) ∧
    (∀ a ∈ arms.val, ∀ (ht : a.2.val < res.val.length),
      (UScalar.cast .U32 p, a.1) ∈ (res.val[a.2.val]'ht).val)
  unfold opt.rewrite.in_edges_loop1_loop0 at run
  refine Extracted.loop_partial _ Inv Post ?_ (e, 0#usize)
    ⟨rfl, fun c hc hc0 => ⟨by simp, fun x hx => hx⟩, fun j hj => by simp at hj⟩ out run
  rintro ⟨cur, k⟩ ⟨hlen, hcnt, hmem⟩
  dsimp only at hlen hcnt hmem
  constructor
  · intro res done
    simp only [opt.rewrite.in_edges_loop1_loop0.body] at done
    split at done
    · obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      simp only [lift, bind_ok] at done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      cases Result.ok_injective done
    · rename_i hge
      cases Result.ok_injective done
      have hfin : arms.val.length ≤ k.val := by simpa using hge
      refine ⟨hlen, fun c hc hc0 => ?_, fun a ha ht => ?_⟩
      · simpa [List.take_of_length_le hfin] using hcnt c hc hc0
      · obtain ⟨j, hja, rfl⟩ := List.getElem_of_mem ha
        exact hmem j (by omega) hja ht
  · rintro ⟨next, k1⟩ step
    simp only [opt.rewrite.in_edges_loop1_loop0.body] at step
    split at step
    swap; · cases Result.ok_injective step
    obtain ⟨⟨i1, bi⟩, readA, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨hk, armAt⟩ := vidx_ok _ _ _ readA
    simp only [lift, bind_ok] at step
    obtain ⟨e1, upd, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨k1', hk1, step⟩ := (bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
    have hk1Val := add1_ok _ _ hk1
    have takeEq : (arms.val.take k1.val).map (·.2.val) =
        (arms.val.take k.val).map (·.2.val) ++ [bi.val] := by
      rw [hk1Val, List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, ← armAt]
    have tVal : (UScalar.cast .Usize bi).val = bi.val := cast_usize bi
    split at upd
    · rename_i hlt
      obtain ⟨⟨row, back⟩, opened, upd⟩ := (bind_eq_ok _ _ _).mp upd
      obtain ⟨inside, rowAt, rfl⟩ := vidx_mut_ok _ _ _ _ opened
      obtain ⟨pushed, hpush, upd⟩ := (bind_eq_ok _ _ _).mp upd
      cases Result.ok_injective upd
      have hlen' : (cur.set (UScalar.cast .Usize bi) pushed).val.length = e.val.length := by
        simpa [alloc.vec.Vec.set_val_eq] using hlen
      have hpushVal := BeamcProofs.Ssa.push_ok _ _ _ hpush
      refine ⟨hlen', fun c hc hc0 => ?_, fun j hj hja ht => ?_⟩
      · have hcCur : c < cur.val.length := by simpa [hlen'] using hc
        rw [takeEq, List.count_append, List.count_singleton]
        simp only [alloc.vec.Vec.set_val_eq, tVal, List.getElem_set]
        by_cases hcb : bi.val = c
        · subst hcb
          simp only [↓reduceIte, beq_self_eq_true, hpushVal, List.length_append, List.length_singleton]
          have hrow : row = cur.val[bi.val]'hcCur := by simpa [tVal] using rowAt
          have hcOld := hcnt bi.val hcCur hc0
          refine ⟨by rw [hrow, hcOld.1]; omega, fun x hx => ?_⟩
          rw [hrow]
          exact List.mem_append_left _ (hcOld.2 x hx)
        · simp only [hcb, ↓reduceIte, beq_iff_eq, Nat.add_zero]
          exact hcnt c hcCur hc0
      · have htCur : (arms.val[j]'hja).2.val < cur.val.length := by simpa [hlen'] using ht
        simp only [alloc.vec.Vec.set_val_eq, tVal, List.getElem_set]
        by_cases hjk : j < k.val
        · have old := hmem j hjk hja htCur
          split
          · rename_i hsame
            rw [hpushVal]
            have hrow : row = cur.val[(arms.val[j]'hja).2.val]'htCur := by
              simpa [tVal, hsame] using rowAt
            rw [hrow]
            exact List.mem_append_left _ old
          · exact old
        · have hjeq : j = k.val := by rw [hk1Val] at hj; omega
          subst hjeq
          have ha2 : (arms.val[k.val]'hja).2 = bi := (congrArg Prod.snd armAt).symm
          have ha1 : (arms.val[k.val]'hja).1 = i1 := (congrArg Prod.fst armAt).symm
          have hite : (if bi.val = (arms.val[k.val]'hja).2.val then pushed else cur.val[(arms.val[k.val]'hja).2.val]'htCur) = pushed := by
            simp [ha2]
          rw [hite, hpushVal, ha1]
          exact List.mem_append_right _ (List.mem_singleton_self _)
    · rename_i hge
      cases Result.ok_injective upd
      have hbiGe : cur.val.length ≤ bi.val := by
        have hnot : ¬ (UScalar.cast .Usize bi).val < cur.val.length := by simpa using hge
        simpa [tVal] using Nat.le_of_not_gt hnot
      refine ⟨hlen, fun c hc hc0 => ?_, fun j hj hja ht => ?_⟩
      · rw [takeEq, List.count_append, List.count_singleton]
        have hne : bi.val ≠ c := by omega
        simp only [beq_iff_eq, hne, ↓reduceIte, Nat.add_zero]
        exact hcnt c hc hc0
      · by_cases hjk : j < k.val
        · exact hmem j hjk hja ht
        · have hjeq : j = k.val := by rw [hk1Val] at hj; omega
          subst hjeq
          have ha2 : (arms.val[k.val]'hja).2 = bi := (congrArg Prod.snd armAt).symm
          have ht' : bi.val < cur.val.length := by rwa [← ha2]
          omega

/-- Completeness and exact length of `opt.rewrite.in_edges`. -/
theorem in_edges_spec {f : ssa.SsaFunction} {edges : IncomingEdges}
    (run : opt.rewrite.in_edges f = ok edges) (fits : f.blocks.val.length < 2 ^ 32) :
    edges.val.length = f.blocks.val.length ∧
    (∀ b (hb : b < edges.val.length),
      (edges.val[b]'hb).val.length =
        (f.blocks.val.flatMap (fun blk => armTargets blk.term)).count b) ∧
    (∀ p (hp : p < f.blocks.val.length),
      ∃ arms, opt.ir.term_arms (f.blocks.val[p]'hp).term (alloc.vec.Vec.new _) = ok arms ∧
        ∀ a ∈ arms.val, ∀ (ht : a.2.val < edges.val.length),
          (UScalar.ofNatCore p (by rw [UScalarTy.U32_numBits_eq]; omega), a.1) ∈ (edges.val[a.2.val]'ht).val) := by
  simp only [opt.rewrite.in_edges] at run
  obtain ⟨e1, init, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1Len, e1Emp⟩ := in_edges_loop0_spec
    ⟨by simp [alloc.vec.Vec.with_capacity], Nat.zero_le _, by simp [alloc.vec.Vec.with_capacity]⟩ init
  let Inv (st : IncomingEdges × Usize × alloc.vec.Vec (U32 × ssa.BlockId)) : Prop :=
    st.1.val.length = f.blocks.val.length ∧
    (∀ b (hb : b < st.1.val.length),
      (st.1.val[b]'hb).val.length =
        ((f.blocks.val.take st.2.1.val).flatMap (fun blk => armTargets blk.term)).count b) ∧
    (∀ p (hp : p < st.2.1.val) (hpb : p < f.blocks.val.length),
      ∃ arms, opt.ir.term_arms (f.blocks.val[p]'hpb).term (alloc.vec.Vec.new _) = ok arms ∧
        ∀ a ∈ arms.val, ∀ (ht : a.2.val < st.1.val.length),
          (UScalar.ofNatCore p (by rw [UScalarTy.U32_numBits_eq]; omega), a.1) ∈ (st.1.val[a.2.val]'ht).val)
  let Post (res : IncomingEdges) : Prop :=
    res.val.length = f.blocks.val.length ∧
    (∀ b (hb : b < res.val.length),
      (res.val[b]'hb).val.length =
        (f.blocks.val.flatMap (fun blk => armTargets blk.term)).count b) ∧
    (∀ p (hp : p < f.blocks.val.length),
      ∃ arms, opt.ir.term_arms (f.blocks.val[p]'hp).term (alloc.vec.Vec.new _) = ok arms ∧
        ∀ a ∈ arms.val, ∀ (ht : a.2.val < res.val.length),
          (UScalar.ofNatCore p (by rw [UScalarTy.U32_numBits_eq]; omega), a.1) ∈ (res.val[a.2.val]'ht).val)
  unfold opt.rewrite.in_edges_loop1 at run
  refine Extracted.loop_partial _ Inv Post ?_ _
    ⟨e1Len, fun b hb => by simp [e1Emp b hb], fun p hp => by simp at hp⟩ edges run
  rintro ⟨cur, i, arms⟩ ⟨hlen, hcnt, hmem⟩
  dsimp only at hlen hcnt hmem
  constructor
  · intro res done
    simp only [opt.rewrite.in_edges_loop1.body] at done
    split at done
    · obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp done
      cases Result.ok_injective done
    · rename_i hge
      cases Result.ok_injective done
      have hfin : f.blocks.val.length ≤ i.val := by simpa using hge
      refine ⟨hlen, fun b hb => ?_, fun p hp => hmem p (by omega) hp⟩
      simpa [List.take_of_length_le hfin] using hcnt b hb
  · rintro ⟨next, j, arms'⟩ step
    simp only [opt.rewrite.in_edges_loop1.body] at step
    split at step
    swap; · cases Result.ok_injective step
    obtain ⟨scratch, cleared, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨sb, readSb, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ readSb
    obtain ⟨listed, enumerated, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨visited, visit, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i1, hi1, step⟩ := (bind_eq_ok _ _ _).mp step
    have heq := ControlFlow.cont.inj (Result.ok_injective step)
    rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    rw [in_edges_empty_scratch cleared] at enumerated
    obtain ⟨vLen, vCnt, vMem⟩ := in_edges_loop1_loop0_spec visit
    have hi1Val := add1_ok _ _ hi1
    refine ⟨vLen.trans hlen, fun b hb => ?_, fun p hp hpb => ?_⟩
    · have hbCur : b < cur.val.length := vLen ▸ hb
      rw [(vCnt b hb hbCur).1, hcnt b hbCur, hi1Val, List.take_succ_eq_append_getElem hi,
        List.flatMap_append, List.flatMap_singleton, List.count_append,
        MergeBlocksPreds.armTargets_eq enumerated]
    · by_cases hpi : p < i.val
      · obtain ⟨armsP, hrunP, hmemP⟩ := hmem p hpi hpb
        exact ⟨armsP, hrunP, fun a ha ht => (vCnt a.2.val ht (vLen ▸ ht)).2 _ (hmemP a ha (vLen ▸ ht))⟩
      · have hpeq : p = i.val := by rw [hi1Val] at hp; omega
        subst hpeq
        refine ⟨listed, enumerated, fun a ha ht => ?_⟩
        have hcast : UScalar.cast .U32 i = UScalar.ofNatCore i.val (by rw [UScalarTy.U32_numBits_eq]; omega) := by
          apply UScalar.eq_of_val_eq
          simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, UScalar.ofNatCore_val_eq]
          exact Nat.mod_eq_of_lt (by omega)
        rw [← hcast]
        exact vMem a ha ht

private theorem count_flatMap_blockTargets (blks : List ssa.SsaBlock) (b : Nat) :
    (blks.flatMap blockTargets).count b =
      (blks.flatMap exitTargets).count b +
      (blks.flatMap (fun blk => armTargets blk.term)).count b := by
  induction blks with
  | nil => simp
  | cons blk rest ih =>
    simp only [List.flatMap_cons, List.count_append, blockTargets]
    omega

/-- When `preds[b] == edges[b].len`, no instruction side-exit anywhere in `f` targets `b`. -/
theorem no_side_exit_of_pred_eq_edges {f : ssa.SsaFunction} {edges : IncomingEdges}
    {preds : alloc.vec.Vec U32}
    (inE : opt.rewrite.in_edges f = ok edges)
    (predC : opt.rewrite.pred_counts f = ok preds)
    (fits : f.blocks.val.length < 2 ^ 32)
    {b : Nat} {es : alloc.vec.Vec (U32 × U32)} {pCount : U32}
    (atEs : edges.val[b]? = some es)
    (atPreds : preds.val[b]? = some pCount)
    (eq : pCount.val = es.val.length) :
    ∀ blk ∈ f.blocks.val, b ∉ exitTargets blk := by
  obtain ⟨hbE, esEq⟩ := List.getElem?_eq_some_iff.mp atEs
  obtain ⟨hbP, pEq⟩ := List.getElem?_eq_some_iff.mp atPreds
  have hP := (pred_counts_hits predC).2 b hbP
  have hE := (in_edges_spec inE fits).2.1 b hbE
  rw [pEq] at hP
  rw [esEq] at hE
  have hsum := count_flatMap_blockTargets f.blocks.val b
  have hzero : (f.blocks.val.flatMap exitTargets).count b = 0 := by omega
  intro blk hblk hmem
  have hpos : 0 < (f.blocks.val.flatMap exitTargets).count b :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨blk, hblk, hmem⟩)
  omega

/-- Any value read by `opt.rewrite.edge_arg` is a verifier terminator use of that predecessor block. -/
theorem edge_arg_mem_term_uses {f : ssa.SsaFunction} {p arm : U32} {k : Usize} {a : ssa.ValId}
    (run : opt.rewrite.edge_arg f p arm k = ok (some a)) :
    ∃ (hp : p.val < f.blocks.val.length),
      a ∈ verifierTerminatorUses (f.blocks.val[p.val]'hp).term := by
  unfold opt.rewrite.edge_arg at run
  simp only [lift, bind_ok] at run
  obtain ⟨sb, readSb, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hp, sbEq⟩ := vidx_ok _ _ _ readSb
  have pVal : (UScalar.cast .Usize p).val = p.val := cast_usize p
  have hp' : p.val < f.blocks.val.length := by simpa [pVal] using hp
  have sbEq' : sb = f.blocks.val[p.val]'hp' := by simpa [pVal] using sbEq
  subst sbEq'
  obtain ⟨o, harm, run⟩ := (bind_eq_ok _ _ _).mp run
  cases o with
  | none => cases Result.ok_injective run
  | some args =>
    dsimp only at run
    split at run
    swap; · cases Result.ok_injective run
    obtain ⟨vi, readVi, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Option.some.inj (Result.ok_injective run)
    obtain ⟨hk, viEq⟩ := vidx_ok _ _ _ readVi
    have aMem : a ∈ args.val := by rw [viEq]; exact List.getElem_mem hk
    refine ⟨hp', ?_⟩
    cases hterm : (f.blocks.val[p.val]'hp').term with
    | Return _ => simp [hterm, opt.ir.arm_args] at harm
    | Jump _ jargs =>
      simp only [hterm, opt.ir.arm_args] at harm
      split at harm
      · cases Option.some.inj (Result.ok_injective harm)
        exact aMem
      · cases Result.ok_injective harm
    | Branch _ _ ys _ ns =>
      simp only [hterm, opt.ir.arm_args] at harm
      split at harm
      · cases Option.some.inj (Result.ok_injective harm)
        simp only [verifierTerminatorUses, List.mem_cons, List.mem_append]
        exact .inr (.inl aMem)
      · split at harm
        · cases Option.some.inj (Result.ok_injective harm)
          simp only [verifierTerminatorUses, List.mem_cons, List.mem_append]
          exact .inr (.inr aMem)
        · cases Result.ok_injective harm
    | TailCallDirect _ _ => simp [hterm, opt.ir.arm_args] at harm
    | Raise _ _ => simp [hterm, opt.ir.arm_args] at harm
    | Unreachable => simp [hterm, opt.ir.arm_args] at harm
    | Switch _ _ cases _ dflt =>
      simp only [hterm, opt.ir.arm_args] at harm
      split at harm
      · cases Option.some.inj (Result.ok_injective harm)
        simp only [verifierTerminatorUses, List.mem_cons, List.mem_append]
        exact .inr (.inr aMem)
      · split at harm
        · obtain ⟨diff, _, harm⟩ := (bind_eq_ok _ _ _).mp harm
          simp only [lift, bind_ok] at harm
          split at harm
          · obtain ⟨sc, readSc, harm⟩ := (bind_eq_ok _ _ _).mp harm
            cases Option.some.inj (Result.ok_injective harm)
            obtain ⟨hsc, scEq⟩ := vidx_ok _ _ _ readSc
            have scMem : sc ∈ cases.val := by rw [scEq]; exact List.getElem_mem hsc
            simp only [verifierTerminatorUses, List.mem_cons, List.mem_append, List.mem_flatMap]
            exact .inr (.inl ⟨sc, scMem, aMem⟩)
          · cases Result.ok_injective harm
        · cases Result.ok_injective harm
    | TailCallApply _ _ _ => simp [hterm, opt.ir.arm_args] at harm
    | TailCallFun _ _ => simp [hterm, opt.ir.arm_args] at harm
    | TailCallBif _ _ _ => simp [hterm, opt.ir.arm_args] at harm

/-! ### 5. Verification facts and row budget preservation -/

/-- A `TrivialPhiEntry` target `x` is defined in a block `defB ≠ b`, so its verifier
definition node cannot be `blockBase f b` and it cannot be a parameter of block `b`. -/
private theorem trivial_phi_x_node_ne {f : ssa.SsaFunction} (rows : RowsFit f.blocks.val)
    (blocksFit : f.blocks.val.length < 2 ^ 32)
    {defs_cfg : alloc.vec.Vec opt.cfg.DefSite} (defSites : opt.cfg.def_sites f = ok defs_cfg)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs}
    (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs))
    {b : Usize} (hb : b.val < f.blocks.val.length)
    {x : ssa.ValId} {ds : opt.cfg.DefSite} {defB : Usize}
    (dsAt : defs_cfg.val[x.val]? = some ds)
    (defShape : (∃ blk p, ds = .Param blk p ∧ defB.val = blk.val) ∨
      (∃ blk i, ds = .Instr blk i ∧ defB.val = blk.val))
    (defNe : defB.val ≠ b.val)
    {hxn : x.val < defs.node.val.length} {hxp : x.val < defs.pos.val.length}
    (siteX : SsaDefSite f G x.val (defs.node.val[x.val]'hxn) (defs.pos.val[x.val]'hxp)) :
    (defs.node.val[x.val]'hxn).val ≠ blockBase f b.val := by
  have fits := so_instr_sum_lt rows
  obtain ⟨distinct, inRange⟩ := collect_defs_layout (verifier_definition_nodes_fit run fits) hcol
  have dsNeUndef : ds ≠ .Undef := by
    rcases defShape with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> intro h <;> cases h
  obtain ⟨row, blkRow, atRow, origin⟩ :=
    Dce.production_definition_origin distinct inRange defSites dsAt dsNeUndef
  have hrowLt := (List.getElem?_eq_some_iff.mp atRow).1
  have rowNeB : row ≠ b.val := by
    rcases origin with ⟨idx, _, hds⟩ | ⟨idx, op, _, _, hds⟩
    · rcases defShape with ⟨blk, p, rfl, hdef⟩ | ⟨blk, i, rfl, _⟩
      · have hblk := (opt.cfg.DefSite.Param.inj hds).1
        have hval : blk.val = row := by
          rw [hblk]
          change (UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))).val = row
          rw [UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · cases hds
    · rcases defShape with ⟨blk, p, rfl, _⟩ | ⟨blk, i, rfl, hdef⟩
      · cases hds
      · have hblk := (opt.cfg.DefSite.Instr.inj hds).1
        have hval : blk.val = row := by
          rw [hblk]
          change (UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))).val = row
          rw [UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_eq_of_lt (by omega)
        omega
  have spec := build_segments_sound fits run
  obtain ⟨l, dl, sl⟩ := site_loc siteX
  have hblkRow : f.blocks.val[row]'hrowLt = blkRow :=
    Option.some.inj ((List.getElem?_eq_getElem hrowLt).symm.trans atRow)
  rcases origin with ⟨idx, hparam, _⟩ | ⟨idx, op, hinstr, hdest, _⟩
  · have dloc : DefinedAt f x.val (.param row) :=
      ⟨hrowLt, x, hblkRow ▸ List.mem_of_getElem? hparam, rfl⟩
    cases definedAt_unique distinct dl dloc
    have hnode := (site_param_vals spec sl hrowLt).1
    intro heq
    exact rowNeB (blockBase_inj hrowLt hb (hnode.symm.trans heq))
  · have dloc : DefinedAt f x.val (.instr row idx) :=
      ⟨hrowLt, (List.getElem?_eq_some_iff.mp (hblkRow ▸ hinstr)).1, x, by
        have h1 := Option.some.inj ((List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp (hblkRow ▸ hinstr)).1).symm.trans (hblkRow ▸ hinstr))
        rw [h1]; exact hdest, rfl⟩
    cases definedAt_unique distinct dl dloc
    intro heq
    obtain ⟨hrow', hidx', hnode, _⟩ := site_instr_vals spec rows sl
    have hxLe : segOffset (f.blocks.val[row]'hrowLt).instrs.val idx +
        segEdgeCount (f.blocks.val[row]'hrowLt).instrs.val[idx] ≤
        segOffset (f.blocks.val[row]'hrowLt).instrs.val (f.blocks.val[row]'hrowLt).instrs.val.length := by
      have hsucc : segOffset (f.blocks.val[row]'hrowLt).instrs.val (idx + 1) =
          segOffset (f.blocks.val[row]'hrowLt).instrs.val idx +
            segEdgeCount (f.blocks.val[row]'hrowLt).instrs.val[idx] := by
        unfold segOffset
        rw [List.take_succ_eq_append_getElem hidx', List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
      rw [← hsucc]
      exact segOffset_mono (Nat.succ_le_of_lt hidx')
    exact rowNeB (block_of_node hrowLt hb hxLe (Nat.zero_le _) (by
      have : blockBase f row + (segOffset (f.blocks.val[row]'hrowLt).instrs.val idx +
          segEdgeCount (f.blocks.val[row]'hrowLt).instrs.val[idx]) = blockBase f b.val := by
        omega
      simpa using this))

/-- Every entry of `s.subst1` preserves `Precedes` in the verifier segment graph. -/
private theorem trivial_phi_precedes {f : ssa.SsaFunction} (h : VerifiedFacts f)
    (rows : RowsFit f.blocks.val)
    {g : opt.cfg.Cfg} {defs_cfg : alloc.vec.Vec opt.cfg.DefSite}
    {edges : IncomingEdges} {preds : alloc.vec.Vec U32}
    (built : opt.cfg.build f = ok g)
    (defSites : opt.cfg.def_sites f = ok defs_cfg)
    (inE : opt.rewrite.in_edges f = ok edges)
    (predC : opt.rewrite.pred_counts f = ok preds)
    {G : ssa.verify.SegGraph} {defs : ssa.verify.Defs}
    (run : ssa.verify.build_segments f = ok G)
    (hcol : ssa.verify.collect_defs f G = ok (some defs))
    {pv x : ssa.ValId} (entry : TrivialPhiEntry f g defs_cfg edges preds pv x)
    {node : Std.U32} {pos : Std.I64} (hpv : Precedes f G defs pv node pos) :
    Precedes f G defs x node pos := by
  rcases entry with rfl | ⟨b, k, blkB, es, pCount, ds, defB, bGe1, atB, pvAt, reachB, atEs,
    _, atPreds, predEq, allE, someE, _, _, _, dsAt, defShape, defNe, _⟩
  · exact hpv
  have hb := (List.getElem?_eq_some_iff.mp atB).1
  have b0 : b.val ≠ 0 := by omega
  have blocksFit : f.blocks.val.length < 2 ^ 32 := h.blocks
  have noExit := no_side_exit_of_pred_eq_edges inE predC blocksFit atEs atPreds predEq
  have inSpec := in_edges_spec inE blocksFit
  have specG := build_segments_sound (so_instr_sum_lt rows) run
  have uses := facts_at h run hcol
  -- 1. From `someE`, `x` is used in some terminator, hence has a valid definition site in `defs`.
  obtain ⟨eX, eXMem, eXRun⟩ := someE
  obtain ⟨hpX, xUsed⟩ := edge_arg_mem_term_uses eXRun
  have hpXBound : eX.1.val < 2 ^ UScalarTy.Usize.numBits := by
    have := f.blocks.property; scalar_tac
  let pXU : Usize := UScalar.ofNatCore eX.1.val hpXBound
  have hpXU : pXU.val = eX.1.val := UScalar.ofNatCore_val_eq hpXBound
  obtain ⟨tusesX, nodeX, htuX, _, hpreX⟩ := (uses pXU (hpXU ▸ hpX)).1
  have xPre := hpreX x (by
    rw [verify_term_uses_eq htuX]
    simpa [hpXU] using xUsed)
  obtain ⟨hxn, hxp, siteX, _, _⟩ := xPre
  -- 2. `pv` is defined at `blockBase f b.val`, and `x` is NOT defined at `blockBase f b.val`.
  have hblkB : f.blocks.val[b.val]'hb = blkB :=
    Option.some.inj ((List.getElem?_eq_getElem hb).symm.trans atB)
  obtain ⟨hvn, vNode⟩ := param_node rows run hcol hb (hblkB ▸ pvAt) hpv
  have xNodeNe : (defs.node.val[x.val]'hxn).val ≠ blockBase f b.val :=
    trivial_phi_x_node_ne rows blocksFit defSites run hcol hb dsAt defShape defNe siteX
  -- 3. Strong induction on walk length: every `SegmentWalk G (blockBase f b.val) path` contains `x`'s def node.
  have xDomB : ∀ n path, path.length ≤ n → SegmentWalk G (blockBase f b.val) path →
      (defs.node.val[x.val]'hxn).val ∈ path := by
    intro n
    induction n with
    | zero =>
      intro path hlen hw
      generalize hdest : blockBase f b.val = target at hw
      cases hw <;> simp at hlen
    | succ n ih =>
      intro path hlen hw
      generalize hdest : blockBase f b.val = target at hw
      cases hw with
      | entry => exact absurd hdest (blockBase_ne_zero hb b0)
      | @next src rest _ hrest he =>
        rw [← hdest] at he
        obtain ⟨b', hb', ⟨s, hs, hsrc, hd⟩ | ⟨ki, hki, t, het, ht, _, hd⟩ | ⟨t, htm, ht, hsrc, hd⟩⟩ :=
          segment_edge_cases run rows he
        · exact absurd (hd.trans (by rw [hsrc])).symm (mid_ne_blockBase hb' hs hb)
        · exfalso
          have htb : t.val = b.val := blockBase_inj ht hb hd.symm
          apply noExit (f.blocks.val[b']'hb') (List.getElem_mem hb')
          refine List.mem_filterMap.mpr ⟨_, List.getElem_mem hki, ?_⟩
          have : MergeBlocksPreds.sideExit ((f.blocks.val[b']'hb').instrs.val[ki]'hki) =
              BeamcProofs.Ssa.edgeOf ((f.blocks.val[b']'hb').instrs.val[ki]'hki) := by
            cases (f.blocks.val[b']'hb').instrs.val[ki]'hki <;> rfl
          rw [this, het]; simp [htb]
        · have htb : t.val = b.val := blockBase_inj ht hb hd.symm
          obtain ⟨arms, harmsRun, harmsMem⟩ := inSpec.2.2 b' hb'
          obtain ⟨arm, args, harmIn⟩ := termTarget_listed harmsRun htm
          have listed := (listed_reference_arm_all harmsRun).mpr ⟨args, harmIn⟩
          have htIn : t.val < edges.val.length := by rw [inSpec.1, htb]; exact hb
          have eIn : (UScalar.ofNatCore b' (by rw [UScalarTy.U32_numBits_eq]; omega), arm) ∈ es.val := by
            have h1 := harmsMem (arm, t) listed htIn
            have hesEq : edges.val[t.val]'htIn = es :=
              Option.some.inj ((List.getElem?_eq_getElem htIn).symm.trans (by rwa [htb]))
            rwa [hesEq] at h1
          obtain ⟨a, haRun, haCase⟩ := allE _ eIn
          obtain ⟨hpA, aUsed⟩ := edge_arg_mem_term_uses haRun
          have hb'Eq : (UScalar.ofNatCore b' (by rw [UScalarTy.U32_numBits_eq]; omega) : U32).val = b' :=
            UScalar.ofNatCore_val_eq _
          have hb'Bound : b' < 2 ^ UScalarTy.Usize.numBits := by
            have := f.blocks.property; scalar_tac
          let b'U : Usize := UScalar.ofNatCore b' hb'Bound
          have hb'U : b'U.val = b' := UScalar.ofNatCore_val_eq hb'Bound
          obtain ⟨tusesB', nodeB', htuB', hnodeB', hpreB'⟩ := (uses b'U (hb'U ▸ hb')).1
          have nodeB'Val : nodeB'.val = src := by
            rw [hsrc]
            have h1 := specG.term_node_val b'U (hb'U ▸ hb') nodeB' hnodeB'
            simpa [hb'U, termSeg] using h1
          have aPre := hpreB' a (by
            rw [verify_term_uses_eq htuB']
            simpa [hb'U, hb'Eq] using aUsed)
          rcases haCase with rfl | rfl
          · obtain ⟨_, _, _, walksPv, _⟩ := aPre
            have pvInRest : blockBase f b.val ∈ rest := by
              rw [← vNode]
              exact walksPv rest (nodeB'Val ▸ hrest)
            obtain ⟨r, hsuf, hrWalk⟩ := walk_suffix hrest pvInRest
            have hrLen : r.length ≤ n := by
              have hle := hsuf.length_le
              simp only [List.length_cons] at hlen
              omega
            exact List.mem_cons_of_mem _ (hsuf.subset (ih r hrLen hrWalk))
          · obtain ⟨_, _, _, walksX, _⟩ := aPre
            exact List.mem_cons_of_mem _ (walksX rest (nodeB'Val ▸ hrest))
  have domX : PathDom G (defs.node.val[x.val]'hxn).val (blockBase f b.val) :=
    fun path hw => xDomB path.length path (Nat.le_refl _) hw
  -- 4. Reachability of `blockBase f b.val` from `opt.cfg.Cfg.reachable g b = ok true`.
  have reachG : Reachable G (blockBase f b.val) := by
    have ⟨succsRun, rpoRun, _⟩ := Gvn.production_cfg_arrays built
    have rpoLen := (Gvn.production_block_rpo_length rpoRun succsRun).trans_eq
      (Gvn.production_block_successors succsRun).1
    have bU32Fit : b.val < 2 ^ UScalarTy.U32.numBits := by rw [UScalarTy.U32_numBits_eq]; omega
    let bU32 : U32 := UScalar.ofNatCore b.val bU32Fit
    have hbCast : UScalar.cast .Usize bU32 = b := by
      apply UScalar.eq_of_val_eq
      rw [cast_usize, UScalar.ofNatCore_val_eq]
    have bInRpo : bU32 ∈ g.rpo.val :=
      (Gvn.production_rpo_reachable built (by omega) bU32).mp (hbCast ▸ reachB)
    have hreach := rpo_reachable rpoRun run rows blocksFit bU32 bInRpo
    simpa [bU32, UScalar.ofNatCore_val_eq] using hreach
  -- 5. Combine `domX` with `hpv`.
  obtain ⟨_, _, _, walksPv, _⟩ := hpv
  have domB : PathDom G (blockBase f b.val) node.val := fun path hw => vNode ▸ walksPv path hw
  refine ⟨hxn, hxp, siteX, fun path hw => ?_, fun heq => ?_⟩
  · exact (domX.trans domB) path hw
  · exfalso
    have domBX : PathDom G (blockBase f b.val) (defs.node.val[x.val]'hxn).val := by
      rw [heq]; exact domB
    exact PathDom.antisymm xNodeNe domX domBX reachG

/-- One iteration of `eliminate_trivial_phis` preserves `VerifiedFacts` and `RowsFit`. -/
theorem Step.preserves_facts {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize}
    (s : Step f fx fi out) (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    VerifiedFacts out ∧ RowsFit out.blocks.val := by
  have tbl := s.table_sound
  obtain ⟨resolving, frameMid, _, _⟩ := RewriteSubst.apply_subst_rows s.applied
  obtain ⟨_, rewritten⟩ := production_apply_substitution s.applied
  have htypes : ∀ (v w : ssa.ValId), s.resolved.val[v.val]? = some w →
      f.val_types.val[w.val]? = f.val_types.val[v.val]? := by
    let T : Nat → Nat → Prop := fun a c => a < 2 ^ UScalarTy.U32.numBits →
      c < 2 ^ UScalarTy.U32.numBits ∧ f.val_types.val[c]? = f.val_types.val[a]?
    have input : ∀ row (rep : ssa.ValId), s.subst1.slice.val[row]? = some rep → T row rep.val := by
      intro row rep hrow hlt
      let vR : ssa.ValId := UScalar.ofNatCore row hlt
      have hvR : vR.val = row := UScalar.ofNatCore_val_eq hlt
      have hrow' : s.subst1.val[vR.val]? = some rep := by rw [hvR]; exact hrow
      rcases tbl.2 vR rep hrow' with hEq | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tySame, _, _, _, _⟩
      · subst hEq; exact ⟨by rw [UScalarTy.U32_numBits_eq]; exact vR.hBounds, rfl⟩
      · exact ⟨by rw [UScalarTy.U32_numBits_eq]; exact rep.hBounds, by simpa [hvR] using tySame⟩
    have resT := Gvn.production_resolve_subst_relation T
      (fun a hlt => ⟨hlt, rfl⟩)
      (fun hab hbc hlt => ⟨(hbc (hab hlt).1).1, (hbc (hab hlt).1).2.trans (hab hlt).2⟩)
      input resolving
    intro v w hw
    exact (resT v.val w hw (by rw [UScalarTy.U32_numBits_eq]; exact v.hBounds)).2
  have hdom : ∀ G defs, ssa.verify.build_segments f = ok G →
      ssa.verify.collect_defs f G = ok (some defs) →
      ∀ (v w : ssa.ValId) node pos, s.resolved.val[v.val]? = some w →
        Precedes f G defs v node pos → Precedes f G defs w node pos := by
    intro G defs runG hcol
    let R : Nat → Nat → Prop := fun a c => ∀ node pos,
      PrecedesIdx f G defs a node pos → PrecedesIdx f G defs c node pos
    have input : ∀ row (rep : ssa.ValId), s.subst1.slice.val[row]? = some rep → R row rep.val := by
      intro row rep hrow node pos hpa
      have hlt := precedesIdx_lt hpa
      let vR : ssa.ValId := UScalar.ofNatCore row (by rw [UScalarTy.U32_numBits_eq]; exact hlt)
      have hvR : vR.val = row := UScalar.ofNatCore_val_eq _
      have hrow' : s.subst1.val[vR.val]? = some rep := by rw [hvR]; exact hrow
      have hv : Precedes f G defs vR node pos := by rw [precedes_eq_at, hvR]; exact hpa
      exact trivial_phi_precedes h rows s.built s.defSites s.inEdges s.predCounts runG hcol
        (tbl.2 vR rep hrow') hv
    have resR := Gvn.production_resolve_subst_relation R
      (fun _ _ _ hp => hp) (fun hab hbc node pos hp => hbc node pos (hab node pos hp))
      input resolving
    intro v w node pos hw hv
    exact resR v.val w hw node pos hv
  obtain ⟨hMid, rowsMid⟩ := subst_preserves h rows (by rw [frameMid]) rewritten htypes hdom
  exact ⟨dce_preserves hMid rowsMid s.dced, dce_rows_of_run hMid rowsMid s.dced⟩

theorem Steps.preserves_facts {f out : ssa.SsaFunction} {fx : opt.facts.Facts} {fi : Usize}
    (steps : Steps fx fi f out) (h : VerifiedFacts f) (rows : RowsFit f.blocks.val) :
    VerifiedFacts out ∧ RowsFit out.blocks.val := by
  induction steps with
  | refl _ => exact ⟨h, rows⟩
  | step first _ ih =>
    obtain ⟨hMid, rowsMid⟩ := first.preserves_facts h rows
    exact ih hMid rowsMid

/-! ### 6. Semantic refinement (`ReferenceValueAlias` → `ForwardStage` + `DceStage`) -/

private theorem condBr_step_edge {World : Type} {runtime : Runtime World} {program : Program}
    {s t : State World} {trace : Trace} {cond : Operand} {yes no : Edge}
    (loaded : (program.blocks s.currentModule)[s.frame.point.pc]? =
      some (.control (.condBr cond yes no)))
    (stepped : FullSsa.step runtime program s = .next trace t) :
    ∃ e ∈ [yes, no], e.target = t.frame.point.pc ∧
      ∃ values, InstDceFull.readArguments s.frame.regs e.arguments = some values ∧
        t.frame.regs = InstDceFull.writeArguments s.frame.regs values := by
  unfold FullSsa.step at stepped
  rw [loaded] at stepped
  simp only [exec, execTerm] at stepped
  cases found : cond.read s.frame.regs with
  | none => rw [found] at stepped; cases stepped
  | some value =>
    rw [found] at stepped
    cases value <;> try cases stepped
    case bool choose =>
      simp only at stepped
      have chosen (e : Edge) (member : e ∈ [yes, no]) (taken : execEdge runtime s e = .next trace t) :
          ∃ e' ∈ [yes, no], e'.target = t.frame.point.pc ∧
            ∃ values, InstDceFull.readArguments s.frame.regs e'.arguments = some values ∧
              t.frame.regs = InstDceFull.writeArguments s.frame.regs values := by
        simp only [execEdge] at taken
        generalize reads : (List.mapM (m := Option) _ e.arguments : Option (List (Nat × FullVal))) = got
          at taken
        cases got with
        | none => cases taken
        | some values =>
          have landed : e.target = t.frame.point.pc ∧
              t.frame.regs = InstDceFull.writeArguments s.frame.regs values := by
            simp only [FullMachine.jump] at taken
            split at taken <;> (injection taken with _ landed; subst landed; exact ⟨rfl, rfl⟩)
          exact ⟨e, member, landed.1, values, by rw [← reads]; rfl, landed.2⟩
      cases choose
      · exact chosen no (by simp) stepped
      · exact chosen yes (by simp) stepped

private theorem edge_arg_decode_jump {f : ssa.SsaFunction} {p : U32} {k : Usize} {a : ssa.ValId}
    {blk : ssa.SsaBlock} {t : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (atP : f.blocks.val[p.val]? = some blk) (hterm : blk.term = .Jump t args)
    (run : opt.rewrite.edge_arg f p opt.ir.ARM_JUMP k = ok (some a)) :
    args.val[k.val]? = some a := by
  unfold opt.rewrite.edge_arg at run
  simp only [lift, bind_ok] at run
  obtain ⟨sb, readSb, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hp, sbEq⟩ := vidx_ok _ _ _ readSb
  have pVal : (UScalar.cast .Usize p).val = p.val := cast_usize p
  have hp' : p.val < f.blocks.val.length := by simpa [pVal] using hp
  have sbBlk : sb = blk := by
    have h1 := List.getElem?_eq_getElem hp'
    rw [atP] at h1
    have sb' : sb = f.blocks.val[p.val]'hp' := by simpa [pVal] using sbEq
    exact sb'.trans (Option.some.inj h1.symm)
  subst sbBlk
  simp only [hterm, opt.ir.arm_args, ↓reduceIte, bind_ok] at run
  split at run
  swap; · cases Result.ok_injective run
  obtain ⟨vi, readVi, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Option.some.inj (Result.ok_injective run)
  obtain ⟨hk, viEq⟩ := vidx_ok _ _ _ readVi
  exact List.getElem?_eq_some_iff.mpr ⟨hk, viEq.symm⟩

private theorem edge_arg_decode_then {f : ssa.SsaFunction} {p : U32} {k : Usize} {a : ssa.ValId}
    {blk : ssa.SsaBlock} {c : ssa.ValId} {y n : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (atP : f.blocks.val[p.val]? = some blk) (hterm : blk.term = .Branch c y ys n ns)
    (run : opt.rewrite.edge_arg f p opt.ir.ARM_THEN k = ok (some a)) :
    ys.val[k.val]? = some a := by
  unfold opt.rewrite.edge_arg at run
  simp only [lift, bind_ok] at run
  obtain ⟨sb, readSb, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hp, sbEq⟩ := vidx_ok _ _ _ readSb
  have pVal : (UScalar.cast .Usize p).val = p.val := cast_usize p
  have hp' : p.val < f.blocks.val.length := by simpa [pVal] using hp
  have sbBlk : sb = blk := by
    have h1 := List.getElem?_eq_getElem hp'
    rw [atP] at h1
    have sb' : sb = f.blocks.val[p.val]'hp' := by simpa [pVal] using sbEq
    exact sb'.trans (Option.some.inj h1.symm)
  subst sbBlk
  simp only [hterm, opt.ir.arm_args, ↓reduceIte, bind_ok] at run
  split at run
  swap; · cases Result.ok_injective run
  obtain ⟨vi, readVi, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Option.some.inj (Result.ok_injective run)
  obtain ⟨hk, viEq⟩ := vidx_ok _ _ _ readVi
  exact List.getElem?_eq_some_iff.mpr ⟨hk, viEq.symm⟩

private theorem edge_arg_decode_else {f : ssa.SsaFunction} {p : U32} {k : Usize} {a : ssa.ValId}
    {blk : ssa.SsaBlock} {c : ssa.ValId} {y n : ssa.BlockId} {ys ns : alloc.vec.Vec ssa.ValId}
    (atP : f.blocks.val[p.val]? = some blk) (hterm : blk.term = .Branch c y ys n ns)
    (run : opt.rewrite.edge_arg f p opt.ir.ARM_ELSE k = ok (some a)) :
    ns.val[k.val]? = some a := by
  unfold opt.rewrite.edge_arg at run
  simp only [lift, bind_ok] at run
  obtain ⟨sb, readSb, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨hp, sbEq⟩ := vidx_ok _ _ _ readSb
  have pVal : (UScalar.cast .Usize p).val = p.val := cast_usize p
  have hp' : p.val < f.blocks.val.length := by simpa [pVal] using hp
  have sbBlk : sb = blk := by
    have h1 := List.getElem?_eq_getElem hp'
    rw [atP] at h1
    have sb' : sb = f.blocks.val[p.val]'hp' := by simpa [pVal] using sbEq
    exact sb'.trans (Option.some.inj h1.symm)
  subst sbBlk
  have hne : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by
    unfold opt.ir.ARM_ELSE opt.ir.ARM_THEN; decide
  simp only [hterm, opt.ir.arm_args, hne, ↓reduceIte, bind_ok] at run
  split at run
  swap; · cases Result.ok_injective run
  obtain ⟨vi, readVi, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Option.some.inj (Result.ok_injective run)
  obtain ⟨hk, viEq⟩ := vidx_ok _ _ _ readVi
  exact List.getElem?_eq_some_iff.mpr ⟨hk, viEq.symm⟩

/-- Every `TrivialPhiEntry` in a lowered, verified function is a `ReferenceValueAlias`. -/
theorem trivial_phi_value_alias {World : Type} {program : Program} {f : ssa.SsaFunction} {base : Nat}
    (code : ReferenceFunctionCode program f base)
    (accepted : VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    {g : opt.cfg.Cfg} {defs_cfg : alloc.vec.Vec opt.cfg.DefSite}
    {edges : IncomingEdges} {preds : alloc.vec.Vec U32}
    (defSites : opt.cfg.def_sites f = ok defs_cfg)
    (inE : opt.rewrite.in_edges f = ok edges)
    (predC : opt.rewrite.pred_counts f = ok preds)
    {pv x : ssa.ValId} (entryT : TrivialPhiEntry f g defs_cfg edges preds pv x)
    (runtime : Runtime World) :
    ReferenceValueAlias code runtime pv x := by
  rcases entryT with rfl | ⟨b, k, blkB, es, pCount, ds, defB, bGe1, atB, pvAt, _, atEs,
    _, atPreds, predEq, allE, someE, _, _, _, dsAt, defShape, defNe, _⟩
  · exact ReferenceValueAlias.refl x
  have hb := (List.getElem?_eq_some_iff.mp atB).1
  have b0 : b.val ≠ 0 := by omega
  have blocksFit : f.blocks.val.length < 2 ^ 32 := accepted.blocks
  have noExit := no_side_exit_of_pred_eq_edges inE predC blocksFit atEs atPreds predEq
  have inSpec := in_edges_spec inE blocksFit
  have noSw := ForwardAlias.lowered_no_switch code
  let entry := code.entry.params.val
  have unique := verified_unique_destinations accepted fits
  have pSite : ReferenceWriteSite f base pv (blockPc f base b.val) :=
    ⟨b.val, 0, blkB, blkB.params.val, atB, rfl, List.mem_of_getElem? pvAt, rfl⟩
  have entryAfterBase : blockPc f base b.val ≠ base := by
    have := CoreToFullSsa.blockPc_pos (f := f) (base := base) (Nat.pos_of_ne_zero b0) (by omega)
    omega
  -- `x` is defined in block `defB ≠ b`, so `x ∉ blkB.params.val` and `writer ≠ blockPc f base b.val`.
  have hdefs_inRange : ∀ v ∈ f.blocks.val.flatMap verifierBlockDefinitions,
      v.val < f.val_types.val.length := by
    obtain ⟨G0, defs0, run0, hcol0, _, _⟩ := accepted.dom
    exact (collect_defs_layout (verifier_definition_nodes_fit run0 fits) hcol0).2
  have dsNeUndef : ds ≠ .Undef := by
    rcases defShape with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> intro h <;> cases h
  obtain ⟨rowX, blkX, atRowX, originX⟩ :=
    Dce.production_definition_origin unique hdefs_inRange defSites dsAt dsNeUndef
  have rowXNeB : rowX ≠ b.val := by
    have hrowLt := (List.getElem?_eq_some_iff.mp atRowX).1
    rcases originX with ⟨_, _, hds⟩ | ⟨_, _, _, _, hds⟩
    · rcases defShape with ⟨blk, p, rfl, hdef⟩ | ⟨blk, i, rfl, _⟩
      · have hblk := (opt.cfg.DefSite.Param.inj hds).1
        have hval : blk.val = rowX := by
          rw [hblk]
          change (UScalar.ofNatCore (rowX % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))).val = rowX
          rw [UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · cases hds
    · rcases defShape with ⟨blk, p, rfl, _⟩ | ⟨blk, i, rfl, hdef⟩
      · cases hds
      · have hblk := (opt.cfg.DefSite.Instr.inj hds).1
        have hval : blk.val = rowX := by
          rw [hblk]
          change (UScalar.ofNatCore (rowX % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))).val = rowX
          rw [UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_eq_of_lt (by omega)
        omega
  have xSiteAndPc : ∃ writer, ReferenceWriteSite f base x writer ∧ writer ≠ blockPc f base b.val := by
    have hrowLt := (List.getElem?_eq_some_iff.mp atRowX).1
    rcases originX with ⟨idx, hparam, _⟩ | ⟨idx, op, hinstr, hdest, _⟩
    · refine ⟨blockPc f base rowX,
        ⟨rowX, 0, blkX, blkX.params.val, atRowX, rfl, List.mem_of_getElem? hparam, rfl⟩, ?_⟩
      intro heq
      rcases Nat.lt_trichotomy rowX b.val with hlt | hsame | hgt
      · have := MergeBlocksEntry.blockPc_gap f base hlt (Nat.le_of_lt hb) hrowLt; omega
      · exact rowXNeB hsame
      · have := MergeBlocksEntry.blockPc_gap f base hgt (Nat.le_of_lt hrowLt) hb; omega
    · refine ⟨blockPc f base rowX + (idx + 1),
        ReferenceWriteSite.instruction (base := base) atRowX hinstr hdest, ?_⟩
      intro heq
      have hidxLt := (List.getElem?_eq_some_iff.mp hinstr).1
      have hblkX : f.blocks.val[rowX]'hrowLt = blkX :=
        Option.some.inj ((List.getElem?_eq_getElem hrowLt).symm.trans atRowX)
      rcases Nat.lt_trichotomy rowX b.val with hlt | hsame | hgt
      · have gap := MergeBlocksEntry.blockPc_gap f base hlt (Nat.le_of_lt hb) hrowLt
        rw [hblkX] at gap; omega
      · exact rowXNeB hsame
      · have gap := MergeBlocksEntry.blockPc_gap f base hgt (Nat.le_of_lt hrowLt) hb; omega
  obtain ⟨writer, xSite, writerNeB⟩ := xSiteAndPc
  have xNotParam : x ∉ blkB.params.val := by
    intro hmem
    have xAtB : ReferenceWriteSite f base x (blockPc f base b.val) :=
      ⟨b.val, 0, blkB, blkB.params.val, atB, rfl, hmem, rfl⟩
    exact writerNeB (xSite.unique unique xAtB)
  -- Helper: any CFG edge into `blockPc f base b.val` leaves a terminator of some block `a`
  -- whose lowered `condBr` has an edge targeting `blockPc f base b.val`, and every such edge
  -- passes `argVal ∈ {pv, x}` at index `k`.
  have incoming_arm_info : ∀ {pc : Nat} {writes : List Nat},
      code.cfg.contains pc → code.cfg.edge pc (blockPc f base b.val) writes →
      ∃ (a : Nat) (blkA : ssa.SsaBlock) (cond : Operand) (yes no : Edge),
        f.blocks.val[a]? = some blkA ∧
        pc = blockPc f base a + blkA.instrs.val.length ∧
        (program.blocks f.mod_atom.val)[pc]? = some (.control (.condBr cond yes no)) ∧
        CoreToFullSsa.term f base entry code.resolve blkA.term code.link =
          some (.condBr cond yes no) ∧
        (∃ e ∈ [yes, no], e.target = blockPc f base b.val) ∧
        (∀ e ∈ [yes, no], e.target = blockPc f base b.val →
          ∃ (args : alloc.vec.Vec ssa.ValId) (argVal : ssa.ValId),
            e.arguments = (blkB.params.val.zip args.val).map
              (fun (dst, arg) => (slot entry dst, operand entry arg)) ∧
            blkB.params.val.length = args.val.length ∧
            args.val[k.val]? = some argVal ∧
            (argVal = pv ∨ argVal = x)) := by
    intro pc writes inside edge
    obtain ⟨a, blkA, atA, src⟩ := MergeBlocksEntry.cfg_entry_edge code inside edge hb
    rcases src with ⟨pcAt, armMem, actual, loaded, lowered⟩ | ⟨_, ins, insAt, _, exit⟩
    swap
    · exfalso
      exact noExit blkA (List.mem_of_getElem? atA)
        (List.mem_filterMap.mpr ⟨ins, List.mem_of_getElem? insAt, exit⟩)
    have ha := (List.getElem?_eq_some_iff.mp atA).1
    have hblkA : f.blocks.val[a]'ha = blkA :=
      Option.some.inj ((List.getElem?_eq_getElem ha).symm.trans atA)
    have edgeShape : ∀ {dst : ssa.BlockId} {values : alloc.vec.Vec ssa.ValId} {e : Edge},
        CoreToFullSsa.edge f base entry dst values.val = some e →
        dst.val < f.blocks.val.length ∧ e.target = blockPc f base dst.val ∧
          (dst.val = b.val → e.arguments = (blkB.params.val.zip values.val).map
            (fun (dst, arg) => (slot entry dst, operand entry arg)) ∧
            blkB.params.val.length = values.val.length) := by
      intro dst values e built
      simp only [CoreToFullSsa.edge, Option.bind_eq_bind, Option.bind_eq_some_iff] at built
      obtain ⟨blk, found, built⟩ := built
      split at built
      · rename_i lengths
        simp only [Option.pure_def, Option.some.injEq] at built
        subst built
        refine ⟨(List.getElem?_eq_some_iff.mp found).1, rfl, fun named => ?_⟩
        rw [named] at found
        cases Option.some.inj (found.symm.trans atB)
        exact ⟨rfl, lengths⟩
      · cases built
    have bPcInj : ∀ {y : Nat}, y < f.blocks.val.length →
        blockPc f base y = blockPc f base b.val → y = b.val := by
      intro y hy same
      rcases Nat.lt_trichotomy y b.val with hlt | heq | hgt
      · have := MergeBlocksEntry.blockPc_gap f base hlt (Nat.le_of_lt hb) hy; omega
      · exact heq
      · have := MergeBlocksEntry.blockPc_gap f base hgt (Nat.le_of_lt hy) hb; omega
    obtain ⟨arms, harmsRun, harmsMem⟩ := inSpec.2.2 a ha
    cases hterm : blkA.term with
    | Jump target args =>
      rw [hterm] at lowered armMem
      simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at lowered
      obtain ⟨d, dBuilt, rfl⟩ := lowered
      obtain ⟨_, dLand, _⟩ := edgeShape dBuilt
      have tEqB0 : target.val = b.val := by
        rw [MergeBlocksPreds.armTargets_jump] at armMem
        exact (List.mem_singleton.mp armMem).symm
      refine ⟨a, blkA, _, d, d, atA, pcAt, loaded,
        by rw [hterm]; unfold CoreToFullSsa.term; simp only [Option.bind_eq_bind]; rw [dBuilt]; rfl,
        ⟨d, by simp, by rw [dLand, tEqB0]⟩, ?_⟩
      intro e he hland
      have hde : e = d := by simp at he; exact he
      subst hde
      obtain ⟨tLt, tLand, tBound⟩ := edgeShape dBuilt
      have tEqB : target.val = b.val := bPcInj tLt (tLand.symm.trans hland)
      obtain ⟨hargs, hlen⟩ := tBound tEqB
      have eIn : (UScalar.ofNatCore a (by rw [UScalarTy.U32_numBits_eq]; omega), opt.ir.ARM_JUMP) ∈ es.val := by
        rw [hblkA, hterm] at harmsRun
        simp only [opt.ir.term_arms] at harmsRun
        have hmemA : (opt.ir.ARM_JUMP, target) ∈ arms.val := by
          rw [BeamcProofs.Ssa.push_ok _ _ _ harmsRun]; simp
        have htIn : target.val < edges.val.length := by rw [inSpec.1, tEqB]; exact hb
        have h1 := harmsMem _ hmemA htIn
        have hesEq : edges.val[target.val]'htIn = es :=
          Option.some.inj ((List.getElem?_eq_getElem htIn).symm.trans (by rwa [tEqB]))
        rwa [hesEq] at h1
      obtain ⟨argVal, hargRun, hargCase⟩ := allE _ eIn
      have atP : f.blocks.val[(UScalar.ofNatCore a (by rw [UScalarTy.U32_numBits_eq]; omega) : U32).val]? = some blkA := by
        simpa [UScalar.ofNatCore_val_eq] using atA
      exact ⟨args, argVal, hargs, hlen, edge_arg_decode_jump atP hterm hargRun, hargCase⟩
    | Branch cond yes ys no ns =>
      rw [hterm] at lowered armMem
      simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at lowered
      obtain ⟨dy, dyBuilt, dn, dnBuilt, rfl⟩ := lowered
      obtain ⟨_, dyLand, _⟩ := edgeShape dyBuilt
      obtain ⟨_, dnLand, _⟩ := edgeShape dnBuilt
      have hasTarget : ∃ e ∈ [dy, dn], e.target = blockPc f base b.val := by
        rw [MergeBlocksPreds.armTargets_branch] at armMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at armMem
        rcases armMem with h1 | h1
        · exact ⟨dy, by simp, by rw [dyLand, h1]⟩
        · exact ⟨dn, by simp, by rw [dnLand, h1]⟩
      refine ⟨a, blkA, _, dy, dn, atA, pcAt, loaded,
        by rw [hterm]; unfold CoreToFullSsa.term; simp only [Option.bind_eq_bind]; rw [dyBuilt, dnBuilt]; rfl, hasTarget, ?_⟩
      intro e he hland
      rw [hblkA, hterm] at harmsRun
      simp only [opt.ir.term_arms] at harmsRun
      obtain ⟨midA, hpush1, hpush2⟩ := (bind_eq_ok _ _ _).mp harmsRun
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨tLt, tLand, tBound⟩ := edgeShape dyBuilt
        have tEqB : yes.val = b.val := bPcInj tLt (tLand.symm.trans hland)
        obtain ⟨hargs, hlen⟩ := tBound tEqB
        have hmemA : (opt.ir.ARM_THEN, yes) ∈ arms.val := by
          rw [BeamcProofs.Ssa.push_ok _ _ _ hpush2, BeamcProofs.Ssa.push_ok _ _ _ hpush1]; simp
        have htIn : yes.val < edges.val.length := by rw [inSpec.1, tEqB]; exact hb
        have eIn : (UScalar.ofNatCore a (by rw [UScalarTy.U32_numBits_eq]; omega), opt.ir.ARM_THEN) ∈ es.val := by
          have h1 := harmsMem _ hmemA htIn
          have hesEq : edges.val[yes.val]'htIn = es :=
            Option.some.inj ((List.getElem?_eq_getElem htIn).symm.trans (by rwa [tEqB]))
          rwa [hesEq] at h1
        obtain ⟨argVal, hargRun, hargCase⟩ := allE _ eIn
        have atP : f.blocks.val[(UScalar.ofNatCore a (by rw [UScalarTy.U32_numBits_eq]; omega) : U32).val]? = some blkA := by
          simpa [UScalar.ofNatCore_val_eq] using atA
        exact ⟨ys, argVal, hargs, hlen, edge_arg_decode_then atP hterm hargRun, hargCase⟩
      · obtain ⟨tLt, tLand, tBound⟩ := edgeShape dnBuilt
        have tEqB : no.val = b.val := bPcInj tLt (tLand.symm.trans hland)
        obtain ⟨hargs, hlen⟩ := tBound tEqB
        have hmemA : (opt.ir.ARM_ELSE, no) ∈ arms.val := by
          rw [BeamcProofs.Ssa.push_ok _ _ _ hpush2, BeamcProofs.Ssa.push_ok _ _ _ hpush1]; simp
        have htIn : no.val < edges.val.length := by rw [inSpec.1, tEqB]; exact hb
        have eIn : (UScalar.ofNatCore a (by rw [UScalarTy.U32_numBits_eq]; omega), opt.ir.ARM_ELSE) ∈ es.val := by
          have h1 := harmsMem _ hmemA htIn
          have hesEq : edges.val[no.val]'htIn = es :=
            Option.some.inj ((List.getElem?_eq_getElem htIn).symm.trans (by rwa [tEqB]))
          rwa [hesEq] at h1
        obtain ⟨argVal, hargRun, hargCase⟩ := allE _ eIn
        have atP : f.blocks.val[(UScalar.ofNatCore a (by rw [UScalarTy.U32_numBits_eq]; omega) : U32).val]? = some blkA := by
          simpa [UScalar.ofNatCore_val_eq] using atA
        exact ⟨ns, argVal, hargs, hlen, edge_arg_decode_else atP hterm hargRun, hargCase⟩
    | Switch v kind cs dflt dargs =>
      exact (noSw blkA (List.mem_of_getElem? atA) v kind cs dflt dargs hterm).elim
    | Return _ | TailCallDirect _ _ | Raise _ _ | Unreachable
    | TailCallApply _ _ _ | TailCallFun _ _ | TailCallBif _ _ _ =>
      exfalso
      rw [hterm] at armMem
      simp [armTargets, BeamcProofs.Ssa.termTargets] at armMem
  -- 2. Prove `repEarlier : DominatesFrom (CfgSuccessor code.cfg) base writer (blockPc f base b.val)`
  --    by finding the first hit of `blockPc f base b.val` on any path avoiding `writer`.
  have first_hit : ∀ {target}, PathAvoids (CfgSuccessor code.cfg) writer base target →
      PathAvoids (CfgSuccessor code.cfg) (blockPc f base b.val) base target ∨
      ∃ prev, PathAvoids (CfgSuccessor code.cfg) (blockPc f base b.val) base prev ∧
        PathAvoids (CfgSuccessor code.cfg) writer base prev ∧
        CfgSuccessor code.cfg prev (blockPc f base b.val) := by
    intro target path
    induction path with
    | refl => exact .inl .refl
    | @tail prev cur prefixP step ih =>
      rcases ih with avoidsB | hit
      · by_cases hcur : cur = blockPc f base b.val
        · subst hcur
          exact .inr ⟨prev, avoidsB, prefixP, step.1⟩
        · exact .inl (avoidsB.tail ⟨step.1, hcur⟩)
      · exact .inr hit
  have repEarlier : DominatesFrom (CfgSuccessor code.cfg) base writer (blockPc f base b.val) := by
    by_cases root : writer = base
    · exact .inl root
    refine .inr fun path => ?_
    rcases first_hit path with avoidsB | ⟨prev, avoidsB, avoidsW, ⟨writes, edge⟩⟩
    · rcases Relation.ReflTransGen.cases_tail avoidsB with same | ⟨_, _, lastStep⟩
      · exact entryAfterBase same
      · exact lastStep.2 rfl
    · have walkPrev : Relation.ReflTransGen (CfgSuccessor code.cfg) base prev := by
        clear avoidsW edge
        induction avoidsB with
        | refl => exact .refl
        | tail _ taken ih => exact ih.tail taken.1
      have inside := walk_inside code.closed walkPrev
      obtain ⟨a, blkA, cond, yes, no, atA, prevAt, _, lowered, ⟨e, eMem, eLand⟩, armInfo⟩ :=
        incoming_arm_info inside edge
      obtain ⟨args, argVal, eArgs, _, argAt, argCase⟩ := armInfo e eMem eLand
      have opMem : operand entry argVal ∈ controlOperands (.condBr cond yes no) := by
        have pair : (slot entry pv, operand entry argVal) ∈ e.arguments := by
          rw [eArgs]
          apply List.mem_map.mpr
          refine ⟨(pv, argVal), ?_, rfl⟩
          exact List.mem_iff_getElem?.mpr ⟨k.val, by rw [List.getElem?_zip_eq_some]; exact ⟨pvAt, argAt⟩⟩
        simp only [controlOperands, List.mem_cons]
        exact .inr (List.mem_flatMap.mpr ⟨e, eMem, List.mem_map.mpr ⟨_, pair, rfl⟩⟩)
      obtain ⟨wArg, siteArg, domArg⟩ := code.terminator_reads_scope accepted fits edgesFit atA lowered opMem
      rw [← prevAt] at domArg
      rcases argCase with rfl | rfl
      · have wEq : wArg = blockPc f base b.val := siteArg.unique unique pSite
        rw [wEq] at domArg
        rcases domArg with hbase | hno
        · exact entryAfterBase hbase
        · exact hno avoidsB
      · have wEq : wArg = writer := siteArg.unique unique xSite
        rw [wEq] at domArg
        rcases domArg with hbase | hno
        · exact root hbase
        · exact hno avoidsW
  -- 3. Direct structural induction on `ReferenceRun`:
  --    at `blockPc f base b.val` and at every point dominated by `blockPc f base b.val`,
  --    `regs (slot entry pv) = regs (slot entry x)`.
  have run_agrees : ∀ {process args callers current},
      ReferenceRun code.cfg runtime program process args callers current →
      (current.frame.point.pc = blockPc f base b.val →
        current.frame.regs (slot entry pv) = current.frame.regs (slot entry x)) ∧
      (DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base b.val) current.frame.point.pc →
        current.frame.regs (slot entry pv) = current.frame.regs (slot entry x)) := by
    intro process actuals callers current run
    induction run with
    | entry =>
      refine ⟨fun h => (entryAfterBase h.symm).elim, fun h => ?_⟩
      rcases h with hbase | hno
      · exact (entryAfterBase hbase).elim
      · exact (hno .refl).elim
    | @take previous next writes priorRun transfer edge ih =>
      have atEntry : next.frame.point.pc = blockPc f base b.val →
          next.frame.regs (slot entry pv) = next.frame.regs (slot entry x) := by
        intro arrives
        have inside := priorRun.functionRun.inFunction code.closed
        have local_ : previous.currentModule = f.mod_atom.val := priorRun.functionRun.inModule
        rw [arrives] at edge
        obtain ⟨a, blkA, cond, yes, no, atA, prevAt, loaded, lowered, _, armInfo⟩ :=
          incoming_arm_info inside edge
        have loadedHere : (program.blocks previous.currentModule)[previous.frame.point.pc]? =
            some (.control (.condBr cond yes no)) := by rw [local_]; exact loaded
        obtain ⟨trace, _, stepped⟩ := transfer.localStepAt loadedHere rfl
        have fullStep := (scopedStep_next.mp stepped).1
        obtain ⟨e, eMem, eLand, written, read, regs⟩ := condBr_step_edge loadedHere fullStep
        obtain ⟨args, argVal, eArgs, lengths, argAt, argCase⟩ := armInfo e eMem (eLand.trans arrives)
        rw [regs]
        have pairs : e.arguments = (blkB.params.val.map (slot entry)).zip (args.val.map (operand entry)) := by
          rw [eArgs, List.zip_map]; rfl
        rw [pairs] at read
        have paramsDistinct : blkB.params.val.Nodup := by
          have blockNodup := (List.nodup_flatMap.mp unique).1 blkB (List.mem_of_getElem? atB)
          exact (List.nodup_append.mp blockNodup).1
        have slotsDistinct : (blkB.params.val.map (slot entry)).Nodup :=
          paramsDistinct.map (CoreToFullSsa.slot_injective entry)
        have names := read_names read
        have zipNames : ((blkB.params.val.map (slot entry)).zip (args.val.map (operand entry))).map Prod.fst =
            blkB.params.val.map (slot entry) := by
          rw [List.map_fst_zip]; simp [lengths]
        obtain ⟨v, vRead, vAt⟩ := read_at (k := k.val) (dst := slot entry pv)
          (op := operand entry argVal) read (by
            rw [List.getElem?_zip_eq_some]; simp [pvAt, argAt])
        rw [write_at previous.frame.regs (by rw [names, zipNames]; exact slotsDistinct) vAt]
        have outside : slot entry x ∉ written.map Prod.fst := by
          rw [names, zipNames]
          intro member
          obtain ⟨y, yMember, ySlot⟩ := List.mem_map.mp member
          exact xNotParam (CoreToFullSsa.slot_injective entry ySlot ▸ yMember)
        rw [write_outside _ _ outside]
        rcases argCase with hEq | hEq
        · subst argVal
          have opMem : operand entry pv ∈ controlOperands (.condBr cond yes no) := by
            have pair : (slot entry pv, operand entry pv) ∈ e.arguments := by
              rw [eArgs]
              apply List.mem_map.mpr
              refine ⟨(pv, pv), ?_, rfl⟩
              exact List.mem_iff_getElem?.mpr ⟨k.val, by rw [List.getElem?_zip_eq_some]; exact ⟨pvAt, argAt⟩⟩
            simp only [controlOperands, List.mem_cons]
            exact .inr (List.mem_flatMap.mpr ⟨e, eMem, List.mem_map.mpr ⟨_, pair, rfl⟩⟩)
          obtain ⟨wPv, sitePv, domPv⟩ := code.terminator_reads_scope accepted fits edgesFit atA lowered opMem
          have wEq : wPv = blockPc f base b.val := sitePv.unique unique pSite
          rw [wEq] at domPv
          rw [← prevAt] at domPv
          exact vRead.symm.trans (ih.2 domPv)
        · subst argVal
          exact vRead.symm
      refine ⟨atEntry, fun domNext => ?_⟩
      by_cases hnext : next.frame.point.pc = blockPc f base b.val
      · exact atEntry hnext
      · have domPrev : DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base b.val) previous.frame.point.pc := by
          rcases domNext with hbase | hno
          · exact (entryAfterBase hbase).elim
          · exact .inr fun pAvoid => hno (pAvoid.tail ⟨⟨writes, edge⟩, hnext⟩)
        have inside := priorRun.functionRun.inFunction code.closed
        have noWritePv : slot entry pv ∉ writes := fun hmem =>
          hnext (code.write_only_at accepted fits pSite inside edge hmem)
        have noWriteX : slot entry x ∉ writes := fun hmem => by
          have atW := code.write_only_at accepted fits xSite inside edge hmem
          have reachW : Relation.ReflTransGen (CfgSuccessor code.cfg) base writer := by
            rw [← atW]; exact walk_of_run (priorRun.take transfer edge).functionRun
          have domBW : DominatesFrom (CfgSuccessor code.cfg) base (blockPc f base b.val) writer := by
            rw [← atW]; exact domNext
          have avoidW := strict_dominator_prefix (Ne.symm writerNeB) reachW domBW
          rcases repEarlier with hbase | hno
          · rcases domBW with hb0 | hnoB
            · exact entryAfterBase hb0
            · exact hnoB (by rw [hbase]; exact .refl)
          · exact hno avoidW
        rw [transfer.registers.registers.unchanged (slot entry pv) noWritePv,
            transfer.registers.registers.unchanged (slot entry x) noWriteX]
        exact ih.2 domPrev
  exact ReferenceValueAlias.of_write accepted fits pSite xSite entryAfterBase repEarlier
    (fun run arrives => (run_agrees run).1 arrives)

private theorem forwardFunction_none (f : ssa.SsaFunction) :
    ForwardAlias.forwardFunction (fun _ => false) f = f := by
  unfold ForwardAlias.forwardFunction ForwardAlias.dropRows
  rcases f with ⟨id, m, n, a, c, p, r, bl, vt⟩
  congr 1
  apply alloc.vec.Vec.ext
  dsimp only
  rw [alloc.vec.Vec.from_val]
  change bl.val.mapIdx (fun idx blk => ForwardAlias.dropRow (fun _ => false) idx blk) = bl.val
  have hrow : ∀ idx (blk : ssa.SsaBlock), ForwardAlias.dropRow (fun _ => false) idx blk = blk := by
    intro idx blk
    unfold ForwardAlias.dropRow ForwardAlias.dropArms
    rcases blk with ⟨bid, params, instrs, term⟩
    cases term <;> simp
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx]
  cases bl.val[i]? <;> simp [hrow]

/-- The `apply_subst` half of one `eliminate_trivial_phis` step is `ReplayCertified`
and produces the lowered intermediate program `midProg`. -/
theorem Step.apply_subst_stage {contract : ProgramPassContract}
    {input : ssa.SsaProgram} {fi : Usize} {f out : ssa.SsaFunction} {fx : opt.facts.Facts}
    (s : Step f fx fi out)
    (sourceAt : input.functions.val[fi.val]? = some f)
    {external : Exports} {source : Program}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (accepted : VerifiedFacts f) (rows : RowsFit f.blocks.val)
    (ids : FunctionIds input) (exported : ExportArity input source f) :
    ∃ midTarget,
      CoreToFullSsa.program (funIndex := none)
        { input with functions := input.functions.set fi s.mid } external = some midTarget ∧
      ProductionOptStageR contract source midTarget := by
  have fits := so_instr_sum_lt rows
  have edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32 :=
    fun _ run => build_segments_slist_lt run
  have entered : FunctionEntryReadable input source f := lowered_entry_readable before accepted fits ids exported
  have sameHeader := (RewriteSubst.apply_subst_rows s.applied).2.1
  obtain ⟨resolving, rewritten⟩ := production_apply_substitution s.applied
  have shape : ForwardAlias.DropShape f s.preds (fun _ => false) :=
    ⟨s.predCounts, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  let edit' := ForwardAlias.forwardEdit (drop := fun _ => false) sourceAt sameHeader rewritten
  have midProgEq : ForwardAlias.forwardProgram input fi (fun _ => false) s.mid =
      { input with functions := input.functions.set fi s.mid } := by
    unfold ForwardAlias.forwardProgram
    rw [forwardFunction_none]
  have tbl := s.table_sound
  have htypes : ∀ (v w : ssa.ValId), s.resolved.val[v.val]? = some w →
      f.val_types.val[w.val]? = f.val_types.val[v.val]? := by
    let T : Nat → Nat → Prop := fun a c => a < 2 ^ UScalarTy.U32.numBits →
      c < 2 ^ UScalarTy.U32.numBits ∧ f.val_types.val[c]? = f.val_types.val[a]?
    have inputT : ∀ row (rep : ssa.ValId), s.subst1.slice.val[row]? = some rep → T row rep.val := by
      intro row rep hrow hlt
      let vR : ssa.ValId := UScalar.ofNatCore row hlt
      have hvR : vR.val = row := UScalar.ofNatCore_val_eq hlt
      have hrow' : s.subst1.val[vR.val]? = some rep := by rw [hvR]; exact hrow
      rcases tbl.2 vR rep hrow' with hEq | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tySame, _, _, _, _⟩
      · subst hEq; exact ⟨by rw [UScalarTy.U32_numBits_eq]; exact vR.hBounds, rfl⟩
      · exact ⟨by rw [UScalarTy.U32_numBits_eq]; exact rep.hBounds, by simpa [hvR] using tySame⟩
    have resT := Gvn.production_resolve_subst_relation T
      (fun a hlt => ⟨hlt, rfl⟩)
      (fun hab hbc hlt => ⟨(hbc (hab hlt).1).1, (hbc (hab hlt).1).2.trans (hab hlt).2⟩)
      inputT resolving
    intro v w hw
    exact (resT v.val w hw (by rw [UScalarTy.U32_numBits_eq]; exact v.hBounds)).2
  have mkAliases : ∀ {program : Program} {base : Nat} (code : ReferenceFunctionCode program f base)
      {World : Type} (runtime : Runtime World), ScopedAliases code runtime s.resolved := by
    intro program base code World runtime
    have baseAliases : ScopedAliases code runtime s.subst1.slice := by
      intro v w found
      have found' : s.subst1.val[v.val]? = some w := found
      rcases tbl.2 v w found' with hEq | entryT
      · subst hEq; exact ⟨rfl, ReferenceValueAlias.refl _⟩
      · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tySame, _, _, _, _⟩ := entryT
        exact ⟨tySame.symm, trivial_phi_value_alias code accepted fits edgesFit
          s.defSites s.inEdges s.predCounts (.inr entryT) runtime⟩
    exact ScopedAliases.resolve baseAliases resolving
  obtain ⟨code0, resolve0, link0⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit'.selected_locations.1
  have typed : ∀ {old new : ssa.ValId}, opt.ir.r old s.resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]? := by
    intro old new change
    unfold opt.ir.r at change
    simp only [lift, bind_ok] at change
    split at change
    · rename_i hlt
      have hlt' : (UScalar.cast UScalarTy.Usize old).val < s.resolved.val.length := by
        simpa [UScalar.lt_equiv, Slice.len_val] using hlt
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt'] at change
      have hw := Result.ok_injective change
      have hcast := cast_usize old
      have hlt'' : old.val < s.resolved.val.length := by rw [← hcast]; exact hlt'
      have hat : s.resolved.val[old.val]? = some new := by
        rw [List.getElem?_eq_getElem hlt'']
        congr 1
        rw [← hw]
        exact congrArg (fun idx => s.resolved.val[idx]?) hcast.symm |> fun h =>
          Option.some.inj ((List.getElem?_eq_getElem hlt'').symm.trans (h.trans (List.getElem?_eq_getElem hlt')))
      exact (htypes old new hat).symm
    · cases Result.ok_injective change; rfl
  obtain ⟨body, lowered⟩ := ForwardAlias.forward_function_lowering shape sourceAt sameHeader rewritten
    code0 resolve0 link0 typed
  obtain ⟨midTarget, afterMid⟩ := reference_program_after_edit edit' before
    (ForwardAlias.forward_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  have still (m pc : Nat) : edit'.pcLayout m pc = pc := ForwardAlias.FunctionEdit.pcLayout_all edit' rfl m pc
  have sameExternal : edit'.pcLayout.exports external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> simp [still]
  have afterMid' : CoreToFullSsa.program (funIndex := none)
      { input with functions := input.functions.set fi s.mid } external = some midTarget := by
    have h := afterMid
    rw [sameExternal] at h
    change CoreToFullSsa.program (funIndex := none)
      (ForwardAlias.forwardProgram input fi (fun _ => false) s.mid) external = some midTarget at h
    rwa [midProgEq] at h
  obtain ⟨code⟩ := reference_edit_code edit' before afterMid (by
    intro first second firstAt secondAt
    rw [List.head?_eq_getElem?] at firstAt secondAt
    obtain ⟨o, _, sameRow, atF⟩ := ForwardAlias.forward_row (drop := fun _ => false) rewritten firstAt
    change (ForwardAlias.forwardFunction (fun _ => false) s.mid).blocks.val[0]? = some second at secondAt
    rw [atF] at secondAt
    cases Option.some.inj secondAt
    simp only [ForwardAlias.dropRow, Bool.false_eq_true, ite_false]
    exact sameRow.params)
  refine ⟨midTarget, afterMid', .ofReplay fun runtime _ => ?_⟩
  have live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v s.resolved = ok w →
      ¬ AbsorbedParam f (ForwardAlias.dropChains (fun _ => false)) w := by
    intro v _ w _ hAbs
    have := ForwardAlias.absorbed_param_iff.mp hAbs
    obtain ⟨c, _, _, hdrop, _⟩ := this
    cases hdrop
  exact .of (ForwardAlias.forwardLinked (drop := fun _ => false) sourceAt sameHeader rewritten
      external before afterMid entries)
    (ForwardAlias.forward_replay_facts before afterMid entries shape
      accepted fits edgesFit typed code (mkAliases code.original runtime) live entered)

/-- Static and verifier premises for one `eliminate_trivial_phis` step (`apply_subst` + `dce`). -/
structure StepDomain (input : ssa.SsaProgram) (fi : Usize) {f out : ssa.SsaFunction}
    {fx : opt.facts.Facts} (s : Step f fx fi out) (sourceAt : input.functions.val[fi.val]? = some f) : Prop where
  verified : VerifiedFacts f
  rows : RowsFit f.blocks.val
  ids : FunctionIds input
  exported : ∀ {external source},
    CoreToFullSsa.program (funIndex := none) input external = some source →
    ExportArity input source f
  dceFrame : ∀ {external midTarget}
    (dceRun : DceExecution { input with functions := input.functions.set fi s.mid }
      { input with functions := input.functions.set fi out } fi),
    CoreToFullSsa.program (funIndex := none)
      { input with functions := input.functions.set fi s.mid } external = some midTarget →
    Dce.StaticFrame dceRun midTarget

private theorem set_set_eq {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.set_set]

private theorem set_getElem?_self {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (h : v.val[i.val]? = some a) (x : α) :
    (v.set i x).val[i.val]? = some x := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hi]

/-- Both halves (`apply_subst` + `dce`) of one `eliminate_trivial_phis` step,
producing a rank-0 `ProgramPass` and a `ProductionOptStageR`. -/
theorem Step.full_step {contract : ProgramPassContract}
    {input : ssa.SsaProgram} {fi : Usize} {f out : ssa.SsaFunction} {fx : opt.facts.Facts}
    (s : Step f fx fi out) (sourceAt : input.functions.val[fi.val]? = some f)
    (domain : StepDomain input fi s sourceAt)
    {external : Exports} {source : Program}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external) :
    ∃ (layout : PcLayout) (target : Program) (pass : ProgramPass),
      ReferenceExternalEntries { input with functions := input.functions.set fi out }
        (layout.exports external) ∧
      CoreToFullSsa.program (funIndex := none)
        { input with functions := input.functions.set fi out } (layout.exports external) = some target ∧
      pass.apply source = target ∧
      (∀ {W : Type} (runtime : Runtime W) (prog : Program) (compat : prog.RuntimeLinked runtime)
        (t u : State W), (pass.simulation runtime prog compat).rank t u ≤ 0) ∧
      ProductionOptStageR contract source target := by
  have fits := so_instr_sum_lt domain.rows
  have edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32 :=
    fun _ run => build_segments_slist_lt run
  have entered : FunctionEntryReadable input source f :=
    lowered_entry_readable before domain.verified fits domain.ids (domain.exported before)
  have sameHeader := (RewriteSubst.apply_subst_rows s.applied).2.1
  obtain ⟨resolving, rewritten⟩ := production_apply_substitution s.applied
  have shape : ForwardAlias.DropShape f s.preds (fun _ => false) :=
    ⟨s.predCounts, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  let edit' := ForwardAlias.forwardEdit (drop := fun _ => false) sourceAt sameHeader rewritten
  have midProgEq : ForwardAlias.forwardProgram input fi (fun _ => false) s.mid =
      { input with functions := input.functions.set fi s.mid } := by
    unfold ForwardAlias.forwardProgram
    rw [forwardFunction_none]
  have tbl := s.table_sound
  have htypes : ∀ (v w : ssa.ValId), s.resolved.val[v.val]? = some w →
      f.val_types.val[w.val]? = f.val_types.val[v.val]? := by
    let T : Nat → Nat → Prop := fun a c => a < 2 ^ UScalarTy.U32.numBits →
      c < 2 ^ UScalarTy.U32.numBits ∧ f.val_types.val[c]? = f.val_types.val[a]?
    have inputT : ∀ row (rep : ssa.ValId), s.subst1.slice.val[row]? = some rep → T row rep.val := by
      intro row rep hrow hlt
      let vR : ssa.ValId := UScalar.ofNatCore row hlt
      have hvR : vR.val = row := UScalar.ofNatCore_val_eq hlt
      have hrow' : s.subst1.val[vR.val]? = some rep := by rw [hvR]; exact hrow
      rcases tbl.2 vR rep hrow' with hEq | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tySame, _, _, _, _⟩
      · subst hEq; exact ⟨by rw [UScalarTy.U32_numBits_eq]; exact vR.hBounds, rfl⟩
      · exact ⟨by rw [UScalarTy.U32_numBits_eq]; exact rep.hBounds, by simpa [hvR] using tySame⟩
    have resT := Gvn.production_resolve_subst_relation T
      (fun a hlt => ⟨hlt, rfl⟩)
      (fun hab hbc hlt => ⟨(hbc (hab hlt).1).1, (hbc (hab hlt).1).2.trans (hab hlt).2⟩)
      inputT resolving
    intro v w hw
    exact (resT v.val w hw (by rw [UScalarTy.U32_numBits_eq]; exact v.hBounds)).2
  have mkAliases : ∀ {program : Program} {base : Nat} (code : ReferenceFunctionCode program f base)
      {World : Type} (runtime : Runtime World), ScopedAliases code runtime s.resolved := by
    intro program base code World runtime
    have baseAliases : ScopedAliases code runtime s.subst1.slice := by
      intro v w found
      have found' : s.subst1.val[v.val]? = some w := found
      rcases tbl.2 v w found' with hEq | entryT
      · subst hEq; exact ⟨rfl, ReferenceValueAlias.refl _⟩
      · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tySame, _, _, _, _⟩ := entryT
        exact ⟨tySame.symm, trivial_phi_value_alias code domain.verified fits edgesFit
          s.defSites s.inEdges s.predCounts (.inr entryT) runtime⟩
    exact ScopedAliases.resolve baseAliases resolving
  obtain ⟨code0, resolve0, link0⟩ := linked_reference_function_at before
    (List.mem_of_getElem? sourceAt) edit'.selected_locations.1
  have typed : ∀ {old new : ssa.ValId}, opt.ir.r old s.resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]? := by
    intro old new change
    unfold opt.ir.r at change
    simp only [lift, bind_ok] at change
    split at change
    · rename_i hlt
      have hlt' : (UScalar.cast UScalarTy.Usize old).val < s.resolved.val.length := by
        simpa [UScalar.lt_equiv, Slice.len_val] using hlt
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt'] at change
      have hw := Result.ok_injective change
      have hcast := cast_usize old
      have hlt'' : old.val < s.resolved.val.length := by rw [← hcast]; exact hlt'
      have hat : s.resolved.val[old.val]? = some new := by
        rw [List.getElem?_eq_getElem hlt'']
        congr 1
        rw [← hw]
        exact congrArg (fun idx => s.resolved.val[idx]?) hcast.symm |> fun h =>
          Option.some.inj ((List.getElem?_eq_getElem hlt'').symm.trans (h.trans (List.getElem?_eq_getElem hlt')))
      exact (htypes old new hat).symm
    · cases Result.ok_injective change; rfl
  obtain ⟨body, lowered⟩ := ForwardAlias.forward_function_lowering shape sourceAt sameHeader rewritten
    code0 resolve0 link0 typed
  obtain ⟨midTarget, afterMid⟩ := reference_program_after_edit edit' before
    (ForwardAlias.forward_closures sourceAt sameHeader rewritten) ⟨body, lowered⟩
  have still (m pc : Nat) : edit'.pcLayout m pc = pc := ForwardAlias.FunctionEdit.pcLayout_all edit' rfl m pc
  have sameExternal : edit'.pcLayout.exports external = external := by
    funext m n a
    unfold PcLayout.exports
    cases external m n a <;> simp [still]
  have afterMid' : CoreToFullSsa.program (funIndex := none)
      { input with functions := input.functions.set fi s.mid } external = some midTarget := by
    have h := afterMid
    rw [sameExternal] at h
    change CoreToFullSsa.program (funIndex := none)
      (ForwardAlias.forwardProgram input fi (fun _ => false) s.mid) external = some midTarget at h
    rwa [midProgEq] at h
  obtain ⟨code⟩ := reference_edit_code edit' before afterMid (by
    intro first second firstAt secondAt
    rw [List.head?_eq_getElem?] at firstAt secondAt
    obtain ⟨o, _, sameRow, atF⟩ := ForwardAlias.forward_row (drop := fun _ => false) rewritten firstAt
    change (ForwardAlias.forwardFunction (fun _ => false) s.mid).blocks.val[0]? = some second at secondAt
    rw [atF] at secondAt
    cases Option.some.inj secondAt
    simp only [ForwardAlias.dropRow, Bool.false_eq_true, ite_false]
    exact sameRow.params)
  have live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v s.resolved = ok w →
      ¬ AbsorbedParam f (ForwardAlias.dropChains (fun _ => false)) w := by
    intro v _ w _ hAbs
    obtain ⟨c, _, _, hdrop, _⟩ := ForwardAlias.absorbed_param_iff.mp hAbs
    cases hdrop
  let linked1 := ForwardAlias.forwardLinked (drop := fun _ => false) sourceAt sameHeader rewritten
    external before afterMid entries
  let replay1 : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked1 runtime :=
    fun runtime => ForwardAlias.forward_replay_facts before afterMid entries shape
      domain.verified fits edgesFit typed code (mkAliases code.original runtime) live entered
  let pass1 : ProgramPass := linked1.programPass replay1
  have pass1Apply : pass1.apply source = midTarget := linked1.programPass_apply replay1
  have stage1 : ProductionOptStageR contract source midTarget :=
    .ofReplay fun runtime _ => .of linked1 (replay1 runtime)
  -- VerifiedFacts & RowsFit for `s.mid` (after `apply_subst`, before `dce`):
  have hMidFactsAndRows : VerifiedFacts s.mid ∧ RowsFit s.mid.blocks.val := by
    have hdom : ∀ G defs, ssa.verify.build_segments f = ok G →
        ssa.verify.collect_defs f G = ok (some defs) →
        ∀ (v w : ssa.ValId) node pos, s.resolved.val[v.val]? = some w →
          Precedes f G defs v node pos → Precedes f G defs w node pos := by
      intro G defs runG hcol
      let R : Nat → Nat → Prop := fun a c => ∀ node pos,
        PrecedesIdx f G defs a node pos → PrecedesIdx f G defs c node pos
      have inputR : ∀ row (rep : ssa.ValId), s.subst1.slice.val[row]? = some rep → R row rep.val := by
        intro row rep hrow node pos hpa
        have hlt := precedesIdx_lt hpa
        let vR : ssa.ValId := UScalar.ofNatCore row (by rw [UScalarTy.U32_numBits_eq]; exact hlt)
        have hvR : vR.val = row := UScalar.ofNatCore_val_eq _
        have hrow' : s.subst1.val[vR.val]? = some rep := by rw [hvR]; exact hrow
        have hv : Precedes f G defs vR node pos := by rw [precedes_eq_at, hvR]; exact hpa
        exact trivial_phi_precedes domain.verified domain.rows s.built s.defSites s.inEdges s.predCounts
          runG hcol (tbl.2 vR rep hrow') hv
      have resR := Gvn.production_resolve_subst_relation R
        (fun _ _ _ hp => hp) (fun hab hbc node pos hp => hbc node pos (hab node pos hp))
        inputR resolving
      intro v w node pos hw hv
      exact resR v.val w hw node pos hv
    exact subst_preserves domain.verified domain.rows (by rw [sameHeader]) rewritten htypes hdom
  obtain ⟨hMid, rowsMid⟩ := hMidFactsAndRows
  -- Second half: `s.dced : opt.rewrite.dce s.mid = ok out`
  have midAt : ({ input with functions := input.functions.set fi s.mid } : ssa.SsaProgram).functions.val[fi.val]? =
      some s.mid := set_getElem?_self sourceAt s.mid
  have midEntry : ∃ eb, s.mid.blocks.val[0]? = some eb :=
    ⟨s.mid.blocks.val[0]'hMid.struct.1.1, List.getElem?_eq_getElem hMid.struct.1.1⟩
  obtain ⟨eb, ebAt⟩ := midEntry
  have outEq : ({ { input with functions := input.functions.set fi s.mid } with
      functions := (input.functions.set fi s.mid).set fi out } : ssa.SsaProgram) =
      { input with functions := input.functions.set fi out } := by
    dsimp only; congr 1; exact set_set_eq input.functions fi s.mid out
  obtain ⟨dceRun⟩ := Dce.dce_execution midAt ebAt s.dced
  rw [outEq] at dceRun
  have entriesMid : ReferenceExternalEntries
      { input with functions := input.functions.set fi s.mid } external := by
    have h := reference_external_relocation edit'.replacement (layout := edit'.pcLayout)
      (fun _ _ paired => FunctionPlacement.entry (run := edit') paired) entries
    rw [sameExternal] at h
    change ReferenceExternalEntries (ForwardAlias.forwardProgram input fi (fun _ => false) s.mid) external at h
    rwa [midProgEq] at h
  have hOrig : dceRun.original = s.mid := Option.some.inj (dceRun.sourceAt.symm.trans midAt)
  have dceChecked : Dce.StaticInput dceRun midTarget :=
    (domain.dceFrame dceRun afterMid').toInput (hOrig.symm ▸ hMid) (hOrig.symm ▸ rowsMid)
  obtain ⟨target, afterOut⟩ := dceRun.reference_lowering afterMid' dceChecked.blocksFit dceChecked.declarations
  obtain ⟨codeDce⟩ := dceRun.selected_code afterMid' afterOut
  let linked2 := dceRun.reference dceChecked.domain external afterMid' afterOut entriesMid
  let pass2 : ProgramPass := Dce.programPass dceChecked.domain afterMid' afterOut entriesMid codeDce
  have pass2Apply : pass2.apply midTarget = target :=
    Dce.programPass_apply dceChecked.domain afterMid' afterOut entriesMid codeDce
  have stage2 : ProductionOptStageR contract midTarget target :=
    .ofReplay fun runtime _ => .of linked2 (Dce.replay codeDce)
  let combined : ProgramPass := pass1.thenBounded pass2 (fun _ _ _ => 0)
    (fun runtime prog compat t u => linked2.programPass_bounded (fun _ => Dce.replay codeDce) runtime (pass1.apply prog) _ t u)
  have combinedBounded : ∀ {W : Type} (runtime : Runtime W) (prog : Program)
      (compat : prog.RuntimeLinked runtime) (t u : State W),
      (combined.simulation runtime prog compat).rank t u ≤ 0 := by
    intro W runtime prog compat t u
    have h1 := StutteringSimulation.thenBounded_rank_bound
      (pass1.simulation runtime prog compat)
      (pass2.simulation runtime (pass1.apply prog) (Program.runtimeLinked_of_atoms (pass1.atoms prog) compat))
      0 0 (fun a b => linked1.programPass_bounded replay1 runtime prog compat a b)
      (fun a b => linked2.programPass_bounded (fun _ => Dce.replay codeDce) runtime (pass1.apply prog) _ a b) t u
    exact Nat.le_trans h1 (Nat.zero_le 0)
  have entriesOut : ReferenceExternalEntries
      { input with functions := input.functions.set fi out } (dceRun.edit.pcLayout.exports external) :=
    reference_external_relocation dceRun.edit.replacement (layout := dceRun.edit.pcLayout)
      (fun _ _ paired => FunctionPlacement.entry (run := dceRun.edit) paired) entriesMid
  refine ⟨dceRun.edit.pcLayout, target, combined, entriesOut, afterOut, ?_,
    combinedBounded, stage1.trans stage2⟩
  change pass2.apply (pass1.apply source) = target
  rw [pass1Apply, pass2Apply]

/-- Per-step static domain evidence for a chain of `eliminate_trivial_phis` steps. -/
inductive StaticSteps (fi : Usize) (fx : opt.facts.Facts) :
    ssa.SsaProgram → ssa.SsaFunction → ssa.SsaFunction → Prop where
  | refl (input : ssa.SsaProgram) (f : ssa.SsaFunction) :
      StaticSteps fi fx input f f
  | step {input : ssa.SsaProgram} {f mid out : ssa.SsaFunction}
      (sourceAt : input.functions.val[fi.val]? = some f)
      (first : Step f fx fi mid)
      (domain : StepDomain input fi first sourceAt)
      (tail : StaticSteps fi fx { input with functions := input.functions.set fi mid } mid out) :
      StaticSteps fi fx input f out

private theorem set_self_eq {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (atI : v.val[i.val]? = some x) :
    v.set i x = v := by
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.set_val_eq]
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp atI
  subst hx
  exact List.set_getElem_self hi

private theorem fixed_exports_outside {external : Exports}
    (outside : ∀ m n a pc, external m n a ≠ .function pc) (layout : PcLayout) :
    layout.exports external = external := by
  funext m n a
  unfold PcLayout.exports
  cases h : external m n a with
  | function pc => exact (outside m n a pc h).elim
  | builtin => rfl
  | undefined => rfl

/-- Compose `StaticSteps` into a `ProductionOptStage`. -/
theorem StaticSteps.stage {contract : ProgramPassContract}
    {input : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f out : ssa.SsaFunction}
    (checked : StaticSteps fi fx input f out)
    (sourceAt : input.functions.val[fi.val]? = some f)
    {external : Exports} {source target : Program}
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none)
      { input with functions := input.functions.set fi out } external = some target)
    (outside : ∀ m n a pc, external m n a ≠ .function pc) :
    ProductionOptStage contract source target := by
  induction checked generalizing source with
  | refl input f =>
    have same : ({ input with functions := input.functions.set fi f } : ssa.SsaProgram) = input := by
      rw [set_self_eq sourceAt]
    rw [same, before] at after
    exact .ofIdentity contract (Option.some.inj after)
  | @step input f mid out sourceAt' first domain tail ih =>
    have entries : ReferenceExternalEntries input external :=
      fun m n a pc h => (outside m n a pc h).elim
    obtain ⟨layout, midTarget, _, _, afterMid, _, _, stage1⟩ :=
      first.full_step (contract := contract) sourceAt' domain before entries
    rw [fixed_exports_outside outside layout] at afterMid
    have midAt : ({ input with functions := input.functions.set fi mid } : ssa.SsaProgram).functions.val[fi.val]? =
        some mid := set_getElem?_self sourceAt' mid
    have outEq : ({ { input with functions := input.functions.set fi mid } with
        functions := (input.functions.set fi mid).set fi out } : ssa.SsaProgram) =
        { input with functions := input.functions.set fi out } := by
      dsimp only; congr 1; exact set_set_eq input.functions fi mid out
    have stage2 := ih midAt afterMid (outEq.symm ▸ after)
    exact ⟨fun runtime valid =>
      (stage1.toProductionOptStage.sound runtime valid).trans (stage2.sound runtime valid)⟩

end BeamcProofs.Opt.Extracted.TrivialPhis
