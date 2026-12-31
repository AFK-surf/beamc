import BeamcProofs.Opt.FullPassSound.Gvn.Intervals

namespace BeamcProofs.Opt.Extracted.FactDominatorReach

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Opt.FullPassSound.Gvn

private abbrev U32Vec := alloc.vec.Vec Std.U32

private theorem child_vec_read {table : U32Vec} {index : Std.Usize} {value : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) table index = ok value) :
    table.val[index.val]? = some value := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← found]

private theorem child_sub {a b result : Std.Usize} (run : a - b = ok result) :
    result.val = a.val - b.val := by
  have fact := UScalar.sub_equiv a b
  rw [run] at fact
  simp at fact
  omega

private theorem add1_u32 {a b : Std.U32} (run : a + 1#u32 = ok b) : b.val = a.val + 1 := by
  have h := UScalar.add_equiv a (1#u32)
  rw [run] at h
  simp at h
  exact h.2.1

/-- Reachability along `next_sib` pointers (finite linked list of children). -/
private def SibReach (nextSib : U32Vec) : Std.U32 → Std.U32 → Prop :=
  Relation.ReflTransGen (fun a b => nextSib.val[a.val]? = some b ∧ a ≠ ssa.verify.NONE)

private theorem sibReach_ge {nextSib : U32Vec} {bound : Nat}
    (hmono : ∀ a b : U32, nextSib.val[a.val]? = some b → a ≠ ssa.verify.NONE →
      b ≠ ssa.verify.NONE → a.val ≥ bound → b.val ≥ bound)
    {x y : U32} (hr : SibReach nextSib x y) (hx : x.val ≥ bound) (hy : y ≠ ssa.verify.NONE) :
    y.val ≥ bound := by
  induction hr with
  | refl => exact hx
  | @tail a b hab hstep ih =>
    have haNe : a ≠ ssa.verify.NONE := hstep.2
    have hbNe : b ≠ ssa.verify.NONE := hy
    -- For the tail step we need `b ≠ NONE`; handle by generalizing with `b ≠ NONE`.
    exact hmono a b hstep.1 haNe hbNe (ih haNe)

private theorem sibReach_lift_set {nextSib : U32Vec} {idx : Usize} {val : U32} {bound : Nat}
    (hidxLt : idx.val < bound)
    (hge : ∀ a b : U32, nextSib.val[a.val]? = some b → a ≠ ssa.verify.NONE →
      a.val ≥ bound → b ≠ ssa.verify.NONE → b.val ≥ bound)
    {x y : U32} (hx : x.val ≥ bound) (hr : SibReach nextSib x y) :
    SibReach (nextSib.set idx val) x y := by
  induction hr with
  | refl => exact .refl
  | @tail a b hab hstep ih =>
    have haGe : a.val ≥ bound := by
      have := hstep.2
      exact sibReach_ge (fun u w hu hw hne h => hge u w hu hw h hne) hab hx this
    refine ih.tail ⟨?_, hstep.2⟩
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega : idx.val ≠ a.val)]
    exact hstep.1

/-- Completeness of the singly-linked child table produced by
`ssa.verify.dom_intervals_loop0`: every child `v` with `v ≥ 1` and
`idom[v] = p ≠ NONE`, `p ≠ v`, is reachable from `firstChild[p]` via
`nextSib`. -/
private theorem linked_children_complete {idom : Slice U32}
    {initFirst initNext firstChild nextSib : U32Vec} {count : Usize}
    (fits : count.val ≤ opt.cfg.NONE.val)
    (initFirstVal : initFirst.val = List.replicate count.val ssa.verify.NONE)
    (initNextVal : initNext.val = List.replicate count.val ssa.verify.NONE)
    (run : ssa.verify.dom_intervals_loop0 idom initFirst initNext count =
      ok (firstChild, nextSib)) :
    ∀ {p child : U32}, 1 ≤ child.val → child.val < count.val →
      ParentEdge idom p child → p ≠ ssa.verify.NONE → p ≠ child →
      ∃ head : U32, firstChild.val[p.val]? = some head ∧ SibReach nextSib head child := by
  let good (fc ns : U32Vec) (v : Usize) :=
    v.val ≤ count.val ∧ fc.val.length = count.val ∧ ns.val.length = count.val ∧
    (∀ p h : U32, fc.val[p.val]? = some h → h ≠ ssa.verify.NONE → h.val ≥ v.val) ∧
    (∀ a b : U32, ns.val[a.val]? = some b → a ≠ ssa.verify.NONE → b ≠ ssa.verify.NONE →
      a.val ≥ v.val → b.val ≥ v.val) ∧
    (∀ i : Nat, i < v.val → ns.val[i]? = some ssa.verify.NONE) ∧
    (∀ {p child : U32}, v.val ≤ child.val → child.val < count.val →
      ParentEdge idom p child → p ≠ ssa.verify.NONE → p ≠ child →
      ∃ head : U32, fc.val[p.val]? = some head ∧ SibReach ns head child)
  have initGood : good initFirst initNext count := by
    refine ⟨le_rfl,
      by rw [initFirstVal, List.length_replicate],
      by rw [initNextVal, List.length_replicate],
      ?_, ?_, ?_⟩
    · intro p h hh hne
      rw [initFirstVal, List.getElem?_replicate] at hh
      split at hh
      · exact (hne (Option.some.inj hh.symm)).elim
      · simp at hh
    · intro a b hab _ hne _
      rw [initNextVal, List.getElem?_replicate] at hab
      split at hab
      · exact (hne (Option.some.inj hab.symm)).elim
      · simp at hab
    · refine ⟨fun i hi => by rw [initNextVal, List.getElem?_replicate, ite_eq_left hi],
        fun _ _ hge hlt => by omega⟩
  unfold ssa.verify.dom_intervals_loop0 at run
  have hdone := Extracted.loop_partial _
    (fun (fc, ns, v) => good fc ns v)
    (fun (fc, ns) =>
      ∀ {p child : U32}, 1 ≤ child.val → child.val < count.val →
        ParentEdge idom p child → p ≠ ssa.verify.NONE → p ≠ child →
        ∃ head : U32, fc.val[p.val]? = some head ∧ SibReach ns head child)
    ?_ _ initGood _ run
  · exact @hdone
  · rintro ⟨fc, ns, v⟩ ⟨hvLe, hfcLen, hnsLen, hfcGe, hnsGe, hnsNone, hcomp⟩
    constructor
    · rintro ⟨aFc, aNs⟩ done
      simp only [ssa.verify.dom_intervals_loop0.body] at done
      split at done
      · simp [bind_eq_ok, lift, bind_ok] at done
        obtain ⟨_, _, _, _, done⟩ := done
        split at done
        · simp at done
        · split at done
          · simp at done
          · simp [bind_eq_ok, lift, bind_ok] at done
      · rename_i hle
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
        have hv1 : v.val ≤ 1 := by change ¬ (1 < v.val) at hle; omega
        intro p child h1 h2 h3 h4 h5
        exact hcomp (by omega) h2 h3 h4 h5
    · rintro ⟨fc', ns', v'⟩ step
      simp only [ssa.verify.dom_intervals_loop0.body] at step
      split at step
      · rename_i hvGt
        simp only [bind_eq_ok, lift, bind_ok] at step
        obtain ⟨v1, v1Sub, p, pRead, step⟩ := step
        have hv1Val : v1.val = v.val - 1 := child_sub v1Sub
        have hv1Lt : v1.val < count.val := by change 1 < v.val at hvGt; omega
        have hpAt : idom.val[v1.val]? = some p := by
          obtain ⟨hi, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ pRead
          rw [List.getElem?_eq_getElem hi, ← hv]
        have maxVal : ssa.verify.NONE.val = opt.cfg.NONE.val := by
          simp [ssa.verify.NONE, opt.cfg.NONE]
        have v1Cast : (UScalar.cast .U32 v1 : U32).val = v1.val := by
          rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
          have : opt.cfg.NONE.val < 2 ^ 32 := by simp [opt.cfg.NONE, U32.rMax]
          exact Nat.mod_eq_of_lt (by omega)
        split at step
        · rename_i hpNe
          split at step
          · rename_i hne
            obtain ⟨oldHead, fcRead, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, nsBack⟩, nsMut, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨⟨_, fcBack⟩, fcMut, step⟩ := (bind_eq_ok _ _ _).mp step
            have hstepEq := ControlFlow.cont.inj (Result.ok_injective step)
            simp only [Prod.mk.injEq] at hstepEq
            obtain ⟨hfc', hns', hv'⟩ := hstepEq
            subst fc' ns' v'
            obtain ⟨nsIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ nsMut
            obtain ⟨fcIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ fcMut
            have hOldHead : fc.val[p.val]? = some oldHead := by
              simpa [cast_usize] using child_vec_read fcRead
            have hv1Ne : (UScalar.cast .U32 v1 : U32) ≠ ssa.verify.NONE := by
              intro eq
              have := congrArg UScalar.val eq
              rw [v1Cast, maxVal] at this
              omega
            have hnsGe1 : ∀ a b : U32, ns.val[a.val]? = some b → a ≠ ssa.verify.NONE →
                a.val ≥ v.val → b ≠ ssa.verify.NONE → b.val ≥ v.val :=
              fun a b hab ha hge hb => hnsGe a b hab ha hb hge
            refine ⟨by omega,
              by simp [alloc.vec.Vec.set_val_eq, hfcLen],
              by simp [alloc.vec.Vec.set_val_eq, hnsLen],
              ?_, ?_, ?_, ?_⟩
            · intro q h hh hne'
              rw [alloc.vec.Vec.set_val_eq, cast_usize] at hh
              by_cases hqp : q.val = p.val
              · rw [← hqp, List.getElem?_set_self (by simpa [cast_usize, hqp] using fcIn)] at hh
                have := Option.some.inj hh.symm
                subst h; rw [v1Cast]
              · rw [List.getElem?_set_ne (Ne.symm hqp)] at hh
                exact (hfcGe q h hh hne').trans' (by omega)
            · intro a b hab ha hne' _
              rw [alloc.vec.Vec.set_val_eq] at hab
              by_cases hav : a.val = v1.val
              · rw [hav, List.getElem?_set_self nsIn] at hab
                have := Option.some.inj hab.symm
                subst b
                exact (hfcGe p oldHead hOldHead hne').trans' (by omega)
              · rw [List.getElem?_set_ne (Ne.symm hav)] at hab
                have haGe : a.val ≥ v.val := by
                  by_contra hlt
                  push_neg at hlt
                  have hltV1 : a.val < v.val := hlt
                  have h := hnsNone a.val hltV1
                  rw [h] at hab
                  exact hne' (Option.some.inj hab.symm)
                exact (hnsGe a b hab ha hne' haGe).trans' (by omega)
            · intro i hi
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
              exact hnsNone i (by omega)
            · intro q child hge hlt hparent hqNe hqNeC
              by_cases hcur : child.val = v1.val
              · have hchildEq : child = UScalar.cast .U32 v1 :=
                  UScalar.eq_of_val_eq (by rw [v1Cast, hcur])
                have hqEq : q = p := by
                  rw [ParentEdge, hcur, hpAt] at hparent
                  exact Option.some.inj hparent.symm
                subst hqEq; subst hchildEq
                refine ⟨UScalar.cast .U32 v1, ?_, .refl⟩
                rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_self (by simpa only [cast_usize] using fcIn)]
              · have hge' : v.val ≤ child.val := by omega
                obtain ⟨head, hhead, hreach⟩ := hcomp hge' hlt hparent hqNe hqNeC
                have hchildNe : child ≠ ssa.verify.NONE := by
                  intro eq; have := congrArg UScalar.val eq; rw [maxVal] at this; omega
                by_cases hqp : q.val = p.val
                · have hheadEq : head = oldHead := by
                    rw [hqp] at hhead
                    exact Option.some.inj (hhead.symm.trans hOldHead)
                  subst head
                  have hnone_out : ns.val[ssa.verify.NONE.val]? = none := by
                    apply List.getElem?_eq_none
                    rw [hnsLen, maxVal]; omega
                  have hsrc_ne : ∀ {x y : U32}, SibReach ns x y → y ≠ ssa.verify.NONE → x ≠ ssa.verify.NONE := by
                    intro x y hr hy eq; subst eq
                    rcases Relation.ReflTransGen.cases_head hr with h | ⟨_, hst, _⟩
                    · exact hy h.symm
                    · rw [hnone_out] at hst; simp at hst
                  have holdHeadGe : oldHead.val ≥ v.val :=
                    hfcGe p oldHead hOldHead (hsrc_ne hreach hchildNe)
                  refine ⟨UScalar.cast .U32 v1, ?_, ?_⟩
                  · rw [alloc.vec.Vec.set_val_eq, cast_usize, hqp, List.getElem?_set_self (by simpa [cast_usize] using fcIn)]
                  · refine Relation.ReflTransGen.head ⟨?_, hv1Ne⟩
                      (sibReach_lift_set (by change 1 < v.val at hvGt; omega) hnsGe1 holdHeadGe hreach)
                    rw [alloc.vec.Vec.set_val_eq, v1Cast, List.getElem?_set_self nsIn]
                · have hnone_out : ns.val[ssa.verify.NONE.val]? = none := by
                    apply List.getElem?_eq_none
                    rw [hnsLen, maxVal]; omega
                  have hsrc_ne : ∀ {x y : U32}, SibReach ns x y → y ≠ ssa.verify.NONE → x ≠ ssa.verify.NONE := by
                    intro x y hr hy eq; subst eq
                    rcases Relation.ReflTransGen.cases_head hr with h | ⟨_, hst, _⟩
                    · exact hy h.symm
                    · rw [hnone_out] at hst; simp at hst
                  have hheadGe : head.val ≥ v.val :=
                    hfcGe q head hhead (hsrc_ne hreach hchildNe)
                  refine ⟨head, ?_, sibReach_lift_set (by change 1 < v.val at hvGt; omega) hnsGe1 hheadGe hreach⟩
                  rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (Ne.symm hqp)]
                  exact hhead
          · rename_i heq
            have hstepEq := ControlFlow.cont.inj (Result.ok_injective step)
            simp only [Prod.mk.injEq] at hstepEq
            obtain ⟨hfc', hns', hv'⟩ := hstepEq
            subst fc' ns' v'
            refine ⟨by omega, hfcLen, hnsLen,
              fun q h hh hne' => (hfcGe q h hh hne').trans' (by omega),
              fun a b hab ha hb hge => by
                have haGe : a.val ≥ v.val := by
                  by_contra hlt
                  push_neg at hlt
                  rw [hnsNone a.val hlt] at hab
                  exact hb (Option.some.inj hab.symm)
                exact (hnsGe a b hab ha hb haGe).trans' (by omega),
              fun i hi => hnsNone i (by omega), ?_⟩
            intro q child hge hlt hparent hqNe hqNeC
            by_cases hcur : child.val = v1.val
            · have hqEq : q = p := by
                rw [ParentEdge, hcur, hpAt] at hparent
                exact Option.some.inj hparent.symm
              have hpEqV1 : p.val = v1.val := by
                simpa [not_not, bne_iff_ne] using heq
              exact (hqNeC (UScalar.eq_of_val_eq (by rw [hqEq, hpEqV1, hcur]))).elim
            · exact hcomp (by omega) hlt hparent hqNe hqNeC
        · rename_i hpEq
          have hstepEq := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at hstepEq
          obtain ⟨hfc', hns', hv'⟩ := hstepEq
          subst fc' ns' v'
          refine ⟨by omega, hfcLen, hnsLen,
            fun q h hh hne' => (hfcGe q h hh hne').trans' (by omega),
            fun a b hab ha hb hge => by
              have haGe : a.val ≥ v.val := by
                by_contra hlt
                push_neg at hlt
                rw [hnsNone a.val hlt] at hab
                exact hb (Option.some.inj hab.symm)
              exact (hnsGe a b hab ha hb haGe).trans' (by omega),
            fun i hi => hnsNone i (by omega), ?_⟩
          intro q child hge hlt hparent hqNe hqNeC
          by_cases hcur : child.val = v1.val
          · have hqEq : q = p := by
              rw [ParentEdge, hcur, hpAt] at hparent
              exact Option.some.inj hparent.symm
            have hpNone : p = ssa.verify.NONE := UScalar.eq_of_val_eq (by simpa using hpEq)
            exact (hqNe (hqEq.trans hpNone)).elim
          · exact hcomp (by omega) hlt hparent hqNe hqNeC
      · simp at step

private theorem path_visits {starts edges : Slice U32} {parent node : U32}
    (path : Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node)
    (dominates : CsrDominates starts edges parent node) :
    Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 parent := by
  classical
  rcases dominates with rfl | unavoidable
  · exact .refl
  · have visitedOrAvoided : ∀ {node},
        Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 node →
          Relation.ReflTransGen (CsrSuccessor starts edges) 0#u32 parent ∨
          Relation.ReflTransGen (fun source next => CsrSuccessor starts edges source next ∧ next ≠ parent) 0#u32 node := by
      intro current path
      induction path with
      | refl => exact .inr .refl
      | @tail source target previous edge prior =>
        rcases prior with visited | avoided
        · exact .inl visited
        · by_cases same : target = parent
          · exact .inl (same ▸ previous.tail edge)
          · exact .inr (avoided.tail ⟨edge, same⟩)
    exact (visitedOrAvoided path).resolve_right unavoidable

private theorem rank_at {g count idom rpoIdx pre last}
    (run : DominatorComputation g count idom rpoIdx pre last) (fits : count.val ≤ opt.cfg.NONE.val)
    {rank : Nat} {node : U32} (inside : rank < run.postorder.val.length)
    (read : run.postorder.val[run.postorder.val.length - 1 - rank]? = some node) :
    rpoRank rpoIdx.deref node = rank := by
  have theoremAt := run.production_rpo_rank rank inside node read
  have bound := run.postorder_size run.postorder_nodup
  have countFit : count.val < 2 ^ 32 := by
    have maxFits : opt.cfg.NONE.val < 2 ^ 32 := by simp [opt.cfg.NONE, U32.rMax]
    omega
  rw [Nat.mod_eq_of_lt (show rank < 2 ^ 32 by omega)] at theoremAt
  unfold rpoRank
  rw [BeamcProofs.Ssa.deref_val]
  cases actual : rpoIdx.val[node.val]? with
  | none => simp [actual] at theoremAt
  | some code => simpa [actual] using theoremAt

private theorem set_numbered_mono {p : U32Vec} {idx : Usize} {val node : U32}
    (hidxLt : idx.val < p.val.length) (hvalNe : val ≠ opt.cfg.NONE)
    (h : ∃ l, NumberedAt p node l) :
    ∃ l, NumberedAt (p.set idx val) node l := by
  by_cases heq : node.val = idx.val
  · refine ⟨val, ?_, hvalNe⟩
    rw [alloc.vec.Vec.set_val_eq, heq, List.getElem?_set_self hidxLt]
  · obtain ⟨l, hl, hlNe⟩ := h
    refine ⟨l, ?_, hlNe⟩
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm heq)]
    exact hl

/-- Every reachable segment receives a non-sentinel dominance preorder
in the actual `ssa.verify.dominators` + `ssa.verify.dom_intervals` result. -/
theorem reachable_numbered {g : ssa.verify.SegGraph} {count : Usize}
    {idom rpoIdx pre last : U32Vec}
    (nodesOk : ssa.verify.SegGraph.nodes g = ok count)
    (domOk : ssa.verify.dominators g = ok (idom, rpoIdx))
    (intOk : ssa.verify.dom_intervals idom.deref = ok (pre, last))
    (trans : PredecessorsTranspose g count.val)
    (fits : count.val ≤ opt.cfg.NONE.val)
    {node : U32}
    (path : Relation.ReflTransGen (CsrSuccessor g.sstart.deref g.slist.deref) 0#u32 node) :
    ∃ label, NumberedAt pre node label := by
  obtain ⟨computed⟩ := production_dominator_computation nodesOk domOk intOk
  have lc := computed.linked_children fits
  obtain ⟨initChildren, childrenAlloc, childrenRun⟩ := computed.children
  have childInitSpec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    count ssa.verify.NONE rfl
  rw [childrenAlloc] at childInitSpec
  have childInitVal : initChildren.val = List.replicate count.val ssa.verify.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok initChildren).mp childInitSpec
  obtain ⟨initPre, rootChild, stack, before, setEntry, clock,
    preAlloc, rootChildRead, stackMade, rootSlot, clockOk, loop1Run⟩ := computed.numbered
  have preInitSpec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32)
    count ssa.verify.NONE rfl
  rw [preAlloc] at preInitSpec
  have preInitVal : initPre.val = List.replicate count.val ssa.verify.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok initPre).mp preInitSpec
  obtain ⟨rootIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ rootSlot
  have stackVal : stack.val = [(0#u32, rootChild)] := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
      using push_ok _ _ _ stackMade
  have clockVal : clock.val = 1 := by simpa using add1_u32 clockOk
  let inv (p : U32Vec) (clk : U32) (stk : alloc.vec.Vec (U32 × U32)) (sp : Usize) :=
    sp.val ≤ stk.val.length ∧
    p.val.length = count.val ∧
    p.val[0]? = some 0#u32 ∧
    (∀ u cur : U32, (u, cur) ∈ stk.val.take sp.val →
      u.val < count.val ∧ (cur ≠ ssa.verify.NONE → cur.val < count.val ∧ cur ≠ 0#u32) ∧
      (∃ l, NumberedAt p u l) ∧
      ∀ {head child : U32}, computed.firstChild.val[u.val]? = some head →
        SibReach computed.nextSib head child → child ≠ ssa.verify.NONE →
        SibReach computed.nextSib cur child ∨ ∃ l, NumberedAt p child l) ∧
    (∀ {u head child : U32}, (∃ l, NumberedAt p u l) →
      (∀ cur, (u, cur) ∉ stk.val.take sp.val) →
      computed.firstChild.val[u.val]? = some head →
      SibReach computed.nextSib head child → child ≠ ssa.verify.NONE →
      ∃ l, NumberedAt p child l)
  have initInv : inv (initPre.set 0#usize 0#u32) clock stack 1#usize := by
    refine ⟨by simp [stackVal], by simp [alloc.vec.Vec.set_val_eq, preInitVal], ?_, ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq,
        List.getElem?_set_self (by simpa [preInitVal] using computed.countPos)]
    · intro u cur hmem
      rw [stackVal, List.take_of_length_le (by simp), List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
      refine ⟨computed.countPos, fun hne => by
        obtain ⟨_, _, hne0, hlt⟩ :=
          lc.firstSound (parent := 0#u32) computed.countPos (child_vec_read rootChildRead) hne
        exact ⟨hlt, hne0⟩,
        ⟨0#u32, by rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq,
            List.getElem?_set_self (by simpa [preInitVal] using computed.countPos)],
          by simp [opt.cfg.NONE, U32.rMax]⟩, ?_⟩
      intro head child hhead hreach _
      have := Option.some.inj (hhead.symm.trans (child_vec_read rootChildRead))
      subst head
      exact Or.inl hreach
    · intro u head child ⟨l, hl, hlNe⟩ hnotStk _ _ _
      by_cases hu : u = 0#u32
      · subst hu
        exact (hnotStk rootChild (by simp [stackVal])).elim
      · have ne : 0 ≠ u.val := fun h => hu (UScalar.eq_of_val_eq (by simpa using h.symm))
        rw [alloc.vec.Vec.set_val_eq, UScalar.ofNatCore_val_eq,
          List.getElem?_set_ne ne, preInitVal, List.getElem?_replicate] at hl
        split at hl
        · exact (hlNe (by simpa only [ssa.verify.NONE, opt.cfg.NONE] using Option.some.inj hl.symm)).elim
        · simp at hl
  have hclosed : pre.val[0]? = some 0#u32 ∧
      ∀ {u head child : U32}, (∃ l, NumberedAt pre u l) →
        computed.firstChild.val[u.val]? = some head →
        SibReach computed.nextSib head child → child ≠ ssa.verify.NONE →
        ∃ l, NumberedAt pre child l := by
    unfold ssa.verify.dom_intervals_loop1 at loop1Run
    refine Extracted.loop_partial _
      (fun (p, _, clk, stk, sp) => inv p clk stk sp)
      (fun (p, _) => p.val[0]? = some 0#u32 ∧
        ∀ {u head child : U32}, (∃ l, NumberedAt p u l) →
          computed.firstChild.val[u.val]? = some head →
          SibReach computed.nextSib head child → child ≠ ssa.verify.NONE →
          ∃ l, NumberedAt p child l)
      ?_ _ initInv _ loop1Run
    rintro ⟨p, postn, clk, stk, sp⟩ ⟨hspLe, hpLen, hp0, hstk, hdone⟩
    constructor
    · rintro ⟨aP, aPost⟩ done
      simp only [ssa.verify.dom_intervals_loop1.body] at done
      split at done
      · simp [bind_eq_ok, lift, bind_ok] at done
        obtain ⟨_, _, ⟨_, _⟩, _, done⟩ := done
        split at done
        · simp [bind_eq_ok] at done
        · simp [bind_eq_ok] at done
      · rename_i hzero
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
        have hsp0 : sp.val = 0 := by change ¬ (0 < sp.val) at hzero; omega
        exact ⟨hp0, fun hnum hhead hreach hne =>
          hdone hnum (fun cur => by simp [hsp0]) hhead hreach hne⟩
    · rintro ⟨p', postn', clk', stk', sp'⟩ step
      simp only [ssa.verify.dom_intervals_loop1.body] at step
      split at step
      · rename_i hspGt
        simp only [bind_eq_ok, lift, bind_ok] at step
        obtain ⟨idx, idxSub, ⟨topNode, cur⟩, topRead, step⟩ := step
        have hidxVal : idx.val = sp.val - 1 := child_sub idxSub
        have hidxLt : idx.val < stk.val.length := by
          have : sp.val ≤ stk.val.length := hspLe
          have : 0 < sp.val := hspGt
          omega
        have htopAt : stk.val[idx.val]? = some (topNode, cur) := by
          obtain ⟨hIn, hAt⟩ := vidx_ok _ _ _ topRead
          rw [List.getElem?_eq_getElem hIn, ← hAt]
        have htakeTop : stk.val.take sp.val = stk.val.take idx.val ++ [(topNode, cur)] := by
          have : sp.val = idx.val + 1 := by
            have : 0 < sp.val := hspGt
            omega
          rw [this, List.take_succ_eq_append_getElem hidxLt, (List.getElem?_eq_some_iff.mp htopAt).2]
        have htopInv := hstk topNode cur (by rw [htakeTop]; simp)
        change (if (cur != ssa.verify.NONE) = true then _ else _) = _ at step
        split at step
        · rename_i hcurNe
          have hcurNe' : cur ≠ ssa.verify.NONE := by simpa using hcurNe
          obtain ⟨nextSibVal, nextRead, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨⟨stored, _⟩, stkBack⟩, stkMut, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨⟨_, preBack⟩, preMut, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨clk1, clk1Ok, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨stkIn, stkEq, rfl⟩ := vidx_mut_ok _ _ _ _ stkMut
          obtain ⟨_, topEq⟩ := vidx_ok _ _ _ topRead
          have hstored : stored = topNode := (Prod.mk.inj (stkEq.trans topEq.symm)).1
          subst stored
          obtain ⟨preIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ preMut
          have hnextAt : computed.nextSib.val[cur.val]? = some nextSibVal := by
            simpa [cast_usize] using child_vec_read nextRead
          have hcurLt : cur.val < count.val := (htopInv.2.1 hcurNe').1
          have hcurNe0 : cur ≠ 0#u32 := (htopInv.2.1 hcurNe').2
          have hclkNe : clk ≠ opt.cfg.NONE := by
            intro eq
            have := add1_u32 clk1Ok
            have maxV : opt.cfg.NONE.val = 2 ^ 32 - 1 := by simp [opt.cfg.NONE, U32.rMax]
            have hlt : clk1.val < 2 ^ 32 := clk1.bv.isLt
            rw [eq, maxV] at this
            omega
          -- Simplify both push branches uniformly into `pOut, stkOut`
          obtain ⟨⟨pOut, stkOut⟩, pushBranch, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨sp1, sp1Ok, step⟩ := (bind_eq_ok _ _ _).mp step
          have hstepEq := ControlFlow.cont.inj (Result.ok_injective step)
          simp only [Prod.mk.injEq] at hstepEq
          obtain ⟨hp1', hpost1', hclk1', hstk1', hsp1'⟩ := hstepEq
          subst p' postn' clk' stk' sp'
          have hsp1 := add1_ok _ _ sp1Ok
          have hstk1Take : (stk.val.set idx.val (topNode, nextSibVal)).take sp.val =
              stk.val.take idx.val ++ [(topNode, nextSibVal)] := by
            rw [show sp.val = idx.val + 1 by have : 0 < sp.val := hspGt; omega,
              List.take_succ_eq_append_getElem (by simpa using stkIn),
              List.take_set_of_le (le_refl _)]
            simp
          have hbranch : ∃ (fc : U32),
              computed.firstChild.val[cur.val]? = some fc ∧
              pOut = p.set (UScalar.cast .Usize cur) clk ∧
              sp1.val ≤ stkOut.val.length ∧
              stkOut.val.take sp1.val = stk.val.take idx.val ++ [(topNode, nextSibVal), (cur, fc)] := by
            split at pushBranch
            · rename_i hltLen
              obtain ⟨fc, fcRead, pushBranch⟩ := (bind_eq_ok _ _ _).mp pushBranch
              obtain ⟨⟨_, stkBack2⟩, stkMut2, pushEq⟩ := (bind_eq_ok _ _ _).mp pushBranch
              obtain ⟨hpO, hsO⟩ := Prod.mk.inj (Result.ok_injective pushEq)
              subst pOut stkOut
              obtain ⟨s2In, _, rfl⟩ := vidx_mut_ok _ _ _ _ stkMut2
              refine ⟨fc, by simpa [cast_usize] using child_vec_read fcRead, rfl, ?_, ?_⟩
              · rw [alloc.vec.Vec.set_val_eq, List.length_set, hsp1]
                exact hltLen
              · rw [alloc.vec.Vec.set_val_eq, hsp1,
                  List.take_succ_eq_append_getElem (by simpa using s2In),
                  List.take_set_of_le (le_refl _),
                  List.getElem_set_self, alloc.vec.Vec.set_val_eq, hstk1Take]
                simp [List.append_assoc]
            · rename_i hgeLen
              obtain ⟨fc, fcRead, pushBranch⟩ := (bind_eq_ok _ _ _).mp pushBranch
              obtain ⟨stkP, stkPOk, pushEq⟩ := (bind_eq_ok _ _ _).mp pushBranch
              obtain ⟨hpO, hsO⟩ := Prod.mk.inj (Result.ok_injective pushEq)
              subst pOut stkOut
              have hlenEq : sp.val = (stk.set idx (topNode, nextSibVal)).val.length := by
                have := Nat.le_of_not_gt (by simpa using hgeLen)
                simp [alloc.vec.Vec.set_val_eq] at this ⊢; omega
              have hpVal := push_ok _ _ _ stkPOk
              have full : stk.val.set idx.val (topNode, nextSibVal) =
                  stk.val.take idx.val ++ [(topNode, nextSibVal)] := by
                have h := hstk1Take
                rw [hlenEq, alloc.vec.Vec.set_val_eq, List.take_length] at h
                exact h
              refine ⟨fc, by simpa [cast_usize] using child_vec_read fcRead, rfl, ?_, ?_⟩
              · rw [hpVal, List.length_append, List.length_singleton, hsp1, hlenEq]
              · rw [hpVal, hsp1, hlenEq, List.take_of_length_le (by simp),
                  alloc.vec.Vec.set_val_eq, full]
                simp [List.append_assoc]
          obtain ⟨fc, hfcAt, hpEq, hspLe', htake'⟩ := hbranch
          subst hpEq
          refine ⟨hspLe', by simp [alloc.vec.Vec.set_val_eq, hpLen], ?_, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (by
              intro eq; exact hcurNe0 (UScalar.eq_of_val_eq (by simpa using eq)))]
            exact hp0
          · intro u uCur hu
            rw [htake', List.mem_append] at hu
            rcases hu with huOld | huNew
            · obtain ⟨h1, h2, h3, h4⟩ := hstk u uCur (by rw [htakeTop]; exact List.mem_append_left _ huOld)
              exact ⟨h1, h2, set_numbered_mono preIn hclkNe h3, fun hh hr hc =>
                (h4 hh hr hc).imp_right (set_numbered_mono preIn hclkNe)⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at huNew
              rcases huNew with heq | heq
              · have ⟨huEq, hcurEq⟩ := Prod.mk.inj heq
                subst u uCur
                refine ⟨htopInv.1, ?_, set_numbered_mono preIn hclkNe htopInv.2.2.1, ?_⟩
                · intro hne'
                  obtain ⟨_, _, _, _, hne0, hlt⟩ := lc.nextSound hcurLt hnextAt hne'
                  exact ⟨hlt, hne0⟩
                · intro head child hhead hreach hne'
                  rcases htopInv.2.2.2 hhead hreach hne' with hfromCur | hnum
                  · rcases Relation.ReflTransGen.cases_head hfromCur with rfl | ⟨mid, hstep, hrest⟩
                    · exact Or.inr ⟨clk, by
                        rw [alloc.vec.Vec.set_val_eq, cast_usize,
                          List.getElem?_set_self (by simpa only [cast_usize] using preIn)], hclkNe⟩
                    · have hmidEq : mid = nextSibVal := Option.some.inj (hstep.1.symm.trans hnextAt)
                      rw [hmidEq] at hrest
                      exact Or.inl hrest
                  · exact Or.inr (set_numbered_mono preIn hclkNe hnum)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                refine ⟨hcurLt, fun hne' => by
                  obtain ⟨_, _, hne0, hlt⟩ := lc.firstSound hcurLt hfcAt hne'
                  exact ⟨hlt, hne0⟩,
                  ⟨clk, by
                    rw [alloc.vec.Vec.set_val_eq, cast_usize,
                      List.getElem?_set_self (by simpa only [cast_usize] using preIn)], hclkNe⟩, ?_⟩
                intro head child hhead hreach _
                have := Option.some.inj (hhead.symm.trans hfcAt)
                subst head
                exact Or.inl hreach
          · intro u head child hnum hnotStk hhead hreach hne'
            have hnumOld : ∃ l, NumberedAt p u l := by
              by_cases hu : u.val = cur.val
              · exact (hnotStk fc (by rw [htake']; simp [UScalar.eq_of_val_eq hu])).elim
              · obtain ⟨l, hl, hlNe⟩ := hnum
                rw [alloc.vec.Vec.set_val_eq, cast_usize, List.getElem?_set_ne (Ne.symm hu)] at hl
                exact ⟨l, hl, hlNe⟩
            have hnotOld : ∀ c, (u, c) ∉ stk.val.take sp.val := by
              intro c hc
              rw [htakeTop, List.mem_append, List.mem_singleton] at hc
              rcases hc with hc | hc
              · exact hnotStk c (by rw [htake']; exact List.mem_append_left _ hc)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
                exact hnotStk nextSibVal (by rw [htake']; simp)
            exact set_numbered_mono preIn hclkNe (hdone hnumOld hnotOld hhead hreach hne')
        · rename_i hcurEq
          have hcurNone : cur = ssa.verify.NONE := UScalar.eq_of_val_eq (by simpa using hcurEq)
          obtain ⟨⟨_, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨clk1, clk1Ok, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
            Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          refine ⟨by omega, hpLen, hp0, ?_, ?_⟩
          · intro u uCur hu
            exact hstk u uCur (by rw [htakeTop]; exact List.mem_append_left _ hu)
          · intro u head child hnum hnotStk hhead hreach hne'
            by_cases huTop : u = topNode
            · subst huTop
              rcases htopInv.2.2.2 hhead hreach hne' with hfromNone | hchildNum
              · rcases Relation.ReflTransGen.cases_head hfromNone with rfl | ⟨_, hstep, _⟩
                · exact (hne' hcurNone).elim
                · exact (hstep.2 hcurNone).elim
              · exact hchildNum
            · apply hdone hnum _ hhead hreach hne'
              intro c hc
              rw [htakeTop, List.mem_append, List.mem_singleton] at hc
              rcases hc with hc | hc
              · exact hnotStk c hc
              · exact huTop (Prod.mk.inj hc).1
      · simp at step
  let reachable (n : U32) := Relation.ReflTransGen (CsrSuccessor g.sstart.deref g.slist.deref) 0#u32 n
  have ranked (n : U32) (reached : reachable n) :
      ∃ rank, rank < computed.postorder.val.length ∧
        computed.postorder.val[computed.postorder.val.length - 1 - rank]? = some n := by
    have member := (computed.postorder_reachability.2.2 n).mpr reached
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp found).1
    refine ⟨computed.postorder.val.length - 1 - index, by omega, ?_⟩
    have rank : computed.postorder.val.length - 1 - (computed.postorder.val.length - 1 - index) = index := by omega
    rwa [rank]
  have every (rank : Nat) : ∀ n, reachable n → rank < computed.postorder.val.length →
      computed.postorder.val[computed.postorder.val.length - 1 - rank]? = some n →
      ∃ label, NumberedAt pre n label := by
    induction rank using Nat.strong_induction_on with
    | ind rank ih =>
      intro n reached inside read
      by_cases root : n = 0#u32
      · subst n
        exact ⟨0#u32, hclosed.1, by simp [opt.cfg.NONE, U32.rMax]⟩
      · have called : n ∈ computed.postorder.val := List.mem_of_getElem? read
        obtain ⟨parent, link, valid⟩ := (computed.assigned_parents trans fits).2.1 n called
        have present := path_visits reached (computed.parent_dominates trans fits (Relation.ReflTransGen.tail .refl link))
        obtain ⟨earlier, early, atParent⟩ := ranked parent present
        have ordered := ((computed.assigned_parents trans fits).2.2.2 link valid).1 root
        rw [rank_at computed fits inside read, rank_at computed fits early atParent] at ordered
        obtain ⟨label, parentNumbered⟩ := ih earlier ordered parent present early atParent
        have hnLt : n.val < count.val := by
          obtain ⟨initial, allocated, ranked⟩ := computed.ranked
          have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
            count ssa.verify.NONE rfl
          rw [allocated] at spec
          have initialContents := (WP.spec_ok initial).mp spec
          obtain ⟨size, _, _, indexed⟩ := production_reverse_indices computed.postorder_nodup ranked
          have tableSize : rpoIdx.val.length = count.val := by
            rw [size, initialContents, List.resize_length]
          have stored := indexed rank (by simpa using inside) n (by simpa using read)
          cases lookup : rpoIdx.val[n.val]? with
          | none => simp [lookup] at stored
          | some _ =>
            have inside := (List.getElem?_eq_some_iff.mp lookup).1
            omega
        have hnPos : 1 ≤ n.val := by
          by_contra h0
          have hn0 : n.val = 0 := by omega
          exact root (UScalar.eq_of_val_eq (by simpa using hn0))
        have hpNeN : parent ≠ n := by
          intro eq
          have h1 := rank_at computed fits inside read
          have h2 := rank_at computed fits early atParent
          rw [eq] at h2
          omega
        have hnNeNone : n ≠ ssa.verify.NONE := by
          intro eq; have := congrArg UScalar.val eq
          have : ssa.verify.NONE.val = opt.cfg.NONE.val := by simp [ssa.verify.NONE, opt.cfg.NONE]
          omega
        obtain ⟨head, hhead, hreach⟩ :=
          linked_children_complete fits childInitVal childInitVal childrenRun hnPos hnLt link
            (by simpa only [ssa.verify.NONE, opt.cfg.NONE] using valid) hpNeN
        exact hclosed.2 ⟨label, parentNumbered⟩ hhead hreach hnNeNone
  obtain ⟨rank, inside, read⟩ := ranked node path
  exact every rank node path inside read

end BeamcProofs.Opt.Extracted.FactDominatorReach
