import BeamcProofs.Opt.FullPassSound.Gvn.Parents

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

private abbrev U32Vec := alloc.vec.Vec Std.U32

/-- Production child rows record every assigned non-entry rank and every
stored child has a corresponding rank. -/
structure ProductionChildRows (post parents offsets children : U32Vec) (count : Nat) : Prop where
  sound : ∀ {parent child first stop : Std.U32} {slot : Nat}, parent.val < count →
    offsets.val[parent.val]? = some first → offsets.val[parent.val + 1]? = some stop →
    first.val ≤ slot → slot < stop.val → children.val[slot]? = some child →
    ∃ rank, 1 ≤ rank ∧ rank < post.val.length ∧
      post.val[post.val.length - 1 - rank]? = some child ∧
      ParentEdge parents.deref parent child ∧ parent ≠ opt.cfg.NONE
  complete : ∀ {parent child : Std.U32} {rank : Nat}, 1 ≤ rank → rank < post.val.length →
    post.val[post.val.length - 1 - rank]? = some child →
    ParentEdge parents.deref parent child → parent ≠ opt.cfg.NONE → parent.val < count →
    ∃ first stop : Std.U32, offsets.val[parent.val]? = some first ∧
      offsets.val[parent.val + 1]? = some stop ∧
      ∃ slot, first.val ≤ slot ∧ slot < stop.val ∧ children.val[slot]? = some child

/-- Every non-`NONE` entry in `first_child` and `next_sib` encodes a genuine
dominator-tree parent→child edge with `child ≠ 0`, `child ≠ parent`, and
strictly valid indices `< count`. -/
structure LinkedChildren (idom : Slice Std.U32) (firstChild nextSib : U32Vec) (count : Nat) : Prop where
  firstLen : firstChild.val.length = count
  nextLen : nextSib.val.length = count
  firstSound : ∀ {parent child : Std.U32}, parent.val < count →
    firstChild.val[parent.val]? = some child → child ≠ ssa.verify.NONE →
    ParentEdge idom parent child ∧ parent ≠ ssa.verify.NONE ∧ child ≠ 0#u32 ∧ child.val < count
  nextSound : ∀ {prev child : Std.U32}, prev.val < count →
    nextSib.val[prev.val]? = some child → child ≠ ssa.verify.NONE →
    ∃ parent : Std.U32,
      ParentEdge idom parent prev ∧ ParentEdge idom parent child ∧
      parent ≠ ssa.verify.NONE ∧ child ≠ 0#u32 ∧ child.val < count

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

/-- `ssa.verify.dom_intervals_loop0` constructs a sound singly-linked child
representation of the dominator tree rooted at node 0. -/
theorem production_linked_children {idom : Slice Std.U32}
    {initFirst initNext firstChild nextSib : U32Vec} {count : Std.Usize}
    (fits : count.val ≤ opt.cfg.NONE.val)
    (initFirstVal : initFirst.val = List.replicate count.val ssa.verify.NONE)
    (initNextVal : initNext.val = List.replicate count.val ssa.verify.NONE)
    (run : ssa.verify.dom_intervals_loop0 idom initFirst initNext count =
      ok (firstChild, nextSib)) :
    LinkedChildren idom firstChild nextSib count.val := by
  let inv (fc ns : U32Vec) (v : Std.Usize) :=
    v.val ≤ count.val ∧ LinkedChildren idom fc ns count.val
  have initInv : inv initFirst initNext count := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [initFirstVal, List.length_replicate]
    · rw [initNextVal, List.length_replicate]
    · intro p c hp hc hne
      rw [initFirstVal, List.getElem?_replicate, ite_eq_left hp] at hc
      exact (hne (Option.some.inj hc.symm)).elim
    · intro prev c hp hc hne
      rw [initNextVal, List.getElem?_replicate, ite_eq_left hp] at hc
      exact (hne (Option.some.inj hc.symm)).elim
  unfold ssa.verify.dom_intervals_loop0 at run
  refine Extracted.loop_partial _
    (fun (fc, ns, v) => inv fc ns v)
    (fun (fc, ns) => LinkedChildren idom fc ns count.val)
    ?_ _ initInv _ run
  rintro ⟨fc, ns, v⟩ ⟨hvLe, hlc⟩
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
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      exact hlc
  · rintro ⟨fc', ns', v'⟩ step
    simp only [ssa.verify.dom_intervals_loop0.body] at step
    split at step
    · rename_i hvGt
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨v1, v1Sub, p, pRead, step⟩ := step
      have v1Val : v1.val = v.val - 1 := child_sub v1Sub
      have v1Pos : 0 < v1.val := by change 1 < v.val at hvGt; omega
      have v1Lt : v1.val < count.val := by omega
      have pAt : idom.val[v1.val]? = some p := by
        obtain ⟨inside, atIdx⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ pRead
        rw [List.getElem?_eq_getElem inside, ← atIdx]
      by_cases hpNone : p = ssa.verify.NONE
      · simp only [hpNone, bne_self_eq_false, Bool.false_eq_true, ite_false] at step
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        exact ⟨by omega, hlc⟩
      · have hpLive : (p != ssa.verify.NONE) = true := by
          simpa using (fun eq => hpNone (UScalar.eq_of_val_eq eq) : p.val ≠ ssa.verify.NONE.val)
        simp only [hpLive, ite_true] at step
        by_cases hpSelf : UScalar.cast .Usize p = v1
        · simp only [hpSelf, bne_self_eq_false, Bool.false_eq_true, ite_false] at step
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          exact ⟨by omega, hlc⟩
        · have hpNe : (UScalar.cast .Usize p != v1) = true := by
            simpa using (fun eq => hpSelf (UScalar.eq_of_val_eq eq) : (UScalar.cast .Usize p).val ≠ v1.val)
          simp only [hpNe, ite_true, bind_eq_ok, lift, bind_ok] at step
          obtain ⟨oldHead, oldHeadRead, ⟨_, nsPut⟩, nsMut, step⟩ := step
          obtain ⟨nsIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ nsMut
          obtain ⟨⟨_, fcPut⟩, fcMut, finalStep⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨fcIn, _, rfl⟩ := vidx_mut_ok _ _ _ _ fcMut
          have heq := ControlFlow.cont.inj (Result.ok_injective finalStep)
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hfc, hns, hv⟩ := heq
          subst fc' ns' v'
          let v1u := UScalar.cast .U32 v1
          have v1uVal : v1u.val = v1.val := by
            dsimp only [v1u]
            simp only [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
            have : opt.cfg.NONE.val = 2 ^ 32 - 1 := by unfold opt.cfg.NONE core.num.U32.MAX; rfl
            exact Nat.mod_eq_of_lt (by omega)
          have v1uNeZero : v1u ≠ 0#u32 := by
            intro eq; have := congrArg UScalar.val eq; simp [v1uVal] at this; omega
          have pIdx : (UScalar.cast .Usize p).val = p.val := cast_usize p
          have pLt : p.val < count.val := by simpa [pIdx, hlc.firstLen] using fcIn
          have fcWrite : (fc.set (UScalar.cast .Usize p) v1u).val = fc.val.set p.val v1u := by
            rw [alloc.vec.Vec.set_val_eq, pIdx]
          have nsWrite : (ns.set v1 oldHead).val = ns.val.set v1.val oldHead := by
            rw [alloc.vec.Vec.set_val_eq]
          have oldHeadAt : fc.val[p.val]? = some oldHead := by
            simpa [pIdx] using child_vec_read oldHeadRead
          have edgeV1 : ParentEdge idom p v1u := by
            simpa [ParentEdge, v1uVal] using pAt
          refine ⟨by omega, ?_, ?_, ?_, ?_⟩
          · rw [fcWrite, List.length_set, hlc.firstLen]
          · rw [nsWrite, List.length_set, hlc.nextLen]
          · intro par ch hpar hch hne
            rw [fcWrite] at hch
            by_cases eq : p.val = par.val
            · have hparEq : par = p := UScalar.eq_of_val_eq eq.symm
              rw [eq, List.getElem?_set_self (hlc.firstLen ▸ (eq ▸ pLt))] at hch
              obtain rfl := Option.some.inj hch
              exact ⟨hparEq ▸ edgeV1, hparEq ▸ hpNone, v1uNeZero, v1uVal ▸ v1Lt⟩
            · rw [List.getElem?_set_ne eq] at hch
              exact hlc.firstSound hpar hch hne
          · intro prev ch hprev hch hne
            rw [nsWrite] at hch
            by_cases eq : v1.val = prev.val
            · have hprevEq : prev = v1u := UScalar.eq_of_val_eq (by rw [v1uVal, eq])
              rw [eq, List.getElem?_set_self (hlc.nextLen ▸ (eq ▸ v1Lt))] at hch
              obtain rfl := Option.some.inj hch
              obtain ⟨ec, ep, cz, cl⟩ := hlc.firstSound pLt oldHeadAt hne
              exact ⟨p, hprevEq ▸ edgeV1, ec, ep, cz, cl⟩
            · rw [List.getElem?_set_ne eq] at hch
              exact hlc.nextSound hprev hch hne
    · simp at step

/-- Every non-`NONE` child edge produced by `DominatorComputation` links a parent
to a strictly lower-rank non-entry child in the dominator tree. -/
theorem DominatorComputation.linked_children {g count idom rpoIdx pre last}
    (run : DominatorComputation g count idom rpoIdx pre last)
    (fits : count.val ≤ opt.cfg.NONE.val) :
    LinkedChildren idom.deref run.firstChild run.nextSib count.val := by
  obtain ⟨init, allocOk, built⟩ := run.children
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    count ssa.verify.NONE rfl
  rw [allocOk] at spec
  have initVal : init.val = List.replicate count.val ssa.verify.NONE := by
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize]
      using (WP.spec_ok init).mp spec
  exact production_linked_children fits initVal initVal built

end BeamcProofs.Opt.FullPassSound.Gvn
