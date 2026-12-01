/-
`beamc_core::mach` exception-freedom analysis (`compute_nothrow`, `nothrow_summary`,
`compute_nothrow_from_summaries`): soundness and exact equivalence, proved directly on the
Aeneas extraction in `BeamcCore/Nothrow/Funs.lean`.
-/
import BeamcCore.Opt.Funs

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcCore.Opt.NothrowProofs
open BeamcCore.Opt

/-! ## Generic `Result` / `Vec` helpers -/

theorem spec_iff_ok {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    cases m with
    | ret v => exact ⟨v, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

theorem vidx {α} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  have := (spec_iff_ok _ _).1 (alloc.vec.Vec.index_usize_spec v i h)
  obtain ⟨x, hx, rfl⟩ := this
  simpa using hx

theorem sidx {α} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := (spec_iff_ok _ _).1 (Slice.index_usize_spec v i h)
  exact hx

theorem vidx_mut {α} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  have := alloc.vec.Vec.index_mut_usize_spec v i h
  rw [spec_iff_ok] at this
  obtain ⟨⟨x, b⟩, hx, hp⟩ := this
  simp [WP.uncurry'] at hp
  obtain ⟨rfl, rfl⟩ := hp
  simpa using hx

theorem uadd {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  (spec_iff_ok _ _).1 (UScalar.add_spec h)


theorem iteT {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem iteF {α} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

theorem usucc (k : Usize) (h : k.val < Usize.max) : ∃ z : Usize, k + 1#usize = ok z ∧ z.val = k.val + 1 := by
  obtain ⟨z, hz, hv⟩ := uadd k 1#usize (by scalar_tac)
  exact ⟨z, hz, by simpa using hv⟩

theorem vis_irrel {α} (e : RustEffect.Input) (k k' : RustEffect.Output e → Result α) :
    Result.vis e k = Result.vis e k' := by
  cases e
  congr
  funext x
  exact PEmpty.elim x

theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

theorem push_ok {α} (v : alloc.vec.Vec α) (x : α) (w : alloc.vec.Vec α) (h : alloc.vec.Vec.push v x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; subst h; simp
  · simp at h

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem cast_usize_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp

/-! ## The summary model -/

/-- A direct call to `c` is exception-free under `nt` (`c < n ∧ nt[c]`). -/
def cgood (n : Nat) (nt : List Bool) (c : Std.U32) : Bool :=
  decide (c.val < n) && nt.getD c.val false

/-- `function_nothrow` as read off a `NothrowSummary`. -/
def fnOK (n : Nat) (nt : List Bool) (s : mach.NothrowSummary) : Bool :=
  s.local && s.callees.val.all (cgood n nt)

theorem instr_nothrow_call (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (hn : nt.val.length = nf.val) d (c : ssa.FuncId) a b :
    mach.instr_nothrow nf nt f (.CallDirect d c a b) = ok (cgood nf.val nt.val c) := by
  simp only [mach.instr_nothrow, lift, bind_ok, cgood]
  by_cases h : (c : Std.U32).val < nf.val
  · have h1 : UScalar.cast .Usize c < nf := by scalar_tac
    rw [iteT h1, sidx _ _ (by simp; omega)]
    have hc : c.val < nt.val.length := by omega
    simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  · have h1 : ¬ UScalar.cast .Usize c < nf := by scalar_tac
    rw [iteF h1]; simp [h]

theorem term_nothrow_tail (nf : Std.Usize) (nt : Slice Bool)
    (hn : nt.val.length = nf.val) (c : ssa.FuncId) a :
    mach.term_nothrow nf nt (.TailCallDirect c a) = ok (cgood nf.val nt.val c) := by
  simp only [mach.term_nothrow, lift, bind_ok, cgood]
  by_cases h : (c : Std.U32).val < nf.val
  · have h1 : UScalar.cast .Usize c < nf := by scalar_tac
    rw [iteT h1, sidx _ _ (by simp; omega)]
    have hc : c.val < nt.val.length := by omega
    simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  · have h1 : ¬ UScalar.cast .Usize c < nf := by scalar_tac
    rw [iteF h1]; simp [h]

/-- Every non-call instruction: `instr_nothrow` is `instr_nothrow_local`. -/
theorem instr_nothrow_noncall (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (i : ssa.SsaInstr) (hi : ∀ d c a b, i ≠ .CallDirect d c a b) :
    mach.instr_nothrow nf nt f i = mach.instr_nothrow_local f i := by
  cases i <;> first | rfl | exact absurd rfl (hi _ _ _ _)

/-! ## Blocks: the extracted loops as folds -/

/-- One step of `block_nothrow`'s instruction loop. -/
def stepN (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) (acc : Bool)
    (i : ssa.SsaInstr) : Result Bool := do
  let b ← mach.instr_nothrow nf nt f i
  if b then ok acc else ok false

/-- One step of `block_summary`'s instruction loop. -/
def stepS (f : ssa.SsaFunction) (st : alloc.vec.Vec Std.U32 × Bool) (i : ssa.SsaInstr) :
    Result (alloc.vec.Vec Std.U32 × Bool) :=
  match i with
  | .CallDirect _ callee _ _ => do
    let cs ← alloc.vec.Vec.push st.1 callee
    ok (cs, st.2)
  | _ => do
    let b ← mach.instr_nothrow_local f i
    let b1 ← if b then ok st.2 else ok false
    ok (st.1, b1)

theorem block_summary_body_eq (f : ssa.SsaFunction) (blk : ssa.SsaBlock) cs loc (k : Usize) :
    mach.block_summary_loop.body f blk cs loc k =
      if k < alloc.vec.Vec.len blk.instrs then do
        let si ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaInstr) blk.instrs k
        let (cs1, l1) ← stepS f (cs, loc) si
        let k1 ← k + 1#usize
        ok (cont (cs1, l1, k1))
      else ok (done (blk.term, cs, loc)) := by
  unfold mach.block_summary_loop.body
  dsimp only
  by_cases h : k < alloc.vec.Vec.len blk.instrs
  · rw [iteT h, iteT h]
    congr 1
    funext si
    cases si <;> rfl
  · rw [iteF h, iteF h]

theorem block_nothrow_loop_eq (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (blk : ssa.SsaBlock) : ∀ m (k : Usize) okb, blk.instrs.val.length - k.val = m →
    mach.block_nothrow_loop nf nt f blk okb k =
      (do let r ← (blk.instrs.val.drop k.val).foldlM (stepN nf nt f) okb; ok (blk.term, r)) := by
  intro m
  induction m with
  | zero =>
    intro k okb hm
    unfold mach.block_nothrow_loop; rw [loop.eq_1]
    have hd : blk.instrs.val.drop k.val = [] := by simp; omega
    have : ¬ k < alloc.vec.Vec.len blk.instrs := by scalar_tac
    simp only [mach.block_nothrow_loop.body]
    rw [iteF this, hd]
    simp [pure_tc_eq]
  | succ m ih =>
    intro k okb hm
    unfold mach.block_nothrow_loop; rw [loop.eq_1]
    have hlt : k.val < blk.instrs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hd : blk.instrs.val.drop k.val = blk.instrs.val[k.val]'hlt :: blk.instrs.val.drop k1.val := by
      rw [hk1v]; exact List.drop_eq_getElem_cons hlt
    have hc : k < alloc.vec.Vec.len blk.instrs := by scalar_tac
    dsimp only
    rw [mach.block_nothrow_loop.body, iteT hc]
    rw [vidx _ _ hlt, hd]
    simp only [List.foldlM_cons, stepN, hk1, bind_tc_eq, Std.bind_assoc, bind_ok]
    have ih' := fun o => ih k1 o (by omega)
    unfold mach.block_nothrow_loop at ih'
    simp only [ih']

theorem block_summary_loop_eq (f : ssa.SsaFunction) (blk : ssa.SsaBlock) :
    ∀ m (k : Usize) cs loc, blk.instrs.val.length - k.val = m →
    mach.block_summary_loop f blk cs loc k =
      (do let r ← (blk.instrs.val.drop k.val).foldlM (stepS f) (cs, loc); ok (blk.term, r.1, r.2)) := by
  intro m
  induction m with
  | zero =>
    intro k cs loc hm
    unfold mach.block_summary_loop; rw [loop.eq_1]
    have hd : blk.instrs.val.drop k.val = [] := by simp; omega
    have : ¬ k < alloc.vec.Vec.len blk.instrs := by scalar_tac
    dsimp only
    rw [block_summary_body_eq, iteF this, hd]
    simp [pure_tc_eq]
  | succ m ih =>
    intro k cs loc hm
    unfold mach.block_summary_loop; rw [loop.eq_1]
    have hlt : k.val < blk.instrs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hd : blk.instrs.val.drop k.val = blk.instrs.val[k.val]'hlt :: blk.instrs.val.drop k1.val := by
      rw [hk1v]; exact List.drop_eq_getElem_cons hlt
    have hc : k < alloc.vec.Vec.len blk.instrs := by scalar_tac
    dsimp only
    rw [block_summary_body_eq, iteT hc, vidx _ _ hlt, hd]
    simp only [List.foldlM_cons, hk1, bind_tc_eq, Std.bind_assoc, bind_ok]
    have ih' := fun cs loc => ih k1 cs loc (by omega)
    unfold mach.block_summary_loop at ih'
    generalize stepS f (cs, loc) (blk.instrs.val[k.val]'hlt) = r
    cases r with
    | ret p => obtain ⟨c1, l1⟩ := p; simp [ih']
    | vis e k => simp only [bind_vis]; exact vis_irrel _ _ _
    | div => simp

/-! ## Blocks: `block_nothrow` from `block_summary` -/

theorem fold_rel (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (hn : nt.val.length = nf.val) :
    ∀ (l : List ssa.SsaInstr) (cs : alloc.vec.Vec Std.U32) loc okb cs' loc',
    l.foldlM (stepS f) (cs, loc) = ok (cs', loc') →
    ∃ L ds, loc' = (loc && L) ∧ cs'.val = cs.val ++ ds ∧
      l.foldlM (stepN nf nt f) okb = ok (okb && L && ds.all (cgood nf.val nt.val)) := by
  intro l
  induction l with
  | nil =>
    intro cs loc okb cs' loc' h
    simp [pure_tc_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨true, [], by simp, by simp, by simp [pure_tc_eq]⟩
  | cons x xs ih =>
    intro cs loc okb cs' loc' h
    simp only [List.foldlM_cons, bind_tc_eq] at h ⊢
    rw [bind_eq_ok] at h
    obtain ⟨⟨cs1, loc1⟩, h1, h2⟩ := h
    by_cases hx : ∃ d c a b, x = .CallDirect d c a b
    · obtain ⟨d, c, a, b, rfl⟩ := hx
      simp only [stepS] at h1
      rw [bind_eq_ok] at h1
      obtain ⟨cs2, hp, hcs⟩ := h1
      simp at hcs; obtain ⟨rfl, rfl⟩ := hcs
      have hv := push_ok _ _ _ hp
      obtain ⟨L, ds, hL, hds, hf⟩ := ih cs2 loc (okb && cgood nf.val nt.val c) cs' loc' h2
      refine ⟨L, c :: ds, hL, by simp [hds, hv], ?_⟩
      simp only [stepN, instr_nothrow_call nf nt f hn, bind_ok]
      have : (if cgood nf.val nt.val c = true then ok okb else ok false : Result Bool)
          = ok (okb && cgood nf.val nt.val c) := by
        cases cgood nf.val nt.val c <;> simp
      rw [this, bind_ok, hf]
      cases okb <;> cases L <;> simp
    · have hnc : ∀ d c a b, x ≠ .CallDirect d c a b := fun d c a b he => hx ⟨d, c, a, b, he⟩
      have hs : stepS f (cs, loc) x = (do
          let b ← mach.instr_nothrow_local f x
          let b1 ← if b then ok loc else ok false
          ok (cs, b1)) := by
        cases x <;> first | rfl | exact absurd rfl (hnc _ _ _ _)
      rw [hs] at h1
      rw [bind_eq_ok] at h1
      obtain ⟨b, hb, h3⟩ := h1
      have key : cs1 = cs ∧ loc1 = (loc && b) := by
        cases b <;> simp at h3 <;> simp [h3]
      obtain ⟨hc1, hl1⟩ := key
      subst hc1
      obtain ⟨L, ds, hL, hds, hf⟩ := ih cs1 loc1 (okb && b) cs' loc' h2
      refine ⟨b && L, ds, by rw [hL, hl1]; cases loc <;> cases b <;> simp, hds, ?_⟩
      simp only [stepN, instr_nothrow_noncall nf nt f x hnc, hb, bind_ok]
      have : (if b = true then ok okb else ok false : Result Bool) = ok (okb && b) := by
        cases b <;> simp
      rw [this, bind_ok, hf]
      cases okb <;> cases b <;> simp

theorem block_rel (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (hn : nt.val.length = nf.val) (blk : ssa.SsaBlock)
    (cs : alloc.vec.Vec Std.U32) (l : Bool) (cs' : alloc.vec.Vec Std.U32)
    (h : mach.block_summary f blk cs = ok (l, cs')) :
    ∃ ds, cs'.val = cs.val ++ ds ∧
      mach.block_nothrow nf nt f blk = ok (l && ds.all (cgood nf.val nt.val)) := by
  unfold mach.block_summary at h
  rw [block_summary_loop_eq f blk _ 0#usize cs true rfl] at h
  simp only [bind_tc_eq, Std.bind_assoc, bind_ok] at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨cs1, loc⟩, hf, h⟩ := h
  simp only [bind_ok] at h
  have hd0 : (blk.instrs.val.drop (0#usize : Usize).val) = blk.instrs.val := by simp
  rw [hd0] at hf
  obtain ⟨L, ds, hL, hds, hN⟩ := fold_rel nf nt f hn _ cs true true cs1 loc hf
  unfold mach.block_nothrow
  rw [block_nothrow_loop_eq nf nt f blk _ 0#usize true rfl, hd0]
  simp only [bind_tc_eq, Std.bind_assoc, hN, bind_ok]
  simp only [Bool.true_and] at hL ⊢
  subst hL
  cases ht : blk.term with
  | TailCallDirect c a =>
    simp at h
    rw [ht] at h
    simp only [bind_tc_eq] at h
    rw [bind_eq_ok] at h
    obtain ⟨cs2, hp, he⟩ := h
    simp at he; obtain ⟨rfl, rfl⟩ := he
    refine ⟨ds ++ [c], by simp [push_ok _ _ _ hp, hds], ?_⟩
    show (do let b ← mach.term_nothrow nf nt (.TailCallDirect c a); if b = true then ok _ else ok false) = _
    rw [term_nothrow_tail nf nt hn c a]
    simp only [bind_tc_eq, bind_ok]
    simp only [Bool.true_and] at hN
    cases hg : cgood nf.val nt.val c <;> simp [hg]
  | Return _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | Jump _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | Branch _ _ _ _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | Unreachable => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | Raise _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | Switch _ _ _ _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | TailCallApply _ _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | TailCallFun _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩
  | TailCallBif _ _ _ => rw [ht] at h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ds, hds, by simp [mach.term_nothrow]⟩

/-! ## Functions: `function_nothrow` from `nothrow_summary` -/

def stepFB (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) (acc : Bool)
    (blk : ssa.SsaBlock) : Result Bool := do
  let b ← mach.block_nothrow nf nt f blk
  if b then ok acc else ok false

def stepSB (f : ssa.SsaFunction) (st : Bool × alloc.vec.Vec Std.U32) (blk : ssa.SsaBlock) :
    Result (Bool × alloc.vec.Vec Std.U32) := do
  let (b1, cs1) ← mach.block_summary f blk st.2
  let l1 ← if b1 then ok st.1 else ok false
  ok (l1, cs1)

theorem function_nothrow_loop_eq (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) :
    ∀ m (k : Usize) okb, f.blocks.val.length - k.val = m →
    mach.function_nothrow_loop nf nt f okb k = (f.blocks.val.drop k.val).foldlM (stepFB nf nt f) okb := by
  intro m
  induction m with
  | zero =>
    intro k okb hm
    unfold mach.function_nothrow_loop; rw [loop.eq_1]
    have hd : f.blocks.val.drop k.val = [] := by simp; omega
    have : ¬ k < alloc.vec.Vec.len f.blocks := by scalar_tac
    dsimp only
    rw [mach.function_nothrow_loop.body, iteF this, hd]
    simp [pure_tc_eq]
  | succ m ih =>
    intro k okb hm
    unfold mach.function_nothrow_loop; rw [loop.eq_1]
    have hlt : k.val < f.blocks.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hd : f.blocks.val.drop k.val = f.blocks.val[k.val]'hlt :: f.blocks.val.drop k1.val := by
      rw [hk1v]; exact List.drop_eq_getElem_cons hlt
    have hc : k < alloc.vec.Vec.len f.blocks := by scalar_tac
    dsimp only
    rw [mach.function_nothrow_loop.body, iteT hc, vidx _ _ hlt, hd]
    simp only [List.foldlM_cons, stepFB, hk1, bind_tc_eq, Std.bind_assoc, bind_ok]
    have ih' := fun o => ih k1 o (by omega)
    unfold mach.function_nothrow_loop at ih'
    simp only [ih']

theorem nothrow_summary_loop_eq (f : ssa.SsaFunction) :
    ∀ m (k : Usize) loc cs, f.blocks.val.length - k.val = m →
    mach.nothrow_summary_loop f loc cs k = (f.blocks.val.drop k.val).foldlM (stepSB f) (loc, cs) := by
  intro m
  induction m with
  | zero =>
    intro k loc cs hm
    unfold mach.nothrow_summary_loop; rw [loop.eq_1]
    have hd : f.blocks.val.drop k.val = [] := by simp; omega
    have : ¬ k < alloc.vec.Vec.len f.blocks := by scalar_tac
    dsimp only
    rw [mach.nothrow_summary_loop.body, iteF this, hd]
    simp [pure_tc_eq]
  | succ m ih =>
    intro k loc cs hm
    unfold mach.nothrow_summary_loop; rw [loop.eq_1]
    have hlt : k.val < f.blocks.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hd : f.blocks.val.drop k.val = f.blocks.val[k.val]'hlt :: f.blocks.val.drop k1.val := by
      rw [hk1v]; exact List.drop_eq_getElem_cons hlt
    have hc : k < alloc.vec.Vec.len f.blocks := by scalar_tac
    dsimp only
    rw [mach.nothrow_summary_loop.body, iteT hc, vidx _ _ hlt, hd]
    simp only [List.foldlM_cons, stepSB, hk1, bind_tc_eq, Std.bind_assoc, bind_ok]
    have ih' := fun loc cs => ih k1 loc cs (by omega)
    unfold mach.nothrow_summary_loop at ih'
    generalize mach.block_summary f (f.blocks.val[k.val]'hlt) cs = r
    cases r with
    | ret p =>
      obtain ⟨b1, c1⟩ := p
      cases b1 <;> simp [ih']
    | vis e k => simp only [bind_vis]; exact vis_irrel _ _ _
    | div => simp

theorem fold_rel_blocks (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (hn : nt.val.length = nf.val) :
    ∀ (bl : List ssa.SsaBlock) loc (cs : alloc.vec.Vec Std.U32) okb loc' cs',
    bl.foldlM (stepSB f) (loc, cs) = ok (loc', cs') →
    ∃ L ds, loc' = (loc && L) ∧ cs'.val = cs.val ++ ds ∧
      bl.foldlM (stepFB nf nt f) okb = ok (okb && L && ds.all (cgood nf.val nt.val)) := by
  intro bl
  induction bl with
  | nil =>
    intro loc cs okb loc' cs' h
    simp [pure_tc_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨true, [], by simp, by simp, by simp [pure_tc_eq]⟩
  | cons x xs ih =>
    intro loc cs okb loc' cs' h
    simp only [List.foldlM_cons, bind_tc_eq] at h ⊢
    rw [bind_eq_ok] at h
    obtain ⟨⟨loc1, cs1⟩, h1, h2⟩ := h
    simp only [stepSB, bind_tc_eq] at h1
    rw [bind_eq_ok] at h1
    obtain ⟨⟨b1, cs2⟩, hb, h3⟩ := h1
    have key : cs1 = cs2 ∧ loc1 = (loc && b1) := by
      cases b1 <;> simp at h3 <;> simp [h3]
    obtain ⟨rfl, rfl⟩ := key
    obtain ⟨ds1, hds1, hbn⟩ := block_rel nf nt f hn x cs b1 cs1 hb
    obtain ⟨L, ds, hL, hds, hf⟩ := ih (loc && b1) cs1 (okb && (b1 && ds1.all (cgood nf.val nt.val))) loc' cs' h2
    refine ⟨b1 && L, ds1 ++ ds, by rw [hL]; cases loc <;> cases b1 <;> simp, by simp [hds, hds1], ?_⟩
    simp only [stepFB, hbn, bind_tc_eq, bind_ok]
    have : (if (b1 && ds1.all (cgood nf.val nt.val)) = true then ok okb else ok false : Result Bool)
        = ok (okb && (b1 && ds1.all (cgood nf.val nt.val))) := by
      cases (b1 && ds1.all (cgood nf.val nt.val)) <;> simp
    rw [this, bind_ok, hf]
    simp only [List.all_append]
    cases okb <;> cases b1 <;> cases L <;> simp

/-- **Summary agreement.** Whenever `nothrow_summary f` succeeds, `function_nothrow` under any
`nt` of the program's length is exactly `fnOK` of that summary. -/
theorem function_nothrow_of_summary (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (hn : nt.val.length = nf.val) (s : mach.NothrowSummary)
    (hs : mach.nothrow_summary f = ok s) :
    mach.function_nothrow nf nt f = ok (fnOK nf.val nt.val s) := by
  unfold mach.nothrow_summary at hs
  rw [nothrow_summary_loop_eq f _ 0#usize true _ rfl] at hs
  rw [bind_eq_ok] at hs
  obtain ⟨⟨loc, cs⟩, hf, he⟩ := hs
  change ok ({«local» := loc, callees := cs} : mach.NothrowSummary) = ok s at he
  simp at he; subst he
  have hd0 : (f.blocks.val.drop (0#usize : Usize).val) = f.blocks.val := by simp
  rw [hd0] at hf
  obtain ⟨L, ds, hL, hds, hN⟩ := fold_rel_blocks nf nt f hn _ true _ true loc cs hf
  unfold mach.function_nothrow
  rw [function_nothrow_loop_eq nf nt f _ 0#usize true rfl, hd0, hN]
  simp only [Bool.true_and] at hL
  subst hL
  simp [fnOK, hds]

/-! ## The greatest-fixpoint specification -/

/-- Summary used past the end of a summary list (never read under `sums.length = n`). -/
def dflt : mach.NothrowSummary := { «local» := true, callees := alloc.vec.Vec.new _ }

/-- `S` is a post-fixpoint of the exception-freedom functional: every function marked in `S`
cannot raise on its own and calls only functions inside the program that are marked in `S`. -/
def Postfix (sums : List mach.NothrowSummary) (S : List Bool) : Prop :=
  S.length = sums.length ∧ ∀ i, i < sums.length → S.getD i false = true →
    fnOK sums.length S (sums.getD i dflt) = true

/-- `nt` is the greatest post-fixpoint (the greatest fixpoint, pointwise). -/
def IsGfp (sums : List mach.NothrowSummary) (nt : List Bool) : Prop :=
  Postfix sums nt ∧ ∀ S, Postfix sums S → ∀ i, S.getD i false = true → nt.getD i false = true

def Le (S T : List Bool) : Prop := ∀ i, S.getD i false = true → T.getD i false = true

theorem cgood_mono {n S T} (h : Le S T) (c : Std.U32) : cgood n S c = true → cgood n T c = true := by
  simp only [cgood, Bool.and_eq_true, decide_eq_true_eq]
  exact fun ⟨h1, h2⟩ => ⟨h1, h _ h2⟩

theorem fnOK_mono {n S T} (h : Le S T) (s : mach.NothrowSummary) : fnOK n S s = true → fnOK n T s = true := by
  simp only [fnOK, Bool.and_eq_true, List.all_eq_true]
  exact fun ⟨h1, h2⟩ => ⟨h1, fun c hc => cgood_mono h c (h2 c hc)⟩

/-- The greatest post-fixpoint is unique. -/
theorem IsGfp.unique {sums a b} (ha : IsGfp sums a) (hb : IsGfp sums b) : a = b := by
  apply List.ext_getElem (by rw [ha.1.1, hb.1.1])
  intro i h1 h2
  have e1 := ha.2 b hb.1 i
  have e2 := hb.2 a ha.1 i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at e1 e2
  cases h : a[i] <;> cases h' : b[i] <;> simp_all

/-! ## `compute_nothrow` -/

/-- One Gauss–Seidel step of `compute_nothrow`'s inner loop. -/
def roundStep (sums : List mach.NothrowSummary) (st : List Bool × Bool) (i : Nat) : List Bool × Bool :=
  if st.1.getD i false && !fnOK sums.length st.1 (sums.getD i dflt) then (st.1.set i false, true) else st

theorem round_loop {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt))
    (hfunc : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val]) (nn : Usize)
    (hnn : nn.val = fns.length) :
    ∀ m (i : Usize) (nt : alloc.vec.Vec Bool) ch, fns.length - i.val = m →
      i.val ≤ fns.length → nt.val.length = fns.length →
      ∃ w ch', mach.compute_nothrow_in_loop0_loop0 inst fs nn nt ch i = ok (w, ch') ∧
        (w.val, ch') = (List.range' i.val (fns.length - i.val)).foldl (roundStep sums) (nt.val, ch) := by
  intro m
  induction m with
  | zero =>
    intro i nt ch hm hi hnt
    refine ⟨nt, ch, ?_, by rw [hm]; simp⟩
    unfold mach.compute_nothrow_in_loop0_loop0; rw [loop.eq_1]
    have : ¬ i < nn := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_in_loop0_loop0.body, iteF this]
    simp
  | succ m ih =>
    intro i nt ch hm hi hnt
    unfold mach.compute_nothrow_in_loop0_loop0; rw [loop.eq_1]
    have hlt : i.val < fns.length := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < nn := by scalar_tac
    have hr : List.range' i.val (fns.length - i.val)
        = i.val :: List.range' i1.val (fns.length - i1.val) := by
      rw [hi1v, show fns.length - i.val = (fns.length - (i.val + 1)) + 1 by omega]
      rfl
    dsimp only
    rw [mach.compute_nothrow_in_loop0_loop0.body, iteT hc, vidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    rw [hr, List.foldl_cons]
    have ih' := fun nt ch hnt => ih i1 nt ch (by omega) (by omega) hnt
    unfold mach.compute_nothrow_in_loop0_loop0 at ih'
    have hget : nt.val[i.val]? = some (nt.val[i.val]'(by omega)) :=
      List.getElem?_eq_getElem (show i.val < nt.val.length by omega)
    by_cases hb : nt.val[i.val]'(by omega) = true
    · rw [iteT hb]
      try simp only [bind_tc_eq, bind_ok]
      rw [hfunc i hlt, bind_ok]
      have hfn := function_nothrow_of_summary nn (alloc.vec.Vec.deref nt) _ (by rw [deref_val, hnt, hnn]) _ (hsum i.val hlt)
      rw [hfn, hnn]
      simp only [bind_ok, alloc.vec.Vec.deref]
      by_cases hf : fnOK fns.length nt.val (sums.getD i.val dflt) = true
      · have hf' := hf
        simp only [List.getD_eq_getElem?_getD] at hf'
        simp only [Slice.from_val, hf] at *
        rw [iteT (by simp [hf])]
        simp only [bind_ok, hi1]
        obtain ⟨w, ch', hw, he⟩ := ih' nt ch hnt
        refine ⟨w, ch', by simpa using hw, ?_⟩
        rw [he]; congr 1
        simp [roundStep, hget, hb, hf', hlen]
      · have hf' := hf
        simp only [List.getD_eq_getElem?_getD] at hf'
        simp only [Slice.from_val] at *
        rw [iteF (by simpa using hf), vidx_mut _ _ (by omega)]
        simp only [bind_ok, hi1]
        obtain ⟨w, ch', hw, he⟩ := ih' (alloc.vec.Vec.set nt i false) true (by simp [hnt])
        refine ⟨w, ch', by simpa using hw, ?_⟩
        rw [he]; congr 1
        simp [roundStep, hget, hb, hlen, hf', alloc.vec.Vec.set_val_eq]
    · rw [iteF hb]
      simp only [bind_ok, hi1]
      obtain ⟨w, ch', hw, he⟩ := ih' nt ch hnt
      refine ⟨w, ch', by simpa using hw, ?_⟩
      rw [he]; congr 1
      simp [roundStep, hget, hb]

theorem getD_set_self (l : List Bool) (i : Nat) : (l.set i false).getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> simp

theorem getD_set_ne (l : List Bool) (i j : Nat) (h : j ≠ i) : (l.set i false).getD j false = l.getD j false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem Le.set (S T : List Bool) (i : Nat) (h : Le S T) (hi : S.getD i false = false) : Le S (T.set i false) := by
  intro j hj
  by_cases e : j = i
  · subst e; rw [hi] at hj; exact absurd hj (by simp)
  · rw [getD_set_ne _ _ _ e]; exact h j hj

theorem count_set_lt (l : List Bool) (i : Nat) (h : l.getD i false = true) :
    (l.set i false).count true < l.count true := by
  have hi : i < l.length := by
    by_contra hc; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)] at h
  have hl : l[i] = true := by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp_all
    | succ k =>
      simp only [List.set_cons_succ, List.count_cons]
      have := ih k (by simpa using h) (by simpa using hi) (by simpa using hl)
      omega

theorem count_set_le (l : List Bool) (i : Nat) : (l.set i false).count true ≤ l.count true := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => cases a <;> simp [List.count_cons]
    | succ k => simp only [List.set_cons_succ, List.count_cons]; have := ih k; omega

/-- Facts about one `compute_nothrow` round. -/
theorem round_facts (sums : List mach.NothrowSummary) :
    ∀ (l : List Nat) (nt : List Bool) (ch : Bool),
      let r := l.foldl (roundStep sums) (nt, ch)
      r.1.length = nt.length ∧
      (∀ S, Postfix sums S → Le S nt → Le S r.1) ∧
      (r.2 = false → ch = false ∧ r.1 = nt ∧
        ∀ i ∈ l, nt.getD i false = true → fnOK sums.length nt (sums.getD i dflt) = true) ∧
      (r.2 = true → ch = true ∨ r.1.count true < nt.count true) ∧
      r.1.count true ≤ nt.count true := by
  intro l
  induction l with
  | nil => intro nt ch; simp
  | cons i l ih =>
    intro nt ch
    simp only [List.foldl_cons]
    by_cases hc : (nt.getD i false && !fnOK sums.length nt (sums.getD i dflt)) = true
    · have hst : roundStep sums (nt, ch) i = (nt.set i false, true) := by unfold roundStep; rw [iteT hc]
      rw [hst]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (nt.set i false) true
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      refine ⟨by rw [h1]; simp, ?_, ?_, ?_, ?_⟩
      · intro S hS hle
        apply h2 S hS
        apply Le.set _ _ _ hle
        cases hSi : S.getD i false
        · rfl
        · exfalso
          by_cases hi : i < sums.length
          · have := fnOK_mono hle _ (hS.2 i hi hSi)
            rw [hc.2] at this; exact absurd this (by simp)
          · have : S.getD i false = false := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1]; omega : S.length ≤ i)]
            rw [this] at hSi; exact absurd hSi (by simp)
      · intro h; have := (h3 h).1; simp at this
      · intro _; right
        have := count_set_lt nt i hc.1
        omega
      · have := count_set_lt nt i hc.1; omega
    · have hst : roundStep sums (nt, ch) i = (nt, ch) := by unfold roundStep; rw [iteF hc]
      rw [hst]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih nt ch
      refine ⟨h1, h2, ?_, h4, h5⟩
      intro h
      obtain ⟨e1, e2, e3⟩ := h3 h
      refine ⟨e1, e2, ?_⟩
      intro j hj hjt
      rcases List.mem_cons.1 hj with rfl | hj
      · simp only [Bool.and_eq_true, Bool.not_eq_true', not_and] at hc
        cases hh : fnOK sums.length nt (sums.getD j dflt)
        · exact absurd hh (hc hjt)
        · rfl
      · exact e3 j hj hjt

theorem count_le_length (l : List Bool) : l.count true ≤ l.length := List.count_le_length

theorem outer_loop {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt))
    (hfunc : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val]) (nn : Usize)
    (hnn : nn.val = fns.length) (hsmall : fns.length < Usize.max) :
    ∀ m (rounds : Usize) (nt : alloc.vec.Vec Bool) (changed : Bool),
      fns.length + 1 - rounds.val = m →
      nt.val.length = fns.length →
      (∀ S, Postfix sums S → Le S nt.val) →
      (changed = false → Postfix sums nt.val) →
      (changed = true → nt.val.count true + rounds.val ≤ fns.length) →
      ∃ w, mach.compute_nothrow_in_loop0 inst fs nn nt changed rounds = ok w ∧ IsGfp sums w.val := by
  intro m
  induction m with
  | zero =>
    intro rounds nt changed hm hnt hle hpf hcnt
    cases changed with
    | false =>
      refine ⟨nt, ?_, hpf rfl, hle⟩
      unfold mach.compute_nothrow_in_loop0; rw [loop.eq_1]
      dsimp only
      rw [mach.compute_nothrow_in_loop0.body]
      simp
    | true =>
      have := hcnt rfl; omega
  | succ m ih =>
    intro rounds nt changed hm hnt hle hpf hcnt
    cases changed with
    | false =>
      refine ⟨nt, ?_, hpf rfl, hle⟩
      unfold mach.compute_nothrow_in_loop0; rw [loop.eq_1]
      dsimp only
      rw [mach.compute_nothrow_in_loop0.body]
      simp
    | true =>
      unfold mach.compute_nothrow_in_loop0; rw [loop.eq_1]
      dsimp only
      rw [mach.compute_nothrow_in_loop0.body]
      have hr : rounds ≤ nn := by scalar_tac
      obtain ⟨r1, hr1, hr1v⟩ := usucc rounds (by scalar_tac)
      obtain ⟨w, ch', hw, he⟩ := round_loop inst fs fns sums hlen hsum hfunc nn hnn _ 0#usize nt false rfl (by simp) hnt
      simp only [↓reduceIte, iteT hr, bind_tc_eq, hw, bind_ok, hr1]
      have ih' := ih r1 w ch' (by omega)
      unfold mach.compute_nothrow_in_loop0 at ih'
      dsimp only at ih'
      have hrange : List.range' (0#usize : Usize).val (fns.length - (0#usize : Usize).val)
          = List.range' 0 fns.length := by simp
      rw [hrange] at he
      obtain ⟨f1, f2, f3, f4, f5⟩ := round_facts sums (List.range' 0 fns.length) nt.val false
      rw [← he] at f1 f2 f3 f4 f5
      simp only at f1 f2 f3 f4 f5
      obtain ⟨w1, hw1, hg⟩ := ih' (by rw [f1, hnt]) (fun S hS => f2 S hS (hle S hS)) (by
          intro hc
          obtain ⟨-, e2, e3⟩ := f3 hc
          rw [e2]
          exact ⟨by rw [hnt, hlen], fun i hi hit => e3 i (by simp; omega) hit⟩) (by
          intro hc
          rcases f4 hc with h | h
          · simp at h
          · have := hcnt rfl; omega)
      simp only [uncurry_apply_pair, bind_ok]
      exact ⟨w1, hw1, hg⟩

theorem resize_ok {T} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (n : Usize) (x : T)
    (hc : inst.clone x = ok x) :
    ∃ w, alloc.vec.Vec.resize inst v n x = ok w ∧ w.val = v.val.resize n.val x :=
  (spec_iff_ok _ _).1 (alloc.vec.Vec.resize_spec inst v n x hc)

theorem getD_replicate_true (n i : Nat) (h : i < n) : (List.replicate n true).getD i false = true := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, h]

/-- **`compute_nothrow` computes the greatest fixpoint.** Given the per-function summaries
(`nothrow_summary` succeeds on every function), the extracted `compute_nothrow` terminates
and returns the greatest post-fixpoint of the exception-freedom functional. -/
theorem compute_nothrow_isGfp {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt))
    (nn : Usize) (hcount : inst.func_count fs = ok nn) (hnn : nn.val = fns.length)
    (hfunc : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val])
    (hsmall : fns.length < Usize.max) :
    ∃ nt, mach.compute_nothrow_in inst fs = ok nt ∧ IsGfp sums nt.val := by
  unfold mach.compute_nothrow_in
  rw [hcount, bind_ok]
  obtain ⟨w, hw, hwv⟩ := resize_ok core.clone.CloneBool (alloc.vec.Vec.new Bool) nn true rfl
  simp only [hw, bind_tc_eq, bind_ok]
  have hwv' : w.val = List.replicate fns.length true := by
    rw [hwv, ← hnn]; simp [List.resize]
  apply outer_loop inst fs fns sums hlen hsum hfunc nn hnn hsmall _ 0#usize w true rfl
  · rw [hwv']; simp
  · intro S hS i hi
    have : i < fns.length := by
      by_contra hc
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1, hlen]; omega : S.length ≤ i)] at hi
    rw [hwv']; exact getD_replicate_true _ _ this
  · intro h; simp at h
  · intro _; rw [hwv']; simp [List.count_replicate]

/-! ## `compute_nothrow_from_summaries` -/

section FromSummaries
variable (ss : List mach.NothrowSummary)

/-- Callees of function `i` (as naturals). -/
def cl (i : Nat) : List Nat := (ss.getD i dflt).callees.val.map (·.val)

/-- Prefix sum `f 0 + … + f (i-1)`. -/
def R (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => R f i + f i

/-- Edges into `c` from rows `< i`, plus from the first `k` callees of row `i`. -/
def pc (i k c : Nat) : Nat := R (fun i' => (cl ss i').count c) i + ((cl ss i).take k).count c

/-- In-degree of `c` (edges from all `n` rows). -/
def cnt (n c : Nat) : Nat := R (fun i => (cl ss i).count c) n

/-- Start of `c`'s caller slice. -/
def start (n c : Nat) : Nat := R (cnt ss n) c

/-- Total number of callee entries. -/
def tot (n : Nat) : Nat := R (fun i => (cl ss i).length) n

end FromSummaries

theorem R_mono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) : R f i ≤ R f j := by
  induction j with
  | zero => simp at h; subst h; rfl
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (by omega); simp only [R]; omega
    · subst h; rfl

theorem R_le (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) (n : Nat) : R f n ≤ R g n := by
  induction n with
  | zero => simp [R]
  | succ n ih => simp only [R]; have := h n; omega

theorem R_add_le (f : Nat → Nat) (i j : Nat) (h : i < j) : R f i + f i ≤ R f j := by
  have := R_mono f (show i + 1 ≤ j by omega); simpa [R] using this

theorem count_le_len (l : List Nat) (c : Nat) : l.count c ≤ l.length := List.count_le_length

theorem pc_le_tot (ss : List mach.NothrowSummary) (n i k c : Nat) (hi : i < n) :
    pc ss i k c ≤ tot ss n := by
  unfold pc tot
  have h1 : R (fun i' => (cl ss i').count c) i ≤ R (fun i => (cl ss i).length) i :=
    R_le _ _ (fun _ => count_le_len _ _) i
  have h2 : ((cl ss i).take k).count c ≤ (cl ss i).length :=
    le_trans (count_le_len _ _) (by simp)
  have h3 := R_add_le (fun i => (cl ss i).length) i n hi
  omega

theorem pc_succ (ss : List mach.NothrowSummary) (i k c : Nat) (hk : k < (cl ss i).length) :
    pc ss i (k + 1) c = pc ss i k c + (if (cl ss i)[k] = c then 1 else 0) := by
  unfold pc
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.count_append,
    List.count_singleton]
  by_cases h : (cl ss i)[k] = c
  · simp [h]; omega
  · simp [h]

theorem pc_full (ss : List mach.NothrowSummary) (i c : Nat) :
    pc ss i (cl ss i).length c = pc ss (i + 1) 0 c := by
  simp [pc, R]

theorem pc_zero_eq (ss : List mach.NothrowSummary) (n c : Nat) : pc ss n 0 c = cnt ss n c := by
  simp [pc, cnt]

/-- Value of a `u32` vector entry (0 out of range). -/
def dv (v : alloc.vec.Vec Std.U32) (j : Nat) : Nat := (v.val.getD j 0#u32).val

theorem dv_eq (v : alloc.vec.Vec Std.U32) (j : Nat) (h : j < v.val.length) : dv v j = (v.val[j]'h).val := by
  simp [dv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem dv_set (v : alloc.vec.Vec Std.U32) (j : Usize) (x : Std.U32) (j' : Nat) :
    dv (alloc.vec.Vec.set v j x) j' = if j' = j.val ∧ j.val < v.val.length then x.val else dv v j' := by
  simp only [dv, alloc.vec.Vec.set_val_eq, List.getD_eq_getElem?_getD]
  by_cases h : j' = j.val
  · subst h
    by_cases h2 : j.val < v.val.length
    · simp [List.getElem?_set_self h2, h2]
    · simp [h2, List.getElem?_eq_none (show v.val.length ≤ j.val by omega)]
  · simp [h, List.getElem?_set_ne (Ne.symm h)]

theorem cl_eq (ss : List mach.NothrowSummary) (i : Nat) (h : i < ss.length) :
    cl ss i = (ss[i]'h).callees.val.map (·.val) := by
  simp [cl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Phase 1, inner loop: counting the in-range callees of one row into `deg[c+1]`. -/
theorem p1_inner (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) (i : Nat) (hi : i < n.val) (cs : alloc.vec.Vec Std.U32)
    (hcs : cl sums.val i = cs.val.map (·.val)) :
    ∀ m (k : Usize) (deg : alloc.vec.Vec Std.U32), cs.val.length - k.val = m → k.val ≤ cs.val.length →
      deg.val.length = n.val + 1 → dv deg 0 = 0 → (∀ c < n.val, dv deg (c + 1) = pc sums.val i k.val c) →
      ∃ deg', mach.compute_nothrow_from_summaries_loop0_loop0 n deg cs k = ok deg' ∧
        deg'.val.length = n.val + 1 ∧ dv deg' 0 = 0 ∧
        ∀ c < n.val, dv deg' (c + 1) = pc sums.val (i + 1) 0 c := by
  have hlen : (cl sums.val i).length = cs.val.length := by rw [hcs]; simp
  intro m
  induction m with
  | zero =>
    intro k deg hm hk hd h0 hpc
    refine ⟨deg, ?_, hd, h0, fun c hc => by rw [hpc c hc, show k.val = (cl sums.val i).length by omega, pc_full]⟩
    unfold mach.compute_nothrow_from_summaries_loop0_loop0; rw [loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cs := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0_loop0.body, iteF this]
    simp
  | succ m ih =>
    intro k deg hm hk hd h0 hpc
    unfold mach.compute_nothrow_from_summaries_loop0_loop0; rw [loop.eq_1]
    have hlt : k.val < cs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hc : k < alloc.vec.Vec.len cs := by scalar_tac
    have hx : (cl sums.val i)[k.val]'(by omega) = (cs.val[k.val]'hlt).val := by simp [hcs]
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0_loop0.body, iteT hc, vidx _ _ hlt]
    simp only [bind_tc_eq, bind_ok, lift]
    have ih' := fun deg => ih k1 deg (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop0_loop0 at ih'
    by_cases hcn : UScalar.cast .Usize (cs.val[k.val]'hlt) < n
    · have hcv : (cs.val[k.val]'hlt).val < n.val := by scalar_tac
      obtain ⟨c1, hc1, hc1v⟩ := usucc (UScalar.cast .Usize (cs.val[k.val]'hlt)) (by scalar_tac)
      have hc1v' : c1.val = (cs.val[k.val]'hlt).val + 1 := by simpa using hc1v
      rw [iteT hcn, hc1, bind_ok, vidx_mut _ _ (by omega), bind_ok]
      have hcur : (deg.val[c1.val]'(by omega)).val = pc sums.val i k.val (cs.val[k.val]'hlt).val := by
        rw [← dv_eq, hc1v']; exact hpc _ hcv
      have hbound := pc_le_tot sums.val n.val i (k.val + 1) (cs.val[k.val]'hlt).val hi
      rw [pc_succ _ _ _ _ (by omega), hx] at hbound
      simp only [↓reduceIte] at hbound
      obtain ⟨v1, hv1, hv1v⟩ := uadd (deg.val[c1.val]'(by omega)) 1#u32 (by simp; omega)
      simp only [uncurry_apply_pair, hv1, bind_ok, hk1]
      obtain ⟨deg', h1, h2, h3, h4⟩ := ih' (alloc.vec.Vec.set deg c1 v1) (by simp [alloc.vec.Vec.set_val_eq, hd])
        (by rw [dv_set, iteF (by omega)]; exact h0)
        (by
          intro c hc
          rw [dv_set, hk1v, pc_succ _ _ _ _ (by omega), hx]
          by_cases e : c = (cs.val[k.val]'hlt).val
          · subst e
            rw [iteT ⟨by omega, by omega⟩, hv1v, hcur, iteT rfl]; simp
          · rw [iteF (by omega), iteF (Ne.symm e)]; simp [hpc c hc])
      exact ⟨deg', h1, h2, h3, h4⟩
    · rw [iteF hcn]
      simp only [bind_ok, hk1]
      have hcv : ¬ (cs.val[k.val]'hlt).val < n.val := by scalar_tac
      obtain ⟨deg', h1, h2, h3, h4⟩ := ih' deg hd h0 (by
          intro c hc
          rw [hk1v, pc_succ _ _ _ _ (by omega), hx, hpc c hc]
          rw [iteF (by omega)]; rfl)
      exact ⟨deg', h1, h2, h3, h4⟩

/-- Phase 1, outer loop: `deg[c+1]` is the in-degree of `c`. -/
theorem p1_outer (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) :
    ∀ m (i : Usize) (deg : alloc.vec.Vec Std.U32), n.val - i.val = m → i.val ≤ n.val →
      deg.val.length = n.val + 1 → dv deg 0 = 0 → (∀ c < n.val, dv deg (c + 1) = pc sums.val i.val 0 c) →
      ∃ deg', mach.compute_nothrow_from_summaries_loop0 sums n deg i = ok deg' ∧
        deg'.val.length = n.val + 1 ∧ dv deg' 0 = 0 ∧ ∀ c < n.val, dv deg' (c + 1) = cnt sums.val n.val c := by
  intro m
  induction m with
  | zero =>
    intro i deg hm hi hd h0 hpc
    refine ⟨deg, ?_, hd, h0, fun c hc => by rw [hpc c hc, show i.val = n.val by omega, pc_zero_eq]⟩
    unfold mach.compute_nothrow_from_summaries_loop0; rw [loop.eq_1]
    have : ¬ i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0.body, iteF this]
    simp
  | succ m ih =>
    intro i deg hm hi hd h0 hpc
    unfold mach.compute_nothrow_from_summaries_loop0; rw [loop.eq_1]
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop0.body, iteT hc, sidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    obtain ⟨deg1, e1, e2, e3, e4⟩ := p1_inner sums n hn hE i.val hlt (sums.val[i.val]'(by omega)).callees
      (cl_eq _ _ _) _ 0#usize deg rfl (by simp) hd h0 (by
        intro c hc'; rw [hpc c hc']; simp [pc])
    rw [e1, bind_ok, hi1, bind_ok]
    have ih' := ih i1 deg1 (by omega) (by omega) e2 e3 (by rw [hi1v]; exact e4)
    unfold mach.compute_nothrow_from_summaries_loop0 at ih'
    simpa using ih'

theorem countP_lt_succ (l : List Nat) (c : Nat) :
    l.countP (· < c + 1) = l.countP (· < c) + l.count c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.count_cons, ih, beq_iff_eq, decide_eq_true_eq]
    by_cases h1 : a < c
    · simp [h1, show a < c + 1 by omega, show a ≠ c by omega]; omega
    · by_cases h2 : a = c
      · subst h2; simp; omega
      · simp [h1, h2, show ¬ a < c + 1 by omega]

theorem R_countP (l : List Nat) (c : Nat) : R (fun c' => l.count c') c = l.countP (· < c) := by
  induction c with
  | zero => simp [R]
  | succ c ih => simp only [R, ih, countP_lt_succ]

theorem R_swap (f : Nat → Nat → Nat) (n c : Nat) :
    R (fun c' => R (fun i => f i c') n) c = R (fun i => R (fun c' => f i c') c) n := by
  induction c with
  | zero => simp [R]; induction n with
    | zero => rfl
    | succ n ih => simp [R, ih]
  | succ c ih =>
    simp only [R, ih]
    clear ih
    induction n with
    | zero => simp [R]
    | succ n ih => simp only [R]; omega

theorem start_le_tot (ss : List mach.NothrowSummary) (n c : Nat) : start ss n c ≤ tot ss n := by
  unfold start cnt tot
  rw [R_swap (fun i c' => (cl ss i).count c')]
  apply R_le
  intro i
  rw [R_countP]
  exact List.countP_le_length

theorem start_succ (ss : List mach.NothrowSummary) (n c : Nat) : start ss n (c + 1) = start ss n c + cnt ss n c := rfl

/-- Phase 2: exclusive prefix sums, `deg[c] = start c`. -/
theorem p2 (ss : List mach.NothrowSummary) (n : Usize) (hE : tot ss n.val ≤ U32.max) (hsmall : n.val < Usize.max) :
    ∀ m (c : Usize) (deg : alloc.vec.Vec Std.U32), n.val - c.val = m → c.val ≤ n.val →
      deg.val.length = n.val + 1 → (∀ j ≤ c.val, dv deg j = start ss n.val j) →
      (∀ j, c.val < j → j ≤ n.val → dv deg j = cnt ss n.val (j - 1)) →
      ∃ deg', mach.compute_nothrow_from_summaries_loop1 n deg c = ok deg' ∧
        deg'.val.length = n.val + 1 ∧ ∀ j ≤ n.val, dv deg' j = start ss n.val j := by
  intro m
  induction m with
  | zero =>
    intro c deg hm hc hd hlo hhi
    refine ⟨deg, ?_, hd, fun j hj => hlo j (by omega)⟩
    unfold mach.compute_nothrow_from_summaries_loop1; rw [loop.eq_1]
    have : ¬ c < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop1.body, iteF this]
    simp
  | succ m ih =>
    intro c deg hm hc hd hlo hhi
    unfold mach.compute_nothrow_from_summaries_loop1; rw [loop.eq_1]
    have hlt : c.val < n.val := by omega
    obtain ⟨c1, hc1, hc1v⟩ := usucc c (by scalar_tac)
    have hcc : c < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop1.body, iteT hcc, vidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok, hc1]
    rw [vidx_mut _ _ (by omega)]
    simp only [bind_ok, uncurry_apply_pair]
    have e1 : (deg.val[c.val]'(by omega)).val = start ss n.val c.val := by rw [← dv_eq]; exact hlo _ le_rfl
    have e2 : (deg.val[c1.val]'(by omega)).val = cnt ss n.val c.val := by
      rw [← dv_eq, hhi _ (by omega) (by omega)]; congr 1; omega
    have hb := start_le_tot ss n.val (c.val + 1)
    rw [start_succ] at hb
    obtain ⟨v, hv, hvv⟩ := uadd (deg.val[c1.val]'(by omega)) (deg.val[c.val]'(by omega)) (by simp; omega)
    rw [hv, bind_ok]
    have ih' := ih c1 (alloc.vec.Vec.set deg c1 v) (by omega) (by omega) (by simp [alloc.vec.Vec.set_val_eq, hd])
      (by
        intro j hj
        rw [dv_set]
        by_cases e : j = c1.val
        · rw [iteT ⟨e, by omega⟩, hvv, e1, e2, e, hc1v, start_succ]; omega
        · rw [iteF (fun h => e h.1)]; exact hlo j (by omega))
      (by
        intro j hj1 hj2
        rw [dv_set, iteF (fun h => by omega)]
        exact hhi j (by omega) hj2)
    unfold mach.compute_nothrow_from_summaries_loop1 at ih'
    simpa using ih'

theorem cast_val {src : UScalarTy} (tgt : UScalarTy) (x : UScalar src) (h : x.val ≤ UScalar.max tgt) :
    (UScalar.cast tgt x).val = x.val := by
  obtain ⟨y, hy, hv⟩ := (spec_iff_ok _ _).1 (UScalar.cast_inBounds_spec tgt x h)
  simp [lift] at hy; subst hy; exact hv

theorem start_mono (ss : List mach.NothrowSummary) (n : Nat) {a b : Nat} (h : a ≤ b) :
    start ss n a ≤ start ss n b := R_mono _ h

theorem pc_le_cnt (ss : List mach.NothrowSummary) (n i k c : Nat) (hi : i < n) :
    pc ss i k c ≤ cnt ss n c := by
  have h1 : ((cl ss i).take k).count c ≤ (cl ss i).count c := (List.take_sublist _ _).count_le _
  have h2 := R_mono (fun i' => (cl ss i').count c) (show i + 1 ≤ n by omega)
  simp only [pc, cnt, R] at h2 ⊢
  omega

/-- Caller slots of distinct `(c, j)` never collide. -/
theorem slot_ne (ss : List mach.NothrowSummary) (n c c' j j' : Nat)
    (hj : j < cnt ss n c) (hj' : j' < cnt ss n c') (hne : ¬ (c = c' ∧ j = j')) :
    start ss n c + j ≠ start ss n c' + j' := by
  rcases Nat.lt_trichotomy c c' with h | h | h
  · have := start_mono ss n (show c + 1 ≤ c' by omega)
    rw [start_succ] at this; omega
  · subst h; omega
  · have := start_mono ss n (show c' + 1 ≤ c by omega)
    rw [start_succ] at this; omega

/-- Invariant of phase 3 (filling the reverse call graph) after the edges of rows `< i` and the
first `k` callees of row `i`. -/
def P3 (ss : List mach.NothrowSummary) (n i k : Nat) (fill callers : alloc.vec.Vec Std.U32) : Prop :=
  fill.val.length = n ∧ callers.val.length = start ss n n ∧
  (∀ c < n, dv fill c = pc ss i k c) ∧
  (∀ c < n, ∀ j < dv fill c, dv callers (start ss n c + j) < n ∧ c ∈ cl ss (dv callers (start ss n c + j))) ∧
  (∀ g c, c < n → (g < i ∧ c ∈ cl ss g ∨ g = i ∧ c ∈ (cl ss i).take k) →
    ∃ j < dv fill c, dv callers (start ss n c + j) = g)

theorem p3_inner (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) (hsmall : n.val < U32.max)
    (deg : alloc.vec.Vec Std.U32) (hd : deg.val.length = n.val + 1)
    (hdeg : ∀ j ≤ n.val, dv deg j = start sums.val n.val j)
    (i : Usize) (hi : i.val < n.val) (cs : alloc.vec.Vec Std.U32) (hcs : cl sums.val i.val = cs.val.map (·.val)) :
    ∀ m (k : Usize) fill callers, cs.val.length - k.val = m → k.val ≤ cs.val.length →
      P3 sums.val n.val i.val k.val fill callers →
      ∃ fill' callers', mach.compute_nothrow_from_summaries_loop2_loop0 n deg i fill callers cs k
          = ok (fill', callers') ∧ P3 sums.val n.val (i.val + 1) 0 fill' callers' := by
  have hlen : (cl sums.val i.val).length = cs.val.length := by rw [hcs]; simp
  intro m
  induction m with
  | zero =>
    intro k fill callers hm hk hP
    refine ⟨fill, callers, ?_, ?_⟩
    · unfold mach.compute_nothrow_from_summaries_loop2_loop0; rw [loop.eq_1]
      have : ¬ k < alloc.vec.Vec.len cs := by scalar_tac
      dsimp only
      rw [mach.compute_nothrow_from_summaries_loop2_loop0.body, iteF this]
      simp
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hP
      have hk' : k.val = (cl sums.val i.val).length := by omega
      refine ⟨h1, h2, fun c hc => by rw [h3 c hc, hk', pc_full], h4, ?_⟩
      intro g c hc hg
      apply h5 g c hc
      rcases hg with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · by_cases e : g = i.val
        · subst e; right; exact ⟨rfl, by rw [hk', List.take_length]; exact hg2⟩
        · left; exact ⟨by omega, hg2⟩
      · simp at hg2
  | succ m ih =>
    intro k fill callers hm hk hP
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP
    unfold mach.compute_nothrow_from_summaries_loop2_loop0; rw [loop.eq_1]
    have hlt : k.val < cs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hc : k < alloc.vec.Vec.len cs := by scalar_tac
    have hx : (cl sums.val i.val)[k.val]'(by omega) = (cs.val[k.val]'hlt).val := by simp [hcs]
    have htake : (cl sums.val i.val).take (k.val + 1) = (cl sums.val i.val).take k.val ++ [(cs.val[k.val]'hlt).val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hx]; rfl
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop2_loop0.body, iteT hc, vidx _ _ hlt]
    simp only [bind_tc_eq, bind_ok, lift]
    have ih' := fun fill callers => ih k1 fill callers (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop2_loop0 at ih'
    dsimp only at ih'
    simp only [hk1v] at ih'
    set x := cs.val[k.val]'hlt with hxdef
    by_cases hcn : UScalar.cast .Usize x < n
    · have hcv : x.val < n.val := by scalar_tac
      have hcast : (UScalar.cast .Usize x).val = x.val := by simp
      rw [iteT hcn, vidx _ _ (by rw [hcast]; omega), vidx _ _ (by rw [hcast]; omega), bind_ok, bind_ok]
      have ed : (deg.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)).val = start sums.val n.val x.val := by
        rw [← dv_eq, hcast]; exact hdeg _ (by omega)
      have ef : (fill.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)).val = pc sums.val i.val k.val x.val := by
        rw [← dv_eq, hcast]; exact h3 _ hcv
      have hpc1 := pc_le_cnt sums.val n.val i.val (k.val + 1) x.val hi
      rw [pc_succ _ _ _ _ (by omega), hx] at hpc1
      simp only [↓reduceIte] at hpc1
      have hst := start_le_tot sums.val n.val (x.val + 1)
      rw [start_succ] at hst
      have hstn := start_mono sums.val n.val (show x.val + 1 ≤ n.val by omega)
      rw [start_succ] at hstn
      obtain ⟨s5, hs5, hs5v⟩ := uadd (deg.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega))
        (fill.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)) (by rw [ed, ef]; simp; omega)
      rw [hs5, bind_ok]
      have hs6 : (UScalar.cast .Usize s5).val = start sums.val n.val x.val + pc sums.val i.val k.val x.val := by
        rw [cast_val _ _ (by scalar_tac), hs5v, ed, ef]
      rw [vidx_mut _ _ (by rw [hs6]; omega), bind_ok]
      simp only [uncurry_apply_pair]
      rw [vidx_mut _ _ (by rw [hcast]; omega), bind_ok]
      simp only [uncurry_apply_pair]
      have hi7 : (UScalar.cast .U32 i).val = i.val := cast_val _ _ (by simp; omega)
      obtain ⟨f9, hf9, hf9v⟩ := uadd (fill.val[(UScalar.cast .Usize x).val]'(by rw [hcast]; omega)) 1#u32 (by rw [ef]; simp; omega)
      rw [hf9, bind_ok]
      simp only [bind_ok, hk1]
      set s6 := UScalar.cast .Usize s5
      set cx := UScalar.cast .Usize x
      have hfill' : ∀ c < n.val, dv (alloc.vec.Vec.set fill cx f9) c = pc sums.val i.val (k.val + 1) c := by
        intro c hc'
        rw [dv_set, pc_succ _ _ _ _ (by omega), hx]
        by_cases e : c = x.val
        · subst e; rw [iteT ⟨hcast.symm, by rw [hcast]; omega⟩, hf9v, ef]; simp
        · rw [iteF (fun h => e (by rw [h.1, hcast])), iteF (Ne.symm e), h3 c hc']; simp
      have hcall : ∀ q, dv (alloc.vec.Vec.set callers s6 (UScalar.cast .U32 i)) q =
          if q = start sums.val n.val x.val + pc sums.val i.val k.val x.val then i.val else dv callers q := by
        intro q
        rw [dv_set, hs6]
        by_cases e : q = start sums.val n.val x.val + pc sums.val i.val k.val x.val
        · rw [iteT ⟨e, by omega⟩, iteT e, hi7]
        · rw [iteF (fun h => e h.1), iteF e]
      have hpc_lt : ∀ c < n.val, pc sums.val i.val k.val c ≤ cnt sums.val n.val c :=
        fun c _ => pc_le_cnt _ _ _ _ _ hi
      obtain ⟨fill', callers', e1, e2⟩ := ih' (alloc.vec.Vec.set fill cx f9) (alloc.vec.Vec.set callers s6 (UScalar.cast .U32 i)) (by
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, h1], by simp [alloc.vec.Vec.set_val_eq, h2], hfill', ?_, ?_⟩
        · intro c hc' j hj
          rw [hfill' c hc'] at hj
          rw [pc_succ _ _ _ _ (by omega), hx] at hj
          by_cases e : c = x.val ∧ j = pc sums.val i.val k.val x.val
          · obtain ⟨rfl, rfl⟩ := e
            rw [hcall, iteT rfl]
            exact ⟨hi, by rw [hcs]; exact List.mem_map.2 ⟨_, List.getElem_mem hlt, rfl⟩⟩
          · have hj' : j < dv fill c := by
              rw [h3 c hc']
              by_cases e' : x.val = c
              · subst e'; simp at hj; omega
              · rw [iteF e'] at hj; simpa using hj
            have hne := slot_ne sums.val n.val c x.val j (pc sums.val i.val k.val x.val)
              (by have := hpc_lt c hc'; rw [h3 c hc'] at hj'; omega) (by omega) (by tauto)
            rw [hcall, iteF hne]
            exact h4 c hc' j hj'
        · intro g c hc' hg
          by_cases e : g = i.val ∧ c = x.val ∧ c ∉ (cl sums.val i.val).take k.val
          · obtain ⟨rfl, rfl, -⟩ := e
            refine ⟨pc sums.val i.val k.val x.val, ?_, by rw [hcall, iteT rfl]⟩
            rw [hfill' _ hc', pc_succ _ _ _ _ (by omega), hx]; simp
          · have hg' : g < i.val ∧ c ∈ cl sums.val g ∨ g = i.val ∧ c ∈ (cl sums.val i.val).take k.val := by
              rcases hg with hg | ⟨rfl, hg⟩
              · exact Or.inl hg
              · right; refine ⟨rfl, ?_⟩
                rw [htake, List.mem_append] at hg
                rcases hg with hg | hg
                · exact hg
                · simp at hg; subst hg; by_contra hh; exact e ⟨rfl, rfl, hh⟩
            obtain ⟨j, hj, hjv⟩ := h5 g c hc' hg'
            have hne := slot_ne sums.val n.val c x.val j (pc sums.val i.val k.val x.val)
              (by have := hpc_lt c hc'; rw [h3 c hc'] at hj; omega) (by omega)
              (by
                rintro ⟨rfl, rfl⟩
                rw [h3 _ hc'] at hj; omega)
            refine ⟨j, ?_, by rw [hcall, iteF hne, hjv]⟩
            rw [hfill' c hc', pc_succ _ _ _ _ (by omega)]; rw [h3 c hc'] at hj; split <;> omega)
      simp only [uncurry_apply_pair, bind_ok]
      exact ⟨fill', callers', e1, e2⟩
    · rw [iteF hcn]
      simp only [bind_ok, hk1]
      have hcv : ¬ x.val < n.val := by scalar_tac
      obtain ⟨fill', callers', e1, e2⟩ := ih' fill callers (by
        refine ⟨h1, h2, ?_, h4, ?_⟩
        · intro c hc'
          rw [h3 c hc', pc_succ _ _ _ _ (by omega), hx, iteF (by omega)]; simp
        · intro g c hc' hg
          apply h5 g c hc'
          rcases hg with hg | ⟨rfl, hg⟩
          · exact Or.inl hg
          · right; refine ⟨rfl, ?_⟩
            rw [htake, List.mem_append] at hg
            rcases hg with hg | hg
            · exact hg
            · simp at hg; omega)
      simp only [uncurry_apply_pair, bind_ok]
      exact ⟨fill', callers', e1, e2⟩

theorem p3_outer (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hE : tot sums.val n.val ≤ U32.max) (hsmall : n.val < U32.max)
    (deg : alloc.vec.Vec Std.U32) (hd : deg.val.length = n.val + 1)
    (hdeg : ∀ j ≤ n.val, dv deg j = start sums.val n.val j) :
    ∀ m (i : Usize) fill callers, n.val - i.val = m → i.val ≤ n.val →
      P3 sums.val n.val i.val 0 fill callers →
      ∃ callers', mach.compute_nothrow_from_summaries_loop2 sums n deg i fill callers = ok callers' ∧
        ∃ fill', P3 sums.val n.val n.val 0 fill' callers' := by
  intro m
  induction m with
  | zero =>
    intro i fill callers hm hi hP
    have e : i.val = n.val := by omega
    rw [e] at hP
    refine ⟨callers, ?_, fill, hP⟩
    unfold mach.compute_nothrow_from_summaries_loop2; rw [loop.eq_1]
    have : ¬ i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop2.body, iteF this]
    simp
  | succ m ih =>
    intro i fill callers hm hi hP
    unfold mach.compute_nothrow_from_summaries_loop2; rw [loop.eq_1]
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop2.body, iteT hc, sidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    obtain ⟨f1, c1, e1, e2⟩ := p3_inner sums n hn hE hsmall deg hd hdeg i hlt _ (cl_eq _ _ _) _ 0#usize fill callers
      rfl (by simp) (by simpa using hP)
    rw [e1, bind_ok]
    simp only [uncurry_apply_pair, hi1, bind_ok]
    have ih' := ih i1 f1 c1 (by omega) (by omega) (by rw [hi1v]; exact e2)
    unfold mach.compute_nothrow_from_summaries_loop2 at ih'
    dsimp only at ih'
    exact ih'

/-- Function `i` raises on its own or calls outside the program (a worklist seed). -/
def raises (ss : List mach.NothrowSummary) (n i : Nat) : Bool :=
  !(ss.getD i dflt).local || (cl ss i).any (fun c => decide (n ≤ c))

theorem p4_inner (n : Usize) (cs : alloc.vec.Vec Std.U32) :
    ∀ m (k : Usize) r, cs.val.length - k.val = m → k.val ≤ cs.val.length →
      mach.compute_nothrow_from_summaries_loop3_loop0 n r cs k
        = ok (r || (cs.val.drop k.val).any (fun c => decide (n.val ≤ c.val))) := by
  intro m
  induction m with
  | zero =>
    intro k r hm hk
    unfold mach.compute_nothrow_from_summaries_loop3_loop0; rw [loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cs := by scalar_tac
    have hd : cs.val.drop k.val = [] := by simp; omega
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3_loop0.body, iteF this, hd]
    simp
  | succ m ih =>
    intro k r hm hk
    unfold mach.compute_nothrow_from_summaries_loop3_loop0; rw [loop.eq_1]
    have hlt : k.val < cs.val.length := by omega
    obtain ⟨k1, hk1, hk1v⟩ := usucc k (by scalar_tac)
    have hc : k < alloc.vec.Vec.len cs := by scalar_tac
    have hd : cs.val.drop k.val = cs.val[k.val]'hlt :: cs.val.drop k1.val := by
      rw [hk1v]; exact List.drop_eq_getElem_cons hlt
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3_loop0.body, iteT hc, vidx _ _ hlt]
    simp only [bind_tc_eq, bind_ok, lift]
    have ih' := fun r => ih k1 r (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop3_loop0 at ih'
    dsimp only at ih'
    rw [hd]
    by_cases hge : UScalar.cast .Usize (cs.val[k.val]'hlt) >= n
    · rw [iteT hge, bind_ok, hk1, bind_ok]
      simp only [bind_ok]
      rw [ih']
      have : n.val ≤ (cs.val[k.val]'hlt).val := by scalar_tac
      simp [this]
    · rw [iteF hge, bind_ok, hk1, bind_ok]
      simp only [bind_ok]
      rw [ih']
      have : ¬ n.val ≤ (cs.val[k.val]'hlt).val := by scalar_tac
      simp [this]

/-- Phase 4 invariant after rows `< i`. -/
def P4 (ss : List mach.NothrowSummary) (n i : Nat) (nt : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32) : Prop :=
  nt.val.length = n ∧
  (∀ j < n, nt.val.getD j false = !(decide (j < i) && raises ss n j)) ∧
  work.val.map (·.val) = (List.range i).filter (raises ss n)

theorem p4_outer (sums : Slice mach.NothrowSummary) (n : Usize) (hn : n.val = sums.val.length)
    (hsmall : n.val < U32.max) :
    ∀ m (i : Usize) nt work, n.val - i.val = m → i.val ≤ n.val → P4 sums.val n.val i.val nt work →
      ∃ nt' work', mach.compute_nothrow_from_summaries_loop3 sums n i nt work = ok (nt', work') ∧
        P4 sums.val n.val n.val nt' work' := by
  intro m
  induction m with
  | zero =>
    intro i nt work hm hi hP
    have e : i.val = n.val := by omega
    rw [e] at hP
    refine ⟨nt, work, ?_, hP⟩
    unfold mach.compute_nothrow_from_summaries_loop3; rw [loop.eq_1]
    have : ¬ i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3.body, iteF this]
    simp
  | succ m ih =>
    intro i nt work hm hi hP
    obtain ⟨h1, h2, h3⟩ := hP
    unfold mach.compute_nothrow_from_summaries_loop3; rw [loop.eq_1]
    have hlt : i.val < n.val := by omega
    obtain ⟨i1, hi1, hi1v⟩ := usucc i (by scalar_tac)
    have hc : i < n := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop3.body, iteT hc, sidx _ _ (by omega)]
    simp only [bind_tc_eq, bind_ok]
    rw [p4_inner n _ _ 0#usize _ rfl (by simp), bind_ok]
    have ih' := fun nt work => ih i1 nt work (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop3 at ih'
    dsimp only at ih'
    have hr : raises sums.val n.val i.val =
        (decide ¬ (sums.val[i.val]'(by omega)).local = true ||
          ((sums.val[i.val]'(by omega)).callees.val.drop (0#usize : Usize).val).any (fun c => decide (n.val ≤ c.val))) := by
      simp [raises, cl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.val < sums.val.length by omega),
        List.any_map, Function.comp_def]
    have hwl : work.val.length ≤ i.val := by
      have := congrArg List.length h3; simp at this; have := List.length_filter_le (raises sums.val n.val) (List.range i.val); simp at this; omega
    rw [← hr]
    by_cases hrs : raises sums.val n.val i.val = true
    · rw [iteT hrs, vidx_mut _ _ (by omega), bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok]
      have hum : U32.max ≤ Usize.max := by scalar_tac
      obtain ⟨w2, hw2, hw2v⟩ := (spec_iff_ok _ _).1 (alloc.vec.Vec.push_spec work (UScalar.cast .U32 i) (by
        omega))
      rw [hw2, bind_ok]
      simp only [bind_ok, hi1, uncurry_apply_pair]
      have hci : (UScalar.cast .U32 i).val = i.val := cast_val _ _ (by simp; omega)
      obtain ⟨nt', work', e1, e2⟩ := ih' (alloc.vec.Vec.set nt i false) w2 (by
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, h1], ?_, ?_⟩
        · intro j hj
          simp only [alloc.vec.Vec.set_val_eq]
          by_cases e : j = i.val
          · subst e; rw [getD_set_self, hi1v]; simp [hrs]
          · rw [getD_set_ne _ _ _ e, h2 j hj, hi1v]
            by_cases e2 : j < i.val
            · simp [e2, show j < i.val + 1 by omega]
            · simp [e2, show ¬ j < i.val + 1 by omega]
        · rw [hw2v, List.map_append, h3, hi1v, List.range_succ, List.filter_append]
          simp [hrs, hci])
      exact ⟨nt', work', e1, e2⟩
    · rw [iteF hrs]
      simp only [bind_ok, hi1, uncurry_apply_pair]
      obtain ⟨nt', work', e1, e2⟩ := ih' nt work (by
        refine ⟨h1, ?_, ?_⟩
        · intro j hj
          rw [h2 j hj, hi1v]
          by_cases e : j = i.val
          · subst e; simp [hrs]
          · by_cases e2 : j < i.val
            · simp [e2, show j < i.val + 1 by omega]
            · simp [e2, show ¬ j < i.val + 1 by omega]
        · rw [h3, hi1v, List.range_succ, List.filter_append]
          simp [hrs])
      exact ⟨nt', work', e1, e2⟩

theorem count_set_true (l : List Bool) (i : Nat) (h : l.getD i false = true) :
    (l.set i false).count true + 1 = l.count true := by
  have hi : i < l.length := by
    by_contra hc; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ i)] at h
  have hl : l[i] = true := by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp at hl; subst hl; simp [List.count_cons]
    | succ k =>
      simp only [List.set_cons_succ, List.count_cons]
      have := ih k (by simpa using h) (by simpa using hi) (by simpa using hl)
      omega

theorem mem_cl (ss : List mach.NothrowSummary) (g f : Nat) :
    f ∈ cl ss g ↔ ∃ c ∈ (ss.getD g dflt).callees.val, c.val = f := by
  simp [cl]

theorem postfix_caller (ss : List mach.NothrowSummary) (S : List Bool) (hS : Postfix ss S) (g f : Nat)
    (hg : g < ss.length) (hf : f ∈ cl ss g) (hSf : S.getD f false = false) : S.getD g false = false := by
  cases h : S.getD g false
  · rfl
  · have := hS.2 g hg h
    simp only [fnOK, Bool.and_eq_true, List.all_eq_true] at this
    obtain ⟨c, hc, rfl⟩ := (mem_cl ss g f).1 hf
    have := this.2 c hc
    simp only [cgood, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [hSf] at this; exact absurd this.2 (by simp)

theorem postfix_raises (ss : List mach.NothrowSummary) (S : List Bool) (hS : Postfix ss S) (i : Nat)
    (hi : i < ss.length) (hr : raises ss ss.length i = true) : S.getD i false = false := by
  cases h : S.getD i false
  · rfl
  · have := hS.2 i hi h
    simp only [fnOK, Bool.and_eq_true, List.all_eq_true] at this
    simp only [raises, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hr
    rcases hr with hr | ⟨c, hc, hcn⟩
    · rw [this.1] at hr; simp at hr
    · obtain ⟨c', hc', rfl⟩ := (mem_cl ss i c).1 hc
      have := this.2 c' hc'
      simp [cgood] at this; omega

def wv (work : alloc.vec.Vec Std.U32) : List Nat := work.val.map (·.val)

/-- Worklist invariant shared by both loops of phase 5. -/
def W5 (ss : List mach.NothrowSummary) (nt : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32) : Prop :=
  nt.val.length = ss.length ∧
  (∀ x ∈ wv work, x < ss.length) ∧
  (∀ g < ss.length, nt.val.getD g false = false ↔ g ∈ wv work) ∧
  work.val.length + nt.val.count true = ss.length ∧
  (∀ S, Postfix ss S → ∀ x ∈ wv work, S.getD x false = false) ∧
  (∀ i < ss.length, raises ss ss.length i = true → nt.val.getD i false = false)

/-- Every caller of a processed worklist entry is marked as raising. -/
def Done5 (ss : List mach.NothrowSummary) (nt : alloc.vec.Vec Bool) (pre : List Nat) : Prop :=
  ∀ f ∈ pre, ∀ g < ss.length, f ∈ cl ss g → nt.val.getD g false = false

theorem Done5.mono (ss : List mach.NothrowSummary) (nt nt' : alloc.vec.Vec Bool) (pre : List Nat)
    (h : Done5 ss nt pre) (hm : ∀ g, nt.val.getD g false = false → nt'.val.getD g false = false) :
    Done5 ss nt' pre := fun f hf g hg hc => hm g (h f hf g hg hc)

theorem getD_eq_getElem_bool (l : List Bool) (i : Nat) (h : i < l.length) : l.getD i false = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem p5_inner (ss : List mach.NothrowSummary) (hsmall : ss.length < U32.max)
    (deg callers : alloc.vec.Vec Std.U32) (hd : deg.val.length = ss.length + 1)
    (hdeg : ∀ j ≤ ss.length, dv deg j = start ss ss.length j)
    (hcl : callers.val.length = start ss ss.length ss.length)
    (hsnd : ∀ c < ss.length, ∀ j < cnt ss ss.length c,
      dv callers (start ss ss.length c + j) < ss.length ∧ c ∈ cl ss (dv callers (start ss ss.length c + j)))
    (f : Usize) (hf : f.val < ss.length) :
    ∀ m (k : Usize) nt work, start ss ss.length f.val + cnt ss ss.length f.val - k.val = m →
      start ss ss.length f.val ≤ k.val → k.val ≤ start ss ss.length f.val + cnt ss ss.length f.val →
      W5 ss nt work → f.val ∈ wv work →
      (∀ j < k.val - start ss ss.length f.val, nt.val.getD (dv callers (start ss ss.length f.val + j)) false = false) →
      ∃ nt' work', mach.compute_nothrow_from_summaries_loop4_loop0 deg callers nt work f k = ok (nt', work') ∧
        W5 ss nt' work' ∧
        (∀ j < cnt ss ss.length f.val, nt'.val.getD (dv callers (start ss ss.length f.val + j)) false = false) ∧
        wv work <+: wv work' ∧ (∀ g, nt.val.getD g false = false → nt'.val.getD g false = false) := by
  have hstn := start_mono ss ss.length (show f.val + 1 ≤ ss.length by omega)
  rw [start_succ] at hstn
  have hum : U32.max ≤ Usize.max := by scalar_tac
  intro m
  induction m with
  | zero =>
    intro k nt work hm hk1 hk2 hW hfw hJ
    refine ⟨nt, work, ?_, hW, fun j hj => hJ j (by omega), List.prefix_refl _, fun _ h => h⟩
    unfold mach.compute_nothrow_from_summaries_loop4_loop0; rw [loop.eq_1]
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop4_loop0.body]
    obtain ⟨f1, hf1, hf1v⟩ := usucc f (by omega)
    rw [hf1, bind_ok, vidx _ _ (by omega), bind_ok]
    have e : (deg.val[f1.val]'(by omega)).val = start ss ss.length f.val + cnt ss ss.length f.val := by
      rw [← dv_eq, hdeg _ (by omega), hf1v, start_succ]
    have : ¬ k < UScalar.cast .Usize (deg.val[f1.val]'(by omega)) := by
      have := cast_val .Usize (deg.val[f1.val]'(by omega)) (by scalar_tac); scalar_tac
    simp only [lift, bind_ok]
    rw [iteF this]
    simp only [bind_ok]
  | succ m ih =>
    intro k nt work hm hk1 hk2 hW hfw hJ
    obtain ⟨W1, W2, W3, W4, W7, W8⟩ := hW
    unfold mach.compute_nothrow_from_summaries_loop4_loop0; rw [loop.eq_1]
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop4_loop0.body]
    obtain ⟨f1, hf1, hf1v⟩ := usucc f (by omega)
    rw [hf1, bind_ok, vidx _ _ (by omega), bind_ok]
    have e : (deg.val[f1.val]'(by omega)).val = start ss ss.length f.val + cnt ss ss.length f.val := by
      rw [← dv_eq, hdeg _ (by omega), hf1v, start_succ]
    have hkl : k < UScalar.cast .Usize (deg.val[f1.val]'(by omega)) := by
      have := cast_val .Usize (deg.val[f1.val]'(by omega)) (by scalar_tac); scalar_tac
    simp only [lift, bind_ok]
    rw [iteT hkl]
    obtain ⟨k1, hk1', hk1v⟩ := usucc k (by scalar_tac)
    have hkc : k.val < callers.val.length := by
      have := start_mono ss ss.length (show f.val + 1 ≤ ss.length by omega)
      rw [start_succ] at this; omega
    rw [vidx _ _ hkc, bind_ok]
    obtain ⟨hgn, hgc⟩ := hsnd f.val hf (k.val - start ss ss.length f.val) (by omega)
    have hk' : start ss ss.length f.val + (k.val - start ss ss.length f.val) = k.val := by omega
    rw [hk', dv_eq _ _ hkc] at hgn hgc
    set g := callers.val[k.val]'hkc with hgdef
    have hcg : (UScalar.cast .Usize g).val = g.val := by simp
    rw [vidx _ _ (by rw [hcg]; omega), bind_ok]
    have ih' := fun nt work => ih k1 nt work (by omega) (by omega) (by omega)
    unfold mach.compute_nothrow_from_summaries_loop4_loop0 at ih'
    dsimp only at ih'
    have hJ' : ∀ nt' : alloc.vec.Vec Bool, nt'.val.getD g.val false = false →
        (∀ g', nt.val.getD g' false = false → nt'.val.getD g' false = false) →
        ∀ j < k1.val - start ss ss.length f.val,
          nt'.val.getD (dv callers (start ss ss.length f.val + j)) false = false := by
      intro nt' hg' hmono j hj
      by_cases e2 : j = k.val - start ss ss.length f.val
      · subst e2; rw [hk', dv_eq _ _ hkc]; exact hg'
      · exact hmono _ (hJ j (by omega))
    by_cases hb : nt.val[(UScalar.cast .Usize g).val]'(by rw [hcg]; omega) = true
    · rw [iteT hb, vidx_mut _ _ (by rw [hcg]; omega), bind_ok]
      simp only [uncurry_apply_pair, lift, bind_ok]
      have hwl : work.val.length < Usize.max := by
        have := W4; have := count_le_length nt.val; omega
      obtain ⟨w2, hw2, hw2v⟩ := (spec_iff_ok _ _).1
        (alloc.vec.Vec.push_spec work (UScalar.cast .U32 (UScalar.cast .Usize g)) hwl)
      rw [hw2, bind_ok]
      simp only [bind_ok, hk1', uncurry_apply_pair]
      have hcg32 : (UScalar.cast .U32 (UScalar.cast .Usize g)).val = g.val := by
        rw [cast_val _ _ (by rw [hcg]; scalar_tac), hcg]
      have hwv : wv w2 = wv work ++ [g.val] := by simp [wv, hw2v, hcg32]
      have hbg : nt.val.getD g.val false = true := by
        rw [getD_eq_getElem_bool _ _ (by omega)]; simpa [hcg] using hb
      have hgw : g.val ∉ wv work := fun hm => by rw [(W3 _ hgn).2 hm] at hbg; simp at hbg
      have hset : ∀ q, (alloc.vec.Vec.set nt (UScalar.cast .Usize g) false).val.getD q false =
          if q = g.val then false else nt.val.getD q false := by
        intro q
        simp only [alloc.vec.Vec.set_val_eq, hcg]
        by_cases e2 : q = g.val
        · subst e2; rw [getD_set_self]; simp
        · rw [getD_set_ne _ _ _ e2]; simp [e2]
      have hmono : ∀ q, nt.val.getD q false = false →
          (alloc.vec.Vec.set nt (UScalar.cast .Usize g) false).val.getD q false = false := by
        intro q hq; rw [hset]; split <;> simp_all
      obtain ⟨nt', work', r1, r2, r3, r4, r5⟩ := ih' (alloc.vec.Vec.set nt (UScalar.cast .Usize g) false) w2 (by
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, W1], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rw [hwv] at hx; simp at hx; rcases hx with hx | hx
          · exact W2 x hx
          · omega
        · intro q hq
          rw [hset, hwv]
          by_cases e2 : q = g.val
          · subst e2; simp
          · rw [iteF e2, W3 q hq]; simp [e2]
        · have := count_set_true nt.val g.val hbg
          simp [alloc.vec.Vec.set_val_eq, hcg, hw2v]; omega
        · intro S hS x hx
          rw [hwv] at hx; simp at hx; rcases hx with hx | hx
          · exact W7 S hS x hx
          · subst hx
            exact postfix_caller ss S hS g.val f.val hgn hgc (W7 S hS _ hfw)
        · intro i hi hr; exact hmono _ (W8 i hi hr)) (by rw [hwv]; simp [hfw])
        (hJ' _ (by rw [hset]; simp) hmono)
      refine ⟨nt', work', r1, r2, r3, ?_, fun q hq => r5 q (hmono q hq)⟩
      exact List.IsPrefix.trans (by rw [hwv]; exact List.prefix_append _ _) r4
    · rw [iteF hb]
      simp only [bind_ok, hk1', uncurry_apply_pair]
      have hbg : nt.val.getD g.val false = false := by
        rw [getD_eq_getElem_bool _ _ (by omega)]; simpa [hcg] using hb
      obtain ⟨nt', work', r1, r2, r3, r4, r5⟩ := ih' nt work ⟨W1, W2, W3, W4, W7, W8⟩ hfw
        (hJ' nt hbg (fun _ h => h))
      exact ⟨nt', work', r1, r2, r3, r4, r5⟩

theorem p5_outer (ss : List mach.NothrowSummary) (hsmall : ss.length < U32.max)
    (deg callers : alloc.vec.Vec Std.U32) (hd : deg.val.length = ss.length + 1)
    (hdeg : ∀ j ≤ ss.length, dv deg j = start ss ss.length j)
    (hcl : callers.val.length = start ss ss.length ss.length)
    (hsnd : ∀ c < ss.length, ∀ j < cnt ss ss.length c,
      dv callers (start ss ss.length c + j) < ss.length ∧ c ∈ cl ss (dv callers (start ss ss.length c + j)))
    (hcmp : ∀ g c, c < ss.length → g < ss.length → c ∈ cl ss g →
      ∃ j < cnt ss ss.length c, dv callers (start ss ss.length c + j) = g) :
    ∀ m (pos : Usize) nt work, ss.length - pos.val = m → pos.val ≤ work.val.length →
      W5 ss nt work → Done5 ss nt ((wv work).take pos.val) →
      ∃ nt', mach.compute_nothrow_from_summaries_loop4 deg callers nt work pos = ok nt' ∧
        ∃ work', W5 ss nt' work' ∧ Done5 ss nt' (wv work') := by
  have hum : U32.max ≤ Usize.max := by scalar_tac
  intro m
  induction m with
  | zero =>
    intro pos nt work hm hat hW hD
    have hwl : work.val.length ≤ ss.length := by have := hW.2.2.2.1; omega
    have e : pos.val = work.val.length := by omega
    refine ⟨nt, ?_, work, hW, by rw [e, show (wv work).take work.val.length = wv work by simp [wv]] at hD; exact hD⟩
    unfold mach.compute_nothrow_from_summaries_loop4; rw [loop.eq_1]
    have : ¬ pos < alloc.vec.Vec.len work := by scalar_tac
    dsimp only
    rw [mach.compute_nothrow_from_summaries_loop4.body, iteF this]
    simp
  | succ m ih =>
    intro pos nt work hm hat hW hD
    by_cases hlt : pos.val < work.val.length
    · unfold mach.compute_nothrow_from_summaries_loop4; rw [loop.eq_1]
      have hc : pos < alloc.vec.Vec.len work := by scalar_tac
      dsimp only
      rw [mach.compute_nothrow_from_summaries_loop4.body, iteT hc, vidx _ _ hlt]
      simp only [bind_tc_eq, bind_ok, lift]
      set f := work.val[pos.val]'hlt with hfdef
      have hfw : f.val ∈ wv work := by simp [wv, hfdef]; exact ⟨_, List.getElem_mem hlt, rfl⟩
      have hfn : f.val < ss.length := hW.2.1 _ hfw
      have hcf : (UScalar.cast .Usize f).val = f.val := by simp
      rw [vidx _ _ (by rw [hcf]; omega), bind_ok]
      have ed : (deg.val[(UScalar.cast .Usize f).val]'(by rw [hcf]; omega)).val = start ss ss.length f.val := by
        rw [← dv_eq, hcf]; exact hdeg _ (by omega)
      have hk : (UScalar.cast .Usize (deg.val[(UScalar.cast .Usize f).val]'(by rw [hcf]; omega))).val
          = start ss ss.length f.val := by rw [cast_val _ _ (by scalar_tac), ed]
      obtain ⟨nt1, work1, r1, r2, r3, r4, r5⟩ := p5_inner ss hsmall deg callers hd hdeg hcl hsnd
        (UScalar.cast .Usize f) (by rw [hcf]; exact hfn) _ _ nt work rfl (by rw [hk, hcf]) (by rw [hk, hcf]; omega)
        hW (by rw [hcf]; exact hfw) (by intro j hj; rw [hk, hcf] at hj; omega)
      rw [r1, bind_ok]
      obtain ⟨pos1, hat1, hat1v⟩ := usucc pos (by scalar_tac)
      simp only [uncurry_apply_pair, hat1, bind_ok]
      have hwl1 : work1.val.length ≤ ss.length := by have := r2.2.2.2.1; omega
      have hpre : (wv work1).take (pos.val + 1) = (wv work).take pos.val ++ [f.val] := by
        obtain ⟨t, ht⟩ := r4
        rw [← ht, List.take_append_of_le_length (by simp [wv]; omega)]
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [wv]; omega)]
        simp [wv, hfdef]
      have ih' := ih pos1 nt1 work1 (by omega)
        (by have := r4.length_le; simp [wv] at this; omega) r2 (by
          rw [hat1v, hpre]
          intro f' hf' g hg hc
          rw [List.mem_append] at hf'
          rcases hf' with hf' | hf'
          · exact r5 g (hD f' hf' g hg hc)
          · simp at hf'; subst hf'
            obtain ⟨j, hj, hjv⟩ := hcmp g f.val hfn hg hc
            have := r3 j (by rw [hcf]; exact hj)
            rw [hcf, hjv] at this; exact this)
      unfold mach.compute_nothrow_from_summaries_loop4 at ih'
      dsimp only at ih'
      exact ih'
    · have hwl : work.val.length ≤ ss.length := by have := hW.2.2.2.1; omega
      have e : pos.val = work.val.length := by omega
      refine ⟨nt, ?_, work, hW, by rw [e, show (wv work).take work.val.length = wv work by simp [wv]] at hD; exact hD⟩
      unfold mach.compute_nothrow_from_summaries_loop4; rw [loop.eq_1]
      have : ¬ pos < alloc.vec.Vec.len work := by scalar_tac
      dsimp only
      rw [mach.compute_nothrow_from_summaries_loop4.body, iteF this]
      simp

/-- The worklist fixpoint is the greatest post-fixpoint. -/
theorem W5_isGfp (ss : List mach.NothrowSummary) (nt : alloc.vec.Vec Bool) (work : alloc.vec.Vec Std.U32)
    (hW : W5 ss nt work) (hD : Done5 ss nt (wv work)) : IsGfp ss nt.val := by
  obtain ⟨W1, W2, W3, W4, W7, W8⟩ := hW
  refine ⟨⟨W1, ?_⟩, ?_⟩
  · intro i hi hti
    have hr : raises ss ss.length i = false := by
      cases h : raises ss ss.length i
      · rfl
      · rw [W8 i hi h] at hti; simp at hti
    simp only [raises, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_false, decide_eq_true_eq,
      not_le] at hr
    simp only [fnOK, Bool.and_eq_true, List.all_eq_true]
    refine ⟨hr.1, fun c hc => ?_⟩
    have hcl : c.val ∈ cl ss i := (mem_cl ss i c.val).2 ⟨c, hc, rfl⟩
    have hcn : c.val < ss.length := hr.2 _ hcl
    simp only [cgood, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hcn, ?_⟩
    cases h : nt.val.getD c.val false
    · have hm := (W3 _ hcn).1 h
      rw [hD c.val hm i hi hcl] at hti; simp at hti
    · rfl
  · intro S hS i hSi
    have hi : i < ss.length := by
      by_contra hc
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hS.1]; omega : S.length ≤ i)] at hSi
    cases h : nt.val.getD i false
    · rw [W7 S hS i ((W3 i hi).1 h)] at hSi; simp at hSi
    · rfl

theorem dv_of_replicate (v : alloc.vec.Vec Std.U32) (m j : Nat) (h : v.val = List.replicate m 0#u32) :
    dv v j = 0 := by
  simp only [dv, h, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem resize_new_val {T} (n : Usize) (x : T) : (alloc.vec.Vec.new T).val.resize n.val x = List.replicate n.val x := by
  simp [List.resize]

/-- **`compute_nothrow_from_summaries` computes the greatest fixpoint** of the summaries it is
given (under the `u32` size bounds the Rust code relies on: fewer than `2^32 - 1` functions and
at most `2^32 - 1` callee entries in total). -/
theorem compute_nothrow_from_summaries_isGfp (sums : Slice mach.NothrowSummary)
    (hsmall : sums.val.length < U32.max) (hE : tot sums.val sums.val.length ≤ U32.max) :
    ∃ nt, mach.compute_nothrow_from_summaries sums = ok nt ∧ IsGfp sums.val nt.val := by
  have hum : U32.max ≤ Usize.max := by scalar_tac
  unfold mach.compute_nothrow_from_summaries
  dsimp only
  set n := Slice.len sums with hndef
  have hn : n.val = sums.val.length := by simp [hndef]
  obtain ⟨n1, hn1, hn1v⟩ := usucc n (by omega)
  rw [hn1, bind_ok]
  obtain ⟨deg, hdg, hdgv⟩ := resize_ok core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n1 0#u32 rfl
  rw [hdg, bind_ok]
  rw [resize_new_val] at hdgv
  obtain ⟨deg1, a1, a2, a3, a4⟩ := p1_outer sums n hn (by rw [hn]; exact hE) _ 0#usize deg rfl (by simp)
    (by rw [hdgv, hn1v]; simp) (dv_of_replicate _ _ _ hdgv)
    (by intro c hc; rw [dv_of_replicate _ _ _ hdgv]; simp [pc, R])
  rw [a1, bind_ok]
  obtain ⟨deg2, b1, b2, b3⟩ := p2 sums.val n (by rw [hn]; exact hE) (by omega) _ 0#usize deg1 rfl (by simp) a2
    (by intro j hj; simp at hj; subst hj; rw [a3]; rfl)
    (by intro j hj1 hj2; obtain ⟨c, rfl⟩ : ∃ c, j = c + 1 := ⟨j - 1, by simp at hj1; omega⟩
        rw [a4 c (by omega)]; simp)
  rw [b1, bind_ok]
  obtain ⟨fill, hfl, hflv⟩ := resize_ok core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n 0#u32 rfl
  rw [hfl, bind_ok, vidx _ _ (by omega), bind_ok]
  rw [resize_new_val] at hflv
  have hdn : (deg2.val[n.val]'(by omega)).val = start sums.val n.val n.val := by rw [← dv_eq]; exact b3 _ le_rfl
  obtain ⟨callers, hcl, hclv⟩ := resize_ok core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
    (UScalar.cast .Usize (deg2.val[n.val]'(by omega))) 0#u32 rfl
  simp only [lift, bind_ok]
  rw [hcl, bind_ok]
  rw [resize_new_val] at hclv
  have hcast : (UScalar.cast .Usize (deg2.val[n.val]'(by omega))).val = start sums.val n.val n.val := by
    rw [cast_val _ _ (by scalar_tac), hdn]
  obtain ⟨callers1, c1, fill', hP⟩ := p3_outer sums n hn (by rw [hn]; exact hE) (by omega) deg2 b2 b3 _ 0#usize
    fill callers rfl (by simp)
    (by
      refine ⟨by rw [hflv]; simp [hn], by rw [hclv, hcast]; simp, ?_, ?_, ?_⟩
      · intro c hc; rw [dv_of_replicate _ _ _ hflv]; simp [pc, R]
      · intro c hc j hj; rw [dv_of_replicate _ _ _ hflv] at hj; omega
      · intro g c hc hg; simp at hg)
  rw [c1, bind_ok]
  obtain ⟨P1, P2, P3', P4', P5⟩ := hP
  obtain ⟨nt, hnt, hntv⟩ := resize_ok core.clone.CloneBool (alloc.vec.Vec.new Bool) n true rfl
  rw [hnt, bind_ok]
  rw [resize_new_val] at hntv
  obtain ⟨nt1, work, d1, d2⟩ := p4_outer sums n hn (by omega) _ 0#usize nt (alloc.vec.Vec.new Std.U32) rfl (by simp)
    (by
      refine ⟨by rw [hntv]; simp, ?_, by simp⟩
      intro j hj; rw [hntv]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hj])
  rw [d1, bind_ok]
  obtain ⟨Q1, Q2, Q3⟩ := d2
  rw [hn] at Q1 Q2 Q3 P1 P2 P3' P4' P5 b2 b3
  have hntl : nt1.val = (List.range sums.val.length).map (fun j => !raises sums.val sums.val.length j) := by
    apply List.ext_getElem (by simp [Q1])
    intro j h1 h2
    have := Q2 j (by omega)
    rw [getD_eq_getElem_bool _ _ h1] at this
    simp at h2; simp [this, h2]
  have hcnt : (wv work).length + nt1.val.count true = sums.val.length := by
    rw [show wv work = _ from Q3, hntl, List.count_eq_countP, List.countP_map]
    have := List.length_eq_countP_add_countP (raises sums.val sums.val.length) (l := List.range sums.val.length)
    simp only [List.length_range] at this
    rw [← List.countP_eq_length_filter]
    have e : List.countP ((fun x => x == true) ∘ fun j => !raises sums.val sums.val.length j) (List.range sums.val.length)
        = List.countP (fun a => ¬ raises sums.val sums.val.length a) (List.range sums.val.length) := by
      congr 1
    rw [e]; omega
  obtain ⟨nt', e1, work', e2, e3⟩ := p5_outer sums.val hsmall deg2 callers1 b2 b3 (by rw [P2])
    (fun c hc j hj => P4' c hc j (by rw [P3' c hc, pc_zero_eq]; exact hj))
    (fun g c hc hg hgc => by
      obtain ⟨j, hj, hjv⟩ := P5 g c hc (Or.inl ⟨hg, hgc⟩)
      exact ⟨j, by rw [P3' c hc, pc_zero_eq] at hj; exact hj, hjv⟩)
    _ 0#usize nt1 work rfl (by simp)
    (by
      refine ⟨Q1, fun x hx => ?_, fun g hg => ?_, ?_, fun S hS x hx => ?_, fun i hi hr => ?_⟩
      · rw [show wv work = _ from Q3] at hx; simp at hx; exact hx.1
      · rw [Q2 g hg, show wv work = _ from Q3]; simp [hg]
      · simpa [wv] using hcnt
      · rw [show wv work = _ from Q3] at hx; simp at hx
        exact postfix_raises sums.val S hS x hx.1 hx.2
      · rw [Q2 i hi]; simp [hi, hr])
    (by intro f hf; simp at hf)
  exact ⟨nt', e1, W5_isGfp sums.val nt' work' e2 e3⟩

/-! ## Main theorems -/

theorem getD_dflt_eq (ss : List mach.NothrowSummary) (i : Nat) (h : i < ss.length) : ss.getD i dflt = ss[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Hypotheses on a function table: `fs` has the functions `fns` (`func_count` and `func`
answer accordingly). `LowProgram`'s `FuncTable` impl satisfies them (`functions[i].ssa`). -/
structure Table {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction) : Prop where
  count : ∃ nn : Usize, inst.func_count fs = ok nn ∧ nn.val = fns.length
  func : ∀ (i : Usize) (h : i.val < fns.length), inst.func fs i = ok fns[i.val]

/-- **Exact equivalence (Track 11B-2 cached-summary backend).** If `sums` holds the summary of
every function (`sums[i] = nothrow_summary fns[i]`), then `compute_nothrow_from_summaries sums`
and the whole-program `compute_nothrow` (`compute_nothrow_in` over the function table) return
the same result (both succeed, with the same vector). Size bounds: the `u32` indices of the
Rust code. -/
theorem compute_nothrow_from_summaries_eq {T : Type} (inst : mach.FuncTable T) (fs : T)
    (fns : List ssa.SsaFunction) (htab : Table inst fs fns) (sums : Slice mach.NothrowSummary)
    (hlen : sums.val.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.val[i]'(by omega)))
    (hsmall : sums.val.length < U32.max) (hE : tot sums.val sums.val.length ≤ U32.max) :
    mach.compute_nothrow_from_summaries sums = mach.compute_nothrow_in inst fs := by
  have hum : U32.max ≤ Usize.max := by scalar_tac
  obtain ⟨nn, hc, hnn⟩ := htab.count
  obtain ⟨a, ha, hga⟩ := compute_nothrow_from_summaries_isGfp sums hsmall hE
  obtain ⟨b, hb, hgb⟩ := compute_nothrow_isGfp inst fs fns sums.val hlen
    (fun i h => by rw [getD_dflt_eq _ _ (by omega)]; exact hsum i h) nn hc hnn htab.func (by omega)
  rw [ha, hb]
  have := IsGfp.unique hga hgb
  congr 1
  exact alloc.vec.Vec.ext _ _ this

theorem foldN_true (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) :
    ∀ (l : List ssa.SsaInstr) acc, l.foldlM (stepN nf nt f) acc = ok true →
      acc = true ∧ ∀ x ∈ l, mach.instr_nothrow nf nt f x = ok true := by
  intro l
  induction l with
  | nil => intro acc h; simp [pure_tc_eq] at h; exact ⟨h, by simp⟩
  | cons x xs ih =>
    intro acc h
    simp only [List.foldlM_cons, bind_tc_eq] at h
    rw [bind_eq_ok] at h
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨ha, hxs⟩ := ih a h2
    subst ha
    simp only [stepN, bind_tc_eq] at h1
    rw [bind_eq_ok] at h1
    obtain ⟨b, hb, h3⟩ := h1
    cases b <;> cases acc <;> simp at h3
    exact ⟨rfl, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hb
      · exact hxs y hy⟩

theorem foldFB_true (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction) :
    ∀ (l : List ssa.SsaBlock) acc, l.foldlM (stepFB nf nt f) acc = ok true →
      acc = true ∧ ∀ x ∈ l, mach.block_nothrow nf nt f x = ok true := by
  intro l
  induction l with
  | nil => intro acc h; simp [pure_tc_eq] at h; exact ⟨h, by simp⟩
  | cons x xs ih =>
    intro acc h
    simp only [List.foldlM_cons, bind_tc_eq] at h
    rw [bind_eq_ok] at h
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨ha, hxs⟩ := ih a h2
    subst ha
    simp only [stepFB, bind_tc_eq] at h1
    rw [bind_eq_ok] at h1
    obtain ⟨b, hb, h3⟩ := h1
    cases b <;> cases acc <;> simp at h3
    exact ⟨rfl, fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hb
      · exact hxs y hy⟩

theorem block_nothrow_true (nf : Std.Usize) (nt : Slice Bool) (f : ssa.SsaFunction)
    (blk : ssa.SsaBlock) (h : mach.block_nothrow nf nt f blk = ok true) :
    (∀ x ∈ blk.instrs.val, mach.instr_nothrow nf nt f x = ok true) ∧
      mach.term_nothrow nf nt blk.term = ok true := by
  unfold mach.block_nothrow at h
  rw [block_nothrow_loop_eq nf nt f blk _ 0#usize true rfl] at h
  simp only [bind_tc_eq, Std.bind_assoc] at h
  rw [bind_eq_ok] at h
  obtain ⟨r, hr, h⟩ := h
  simp only [bind_ok, uncurry_apply_pair] at h
  rw [bind_eq_ok] at h
  obtain ⟨b, hb, h3⟩ := h
  have hd0 : (blk.instrs.val.drop (0#usize : Usize).val) = blk.instrs.val := by simp
  rw [hd0] at hr
  cases b <;> cases r <;> simp at h3
  exact ⟨(foldN_true nf nt f _ true hr).2, hb⟩

/-- **Soundness of `compute_nothrow`** (greatest-fixpoint invariant). For every function `i`
marked exception-free, every instruction of every block passes `instr_nothrow` and every
terminator passes `term_nothrow` under the computed `nt`: no instruction can raise on its own
(`instr_nothrow_local`), and every direct callee `c` (`CallDirect` / `TailCallDirect`) satisfies
`c < n ∧ nt[c]`. -/
theorem compute_nothrow_sound {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (htab : Table inst fs fns) (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums[i]'(by omega)))
    (hsmall : fns.length < Usize.max)
    (nt : alloc.vec.Vec Bool) (hnt : mach.compute_nothrow_in inst fs = ok nt)
    (i : Nat) (hi : i < fns.length) (hti : nt.val.getD i false = true) :
    ∃ nn : Usize, nn.val = fns.length ∧
    mach.function_nothrow nn (alloc.vec.Vec.deref nt) fns[i] = ok true ∧
    ∀ blk ∈ fns[i].blocks.val,
      (∀ x ∈ blk.instrs.val, mach.instr_nothrow nn (alloc.vec.Vec.deref nt) fns[i] x = ok true) ∧
      mach.term_nothrow nn (alloc.vec.Vec.deref nt) blk.term = ok true := by
  have hsum' : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums.getD i dflt) :=
    fun i h => by rw [getD_dflt_eq _ _ (by omega)]; exact hsum i h
  obtain ⟨nn, hc, hnn⟩ := htab.count
  obtain ⟨nt', h1, hg⟩ := compute_nothrow_isGfp inst fs fns sums hlen hsum' nn hc hnn htab.func hsmall
  rw [hnt] at h1; simp at h1; subst h1
  have hl : (alloc.vec.Vec.deref nt).val.length = nn.val := by
    rw [deref_val, hg.1.1, hlen, hnn]
  have hf := function_nothrow_of_summary nn (alloc.vec.Vec.deref nt) _ hl _ (hsum' i hi)
  have hok : fnOK nn.val (alloc.vec.Vec.deref nt).val (sums.getD i dflt) = true := by
    rw [deref_val, hnn, ← hlen]; exact hg.1.2 i (by omega) hti
  rw [hok] at hf
  refine ⟨nn, hnn, hf, ?_⟩
  unfold mach.function_nothrow at hf
  rw [function_nothrow_loop_eq nn _ _ _ 0#usize true rfl] at hf
  have hd0 : (fns[i].blocks.val.drop (0#usize : Usize).val) = fns[i].blocks.val := by simp
  rw [hd0] at hf
  intro blk hblk
  exact block_nothrow_true _ _ _ blk ((foldFB_true _ _ _ _ true hf).2 blk hblk)

/-- Direct-call corollary: a `CallDirect` in an exception-free function targets an
exception-free function inside the program. -/
theorem compute_nothrow_sound_call {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (htab : Table inst fs fns) (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums[i]'(by omega)))
    (hsmall : fns.length < Usize.max)
    (nt : alloc.vec.Vec Bool) (hnt : mach.compute_nothrow_in inst fs = ok nt)
    (i : Nat) (hi : i < fns.length) (hti : nt.val.getD i false = true)
    (blk : ssa.SsaBlock) (hblk : blk ∈ fns[i].blocks.val)
    d (c : ssa.FuncId) a b (hc : ssa.SsaInstr.CallDirect d c a b ∈ blk.instrs.val) :
    c.val < fns.length ∧ nt.val.getD c.val false = true := by
  obtain ⟨nn, hnn, -, h⟩ := compute_nothrow_sound inst fs fns htab sums hlen hsum hsmall nt hnt i hi hti
  have := (h blk hblk).1 _ hc
  have hl : (alloc.vec.Vec.deref nt).val.length = nn.val := by
    obtain ⟨nn', hc', hnn'⟩ := htab.count
    obtain ⟨nt', h1, hg⟩ := compute_nothrow_isGfp inst fs fns sums hlen
      (fun i h => by rw [getD_dflt_eq _ _ (by omega)]; exact hsum i h) nn' hc' hnn' htab.func hsmall
    rw [hnt] at h1; simp at h1; subst h1; rw [deref_val, hg.1.1, hlen, hnn]
  rw [instr_nothrow_call _ _ _ hl] at this
  simp [cgood] at this
  rw [hnn] at this
  exact ⟨this.1, by simpa [List.getD_eq_getElem?_getD] using this.2⟩

/-- Every non-call instruction of an exception-free function cannot raise on its own. -/
theorem compute_nothrow_sound_local {T : Type} (inst : mach.FuncTable T) (fs : T) (fns : List ssa.SsaFunction)
    (htab : Table inst fs fns) (sums : List mach.NothrowSummary) (hlen : sums.length = fns.length)
    (hsum : ∀ i (h : i < fns.length), mach.nothrow_summary fns[i] = ok (sums[i]'(by omega)))
    (hsmall : fns.length < Usize.max)
    (nt : alloc.vec.Vec Bool) (hnt : mach.compute_nothrow_in inst fs = ok nt)
    (i : Nat) (hi : i < fns.length) (hti : nt.val.getD i false = true)
    (blk : ssa.SsaBlock) (hblk : blk ∈ fns[i].blocks.val)
    (x : ssa.SsaInstr) (hx : x ∈ blk.instrs.val) (hnc : ∀ d c a b, x ≠ .CallDirect d c a b) :
    mach.instr_nothrow_local fns[i] x = ok true := by
  obtain ⟨nn, -, -, h⟩ := compute_nothrow_sound inst fs fns htab sums hlen hsum hsmall nt hnt i hi hti
  rw [← instr_nothrow_noncall nn (alloc.vec.Vec.deref nt) _ x hnc]
  exact (h blk hblk).1 x hx

end BeamcCore.Opt.NothrowProofs

