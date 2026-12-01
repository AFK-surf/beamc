/-
Exception-freedom (`mach::*nothrow*`), part 1: summaries — `function_nothrow` agrees with `nothrow_summary`.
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

end BeamcCore.Opt.NothrowProofs
