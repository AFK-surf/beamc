import BeamcProofs.RouteB.Checker.JustifiesFrame
import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.RouteB.Checker.OkPairExc

/-!
# `TYPED-PAIR-EXC`: rule 6's pairing and exception check keep the arena typed (LV)

`ok_pair_exc` takes `TypedOps f (absArena ar')` of the arena after `pair_barrier` and
`exc_decide`. This file gives it from `TypedOps` of the arena before (`typed_pair_exc`): the two
calls append

* machine-word nodes (`wexpand`, `alloc_word`, `imm`, `add`, `intern (SetCC …)`, `justifies`): the
  word-only frame `FrW`, ported here to `alloc_word`'s block (`gtw_alloc_word`, the `GT` proof of
  `U1Frame` with `wcrawl`'s lemmas), and
* `src_val`'s nodes: an `intern (Val u)` (a value leaf, not an operation) or `const_node`'s
  constant leaf (`CGood`: typed and well formed).

None of them is an `.op` / `.fails` node of the mirror arena, except through `const_node`, whose
growth `CGood` already proves typed. `FrT f a b` (`b` frames `a`, and on an accepted `b` the mirror
arena stays well formed and typed) is closed under these steps (`FrT.trans`, `FrT.of_frW`).

Like `wordGrow_justifies`, the statement takes `derive_decision`'s word-only frame (`hD`) as a
hypothesis (B3's `JUSTIFIES-GROW`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.TypedPairExc

open BeamcCore.CertCheck
open BeamcProofs.SsaSym (NONE)
open BeamcProofs.SsaSym.Ext (absArena absNode)
open BeamcProofs.RouteB.Checker.U1Frame
open BeamcProofs.RouteB.Checker.JustifiesFrame

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

/-! ## Growth of the mirror arena that keeps it well formed and typed -/

/-- `B` extends `A`, and keeps `A`'s well-formedness and typing. -/
def TGrow (f : BeamcCore.Opt.ssa.SsaFunction) (A B : BeamcProofs.SsaSym.Arena) : Prop :=
  A <+: B ∧ (A.WF → B.WF ∧ (BeamcProofs.SsaSym.TypedOps f A → BeamcProofs.SsaSym.TypedOps f B))

theorem TGrow.refl (f : BeamcCore.Opt.ssa.SsaFunction) (A : BeamcProofs.SsaSym.Arena) :
    TGrow f A A := ⟨List.prefix_refl _, fun w => ⟨w, id⟩⟩

theorem TGrow.trans {f : BeamcCore.Opt.ssa.SsaFunction} {A B C : BeamcProofs.SsaSym.Arena}
    (h1 : TGrow f A B) (h2 : TGrow f B C) : TGrow f A C :=
  ⟨h1.1.trans h2.1, fun w =>
    ⟨(h2.2 (h1.2 w).1).1, fun t => (h2.2 (h1.2 w).1).2 ((h1.2 w).2 t)⟩⟩

/-- A node that is neither an operation nor a fallible operation. -/
def NoOp (n : BeamcProofs.SsaSym.Node) : Prop :=
  ∀ o a b, n ≠ .op o a b ∧ n ≠ .fails o a b

/-- A growth by nodes that are not operations keeps well-formedness and typing. -/
theorem tgrow_noOp {f : BeamcCore.Opt.ssa.SsaFunction} {A B : BeamcProofs.SsaSym.Arena}
    (pre : A <+: B) (bd : B.length ≤ NONE)
    (new : ∀ j n, A.length ≤ j → B[j]? = some n → NoOp n) : TGrow f A B := by
  refine ⟨pre, fun wf => ⟨?_, fun ty => ?_⟩⟩
  · intro j o a b hj
    by_cases jl : j < A.length
    · rw [BeamcProofs.SsaSym.getElem?_of_prefix pre jl] at hj
      exact wf j o a b hj
    · rcases hj with hj | hj
      · exact absurd rfl ((new j _ (by omega) hj) o a b).1
      · exact absurd rfl ((new j _ (by omega) hj) o a b).2
  · refine BeamcProofs.SsaSym.Ext.typedOps_grow ty wf pre bd ?_
    intro j o a b hA hj
    rcases hj with hj | hj
    · exact absurd rfl ((new j _ hA hj) o a b).1
    · exact absurd rfl ((new j _ hA hj) o a b).2

/-- An extracted node whose mirror is an operation is an operation (a value node). -/
theorem noOp_of_word {x : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : BeamcProofs.SsaSym.W.isValueNode (BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf x) = false) :
    NoOp (absNode x) := by
  intro o a b
  cases x <;> simp_all [absNode, BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
    BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted,
    BeamcProofs.SsaSym.W.isValueNode] <;> (try split) <;> simp_all

/-- `b` frames `a` (sticky overflow), and an accepted `b`'s mirror arena is a typed growth. -/
def FrT (f : BeamcCore.Opt.ssa.SsaFunction) (a b : Arena) : Prop :=
  (a.overflow = true → b.overflow = true) ∧
  (b.overflow = false → (absArena b).length < NONE → TGrow f (absArena a) (absArena b))

theorem FrT.refl (f : BeamcCore.Opt.ssa.SsaFunction) (a : Arena) : FrT f a a :=
  ⟨id, fun _ _ => TGrow.refl f _⟩

theorem FrT.trans {f : BeamcCore.Opt.ssa.SsaFunction} {a b c : Arena} (h1 : FrT f a b)
    (h2 : FrT f b c) : FrT f a c := by
  refine ⟨fun o => h2.1 (h1.1 o), fun nc bc => ?_⟩
  have nb : b.overflow = false := by
    cases hb : b.overflow
    · rfl
    · rw [h2.1 hb] at nc; cases nc
  have g2 := h2.2 nc bc
  exact (h1.2 nb (Nat.lt_of_le_of_lt g2.1.length_le bc)).trans g2

theorem FrT.of_frW {f : BeamcCore.Opt.ssa.SsaFunction} {a b : Arena} (h : FrW a b) : FrT f a b := by
  refine ⟨h.1.2, fun _ bd => ?_⟩
  obtain ⟨t, ht⟩ := h.1.1
  have pre : absArena a <+: absArena b := ⟨t.map absNode, by simp [absArena, ← ht]⟩
  refine tgrow_noOp pre (by omega) (fun j n hj hn => ?_)
  have hj' : a.nodes.val.length ≤ j := by simpa [absArena] using hj
  rw [BeamcProofs.SsaSym.Ext.absArena_get] at hn
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hn
  exact noOp_of_word (h.2 j x hj' hx)

/-! ## `alloc_word`'s word-only frame (`U1Frame`'s `GT` proofs, with `FrW`) -/

syntax "tgcrawl" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| tgcrawl) => `(tactic| repeat' (first
    | exact gtw_ok (FrW.refl _)
    | assumption
    | exact gtw_imm | exact gtw_add | exact gtw_wexpand
    | (apply gtw_intern; first | rfl | (simp only [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf]; split_ifs <;> rfl))
    | apply sp1 | apply sp2 | apply sFW | apply sFWS | apply sAWn | apply sRec
    | (refine gtw_bind ?hm (fun xx _ => ?_); case hm => first
        | exact gtw_imm | exact gtw_add | exact gtw_wexpand
        | (apply gtw_intern; first | rfl | (simp only [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf]; split_ifs <;> rfl))
        | apply sp1 | apply sp2 | apply sFW | apply sFWS)
    | (refine gtw_bind_fst ?hm (fun xx _ => ?_); case hm => (tgcrawl; done))
    | (refine gtw_bind_snd ?hm (fun xx _ => ?_); case hm => (tgcrawl; done))
    | (refine gtw_bind_snd1 ?hm (fun xx _ => ?_); case hm => (tgcrawl; done))
    | (refine gtw_bind_pure (fun xx _ => ?_))
    | gsplitxx
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))

theorem gtw_aal1l0 {ar : Arena} {h : U32} {o : I64} {n : Usize} {ok1 : Bool} {a : U32} {w : U8}
    {k : Usize} :
    GTW ar (certcheck_mach.path_check.alloc_at_loop1_loop0 ar h o n ok1 a w k) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0
  refine gtw_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool) => y.1) _ ?_ (ar, ok1, k)
  rintro ⟨ar1, ok2, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body
  tgcrawl

theorem gtw_aal1 {ar : Arena} {v : alloc.vec.Vec (U32 × U8 × U32)} {h : U32} {o : I64}
    {want : Slice U32} {n : Usize} {size : I64} {first : Usize} {seen : alloc.vec.Vec Bool}
    {ok1 : Bool} {i : Usize} :
    GTW ar (certcheck_mach.path_check.alloc_at_loop1 ar v h o want n size first seen ok1 i)
      (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_at_loop1
  have sp1 := @gtw_aal1l0
  refine gtw_loop (ga := fun (x : Arena × alloc.vec.Vec Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × alloc.vec.Vec Bool × Bool) => y.1) _ ?_ (ar, seen, ok1, i)
  rintro ⟨ar1, seen1, ok2, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1.body
  tgcrawl

theorem gtw_alloc_at {ar : Arena} {ps : certcheck_mach.path_check.P} {h : U32} {o : I64}
    {want : Slice U32} :
    GTW ar (certcheck_mach.path_check.alloc_at ar ps h o want) (fun x => x.2) := by
  have sp1 := @gtw_aal1
  unfold certcheck_mach.path_check.alloc_at
  tgcrawl

theorem gtw_awl0 {ar : Arena} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (U32 × U32 × Bool × U32)}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Usize} {i3 i4 : U32}
    {v4 : alloc.vec.Vec (U32 × U32 × Usize)} {v5 : alloc.vec.Vec (U32 × U8 × U32)} {i5 i6 : U32}
    {v6 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {v7 : alloc.vec.Vec (U32 × Bool)}
    {v8 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    {work : U64} {want : alloc.vec.Vec U32}
    {size : I64} {found : U32} {c : Usize} :
    GTW ar (certcheck_mach.path_check.alloc_word_loop0 ar v v1 l v2 v3 i i1 i2 i3 i4 v4 v5 i5 i6 v6
      v7 v8 work want size found c) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_word_loop0
  have sp1 := @gtw_alloc_at
  refine gtw_loop (ga := fun (x : Arena × U64 × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U64 × U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, work1, found1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop0.body
  tgcrawl

theorem gtw_awl1 {ar : Arena} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (U32 × U32 × Bool × U32)}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Usize} {i3 i4 : U32}
    {v4 : alloc.vec.Vec (U32 × U32 × Usize)} {v5 : alloc.vec.Vec (U32 × U8 × U32)} {i5 i6 : U32}
    {v6 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {v7 : alloc.vec.Vec (U32 × Bool)}
    {v8 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    {work : U64} {want : alloc.vec.Vec U32}
    {size : I64} {found : U32} {c : Usize} :
    GTW ar (certcheck_mach.path_check.alloc_word_loop1 ar v v1 l v2 v3 i i1 i2 i3 i4 v4 v5 i5 i6 v6
      v7 v8 work want size found c) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_word_loop1
  have sp1 := @gtw_alloc_at
  refine gtw_loop (ga := fun (x : Arena × U64 × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U64 × U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, work1, found1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop1.body
  tgcrawl

def AWs (depth : U32) : Prop := ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (v : U32) (work : U64),
  GTW ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1)

def FWs (depth : U32) : Prop := ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (x : U32) (work : U64),
  GTW ar (certcheck_mach.path_check.field_word ar ps x depth work) (fun x => x.2.1)

def FWSs (depth : U32) : Prop := ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (items : Slice U32)
  (i : Usize) (work : U64) (want : alloc.vec.Vec U32),
  GTW ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1)

theorem aw_big {depth : U32} (hd : depth > 8#u32) : AWs depth := by
  intro ar ps v work
  unfold certcheck_mach.path_check.alloc_word
  rw [if_pos hd]
  exact gtw_ok (FrW.refl _)

theorem fw_of {depth : U32}
    (sAWn : ∀ i, depth + 1#u32 = ok i → ∀ (ar : Arena) (ps : certcheck_mach.path_check.P)
      (v : U32) (work : U64),
      GTW ar (certcheck_mach.path_check.alloc_word ar ps v i work) (fun x => x.2.1)) :
    FWs depth := by
  intro ar ps x work
  unfold certcheck_mach.path_check.field_word
  tgcrawl

theorem fws_of {depth : U32} (sFW : FWs depth) : FWSs depth := by
  suffices H : ∀ (n : Nat) (ar : Arena) (ps : certcheck_mach.path_check.P) (items : Slice U32)
      (i : Usize) (work : U64) (want : alloc.vec.Vec U32), (Slice.len items).val - i.val ≤ n →
      GTW ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1) by
    intro ar ps items i work want
    exact H _ ar ps items i work want le_rfl
  intro n
  induction n with
  | zero =>
    intro ar ps items i work want hn
    unfold certcheck_mach.path_check.field_words
    have hc : i ≥ Slice.len items := by scalar_tac
    dsimp only
    rw [if_pos hc]
    exact gtw_ok (FrW.refl _)
  | succ n ih =>
    intro ar ps items i work want hn
    unfold certcheck_mach.path_check.field_words
    dsimp only
    by_cases hc : i ≥ Slice.len items
    · rw [if_pos hc]
      exact gtw_ok (FrW.refl _)
    · rw [if_neg hc]
      unfold FWs at sFW
      have sRec : ∀ (i3 : Usize), i + 1#usize = ok i3 → ∀ (ar : Arena)
          (ps : certcheck_mach.path_check.P) (work : U64) (want : alloc.vec.Vec U32),
          GTW ar (certcheck_mach.path_check.field_words ar ps items i3 depth work want)
            (fun x => x.2.1) := by
        intro i3 hi3 ar ps work want
        have e3 := BeamcProofs.Ssa.add1_ok _ _ hi3
        exact ih _ _ _ _ _ _ (by scalar_tac)
      tgcrawl

set_option maxHeartbeats 3000000 in
theorem aw_of {depth : U32} (sFW : FWs depth) (sFWS : FWSs depth) : AWs depth := by
  unfold FWs at sFW
  unfold FWSs at sFWS
  have sp1 := @gtw_awl0
  have sp2 := @gtw_awl1
  intro ar ps v work
  unfold certcheck_mach.path_check.alloc_word
  by_cases h1 : depth > 8#u32
  · rw [if_pos h1]; exact gtw_ok (FrW.refl _)
  rw [if_neg h1]
  by_cases h2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos h2]; exact gtw_ok (FrW.refl _)
  rw [if_neg h2]
  by_cases h3 : ps.heap0 = ssa_sym.sym.NONE
  · rw [if_pos h3]; exact gtw_ok (FrW.refl _)
  rw [if_neg h3]
  refine gtw_bind_pure (fun nd _ => ?_)
  cases nd <;> try exact gtw_ok (FrW.refl _)
  try dsimp only
  split
  · refine gtw_bind_pure (fun nd2 _ => ?_)
    cases nd2 <;> try exact gtw_ok (FrW.refl _)
    try dsimp only
    tgcrawl
  · tgcrawl

theorem level {depth : U32} (sAWn : ∀ i, depth + 1#u32 = ok i → AWs i) :
    AWs depth ∧ FWs depth ∧ FWSs depth := by
  have sFW := fw_of sAWn
  have sFWS := fws_of sFW
  exact ⟨aw_of sFW sFWS, sFW, sFWS⟩

theorem aw_all (k : Nat) : ∀ (depth : U32), 9 - depth.val ≤ k →
    AWs depth ∧ FWs depth ∧ FWSs depth := by
  induction k with
  | zero =>
    intro depth hd
    refine level (fun i hi => aw_big ?_)
    have := add1_u32 hi
    scalar_tac
  | succ k ih =>
    intro depth hd
    refine level (fun i hi => ?_)
    have := add1_u32 hi
    by_cases hb : i > 8#u32
    · exact aw_big hb
    · exact (ih i (by scalar_tac)).1

theorem gtw_alloc_word {ar : Arena} {ps : certcheck_mach.path_check.P} {v depth : U32} {work : U64} :
    GTW ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1) :=
  (aw_all (9 - depth.val) depth le_rfl).1 ar ps v work

theorem gtw_vword_at {ar : Arena} {ps : certcheck_mach.path_check.P} {v epoch : U32} {work : U64} :
    GTW ar (certcheck_mach.path_check.vword_at ar ps v epoch work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w, ar1, work1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : FrW ar ar1 := gtw_wexpand _ hw
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact f1
  · split at h
    · exact f1.trans (gtw_alloc_word _ h)
    · cases Result.ok_injective h; exact f1

/-! ## The typed frame of `src_val`, `arg_word`, `bar_args_ok`, `pair_barrier` -/

/-- Every result `x` of `m` is a typed growth of `ar` to `g x`. -/
def GTT {α : Type} (f : BeamcCore.Opt.ssa.SsaFunction) (ar : Arena) (m : Result α) (g : α → Arena) :
    Prop := ∀ x, m = ok x → FrT f ar (g x)

theorem gtt_of_gtw {α : Type} {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {m : Result α}
    {g : α → Arena} (h : GTW ar m g) : GTT f ar m g := fun x hx => FrT.of_frW (h x hx)

theorem gtt_src_val {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u : U32} :
    GTT f ar (certcheck_mach.path_check.src_val ar f ps u) (fun x => x.2) := by
  rintro ⟨i, ar'⟩ h
  refine ⟨BeamcProofs.SsaSym.Ext.src_val_ov h, fun nov bound => ?_⟩
  dsimp only at nov bound ⊢
  unfold certcheck_mach.path_check.src_val at h
  bindv h as iu with hiu
  dsimp only at h
  split at h
  · cases (Prod.mk.inj (Result.ok_injective h)).2; exact TGrow.refl f _
  · bindv h as i2 with hi2
    bindv h as i3 with hi3
    split at h
    · bindv h as i4 with hi4
      bindv h as i5 with hi5
      cases (Prod.mk.inj (Result.ok_injective h)).2; exact TGrow.refl f _
    · bindv h as i4 with hi4
      bindv h as rb with hrb
      split at h
      · have r := BeamcProofs.SsaSym.Ext.intern_spec h nov bound
        refine tgrow_noOp r.pre (by omega) (fun j n hj hn => ?_)
        rcases r.shape with e | e
        · rw [e] at hn
          exact absurd (List.getElem?_eq_some_iff.mp hn).1 (by omega)
        · rw [e, List.getElem?_append_right hj] at hn
          have : j - (absArena ar).length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hn).1
            simp at this; omega
          rw [this] at hn
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
          subst hn
          intro o a b
          simp [absNode]
      · unfold certcheck_mach.path_check.const_node at h
        obtain ⟨-, g, wfg, tyg⟩ := BeamcProofs.SsaSym.Ext.const_outer _ _ _ _ _
          (BeamcProofs.SsaSym.Ext.cgood_init f u ar) h
        exact ⟨(g nov bound).1, fun w => ⟨wfg w nov bound, (tyg nov bound).2 w⟩⟩

theorem gtt_arg_word {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u epoch : U32} {work : U64} :
    GTT f ar (certcheck_mach.path_check.arg_word ar f ps u epoch work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.arg_word at h
  obtain ⟨⟨v, ar1⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : FrT f ar ar1 := gtt_src_val _ hv
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact f1
  · exact f1.trans (FrT.of_frW (gtw_vword_at _ h))

theorem gtt_loop {α β : Type} {f : BeamcCore.Opt.ssa.SsaFunction} (body : α → Result (ControlFlow α β))
    (ga : α → Arena) (gb : β → Arena)
    (hb : ∀ x, GTT f (ga x) (body x)
      (fun r => match r with | ControlFlow.cont x' => ga x' | ControlFlow.done y => gb y))
    (x : α) : GTT f (ga x) (loop body x) gb := by
  have := BeamcProofs.Opt.Escape.loop_success body (fun x' => FrT f (ga x) (ga x'))
    (fun y => FrT f (ga x) (gb y)) (fun x1 x2 i s => i.trans (hb x1 _ s))
    (fun x1 y i s => i.trans (hb x1 _ s))
  exact fun y hy => this x y (FrT.refl _ _) hy

theorem gtt_ok {α : Type} {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {a : α} {g : α → Arena}
    (h : FrT f ar (g a)) : GTT f ar (ok a) g := by
  intro x hx; cases Result.ok_injective hx; exact h

theorem gtt_bind {α β : Type} {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {m : Result α}
    {k : α → Result β} {g1 : α → Arena} {g2 : β → Arena} (hm : GTT f ar m g1)
    (hk : ∀ x, m = ok x → GTT f (g1 x) (k x) g2) : GTT f ar (Std.bind m k) g2 := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
  exact (hm x hx).trans (hk x hx y hy)

theorem gtt_bind_pure {α β : Type} {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena} {m : Result α}
    {k : α → Result β} {g2 : β → Arena} (hk : ∀ x, m = ok x → GTT f ar (k x) g2) :
    GTT f ar (Std.bind m k) g2 :=
  gtt_bind (g1 := fun _ => ar) (fun _ _ => FrT.refl f ar) hk

theorem gtt_bind_snd1 {γ δ β : Type} {f : BeamcCore.Opt.ssa.SsaFunction} {ar : Arena}
    {m : Result (γ × Arena × δ)} {k : γ × Arena × δ → Result β} {g2 : β → Arena}
    (hm : GTT f ar m (fun x => x.2.1)) (hk : ∀ x, m = ok x → GTT f x.2.1 (k x) g2) :
    GTT f ar (Std.bind m k) g2 := gtt_bind hm hk

syntax "ttcrawl" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| ttcrawl) => `(tactic| repeat' (first
    | exact gtt_ok (FrT.refl _ _)
    | assumption
    | apply sp1
    | (refine gtt_bind_snd1 ?hm (fun xx _ => ?_); case hm => apply sp1)
    | (refine gtt_bind_pure (fun xx _ => ?_))
    | gsplitxx
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))

theorem gtt_bar_args_ok {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {vs : Slice BeamcCore.Opt.ssa.ValId} {work : U64} :
    GTT f ar (certcheck_mach.path_check.bar_args_ok ar f ps vs work) (fun x => x.2.1) := by
  unfold certcheck_mach.path_check.bar_args_ok
  refine gtt_bind_pure (fun b _ => ?_)
  unfold certcheck_mach.path_check.bar_args_ok_loop
  have sp1 := @gtt_arg_word
  refine gtt_loop (ga := fun (x : Arena × U64 × Bool × Usize) => x.1)
    (gb := fun (y : Bool × Arena × U64) => y.2.1) _ ?_ (ar, work, true, 0#usize)
  rintro ⟨ar1, work1, ok1, i7⟩
  dsimp only
  unfold certcheck_mach.path_check.bar_args_ok_loop.body
  ttcrawl

theorem gtt_pair_barrier {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : certfmt.PathExt} {ps : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {work : U64} :
    GTT f ar (certcheck_mach.path_check.pair_barrier ar f px ps key work) (fun x => x.2.1) := by
  obtain ⟨kop, kimm, kvs⟩ := key
  intro r h
  unfold certcheck_mach.path_check.pair_barrier at h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact FrT.refl _ _
  obtain ⟨⟨b1, ar1, work1⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : FrT f ar ar1 := gtt_bar_args_ok _ hb
  try simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨res, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; exact f1
  · cases Result.ok_injective h; exact f1

/-! ## `exc_decide` and the statement -/

theorem gtw_exc_decide
    (hD : ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1))
    {ar : Arena} {ps : certcheck_mach.path_check.P} {px : certfmt.PathExt} {res : Slice U32}
    {handler : U32} {takes : Bool} {work : U64} :
    GTW ar (certcheck_mach.path_check.exc_decide ar ps px res handler takes work) (fun x => x.2.1) := by
  have j1 : ∀ ar ps px d cond holds work,
      GTW ar (certcheck_mach.path_check.justifies ar ps px d cond holds work) (fun x => x.2.1) :=
    fun ar ps px d cond holds work => gtw_justifies (fun step first count => hD ar ps px step first count _ _ _)
  have jw0 := @gtw_imm
  unfold certcheck_mach.path_check.exc_decide
  wcrawl

/-- **`TYPED-PAIR-EXC`**: rule 6's pairing and a raised exception check keep the mirror arena well
formed and typed. -/
theorem typed_pair_exc
    (hD : ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1))
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : certfmt.PathExt}
    {ps ps1 ps' : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {w w1 w' : U64}
    {ar2 ar3 ar' : Arena} {r : alloc.vec.Vec U32} {t : U32}
    (hp : certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1))
    (hex : certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (wf2 : (absArena ar2).WF) (ty2 : BeamcProofs.SsaSym.TypedOps f (absArena ar2)) :
    (absArena ar').WF ∧ BeamcProofs.SsaSym.TypedOps f (absArena ar') := by
  have f1 : FrT f ar2 ar3 := gtt_pair_barrier _ hp
  have f2 : FrT f ar3 ar' := FrT.of_frW (gtw_exc_decide hD _ hex)
  have g := ((f1.trans f2).2 nov bound).2 wf2
  exact ⟨g.1, g.2 ty2⟩

/-- **`ok_pair_exc` without `typedEnd`** (`TYPED-ARENA`): `Ok` now carries `TypedOps` of its arena
(`RunOk.lean`), so `typed_pair_exc` supplies the end arena's typing from `ok2`. -/
theorem ok_pair_exc_typed
    (hD : ∀ ar ps px step first count cond holds work,
      GTW ar (certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work)
        (fun x => x.2.1))
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {px : certfmt.PathExt} {ps ps1 ps' : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {w w1 w' : U64}
    {ar2 ar3 ar' : Arena} {r : alloc.vec.Vec U32} {t : U32}
    (ok2 : BeamcProofs.RouteB.Cut.Word.Ok f V ar2 ps)
    (hp : certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1))
    (hex : certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    (bound : (absArena ar').length + 4 < BeamcProofs.SsaSym.NONE) (wfEnd : (absArena ar').WF)
    (kidsEnd : BeamcProofs.RouteB.Cut.Word.KidsIn ar') (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (jpre : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE → absArena ar <+: absArena ar')
    (justOk : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → BeamcProofs.RouteB.Cut.Word.KidsIn ar' →
        BeamcProofs.RouteB.Cut.Word.ArenaWF ar' →
        BeamcProofs.RouteB.Cut.Word.Ok f V ar ps → BeamcProofs.RouteB.Cut.Word.Ok f V ar' ps) :
    BeamcProofs.RouteB.Cut.Word.Ok f V ar' ps' := by
  obtain ⟨-, -, -, -, -, -, -, nov'⟩ := BeamcProofs.RouteB.Checker.U1Frame.exc_decide_raised hex
  have ty := (typed_pair_exc hD hp hex nov' (by omega) ok2.2.1.1 ok2.2.2.1).2
  exact BeamcProofs.RouteB.Checker.U1Frame.ok_pair_exc ok2 hp hex bound wfEnd kidsEnd ty envT jpre justOk

end BeamcProofs.RouteB.Checker.TypedPairExc
