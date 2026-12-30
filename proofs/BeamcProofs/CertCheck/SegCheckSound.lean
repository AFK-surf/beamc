import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.LeafDecode
import BeamcProofs.CertCheck.ArenaOk
import BeamcProofs.CertCheck.LoopSamples

/-! # E2-SEGSOUND-PREMISES (6): `SegWF` from `check_segment` (P4)

`opt_verify::seg::check_segment` (fail-closed, run on every segment the checker reads) checks each
step's writes: `step_tree_ok` (every written value a machine tree, `mach_tree_ok`, unless the write
keeps the flags or is a term-compare write; every memory address a machine tree) and
`flags_shape_ok` (a flags write is `Sub` / `Add` / the flags leaf). With the arena's operand order
(`Arena.WF`, `Facts.wf`), an accepted segment's steps meet `Walk.SegWF` (`segWF_of_check_segment`).

The core is `mach_tree_ok`'s soundness (`machTree_of_ok`): its DAG walk (a stack and a `seen`
list) visits only nodes it checks, and at its end every visited node's children are visited
(`Proc` closed under `seen`), so by the operand order every visited node is a `MachTree`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegCheckSound

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.CertCheck.TermCmpSubst

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

theorem wArena_get {ar : Arena} {i : Nat} :
    (wArena ar)[i]? = (ar.nodes.val[i]?).map ofExtractedLeaf := by
  simp [wArena, List.getElem?_map]

theorem lift_eq {α} {x y : α} (h : lift x = ok y) : y = x := (Result.ok_injective h).symm

/-- `has` is the bound check. -/
theorem has_ok {ar : Arena} {x : U32} {b : Bool} (h : ssa_sym.sym.Arena.has ar x = ok b) :
    b = true ↔ x.val < ar.nodes.val.length := by
  unfold ssa_sym.sym.Arena.has at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = x.val := by
    rw [lift_eq hi]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e := (Result.ok_injective h).symm
  subst e
  simp only [decide_eq_true_eq]
  constructor
  · intro hl; have : i.val < (alloc.vec.Vec.len ar.nodes).val := hl
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; omega
  · intro hl; show i.val < (alloc.vec.Vec.len ar.nodes).val
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega

/-- An extracted node other than a decoded read leaf is not the flags leaf. -/
theorem ofExtracted_ne_inFlags (n : BeamcCore.Opt.ssa_sym.sym.Node) : ofExtracted n ≠ .InFlags := by
  cases n <;> simp [ofExtracted]

/-- **`is_in_flags` true: the node is the flags leaf.** -/
theorem is_in_flags_true {ar : Arena} {a : U32} (h : opt_verify.seg.is_in_flags ar a = ok true) :
    (wArena ar)[a.val]? = some .InFlags := by
  unfold opt_verify.seg.is_in_flags at h
  by_cases ha : (a != opt_verify.seg.NONE) = true
  · rw [if_pos ha] at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hbt : b = true
    · rw [if_pos hbt] at h
      obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
      have gn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
      have dl := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
      rw [wArena_get, gn]
      simp only [Option.map_some]
      cases o with
      | none => simp at h
      | some l =>
        cases l with
        | Flags =>
          simp only [Option.map_some, BeamcProofs.CertCheck.LeafDecode.leafW] at dl
          simp [ofExtractedLeaf, dl]
        | Reg _ => simp at h
        | Mem _ _ => simp at h
    · rw [if_neg hbt] at h; simp at h
  · rw [if_neg ha] at h; simp at h

/-! ## `mach_tree_ok` -/

/-- A `SetCC` on the flags leaf (both operands). -/
def FlagSet (A : WArena) (w : WNode) : Prop :=
  ∃ c a b, w = .SetCC c a b ∧ isFlagsLeaf A[a.val]? = true ∧ isFlagsLeaf A[b.val]? = true

/-- A node the walk checked: an allowed machine node, not the flags leaf, whose children are in `S`
(or a `SetCC` on the flags leaf). -/
def Proc (A : WArena) (S : List U32) (x : U32) : Prop :=
  ∃ w, A[x.val]? = some w ∧ allowedW w = true ∧ w ≠ .InFlags ∧
    (FlagSet A w ∨ (∀ c a b, w = .SetCC c a b → c.val ≤ 11) ∧ ∀ k ∈ kidsW w, k ∈ S)

theorem Proc.mono {A : WArena} {S S' : List U32} {x : U32} (h : Proc A S x) (hs : ∀ k ∈ S, k ∈ S') :
    Proc A S' x := by
  obtain ⟨w, hw, ha, hf, hk⟩ := h
  exact ⟨w, hw, ha, hf, hk.imp id (fun ⟨hc, h⟩ => ⟨hc, fun k hk' => hs k (h k hk')⟩)⟩

/-- The walk's invariant: while `ok`, every seen node is checked with its children seen or on the
stack, and the root is seen or on the stack. -/
def MInv (A : WArena) (root : U32) (y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) : Prop :=
  y.2.2 = true → (∀ x ∈ y.2.1.val, Proc A (y.2.1.val ++ y.1.val) x) ∧
    (root ∈ y.2.1.val ∨ root ∈ y.1.val)

theorem contains_true {s : Slice U32} {x : U32} (h : opt_verify.seg.contains s x = ok true) :
    x ∈ s.val := by
  unfold opt_verify.seg.contains opt_verify.seg.contains_loop at h
  refine loop_success
    (fun (y : Usize × Bool) => opt_verify.seg.contains_loop.body s x y.1 y.2)
    (fun y => y.2 = true → x ∈ s.val) (fun b => b = true → x ∈ s.val)
    ?_ ?_ (0#usize, false) true (fun h => by cases h) h rfl
  · rintro ⟨i, f⟩ y' hy hb
    unfold opt_verify.seg.contains_loop.body at hb
    by_cases hi : i < Slice.len s
    · rw [if_pos hi] at hb
      by_cases hf : f = true
      · rw [if_pos hf] at hb; cases Result.ok_injective hb
      · rw [if_neg hf] at hb
        obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        intro ht
        simp only [decide_eq_true_eq] at ht
        subst ht
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
        exact List.getElem_mem hlt
    · rw [if_neg hi] at hb; cases Result.ok_injective hb
  · rintro ⟨i, f⟩ b hy hb
    unfold opt_verify.seg.contains_loop.body at hb
    by_cases hi : i < Slice.len s
    · rw [if_pos hi] at hb
      by_cases hf : f = true
      · rw [if_pos hf] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e; exact hy
      · rw [if_neg hf] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
    · rw [if_neg hi] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hy

/-- One node's check in `mach_tree_ok`'s loop (its `match`, verbatim): whether the node may be in
a machine tree, and the children to visit. -/
def nodeCheck (ar : Arena) (ok1 : Bool) (node : BeamcCore.Opt.ssa_sym.sym.Node) :
    Result (Bool × U32 × U32) := do
  match node with
  | BeamcCore.Opt.ssa_sym.sym.Node.Val _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Int _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.AtomC _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.NilC =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.FloatC _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.LitC _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.I64C _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.BoolC _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.F64C _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Op _ _ _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Fails _ _ _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Imm _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Fresh _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.SpEntry =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Ctx =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Csr _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.CallRet _ _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.CallExc _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Add a1 b4 => ok (ok1, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.Sub a1 b4 => ok (ok1, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.And a1 b4 => ok (ok1, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.Or a1 b4 => ok (ok1, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.Xor a1 b4 => ok (ok1, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.Mul a1 b4 => ok (ok1, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.Shift s1 a1 _ =>
    ok (s1 <= 2#u8, a1, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Load _ _ =>
    ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.SetCC c a1 b4 =>
    do
    let fa ← opt_verify.seg.is_in_flags ar a1
    let fb ← opt_verify.seg.is_in_flags ar b4
    if fa
    then
      if c <= 12#u8
      then
        let b5 ← if fa
                   then ok fb
                   else ok false
        ok (b5, opt_verify.seg.NONE, opt_verify.seg.NONE)
      else ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
    else
      if fb
      then
        if c <= 12#u8
        then
          let b5 ← if fa
                     then ok fb
                     else ok false
          ok (b5, opt_verify.seg.NONE, opt_verify.seg.NONE)
        else ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
      else ok (c <= 11#u8, a1, b4)
  | BeamcCore.Opt.ssa_sym.sym.Node.Literal _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.XEntry _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.XRet =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.PrimDesc _ =>
    ok (ok1, opt_verify.seg.NONE, opt_verify.seg.NONE)
  | BeamcCore.Opt.ssa_sym.sym.Node.Opaque _ a1 _ =>
    do
    let o ← certcheck_mach.leaf node
    match o with
    | none => ok (false, opt_verify.seg.NONE, opt_verify.seg.NONE)
    | some l =>
      let (b4, i1) ←
        match l with
        | certcheck_mach.Leaf.Reg _ =>
          ok (ok1, opt_verify.seg.NONE)
        | certcheck_mach.Leaf.Flags =>
          ok (false, opt_verify.seg.NONE)
        | certcheck_mach.Leaf.Mem _ w =>
          do
          let ok3 ← opt_verify.seg.mem_width_ok w
          ok (ok3, a1)
      ok (b4, i1, opt_verify.seg.NONE)

theorem shift_allowed {s : U8} (h : s.val ≤ 2) : (shiftOfCode s.val).isSome = true := by
  have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 := by omega
  rcases this with h0 | h0 | h0 <;> rw [h0] <;> rfl

/-- **One node the walk accepts**: an allowed node, not the flags leaf, whose children are the two
it pushes (or a `SetCC` on the flags leaf). -/
theorem node_ok {ar : Arena} {x : U32} {node : BeamcCore.Opt.ssa_sym.sym.Node} {a b : U32}
    (hn : ar.nodes.val[x.val]? = some node) (h : nodeCheck ar true node = ok (true, a, b)) :
    ∃ w, (wArena ar)[x.val]? = some w ∧ allowedW w = true ∧ w ≠ .InFlags ∧
      (FlagSet (wArena ar) w ∨
        (∀ c a' b', w = .SetCC c a' b' → c.val ≤ 11) ∧ ∀ k ∈ kidsW w, k = a ∨ k = b) := by
  have hw : (wArena ar)[x.val]? = some (ofExtractedLeaf node) := by rw [wArena_get, hn]; rfl
  refine ⟨_, hw, ?_⟩
  cases node
  case Shift s1 a1 k1 =>
    simp only [nodeCheck, Result.ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
    obtain ⟨hs, rfl, rfl⟩ := h
    refine ⟨?_, by simp [ofExtractedLeaf, decodeLeaf, ofExtracted],
      .inr (by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW])⟩
    simp only [ofExtractedLeaf, decodeLeaf, ofExtracted, Option.getD_none, allowedW]
    exact shift_allowed (by scalar_tac)
  case SetCC c a1 b1 =>
    simp only [nodeCheck] at h
    obtain ⟨fa, hfa, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨fb, hfb, h⟩ := (bind_eq_ok _ _ _).mp h
    have hw' : ofExtractedLeaf (.SetCC c a1 b1) = .SetCC c a1 b1 := rfl
    rw [hw']
    have hc : ∀ (o : Bool), o = true → c ≤ 12#u8 → allowedW (.SetCC c a1 b1) = true := by
      intro _ _ hc; simp only [allowedW, decide_eq_true_eq]; scalar_tac
    by_cases hfat : fa = true
    · rw [if_pos hfat] at h
      by_cases hc12 : c ≤ 12#u8
      · rw [if_pos hc12] at h
        obtain ⟨b5, hb5, h⟩ := (bind_eq_ok _ _ _).mp h
        rw [if_pos hfat] at hb5
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        have hfbt : fb = true := Result.ok_injective hb5
        subst hfat hfbt
        exact ⟨hc true rfl hc12, by simp, .inl ⟨c, a1, b1, rfl,
          by rw [is_in_flags_true hfa]; rfl, by rw [is_in_flags_true hfb]; rfl⟩⟩
      · rw [if_neg hc12] at h; simp at h
    · rw [if_neg hfat] at h
      by_cases hfbt : fb = true
      · rw [if_pos hfbt] at h
        by_cases hc12 : c ≤ 12#u8
        · rw [if_pos hc12] at h
          obtain ⟨b5, hb5, h⟩ := (bind_eq_ok _ _ _).mp h
          rw [if_neg hfat] at hb5
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          rw [← Result.ok_injective hb5] at e
          cases e.1
        · rw [if_neg hc12] at h; simp at h
      · rw [if_neg hfbt] at h
        simp only [Result.ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
        obtain ⟨hc11, rfl, rfl⟩ := h
        exact ⟨hc true rfl (Nat.le_trans hc11 (by decide)), by simp,
          .inr ⟨fun _ _ _ e => by cases e; exact hc11, by simp [kidsW]⟩⟩
  case Opaque k a1 b1 =>
    simp only [nodeCheck] at h
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    have dl := BeamcProofs.CertCheck.LeafDecode.leaf_decode ho
    cases o with
    | none => simp at h
    | some l =>
      simp only at h
      obtain ⟨⟨b4, i1⟩, hbi, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hw' : ofExtractedLeaf (.Opaque k a1 b1) = BeamcProofs.CertCheck.LeafDecode.leafW l := by
        simp [ofExtractedLeaf, dl]
      rw [hw']
      cases l with
      | Reg r =>
        have e := Result.ok_injective hbi
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, rfl⟩ := e
        exact ⟨by simp [BeamcProofs.CertCheck.LeafDecode.leafW, allowedW],
          by simp [BeamcProofs.CertCheck.LeafDecode.leafW],
          .inr ⟨fun _ _ _ e => by simp [BeamcProofs.CertCheck.LeafDecode.leafW] at e,
            by simp [BeamcProofs.CertCheck.LeafDecode.leafW, kidsW]⟩⟩
      | Flags =>
        have e := Result.ok_injective hbi
        simp only [Prod.mk.injEq] at e
        cases e.1
      | Mem a2 w2 =>
        obtain ⟨ok3, hok3, hbi⟩ := (bind_eq_ok _ _ _).mp hbi
        have e := Result.ok_injective hbi
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        -- the address of the decoded leaf is the node's operand
        have ha2 : a2 = a1 := by
          simp only [decodeLeaf, Option.map_some, BeamcProofs.CertCheck.LeafDecode.leafW] at dl
          split_ifs at dl <;> simp_all
        subst ha2
        have hw2 : w2.val = 1 ∨ w2.val = 2 ∨ w2.val = 4 ∨ w2.val = 8 := by
          unfold opt_verify.seg.mem_width_ok at hok3
          split_ifs at hok3 with h1 h2 h3
          · left; rw [h1]; rfl
          · right; left; rw [h2]; rfl
          · right; right; left; rw [h3]; rfl
          · have := (Result.ok_injective hok3)
            simp only [decide_eq_true_eq] at this
            right; right; right; rw [this]; rfl
        have hv : (BitVec.ofNat 8 w2.val).toNat = w2.val := by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by scalar_tac)
        refine ⟨?_, by simp [BeamcProofs.CertCheck.LeafDecode.leafW],
          .inr ⟨fun _ _ _ e => by simp [BeamcProofs.CertCheck.LeafDecode.leafW] at e,
            by simp [BeamcProofs.CertCheck.LeafDecode.leafW, kidsW]⟩⟩
        simp only [BeamcProofs.CertCheck.LeafDecode.leafW, allowedW, decide_eq_true_eq]
        have hv' : (BitVec.ofNat 8 w2.bv.toNat).toNat = w2.val := hv
        show (UScalar.val (⟨BitVec.ofNat 8 w2.val⟩ : U8)) = 1 ∨ _
        simp only [UScalar.val]
        rw [hv']
        exact hw2
  all_goals first
    | (simp [nodeCheck] at h; done)
    | (simp only [nodeCheck, Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl, rfl⟩ := h
       exact ⟨by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, allowedW],
         by simp [ofExtractedLeaf, decodeLeaf, ofExtracted],
         .inr ⟨fun _ _ _ e => by simp [ofExtractedLeaf, decodeLeaf, ofExtracted] at e,
           by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW]⟩⟩)

/-! ### The walk -/

/-- An allowed node's children are earlier nodes (`Arena.WF`). -/
theorem kids_lt {A : WArena} (wf : Arena.WF A) {i : Nat} {w : WNode} (hw : A[i]? = some w)
    (ha : allowedW w = true) : ∀ k ∈ kidsW w, k.val < i := by
  have h := wf i w hw
  cases w <;> simp_all [kidsW, allowedW, u]

theorem none_val' : opt_verify.seg.NONE.val = 4294967295 := by
  unfold opt_verify.seg.NONE; first | rfl | decide | (unfold core.num.U32.MAX; rfl)

/-- A child of an allowed node at a `U32` id is not `NONE`. -/
theorem kid_ne_none {A : WArena} (wf : Arena.WF A) {x : U32} {w : WNode} (hw : A[x.val]? = some w)
    (ha : allowedW w = true) {k : U32} (hk : k ∈ kidsW w) : k ≠ opt_verify.seg.NONE := by
  intro e
  have h1 := kids_lt wf hw ha k hk
  have h2 : x.val < 4294967296 := by scalar_tac
  rw [e, none_val'] at h1
  omega

theorem Proc.mono' {A : WArena} (wf : Arena.WF A) {S S' : List U32} {z : U32} (h : Proc A S z)
    (hs : ∀ k ∈ S, k ≠ opt_verify.seg.NONE → k ∈ S') : Proc A S' z := by
  obtain ⟨w, hw, ha, hf, hk⟩ := h
  exact ⟨w, hw, ha, hf, hk.imp id (fun ⟨hc, h⟩ => ⟨hc, fun k hk' => hs k (h k hk') (kid_ne_none wf hw ha hk')⟩)⟩

theorem mem_pop {l : List U32} {i : Nat} (hi : i + 1 = l.length) {k : U32} (hk : k ∈ l) :
    k ∈ l.take i ∨ k = l[i]'(by omega) := by
  have e : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  have hd : l.drop i = [l[i]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    simp [List.drop_eq_nil_of_le (show l.length ≤ i + 1 by omega)]
  rw [e, hd] at hk
  rcases List.mem_append.mp hk with h | h
  · exact .inl h
  · exact .inr (by simpa using h)

set_option maxHeartbeats 3000000 in
/-- **One step of `mach_tree_ok`'s walk keeps `MInv`.** -/
theorem mt_body {ar : Arena} {root : U32} (hroot : root ≠ opt_verify.seg.NONE)
    (wf : Arena.WF (wArena ar)) {st sn : alloc.vec.Vec U32} {okb : Bool}
    {y' : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (inv : MInv (wArena ar) root (st, sn, okb))
    (h : opt_verify.seg.mach_tree_ok_loop.body ar st sn okb = ok (cont y')) :
    MInv (wArena ar) root y' := by
  unfold opt_verify.seg.mach_tree_ok_loop.body at h
  by_cases hok : okb = true
  swap
  · rw [if_neg hok] at h; cases Result.ok_injective h
  subst hok
  rw [if_pos (rfl : true = true)] at h
  obtain ⟨be, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hbt : be = true
  · rw [if_pos hbt] at h; cases Result.ok_injective h
  rw [if_neg hbt] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st1, hst1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
  have hiv : i.val + 1 = st.val.length := by
    have e := UScalar.sub_equiv (alloc.vec.Vec.len st) 1#usize
    rw [hi] at e
    simp at e
    have hl : (alloc.vec.Vec.len st).val = st.val.length := by
      simp [alloc.vec.Vec.len_val]
    first | omega | scalar_tac
  have hst1v : st1.val = st.val.take i.val := by
    have sp := alloc.vec.Vec.resize_spec core.clone.CloneU32 st i 0#u32 rfl
    rw [hst1] at sp
    have e := (WP.spec_ok st1).mp sp
    rw [e]
    simp [List.resize, show i.val - st.val.length = 0 by omega]
  have pop : ∀ k ∈ st.val, k ∈ st1.val ∨ k = st.val[i.val] := fun k hk => by
    rw [hst1v]; exact mem_pop hiv hk
  obtain ⟨hP, hR⟩ := inv rfl
  simp only at hP hR
  by_cases hxn : st.val[i.val] = opt_verify.seg.NONE
  · rw [if_pos hxn] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    intro _
    refine ⟨fun z hz => (hP z hz).mono' wf fun k hk hkn => ?_, ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      · rcases pop k hk with hk | rfl
        · exact List.mem_append_right _ hk
        · exact absurd hxn hkn
    · rcases hR with hr | hr
      · exact .inl hr
      · rcases pop root hr with hr | rfl
        · exact .inr hr
        · exact absurd hxn hroot
  rw [if_neg hxn] at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb1t : b1 = true
  · rw [if_pos hb1t] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e hb1t
    have hxs : st.val[i.val] ∈ sn.val := by
      have := contains_true hb1
      simpa [BeamcProofs.Ssa.deref_val] using this
    intro _
    refine ⟨fun z hz => (hP z hz).mono fun k hk => ?_, ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      · rcases pop k hk with hk | rfl
        · exact List.mem_append_right _ hk
        · exact List.mem_append_left _ hxs
    · rcases hR with hr | hr
      · exact .inl hr
      · rcases pop root hr with hr | rfl
        · exact .inr hr
        · exact .inl hxs
  rw [if_neg hb1t] at h
  obtain ⟨sn1, hsn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hsn1v := vec_push_ok hsn1
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb2t : b2 = true
  swap
  · rw [if_neg hb2t] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.cont.injEq] at e
    subst e
    intro hf; cases hf
  rw [if_pos hb2t] at h
  obtain ⟨node, hnode, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok2, a, b3⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  have hm' : nodeCheck ar true node = ok (ok2, a, b3) := hm
  change Aeneas.Std.bind (if (a != opt_verify.seg.NONE) = true then alloc.vec.Vec.push st1 a
    else ok st1) _ = _ at h
  obtain ⟨st2, hst2, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the pushed children
  have h2 : (∀ k ∈ st1.val, k ∈ st2.val) ∧ (a ≠ opt_verify.seg.NONE → a ∈ st2.val) := by
    by_cases ha : (a != opt_verify.seg.NONE) = true
    · rw [if_pos ha] at hst2
      rw [vec_push_ok hst2]
      exact ⟨fun k hk => List.mem_append_left _ hk, fun _ => by simp⟩
    · rw [if_neg ha] at hst2
      cases Result.ok_injective hst2
      exact ⟨fun k hk => hk, fun hne => absurd (by simpa using hne) ha⟩
  have h3 : ∃ stF : alloc.vec.Vec U32, y' = (stF, sn1, ok2) ∧ (∀ k ∈ st2.val, k ∈ stF.val) ∧
      (b3 ≠ opt_verify.seg.NONE → b3 ∈ stF.val) := by
    by_cases hb : (b3 != opt_verify.seg.NONE) = true
    · rw [if_pos hb] at h
      obtain ⟨st3, hst3, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      refine ⟨st3, e.symm, fun k hk => ?_, fun _ => ?_⟩
      · rw [vec_push_ok hst3]; exact List.mem_append_left _ hk
      · rw [vec_push_ok hst3]; simp
    · rw [if_neg hb] at h
      have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq] at e
      exact ⟨st2, e.symm, fun k hk => hk, fun hne => absurd (by simpa using hne) hb⟩
  obtain ⟨stF, rfl, hF, hFb⟩ := h3
  intro hok2
  simp only at hok2
  subst hok2
  have gn := BeamcProofs.CertCheck.ArenaOk.get_ok hnode
  obtain ⟨w, hw, ha, hfl, hk⟩ := node_ok gn hm'
  have hsub : ∀ k ∈ sn.val ++ st.val, k ∈ sn1.val ++ stF.val := fun k hk => by
    rw [hsn1v]
    rcases List.mem_append.mp hk with hk | hk
    · exact List.mem_append_left _ (List.mem_append_left _ hk)
    · rcases pop k hk with hk | rfl
      · exact List.mem_append_right _ (hF k (h2.1 k hk))
      · exact List.mem_append_left _ (by simp)
  refine ⟨fun z hz => ?_, ?_⟩
  · simp only
    rw [hsn1v] at hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP z hz).mono hsub
    · obtain rfl : z = st.val[i.val] := by simpa using hz
      refine ⟨w, hw, ha, hfl, hk.imp id (fun ⟨hc, hk⟩ => ⟨hc, fun k hk' => ?_⟩)⟩
      have hkn := kid_ne_none wf hw ha hk'
      rcases hk k hk' with rfl | rfl
      · exact List.mem_append_right _ (hF _ (h2.2 hkn))
      · exact List.mem_append_right _ (hFb hkn)
  · simp only
    rcases hR with hr | hr
    · exact .inl (by rw [hsn1v]; exact List.mem_append_left _ hr)
    · rcases pop root hr with hr | rfl
      · exact .inr (hF _ (h2.1 _ hr))
      · exact .inl (by rw [hsn1v]; simp)

/-- `mach_tree_ok`'s loop stops only on `ok = false` or an empty stack. -/
theorem mt_done {ar : Arena} {st sn : alloc.vec.Vec U32} {okb b : Bool}
    (h : opt_verify.seg.mach_tree_ok_loop.body ar st sn okb = ok (done b)) :
    b = okb ∧ (okb = true → st.val = []) := by
  unfold opt_verify.seg.mach_tree_ok_loop.body at h
  by_cases hok : okb = true
  swap
  · rw [if_neg hok] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    exact ⟨e.symm, fun h => absurd h hok⟩
  rw [if_pos hok] at h
  obtain ⟨be, hbe, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hbt : be = true
  · rw [if_pos hbt] at h
    have e := Result.ok_injective h
    simp only [ControlFlow.done.injEq] at e
    refine ⟨e.symm, fun _ => ?_⟩
    have hbe' : alloc.vec.Vec.is_empty st = ok be := hbe
    unfold alloc.vec.Vec.is_empty at hbe'
    have := Result.ok_injective hbe'
    rw [hbt] at this
    have hl : st.val.length = 0 := by simpa using this.symm
    exact List.eq_nil_of_length_eq_zero hl
  exfalso
  rw [if_neg hbt] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try simp only at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    · cases Result.ok_injective h
  · cases Result.ok_injective h

theorem flagsLeaf_some {A : WArena} {k : Nat} (h : isFlagsLeaf A[k]? = true) :
    A[k]? = some .InFlags := by
  cases hk : A[k]? with
  | none => rw [hk] at h; simp [isFlagsLeaf] at h
  | some w => rw [hk] at h; cases w <;> simp_all [isFlagsLeaf]

theorem inFlags_tree {A : WArena} {k : Nat} (h : A[k]? = some .InFlags) : MachTree A k :=
  .mk h rfl (by simp [flagsPlaced, kidsW]) (by simp [kidsW]) (by simp [kidsW])

theorem notFlags_of_proc {A : WArena} {S : List U32} {k : U32} (h : Proc A S k) :
    isFlagsLeaf A[k.val]? = false := by
  obtain ⟨w, hw, -, hf, -⟩ := h
  rw [hw]; cases w <;> simp_all [isFlagsLeaf]

theorem flagsPlaced_of {A : WArena} {w : WNode}
    (h : ∀ k ∈ kidsW w, isFlagsLeaf A[k.val]? = false)
    (hc : ∀ c a b, w = .SetCC c a b → c.val ≤ 11) : flagsPlaced A w := by
  cases w <;> simp_all [flagsPlaced, kidsW]

/-- **A closed set of checked nodes is made of machine trees** (by the operand order). -/
theorem closed_tree {A : WArena} (wf : Arena.WF A) {sn : List U32}
    (hP : ∀ x ∈ sn, Proc A sn x) : ∀ (n : Nat) (x : U32), x.val = n → x ∈ sn → MachTree A x.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hxn hx
    obtain ⟨w, hw, ha, hnf, hk⟩ := hP x hx
    have hlt := kids_lt wf hw ha
    rcases hk with ⟨c, a, b, rfl, hfa, hfb⟩ | ⟨hc11, hk⟩
    · refine .mk hw ha ?_ hlt ?_
      · simp only [flagsPlaced]; exact ⟨by rw [hfa, hfb], fun e => by rw [hfa] at e; cases e⟩
      · intro k hk
        simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact inFlags_tree (flagsLeaf_some hfa)
        · exact inFlags_tree (flagsLeaf_some hfb)
    · refine .mk hw ha (flagsPlaced_of (fun k hk' => notFlags_of_proc (hP k (hk k hk'))) hc11) hlt ?_
      · intro k hk'
        exact ih k.val (by rw [← hxn]; exact hlt k hk') k rfl (hk k hk')

/-- **`mach_tree_ok` is sound**: an accepted node other than `NONE` is a machine tree, and not the
flags leaf. -/
theorem machTree_of_ok {ar : Arena} (wf : Arena.WF (wArena ar)) {n : U32}
    (hn : n ≠ opt_verify.seg.NONE) (h : opt_verify.seg.mach_tree_ok ar n = ok true) :
    MachTree (wArena ar) n.val ∧ isFlagsLeaf (wArena ar)[n.val]? = false := by
  unfold opt_verify.seg.mach_tree_ok at h
  rw [if_neg hn] at h
  obtain ⟨stk, hstk, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold opt_verify.seg.mach_tree_ok_loop at h
  obtain ⟨sn, hP, hmem⟩ := loop_success
    (fun (y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) =>
      opt_verify.seg.mach_tree_ok_loop.body ar y.1 y.2.1 y.2.2)
    (MInv (wArena ar) n)
    (fun b => b = true → ∃ sn : List U32, (∀ x ∈ sn, Proc (wArena ar) sn x) ∧ n ∈ sn)
    (fun y y' hy hb => mt_body hn wf hy hb)
    (fun y b hy hb => by
      obtain ⟨hbv, hst⟩ := mt_done hb
      intro hbt
      subst hbv
      obtain ⟨hP, hR⟩ := hy hbt
      have he := hst hbt
      refine ⟨y.2.1.val, fun x hx => (hP x hx).mono fun k hk => ?_, ?_⟩
      · rw [he, List.append_nil] at hk; exact hk
      · rcases hR with hr | hr
        · exact hr
        · rw [he] at hr; simp at hr)
    (stk, alloc.vec.Vec.new U32, true) true
    (fun _ => ⟨fun x hx => by simp at hx, .inr (by rw [vec_push_ok hstk]; simp)⟩) h rfl
  exact ⟨closed_tree wf hP n.val n rfl hmem, notFlags_of_proc (hP n hmem)⟩

/-! ## `step_tree_ok`, `flags_shape_ok`, `check_segment` -/

theorem seg_none_eq : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
  unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl

theorem loc_eq_flags {l : opt_verify.seg.Loc} {b : Bool}
    (h : opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq l opt_verify.seg.Loc.Flags = ok b) :
    b = true ↔ l = .Flags := by
  cases l <;> simp [opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq,
    opt_verify.seg.Loc.read_discriminant] at h <;>
    first | (subst h; simp) | simp_all

/-- What `step_tree_ok` says of one write: a written value other than `NONE` is a machine tree or a
register's term comparison, not the flags leaf unless written to the flags; a memory
address is not `NONE`, and is a machine tree and not the flags leaf. -/
def WGood (A : WArena) (w : opt_verify.seg.Write) : Prop :=
  (w.val ≠ opt_verify.seg.NONE → (MachTree A w.val.val ∨
      (∃ r, w.loc = .Reg r) ∧ TermCmpNode A w.val.val) ∧
    (w.loc ≠ .Flags → isFlagsLeaf A[w.val.val]? = false)) ∧
  (∀ a wd, w.loc = .Mem a wd → a ≠ opt_verify.seg.NONE ∧ MachTree A a.val ∧
    isFlagsLeaf A[a.val]? = false)

/-- **`term_cmp_write_ok` true: a register's term comparison** over two machine trees. -/
theorem term_cmp_write_true {ar : Arena} (wf : Arena.WF (wArena ar)) {st : opt_verify.seg.SymStep}
    {w : opt_verify.seg.Write} (h : opt_verify.seg.term_cmp_write_ok ar st w = ok true) :
    (∃ r, w.loc = .Reg r) ∧ TermCmpNode (wArena ar) w.val.val := by
  have hS : certcheck_mach.OPQ_TERM_CMP_SEG.val = 2080374784 := by
    simp [certcheck_mach.OPQ_TERM_CMP_SEG]
  unfold opt_verify.seg.term_cmp_write_ok at h
  split at h
  · cases Result.ok_injective h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · cases Result.ok_injective h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨reg, hreg, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have gn := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> try (simp only at h; cases Result.ok_injective h)
  rename_i k a b2
  simp only at h
  obtain ⟨seg, hseg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hr : reg = true := by
    by_contra hn; rw [if_neg hn] at h; cases Result.ok_injective h
  rw [if_pos hr] at h
  have hsg : seg = true := by
    by_contra hn; rw [if_neg hn] at h; cases Result.ok_injective h
  rw [if_pos hsg] at h
  have ha : (a != opt_verify.seg.NONE) = true := by
    by_contra hn; rw [if_neg hn] at h; cases Result.ok_injective h
  rw [if_pos ha] at h
  have hb2 : (b2 != opt_verify.seg.NONE) = true := by
    by_contra hn; rw [if_neg hn] at h; cases Result.ok_injective h
  rw [if_pos hb2] at h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  have hb3t : b3 = true := by
    by_contra hn; rw [if_neg hn] at h; cases Result.ok_injective h
  rw [if_pos hb3t] at h
  rw [hb3t] at hb3
  rw [hsg] at hseg
  rw [hr] at hreg
  have ha' : a ≠ opt_verify.seg.NONE := by simpa using ha
  have hb' : b2 ≠ opt_verify.seg.NONE := by simpa using hb2
  obtain ⟨ma, fa⟩ := machTree_of_ok wf ha' hb3
  obtain ⟨mb, fb⟩ := machTree_of_ok wf hb' h
  refine ⟨?_, ?_⟩
  · cases hl : w.loc with
    | Reg r => exact ⟨r, rfl⟩
    | Mem x y => rw [hl] at hreg; cases Result.ok_injective hreg
    | Flags => rw [hl] at hreg; cases Result.ok_injective hreg
  have hk : ∃ x, k.val = 2080374784 + x ∧ x < 2 := by
    split at hseg
    · rename_i e; exact ⟨0, by rw [e, hS], by omega⟩
    · obtain ⟨i, hi, hseg⟩ := (bind_eq_ok _ _ _).mp hseg
      split at hseg
      · rename_i e
        have hiv := UScalar.add_equiv certcheck_mach.OPQ_TERM_CMP_SEG 1#u32
        rw [hi] at hiv
        have h1 : (1#u32 : U32).val = 1 := rfl
        have h2 := hiv.2.1
        rw [hS, h1] at h2
        exact ⟨1, by rw [e]; omega, by omega⟩
      · cases Result.ok_injective hseg
  obtain ⟨x, hkx, hx⟩ := hk
  refine ⟨k, a, b2, x, ?_, hkx, hx, by rw [← seg_none_eq]; exact ha', by rw [← seg_none_eq]; exact hb',
    ma, mb, fa, fb⟩
  rw [wArena_get, gn]
  simp only [Option.map_some, ofExtractedLeaf, decodeLeaf, Option.some.injEq]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rfl

theorem loc_tree_good {ar : Arena} (wf : Arena.WF (wArena ar)) {l : opt_verify.seg.Loc}
    (h : opt_verify.seg.loc_tree_ok ar l = ok true) :
    ∀ a wd, l = .Mem a wd → a ≠ opt_verify.seg.NONE ∧ MachTree (wArena ar) a.val ∧
      isFlagsLeaf (wArena ar)[a.val]? = false := by
  intro a wd hl
  subst hl
  have h' : (if a != opt_verify.seg.NONE then opt_verify.seg.mach_tree_ok ar a
      else ok false) = ok true := h
  by_cases ha : a = opt_verify.seg.NONE
  · rw [if_neg (by simp [ha])] at h'
    cases Result.ok_injective h'
  · rw [if_pos (by simp [bne_iff_ne, ha])] at h'
    exact ⟨ha, machTree_of_ok wf ha h'⟩

set_option maxHeartbeats 1000000 in
theorem write_good {ar : Arena} (wf : Arena.WF (wArena ar)) {st : opt_verify.seg.SymStep}
    {w : opt_verify.seg.Write}
    {b keep cmp : Bool}
    (hb : opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq w.loc opt_verify.seg.Loc.Flags = ok b)
    (hkeep : (if b then opt_verify.seg.is_in_flags ar w.val else ok false) = ok keep)
    (hc : opt_verify.seg.term_cmp_write_ok ar st w = ok cmp)
    (h : (if keep then opt_verify.seg.loc_tree_ok ar w.loc
      else if cmp then opt_verify.seg.loc_tree_ok ar w.loc
      else do
        let b1 ← opt_verify.seg.mach_tree_ok ar w.val
        if b1 then opt_verify.seg.loc_tree_ok ar w.loc else ok false) = ok true) :
    WGood (wArena ar) w := by
  by_cases hkt : keep = true
  · rw [if_pos hkt] at h
    subst hkt
    have hbt : b = true := by
      by_contra hn; rw [if_neg hn] at hkeep; cases Result.ok_injective hkeep
    rw [if_pos hbt] at hkeep
    have hf := is_in_flags_true hkeep
    have hl := (loc_eq_flags hb).mp hbt
    exact ⟨fun _ => ⟨.inl (inFlags_tree hf), fun hn => absurd hl hn⟩, loc_tree_good wf h⟩
  · rw [if_neg hkt] at h
    by_cases hcf : cmp = true
    · subst hcf
      rw [if_pos rfl] at h
      obtain ⟨hr, tc⟩ := term_cmp_write_true wf hc
      refine ⟨fun _ => ⟨.inr ⟨hr, tc⟩, fun _ => ?_⟩, loc_tree_good wf h⟩
      obtain ⟨c, a, b, x, hn, -⟩ := tc
      rw [hn]; rfl
    rw [if_neg hcf] at h
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    by_cases hb1t : b1 = true
    · rw [if_pos hb1t] at h
      subst hb1t
      exact ⟨fun hn => (machTree_of_ok wf hn hb1).imp .inl (fun hf _ => hf), loc_tree_good wf h⟩
    · rw [if_neg hb1t] at h; cases Result.ok_injective h

set_option maxHeartbeats 1000000 in
/-- **`step_tree_ok`'s write loop**: every write of an accepted step is `WGood`. -/
theorem step_tree_good {ar : Arena} (wf : Arena.WF (wArena ar)) {st : opt_verify.seg.SymStep}
    (h : opt_verify.seg.step_tree_ok ar st = ok true) :
    ∀ (k : Nat) (w : opt_verify.seg.Write), st.writes.val[k]? = some w → WGood (wArena ar) w := by
  unfold opt_verify.seg.step_tree_ok at h
  obtain ⟨ok1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok2, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok2 : ok2 = true := by
    by_contra hn; rw [if_neg hn] at h; exact hn (Result.ok_injective h)
  subst hok2
  unfold opt_verify.seg.step_tree_ok_loop at hl
  refine loop_success
    (fun (y : Bool × Usize) => opt_verify.seg.step_tree_ok_loop.body ar st.kind st.writes
      st.fails st.exit st.next y.1 y.2)
    (fun y => y.1 = true → ∀ (k : Nat) (w : opt_verify.seg.Write), k < y.2.val →
      st.writes.val[k]? = some w → WGood (wArena ar) w)
    (fun b => b = true → ∀ (k : Nat) (w : opt_verify.seg.Write), st.writes.val[k]? = some w →
      WGood (wArena ar) w)
    ?_ ?_ (ok1, 0#usize) true (fun _ k _ hk' => by simp at hk') hl rfl
  · rintro ⟨okb, i⟩ y' hy hb
    try dsimp only at hy hb ⊢
    unfold opt_verify.seg.step_tree_ok_loop.body at hb
    by_cases hi : i < alloc.vec.Vec.len st.writes
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨w1, hw1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨b, hbl, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨keep, hkeep, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨cmp, hcmp, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨okw, hokw, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hw1
        have hi2v : i2.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [hi2] at this; simp at this; omega
        intro hokw' k w hk' hkw
        simp only at hokw' hk'
        subst hokw'
        rw [hi2v] at hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
        · exact hy hok k w hk' hkw
        · rw [List.getElem?_eq_getElem hlt] at hkw
          cases hkw
          exact write_good wf (st := st) hbl hkeep hcmp hokw
      · rw [if_neg hok] at hb; cases Result.ok_injective hb
    · rw [if_neg hi] at hb; cases Result.ok_injective hb
  · rintro ⟨okb, i⟩ b hy hb
    try dsimp only at hy hb ⊢
    unfold opt_verify.seg.step_tree_ok_loop.body at hb
    by_cases hi : i < alloc.vec.Vec.len st.writes
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hok] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro ht; exact absurd ht hok
    · rw [if_neg hi] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro ht k w hkw
      have hkl : k < st.writes.val.length := (List.getElem?_eq_some_iff.mp hkw).1
      have : ¬ i.val < (alloc.vec.Vec.len st.writes).val := hi
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      exact hy ht k w (by omega) hkw

/-- A flags write other than `NONE` is not a `Fresh` node (`flags_write_ok`). -/
theorem flags_write_good {ar : Arena} {w : opt_verify.seg.Write}
    (h : opt_verify.seg.flags_write_ok ar w = ok true) :
    w.loc = .Flags → w.val ≠ opt_verify.seg.NONE → ∀ kk, (wArena ar)[w.val.val]? ≠ some (.Fresh kk) := by
  intro hl hn kk hf
  unfold opt_verify.seg.flags_write_ok at h
  rw [hl] at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbf : b = false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      opt_verify.seg.Loc.Insts.CoreCmpPartialEqLoc.eq, opt_verify.seg.Loc.read_discriminant,
      lift] at hb
    first | exact hb.symm | exact hb
  subst hbf
  rw [if_neg (by simp)] at h
  rw [if_neg hn] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only at h
  split at h
  · cases Result.ok_injective h
  obtain ⟨n, hn', h⟩ := (bind_eq_ok _ _ _).mp h
  have gn := BeamcProofs.CertCheck.ArenaOk.get_ok hn'
  rw [wArena_get, gn] at hf
  simp only [Option.map_some, Option.some.injEq] at hf
  cases n <;> simp [ofExtractedLeaf, decodeLeaf, ofExtracted] at hf
  case Fresh k =>
    try simp only at h
    obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
    unfold certcheck_mach.in_flags at hn1
    cases Result.ok_injective hn1
    have := BeamcProofs.CertCheck.Samples.node_eq_true h
    cases this
  case Opaque k a b =>
    split_ifs at hf <;> simp at hf

/-- `flags_shape_ok` checks every write. -/
theorem flags_shape_good {ar : Arena} {ws : Slice opt_verify.seg.Write}
    (h : opt_verify.seg.flags_shape_ok ar ws = ok true) :
    ∀ (k : Nat) (w : opt_verify.seg.Write), ws.val[k]? = some w →
      opt_verify.seg.flags_write_ok ar w = ok true := by
  unfold opt_verify.seg.flags_shape_ok opt_verify.seg.flags_shape_ok_loop at h
  refine loop_success
    (fun (y : Bool × Usize) => opt_verify.seg.flags_shape_ok_loop.body ar ws y.1 y.2)
    (fun y => y.1 = true → ∀ (k : Nat) (w : opt_verify.seg.Write), k < y.2.val →
      ws.val[k]? = some w → opt_verify.seg.flags_write_ok ar w = ok true)
    (fun b => b = true → ∀ (k : Nat) (w : opt_verify.seg.Write), ws.val[k]? = some w →
      opt_verify.seg.flags_write_ok ar w = ok true)
    ?_ ?_ (true, 0#usize) true (fun _ k _ hk' => by simp at hk') h rfl
  · rintro ⟨okb, i⟩ y' hy hb
    try dsimp only at hy hb ⊢
    unfold opt_verify.seg.flags_shape_ok_loop.body at hb
    by_cases hi : i < Slice.len ws
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨w1, hw1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨okw, hokw, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw1
        have hi2v : i2.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [hi2] at this; simp at this; omega
        intro hokw' k w hk' hkw
        simp only at hokw' hk'
        subst hokw'
        rw [hi2v] at hk'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
        · exact hy hok k w hk' hkw
        · rw [List.getElem?_eq_getElem hlt] at hkw
          cases hkw
          exact hokw
      · rw [if_neg hok] at hb; cases Result.ok_injective hb
    · rw [if_neg hi] at hb; cases Result.ok_injective hb
  · rintro ⟨okb, i⟩ b hy hb
    try dsimp only at hy hb ⊢
    unfold opt_verify.seg.flags_shape_ok_loop.body at hb
    by_cases hi : i < Slice.len ws
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hok] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro ht; exact absurd ht hok
    · rw [if_neg hi] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro ht k w hkw
      have hkl : k < ws.val.length := (List.getElem?_eq_some_iff.mp hkw).1
      have : ¬ i.val < (Slice.len ws).val := hi
      simp only [Slice.len_val, Slice.length] at this
      exact hy ht k w (by omega) hkw

theorem loop2_false {ar : Arena} {v : alloc.vec.Vec (U32 × opt_verify.seg.SegEnd)} {e : Usize}
    {b : Bool} (h : opt_verify.seg.check_segment_loop2 ar v false e = ok b) : b = false := by
  unfold opt_verify.seg.check_segment_loop2 at h
  refine loop_success
    (fun (y : Bool × Usize) => opt_verify.seg.check_segment_loop2.body ar v y.1 y.2)
    (fun y => y.1 = false) (fun b => b = false) ?_ ?_ (false, e) b rfl h
  · rintro ⟨okb, i⟩ y' hy hb
    try dsimp only at hy hb ⊢
    subst hy
    unfold opt_verify.seg.check_segment_loop2.body at hb
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    split at hb <;> cases Result.ok_injective hb
  · rintro ⟨okb, i⟩ b hy hb
    try dsimp only at hy hb ⊢
    subst hy
    unfold opt_verify.seg.check_segment_loop2.body at hb
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    split at hb <;>
      (have e := Result.ok_injective hb; simp only [ControlFlow.done.injEq] at e; exact e.symm)

/-- A step index `fwd` accepts is a later step of the segment. -/
theorem fwd_ok {t : Std.U32} {i n : Usize} (h : opt_verify.seg.fwd t i n = ok true) :
    t ≠ opt_verify.seg.NONE ∧ i.val < t.val ∧ t.val < n.val := by
  unfold opt_verify.seg.fwd at h
  have hv : (UScalar.cast .Usize t).val = t.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  by_cases h1 : (t != opt_verify.seg.NONE) = true
  · rw [if_pos h1] at h
    simp only [lift, bind_ok] at h
    split at h
    · have h2 : UScalar.cast .Usize t < n := by simpa using Result.ok_injective h
      exact ⟨by simpa using h1, by scalar_tac, by scalar_tac⟩
    · simp at h
  · rw [if_neg h1] at h
    simp at h

/-- A `Branch`'s arms are later steps of the segment. -/
def ArmsFwd (j : Nat) (k : opt_verify.seg.StepKind) : Prop :=
  ∀ cd th el, k = .Branch cd th el →
    (th ≠ opt_verify.seg.NONE ∧ j < th.val) ∧ (el ≠ opt_verify.seg.NONE ∧ j < el.val)

set_option maxHeartbeats 1000000 in
/-- **`check_segment`'s step loop**: every step of an accepted segment passes `flags_shape_ok` and
`step_tree_ok`, and a branch goes forward. -/
theorem check_segment_steps_fwd {ar : Arena} {s : opt_verify.seg.Segment}
    (h : opt_verify.seg.check_segment ar s = ok true) :
    ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      opt_verify.seg.flags_shape_ok ar (alloc.vec.Vec.deref stp.writes) = ok true ∧
      opt_verify.seg.step_tree_ok ar stp = ok true ∧ ArmsFwd j stp.kind := by
  unfold opt_verify.seg.check_segment at h
  obtain ⟨listed, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ok1, listed1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only at h
  obtain ⟨ok2, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  have hok2 : ok2 = true := by
    by_contra hn
    have : ok2 = false := by simpa using hn
    subst this
    exact absurd (loop2_false h) (by simp)
  subst hok2
  unfold opt_verify.seg.check_segment_loop1 at hl
  refine loop_success
    (fun (y : Bool × Usize) => opt_verify.seg.check_segment_loop1.body ar s.steps
      (alloc.vec.Vec.len s.steps) listed1 y.1 y.2)
    (fun y => y.1 = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), j < y.2.val →
      s.steps.val[j]? = some stp →
      opt_verify.seg.flags_shape_ok ar (alloc.vec.Vec.deref stp.writes) = ok true ∧
      opt_verify.seg.step_tree_ok ar stp = ok true ∧ ArmsFwd j stp.kind)
    (fun b => b = true → ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      opt_verify.seg.flags_shape_ok ar (alloc.vec.Vec.deref stp.writes) = ok true ∧
      opt_verify.seg.step_tree_ok ar stp = ok true ∧ ArmsFwd j stp.kind)
    ?_ ?_ (ok1, 0#usize) true (fun _ j _ hj => by simp at hj) hl rfl
  · rintro ⟨okb, i⟩ y' hy hb
    try dsimp only at hy hb ⊢
    unfold opt_verify.seg.check_segment_loop1.body at hb
    by_cases hi : i < alloc.vec.Vec.len s.steps
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨ss, hss, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨shape, t, e2⟩, hsh, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨o2, ho2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨o3, ho3, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨o4, ho4, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hss
        have hi2v : i2.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [hi2] at this; simp at this; omega
        intro ho4t j stp hj hjs
        simp only at ho4t hj
        subst ho4t
        rw [hi2v] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hy hok j stp hj hjs
        · rw [List.getElem?_eq_getElem hlt] at hjs
          cases hjs
          have h3 : o3 = true := by
            by_contra hn; rw [if_neg hn] at ho4; exact hn (Result.ok_injective ho4)
          rw [if_pos h3] at ho4
          have h2 : o2 = true := by
            by_contra hn; rw [if_neg hn] at ho3; rw [← Result.ok_injective ho3] at h3
            exact hn h3
          rw [if_pos h2] at ho3
          refine ⟨by rw [ho3, h3], ho4, fun cd th el hk => ?_⟩
          subst h2
          rw [hk] at hsh
          simp only [opt_verify.seg.step_shape] at hsh
          have es := Result.ok_injective hsh
          simp only [Prod.mk.injEq] at es
          obtain ⟨rfl, rfl, rfl⟩ := es
          rw [if_neg (by decide), if_pos rfl] at ho2
          split at ho2
          · split at ho2
            · obtain ⟨b, hb1, ho2⟩ := (bind_eq_ok _ _ _).mp ho2
              cases b with
              | true =>
                rw [if_pos rfl] at ho2
                have f1 := fwd_ok hb1
                have f2 := fwd_ok ho2
                exact ⟨⟨f1.1, f1.2.1⟩, f2.1, f2.2.1⟩
              | false => simp at ho2
            · simp at ho2
          · simp at ho2
      · rw [if_neg hok] at hb; cases Result.ok_injective hb
    · rw [if_neg hi] at hb; cases Result.ok_injective hb
  · rintro ⟨okb, i⟩ b hy hb
    try dsimp only at hy hb ⊢
    unfold opt_verify.seg.check_segment_loop1.body at hb
    by_cases hi : i < alloc.vec.Vec.len s.steps
    · rw [if_pos hi] at hb
      by_cases hok : okb = true
      · rw [if_pos hok] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hok] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        intro ht; exact absurd ht hok
    · rw [if_neg hi] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro ht j stp hjs
      have hjl : j < s.steps.val.length := (List.getElem?_eq_some_iff.mp hjs).1
      have : ¬ i.val < (alloc.vec.Vec.len s.steps).val := hi
      simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this
      exact hy ht j stp (by omega) hjs

/-- `check_segment_steps_fwd` without the arms. -/
theorem check_segment_steps {ar : Arena} {s : opt_verify.seg.Segment}
    (h : opt_verify.seg.check_segment ar s = ok true) :
    ∀ (j : Nat) (stp : opt_verify.seg.SymStep), s.steps.val[j]? = some stp →
      opt_verify.seg.flags_shape_ok ar (alloc.vec.Vec.deref stp.writes) = ok true ∧
      opt_verify.seg.step_tree_ok ar stp = ok true := fun j stp hs =>
  ⟨(check_segment_steps_fwd h j stp hs).1, (check_segment_steps_fwd h j stp hs).2.1⟩

/-- **E2-SEGSOUND-PREMISES (6)**: a step of a segment `check_segment` accepts, in an arena with the
operand order (`Arena.WF`, `Facts.wf`), meets `Walk.SegWF`. A memory write's address is not `NONE`:
`loc_tree_ok` refuses it (#2071, the former named premise `MemAddrs`). A term-compare write
(`term_cmp_write_ok`: a `Float` / BifCmp step without a failure condition) is `SegWF`'s second
case. -/
theorem segWF_of_check_segment {ar : Arena} (wf : Arena.WF (wArena ar))
    {s : opt_verify.seg.Segment} (h : opt_verify.seg.check_segment ar s = ok true)
    {j : Nat} {stp : opt_verify.seg.SymStep} (hs : s.steps.val[j]? = some stp) :
    Walk.SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes) := by
  obtain ⟨hf, ht⟩ := check_segment_steps h j stp hs
  have hg := step_tree_good wf ht
  have hfl := flags_shape_good hf
  have hv : (alloc.vec.Vec.deref stp.writes).val = stp.writes.val := BeamcProofs.Ssa.deref_val _
  have gk : ∀ k (hk : k < (alloc.vec.Vec.deref stp.writes).val.length),
      WGood (wArena ar) (alloc.vec.Vec.deref stp.writes).val[k] := fun k hk =>
    hg k _ (by rw [← hv]; exact List.getElem?_eq_getElem hk)
  have fk : ∀ k (hk : k < (alloc.vec.Vec.deref stp.writes).val.length),
      opt_verify.seg.flags_write_ok ar (alloc.vec.Vec.deref stp.writes).val[k] = ok true :=
    fun k hk => hfl k _ (List.getElem?_eq_getElem hk)
  refine ⟨fun k hk hn => ((gk k hk).1 (by rw [seg_none_eq]; exact hn)).1,
    fun k hk hn hl => ((gk k hk).1 (by rw [seg_none_eq]; exact hn)).2 hl,
    fun k hk a wd hl => ((gk k hk).2 a wd hl).2,
    fun k hk hl hn kk => flags_write_good (fk k hk) hl (by rw [seg_none_eq]; exact hn) kk⟩

end BeamcProofs.CertCheck.SegCheckSound
