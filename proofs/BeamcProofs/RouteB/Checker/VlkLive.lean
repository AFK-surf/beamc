import BeamcProofs.RouteB.Checker.WordRule
import BeamcProofs.CertCheck.Tactics

/-! # `value_leaves_kept`'s liveness (rule 9, B3; P1 12-15 04:27)

`certcheck_mach.path_check.value_leaves_kept ar2 a b wa wb` (V1b #1665) collects the value nodes
reachable from the operands `a` / `b` through value operands (`push_value_operands`, the `Op` /
`Fails` operands: `VKid`) and the word nodes reachable from the operand words `wa` / `wb` through
machine children (`push_word_operands`, which stops at value nodes: `Live.Kid`), and accepts when
every `Val` leaf of the first set is in the second. So the operand words' `LiveSub` gives the value
operands' `LiveVals` (`vlk_live`).

The walk runs over the arena `ar2` the rule has when it checks; the run reads the final arena `T`.
Value operands are topological in `T` (`absArena T` is `WF`, rule 8's invariant: `instr_sym`
interns operands first) and `T` names no node `NONE` (`T` is small), so every value node reachable
from `a` in `T` is reachable in `ar2` and the walk saw it (`ArenaWF`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf)
open BeamcProofs.Ssa (bind_eq_ok)

namespace Vlk

theorem none_val : (ssa_sym.sym.NONE : U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl

theorem ne_none_val {x : U32} (h : x ≠ ssa_sym.sym.NONE) : x.val ≠ 4294967295 := by
  intro e; apply h; apply UScalar.eq_of_val_eq; rw [e, none_val]

theorem contains_true {s : Slice U32} {x : U32}
    (h : certcheck_mach.path_check.contains_u32 s x = ok true) : x ∈ s.val := by
  unfold certcheck_mach.path_check.contains_u32 certcheck_mach.path_check.contains_u32_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → x ∈ s.val) (fun (r : Bool) => r = true → x ∈ s.val)
    ?_ ?_ _ _ (by intro e; cases e) h rfl
  · rintro ⟨found, i⟩ ⟨found', i'⟩ inv hb
    unfold certcheck_mach.path_check.contains_u32_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · obtain ⟨y, hy, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
      obtain ⟨f1, hf1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
      obtain ⟨rfl, rfl⟩ := hb
      intro ht
      split at hf1
      · rename_i he; rw [← he]; exact List.getElem_mem hlt
      · ok_inj hf1; subst hf1; exact inv ht
    · ok_inj hb
  · rintro ⟨found, i⟩ r inv hb
    unfold certcheck_mach.path_check.contains_u32_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · obtain ⟨y, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨f1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
    · ok_inj hb; subst hb; exact inv

theorem lt_len_iff {α : Type} (j : Usize) (v : alloc.vec.Vec α) :
    j < alloc.vec.Vec.len v ↔ j.val < v.val.length := by
  first
    | (rw [UScalar.lt_equiv, alloc.vec.Vec.len_val])
    | (simp [UScalar.lt_equiv])
    | (constructor <;> intro h <;> scalar_tac)

theorem cast_val {n : U32} {i : Usize} (h : lift (UScalar.cast .Usize n) = ok i) : i.val = n.val := by
  have ei : UScalar.cast .Usize n = i := by
    first | exact Result.ok_injective h | (simp only [lift] at h; exact Result.ok_injective h)
  rw [← ei]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

/-- `node_list` adds `n` (when it is a node) and nothing else. -/
theorem node_list_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {out out' : alloc.vec.Vec U32} {n : U32}
    (h : certcheck_mach.path_check.node_list ar out n = ok out') :
    out.val <+: out'.val ∧
    (∀ y ∈ out'.val, y ∈ out.val ∨ (y = n ∧ n ≠ ssa_sym.sym.NONE ∧ n.val < ar.nodes.val.length)) ∧
    (n ≠ ssa_sym.sym.NONE → n.val < ar.nodes.val.length → n ∈ out'.val) := by
  unfold certcheck_mach.path_check.node_list at h
  by_cases hn : n = ssa_sym.sym.NONE
  · have hb : ¬ ((n != ssa_sym.sym.NONE) = true) := by simp [hn]
    rw [if_neg hb] at h
    ok_inj h; subst h
    exact ⟨List.prefix_refl _, fun y hy => .inl hy, fun h' => absurd hn h'⟩
  · have hb : (n != ssa_sym.sym.NONE) = true := by simpa using hn
    rw [if_pos hb] at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have iv := cast_val hi
    dsimp only at h
    by_cases hl : i < alloc.vec.Vec.len ar.nodes
    · rw [if_pos hl] at h
      have hl' : n.val < ar.nodes.val.length := by
        have := (lt_len_iff _ _).mp hl
        omega
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      cases c
      · rw [if_neg (by simp)] at h
        have hv := BeamcProofs.CertCheck.ArenaOk.vec_push_val h
        refine ⟨by rw [hv]; exact List.prefix_append _ _, fun y hy => ?_, fun _ _ => by rw [hv]; simp⟩
        rw [hv] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact .inl hy
        · exact .inr ⟨List.mem_singleton.mp hy, hn, hl'⟩
      · rw [if_pos rfl] at h
        ok_inj h; subst h
        have hm := contains_true hc
        exact ⟨List.prefix_refl _, fun y hy => .inl hy, fun _ _ => by simpa using hm⟩
    · rw [if_neg hl] at h
      ok_inj h; subst h
      refine ⟨List.prefix_refl _, fun y hy => .inl hy, fun _ h2 => ?_⟩
      exfalso; apply hl
      exact (lt_len_iff _ _).mpr (by omega)

/-- Two `node_list`s. -/
theorem node_list2_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {out out' : alloc.vec.Vec U32}
    {a b : U32}
    (h : (do let o1 ← certcheck_mach.path_check.node_list ar out a
             certcheck_mach.path_check.node_list ar o1 b) = ok out') :
    out.val <+: out'.val ∧
    (∀ y ∈ out'.val, y ∈ out.val ∨ ((y = a ∨ y = b) ∧ y ≠ ssa_sym.sym.NONE ∧ y.val < ar.nodes.val.length)) ∧
    (a ≠ ssa_sym.sym.NONE → a.val < ar.nodes.val.length → a ∈ out'.val) ∧
    (b ≠ ssa_sym.sym.NONE → b.val < ar.nodes.val.length → b ∈ out'.val) := by
  obtain ⟨o1, h1, h2⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p1, m1, a1⟩ := node_list_spec h1
  obtain ⟨p2, m2, a2⟩ := node_list_spec h2
  refine ⟨p1.trans p2, fun y hy => ?_, fun x y => p2.subset (a1 x y), a2⟩
  rcases m2 y hy with hy | ⟨rfl, hne, hl⟩
  · rcases m1 y hy with hy | ⟨rfl, hne, hl⟩
    · exact .inl hy
    · exact .inr ⟨.inl rfl, hne, hl⟩
  · exact .inr ⟨.inr rfl, hne, hl⟩

theorem node_list2_spec' {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {out o1 out' : alloc.vec.Vec U32}
    {a b : U32} (h1 : certcheck_mach.path_check.node_list ar out a = ok o1)
    (h2 : certcheck_mach.path_check.node_list ar o1 b = ok out') :
    out.val <+: out'.val ∧
    (∀ y ∈ out'.val, y ∈ out.val ∨ ((y = a ∨ y = b) ∧ y ≠ ssa_sym.sym.NONE ∧ y.val < ar.nodes.val.length)) ∧
    (a ≠ ssa_sym.sym.NONE → a.val < ar.nodes.val.length → a ∈ out'.val) ∧
    (b ≠ ssa_sym.sym.NONE → b.val < ar.nodes.val.length → b ∈ out'.val) :=
  node_list2_spec ((bind_eq_ok _ _ _).mpr ⟨o1, h1, h2⟩)

/-- `y`'s value operands that are nodes are in `out`. -/
def Closed (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (out : List U32) (y : U32) : Prop :=
  ∀ o a b, (ar.nodes.val[y.val]? = some (.Op o a b) ∨ ar.nodes.val[y.val]? = some (.Fails o a b)) →
    (a ≠ ssa_sym.sym.NONE → a.val < ar.nodes.val.length → a ∈ out) ∧
    (b ≠ ssa_sym.sym.NONE → b.val < ar.nodes.val.length → b ∈ out)

theorem Closed.mono {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {l l' : List U32} {y : U32}
    (h : Closed ar l y) (p : l <+: l') : Closed ar l' y :=
  fun o a b e => ⟨fun x y => p.subset ((h o a b e).1 x y), fun x y => p.subset ((h o a b e).2 x y)⟩

/-- Pushing the value operands: the new entries are nodes, and `n` is closed after. -/
theorem push_value_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {out out' : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.push_operands ar n true out = ok out') :
    out.val <+: out'.val ∧
    (∀ y ∈ out'.val, y ∈ out.val ∨ (y ≠ ssa_sym.sym.NONE ∧ y.val < ar.nodes.val.length)) ∧
    Closed ar out'.val n := by
  unfold certcheck_mach.path_check.push_operands at h
  rw [if_pos rfl] at h
  unfold certcheck_mach.path_check.push_value_operands at h
  obtain ⟨nd, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  cases nd
  all_goals first
    | (ok_inj h; subst h
       refine ⟨List.prefix_refl _, fun y hy => .inl hy, fun o a b e => ?_⟩
       rcases e with e | e <;> rw [hn] at e <;> cases e)
    | (obtain ⟨p, m, ha, hb⟩ := node_list2_spec h
       refine ⟨p, fun y hy => ?_, fun o a b e => ?_⟩
       · rcases m y hy with hy | ⟨-, hne, hl⟩
         · exact .inl hy
         · exact .inr ⟨hne, hl⟩
       · rcases e with e | e <;> rw [hn] at e <;> cases e <;> exact ⟨ha, hb⟩)

theorem kid_of {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {x : U32} {nd : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : ar.nodes.val[x.val]? = some nd) {y : U32}
    (hv : isValueNode (ofExtractedLeaf nd) = false)
    (hk : y ∈ BeamcProofs.CertCheck.EvalStable.kidsW (ofExtractedLeaf nd)) :
    BeamcProofs.CertCheck.Live.Kid (wArena ar) x.val y.val :=
  ⟨ofExtractedLeaf nd, by rw [wArena_get, hn]; rfl, hv, y, hk, rfl⟩

/-- Pushing the machine children: every new entry is a `Live.Kid` of `n`. -/
theorem push_word_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {n : U32} {out out' : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.push_operands ar n false out = ok out') :
    out.val <+: out'.val ∧
    ∀ y ∈ out'.val, y ∈ out.val ∨ BeamcProofs.CertCheck.Live.Kid (wArena ar) n.val y.val := by
  unfold certcheck_mach.path_check.push_operands at h
  rw [if_neg (by simp)] at h
  unfold certcheck_mach.path_check.push_word_operands at h
  obtain ⟨nd, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  cases nd
  all_goals first
    | (ok_inj h; subst h
       exact ⟨List.prefix_refl _, fun y hy => .inl hy⟩)
    | (obtain ⟨p, m, -⟩ := node_list_spec h
       refine ⟨p, fun y hy => ?_⟩
       rcases m y hy with hy | ⟨rfl, hne, -⟩
       · exact .inl hy
       · exact .inr (kid_of hn (by simp [ofExtractedLeaf, decodeLeaf, isValueNode, BeamcProofs.SsaSym.W.ofExtracted])
           (by simp [ofExtractedLeaf, decodeLeaf, BeamcProofs.CertCheck.EvalStable.kidsW, BeamcProofs.SsaSym.W.ofExtracted])))
    | (obtain ⟨p, m, -⟩ := node_list2_spec h
       refine ⟨p, fun y hy => ?_⟩
       rcases m y hy with hy | ⟨hab, hne, -⟩
       · exact .inl hy
       · refine .inr (kid_of hn ?_ ?_)
         · simp only [ofExtractedLeaf, decodeLeaf]
           first
             | (simp [isValueNode, BeamcProofs.SsaSym.W.ofExtracted]; done)
             | (split_ifs <;> simp [isValueNode, BeamcProofs.SsaSym.W.ofExtracted])
         · have hy' := ne_none_val hne
           simp only [ofExtractedLeaf, decodeLeaf]
           first
             | (rcases hab with rfl | rfl <;>
                  simp [BeamcProofs.CertCheck.EvalStable.kidsW, BeamcProofs.SsaSym.W.ofExtracted]; done)
             | (split_ifs with h1 h2 h3
                · exfalso; rcases hab with rfl | rfl <;> omega
                · exfalso; rcases hab with rfl | rfl <;> omega
                · rcases hab with rfl | rfl
                  · simp [BeamcProofs.CertCheck.EvalStable.kidsW]
                  · exfalso; omega
                · rcases hab with rfl | rfl <;>
                    simp [BeamcProofs.CertCheck.EvalStable.kidsW, BeamcProofs.SsaSym.W.ofExtracted]))

/-- `collect_nodes`' loop keeps a property of the entries that each push keeps. -/
theorem collect_loop {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {values : Bool} (P : U32 → Prop)
    (hstep : ∀ y (o o' : alloc.vec.Vec U32), P y → (∀ z ∈ o.val, P z) →
      certcheck_mach.path_check.push_operands ar y values o = ok o' → ∀ z ∈ o'.val, P z)
    {out : alloc.vec.Vec U32} {okb : Bool} {i : Usize} {r : Bool × alloc.vec.Vec U32}
    (hinit : ∀ z ∈ out.val, P z)
    (h : certcheck_mach.path_check.collect_nodes_loop ar values out okb i = ok r) :
    ∀ z ∈ r.2.val, P z := by
  unfold certcheck_mach.path_check.collect_nodes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec U32 × Bool × Usize) => ∀ z ∈ st.1.val, P z)
    (fun (r : Bool × alloc.vec.Vec U32) => ∀ z ∈ r.2.val, P z) ?_ ?_ _ _ hinit h
  · rintro ⟨o, ok1, j⟩ ⟨o', ok2, j'⟩ inv hb
    unfold certcheck_mach.path_check.collect_nodes_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · obtain ⟨⟨o2, ok3⟩, h2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨j3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        split at h2
        · ok_inj h2; obtain ⟨rfl, rfl⟩ := h2; exact inv
        · obtain ⟨y, hy, h2⟩ := (bind_eq_ok _ _ _).mp h2
          obtain ⟨o3, h3, h2⟩ := (bind_eq_ok _ _ _).mp h2
          ok_inj h2; obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hy
          exact hstep _ _ _ (inv _ (List.getElem_mem hlt)) inv h3
      · ok_inj hb
    · ok_inj hb
  · rintro ⟨o, ok1, j⟩ r inv hb
    unfold certcheck_mach.path_check.collect_nodes_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · obtain ⟨⟨o2, ok3⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨j3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact inv
    · ok_inj hb; subst hb; exact inv

/-- `collect_nodes`' loop keeps a prefix of its list. -/
theorem collect_loop_prefix {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {values : Bool}
    (hpre : ∀ y (o o' : alloc.vec.Vec U32),
      certcheck_mach.path_check.push_operands ar y values o = ok o' → o.val <+: o'.val)
    {out : alloc.vec.Vec U32} {okb : Bool} {i : Usize} {r : Bool × alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.collect_nodes_loop ar values out okb i = ok r) :
    out.val <+: r.2.val := by
  unfold certcheck_mach.path_check.collect_nodes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec U32 × Bool × Usize) => out.val <+: st.1.val)
    (fun (r : Bool × alloc.vec.Vec U32) => out.val <+: r.2.val) ?_ ?_ _ _ (List.prefix_refl _) h
  · rintro ⟨o, ok1, j⟩ ⟨o', ok2, j'⟩ inv hb
    unfold certcheck_mach.path_check.collect_nodes_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · obtain ⟨⟨o2, ok3⟩, h2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨j3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        split at h2
        · ok_inj h2; obtain ⟨rfl, rfl⟩ := h2; exact inv
        · obtain ⟨y, -, h2⟩ := (bind_eq_ok _ _ _).mp h2
          obtain ⟨o3, h3, h2⟩ := (bind_eq_ok _ _ _).mp h2
          ok_inj h2; obtain ⟨rfl, rfl⟩ := h2
          exact inv.trans (hpre _ _ _ h3)
      · ok_inj hb
    · ok_inj hb
  · rintro ⟨o, ok1, j⟩ r inv hb
    unfold certcheck_mach.path_check.collect_nodes_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · obtain ⟨⟨o2, ok3⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨j3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; exact inv
    · ok_inj hb; subst hb; exact inv

/-- An accepted value walk is closed under value operands. -/
theorem collect_closed {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {out : alloc.vec.Vec U32} {r : Bool × alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.collect_nodes_loop ar true out true 0#usize = ok r)
    (hok : r.1 = true) : ∀ y ∈ r.2.val, Closed ar r.2.val y := by
  unfold certcheck_mach.path_check.collect_nodes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec U32 × Bool × Usize) => st.2.1 = true →
      ∀ j y, j < st.2.2.val → st.1.val[j]? = some y → Closed ar st.1.val y)
    (fun (r : Bool × alloc.vec.Vec U32) => r.1 = true → ∀ y ∈ r.2.val, Closed ar r.2.val y)
    ?_ ?_ _ _ ?_ h hok
  · rintro ⟨o, ok1, j⟩ ⟨o', ok2, j'⟩ inv hb
    unfold certcheck_mach.path_check.collect_nodes_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · rename_i hj
      split at hb
      · rename_i hok1
        obtain ⟨⟨o2, ok3⟩, h2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨j3, hj3, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl, rfl⟩ := hb
        split at h2
        · ok_inj h2; obtain ⟨rfl, rfl⟩ := h2; intro e; cases e
        · obtain ⟨y, hy, h2⟩ := (bind_eq_ok _ _ _).mp h2
          obtain ⟨o3, h3, h2⟩ := (bind_eq_ok _ _ _).mp h2
          ok_inj h2; obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hy
          obtain ⟨p, -, cl⟩ := push_value_spec h3
          have hj3v := BeamcProofs.Ssa.add1_ok _ _ hj3
          intro _ k z hk hz
          by_cases hkj : k < j.val
          · have hk0 : k < o.val.length := by omega
            have e1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? p (List.getElem?_eq_getElem hk0)
            rw [e1] at hz
            have hz0 : o.val[k]? = some z := by rw [List.getElem?_eq_getElem hk0, hz]
            exact (inv hok1 k z hkj hz0).mono p
          · have hkeq : k = j.val := by omega
            subst hkeq
            have e1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? p (List.getElem?_eq_getElem hlt)
            rw [e1] at hz
            obtain rfl := Option.some.inj hz
            exact cl
      · ok_inj hb
    · ok_inj hb
  · rintro ⟨o, ok1, j⟩ r inv hb
    unfold certcheck_mach.path_check.collect_nodes_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · obtain ⟨⟨o2, ok3⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨j3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
      · ok_inj hb; subst hb; intro e; simp_all
    · rename_i hj
      ok_inj hb; subst hb
      intro hk y hy
      obtain ⟨k, hk', hky⟩ := List.mem_iff_getElem.mp (show y ∈ o.val from hy)
      have hjl : o.val.length ≤ j.val := by
        have : ¬ (j.val < _) := fun h => hj ((lt_len_iff _ _).mpr h)
        omega
      exact inv hk k y (by omega) (by rw [List.getElem?_eq_getElem hk', hky])
  · intro _ k y hk; simp at hk

theorem is_val_leaf_true {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {y : U32} {b : Bool} {k : U32}
    (h : certcheck_mach.path_check.is_val_leaf ar y = ok b)
    (hv : ar.nodes.val[y.val]? = some (.Val k)) : b = true := by
  unfold certcheck_mach.path_check.is_val_leaf at h
  obtain ⟨nd, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  rw [hv] at hn; cases hn
  first | (ok_inj h; exact h.symm) | (simp at h; first | exact h.symm | exact h)

/-- An accepted leaf check: every `Val` leaf of `vals` is in `words`. -/
theorem leaves_loop {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {vals words : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.value_leaves_kept_loop ar vals words true 0#usize = ok true) :
    ∀ y ∈ vals.val, ∀ k, ar.nodes.val[y.val]? = some (.Val k) → y ∈ words.val := by
  unfold certcheck_mach.path_check.value_leaves_kept_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → ∀ j y, j < st.2.val → vals.val[j]? = some y →
      ∀ k, ar.nodes.val[y.val]? = some (.Val k) → y ∈ words.val)
    (fun (r : Bool) => r = true → ∀ y ∈ vals.val, ∀ k, ar.nodes.val[y.val]? = some (.Val k) → y ∈ words.val)
    ?_ ?_ _ _ ?_ h rfl
  · rintro ⟨all, j⟩ ⟨all', j'⟩ inv hb
    unfold certcheck_mach.path_check.value_leaves_kept_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · obtain ⟨y, hy, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hy
      obtain ⟨b, hbl, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨all1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨j3, hj3, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
      obtain ⟨rfl, rfl⟩ := hb
      have hj3v := BeamcProofs.Ssa.add1_ok _ _ hj3
      intro hall k z hk hz kk hkk
      cases b
      · rw [if_neg (by simp)] at ha1
        ok_inj ha1; subst ha1
        by_cases hkj : k < j.val
        · exact inv hall k z hkj hz kk hkk
        · have hkeq : k = j.val := by omega
          subst hkeq
          rw [List.getElem?_eq_getElem hlt] at hz
          obtain rfl := Option.some.inj hz
          cases is_val_leaf_true hbl hkk
      · rw [if_pos rfl] at ha1
        obtain ⟨b1, hc, ha1⟩ := (bind_eq_ok _ _ _).mp ha1
        cases b1
        · rw [if_neg (by simp)] at ha1
          ok_inj ha1; subst ha1; cases hall
        · rw [if_pos rfl] at ha1
          ok_inj ha1; subst ha1
          by_cases hkj : k < j.val
          · exact inv hall k z hkj hz kk hkk
          · have hkeq : k = j.val := by omega
            subst hkeq
            rw [List.getElem?_eq_getElem hlt] at hz
            obtain rfl := Option.some.inj hz
            have := contains_true hc
            simpa using this
    · ok_inj hb
  · rintro ⟨all, j⟩ r inv hb
    unfold certcheck_mach.path_check.value_leaves_kept_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · obtain ⟨y, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨all1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨j3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      ok_inj hb
    · rename_i hj
      ok_inj hb; subst hb
      intro hall y hy kk hkk
      obtain ⟨k, hk', hky⟩ := List.mem_iff_getElem.mp hy
      have hjl : vals.val.length ≤ j.val := by
        have : ¬ (j.val < _) := fun h => hj ((lt_len_iff _ _).mpr h)
        omega
      exact inv hall k y (by omega) (by rw [List.getElem?_eq_getElem hk', hky]) kk hkk
  · intro _ k y hk; simp at hk

/-- The value operands of a node of a `WF` arena are `NONE` or earlier nodes. -/
theorem wf_operands {T : BeamcCore.Opt.ssa_sym.sym.Arena}
    (wf : BeamcProofs.SsaSym.Arena.WF (BeamcProofs.SsaSym.Ext.absArena T)) {y : Nat} {o : U16}
    {a b : U32}
    (h : T.nodes.val[y]? = some (.Op o a b) ∨ T.nodes.val[y]? = some (.Fails o a b)) :
    (a.val = 4294967295 ∨ a.val < y) ∧ (b.val = 4294967295 ∨ b.val < y) := by
  have hN : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
  rcases h with h | h
  · have habs : (BeamcProofs.SsaSym.Ext.absArena T)[y]? =
        some (BeamcProofs.SsaSym.Ext.absNode (.Op o a b)) := by
      simp [BeamcProofs.SsaSym.Ext.absArena, h]
    by_cases h14 : o.val = 14
    · rw [show BeamcProofs.SsaSym.Ext.absNode (.Op o a b) = .op 14 b.val a.val by
        simp [BeamcProofs.SsaSym.Ext.absNode, h14]] at habs
      have := wf y 14 b.val a.val (.inl habs)
      rw [hN] at this; omega
    · rw [show BeamcProofs.SsaSym.Ext.absNode (.Op o a b) = .op o.val a.val b.val by
        simp [BeamcProofs.SsaSym.Ext.absNode, h14]] at habs
      have := wf y o.val a.val b.val (.inl habs)
      rw [hN] at this; omega
  · have habs : (BeamcProofs.SsaSym.Ext.absArena T)[y]? =
        some (BeamcProofs.SsaSym.Ext.absNode (.Fails o a b)) := by
      simp [BeamcProofs.SsaSym.Ext.absArena, h]
    rw [show BeamcProofs.SsaSym.Ext.absNode (.Fails o a b) = .fails o.val a.val b.val by
      simp [BeamcProofs.SsaSym.Ext.absNode]] at habs
    have := wf y o.val a.val b.val (.inr habs)
    rw [hN] at this; omega

theorem small_none {T : BeamcCore.Opt.ssa_sym.sym.Arena} (small : T.nodes.val.length ≤ 4294967295) :
    T.nodes.val[4294967295]? = none :=
  List.getElem?_eq_none (by omega)

end Vlk

open Vlk in
/-- **`value_leaves_kept`'s liveness.** An accepted check on the arena `ar2` of the operands `a` /
`b` of a value node `x` passes the operand words' `LiveSub` (in the final arena `T`, which extends
`ar2` and is `ArenaWF`) to the operands' `LiveVals`. -/
theorem vlk_live {E : WEnv} {T ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {a b wa wb : U32} {x : Nat}
    (hvk : certcheck_mach.path_check.value_leaves_kept ar2 a b wa wb = ok true)
    (pre : ar2.nodes.val <+: T.nodes.val) (wf : ArenaWF T)
    (hxa : VKid ar2 x a.val) (hxb : VKid ar2 x b.val)
    (la : LiveSub E T wa) (lb : wb ≠ ssa_sym.sym.NONE → LiveSub E T wb) :
    LiveVals E T a ∧ LiveVals E T b := by
  obtain ⟨wfT, small⟩ := wf
  unfold certcheck_mach.path_check.value_leaves_kept at hvk
  obtain ⟨⟨ok1, vals⟩, hv, hvk⟩ := (bind_eq_ok _ _ _).mp hvk
  try dsimp only at hvk
  obtain ⟨⟨ok2, words⟩, hw, hvk⟩ := (bind_eq_ok _ _ _).mp hvk
  try dsimp only at hvk
  have hok : ok1 = true ∧ ok2 = true := by
    cases ok1 <;> cases ok2 <;> simp at hvk ⊢
  obtain ⟨rfl, rfl⟩ := hok
  have hvk2 : certcheck_mach.path_check.value_leaves_kept_loop ar2 vals words true 0#usize = ok true := by
    simpa using hvk
  have leaves := leaves_loop hvk2
  -- the value walk
  unfold certcheck_mach.path_check.collect_nodes at hv
  obtain ⟨vo1, hvo1, hv⟩ := (bind_eq_ok _ _ _).mp hv
  obtain ⟨vo, hvo2, hv⟩ := (bind_eq_ok _ _ _).mp hv
  have vnodes : ∀ z ∈ vals.val, z ≠ ssa_sym.sym.NONE ∧ z.val < ar2.nodes.val.length := by
    have := collect_loop (fun z => z ≠ ssa_sym.sym.NONE ∧ z.val < ar2.nodes.val.length)
      (fun y o o' _ ho h => by
        obtain ⟨-, m, -⟩ := push_value_spec h
        intro z hz
        rcases m z hz with hz | hz
        · exact ho z hz
        · exact hz) (fun z hz => by
          obtain ⟨-, m, -, -⟩ := node_list2_spec' hvo1 hvo2
          rcases m z hz with hz | ⟨-, hne, hl⟩
          · simp at hz
          · exact ⟨hne, hl⟩) hv
    exact this
  have vclosed := collect_closed hv rfl
  have vpre2 := collect_loop_prefix (fun y o o' h => (push_value_spec h).1) hv
  -- the word walk
  unfold certcheck_mach.path_check.collect_nodes at hw
  obtain ⟨wo1, hwo1, hw⟩ := (bind_eq_ok _ _ _).mp hw
  obtain ⟨wo, hwo2, hw⟩ := (bind_eq_ok _ _ _).mp hw
  let R : U32 → Prop := fun z => BeamcProofs.CertCheck.Live.Reaches (wArena ar2) wa.val z.val ∨
    (wb ≠ ssa_sym.sym.NONE ∧ BeamcProofs.CertCheck.Live.Reaches (wArena ar2) wb.val z.val)
  have wreach : ∀ z ∈ words.val, R z := by
    have := collect_loop R
      (fun y o o' hy ho h => by
        obtain ⟨-, m⟩ := push_word_spec h
        intro z hz
        rcases m z hz with hz | hk
        · exact ho z hz
        · rcases hy with hy | ⟨hne, hy⟩
          · exact .inl (.tail hy hk)
          · exact .inr ⟨hne, .tail hy hk⟩) (fun z hz => by
          obtain ⟨-, m, -, -⟩ := node_list2_spec' hwo1 hwo2
          rcases m z hz with hz | ⟨hab, hne, -⟩
          · simp at hz
          · rcases hab with rfl | rfl
            · exact .inl .refl
            · exact .inr ⟨hne, .refl⟩) hw
    exact this
  have wpre : wArena ar2 <+: wArena T := pre.map _
  -- a node of `ar2` reads the same in `T`
  have inT : ∀ {y : Nat} {n}, ar2.nodes.val[y]? = some n → T.nodes.val[y]? = some n :=
    fun h => BeamcProofs.CertCheck.AddSound.prefix_getElem? pre h
  have inAr2 : ∀ {y : Nat}, y < ar2.nodes.val.length → T.nodes.val[y]? = ar2.nodes.val[y]? := by
    intro y hy
    rw [List.getElem?_eq_getElem hy]
    exact inT (List.getElem?_eq_getElem hy)
  -- every value node reachable from an operand of `x` is `NONE` or walked
  have reach : ∀ (c : U32), (c = a ∨ c = b) → VKid ar2 x c.val →
      ∀ z, Relation.ReflTransGen (VKid T) c.val z → z = 4294967295 ∨ ∃ y ∈ vals.val, y.val = z := by
    intro c hcab hxc z hz
    induction hz with
    | refl =>
      by_cases hc : c = ssa_sym.sym.NONE
      · left; rw [hc, none_val]
      · right
        obtain ⟨o, a', b', hx, hc'⟩ := hxc
        have hxl : x < ar2.nodes.val.length := by
          rcases hx with hx | hx <;> exact (List.getElem?_eq_some_iff.mp hx).1
        have ops := wf_operands wfT (by rcases hx with hx | hx; exact .inl (inT hx); exact .inr (inT hx))
        have hcv := ne_none_val hc
        have hcl : c.val < ar2.nodes.val.length := by omega
        refine ⟨c, ?_, rfl⟩
        obtain ⟨-, -, ia, ib⟩ := node_list2_spec' hvo1 hvo2
        rcases hcab with rfl | rfl
        · exact vpre2.subset (ia hc hcl)
        · exact vpre2.subset (ib hc hcl)
    | tail _ hk ih =>
      rcases ih with e | ⟨y, hy, rfl⟩
      · exfalso
        obtain ⟨o, a', b', hz, -⟩ := hk
        rw [e] at hz
        rcases hz with hz | hz <;> rw [small_none small] at hz <;> cases hz
      · obtain ⟨o, a', b', hz, hc⟩ := hk
        obtain ⟨hyn, hyl⟩ := vnodes y hy
        have hz2 : ar2.nodes.val[y.val]? = some (.Op o a' b') ∨
            ar2.nodes.val[y.val]? = some (.Fails o a' b') := by
          rw [← inAr2 hyl]; exact hz
        have ops := wf_operands wfT hz
        have cl := vclosed y hy o a' b' hz2
        rcases hc with rfl | rfl
        · by_cases hn : a' = ssa_sym.sym.NONE
          · left; rw [hn, none_val]
          · right; have := ne_none_val hn
            exact ⟨a', cl.1 hn (by omega), rfl⟩
        · by_cases hn : b' = ssa_sym.sym.NONE
          · left; rw [hn, none_val]
          · right; have := ne_none_val hn
            exact ⟨b', cl.2 hn (by omega), rfl⟩
  have live : ∀ (c : U32), (c = a ∨ c = b) → VKid ar2 x c.val → LiveVals E T c := by
    intro c hcab hxc z hz k hk
    rcases reach c hcab hxc z hz with e | ⟨y, hy, rfl⟩
    · rw [e, small_none small] at hk; cases hk
    · obtain ⟨-, hyl⟩ := vnodes y hy
      have hk2 : ar2.nodes.val[y.val]? = some (.Val k) := by rw [← inAr2 hyl]; exact hk
      have hwd := leaves y hy k hk2
      have hvn : ((wArena T)[y.val]?.any isValueNode) = true := by
        rw [wArena_get, hk]; rfl
      rcases wreach y hwd with r | ⟨hne, r⟩
      · exact la _ (BeamcProofs.CertCheck.Live.Reaches.of_prefix wpre r) hvn
      · exact lb hne _ (BeamcProofs.CertCheck.Live.Reaches.of_prefix wpre r) hvn
  exact ⟨live a (.inl rfl) hxa, live b (.inr rfl) hxb⟩

/-- `VlkLive` holds. -/
theorem vlkLive : VlkLive :=
  fun _ _ _ _ _ _ _ _ hvk pre wf hxa hxb la lb => vlk_live hvk pre wf hxa hxb la lb

end BeamcProofs.RouteB.Cut.Word
