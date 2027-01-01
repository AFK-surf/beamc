import BeamcProofs.CertCheck.BootEntry
import BeamcProofs.CertCheck.InstrSymGrows
import BeamcProofs.CertCheck.CutStartOb
import BeamcProofs.CertCheck.ValUniq
import BeamcProofs.CertCheck.WalkSide
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.SsaSym.SrcWalk

/-!
# The start's alive nodes are live (`StartSide.live`, ALIVE-LIVE; B3)

`path` lists the start contract's leaves (`start_alive`), then binds each contract location to its
value (`start_loc`). `val_expr` builds a single `Val u` leaf or a constant, so every listed node is
the `Val u` node of some location (`startAlive_named`); `start_loc` binds that location to a node of
the same value (`startLoc_held`), and no later location takes its register (`locs_sorted`,
`locs_distinct`). With one node per value (`ValUniq`) the start state holds every listed node, so a
live set that covers the state (`Cov`) has it: `aliveVal_start`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.AliveStart

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv (RegHolds)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec)
open BeamcProofs.CertCheck.AddSound (Grows prefix_getElem?)
open BeamcProofs.CertCheck.SegprodTrace hiding Grows
open BeamcProofs.CertCheck.WalkRecord (alive_at_val lastAl)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.LiveWalk (Cov)
open BeamcProofs.SsaSym.W

abbrev XAr := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev XNode := BeamcCore.Opt.ssa_sym.sym.Node

theorem grows_trans {a b c : XAr} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨h.1.trans h'.1, fun o => h'.2 (h.2 o)⟩

theorem grows_rfl (a : XAr) : Grows a a := ⟨List.prefix_refl _, id⟩

theorem node_up {a b : XAr} (g : Grows a b) {i : Nat} {n : XNode}
    (h : a.overflow = true ∨ a.nodes.val[i]? = some n) :
    b.overflow = true ∨ b.nodes.val[i]? = some n :=
  h.imp g.2 (prefix_getElem? g.1)

/-! ## A contract value's node -/

/-- A node with no value leaf in it: no `Val`, `Fresh` or operation. -/
def Plain (n : XNode) : Prop :=
  (∀ k, n ≠ .Val k) ∧ (∀ k, n ≠ .Fresh k) ∧ (∀ o a b, n ≠ .Op o a b) ∧ ∀ o a b, n ≠ .Fails o a b

/-- A constant's leaf node. -/
def ConstLeaf : BeamcProofs.SsaSym.Node → Prop
  | .op .. | .fails .. | .val _ | .fresh _ => False
  | _ => True

theorem baseRecipe_const {f : BeamcCore.Opt.ssa.SsaFunction} {ins : BeamcCore.Opt.ssa.SsaInstr}
    {d : BeamcCore.Opt.ssa.ValId} {n : BeamcProofs.SsaSym.Node}
    (hr : BeamcProofs.SsaSym.Ext.baseRecipe f ins [] = .pure d (.leaf n)) : ConstLeaf n := by
  cases ins <;> simp only [BeamcProofs.SsaSym.Ext.baseRecipe, BeamcProofs.SsaSym.Ext.boxT] at hr <;>
    (repeat' split at hr) <;>
    simp_all [ConstLeaf] <;> (try (obtain ⟨-, rfl⟩ := hr; trivial))

theorem plain_of_const {n : XNode} (h : ConstLeaf (BeamcProofs.SsaSym.Ext.absNode n)) : Plain n := by
  refine ⟨fun k e => ?_, fun k e => ?_, fun o a b e => ?_, fun o a b e => ?_⟩ <;> subst e <;>
    simp only [BeamcProofs.SsaSym.Ext.absNode] at h
  · exact h
  · exact h
  · split at h <;> exact h
  · exact h

/-- What `const_node`'s loops keep: the arena grew, and the node found is a constant's. -/
def CInv (ar0 ar : XAr) (out : U32) : Prop :=
  Grows ar0 ar ∧ (out ≠ ssa_sym.sym.NONE →
    ar.overflow = true ∨ ∃ nd, ar.nodes.val[out.val]? = some nd ∧ Plain nd)

theorem CInv.up {a b c : XAr} {out : U32} (h : CInv a b out) (g : Grows b c) : CInv a c out :=
  ⟨grows_trans h.1 g, fun hne => (h.2 hne).elim (fun o => .inl (g.2 o))
    fun ⟨nd, hn, p⟩ => .inr ⟨nd, prefix_getElem? g.1 hn, p⟩⟩

theorem constInner {fi : BeamcCore.Opt.ssa.FuncId} {i i1 : U32} {i2 : U16}
    {cc : BeamcCore.Opt.ssa.CallConv} {v v1 v3 : alloc.vec.Vec BeamcCore.Opt.ssa.ValType}
    {v2 : alloc.vec.Vec BeamcCore.Opt.ssa.SsaBlock} {u out : U32} {b k : Usize} {ar0 ar : XAr}
    {y : XAr × U32} (h0 : CInv ar0 ar out)
    (h : certcheck_mach.path_check.const_node_loop0_loop0 ar fi i i1 i2 cc v v1 v2 v3 u out b k =
      ok y) : CInv ar0 y.1 y.2 := by
  unfold certcheck_mach.path_check.const_node_loop0_loop0 at h
  refine loop_success
    (fun (x : XAr × U32 × Usize) => certcheck_mach.path_check.const_node_loop0_loop0.body fi i i1 i2
      cc v v1 v2 v3 u b x.1 x.2.1 x.2.2)
    (fun x => CInv ar0 x.1 x.2.1) (fun y => CInv ar0 y.1 y.2) ?_ ?_ (ar, out, k) y h0 h
  · rintro ⟨a, o, j⟩ x' g step
    unfold certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step g
    obtain ⟨sb, -, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨ins, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨a1, o1⟩, hm, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        show CInv ar0 a1 o1
        split at hm
        · rename_i hb
          subst hb
          obtain ⟨s, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
          obtain ⟨⟨s1, a2⟩, hi, hm⟩ := (bind_eq_ok _ _ _).mp hm
          try dsimp only at hm
          obtain ⟨i5, h5, hm⟩ := (bind_eq_ok _ _ _).mp hm
          have e := Result.ok_injective hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have g2 : Grows a a2 := BeamcProofs.CertCheck.StartGrows.instrSym_grows hi
          rcases BeamcProofs.SsaSym.Ext.const_sym_pc
            (BeamcProofs.SsaSym.Ext.defines_const_true hb1) hi with ⟨rfl, hd⟩ | ⟨d, nd, n, hin, hd, hr⟩
          · rw [if_neg (by
              intro e; have := congrArg (·.val) e; simp [alloc.vec.Vec.len, hd] at this)] at h5
            rw [← Result.ok_injective h5]; exact g
          · rw [if_pos (by
              apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hd])] at h5
            obtain ⟨⟨p1, p2⟩, hp, h5⟩ := (bind_eq_ok _ _ _).mp h5
            obtain ⟨lt0, he⟩ := vidx_ok _ _ _ hp
            have hpe : (p1, p2) = (d, n) := by rw [he]; simp [hd]
            cases hpe
            have e5 : n = i5 := Result.ok_injective h5
            subst e5
            refine ⟨grows_trans g.1 g2, fun _ => ?_⟩
            rcases (BeamcProofs.CertCheck.ArenaOk.intern_ok hin).2.1 with ho | hn
            · exact .inl ho
            · exact .inr ⟨nd, hn, plain_of_const (baseRecipe_const hr)⟩
        · have e := Result.ok_injective hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact g
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, o, j⟩ y g step
    unfold certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step g
    obtain ⟨sb, -, step⟩ := (bind_eq_ok _ _ _).mp step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact g
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-- **`const_node`** grows the arena and answers a constant's node. -/
theorem constNode {ar ar' : XAr} {f : BeamcCore.Opt.ssa.SsaFunction} {u r : U32}
    (h : certcheck_mach.path_check.const_node ar f u = ok (r, ar')) : CInv ar ar' r := by
  unfold certcheck_mach.path_check.const_node certcheck_mach.path_check.const_node_loop0 at h
  refine loop_success
    (fun (x : XAr × U32 × Usize) => certcheck_mach.path_check.const_node_loop0.body f u x.1 x.2.1 x.2.2)
    (fun x => CInv ar x.1 x.2.1) (fun y => CInv ar y.2 y.1) ?_ ?_ (ar, ssa_sym.sym.NONE, 0#usize) (r, ar')
    ⟨grows_rfl ar, fun hne => absurd rfl hne⟩ h
  · rintro ⟨a, o, j⟩ x' g step
    unfold certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step g
    split at step
    · split at step
      · obtain ⟨⟨a1, o1⟩, hi, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact constInner g hi
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨a, o, j⟩ y g step
    unfold certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step g
    split at step
    · split at step
      · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact g
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-- **`val_expr`**: the `Val u` node of `Val(u)`, else a constant's node. -/
theorem valExpr {ar ar' : XAr} {f : BeamcCore.Opt.ssa.SsaFunction} {e : BeamcCore.Opt.opt_verify.cut.ValExpr}
    {v : U32} (h : certcheck_mach.path_check.val_expr ar f e = ok (v, ar')) :
    Grows ar ar' ∧ (v ≠ ssa_sym.sym.NONE → ar'.overflow = true ∨
      (∃ x, e = .Val x ∧ ar'.nodes.val[v.val]? = some (.Val x)) ∨
      ∃ nd, ar'.nodes.val[v.val]? = some nd ∧ Plain nd) := by
  unfold certcheck_mach.path_check.val_expr at h
  cases e with
  | Val u =>
    simp only [ssa_sym.sym.Arena.val] at h
    refine ⟨intern_grows' h, fun _ => ?_⟩
    rcases (BeamcProofs.CertCheck.ArenaOk.intern_ok h).2.1 with ho | hn
    · exact .inl ho
    · exact .inr (.inl ⟨u, rfl, hn⟩)
  | Const u =>
    have c := constNode h
    exact ⟨c.1, fun hne => (c.2 hne).imp_right .inr⟩
  | _ =>
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨grows_rfl _, fun hne => absurd rfl hne⟩

/-! ## `start_alive` -/

/-- `push_leaves` of a node that is no operation adds at most the node, and only a leaf. -/
theorem pushLeaves_leaf {ar : XAr} {v : U32} {out out' : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.push_leaves ar v out = ok out') {nd : XNode}
    (hn : ar.nodes.val[v.val]? = some nd) (h1 : ∀ o a b, nd ≠ .Op o a b)
    (h2 : ∀ o a b, nd ≠ .Fails o a b) :
    ∀ u ∈ out'.val, u ∈ out.val ∨ (u = v ∧ ¬ Plain nd) := by
  unfold certcheck_mach.path_check.push_leaves certcheck_mach.path_check.push_leaves_loop at h
  obtain ⟨todo, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  have ht' : todo.val = [v] := by rw [BeamcProofs.CertCheck.WalkRecord.push_val ht]; simp
  refine loop_success
    (fun (x : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.path_check.push_leaves_loop.body ar x.1 x.2.1 x.2.2)
    (fun x => x.2.1.val = [v] ∧ ∀ u ∈ x.1.val, u ∈ out.val ∨ (u = v ∧ ¬ Plain nd))
    (fun y => ∀ u ∈ y.val, u ∈ out.val ∨ (u = v ∧ ¬ Plain nd)) ?_ ?_ (out, todo, 0#usize) out'
    ⟨ht', fun u hu => .inl hu⟩ h
  · rintro ⟨o, td, i⟩ x' ⟨htd, hI⟩ step
    unfold certcheck_mach.path_check.push_leaves_loop.body at step
    dsimp only at step htd hI
    split at step
    · split at step
      · obtain ⟨n, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨hlt, hnv⟩ := vidx_ok _ _ _ hidx
        have hnv' : n = v := by
          rw [hnv]
          have h0 : i.val = 0 := by simp [htd] at hlt; exact hlt
          simp [htd, h0]
        subst hnv'
        obtain ⟨n1, hg, step⟩ := (bind_eq_ok _ _ _).mp step
        have hg' := BeamcProofs.CertCheck.ArenaOk.get_ok hg
        rw [hn] at hg'
        cases hg'
        obtain ⟨⟨o1, td1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have leaf : ¬ Plain nd →
            (do
              let b ← certcheck_mach.contains (alloc.vec.Vec.deref o) n
              let v ← if b then ok o else alloc.vec.Vec.push o n
              ok (v, td)) = ok (o1, td1) →
            td1.val = [n] ∧ ∀ u ∈ o1.val, u ∈ out.val ∨ (u = n ∧ ¬ Plain nd) := by
          intro np hb
          obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
          obtain ⟨w, hw, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have e := Result.ok_injective hb
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ⟨htd, fun u hu => ?_⟩
          split at hw
          · rw [← Result.ok_injective hw] at hu; exact hI u hu
          · rw [BeamcProofs.CertCheck.WalkRecord.push_val hw] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hI u hu
            · exact .inr ⟨List.mem_singleton.mp hu, np⟩
        have same : (ok (o, td) : Result (alloc.vec.Vec U32 × alloc.vec.Vec U32)) = ok (o1, td1) →
            td1.val = [n] ∧ ∀ u ∈ o1.val, u ∈ out.val ∨ (u = n ∧ ¬ Plain nd) := by
          intro hb
          have e := Result.ok_injective hb
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨htd, hI⟩
        show td1.val = [n] ∧ ∀ u ∈ o1.val, u ∈ out.val ∨ (u = n ∧ ¬ Plain nd)
        cases nd with
        | Val k => exact leaf (fun p => p.1 k rfl) hb
        | Fresh k => exact leaf (fun p => p.2.1 k rfl) hb
        | Op a b c => exact absurd rfl (h1 a b c)
        | Fails a b c => exact absurd rfl (h2 a b c)
        | _ => exact same hb
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨o, td, i⟩ y ⟨htd, hI⟩ step
    unfold certcheck_mach.path_check.push_leaves_loop.body at step
    dsimp only at step htd hI
    split at step
    · split at step
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact hI
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hI

/-- Location `j` of the contract holds the value `Val x`. -/
def LocVal (k : BeamcCore.Opt.certfmt.ContractExt) (j : Nat) (x : U32) : Prop :=
  ∃ (hj : j < k.mach_locs.val.length) (lane : U8), (k.mach_locs.val[j]).2 = .Val lane (.Val x)

/-- **Every start leaf is a contract location's `Val` node.** -/
theorem startAlive_named {ar ar' : XAr} {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {out : alloc.vec.Vec U32} (h : certcheck_mach.path_check.start_alive ar f k = ok (out, ar')) :
    Grows ar ar' ∧ ∀ u ∈ out.val, ar'.overflow = true ∨
      ∃ j x, LocVal k j x ∧ ar'.nodes.val[u.val]? = some (.Val x) := by
  unfold certcheck_mach.path_check.start_alive certcheck_mach.path_check.start_alive_loop at h
  refine loop_success
    (fun (x : XAr × alloc.vec.Vec U32 × Usize) =>
      certcheck_mach.path_check.start_alive_loop.body f k x.1 x.2.1 x.2.2)
    (fun x => Grows ar x.1 ∧ ∀ u ∈ x.2.1.val, x.1.overflow = true ∨
      ∃ j v, LocVal k j v ∧ x.1.nodes.val[u.val]? = some (.Val v))
    (fun y => Grows ar y.2 ∧ ∀ u ∈ y.1.val, y.2.overflow = true ∨
      ∃ j v, LocVal k j v ∧ y.2.nodes.val[u.val]? = some (.Val v)) ?_ ?_
    (ar, alloc.vec.Vec.new U32, 0#usize) (out, ar')
    ⟨grows_rfl _, fun u hu => by simp [alloc.vec.Vec.new] at hu⟩ h
  · rintro ⟨a, o, i⟩ x' ⟨g, hI⟩ step
    unfold certcheck_mach.path_check.start_alive_loop.body at step
    dsimp only at step g hI
    split at step
    · obtain ⟨⟨l, mng⟩, hp, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨hl, hpe⟩ := vidx_ok _ _ _ hp
      obtain ⟨⟨v, a1⟩, hv, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      show Grows ar a1 ∧ ∀ u ∈ o1.val, a1.overflow = true ∨
        ∃ j v, LocVal k j v ∧ a1.nodes.val[u.val]? = some (.Val v)
      -- the leaves listed before stay named
      have up : Grows a a1 → ∀ u ∈ o.val, a1.overflow = true ∨
          ∃ j v, LocVal k j v ∧ a1.nodes.val[u.val]? = some (.Val v) := fun g1 u hu =>
        (hI u hu).elim (fun h => .inl (g1.2 h))
          fun ⟨j, v, hj, hn⟩ => .inr ⟨j, v, hj, prefix_getElem? g1.1 hn⟩
      cases mng with
      | EntryWord r =>
        have e := Result.ok_injective hv
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [if_neg (by simp)] at ho
        rw [← Result.ok_injective ho]
        exact ⟨g, up (grows_rfl _)⟩
      | Val lane e =>
        obtain ⟨g1, hv⟩ := valExpr (e := e) hv
        refine ⟨grows_trans g g1, ?_⟩
        split at ho
        · rename_i hne
          have hne' : v ≠ ssa_sym.sym.NONE := by simpa using hne
          rcases hv hne' with hov | ⟨x, rfl, hn⟩ | ⟨nd, hn, pl⟩
          · exact fun u _ => .inl hov
          · intro u hu
            rcases pushLeaves_leaf ho hn (by simp) (by simp) u hu with hu | ⟨rfl, -⟩
            · exact up g1 u hu
            · exact .inr ⟨i.val, x, ⟨hl, lane, by rw [← hpe]⟩, hn⟩
          · intro u hu
            rcases pushLeaves_leaf ho hn pl.2.2.1 pl.2.2.2 u hu with hu | ⟨-, np⟩
            · exact up g1 u hu
            · exact absurd pl np
        · rw [← Result.ok_injective ho]; exact up g1
    · cases Result.ok_injective step
  · rintro ⟨a, o, i⟩ y I step
    unfold certcheck_mach.path_check.start_alive_loop.body at step
    dsimp only at step I
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact I

/-! ## `start_loc` holds the location's value -/

theorem locNode_grows' {ar ar' : XAr} {l : BeamcCore.Opt.certfmt.MachLoc} {o}
    (h : certcheck_mach.path_check.loc_node ar l = ok (o, ar')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.loc_node at h
  show BeamcProofs.CertCheck.SegprodTrace.Grows ar ar'
  cases l <;> simp only at h <;> grows_auto0

/-- The state holds node `x` at location `l`: in its register, or as a memory word. -/
def HeldBy (l : BeamcCore.Opt.certfmt.MachLoc) (st : certcheck_mach.MState) (x : Nat) : Prop :=
  (∃ r : U32, l = .Reg r ∧ RegHolds st r.val x) ∨ ∃ e ∈ st.mem.val, e.2.2.val = x

set_option maxHeartbeats 1000000 in
/-- **One start location**: the arena grows, the memory words and every other register stay, and an
accepted `Val(x)` location holds a `Val x` node. -/
theorem startLoc_held {ar ar' : XAr} {f : BeamcCore.Opt.ssa.SsaFunction} {l : BeamcCore.Opt.certfmt.MachLoc}
    {mng : BeamcCore.Opt.certfmt.LocMeaning} {st st' : certcheck_mach.MState} {alive : Slice U32}
    {work work' : U64} {code : U8} (hs : Sorted st.regs.val)
    (h : certcheck_mach.path_check.start_loc ar f (l, mng) st alive work = ok (code, ar', st', work')) :
    Grows ar ar' ∧ Sorted st'.regs.val ∧ (∀ e ∈ st.mem.val, e ∈ st'.mem.val) ∧
      (∀ (r : U32) y, l ≠ .Reg r → RegHolds st r.val y → RegHolds st' r.val y) ∧
      (code = opt_verify.VALID → ∀ lane x, mng = .Val lane (.Val x) → ar'.overflow = true ∨
        ∃ w : U32, ar'.nodes.val[w.val]? = some (.Val x) ∧ HeldBy l st' w.val) := by
  have undef : certcheck.CC_UNDEF ≠ opt_verify.VALID := by simp [certcheck.CC_UNDEF, opt_verify.VALID]
  have fmt : certcheck.CC_FORMAT ≠ opt_verify.VALID := by simp [certcheck.CC_FORMAT, opt_verify.VALID]
  unfold certcheck_mach.path_check.start_loc at h
  change Aeneas.Std.bind (certcheck_mach.path_check.meaning_node ar f mng) _ = _ at h
  obtain ⟨⟨v, ar1⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the location's node
  have m1 : Grows ar ar1 ∧ ∀ lane x, mng = .Val lane (.Val x) →
      ar1.overflow = true ∨ ar1.nodes.val[v.val]? = some (.Val x) := by
    unfold certcheck_mach.path_check.meaning_node at hm
    cases mng with
    | Val a e =>
      simp only at hm
      refine ⟨(valExpr hm).1, ?_⟩
      rintro lane x hx
      cases hx
      simp only [certcheck_mach.path_check.val_expr, ssa_sym.sym.Arena.val] at hm
      exact (BeamcProofs.CertCheck.ArenaOk.intern_ok hm).2.1
    | EntryWord reg =>
      simp only at hm
      obtain ⟨_, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
      exact ⟨intern_grows' hm, fun _ _ hx => by cases hx⟩
  obtain ⟨g1, n1⟩ := m1
  change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hv : v = ssa_sym.sym.NONE
  · rw [if_pos hv] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    exact ⟨g1, hs, fun _ h => h, fun _ _ _ h => h, fun hc => absurd hc undef⟩
  rw [if_neg hv] at h
  obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, w⟩, hw2, h⟩ := (bind_eq_ok _ _ _).mp h
  have m2 : Grows ar1 ar2 ∧ (w ≠ ssa_sym.sym.NONE → ∀ lane x, mng = .Val lane (.Val x) →
      ar2.overflow = true ∨ ar2.nodes.val[w.val]? = some (.Val x)) := by
    cases mng with
    | Val a e =>
      change Aeneas.Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hw2
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hw2⟩ := (bind_eq_ok _ _ _).mp hw2
      change ok _ = ok _ at hw2
      have e := Result.ok_injective hw2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, rfl⟩ := e
      have gw := (BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound_of
        (Good := BeamcProofs.CertCheck.BootEntry.ValSelf)
        (fun _ _ _ _ g v => BeamcProofs.CertCheck.BootEntry.valSelf_mono g v)
        (BeamcProofs.CertCheck.BootEntry.rowSound_valSelf _ _ _) hwe).1
      refine ⟨⟨gw.1, gw.2⟩, fun hne lane x hx => ?_⟩
      rcases n1 lane x hx with ho | hn
      · exact .inl (gw.2 ho)
      · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.BootEntry.wexpand_val hwe hn hne
        exact .inr (prefix_getElem? gw.1 hn)
    | EntryWord _ =>
      have e := Result.ok_injective hw2
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -, rfl⟩ := e
      exact ⟨grows_rfl _, fun _ _ _ hx => by cases hx⟩
  obtain ⟨g2, n2⟩ := m2
  have g12 := grows_trans g1 g2
  change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hw : w = ssa_sym.sym.NONE
  · rw [if_pos hw] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, -⟩ := e
    exact ⟨g12, hs, fun _ h => h, fun _ _ _ h => h, fun hc => absurd hc undef⟩
  rw [if_neg hw] at h
  have n3 := n2 hw
  obtain ⟨⟨ar3, st1⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨gt, est, -⟩ := BeamcProofs.CertCheck.BootEntry.start_term_spec hst
  have er : st1.regs = st.regs := congrArg (·.regs) est
  have em : st1.mem = st.mem := congrArg (·.mem) est
  have g3 : Grows ar ar3 := grows_trans g12 ⟨gt.1, gt.2⟩
  have n4 : ∀ lane x, mng = .Val lane (.Val x) →
      ar3.overflow = true ∨ ar3.nodes.val[w.val]? = some (.Val x) :=
    fun lane x hx => node_up ⟨gt.1, gt.2⟩ (n3 lane x hx)
  have keepR : ∀ (r : U32) y, RegHolds st r.val y → RegHolds st1 r.val y := by
    intro r y hr; unfold RegHolds; rw [er]; exact hr
  -- a memory location: push the word
  have memCase : ∀ {l' : BeamcCore.Opt.certfmt.MachLoc},
      (do
        let (o, ar4) ← certcheck_mach.path_check.loc_node ar3 l'
        match o with
        | none => ok (certcheck.CC_FORMAT, ar4, st1, work1)
        | some p =>
          let (a, wd) := p
          let v1 ← alloc.vec.Vec.push st1.mem (a, wd, w)
          ok (opt_verify.VALID, ar4, { st1 with mem := v1 }, work1)) = ok (code, ar', st', work') →
      Grows ar ar' ∧ Sorted st'.regs.val ∧ (∀ e ∈ st.mem.val, e ∈ st'.mem.val) ∧
      (∀ (r : U32) y, l ≠ .Reg r → RegHolds st r.val y → RegHolds st' r.val y) ∧
      (code = opt_verify.VALID → ∀ lane x, mng = .Val lane (.Val x) → ar'.overflow = true ∨
        ∃ w : U32, ar'.nodes.val[w.val]? = some (.Val x) ∧ HeldBy l st' w.val) := by
    intro l' h
    obtain ⟨⟨o, ar4⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have g4 := locNode_grows' hl
    cases o with
    | none =>
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      exact ⟨grows_trans g3 g4, by rw [er]; exact hs, fun _ h => by rw [em]; exact h,
        fun r y _ hr => keepR r y hr, fun hc => absurd hc fmt⟩
    | some pr =>
      obtain ⟨a, wd⟩ := pr
      change Aeneas.Std.bind (alloc.vec.Vec.push st1.mem _) _ = _ at h
      obtain ⟨v1, hp, h⟩ := (bind_eq_ok _ _ _).mp h
      change ok _ = _ at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, -⟩ := e
      have hp' := BeamcProofs.CertCheck.WalkRecord.push_val hp
      refine ⟨grows_trans g3 g4, by show Sorted st1.regs.val; rw [er]; exact hs,
        fun e he => ?_, fun r y _ hr => keepR r y hr, fun _ lane x hx => ?_⟩
      · show e ∈ v1.val
        rw [hp', em]; exact List.mem_append_left _ he
      · rcases node_up g4 (n4 lane x hx) with ho | hn
        · exact .inl ho
        · refine .inr ⟨w, hn, .inr ⟨(a, wd, w), ?_, rfl⟩⟩
          show _ ∈ v1.val
          rw [hp']; exact List.mem_append_right _ (List.mem_singleton_self _)
  cases l with
  | Reg r =>
    change Aeneas.Std.bind (certcheck_mach.reg_set st1 r w) _ = _ at h
    obtain ⟨st2, hs2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    obtain ⟨so, eq2, hh⟩ := reg_set_spec (by rw [er]; exact hs) hs2
    refine ⟨g3, so, fun e he => ?_, fun q y hne hq => ?_, fun _ lane x hx => ?_⟩
    · rw [congrArg (·.mem) eq2]; show e ∈ st1.mem.val; rw [em]; exact he
    · refine (hh q.val y).mpr (.inr ⟨fun e => hne ?_, keepR q y hq⟩)
      rw [UScalar.eq_of_val_eq e]
    · rcases n4 lane x hx with ho | hn
      · exact .inl ho
      · exact .inr ⟨w, hn, .inl ⟨r, rfl, (hh r.val w.val).mpr (.inl ⟨rfl, rfl⟩)⟩⟩
  | Slot a => exact memCase h
  | CtxWord a => exact memCase h

/-! ## `locs_sorted`: no register twice -/

/-- `ge a (Reg r) = false`: `a` is a register below `r`. -/
theorem ge_reg {a : BeamcCore.Opt.certfmt.MachLoc} {r : U32}
    (h : core.cmp.PartialOrd.ge.trait_default certfmt.MachLoc.Insts.CoreCmpPartialOrdMachLoc a (.Reg r) =
      ok false) : ∃ r' : U32, a = .Reg r' ∧ r'.val < r.val := by
  cases a with
  | Reg r' =>
    refine ⟨r', rfl, ?_⟩
    simp only [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default, core.cmp.PartialOrd.ge_body,
      certfmt.MachLoc.Insts.CoreCmpPartialOrdMachLoc.partial_cmp, certfmt.MachLoc.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdU32.cmp] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨o, ho, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have ho := Result.ok_injective ho
    have hc := Result.ok_injective hc
    subst ho hc
    have h := Result.ok_injective h
    rw [decide_eq_false_iff_not, not_or] at h
    by_contra hge
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
    · exact h.1 (congrArg some (Nat.compare_eq_gt.mpr hlt))
    · exact h.2 (congrArg some (Nat.compare_eq_eq.mpr heq.symm))
  | Slot x =>
    exfalso
    simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default, core.cmp.PartialOrd.ge_body,
      certfmt.MachLoc.Insts.CoreCmpPartialOrdMachLoc.partial_cmp, certfmt.MachLoc.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdIsize.cmp, read_discriminant, BeamcCore.Opt.certfmt.MachLoc.read_discriminant] at h
    try revert h
    try decide
  | CtxWord x =>
    exfalso
    simp [core.cmp.PartialOrd.ge.trait_default, core.cmp.PartialOrd.ge.default, core.cmp.PartialOrd.ge_body,
      certfmt.MachLoc.Insts.CoreCmpPartialOrdMachLoc.partial_cmp, certfmt.MachLoc.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdIsize.cmp, read_discriminant, BeamcCore.Opt.certfmt.MachLoc.read_discriminant] at h
    try revert h
    try decide

/-- The location before a register is a lower register. -/
def AdjReg (k : BeamcCore.Opt.certfmt.ContractExt) (m : Nat) : Prop :=
  ∀ (h : m + 1 < k.mach_locs.val.length) (r : U32), (k.mach_locs.val[m + 1]).1 = .Reg r →
    ∃ r' : U32, (k.mach_locs.val[m]'(by omega)).1 = .Reg r' ∧ r'.val < r.val

theorem locs_sorted_adj {k : BeamcCore.Opt.certfmt.ContractExt}
    (h : certcheck_mach.path_check.locs_sorted k = ok true) : ∀ m, AdjReg k m := by
  unfold certcheck_mach.path_check.locs_sorted certcheck_mach.path_check.locs_sorted_loop at h
  refine loop_success
    (fun (x : Bool × Usize) => certcheck_mach.path_check.locs_sorted_loop.body k x.1 x.2)
    (fun x => 1 ≤ x.2.val ∧ (x.1 = true → ∀ m, m + 1 < x.2.val → AdjReg k m))
    (fun y => y = true → ∀ m, AdjReg k m) ?_ ?_ (true, 1#usize) true
    ⟨by simp, fun _ m hm => by simp at hm⟩ h rfl
  · rintro ⟨o, i⟩ x' ⟨h1, hI⟩ step
    unfold certcheck_mach.path_check.locs_sorted_loop.body at step
    dsimp only at step h1 hI
    split at step
    · obtain ⟨i2, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ml, mn⟩, hp, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ml1, mn1⟩, hp1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o2, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, h3, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have hi3 : i3.val = i.val + 1 := by
        have hs := UScalar.add_equiv i 1#usize
        rw [h3] at hs; simp at hs; omega
      have hi2 : i2.val + 1 = i.val := by
        have hs := UScalar.sub_equiv i 1#usize
        rw [h2] at hs; simp at hs; omega
      obtain ⟨l0, e0⟩ := vidx_ok _ _ _ hp
      obtain ⟨l1, e1⟩ := vidx_ok _ _ _ hp1
      show 1 ≤ i3.val ∧ (o2 = true → ∀ m, m + 1 < i3.val → AdjReg k m)
      refine ⟨by omega, fun ht m hm => ?_⟩
      subst ht
      cases b with
      | true => simp at ho
      | false =>
        simp only [Bool.false_eq_true, if_false] at ho
        have ho' := Result.ok_injective ho
        rcases Nat.lt_or_ge (m + 1) i.val with hlt | hge
        · exact hI ho' m hlt
        · intro hm1 r hr
          have hm' : m = i2.val := by omega
          subst hm'
          have e1' : ml1 = .Reg r := by
            have : (k.mach_locs.val[i.val]).1 = ml1 := by rw [← e1]
            rw [← this, ← hr]; congr 2; omega
          subst e1'
          obtain ⟨r', hr', lt'⟩ := ge_reg hb
          exact ⟨r', by rw [← e0]; exact hr', lt'⟩
    · cases Result.ok_injective step
  · rintro ⟨o, i⟩ y ⟨h1, hI⟩ step
    unfold certcheck_mach.path_check.locs_sorted_loop.body at step
    dsimp only at step h1 hI
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      intro ho m hm
      refine hI ho m ?_ hm
      have : ¬ i.val < k.mach_locs.val.length := by
        intro hlt; apply hge; simpa [alloc.vec.Vec.len] using hlt
      omega

/-- **No register is named by two locations.** -/
theorem locs_distinct {k : BeamcCore.Opt.certfmt.ContractExt}
    (h : certcheck_mach.path_check.locs_sorted k = ok true) {i j : Nat} (hij : i < j)
    (hj : j < k.mach_locs.val.length) {r : U32} (hr : (k.mach_locs.val[j]).1 = .Reg r) :
    (k.mach_locs.val[i]'(by omega)).1 ≠ .Reg r := by
  have key : ∀ d i, (hd : i + d + 1 < k.mach_locs.val.length) → ∀ r : U32,
      (k.mach_locs.val[i + d + 1]).1 = .Reg r →
      ∃ r' : U32, (k.mach_locs.val[i]'(by omega)).1 = .Reg r' ∧ r'.val < r.val := by
    intro d
    induction d with
    | zero => intro i hd r hr; exact locs_sorted_adj h i hd r hr
    | succ d ih =>
      intro i hd r hr
      obtain ⟨r1, h1, l1⟩ := locs_sorted_adj h (i + d + 1) hd r hr
      obtain ⟨r2, h2, l2⟩ := ih i (by omega) r1 h1
      exact ⟨r2, h2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  obtain ⟨r', h1, l1⟩ := key d i hj r hr
  rw [h1]
  intro e
  cases e
  omega

/-! ## The start-contract loop -/

/-- The first `n` locations are held. -/
def HeldUpTo (k : BeamcCore.Opt.certfmt.ContractExt) (n : Nat) (ar : XAr) (st : certcheck_mach.MState) : Prop :=
  ∀ j x, j < n → LocVal k j x → ar.overflow = true ∨
    ∃ w : U32, ar.nodes.val[w.val]? = some (.Val x) ∧
      ∃ hj : j < k.mach_locs.val.length, HeldBy (k.mach_locs.val[j]).1 st w.val

set_option maxHeartbeats 1000000 in
/-- **The start-contract loop** ends, when accepted, holding every `Val` location. -/
theorem pathLoop0_held {ar : XAr} {f : BeamcCore.Opt.ssa.SsaFunction} {work : U64}
    {k : BeamcCore.Opt.certfmt.ContractExt} {st : certcheck_mach.MState} {alive0 : alloc.vec.Vec U32} {r}
    (hls : certcheck_mach.path_check.locs_sorted k = ok true) (hs : Sorted st.regs.val)
    (h : certcheck_mach.path_check.path_loop0 ar f work k st alive0 opt_verify.VALID 0#usize = ok r) :
    Grows ar r.1 ∧ (r.2.2.2.2.2.2.2.2.2.2 = opt_verify.VALID →
      HeldUpTo k k.mach_locs.val.length r.1 r.2.2.2.2.2.2.2.2.2.1) := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success
    (fun (y : XAr × U64 × certcheck_mach.MState × U8 × Usize) =>
      certcheck_mach.path_check.path_loop0.body f k alive0 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun y => Grows ar y.1 ∧ Sorted y.2.2.1.regs.val ∧
      (y.2.2.2.1 = opt_verify.VALID → HeldUpTo k y.2.2.2.2.val y.1 y.2.2.1))
    (fun r => Grows ar r.1 ∧ (r.2.2.2.2.2.2.2.2.2.2 = opt_verify.VALID →
      HeldUpTo k k.mach_locs.val.length r.1 r.2.2.2.2.2.2.2.2.2.1))
    ?_ ?_ (ar, work, st, opt_verify.VALID, 0#usize) r
    ⟨grows_rfl _, hs, fun _ j x hj => by simp at hj⟩ h
  · rintro ⟨a1, w1, s1, c1, i1⟩ y' ⟨g, so, hI⟩ hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at g so hI
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨⟨l, mng⟩, hp, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨⟨c2, a2, s2, w2⟩, hsl, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.cont.injEq] at e
        subst e
        have hi : i2.val = i1.val + 1 := by
          have hs := UScalar.add_equiv i1 1#usize
          rw [hi2] at hs; simp at hs; omega
        obtain ⟨hl, hpe⟩ := vidx_ok _ _ _ hp
        obtain ⟨g2, so2, mk, rk, nw⟩ := startLoc_held so hsl
        show Grows ar a2 ∧ Sorted s2.regs.val ∧ (c2 = opt_verify.VALID → HeldUpTo k i2.val a2 s2)
        refine ⟨grows_trans g g2, so2, fun hc2 j x hj hx => ?_⟩
        rcases Nat.lt_or_ge j i1.val with hlt | hge
        · rcases hI hv j x hlt hx with ho | ⟨w, hn, hjl, hh⟩
          · exact .inl (g2.2 ho)
          · refine .inr ⟨w, prefix_getElem? g2.1 hn, hjl, ?_⟩
            rcases hh with ⟨r, hr, hh⟩ | ⟨e, he, hh⟩
            · refine .inl ⟨r, hr, rk r _ (fun hlr => ?_) hh⟩
              refine locs_distinct hls hlt hl (r := r) ?_ hr
              rw [← hpe]; exact hlr
            · exact .inr ⟨e, mk e he, hh⟩
        · have hji : j = i1.val := by omega
          subst hji
          obtain ⟨hjl, lane, hx⟩ := hx
          rcases nw hc2 lane x (by rw [← hx, ← hpe]) with ho | ⟨w, hn, hh⟩
          · exact .inl ho
          · exact .inr ⟨w, hn, hjl, by rw [← hpe]; exact hh⟩
      · rw [if_neg hv] at hb
        cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨a1, w1, s1, c1, i1⟩ b ⟨g, so, hI⟩ hb
    unfold certcheck_mach.path_check.path_loop0.body at hb
    dsimp only at g so hI
    by_cases hc : i1 < alloc.vec.Vec.len k.mach_locs
    · rw [if_pos hc] at hb
      by_cases hv : c1 = opt_verify.VALID
      · rw [if_pos hv] at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨⟨_, _, _, _⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try simp only at hb
        obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · rw [if_neg hv] at hb
        have e := Result.ok_injective hb
        simp only [ControlFlow.done.injEq] at e
        subst e
        exact ⟨g, fun hc => absurd hc hv⟩
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      refine ⟨g, fun hc1 j x hj hx => hI hc1 j x ?_ hx⟩
      have : ¬ i1.val < k.mach_locs.val.length := by
        intro hlt; apply hc; simpa [alloc.vec.Vec.len] using hlt
      omega

/-! ## `start_facts` (#2131's `startFacts_grows`; import it once that is on main) -/

theorem fixLit_grows' {ar ar' : XAr} {u : U32} {lits lits' : certcheck_word.Lits}
    (h : certcheck_mach.path_check.fix_lit ar u lits = ok (ar', lits')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.fix_lit at h
  obtain ⟨⟨x, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fif, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨t, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨l, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lits1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, -⟩ := e
  exact grows_trans (grows_trans (BeamcProofs.CertCheck.StartGrows.val_grows h1) (imm_grows' h2))
    (grows_trans (alu_grows h3) (intern_grows' h4))

theorem startFacts_grows' {ar ar' : XAr} {facts : Slice (U32 × BeamcCore.Opt.witness.ValFact)}
    {lits lits' : certcheck_word.Lits}
    (h : certcheck_mach.path_check.start_facts ar facts lits = ok (ar', lits')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.start_facts certcheck_mach.path_check.start_facts_loop at h
  refine loop_success
    (fun (x : XAr × certcheck_word.Lits × Usize) =>
      certcheck_mach.path_check.start_facts_loop.body facts x.1 x.2.1 x.2.2)
    (fun x => Grows ar x.1) (fun y => Grows ar y.1) ?_ ?_ (ar, lits, 0#usize) (ar', lits')
    (grows_rfl _) h
  · rintro ⟨a, l, j⟩ x' g step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    dsimp only at step g
    split at step
    · obtain ⟨⟨i1, vf⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨a1, l1⟩, hf, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      refine grows_trans g ?_
      split at hf
      · exact fixLit_grows' hf
      · have e := Result.ok_injective hf
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact grows_rfl _
    · cases Result.ok_injective step
  · rintro ⟨a, l, j⟩ y g step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    dsimp only at step g
    split at step
    · obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact g

/-! ## The start state holds every alive node -/

/-- The state holds node `x`, in a register or a memory word. -/
theorem HeldBy.stateNode {l : BeamcCore.Opt.certfmt.MachLoc} {st : certcheck_mach.MState} {x : Nat}
    (h : HeldBy l st x) : BeamcProofs.CertCheck.Live.StateNode st x := by
  rcases h with ⟨r, -, e, he, -, hx⟩ | ⟨e, he, hx⟩
  · exact .inl ⟨e, he, hx⟩
  · exact .inr (.inl ⟨e, he, .inr hx⟩)

variable {World : Type}

/-- **The start's alive nodes** are in the walk's arena, and in every set `L` that covers the start state
(ALIVE-LIVE at the path's start; with `L` the nodes that are no pending result, `AliveIn`). Premises: the checked contract names no location twice
(`locs_sorted`, `Accepts.listed`), the walk's arena is well formed (`Facts`) and has one node per
value (`ValUniq`). -/
theorem aliveNode_start {X : CutCtx World} {pi ci : Usize} {ar0 : XAr} {w0 : U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits}
    (hls : ∀ hk : ci.val < X.cert.contracts.val.length,
      certcheck_mach.path_check.locs_sorted X.cert.contracts.val[ci.val] = ok true)
    (ht : TgtAt X pi ci ar0 w0 0 y psT lits) (fa : Facts y.1) (vu : ValUniq y.1) {L : Nat → Prop}
    (cov : Cov L y.1 y.2.1) : ∀ alv, certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv →
      ∀ x ∈ alv.val, x.val < y.1.nodes.val.length ∧ L x.val := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := ht
  obtain ⟨rfl, rfl, -⟩ := WalkRun.zero hw.2 rfl
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
  obtain ⟨p4s, o4s, ⟨ts, tg, sz, hst2s⟩, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
  have g4s : Grows ar4 ar4s := ⟨p4s, o4s⟩
  dsimp only at fa vu cov ⊢
  intro alv ha x hx
  obtain ⟨wf, -, no, sm, -⟩ := fa
  -- the start's preamble
  obtain ⟨hkc, hic, st0, st1, st2, a1, a2, a3, vub, homes, v11, v14, l0, bf0,
    hst0, -, hch, ⟨alive0, arA, hal0, _, -, hloop⟩, hheap, -, est, -, -, -, -, -, hfacts⟩ := hsr
  obtain ⟨hk', homes', a1', alive0', arA', hch', hal0', hpush⟩ := hal
  rw [hch] at hch'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hch'
  obtain ⟨rfl, rfl⟩ := hch'
  rw [hal0] at hal0'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hal0'
  obtain ⟨rfl, rfl⟩ := hal0'
  -- the table is the start leaves
  have hxa : x ∈ alive0.val := by
    have e := alive_at_val ha
    have hc : al.val = [(0#u32, alive0)] := by rw [BeamcProofs.CertCheck.WalkRecord.push_val hpush]; simp
    simp only [hps0, startP, hc, lastAl, List.foldl_cons, List.foldl_nil] at e
    split at e
    · rw [e] at hx; exact hx
    · rw [e] at hx; simp [alloc.vec.Vec.new] at hx
  -- growth from each point to the walk's arena
  have rs : Sorted st0.regs.val := by
    have e := Result.ok_injective hst0
    rw [← e]; simp [Sorted, alloc.vec.Vec.new]
  obtain ⟨gl, held⟩ := pathLoop0_held (hls hkc) (by exact rs) hloop
  have held := held rfl
  dsimp only at gl held
  have gh : Grows a2 a3 ∧ (∀ r z, RegHolds st1 r z → RegHolds st2 r z) ∧ st2.mem = st1.mem := by
    split at hheap
    · obtain ⟨⟨_, a, s⟩, hg, hheap⟩ := (bind_eq_ok _ _ _).mp hheap
      have e := Result.ok_injective hheap
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨⟨g, hr, -, hm, -⟩, -⟩ := BeamcProofs.CertCheck.Rebuild.reg_get_holds hg
      exact ⟨g, hr, hm⟩
    · have e := Result.ok_injective hheap
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨grows_rfl _, fun _ _ h => h, rfl⟩
  have g2 : Grows a2 ar4s :=
    grows_trans gh.1 (grows_trans (startFacts_grows' hfacts) (grows_trans (paired_results_grow hpr) g4s))
  have g1 : Grows arA ar4s := grows_trans gl g2
  have nov : ∀ {b : XAr}, Grows b ar4s → b.overflow ≠ true := fun g o => by
    have := g.2 o; rw [no] at this; cases this
  -- the leaf is some location's node, and the location holds a node of the same value
  obtain ⟨-, named⟩ := startAlive_named hal0
  obtain ⟨j, v, hlv, hn⟩ := (named x hxa).resolve_left (nov g1)
  obtain ⟨w, hnw, hjl, hh⟩ := (held j v hlv.1 hlv).resolve_left (nov g2)
  have hxw : x.val = w.val := vu _ _ v (prefix_getElem? g1.1 hn) (prefix_getElem? g2.1 hnw)
  have hsn : BeamcProofs.CertCheck.Live.StateNode st2s w.val := by
    refine HeldBy.stateNode (l := (X.cert.contracts.val[ci.val].mach_locs.val[j]).1) ?_
    subst est
    rw [hst2s]
    rcases hh with ⟨r, hr, hh⟩ | ⟨e, he, hh⟩
    · exact .inl ⟨r, hr, by
        unfold RegHolds at *
        have := gh.2.1 _ _ hh
        dsimp only; rw [hmf]; exact this⟩
    · exact .inr ⟨e, by show e ∈ stM.mem.val; rw [hmf, gh.2.2]; exact he, hh⟩
  have h4 := prefix_getElem? g2.1 hnw
  have hv : ((BeamcProofs.RouteB.Checker.MachInv.wArena ar4s)[w.val]?.any isValueNode) = true := by
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain h4 (by simp [BeamcProofs.RouteB.Checker.MachInv.decodeLeaf])]
    rfl
  rw [hxw]
  exact ⟨(List.getElem?_eq_some_iff.mp h4).1, cov w.val (.inl hsn) ar4s (grows_rfl _) no sm wf w.val .refl hv⟩

/-- **The start's alive value nodes are live** in every live set that covers the start state. -/
theorem aliveVal_start {X : CutCtx World} {pi ci : Usize} {ar0 : XAr} {w0 : U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits}
    (hls : ∀ hk : ci.val < X.cert.contracts.val.length,
      certcheck_mach.path_check.locs_sorted X.cert.contracts.val[ci.val] = ok true)
    (ht : TgtAt X pi ci ar0 w0 0 y psT lits) (fa : Facts y.1) (vu : ValUniq y.1) {L : Nat → Prop}
    (cov : Cov L y.1 y.2.1) : ∀ u, AliveVal y.1 psT y.2.1.epoch u → L u := by
  rintro u ⟨⟨alv, ha, x, hx, rfl⟩, -, -⟩
  exact (aliveNode_start hls ht fa vu cov alv ha x hx).2

end BeamcProofs.CertCheck.AliveStart
