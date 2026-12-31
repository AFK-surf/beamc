import BeamcProofs.CertCheck.StartLift
import BeamcProofs.CertCheck.BootEntry
import BeamcProofs.CertCheck.HomesSp
import BeamcProofs.SsaSym.SrcWalk

/-!
# What the preamble's state names (`START-NODES`' node part; P1)

`StartRun` builds the start state from the cut's contract: `start_loc` binds each location to the
word of a source value (`Val u`), of a constant row, or to the entry word `Csr r`; a memory location's
address is `SpEntry` or `Ctx` plus an immediate (`Arena::add`); the heap register is read once
(`reg_get`, a `Fresh`); `start_facts` adds tag tests of source values. So every node the state names is
a value leaf, an entry word, a `Fresh` or a closed machine expression, and the literals read nothing
of the machine: `startShape_of_startRun` gives `StartLift.StartShape` in every later arena without
overflow, for any cut, not only the entry's (`BootEntry`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartNodes

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveWalk (StateNodeF)
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Collect (Stable isCsr epOK isReadLeaf unbVal)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec reg_get_spec)
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows imm_grows intern_node)
open BeamcProofs.CertCheck.AddReach (Closed Later Later.mono grows_trans' imm_later add_reach
  alu_reach AluNode)
open BeamcProofs.CertCheck.HomesSp (w_node)
open BeamcProofs.CertCheck.StartLift (StartNode ReadFree StartShape)
open BeamcProofs.CertCheck.CutWalk (StartRun)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev MState := certcheck_mach.MState
abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node

theorem inj3 {α β γ : Type} {a a' : α} {b b' : β} {c c' : γ}
    (h : (ok (a, b, c) : Result (α × β × γ)) = ok (a', b', c')) : a = a' ∧ b = b' ∧ c = c' := by
  cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

theorem inj4 {α β γ δ : Type} {a a' : α} {b b' : β} {c c' : γ} {d d' : δ}
    (h : (ok (a, b, c, d) : Result (α × β × γ × δ)) = ok (a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Leaves -/

/-- A source leaf: a value or a constant. -/
def SrcLeaf : Node → Prop
  | .Val _ | .Int _ | .AtomC _ | .NilC | .FloatC _ | .LitC _ | .I64C _ | .BoolC _ | .F64C _ => True
  | _ => False

/-- A word leaf of the start state. -/
def WordLeaf : Node → Prop
  | .Val _ | .Imm _ | .Literal _ | .Csr _ | .Fresh _ => True
  | _ => False

/-- Node `x` is a `p` leaf (or the arena overflowed). -/
def LeafAt (p : Node → Prop) (ar : Arena) (x : Nat) : Prop :=
  ar.overflow = true ∨ ∃ n, ar.nodes.val[x]? = some n ∧ p n

theorem LeafAt.mono {p : Node → Prop} {ar ar' : Arena} {x : Nat} (g : Grows ar ar')
    (h : LeafAt p ar x) : LeafAt p ar' x := by
  rcases h with h | ⟨n, h, hp⟩
  · exact .inl (g.2 h)
  · exact .inr ⟨n, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 h, hp⟩

theorem leafAt_intern {p : Node → Prop} {ar ar' : Arena} {n : Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) (hp : p n) : LeafAt p ar' id.val := by
  obtain ⟨-, hn, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  rcases hn with ho | hn
  · exact .inl ho
  · exact .inr ⟨n, hn, hp⟩

theorem leafAt_imm {ar ar' : Arena} {c : U64} {id : U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) : LeafAt WordLeaf ar' id.val := by
  unfold ssa_sym.sym.Arena.imm at h
  exact leafAt_intern h trivial

/-! ## A constant row's node -/

theorem srcLeaf_of {nd : Node} (h1 : BeamcProofs.SsaSym.Ext.IsLeafNode (BeamcProofs.SsaSym.Ext.absNode nd))
    (h2 : BeamcProofs.SsaSym.Ext.SrcNode (BeamcProofs.SsaSym.Ext.absNode nd)) : SrcLeaf nd := by
  cases nd with
  | Op o a b =>
    simp only [BeamcProofs.SsaSym.Ext.absNode] at h1
    split at h1 <;> exact h1.elim
  | _ => first | trivial | exact h1.elim | exact h2.elim

/-- `const_node`'s loop invariant: the arena grew, and a found node is a source leaf. -/
def CInv (ar0 : Arena) (ar : Arena) (out : U32) : Prop :=
  Grows ar0 ar ∧ (out ≠ ssa_sym.sym.NONE → LeafAt SrcLeaf ar out.val)

theorem const_inner {f : BeamcCore.Opt.ssa.SsaFunction} {u : U32} {ar0 : Arena} {b : Usize}
    {ar : Arena} {out : U32} {k : Usize} {ar' : Arena} {out' : U32} (g : CInv ar0 ar out)
    (h : certcheck_mach.path_check.const_node_loop0_loop0 ar f.id f.mod_atom f.fun_atom f.arity
      f.conv f.param_types f.ret_types f.blocks f.val_types u out b k = ok (ar', out')) :
    CInv ar0 ar' out' := by
  unfold certcheck_mach.path_check.const_node_loop0_loop0 at h
  refine loop_success _ (fun (s : Arena × U32 × Usize) => CInv ar0 s.1 s.2.1)
    (fun (r : Arena × U32) => CInv ar0 r.1 r.2) ?_ ?_ _ _ g h
  · rintro ⟨ar1, out1, k1⟩ x' g1 step
    unfold certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step
    obtain ⟨sb, -, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨ins, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b1, hb1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar2, out2⟩, hblk, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have st := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at st
        subst st
        show CInv ar0 ar2 out2
        cases b1
        · simp only [Bool.false_eq_true, ite_false] at hblk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hblk)
          exact g1
        · simp only [ite_true] at hblk
          obtain ⟨sl, -, hblk⟩ := (bind_eq_ok _ _ _).mp hblk
          obtain ⟨⟨s1, ar3⟩, hi, hblk⟩ := (bind_eq_ok _ _ _).mp hblk
          obtain ⟨i5, hi5, hblk⟩ := (bind_eq_ok _ _ _).mp hblk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hblk)
          rcases BeamcProofs.SsaSym.Ext.const_sym_pc
              (BeamcProofs.SsaSym.Ext.defines_const_true hb1) hi with ⟨rfl, hd⟩ | ⟨d, nd, n, hin, hd, hr⟩
          · have l1 : ¬ s1.defs.len = 1#usize := by
              intro e; have := congrArg (·.val) e; simp [alloc.vec.Vec.len, hd] at this
            simp only [ite_eq_right l1] at hi5
            obtain rfl := Result.ok_injective hi5
            exact g1
          · have l1 : s1.defs.len = 1#usize := by
              apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hd]
            simp only [ite_eq_left l1] at hi5
            obtain ⟨⟨p1, p2⟩, hpr, hi5⟩ := (bind_eq_ok _ _ _).mp hi5
            obtain ⟨lt0, he⟩ := vidx_ok _ _ _ hpr
            have hp : (p1, p2) = (d, n) := by rw [he]; simp [hd]
            cases hp
            obtain rfl := Result.ok_injective hi5
            exact ⟨grows_trans' g1.1 (intern_grows hin), fun _ => leafAt_intern hin
              (srcLeaf_of (BeamcProofs.SsaSym.Ext.baseRecipe_leaf hr)
                (BeamcProofs.SsaSym.Ext.baseRecipe_leaf_src hr))⟩
      · simp at step
    · simp at step
  · rintro ⟨ar1, out1, k1⟩ ⟨ar2, out2⟩ g1 step
    unfold certcheck_mach.path_check.const_node_loop0_loop0.body at step
    dsimp only at step
    obtain ⟨sb, -, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · split at step
      · obtain ⟨ins, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b1, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ar3, out3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · have st := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at st
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
        exact g1
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact g1

theorem const_node_leaf {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction} {u v : U32}
    (h : certcheck_mach.path_check.const_node ar f u = ok (v, ar')) : CInv ar ar' v := by
  unfold certcheck_mach.path_check.const_node certcheck_mach.path_check.const_node_loop0 at h
  refine loop_success _ (fun (s : Arena × U32 × Usize) => CInv ar s.1 s.2.1)
    (fun (r : U32 × Arena) => CInv ar r.2 r.1) ?_ ?_ _ _ ⟨grows_refl _, fun hn => absurd rfl hn⟩ h
  · rintro ⟨ar1, out1, b1⟩ x' g1 step
    unfold certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨ar2, out2⟩, hin, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have st := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at st
        subst st
        exact const_inner g1 hin
      · simp at step
    · simp at step
  · rintro ⟨ar1, out1, b1⟩ ⟨out2, ar2⟩ g1 step
    unfold certcheck_mach.path_check.const_node_loop0.body at step
    dsimp only at step
    split at step
    · split at step
      · obtain ⟨⟨ar3, out3⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨b2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · have st := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at st
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
        exact g1
    · have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj st
      exact g1

theorem val_expr_leaf {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {e : BeamcCore.Opt.opt_verify.cut.ValExpr} {v : U32}
    (h : certcheck_mach.path_check.val_expr ar f e = ok (v, ar')) : CInv ar ar' v := by
  cases e with
  | Val u =>
    simp only [certcheck_mach.path_check.val_expr, ssa_sym.sym.Arena.val] at h
    exact ⟨intern_grows h, fun _ => leafAt_intern h trivial⟩
  | Const u => exact const_node_leaf h
  | _ =>
    simp only [certcheck_mach.path_check.val_expr] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨grows_refl _, fun hn => absurd rfl hn⟩

/-! ## `wexpand` of a source leaf is a word leaf -/

/-- A source leaf expands to a word leaf (the node is in the arena). -/
def Exp (ar : Arena) (x r : U32) : Prop :=
  x.val < ar.nodes.val.length ∧
    ((∃ n, ar.nodes.val[x.val]? = some n ∧ SrcLeaf n) → LeafAt WordLeaf ar r.val)

theorem exp_mono {ar ar' : Arena} {x r : U32} (g : BeamcProofs.RouteB.Cut.Wexpand.Grows ar ar')
    (h : Exp ar x r) : Exp ar' x r := by
  obtain ⟨lt, h⟩ := h
  refine ⟨lt_of_lt_of_le lt g.1.length_le, fun ⟨n, hn, hl⟩ => LeafAt.mono g (h ⟨n, ?_, hl⟩)⟩
  have e := BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 (List.getElem?_eq_getElem lt)
  rw [hn] at e
  rw [List.getElem?_eq_getElem lt, e]

theorem rowSound_exp (lits : certcheck_word.Lits) (alive : Slice U32) (epoch : U32) :
    BeamcProofs.RouteB.Cut.Wexpand.RowSound lits alive epoch Exp := by
  intro ar memo top r ar' h
  have gr := BeamcProofs.RouteB.Cut.Wexpand.row_grows h
  refine ⟨gr, fun hr _ _ => ?_⟩
  unfold certcheck_word.row at h
  obtain ⟨n1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg' := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  have hlt : top.val < ar.nodes.val.length := (List.getElem?_eq_some_iff.mp hg').1
  refine ⟨lt_of_lt_of_le hlt gr.1.length_le, fun ⟨n, hn, hl⟩ => ?_⟩
  have e := BeamcProofs.RouteB.Cut.Wexpand.prefix_get gr.1 hg'
  rw [hn] at e
  rw [← Option.some.inj e] at hg' h
  have none : ∀ {a : Arena}, (ok (ssa_sym.sym.NONE, a) : Result (U32 × Arena)) = ok (r, ar') → False :=
    fun h => hr (Prod.mk.inj (Result.ok_injective h)).1.symm
  cases n with
  | Val k =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rcases BeamcProofs.RouteB.Cut.Wexpand.alive_leaf_cases hi with e' | e'
    · subst e'; exact .inr ⟨_, hg', trivial⟩
    · exact absurd e' hr
  | Int c =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact leafAt_imm h
      · exact (none h).elim
    · exact (none h).elim
  | AtomC a =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact leafAt_imm h
  | NilC => exact leafAt_imm h
  | FloatC b => exact (none h).elim
  | LitC k => exact leafAt_intern h trivial
  | I64C c =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact leafAt_imm h
  | BoolC b =>
    dsimp only at h
    split at h <;> exact leafAt_imm h
  | F64C b => exact leafAt_imm h
  | _ => exact hl.elim

/-! ## Expressions that read nothing of the machine -/

/-- Every node `x` reaches passes `p`. -/
def AllR (p : WNode → Bool) (T : Arena) (x : U32) : Prop :=
  ∀ y, Reaches (wArena T) x.val y → ∃ w, (wArena T)[y]? = some w ∧ p w = true

/-- `Stable` at epoch 0 with no unboxed lane, as a test. -/
def pStable (w : WNode) : Bool := !isValueNode w && !isReadLeaf w && epOK 0 w && !isCsr w

/-- `ReadFree`, as a test. -/
def pRead (w : WNode) : Bool := !isReadLeaf w && epOK 0 w

theorem allR_node {p : WNode → Bool} {T : Arena} {x : U32} {w : WNode}
    (hx : (wArena T)[x.val]? = some w) (hp : p w = true)
    (hk : ∀ k ∈ kidsW w, AllR p T k) : AllR p T x := by
  intro y hy
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w', hw', -, k, hk', rfl⟩, hr⟩
  · exact ⟨w, hx, hp⟩
  · rw [hx] at hw'
    cases hw'
    exact hk k hk' y hr

theorem closed_allR {p : WNode → Bool} (h1 : ∀ a b, p (.Add a b) = true)
    (h2 : ∀ a b, p (.Sub a b) = true) (h3 : ∀ c, p (.Imm c) = true) :
    Closed (fun _ => True) (AllR p) where
  add T _ id a b hn ga gb := by
    refine allR_node (w_node hn) (h1 a b) ?_
    intro k hk
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, kidsW, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ga
    · exact gb
  sub T _ id a b hn ga gb := by
    refine allR_node (w_node hn) (h2 a b) ?_
    intro k hk
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, kidsW, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ga
    · exact gb
  imm T _ id c hn := allR_node (w_node hn) (h3 c)
    (by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW])

/-- What a good node reaches is good: what `add_reach` / `alu_reach` ask of their operands. -/
theorem allR_later {p : WNode → Bool} {ar : Arena} {x t : U32}
    (hx : Later (fun _ => True) (AllR p) ar x) (hr : Reaches (wArena ar) x.val t.val) :
    Later (fun _ => True) (AllR p) ar t := by
  intro T _ hT ho y hy
  exact hx T trivial hT ho y
    (Relation.ReflTransGen.trans (Reaches.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix hT) hr) hy)

/-- An interned leaf is good in every later arena. -/
theorem leaf_later {p : WNode → Bool} {ar ar' : Arena} {n : Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) (hp : p (ofExtractedLeaf n) = true)
    (hk : kidsW (ofExtractedLeaf n) = []) : Later (fun _ => True) (AllR p) ar' id := by
  intro T _ hT ho
  obtain ⟨hn, -, -⟩ := intern_node h hT ho
  exact allR_node (w_node hn) hp (by simp [hk])

theorem closedS : Closed (fun _ => True) (AllR pStable) :=
  closed_allR (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem closedR : Closed (fun _ => True) (AllR pRead) :=
  closed_allR (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

/-- `add` / `alu`'s operand premise from two good operands. -/
theorem ops_later {p : WNode → Bool} {ar : Arena} {a b : U32}
    (ha : Later (fun _ => True) (AllR p) ar a) (hb : Later (fun _ => True) (AllR p) ar b) :
    ∀ t : U32, (Reaches (wArena ar) a.val t.val ∨ Reaches (wArena ar) b.val t.val) →
      Later (fun _ => True) (AllR p) ar t := fun _ ht =>
  ht.elim (allR_later ha) (allR_later hb)

/-- **A contract location's address** is `SpEntry` or `Ctx` plus an immediate. -/
theorem loc_node_later {ar ar' : Arena} {l : BeamcCore.Opt.certfmt.MachLoc} {o : Option (U32 × U8)}
    (h : certcheck_mach.path_check.loc_node ar l = ok (o, ar')) :
    Grows ar ar' ∧ ∀ q, o = some q → Later (fun _ => True) (AllR pStable) ar' q.1 := by
  have core : ∀ {n : Node} {c k a : U32} {i : U64} {ar1 ar2 : Arena},
      ssa_sym.sym.Arena.intern ar n = ok (c, ar1) → pStable (ofExtractedLeaf n) = true →
      kidsW (ofExtractedLeaf n) = [] → ssa_sym.sym.Arena.imm ar1 i = ok (k, ar2) →
      ssa_sym.sym.Arena.add ar2 c k false = ok (a, ar') →
      Grows ar ar' ∧ Later (fun _ => True) (AllR pStable) ar' a := by
    intro n c k a i ar1 ar2 hc hp hk0 hk ha
    have lc := (leaf_later hc hp hk0).mono (imm_grows hk)
    obtain ⟨g, la⟩ := add_reach closedS (ops_later lc (imm_later closedS hk)) ha
    exact ⟨grows_trans' (grows_trans' (intern_grows hc) (imm_grows hk)) g, la⟩
  unfold certcheck_mach.path_check.loc_node at h
  cases l with
  | Reg r =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨grows_refl _, fun q hq => by cases hq⟩
  | Slot off =>
    dsimp only at h
    obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨g, la⟩ := core hc rfl rfl hk ha
    exact ⟨g, fun q hq => by cases hq; exact la⟩
  | CtxWord off =>
    dsimp only at h
    obtain ⟨⟨c, ar1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨k, ar2⟩, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨a, ar3⟩, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨g, la⟩ := core hc rfl rfl hk ha
    exact ⟨g, fun q hq => by cases hq; exact la⟩

/-! ## One contract location, and the loop -/

/-- The nodes a start state names, before the heap register's read. -/
def Named (ar : Arena) (st : MState) : Prop :=
  Sorted st.regs.val ∧ (∀ r x, RegHolds st r x → LeafAt WordLeaf ar x) ∧
    (∀ t ∈ st.terms.val, LeafAt WordLeaf ar t.val) ∧
    ∀ e ∈ st.mem.val, Later (fun _ => True) (AllR pStable) ar e.1 ∧ LeafAt WordLeaf ar e.2.2.val

theorem Named.mono {ar ar' : Arena} {st : MState} (g : Grows ar ar') (h : Named ar st) :
    Named ar' st :=
  ⟨h.1, fun r x hx => (h.2.1 r x hx).mono g, fun t ht => (h.2.2.1 t ht).mono g,
    fun e he => ⟨(h.2.2.2 e he).1.mono g, (h.2.2.2 e he).2.mono g⟩⟩

theorem start_loc_named {ar ar' : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : MState} {alive : Slice U32}
    {work work' : U64} {code : U8}
    (hs : Named ar st)
    (h : certcheck_mach.path_check.start_loc ar f e st alive work = ok (code, ar', st', work')) :
    Grows ar ar' ∧ st' = { st with regs := st'.regs, terms := st'.terms, mem := st'.mem } ∧
      Named ar' st' := by
  obtain ⟨l, mng⟩ := e
  unfold certcheck_mach.path_check.start_loc at h
  try dsimp only at h
  obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the location's meaning, and its word
  have meaning : Grows ar ar1 ∧ ((∃ lane ve, mng = .Val lane ve) → v ≠ ssa_sym.sym.NONE →
      LeafAt SrcLeaf ar1 v.val) ∧ ((∃ reg, mng = .EntryWord reg) → LeafAt WordLeaf ar1 v.val) := by
    unfold certcheck_mach.path_check.meaning_node at hmn
    cases mng with
    | Val lane ve =>
      obtain ⟨g, hl⟩ := val_expr_leaf hmn
      exact ⟨g, fun _ => hl, fun ⟨_, he⟩ => (by cases he)⟩
    | EntryWord reg =>
      dsimp only at hmn
      obtain ⟨c8, -, hmn⟩ := (bind_eq_ok _ _ _).mp hmn
      exact ⟨intern_grows hmn, fun ⟨_, _, he⟩ => (by cases he), fun _ => leafAt_intern hmn trivial⟩
  obtain ⟨g1, mv, me⟩ := meaning
  change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hv : v = ssa_sym.sym.NONE
  · rw [ite_eq_left hv] at h
    obtain ⟨-, rfl, rfl, -⟩ := inj4 h
    exact ⟨g1, rfl, hs.mono g1⟩
  rw [ite_eq_right hv] at h
  obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
  have word : Grows ar1 ar2 ∧ (w ≠ ssa_sym.sym.NONE → LeafAt WordLeaf ar2 w.val) := by
    cases mng with
    | Val lane ve =>
      try dsimp only at hwx
      change Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hwx
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      change ok _ = ok _ at hwx
      obtain ⟨rfl, rfl, rfl⟩ := inj3 hwx
      obtain ⟨g, hg⟩ := BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound_of (Good := Exp)
        (fun _ _ _ _ g x => exp_mono g x) (rowSound_exp _ _ _) hwe
      refine ⟨g, fun hw => ?_⟩
      rcases mv ⟨_, _, rfl⟩ hv with ho | ⟨n, hn, hl⟩
      · exact .inl (g.2 ho)
      · exact (hg hw).2 ⟨n, BeamcProofs.RouteB.Cut.Wexpand.prefix_get g.1 hn, hl⟩
    | EntryWord reg =>
      change ok _ = ok _ at hwx
      obtain ⟨rfl, rfl, rfl⟩ := inj3 hwx
      exact ⟨grows_refl _, fun _ => me ⟨_, rfl⟩⟩
  obtain ⟨g2, hw2⟩ := word
  have g12 := grows_trans' g1 g2
  change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hw : w = ssa_sym.sym.NONE
  · rw [ite_eq_left hw] at h
    obtain ⟨-, rfl, rfl, -⟩ := inj4 h
    exact ⟨g12, rfl, hs.mono g12⟩
  rw [ite_eq_right hw] at h
  obtain ⟨⟨ar4, st4⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨g4, frm4, terms4⟩ := BeamcProofs.CertCheck.BootEntry.start_term_spec hst
  have g124 : Grows ar ar4 := grows_trans' g12 g4
  have hr4 : st4.regs = st.regs := by rw [frm4]
  have hm4 : st4.mem = st.mem := by rw [frm4]
  have hw4 : LeafAt WordLeaf ar4 w.val := (hw2 hw).mono g4
  have ht4 : ∀ t ∈ st4.terms.val, LeafAt WordLeaf ar4 t.val := fun t ht => by
    rcases terms4 t ht with ht | ⟨lane, u, -, -, hn⟩
    · exact (hs.2.2.1 t ht).mono g124
    · cases ho : ar4.overflow
      · exact .inr ⟨_, hn ho, trivial⟩
      · exact .inl ho
  -- a memory location: one entry more
  have memCase : ∀ {o : Option (U32 × U8)} {ar5 : Arena},
      certcheck_mach.path_check.loc_node ar4 l = ok (o, ar5) →
      (match o with
        | none => ok (certcheck.CC_FORMAT, ar5, st4, work1)
        | some p => (do
          let v1 ← alloc.vec.Vec.push st4.mem (p.1, p.2, w)
          ok (opt_verify.VALID, ar5, { st4 with mem := v1 }, work1))) = ok (code, ar', st', work') →
      Grows ar ar' ∧ st' = { st with regs := st'.regs, terms := st'.terms, mem := st'.mem } ∧
        Named ar' st' := by
    intro o ar5 hln h
    obtain ⟨g5, la⟩ := loc_node_later hln
    have g5' := grows_trans' g124 g5
    have old : Named ar5 st4 := ⟨by rw [hr4]; exact hs.1,
      fun r x hx => (hs.2.1 r x (by
        obtain ⟨en, hen, h1, h2⟩ := hx
        exact ⟨en, hr4 ▸ hen, h1, h2⟩)).mono g5',
      fun t ht => (ht4 t ht).mono g5, fun x hx => by
        rw [hm4] at hx
        exact ⟨(hs.2.2.2 x hx).1.mono g5', (hs.2.2.2 x hx).2.mono g5'⟩⟩
    cases o with
    | none =>
      obtain ⟨-, rfl, rfl, -⟩ := inj4 h
      exact ⟨g5', by conv_lhs => rw [frm4]
                     simp only [hr4, hm4], old⟩
    | some p =>
      dsimp only at h
      obtain ⟨v1, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, rfl, rfl, -⟩ := inj4 h
      have hv1 := BeamcProofs.Ssa.push_ok _ _ _ hpush
      refine ⟨g5', ?_, old.1, old.2.1, old.2.2.1, fun x hx => ?_⟩
      · show { st4 with mem := v1 } = _
        conv_lhs => rw [frm4]
        all_goals simp only [hr4]
      · change x ∈ v1.val at hx
        rw [hv1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact old.2.2.2 x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨la p rfl, hw4.mono g5⟩
  cases l with
  | Reg r =>
    try dsimp only at h
    obtain ⟨st1, hset, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨-, rfl, rfl, -⟩ := inj4 h
    obtain ⟨srt, frm, holds⟩ := reg_set_spec (by rw [hr4]; exact hs.1) hset
    refine ⟨g124, ?_, srt, fun r' x hx => ?_, fun t ht => ?_, fun x hx => ?_⟩
    · rw [frm]; conv_lhs => rw [frm4]
      all_goals simp only [hm4]
    · rcases (holds r' x).mp hx with ⟨-, rfl⟩ | ⟨-, en, hen, h1, h2⟩
      · exact hw4
      · exact (hs.2.1 r' x ⟨en, hr4 ▸ hen, h1, h2⟩).mono g124
    · rw [frm] at ht; exact ht4 t ht
    · rw [frm] at hx
      have hx' : x ∈ st.mem.val := by rw [← hm4]; exact hx
      exact ⟨(hs.2.2.2 x hx').1.mono g124, (hs.2.2.2 x hx').2.mono g124⟩
  | Slot off =>
    try dsimp only at h
    obtain ⟨⟨o, ar5⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
    exact memCase hln h
  | CtxWord off =>
    try dsimp only at h
    obtain ⟨⟨o, ar5⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
    exact memCase hln h

/-- **The start-contract loop** (`path_loop0`): every node the state names is a word leaf or an
address, and only the registers, the terms and the memory entries change. -/
theorem path_loop0_named {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt} {ar0 : Arena}
    {work st0 alive0 code i3 res} (h0 : Named ar0 st0)
    (h : certcheck_mach.path_check.path_loop0 ar0 f work k st0 alive0 code i3 = ok res) :
    Grows ar0 res.1 ∧ res.2.2.2.2.2.2.2.2.2.1 = { st0 with
        regs := res.2.2.2.2.2.2.2.2.2.1.regs, terms := res.2.2.2.2.2.2.2.2.2.1.terms,
        mem := res.2.2.2.2.2.2.2.2.2.1.mem } ∧
      Named res.1 res.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _
    (fun x => Grows ar0 x.1 ∧ x.2.2.1 = { st0 with
        regs := x.2.2.1.regs, terms := x.2.2.1.terms, mem := x.2.2.1.mem } ∧ Named x.1 x.2.2.1)
    (fun y => Grows ar0 y.1 ∧ y.2.2.2.2.2.2.2.2.2.1 = { st0 with
      regs := y.2.2.2.2.2.2.2.2.2.1.regs, terms := y.2.2.2.2.2.2.2.2.2.1.terms,
      mem := y.2.2.2.2.2.2.2.2.2.1.mem } ∧ Named y.1 y.2.2.2.2.2.2.2.2.2.1) ?_ ?_ _ _
    ⟨grows_refl _, rfl, h0⟩ h
  · rintro ⟨ar1, w1, st1, c1, j⟩ x' ⟨g0, frm0, inv⟩ step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨code2, ar2, st2, w2⟩, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨g, frm, nm⟩ := start_loc_named inv hsl
        refine ⟨grows_trans' g0 g, ?_, nm⟩
        dsimp only at frm0 frm ⊢
        rw [frm]; conv_lhs => rw [frm0]
      · simp at step
    · simp at step
  · rintro ⟨ar1, w1, st1, c1, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact inv
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact inv

/-! ## The start literals -/

/-- A tag test of a source value reads nothing of the machine. -/
theorem fix_lit_later {ar ar' : Arena} {u : U32} {lits lits' : certcheck_word.Lits}
    (h : certcheck_mach.path_check.fix_lit ar u lits = ok (ar', lits')) :
    Grows ar ar' ∧ ∀ p ∈ lits'.v.val, p ∈ lits.v.val ∨
      Later (fun _ => True) (AllR pRead) ar' p.1 := by
  unfold certcheck_mach.path_check.fix_lit at h
  obtain ⟨⟨x, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨fif, ar2⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨t, ar3⟩, ht, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨l, ar4⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lits1, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  unfold ssa_sym.sym.Arena.val at hx
  have lx : Later (fun _ => True) (AllR pRead) ar2 x := (leaf_later hx rfl rfl).mono (imm_grows hf)
  have lf : Later (fun _ => True) (AllR pRead) ar2 fif := imm_later closedR hf
  have bin : ∀ T : Arena, True → ∀ (id a b : U32) (n : Node), T.nodes.val[id.val]? = some n →
      AluNode n a b → AllR pRead T a → AllR pRead T b → AllR pRead T id := by
    intro T _ id a b n hn ha ga gb
    rcases ha with rfl | rfl | rfl | rfl <;>
      (refine allR_node (w_node hn) rfl ?_
       intro k hk
       simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, kidsW, List.mem_cons,
         List.not_mem_nil, or_false] at hk
       rcases hk with rfl | rfl
       · exact ga
       · exact gb)
  obtain ⟨g3, lt⟩ := alu_reach closedR bin (ops_later lx lf) ht
  have g4 := intern_grows hl
  refine ⟨grows_trans' (grows_trans' (grows_trans' (intern_grows hx) (imm_grows hf)) g3) g4,
    fun p hpm => ?_⟩
  unfold certcheck_word.Lits.push at hp
  obtain ⟨v, hv, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain rfl := Result.ok_injective hp
  dsimp only at hpm
  rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hpm
  rcases List.mem_append.mp hpm with hpm | hpm
  · exact .inl hpm
  · simp only [List.mem_singleton] at hpm
    subst hpm
    refine .inr fun T _ hT ho => ?_
    obtain ⟨hn, p3, o3⟩ := intern_node hl hT ho
    refine allR_node (w_node hn) rfl ?_
    intro k hk
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, kidsW, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact lt T trivial p3 o3
    · exact (lf.mono g3) T trivial p3 o3

theorem start_facts_later {ar ar' : Arena} {facts : Slice (U32 × BeamcCore.Opt.witness.ValFact)}
    {lits lits' : certcheck_word.Lits}
    (h0 : ∀ p ∈ lits.v.val, Later (fun _ => True) (AllR pRead) ar p.1)
    (h : certcheck_mach.path_check.start_facts ar facts lits = ok (ar', lits')) :
    Grows ar ar' ∧ ∀ p ∈ lits'.v.val, Later (fun _ => True) (AllR pRead) ar' p.1 := by
  unfold certcheck_mach.path_check.start_facts certcheck_mach.path_check.start_facts_loop at h
  refine loop_success _
    (fun (x : Arena × certcheck_word.Lits × Usize) => Grows ar x.1 ∧
      ∀ p ∈ x.2.1.v.val, Later (fun _ => True) (AllR pRead) x.1 p.1)
    (fun (y : Arena × certcheck_word.Lits) => Grows ar y.1 ∧
      ∀ p ∈ y.2.v.val, Later (fun _ => True) (AllR pRead) y.1 p.1) ?_ ?_ _ _ ⟨grows_refl _, h0⟩ h
  · rintro ⟨ar1, l1, j⟩ x' ⟨g0, inv⟩ step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i1, vf⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, l2⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      cases b with
      | true =>
        simp only [ite_true] at hb
        obtain ⟨g, hl⟩ := fix_lit_later hb
        exact ⟨grows_trans' g0 g, fun p hp => (hl p hp).elim (fun hp => (inv p hp).mono g) id⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hb)
        exact ⟨g0, inv⟩
    · simp at step
  · rintro ⟨ar1, l1, j⟩ y inv step
    unfold certcheck_mach.path_check.start_facts_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨i1, vf⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, l2⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact inv

/-! ## The preamble -/

theorem allR_stable {T : Arena} {x : U32} (h : AllR pStable T x) :
    Stable (wArena T) 0 (fun _ => false) x.val := by
  intro y hy
  obtain ⟨w, hw, hp⟩ := h y hy
  simp only [pStable, Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨w, hw, .inl hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

theorem allR_readFree {T : Arena} {x : U32} (h : AllR pRead T x) : ReadFree (wArena T) x.val := by
  intro y hy
  obtain ⟨w, hw, hp⟩ := h y hy
  simp only [pRead, Bool.and_eq_true, Bool.not_eq_true'] at hp
  exact ⟨w, hw, hp.1, hp.2⟩

/-- A word leaf of the start state is a `StartNode`. -/
theorem startNode_of_leaf {T : Arena} {x : Nat} (no : T.overflow = false)
    (h : LeafAt WordLeaf T x) : StartNode (wArena T) x := by
  rcases h with h | ⟨n, hn, hl⟩
  · rw [no] at h; cases h
  have hw : (wArena T)[x]? = some (ofExtractedLeaf n) :=
    BeamcProofs.CertCheck.PathValBridge.w_of hn
  have closedLeaf : pStable (ofExtractedLeaf n) = true → kidsW (ofExtractedLeaf n) = [] →
      StartNode (wArena T) x := fun hp hk => .inr fun y hy => by
    obtain rfl := BeamcProofs.CertCheck.StartLift.reaches_self hw (.inr hk) hy
    simp only [pStable, Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨_, hw, .inl hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩
  cases n with
  | Val k => exact .inl ⟨_, hw, .inl rfl⟩
  | Fresh k => exact .inl ⟨_, hw, .inr (.inl ⟨k, rfl⟩)⟩
  | Csr k => exact .inl ⟨_, hw, .inr (.inr ⟨k, rfl⟩)⟩
  | Imm c => exact closedLeaf rfl rfl
  | Literal k => exact closedLeaf rfl rfl
  | _ => exact hl.elim

/-- **`START-NODES`, the node part**: the preamble's state and literals have `StartShape` in every
later arena without overflow (the walk starts in the arena `paired_results` grew). -/
theorem startShape_of_startRun {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : Arena} {work work1 : U64} {ar : Arena} {st : MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) {T : Arena} (g : Grows ar T)
    (no : T.overflow = false) : StartShape T st lits := by
  obtain ⟨hkc, hic, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf,
    hnew, -, -, ⟨alive0, arA, -, _, -, hloop⟩, hheap, hv11, hst, hl0, -, -, -, -, hfacts⟩ := h
  unfold certcheck_mach.MState.new at hnew
  obtain rfl := Result.ok_injective hnew
  obtain ⟨-, frm, nm⟩ := path_loop0_named (by
    refine ⟨by simp [Sorted, alloc.vec.Vec.new], fun r x hx => ?_, fun t ht => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, -⟩ := hx; simp [alloc.vec.Vec.new] at he
    · simp [alloc.vec.Vec.new] at ht
    · simp [alloc.vec.Vec.new] at he) hloop
  dsimp only at frm nm
  -- the heap register's read
  have heap : Named ar3 st2 ∧ ∃ rg, st2 = { st1 with
      mem_facts := alloc.vec.Vec.len st1.mem, regs := rg } := by
    split at hheap
    · obtain ⟨⟨x, a, s⟩, hg, hheap⟩ := (bind_eq_ok _ _ _).mp hheap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      obtain ⟨srt, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem })
        nm.1 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨hf, -, frm2, holds⟩
      · exact ⟨nm, _, rfl⟩
      · have gf := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
        have g2 : Grows ar2 a := ⟨gf.1, gf.2.1⟩
        refine ⟨⟨srt, fun r y hy => ?_, fun t ht => ?_, fun e he => ?_⟩, _, frm2⟩
        · rcases (holds r y).mp hy with ⟨-, rfl⟩ | hy
          · cases ho : a.overflow
            · obtain ⟨hi, hn⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf ho
              exact .inr ⟨.Fresh a.fresh, by rw [hn, hi]; simp, trivial⟩
            · exact .inl ho
          · exact (nm.2.1 r y hy).mono g2
        · rw [frm2] at ht; exact (nm.2.2.1 t ht).mono g2
        · rw [frm2] at he
          exact ⟨(nm.2.2.2 e he).1.mono g2, (nm.2.2.2 e he).2.mono g2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      exact ⟨nm, _, rfl⟩
  obtain ⟨nm2, rg, e2⟩ := heap
  unfold certcheck_word.Lits.new at hl0
  obtain rfl := Result.ok_injective hl0
  obtain ⟨gF, ll⟩ := start_facts_later (by simp [alloc.vec.Vec.new]) hfacts
  have gT := grows_trans' gF g
  have nmT := nm2.mono gT
  have noA : ar.overflow = false := by
    cases ho : ar.overflow
    · rfl
    · rw [g.2 ho] at no; cases no
  have hclone : v11.val = st2.regs.val :=
    BeamcProofs.CertCheck.ApplyGcSpec.clone_val hv11
  subst hst
  have fl : st2.flags = ssa_sym.sym.NONE ∧ st2.epoch = 0#u32 ∧ st2.room = 0#i64 ∧
      st2.tags.val = [] ∧ st2.mem_facts = alloc.vec.Vec.len st2.mem ∧
      st2.ctx_slots.val = [] := by
    rw [e2]; dsimp only
    rw [frm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fl
  refine ⟨f1, by show st2.epoch.val = 0; rw [f2]; rfl, ?_, ?_, f6, fun x hx => ?_,
    fun p hp => allR_readFree (ll p hp T trivial g.1 noA)⟩
  · show st2.mem_facts.val = st2.mem.val.length
    rw [f5]; simp [alloc.vec.Vec.len]
  · show ¬ st2.room > 0#i64
    rw [f3]; decide
  · rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, -⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hf, -⟩
    · exact startNode_of_leaf no (nmT.2.1 _ _ ⟨e, he, rfl, rfl⟩)
    · exact .inr (allR_stable ((nmT.2.2.2 e he).1 T trivial (List.prefix_refl _) no))
    · exact startNode_of_leaf no (nmT.2.2.2 e he).2
    · change e ∈ st2.tags.val at he
      rw [f4] at he; cases he
    · change e ∈ v11.val at he
      rw [hclone] at he
      exact startNode_of_leaf no (nmT.2.1 _ _ ⟨e, he, rfl, rfl⟩)
    · exact startNode_of_leaf no (nmT.2.2.1 t ht)
    · exact absurd f1 hf

end BeamcProofs.CertCheck.StartNodes
