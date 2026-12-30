import BeamcProofs.RouteB.Checker.WexpandLoop
import BeamcProofs.CertCheck.PathValBridge
import BeamcProofs.SsaSym.Extracted
import BeamcProofs.RouteB.Checker.WordRule
import BeamcProofs.Sim.ReprRules.Small

/-! # `wexpand`'s rows (rule 9, B3)

The per-row content of `wexpand_sound`: over one path valuation `ρ` of the final arena `T`
(`PathVal (wArena T) E ρ`) and the value layer (`denote` on `absArena T`), the word `ρ r` of a
row's result represents the value of the expanded node, in the lane of that value's shape
(`Good`). `WexpandLoop.wexpand_sound_of` lifts this to the whole walk.
-/

namespace BeamcProofs.RouteB.Cut.Wexpand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf decodeLeaf PathVal)
open BeamcProofs.Ssa (bind_eq_ok)

/-- **`alive_leaf` returns a leaf only if it is alive.** -/
theorem alive_leaf_mem {alive : Slice U32} {n r : U32}
    (h : certcheck_word.alive_leaf alive n = ok r) (hr : r ≠ ssa_sym.sym.NONE) : n ∈ alive.val := by
  unfold certcheck_word.alive_leaf at h
  obtain ⟨found, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  case isFalse => ok_inj h; exact absurd h.symm hr
  rename_i ft
  unfold certcheck_word.alive_leaf_loop at hf
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → n ∈ alive.val) (fun (r : Bool) => r = true → n ∈ alive.val)
    ?_ ?_ _ _ (by intro e; cases e) hf ft
  · rintro ⟨found, i⟩ ⟨found', i'⟩ inv hb
    unfold certcheck_word.alive_leaf_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · ok_inj hb
      · obtain ⟨y, hy, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
        obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
        obtain ⟨rfl, rfl⟩ := hb
        intro ht
        have he := of_decide_eq_true ht
        rw [← he]; exact List.getElem_mem hlt
    · ok_inj hb
  · rintro ⟨found, i⟩ r inv hb
    unfold certcheck_word.alive_leaf_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · ok_inj hb; subst hb; exact inv
      · obtain ⟨y, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        ok_inj hb
    · ok_inj hb; subst hb; exact inv

section Rows

variable (T : Arena) (E : WEnv) (V : BeamcProofs.SsaSym.Env) (ρ : Nat → BitVec 64) (L : Nat → Prop)

/-- The per-entry invariant of the walk: the result's word represents the expanded node's value
(once the arena has grown into `T`), if the node's `Val` leaves satisfy `L`: `E.live` for `wexpand`'s own
soundness; nothing at all for a walk whose memo starts at a seed, whose nodes' leaves nobody read. -/
def Good (ar : Arena) (x r : U32) : Prop :=
  Grows ar T → BeamcProofs.RouteB.Cut.Word.LiveBy L T x → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V x.val = some v →
    LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (ρ r.val) v

variable {T E V ρ L}

theorem good_mono {ar ar' : Arena} {x r : U32} (h : Grows ar ar') (g : Good T E V ρ L ar x r) :
    Good T E V ρ L ar' x r :=
  fun h' => g (h.trans h')

theorem prefix_get {α} {l l' : List α} (p : l <+: l') {i : Nat} {x : α} (h : l[i]? = some x) :
    l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := p
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem wArena_get (ar : Arena) (i : Nat) :
    (wArena ar)[i]? = (ar.nodes.val[i]?).map ofExtractedLeaf := by
  simp [wArena]

/-- A value node of the extracted arena is the same node in the word arena. -/
theorem ofExtractedLeaf_val (k : U32) : ofExtractedLeaf (.Val k) = .Val k := rfl

/-- **The `Val` row**: the node is its own word, a value node, so `PathVal.value` and `ValSem`
give the representation. -/
theorem row_val {f : BeamcCore.Opt.ssa.SsaFunction} (hp : PathVal (wArena T) E ρ)
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f V T E)
    {ar : Arena} {top : U32} {k : U32} (hn : ar.nodes.val[top.val]? = some (.Val k))
    (vl : T.nodes.val[top.val]? = some (.Val k) → L top.val → E.live top.val) :
    Good T E V ρ L ar top top := by
  intro hg hl v hv
  have hT : T.nodes.val[top.val]? = some (.Val k) := prefix_get hg.1 hn
  have hw : (wArena T)[top.val]? = some (.Val k) := by rw [wArena_get, hT]; rfl
  obtain ⟨t, v', hvn, hr⟩ := hp.value top.val (vl hT (hl _ .refl k hT)) (by rw [hw]; rfl)
  obtain ⟨ht, -, hden⟩ := vs.sem _ _ _ hvn
  have hden := (hden (by rintro ⟨o, a, b, e⟩; rw [hT] at e; cases e)).resolve_right fun ⟨_, _, h⟩ => by
    rcases h with ⟨u, eu, hnone⟩ | ⟨_, ef, _⟩
    · rw [hT] at eu; cases eu
      rw [BeamcProofs.SsaSym.denote.eq_def] at hv
      have : (BeamcProofs.SsaSym.Ext.absArena T)[top.val]? = some (.val k.val) := by
        simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hT, Option.map_some]; rfl
      rw [this] at hv; dsimp only at hv; rw [hnone] at hv; cases hv
    · rw [hT] at ef; cases ef
  rw [hv] at hden
  cases hden
  rw [← ht]; exact hr

/-! ### `I64` arithmetic rows (`ADD_I64`, `SUB_I64`, wrapping and checked) -/

set_option maxHeartbeats 800000 in
theorem ev_add3 {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 3 va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (x + y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, ?_⟩
  first | exact h.symm | (split_ifs at h <;> simp_all)

set_option maxHeartbeats 800000 in
theorem ev_sub4 {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 4 va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (x - y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, ?_⟩
  first | exact h.symm | (split_ifs at h <;> simp_all)

set_option maxHeartbeats 800000 in
theorem ev_add19 {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 19 va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (x + y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, ?_⟩
  first | exact h.symm | (split_ifs at h <;> simp_all)

set_option maxHeartbeats 800000 in
theorem ev_sub20 {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 20 va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (x - y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, ?_⟩
  first | exact h.symm | (split_ifs at h <;> simp_all)

theorem evalOp_i64arith {names : List String} {o : Nat} {neg : Bool}
    (ho : (o = 3 ∧ neg = false) ∨ (o = 19 ∧ neg = false) ∨ (o = 4 ∧ neg = true) ∨ (o = 20 ∧ neg = true))
    {va vb v : FullVal} (h : BeamcProofs.SsaSym.evalOpX names o va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (if neg then x - y else x + y) := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ev_add3 h
  · exact ev_add19 h
  · exact ev_sub4 h
  · exact ev_sub20 h

theorem i64_word {wa wb : BitVec 64} (neg : Bool) :
    (if neg then Int64.ofInt wa.toInt - Int64.ofInt wb.toInt else Int64.ofInt wa.toInt + Int64.ofInt wb.toInt) =
    Int64.ofInt (wa + BeamcProofs.CertCheck.AddSound.sgn neg wb).toInt := by
  apply Int64.toBitVec.inj
  cases neg
  · simp only [BeamcProofs.CertCheck.AddSound.sgn, Bool.false_eq_true, ite_false,
      Int64.toBitVec_add, Int64.toBitVec_ofInt, BitVec.ofInt_toInt]
  · simp only [BeamcProofs.CertCheck.AddSound.sgn, ite_true, Int64.toBitVec_sub,
      Int64.toBitVec_ofInt, BitVec.ofInt_toInt, BitVec.sub_eq_add_neg]

/-- The node at `top` in the final arena. -/
theorem node_in_T {ar : Arena} {top : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : ar.nodes.val[top.val]? = some n) (hg : Grows ar T) : T.nodes.val[top.val]? = some n :=
  prefix_get hg.1 hn

theorem absArena_op' {i : Nat} {o : U16} {a b : U32}
    (hn : T.nodes.val[i]? = some (.Op o a b)) (h14 : o.val ≠ 14) :
    (BeamcProofs.SsaSym.Ext.absArena T)[i]? = some (.op o.val a.val b.val) := by
  rw [BeamcProofs.SsaSym.Ext.absArena_get, hn]
  simp [BeamcProofs.SsaSym.Ext.absNode, h14]

/-- **The `I64` add / sub rows**: `Arena::add` of the operand words is the wrapping sum, which
is the checked or wrapping `I64` result whenever the value layer gives one. -/
theorem row_i64arith (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false)
    {ar ar' : Arena} {top a0 b0 a b r : U32} {o : U16} {neg : Bool}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0))
    (ho : (o.val = 3 ∧ neg = false) ∨ (o.val = 19 ∧ neg = false) ∨ (o.val = 4 ∧ neg = true) ∨
      (o.val = 20 ∧ neg = true))
    (ga : Good T E V ρ L ar a0 a) (gb : Good T E V ρ L ar b0 b)
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) :
    Good T E V ρ L ar' top r := by
  obtain ⟨pre, ovs, sound⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) h
  intro hg hl v hv
  have g0 : Grows ar T := Grows.trans ⟨pre, ovs⟩ hg
  have hT := node_in_T hn g0
  have lab := BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT
  have h14 : o.val ≠ 14 := by omega
  obtain ⟨va, hva, hcase⟩ := BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hT h14) hv
  rcases hcase with ⟨-, he⟩ | ⟨-, vb, hvb, he⟩
  · exfalso
    rcases ho with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at he <;>
    · have z : ∀ k ∈ [3, 4, 19, 20], BeamcProofs.SsaSym.evalOpX V.names k va none = none := by
        intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> cases va <;> rfl
      rw [z _ (by simp)] at he; cases he
  · obtain ⟨x, y, rfl, rfl, rfl⟩ := evalOp_i64arith ho he
    have ra := ga g0 lab.1 _ hva
    have rb := gb g0 lab.2 _ hvb
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr, FullVal.i64.injEq] at ra rb
    have hr := sound T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) hg.1
      (by cases e : ar'.overflow
          · rfl
          · have := hg.2 e; rw [hovT] at this; cases this)
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr]
    rw [hr, ra, rb, i64_word]

set_option maxHeartbeats 800000 in
theorem ev_mul12 {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 12 va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (x * y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, ?_⟩
  first | exact h.symm | (split_ifs at h <;> simp_all)

set_option maxHeartbeats 800000 in
theorem ev_mul21 {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 21 va (some vb) = some v) :
    ∃ x y : Int64, va = .i64 x ∧ vb = .i64 y ∧ v = .i64 (x * y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [va, vb])) rfl] at h
  cases va <;> cases vb <;>
    simp [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      I64Op.eval] at h
  rename_i x y
  refine ⟨x, y, rfl, rfl, ?_⟩
  first | exact h.symm | (split_ifs at h <;> simp_all)

theorem i64_mul_word (wa wb : BitVec 64) :
    Int64.ofInt wa.toInt * Int64.ofInt wb.toInt = Int64.ofInt (wa * wb).toInt := by
  apply Int64.toBitVec.inj
  simp only [Int64.toBitVec_mul, Int64.toBitVec_ofInt, BitVec.ofInt_toInt]

/-- **The `I64` mul rows** (`OP_MUL_I64`, `OP_MUL_I64_WRAP`): `Arena::alu Mul` of the operand
words is the wrapping product, which is the checked or wrapping `I64` result whenever the value
layer gives one. -/
theorem row_i64mul (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false)
    {ar ar' : Arena} {top a0 b0 a b r : U32} {o : U16}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0))
    (ho : o.val = 12 ∨ o.val = 21)
    (ga : Good T E V ρ L ar a0 a) (gb : Good T E V ρ L ar b0 b)
    (h : ssa_sym.sym.Arena.alu ar .Mul a b = ok (r, ar')) :
    Good T E V ρ L ar' top r := by
  obtain ⟨gr, sound⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) h
  intro hg hl v hv
  have g0 : Grows ar T := Grows.trans gr hg
  have hT := node_in_T hn g0
  have lab := BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT
  have h14 : o.val ≠ 14 := by omega
  obtain ⟨va, hva, hcase⟩ := BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hT h14) hv
  rcases hcase with ⟨-, he⟩ | ⟨-, vb, hvb, he⟩
  · exfalso
    have z : ∀ k ∈ [12, 21], BeamcProofs.SsaSym.evalOpX V.names k va none = none := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> cases va <;> rfl
    rcases ho with e | e <;> (rw [e, z _ (by simp)] at he; cases he)
  · obtain ⟨x, y, rfl, rfl, rfl⟩ :=
      ho.elim (fun e => ev_mul12 (e ▸ he)) (fun e => ev_mul21 (e ▸ he))
    have ra := ga g0 lab.1 _ hva
    have rb := gb g0 lab.2 _ hvb
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr, FullVal.i64.injEq] at ra rb
    have hr := sound T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) hg.1
      (by cases e : ar'.overflow
          · rfl
          · have := hg.2 e; rw [hovT] at this; cases this)
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr]
    rw [hr, ra, rb, i64_mul_word]
    rfl

/-! ### The `I64` compare rows (`EQ_I64`, `LT_I64`) -/

theorem boolWord_lane (b : Bool) :
    LaneRepr E.view (BeamcProofs.SsaSym.valLane (.bool b)) (boolWord b) (.bool b) := by
  cases b <;> simp [BeamcProofs.SsaSym.valLane, LaneRepr, boolWord]

theorem not_overflow_of_grows {ar : Arena} (hg : Grows ar T) (hovT : T.overflow = false) :
    ar.overflow = false := by
  cases e : ar.overflow
  · rfl
  · have := hg.2 e; rw [hovT] at this; cases this

/-- **The `I64` compare rows**: the interned `SetCC` of the operand words is the compare. -/
theorem row_i64cmp (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {top a0 b0 a b r : U32} {o : U16} {i : U8} {c : beamc_core.mach.Cond}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0))
    (hoc : (o.val = 5 ∧ c = .Eq ∧ i.val = 0) ∨ (o.val = 6 ∧ c = .Lt ∧ i.val = 2))
    (ga : Good T E V ρ L ar a0 a) (gb : Good T E V ρ L ar b0 b)
    (h : ssa_sym.sym.Arena.intern ar (.SetCC i a b) = ok (r, ar')) :
    Good T E V ρ L ar' top r := by
  obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  intro hg hl v hv
  have g0 : Grows ar T := Grows.trans ⟨pre, ovs⟩ hg
  have hT := node_in_T hn g0
  have h14 : o.val ≠ 14 := by omega
  have hr : ar'.nodes.val[r.val]? = some (.SetCC i a b) := by
    rcases gr with g | g
    · rw [not_overflow_of_grows hg hovT] at g; cases g
    · exact g
  have hrT : (wArena T)[r.val]? = some (.SetCC i a b) := by
    rw [wArena_get, node_in_T hr hg]; rfl
  obtain ⟨va, hva, hcase⟩ := BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hT h14) hv
  rcases hcase with ⟨-, he⟩ | ⟨-, vb, hvb, he⟩
  · exfalso
    rcases hoc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at he <;>
    · have z : ∀ k ∈ [5, 6], BeamcProofs.SsaSym.evalOpX V.names k va none = none := by
        intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> cases va <;> rfl
      rw [z _ (by simp)] at he; cases he
  · have hsem : ∃ x y, va = .i64 x ∧ vb = .i64 y ∧ ∀ wx wy res, x = Int64.ofInt wx.toInt →
        y = Int64.ofInt wy.toInt → cmpCond c wx wy = some res → v = .bool res := by
      rcases hoc with ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ <;> rw [e] at he
      · exact BeamcProofs.RouteB.Cut.Word.evalOp_eqI64 V.names va vb v he
      · exact BeamcProofs.RouteB.Cut.Word.evalOp_ltI64 V.names va vb v he
    obtain ⟨x, y, rfl, rfl, hs⟩ := hsem
    obtain ⟨la, lb⟩ := BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT
    have ra := ga g0 la _ hva
    have rb := gb g0 lb _ hvb
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr, FullVal.i64.injEq] at ra rb
    have hci : condOfCode i.val = some c := by
      rcases hoc with ⟨-, rfl, e⟩ | ⟨-, rfl, e⟩ <;> rw [e] <;> rfl
    obtain ⟨res, hres⟩ : ∃ res, cmpCond c (ρ a.val) (ρ b.val) = some res := by
      rcases hoc with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> exact ⟨_, rfl⟩
    have hw := hp.setCC _ _ _ _ _ _ hrT hci hres
    have hvv := hs _ _ res ra rb hres
    subst hvv
    rw [hw]; exact boolWord_lane res

/-! ### Constant rows (`Arena::imm` of the constant's word) -/

/-- An `imm` row: the result's word is the constant, so the row is `Good` when the constant
represents the node's value. -/
theorem row_imm (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {top r : U32} {k : U64}
    (hval : Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 k.val) v)
    (h : ssa_sym.sym.Arena.imm ar k = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  unfold ssa_sym.sym.Arena.imm at h
  obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
  refine ⟨⟨pre, ovs⟩, fun hg _ v hv => ?_⟩
  have hr : ar'.nodes.val[r.val]? = some (.Imm k) := by
    rcases gr with g | g
    · rw [not_overflow_of_grows hg hovT] at g; cases g
    · exact g
  have hrT : (wArena T)[r.val]? = some (.Imm k) := by
    rw [wArena_get, node_in_T hr hg]; rfl
  rw [hp.imm _ _ hrT]
  exact hval (Grows.trans ⟨pre, ovs⟩ hg) v hv

/-- The value layer at a node whose abstraction is `n`. -/
theorem denote_at {ar : Arena} {top : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : ar.nodes.val[top.val]? = some n) (hg : Grows ar T) :
    (BeamcProofs.SsaSym.Ext.absArena T)[top.val]? = some (BeamcProofs.SsaSym.Ext.absNode n) := by
  rw [BeamcProofs.SsaSym.Ext.absArena_get, node_in_T hn hg]; rfl

theorem ofNat_val_u64 (k : U64) : BitVec.ofNat 64 k.val = k.bv := by
  show BitVec.ofNat 64 k.bv.toNat = k.bv
  simp

/-- `I64C c`: the word is `c`'s bits. -/
theorem val_i64C {ar : Arena} {top : U32} {c : I64} {k : U64} (hk : k = IScalar.hcast .U64 c)
    (hn : ar.nodes.val[top.val]? = some (.I64C c)) :
    Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 k.val) v := by
  intro hg v hv
  rw [BeamcProofs.SsaSym.denote.eq_def, denote_at hn hg] at hv
  simp only [BeamcProofs.SsaSym.Ext.absNode, Option.some.injEq] at hv
  subst hv
  have hb : k.bv = c.bv := by
    subst hk; exact (IScalar.hcast_bv_eq .U64 c).trans (by simp)
  simp only [BeamcProofs.SsaSym.valLane, LaneRepr, ofNat_val_u64, hb]
  rfl

/-- `BoolC b`: the word is `0` / `1`. -/
theorem val_boolC {ar : Arena} {top : U32} {b : Bool} {k : U64} (hk : k = if b then 1#u64 else 0#u64)
    (hn : ar.nodes.val[top.val]? = some (.BoolC b)) :
    Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 k.val) v := by
  intro hg v hv
  rw [BeamcProofs.SsaSym.denote.eq_def, denote_at hn hg] at hv
  simp only [BeamcProofs.SsaSym.Ext.absNode, Option.some.injEq] at hv
  subst hv hk
  cases b <;> simp [BeamcProofs.SsaSym.valLane, LaneRepr]

/-- `F64C b`: the word is the bits. -/
theorem val_f64C {ar : Arena} {top : U32} {b : U64}
    (hn : ar.nodes.val[top.val]? = some (.F64C b)) :
    Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 b.val) v := by
  intro hg v hv
  rw [BeamcProofs.SsaSym.denote.eq_def, denote_at hn hg] at hv
  simp only [BeamcProofs.SsaSym.Ext.absNode, Option.some.injEq] at hv
  subst hv
  simp [BeamcProofs.SsaSym.valLane, LaneRepr, wordU]

/-- A word shifted left by `s`, or-ed with a constant below `2 ^ s`, is the sum. -/
theorem shl_or_add (x : BitVec 64) {s k : Nat} (hk : k < 2 ^ s) :
    (x <<< s ||| BitVec.ofNat 64 k) = x <<< s + BitVec.ofNat 64 k := by
  have hz : x <<< s &&& BitVec.ofNat 64 k = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    by_cases hs : i < s
    · simp [hs]
    · have : Nat.testBit k i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hs)))
      simp [this]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hz).symm

/-- `NilC`: the word is `TERM_NIL`. -/
theorem val_nilC {ar : Arena} {top : U32}
    (hn : ar.nodes.val[top.val]? = some .NilC) :
    Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 abi.TERM_NIL.val) v := by
  intro hg v hv
  rw [BeamcProofs.SsaSym.denote.eq_def, denote_at hn hg] at hv
  simp only [BeamcProofs.SsaSym.Ext.absNode, Option.some.injEq] at hv
  subst hv
  have e : abi.TERM_NIL.val = termNil.toNat := by unfold abi.TERM_NIL; rfl
  simp only [BeamcProofs.SsaSym.valLane, LaneRepr, e]
  exact fullRepr_nil

/-- `AtomC a`: the word is `(a << 6) | TAG_ATOM`. -/
theorem val_atomC {ar : Arena} {top : U32} {a : U32} {i1 : U64}
    (hn : ar.nodes.val[top.val]? = some (.AtomC a))
    (hi1 : (UScalar.cast .U64 a) <<< 6#i32 = ok i1) :
    Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 (i1 ||| abi.TAG_ATOM).val) v := by
  intro hg v hv
  rw [BeamcProofs.SsaSym.denote.eq_def, denote_at hn hg] at hv
  simp only [BeamcProofs.SsaSym.Ext.absNode, Option.some.injEq] at hv
  subst hv
  have hs := UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U64 a) 6#i32 (UScalar.size .U64) (by decide) (by decide) rfl
  rw [hi1, WP.spec_ok] at hs
  have ha : a.val < 2 ^ 32 := a.hBounds
  have hc : (UScalar.cast .U64 a).val = a.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 a (by
      have e64 : UScalarTy.U64.numBits = 64 := rfl
      rw [e64]; omega)
  have hv1 : i1.val = a.val * 64 := by
    have e := congrArg BitVec.toNat hs.2
    have e64 : UScalarTy.U64.numBits = 64 := rfl
    have h6 : (6#i32).toNat = 6 := rfl
    simp only [BitVec.toNat_shiftLeft, UScalar.bv_toNat, e64, h6] at e
    rw [hc, Nat.shiftLeft_eq] at e
    rw [e]; exact Nat.mod_eq_of_lt (by omega)
  have e : (i1 ||| abi.TAG_ATOM).val = (encodeAtom a.val).toNat := by
    unfold abi.TAG_ATOM
    rw [UScalar.val_or, hv1]
    have : a.val * 64 ||| 11 = a.val * 64 + 11 := by
      have := congrArg BitVec.toNat (shl_or_add (BitVec.ofNat 64 a.val) (s := 6) (k := 11) (by decide))
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    simp [encodeAtom, this]; omega
  simp only [BeamcProofs.SsaSym.valLane, LaneRepr, e]
  exact fullRepr_atom ha

/-- `Int c` (a fixnum): the word is `(c << 4) | 15`, its small. -/
theorem val_int {ar : Arena} {top : U32} {c i i1 : I64} {i3 : U64}
    (hn : ar.nodes.val[top.val]? = some (.Int c))
    (hi : (1#i64 <<< 59#i32 : Result I64) = ok i) (hi1 : (-. i : Result I64) = ok i1)
    (hlo : c ≥ i1) (hhi : c < i)
    (hi3 : (IScalar.hcast .U64 c) <<< 4#i32 = ok i3) :
    Grows ar T → ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V top.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (BitVec.ofNat 64 (i3 ||| 15#u64).val) v := by
  intro hg v hv
  rw [BeamcProofs.SsaSym.denote.eq_def, denote_at hn hg] at hv
  simp only [BeamcProofs.SsaSym.Ext.absNode, Option.some.injEq] at hv
  subst hv
  have hs := IScalar.ShiftLeft_IScalar_spec 1#i64 59#i32 (by decide) (by decide)
  rw [hi, WP.spec_ok] at hs
  have hiv : i.val = 2 ^ 59 := by rw [hs.1]; rfl
  have hneg := HNeg.hNeg.step i (by
    intro e; rw [e] at hiv
    first | scalar_tac | (simp [IScalar.min] at hiv) | (have := hiv; norm_num [IScalar.min, IScalar.val] at this))
  rw [hi1, WP.spec_ok] at hneg
  have hi1v : i1.val = -(2 ^ 59) := by rw [hneg, hiv]
  have hcl : -(2 ^ 59) ≤ c.val := by have := hlo; simp only [ge_iff_le, IScalar.le_equiv] at this; omega
  have hch : c.val < 2 ^ 59 := by have := hhi; simp only [IScalar.lt_equiv] at this; omega
  have fx : IsFixnum c.val := by unfold IsFixnum fixMin fixMax; omega
  have hs3 := UScalar.ShiftLeft_IScalar_spec (IScalar.hcast .U64 c) 4#i32 (UScalar.size .U64) (by decide) (by decide) rfl
  rw [hi3, WP.spec_ok] at hs3
  have hb : (IScalar.hcast .U64 c).bv = c.bv := (IScalar.hcast_bv_eq .U64 c).trans (by simp)
  have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
  have e64 : UScalarTy.U64.numBits = 64 := rfl
  have hcv : ((IScalar.hcast .U64 c).val : Int) = c.val % 2 ^ 64 := by
    rw [IScalar.hcast_val_eq, e64]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h4 : (4#i32).toNat = 4 := rfl
  have hi3v : i3.val = (IScalar.hcast .U64 c).val * 16 % 2 ^ 64 := by
    rw [hs3.1, hsz, h4, Nat.shiftLeft_eq]
  have hor : (i3 ||| 15#u64).val = i3.val + 15 := by
    rw [UScalar.val_or]
    have e15 : (15#u64).val = 15 := rfl
    rw [e15]
    obtain ⟨q, hq⟩ : ∃ q, i3.val = q <<< 4 := ⟨i3.val / 16, by rw [Nat.shiftLeft_eq]; omega⟩
    rw [hq, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 15 < 2 ^ 4)]
  have hw : BitVec.ofNat 64 (i3 ||| 15#u64).val = BitVec.ofNat 64 (encodeSmall c.val).toNat := by
    apply BitVec.eq_of_toNat_eq
    have hs' := BeamcProofs.Sim.ReprRules.toNat_smallWord c.val
    unfold BeamcProofs.Sim.ReprRules.smallWord at hs'
    apply Int.ofNat_inj.mp
    rw [hs', BitVec.toNat_ofNat]
    push_cast
    omega
  simp only [BeamcProofs.SsaSym.valLane, LaneRepr, hw]
  exact fullRepr_small fx

/-! ### `is_small` -/

/-- An `Eq` / `Ne` literal saying its operands are equal, true on the run, makes them equal. -/
theorem eq_of_lit {n p q : U32} {c : U8} {pol : Bool}
    (hp : PathVal (wArena T) E ρ) (hn : (wArena T)[n.val]? = some (.SetCC c p q))
    (hl : BeamcProofs.RouteB.Cut.Word.LitTrue ρ n.val pol)
    (hc : (c.val = 0 ∧ pol = true) ∨ (c.val = 1 ∧ pol = false)) :
    ρ p.val = ρ q.val := by
  unfold BeamcProofs.RouteB.Cut.Word.LitTrue at hl
  rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · have hco : condOfCode c.val = some .Eq := by rw [hc]; rfl
    have hw := hp.setCC _ _ _ _ _ _ hn hco rfl
    simp only [u] at hw
    rw [hl] at hw
    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
    exact of_decide_eq_true this.symm
  · have hco : condOfCode c.val = some .Ne := by rw [hc]; rfl
    have hw := hp.setCC _ _ _ _ _ _ hn hco rfl
    simp only [u] at hw
    rw [hl] at hw
    have := BeamcProofs.RouteB.Cut.Word.boolWord_inj hw
    exact Decidable.of_not_not (of_decide_eq_false this.symm)

theorem word_node {ar : Arena} {i : U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ar.nodes.val[i.val]? = some n) (hg : Grows ar T) (hnl : decodeLeaf n = none) :
    (wArena T)[i.val]? = some (ofExtracted n) := by
  rw [wArena_get, node_in_T h hg]; simp [ofExtractedLeaf, hnl]

/-- The leaf of `is_small`'s literal scan: a true literal `((x & 15) == 15)` or
`(((x & y) & 15) == 15)` (either operand order). -/
theorem small_of_scan (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {n p q f t r s x tested : U32} {c : U8} {pol : Bool}
    (hn : ar.nodes.val[n.val]? = some (.SetCC c p q)) (hl : BeamcProofs.RouteB.Cut.Word.LitTrue ρ n.val pol)
    (hc : (c.val = 0 ∧ pol = true) ∨ (c.val = 1 ∧ pol = false))
    (hf : ρ f.val = 15#64) (hpq : (p = f ∧ t = q) ∨ (q = f ∧ t = p))
    (ht : ar.nodes.val[t.val]? = some (.And r s))
    (hrs : (s = f ∧ tested = r) ∨ (r = f ∧ tested = s))
    (hx : tested = x ∨ ∃ u w, ar.nodes.val[tested.val]? = some (.And u w) ∧ (u = x ∨ w = x))
    {X : Prop} (hln : X → BeamcProofs.RouteB.Cut.Word.LiveSub E T n) :
    ρ x.val &&& 15#64 = 15#64 ∧ (X → BeamcProofs.RouteB.Cut.Word.LiveSub E T x) := by
  refine ⟨?_, fun hX => ?_⟩
  swap
  · have L := hln hX
    have hnT := word_node hn hg rfl
    have Lt : BeamcProofs.RouteB.Cut.Word.LiveSub E T t := BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := t) L hnT rfl
      (by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (show _ ∈ [_, _]; simp))
    have Ltest : BeamcProofs.RouteB.Cut.Word.LiveSub E T tested := BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := tested) Lt (word_node ht hg rfl) rfl
      (by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (show _ ∈ [_, _]; simp))
    rcases hx with rfl | ⟨u, w, hu, huw⟩
    · exact Ltest
    · exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := x) Ltest (word_node hu hg rfl) rfl
        (by rcases huw with rfl | rfl <;> (show _ ∈ [_, _]; simp))
  have heq := eq_of_lit hp (word_node hn hg rfl) hl hc
  have hwt : ρ t.val = 15#64 := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← heq, hf]
    · rw [heq, hf]
  have hand := hp.band _ _ _ (word_node ht hg rfl)
  simp only [u] at hand
  have htest : ρ tested.val &&& 15#64 = 15#64 := by
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hand, hf] at hwt; exact hwt
    · rw [hand, hf, BitVec.and_comm] at hwt; exact hwt
  rcases hx with rfl | ⟨u, w, hu, huw⟩
  · exact htest
  · have hand2 := hp.band _ _ _ (word_node hu hg rfl)
    simp only [BeamcProofs.SsaSym.W.u] at hand2
    rw [hand2] at htest
    have := BeamcProofs.Sim.ReprRules.small_tag_and_and htest
    rcases huw with rfl | rfl
    · exact this.1
    · exact this.2

theorem cc_val {c : beamc_core.mach.Cond} {k : U8} (h : ssa_sym.sym.cond_code c = ok k) :
    k = (match c with
      | .Eq => 0#u8 | .Ne => 1#u8 | .Lt => 2#u8 | .Le => 3#u8 | .Gt => 4#u8 | .Ge => 5#u8
      | .Ult => 6#u8 | .Ule => 7#u8 | .Ugt => 8#u8 | .Uge => 9#u8 | .Ovf => 10#u8
      | .NoOvf => 11#u8 | .MulOvf => 12#u8 | .Unord => 13#u8 | .Ord => 14#u8) := by
  cases c <;> (simp only [ssa_sym.sym.cond_code] at h; ok_inj h; exact h.symm)

/-- The `holds_eq` test of `is_small`'s scan. -/
theorem holds_eq_true {c : U8} {pol : Bool} {he : Bool}
    (hhe : (if c = 0#u8 then (if pol = true then ok true else do
        let i3 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne
        if c = i3 then ok (decide ¬ pol = true) else ok false)
      else do
        let i3 ← ssa_sym.sym.cond_code beamc_core.mach.Cond.Ne
        if c = i3 then ok (decide ¬ pol = true) else ok false : Result Bool) = ok he)
    (het : he = true) : (c.val = 0 ∧ pol = true) ∨ (c.val = 1 ∧ pol = false) := by
  subst het
  by_cases h0 : c = 0#u8
  · rw [if_pos h0] at hhe
    by_cases hpol : pol = true
    · left; exact ⟨by rw [h0]; rfl, hpol⟩
    · rw [if_neg hpol] at hhe
      obtain ⟨i3, hi3, hhe⟩ := (bind_eq_ok _ _ _).mp hhe
      have e1 : i3 = 1#u8 := by simp only [ssa_sym.sym.cond_code] at hi3; ok_inj hi3; exact hi3.symm
      subst e1
      by_cases h1 : c = 1#u8
      · rw [h0] at h1; cases h1
      · rw [if_neg h1] at hhe; simp at hhe
  · rw [if_neg h0] at hhe
    obtain ⟨i3, hi3, hhe⟩ := (bind_eq_ok _ _ _).mp hhe
    have e1 : i3 = 1#u8 := by simp only [ssa_sym.sym.cond_code] at hi3; ok_inj hi3; exact hi3.symm
    subst e1
    by_cases h1 : c = 1#u8
    · rw [if_pos h1] at hhe; ok_inj hhe
      right; exact ⟨by rw [h1]; rfl, by simpa using hhe⟩
    · rw [if_neg h1] at hhe; simp at hhe

/-- After the `t` / `tested` resolution, a scan leaf that answers `true`. -/
theorem imm_of_some {ar : Arena} {x : U32} {c : U64}
    (h : ssa_sym.sym.Arena.imm_of ar x = ok (some c)) : ar.nodes.val[x.val]? = some (.Imm c) := by
  unfold ssa_sym.sym.Arena.imm_of at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hg := BeamcProofs.CertCheck.ArenaOk.get_ok hn
  cases n <;> simp at h
  subst h; exact hg

set_option hygiene false in
macro "scan_tail_tac" : tactic => `(tactic| (
    obtain ⟨n2, hn2, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
    have ht := BeamcProofs.CertCheck.ArenaOk.get_ok hn2
    cases n2 <;> try (dsimp only at hf1; simp only [Result.ok.injEq, Bool.false_eq_true, reduceCtorEq] at hf1)
    case And r s =>
      obtain ⟨tested, htd, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
      have hrs : (s = f ∧ tested = r) ∨ (r = f ∧ tested = s) ∨ tested = ssa_sym.sym.NONE := by
        split at htd
        · ok_inj htd; exact .inl ⟨‹_›, htd.symm⟩
        · split at htd
          · ok_inj htd; exact .inr (.inl ⟨‹_›, htd.symm⟩)
          · ok_inj htd; exact .inr (.inr htd.symm)
      split at hf1
      · rename_i htx
        rcases hrs with hrs | hrs | hrs
        · exact small_of_scan hp hg hgn hlit hc hf hpq ht (.inl hrs) (.inl htx) hln
        · exact small_of_scan hp hg hgn hlit hc hf hpq ht (.inr hrs) (.inl htx) hln
        · exact absurd (htx ▸ hrs) hx
      · split at hf1
        · rename_i htn
          have hrs' : (s = f ∧ tested = r) ∨ (r = f ∧ tested = s) := by
            rcases hrs with hrs | hrs | hrs
            · exact .inl hrs
            · exact .inr hrs
            · simp [hrs] at htn
          obtain ⟨n3, hn3, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          have hu := BeamcProofs.CertCheck.ArenaOk.get_ok hn3
          cases n3 <;> try (dsimp only at hf1; simp only [Result.ok.injEq, Bool.false_eq_true, reduceCtorEq] at hf1)
          case And uu ww =>
            change (if uu = x then ok true else if ww = x then ok true else ok false : Result Bool) = ok true at hf1
            have huw : uu = x ∨ ww = x := by
              by_cases hux : uu = x
              · exact .inl hux
              · by_cases hwx : ww = x
                · exact .inr hwx
                · rw [if_neg hux, if_neg hwx] at hf1
                  simp only [Result.ok.injEq, Bool.false_eq_true] at hf1
            exact small_of_scan hp hg hgn hlit hc hf hpq ht hrs' (.inr ⟨uu, ww, hu, huw⟩) hln
        · simp only [Result.ok.injEq, Bool.false_eq_true] at hf1))

/-- The scan of `is_small`: when it reports `true`, some true literal tests `x`'s tag. -/
theorem is_small_loop_sound (hp : PathVal (wArena T) E ρ) {ar : Arena} (hg : Grows ar T)
    {lits : certcheck_word.Lits} (hl : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    {x f : U32} (hf : ρ f.val = 15#64) (hx : x ≠ ssa_sym.sym.NONE) {r : Bool}
    (h : certcheck_word.is_small_loop ar lits x f false 0#usize = ok r) (hr : r = true) :
    ρ x.val &&& 15#64 = 15#64 ∧ (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T x) := by
  unfold certcheck_word.is_small_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true →
      ρ x.val &&& 15#64 = 15#64 ∧ (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T x))
    (fun r => r = true → ρ x.val &&& 15#64 = 15#64 ∧ (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T x))
    ?_ ?_ _ _ (by intro e; cases e) h hr
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_word.is_small_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp at step
      · rename_i hfd
        have hfd' : fd = false := by simpa using hfd
        subst hfd'
        obtain ⟨⟨n, pol⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨n1, hn1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨found1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        ok_inj step
        obtain ⟨rfl, -⟩ := step
        intro hfound
        obtain ⟨hlt, hnp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
        have hmem : (n, pol) ∈ lits.v.val := hnp ▸ List.getElem_mem hlt
        have hlit : BeamcProofs.RouteB.Cut.Word.LitTrue ρ n.val pol := hl _ hmem
        have hln : BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T n := fun hL => hL _ hmem
        have hgn := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
        cases n1 <;> try (dsimp only at hf1; simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound)
        case SetCC c p q =>
          dsimp only at hf1
          obtain ⟨k0, hk0, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          have e0 : k0 = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hk0; ok_inj hk0; exact hk0.symm
          subst e0
          obtain ⟨he, hhe, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          split at hf1
          · rename_i het
            have hc := holds_eq_true hhe het
            split at hf1
            · rename_i hpf
              obtain ⟨t, htt, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
              have hpq : (p = f ∧ t = q) ∨ (q = f ∧ t = p) := by
                split at htt
                · ok_inj htt; exact .inr ⟨‹_›, htt.symm⟩
                · ok_inj htt; exact .inl ⟨hpf, htt.symm⟩
              subst hfound
              scan_tail_tac
            · split at hf1
              · rename_i hqf
                obtain ⟨t, htt, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
                have hpq : (p = f ∧ t = q) ∨ (q = f ∧ t = p) := by
                  ok_inj htt; exact .inr ⟨hqf, htt.symm⟩
                subst hfound
                scan_tail_tac
              · simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound
          · simp only [Result.ok.injEq] at hf1; subst hf1; cases hfound
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_word.is_small_loop.body at step
    dsimp only at step
    split at step
    · split at step
      · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv
      · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv

/-- **`is_small` is sound**: it grows the arena; a `true` answer means `x`'s word has the small
tag, from an immediate constant or a true tag-test literal. -/
theorem is_small_sound (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {lits : certcheck_word.Lits} {x : U32} {b : Bool}
    (h : certcheck_word.is_small ar lits x = ok (b, ar')) :
    Grows ar ar' ∧ (b = true → Grows ar' T → x ≠ ssa_sym.sym.NONE →
      BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits →
      ρ x.val &&& 15#64 = 15#64 ∧ (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits → BeamcProofs.RouteB.Cut.Word.LiveSub E T x)) := by
  unfold certcheck_word.is_small at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨⟨f, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨found, hfound, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h
    obtain ⟨rfl, rfl⟩ := h
    unfold ssa_sym.sym.Arena.imm at hf
    obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hf
    refine ⟨⟨pre, ovs⟩, fun hb hg hx hl => ?_⟩
    have hfn : ar1.nodes.val[f.val]? = some (.Imm 15#u64) := by
      rcases gr with g | g
      · rw [not_overflow_of_grows hg hovT] at g; cases g
      · exact g
    have hfT : (wArena T)[f.val]? = some (.Imm 15#u64) := by rw [wArena_get, node_in_T hfn hg]; rfl
    have hf15 : ρ f.val = 15#64 := by rw [hp.imm _ _ hfT]; rfl
    exact is_small_loop_sound hp hg hl hf15 hx hfound hb
  | some c =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi' : i = c &&& 15#u64 := by simp only [lift] at hi; ok_inj hi; exact hi.symm
    subst hi'
    ok_inj h
    obtain ⟨hb, rfl⟩ := h
    refine ⟨Grows.refl _, fun hbt hg _ _ => ?_⟩
    have hn := imm_of_some ho
    have hT : (wArena T)[x.val]? = some (.Imm c) := by rw [wArena_get, node_in_T hn hg]; rfl
    refine ⟨?_, fun _ => BeamcProofs.RouteB.Cut.Word.LiveSub.leaf hT rfl rfl⟩
    rw [hp.imm _ _ hT, ofNat_val_u64]
    subst hb
    have e := of_decide_eq_true hbt
    have := congrArg UScalar.bv e
    simpa using this

/-! ### `Arena::shift` by four (the `UNBOX` / `BOX` rows) -/

theorem mod4 : (4#u8 % 64#u8 : Result U8) = ok 4#u8 := by rfl

/-- `Arena::shift` by `4` (`Sar` or `Shl`): the node's word is the shifted operand word. -/
theorem shift4_sound (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {a r : U32} {op : beamc_core.mach.ShiftOp} (hop : op = .Sar ∨ op = .Shl)
    (h : ssa_sym.sym.Arena.shift ar op a 4#u8 = ok (r, ar')) :
    Grows ar ar' ∧ (Grows ar' T → ρ r.val = shiftVal op (ρ a.val) 4) := by
  unfold ssa_sym.sym.Arena.shift at h
  rw [mod4] at h
  simp only [bind_ok, lift] at h
  have hn : (UScalar.cast .U32 4#u8) = 4#u32 := by rfl
  rw [hn] at h
  rw [if_neg (by decide)] at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hc8 : (UScalar.cast .U8 4#u32) = 4#u8 := by rfl
    simp only [lift, hc8, bind_ok] at h
    obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
    refine ⟨⟨pre, ovs⟩, fun hg => ?_⟩
    have hr : ar'.nodes.val[r.val]? = some (.Shift i1 a 4#u8) := by
      rcases gr with g | g
      · rw [not_overflow_of_grows hg hovT] at g; cases g
      · exact g
    have hrT : (wArena T)[r.val]? = some (.Shift i1 a 4#u8) := by rw [wArena_get, node_in_T hr hg]; rfl
    have hs : shiftOfCode i1.val = some op := by
      rcases hop with rfl | rfl <;> (simp only [ssa_sym.sym.shift_code] at hi1; ok_inj hi1; subst hi1; rfl)
    rw [hp.shift _ _ _ _ _ hrT hs]
    rfl
  | some x =>
    dsimp only at h
    have hx := imm_of_some ho
    obtain ⟨rr, hrr, h⟩ := (bind_eq_ok _ _ _).mp h
    unfold ssa_sym.sym.Arena.imm at h
    obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
    refine ⟨⟨pre, ovs⟩, fun hg => ?_⟩
    have g0 : Grows ar T := Grows.trans ⟨pre, ovs⟩ hg
    have hr : ar'.nodes.val[r.val]? = some (.Imm rr) := by
      rcases gr with g | g
      · rw [not_overflow_of_grows hg hovT] at g; cases g
      · exact g
    have hrT : (wArena T)[r.val]? = some (.Imm rr) := by rw [wArena_get, node_in_T hr hg]; rfl
    have haT : (wArena T)[a.val]? = some (.Imm x) := by rw [wArena_get, node_in_T hx g0]; rfl
    rw [hp.imm _ _ hrT, hp.imm _ _ haT, ofNat_val_u64, ofNat_val_u64]
    rcases hop with rfl | rfl
    · -- Sar
      simp only [lift, bind_ok] at hrr
      obtain ⟨i2, hi2, hrr⟩ := (bind_eq_ok _ _ _).mp hrr
      ok_inj hrr
      subst hrr
      have hs := IScalar.ShiftRight_spec (UScalar.hcast .I64 x) 4#u32 (by decide)
      rw [hi2, WP.spec_ok] at hs
      have h1 : (UScalar.hcast .I64 x).bv = x.bv := by rw [UScalar.hcast_bv_eq]; simp
      have h2 : (IScalar.hcast .U64 i2).bv = i2.bv := by rw [IScalar.hcast_bv_eq]; simp
      show (IScalar.hcast .U64 i2).bv = _
      rw [h2, hs.2, h1]; rfl
    · -- Shl
      have hs := UScalar.ShiftLeft_spec x 4#u32 (UScalar.size .U64) (by decide) rfl
      change x <<< 4#u32 = ok rr at hrr
      rw [hrr, WP.spec_ok] at hs
      show UScalar.bv rr = _
      rw [hs.2]; rfl

/-! ### Small integers in `FullRepr` -/

/-- `LiveSub` passes from a shift by four to its operand (a `Shift` child, or an `Imm` leaf). -/
theorem shift_live (hovT : T.overflow = false)
    {ar ar' : Arena} {a r : U32} {op : beamc_core.mach.ShiftOp}
    (h : ssa_sym.sym.Arena.shift ar op a 4#u8 = ok (r, ar')) (hg : Grows ar' T)
    (hl : BeamcProofs.RouteB.Cut.Word.LiveSub E T r) : BeamcProofs.RouteB.Cut.Word.LiveSub E T a := by
  unfold ssa_sym.sym.Arena.shift at h
  rw [mod4] at h
  simp only [bind_ok, lift] at h
  have hn : (UScalar.cast .U32 4#u8) = 4#u32 := by rfl
  rw [hn] at h
  rw [if_neg (by decide)] at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hc8 : (UScalar.cast .U8 4#u32) = 4#u8 := by rfl
    simp only [lift, hc8, bind_ok] at h
    obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
    have hr : ar'.nodes.val[r.val]? = some (.Shift i1 a 4#u8) := by
      rcases gr with g | g
      · rw [not_overflow_of_grows hg hovT] at g; cases g
      · exact g
    have hrT : (wArena T)[r.val]? = some (.Shift i1 a 4#u8) := by rw [wArena_get, node_in_T hr hg]; rfl
    exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := a) hl hrT rfl
      (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])
  | some x =>
    dsimp only at h
    have hx := imm_of_some ho
    obtain ⟨rr, hrr, h⟩ := (bind_eq_ok _ _ _).mp h
    have g1 : Grows ar ar' := BeamcProofs.CertCheck.AddSound.imm_grows h
    have haT : (wArena T)[a.val]? = some (.Imm x) := by
      rw [wArena_get, node_in_T hx (g1.trans hg)]; rfl
    exact BeamcProofs.RouteB.Cut.Word.LiveSub.leaf haT rfl rfl

/-- `LiveSub` passes from `Arena::alu Or a b` to `a` (an `Or` child, the node itself when the
operands are equal, or an `Imm` leaf). -/
theorem alu_or_live (hovT : T.overflow = false) {ar ar' : Arena} {a b r : U32}
    (h : ssa_sym.sym.Arena.alu ar .Or a b = ok (r, ar')) (hg : Grows ar' T)
    (hl : BeamcProofs.RouteB.Cut.Word.LiveSub E T r) : BeamcProofs.RouteB.Cut.Word.LiveSub E T a := by
  have g1 : Grows ar ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1
  unfold ssa_sym.sym.Arena.alu at h
  obtain ⟨ca, hca, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have tail : ∀ x y : U32, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (if x = y then ok (x, ar) else ssa_sym.sym.Arena.intern ar (.Or x y) : Result (U32 × Arena))
        = ok (r, ar') → BeamcProofs.RouteB.Cut.Word.LiveSub E T a := by
    intro x y hxy h
    split at h
    · rename_i exy
      ok_inj h
      obtain ⟨rfl, rfl⟩ := h
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · rw [← exy]; exact hl
    · obtain ⟨-, gr, -⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h
      have hr : ar'.nodes.val[r.val]? = some (.Or x y) := by
        rcases gr with g | g
        · rw [not_overflow_of_grows hg hovT] at g; cases g
        · exact g
      have hrT : (wArena T)[r.val]? = some (.Or x y) := by rw [wArena_get, node_in_T hr hg]; rfl
      exact BeamcProofs.RouteB.Cut.Word.LiveSub.kid (c := a) hl hrT rfl
        (by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [BeamcProofs.CertCheck.EvalStable.kidsW])
  cases ca with
  | some c =>
    have hx := imm_of_some hca
    have haT : (wArena T)[a.val]? = some (.Imm c) := by
      rw [wArena_get, node_in_T hx (g1.trans hg)]; rfl
    exact BeamcProofs.RouteB.Cut.Word.LiveSub.leaf haT rfl rfl
  | none =>
    dsimp only at h
    obtain ⟨⟨x, y⟩, hxy, h⟩ := (bind_eq_ok _ _ _).mp h
    have hxy' : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      split at hxy
      · ok_inj hxy; exact .inl ⟨hxy.1.symm, hxy.2.symm⟩
      · ok_inj hxy; exact .inr ⟨hxy.1.symm, hxy.2.symm⟩
    exact tail x y hxy' h


/-- A fixnum's representation is its small word (a bignum is never a fixnum). -/
theorem fullRepr_int_small {h : HeapView} {w : BitVec 64} {n : Int}
    (hf : FullRepr h w (.int n)) (hn : IsFixnum n) :
    w = BeamcProofs.Sim.ReprRules.smallWord n := by
  cases hf with
  | legacy hr _ =>
    obtain ⟨old, hro, hof⟩ := hr
    generalize hu : wordU w = u at hro
    cases hro <;> simp [FullVal.ofVal] at hof
    case small n' hn' =>
      subst hof
      apply BitVec.eq_of_toNat_eq
      unfold BeamcProofs.Sim.ReprRules.smallWord
      have := congrArg UInt64.toNat hu
      simp only [wordU] at this
      rw [BitVec.toNat_ofNat, ← this]
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]
    case bignum nf _ _ _ _ =>
      subst hof; exact absurd hn nf
  | entity _ _ e => cases e

/-! ### The `UNBOX_I64` row -/

theorem ev18 {names : List String} {va v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 18 va none = some v) :
    ∃ m, va = .int m ∧ IsFixnum m ∧ v = .i64 (Int64.ofInt m) := by
  cases va
  case int m =>
    have e : BeamcProofs.SsaSym.evalOpX names 18 (.int m) none =
        (if fixMin ≤ m ∧ m ≤ fixMax then some (.i64 (Int64.ofInt m)) else none) := rfl
    rw [e] at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h
      exact ⟨m, rfl, hf, h.symm⟩
    · cases h
  all_goals (change (none : Option FullVal) = some v at h; cases h)

theorem ev18_some {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 18 va (some vb) = some v) : False := by
  cases va <;> (change (none : Option FullVal) = some v at h; cases h)

/-- **The `UNBOX_I64` row**: an arithmetic shift right by 4 of the small's word is its integer. -/
theorem row_unbox (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar1 ar' : Arena} {lits : certcheck_word.Lits} {top a0 b0 a r : U32} {o : U16}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0)) (ho : o.val = 18)
    (ga : Good T E V ρ L ar a0 a)
    (hs : certcheck_word.is_small ar lits a = ok (true, ar1))
    (hsh : ssa_sym.sym.Arena.shift ar1 .Sar a 4#u8 = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  obtain ⟨g1, -⟩ := is_small_sound hp hovT hs
  obtain ⟨g2, hsh'⟩ := shift4_sound hp hovT (.inl rfl) hsh
  refine ⟨g1.trans g2, fun hg hl v hv => ?_⟩
  have g0 : Grows ar T := (g1.trans g2).trans hg
  have hT := node_in_T hn g0
  have hla := (BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT).1
  obtain ⟨va, hva, hcase⟩ :=
    BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hT (by omega)) hv
  rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
  · rw [ho] at he
    obtain ⟨m, rfl, fx, rfl⟩ := ev18 he
    have ra := ga g0 hla _ hva
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr] at ra
    have hw := fullRepr_int_small ra fx
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr]
    rw [hsh' hg, hw]
    show FullVal.i64 _ = FullVal.i64 (Int64.ofInt ((BeamcProofs.Sim.ReprRules.smallWord m).sshiftRight 4).toInt)
    rw [BeamcProofs.Sim.ReprRules.rule_unbox fx]
    congr 1
    apply Int64.toBitVec.inj
    simp only [Int64.toBitVec_ofInt, BitVec.toInt_ofInt]
    have fx' := fx
    unfold IsFixnum fixMin fixMax at fx'
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
  · rw [ho] at he; exact (ev18_some he).elim

/-! ### `Lits.has` and `eq_lit` -/

theorem lits_has_mem {lits : certcheck_word.Lits} {n : U32} {pol : Bool} {r : Bool}
    (h : certcheck_word.Lits.has lits n pol = ok r) (hr : r = true) : (n, pol) ∈ lits.v.val := by
  unfold certcheck_word.Lits.has certcheck_word.Lits.has_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Bool × Usize) => st.1 = true → (n, pol) ∈ lits.v.val)
    (fun r => r = true → (n, pol) ∈ lits.v.val) ?_ ?_ _ _ (by intro e; cases e) h hr
  · rintro ⟨fd, i⟩ ⟨fd', i'⟩ inv step
    unfold certcheck_word.Lits.has_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨⟨i2, b⟩, hidx, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨f1, hf1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -⟩ := step
      intro ht
      obtain ⟨hlt, hnp⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
      have hmem : (i2, b) ∈ lits.v.val := hnp ▸ List.getElem_mem hlt
      split at hf1
      · rename_i hin
        split at hf1
        · rename_i hb; subst hin hb; exact hmem
        · ok_inj hf1; subst hf1; exact inv ht
      · ok_inj hf1; subst hf1; exact inv ht
    · simp at step
  · rintro ⟨fd, i⟩ y inv step
    unfold certcheck_word.Lits.has_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      simp at step
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at step; subst step; exact inv

/-- **`eq_lit` is sound**: it grows the arena; a `true` answer means a true literal says the two
words are equal. -/
theorem eq_lit_sound (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {lits : certcheck_word.Lits} {a b : U32} {r : Bool}
    (h : certcheck_word.eq_lit ar lits a b = ok (r, ar')) :
    Grows ar ar' ∧ (r = true → Grows ar' T →
      BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits → ρ a.val = ρ b.val) := by
  unfold certcheck_word.eq_lit at h
  -- a `NONE` operand: refused, the arena unchanged (`2f09121e`)
  split at h
  · ok_inj h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Grows.refl _, fun h => by cases h⟩
  split at h
  · ok_inj h; obtain ⟨rfl, rfl⟩ := h; exact ⟨Grows.refl _, fun h => by cases h⟩
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ne, hne, h⟩ := (bind_eq_ok _ _ _).mp h
  have c0 : c = 0#u8 := by simp only [ssa_sym.sym.cond_code] at hc; ok_inj hc; exact hc.symm
  have c1 : ne = 1#u8 := by simp only [ssa_sym.sym.cond_code] at hne; ok_inj hne; exact hne.symm
  subst c0 c1
  obtain ⟨⟨x, ar1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨y, ar2⟩, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨nx, ar3⟩, hnx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ny, ar4⟩, hny, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨p1, g1, o1⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hx
  obtain ⟨p2, g2, o2⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hy
  obtain ⟨p3, g3, o3⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hnx
  obtain ⟨p4, g4, o4⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hny
  have har : ar4 = ar' := by
    obtain ⟨b1, -, h'⟩ := (bind_eq_ok _ _ _).mp h
    split at h'
    · ok_inj h'; exact h'.2
    obtain ⟨b2, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
    split at h'
    · ok_inj h'; exact h'.2
    obtain ⟨b3, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
    split at h'
    · ok_inj h'; exact h'.2
    obtain ⟨b4, -, h'⟩ := (bind_eq_ok _ _ _).mp h'
    ok_inj h'; exact h'.2
  subst har
  have G : Grows ar ar4 := ⟨p1.trans (p2.trans (p3.trans p4)), fun o => o4 (o3 (o2 (o1 o)))⟩
  -- the literal found, and its node in `T`
  have sem : ∀ (k : U32) (cc : U8) (u v : U32) (pol : Bool),
      ar4.nodes.val[k.val]? = some (.SetCC cc u v) →
      ((cc.val = 0 ∧ pol = true) ∨ (cc.val = 1 ∧ pol = false)) →
      (u = a ∧ v = b ∨ u = b ∧ v = a) →
      Grows ar4 T → BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits → (k, pol) ∈ lits.v.val →
      ρ a.val = ρ b.val := by
    intro k cc u v pol hk hcc huv hg hl hm
    have he := eq_of_lit hp (word_node hk hg rfl) (hl _ hm) hcc
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · exact he.symm
  refine ⟨G, fun hr hg hl => ?_⟩
  have ov4 := not_overflow_of_grows hg hovT
  have st : ∀ {A B : Arena}, (A.overflow = true → B.overflow = true) → B.overflow = false →
      A.overflow = false := by
    intro A B hab hb; cases e : A.overflow
    · rfl
    · rw [hab e] at hb; cases hb
  have ov3 := st o4 ov4
  have ov2 := st o3 ov3
  have ov1 := st o2 ov2
  have nn : ∀ {A : Arena} {k : U32} {nd : BeamcCore.Opt.ssa_sym.sym.Node},
      (A.overflow = true ∨ A.nodes.val[k.val]? = some nd) → A.overflow = false →
      A.nodes.val[k.val]? = some nd := by
    intro A k nd g ov; rcases g with g | g
    · rw [ov] at g; cases g
    · exact g
  have hxn := prefix_get (p2.trans (p3.trans p4)) (nn g1 ov1)
  have hyn := prefix_get (p3.trans p4) (nn g2 ov2)
  have hnxn := prefix_get p4 (nn g3 ov3)
  have hnyn := nn g4 ov4
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e1
    exact sem _ _ _ _ true hxn (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) hg hl (lits_has_mem hb1 e1)
  · obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e2
      exact sem _ _ _ _ true hyn (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) hg hl (lits_has_mem hb2 e2)
    · obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i e3
        exact sem _ _ _ _ false hnxn (.inr ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) hg hl (lits_has_mem hb3 e3)
      · obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
        ok_inj h
        obtain ⟨rfl, -⟩ := h
        exact sem _ _ _ _ false hnyn (.inr ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) hg hl (lits_has_mem hb4 hr)

/-! ### The `BOX_I64` row -/

theorem ev17 {names : List String} {va v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 17 va none = some v) :
    ∃ x : Int64, va = .i64 x ∧ v = .int x.toInt := by
  cases va
  case i64 x =>
    have e : BeamcProofs.SsaSym.evalOpX names 17 (.i64 x) none = some (.int x.toInt) := rfl
    rw [e] at h; simp only [Option.some.injEq] at h
    exact ⟨x, rfl, h.symm⟩
  all_goals (change (none : Option FullVal) = some v at h; cases h)

theorem ev17_some {names : List String} {va vb v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 17 va (some vb) = some v) : False := by
  cases va <;> (change (none : Option FullVal) = some v at h; cases h)

/-- **The `BOX_I64` value**: once the result word is `(a << 4) | 15` and the shift round trip
keeps `a`'s word, the result represents the boxed integer. -/
theorem box_good {ar ar' : Arena} {top a0 b0 a r : U32} {o : U16}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0)) (ho : o.val = 17)
    (ga : Good T E V ρ L ar a0 a) (gr : Grows ar ar')
    (hw : Grows ar' T → ρ r.val = (ρ a.val <<< 4 ||| 15#64) ∧ (ρ a.val <<< 4).sshiftRight 4 = ρ a.val) :
    Good T E V ρ L ar' top r := by
  intro hg hl v hv
  have g0 : Grows ar T := gr.trans hg
  have hT := node_in_T hn g0
  obtain ⟨va, hva, hcase⟩ :=
    BeamcProofs.RouteB.Cut.Word.denote_op_some (absArena_op' hT (by omega)) hv
  rcases hcase with ⟨-, he⟩ | ⟨-, vb, -, he⟩
  · rw [ho] at he
    obtain ⟨x, rfl, rfl⟩ := ev17 he
    have ra := ga g0 (BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT).1 _ hva
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr, FullVal.i64.injEq] at ra
    obtain ⟨hr, keep⟩ := hw hg
    obtain ⟨fx, hsw⟩ := BeamcProofs.Sim.ReprRules.rule_box_small keep
    have bx1 := BitVec.le_toInt (ρ a.val); have bx2 := BitVec.toInt_lt (x := ρ a.val)
    norm_num at bx1 bx2
    have hxi : x.toInt = (ρ a.val).toInt := by rw [ra, Int64.toInt_ofInt_of_le bx1 bx2]
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr]
    rw [hr, hsw, hxi]
    exact fullRepr_small fx
  · rw [ho] at he; exact (ev17_some he).elim

/-- An immediate in the fixnum range survives the shift round trip. -/
theorem keep_of_range {x : BitVec 64} (lo : -(2 ^ 59) ≤ x.toInt) (hi : x.toInt < 2 ^ 59) :
    (x <<< 4).sshiftRight 4 = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have h16 : (x <<< 4).toInt = x.toInt * 16 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.toInt_mul]
    have : (BitVec.twoPow 64 4).toInt = 16 := by decide
    rw [this, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [h16, Int.shiftRight_eq_div_pow]
  omega

/-! ### Operands read through the memo -/

/-- `NONE` names no node of a small arena, so it has no value: anything is `Good` for it. -/
theorem good_none (small : T.nodes.val.length ≤ 4294967295) {ar : Arena} {x : U32} :
    Good T E V ρ L ar ssa_sym.sym.NONE x := by
  intro _ _ v hv
  rw [BeamcProofs.SsaSym.denote.eq_def] at hv
  have : (BeamcProofs.SsaSym.Ext.absArena T)[(ssa_sym.sym.NONE : U32).val]? = none := by
    rw [BeamcProofs.SsaSym.Ext.absArena_get]
    have hn : (ssa_sym.sym.NONE : U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
    rw [hn, List.getElem?_eq_none (by omega)]; rfl
  rw [this] at hv; cases hv

/-- An operand the row reads through the memo is `Good` (every memo entry is, every non-`NONE`
child is memoized), and it is not `NONE` when its node is not. -/
theorem operand_good (small : T.nodes.val.length ≤ 4294967295) {ar : Arena}
    {memo : Slice (U32 × U32)} {top a0 a : U32} {kids : Array U32 2#usize} {k : Nat}
    (hmemo : ∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) (hkd : KidsDone ar memo top)
    (hkids : certcheck_word.kids ar top = ok kids) (hk : k < kids.val.length)
    (hka : kids.val[k] = a0)
    (ha : (if a0 = ssa_sym.sym.NONE then ok ssa_sym.sym.NONE else certcheck_word.memo_get memo a0 : Result U32) = ok a) :
    Good T E V ρ L ar a0 a ∧ (a0 ≠ ssa_sym.sym.NONE → a ≠ ssa_sym.sym.NONE) := by
  by_cases h0 : a0 = ssa_sym.sym.NONE
  · subst h0; exact ⟨good_none small, fun h => absurd rfl h⟩
  · rw [if_neg h0] at ha
    obtain ⟨v, hv, hvn⟩ := hkd kids hkids k hk (by rw [hka]; exact h0)
    rw [hka, ha] at hv
    ok_inj hv
    subst hv
    exact ⟨hmemo _ (memo_get_mem ha hvn), fun _ => hvn⟩

theorem none_val : (ssa_sym.sym.NONE : U32).val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl

/-- A node with a value is not `NONE` (in a small arena). -/
theorem ne_none_of_denote (small : T.nodes.val.length ≤ 4294967295) {x : U32} {v : FullVal}
    (hv : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V x.val = some v) :
    x ≠ ssa_sym.sym.NONE := by
  rintro rfl
  rw [BeamcProofs.SsaSym.denote.eq_def] at hv
  have : (BeamcProofs.SsaSym.Ext.absArena T)[(ssa_sym.sym.NONE : U32).val]? = none := by
    rw [BeamcProofs.SsaSym.Ext.absArena_get, none_val, List.getElem?_eq_none (by omega)]; rfl
  rw [this] at hv; cases hv

/-- The word of an `imm` node. -/
theorem imm_val (hp : PathVal (wArena T) E ρ) (hovT : T.overflow = false)
    {ar ar' : Arena} {k : U64} {f : U32}
    (hf : ssa_sym.sym.Arena.imm ar k = ok (f, ar')) :
    Grows ar ar' ∧ (Grows ar' T → ρ f.val = BitVec.ofNat 64 k.val) := by
  unfold ssa_sym.sym.Arena.imm at hf
  obtain ⟨pre, gr, ovs⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok hf
  refine ⟨⟨pre, ovs⟩, fun hg => ?_⟩
  have hfn : ar'.nodes.val[f.val]? = some (.Imm k) := by
    rcases gr with g | g
    · rw [not_overflow_of_grows hg hovT] at g; cases g
    · exact g
  have hfT : (wArena T)[f.val]? = some (.Imm k) := by rw [wArena_get, node_in_T hfn hg]; rfl
  rw [hp.imm _ _ hfT]

theorem intern_grows {ar ar' : Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) : Grows ar ar' :=
  let ⟨p, _, o⟩ := BeamcProofs.CertCheck.ArenaOk.intern_ok h; ⟨p, o⟩

theorem add_grows {ar ar' : Arena} {a b r : U32} {neg : Bool}
    (h : ssa_sym.sym.Arena.add ar a b neg = ok (r, ar')) : Grows ar ar' :=
  let ⟨p, o, _⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0#64) h; ⟨p, o⟩

/-! ### The `BOX_I64` row -/

/-- **The `BOX_I64` row** once the shift round trip of the operand word is known. -/
theorem row_box_of (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false)
    {ar ar1 ar3 ar4 ar' : Arena} {top a0 b0 a shl f r : U32} {o : U16}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0)) (ho : o.val = 17)
    (ga : Good T E V ρ L ar a0 a)
    (h1 : ssa_sym.sym.Arena.shift ar .Shl a 4#u8 = ok (shl, ar1))
    (g13 : Grows ar1 ar3)
    (hf : ssa_sym.sym.Arena.imm ar3 15#u64 = ok (f, ar4))
    (hal : ssa_sym.sym.Arena.alu ar4 .Or shl f = ok (r, ar'))
    (hkeep : Grows ar' T → (ρ a.val <<< 4).sshiftRight 4 = ρ a.val) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  obtain ⟨g01, hs⟩ := shift4_sound hp hovT (.inr rfl) h1
  obtain ⟨g34, hf15⟩ := imm_val hp hovT hf
  obtain ⟨g4', hal'⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hal
  have g4 : Grows ar4 ar' := g4'
  have g : Grows ar ar' := g01.trans (g13.trans (g34.trans g4))
  refine ⟨g, box_good hn ho ga g (fun hg => ⟨?_, hkeep hg⟩)⟩
  rw [hal' T (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small) hg.1
      (not_overflow_of_grows hg hovT), hs ((g13.trans (g34.trans g4)).trans hg),
    hf15 (g4.trans hg)]
  rfl

/-! ### The term add / sub rows (`ADD_TERM`, `SUB_TERM`) -/

theorem tag15_toNat {w : BitVec 64} (h : w &&& 15#64 = 15#64) : w.toNat % 16 = 15 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at h1
  have h2 : w.toNat &&& (15#64).toNat = w.toNat % 16 := Nat.and_two_pow_sub_one_eq_mod w.toNat 4
  rw [h2] at h1
  exact h1

/-- A word with the small tag represents only a fixnum. -/
theorem fullRepr_tag15 {h : HeapView} {w : BitVec 64} {v : FullVal}
    (hf : FullRepr h w v) (ht : w.toNat % 16 = 15) : ∃ n, v = .int n ∧ IsFixnum n := by
  cases hf with
  | legacy hr _ =>
    obtain ⟨old, hro, hof⟩ := hr
    generalize hu : wordU w = u at hro
    have hu' : w.toNat = u.toNat := by
      rw [← hu]; simp [wordU, Nat.mod_eq_of_lt w.isLt]
    cases hro
    case small n fx => exact ⟨n, hof.symm, fx⟩
    all_goals exfalso
    all_goals (simp [encodeAtom, encodePid, termNil, UInt64.toNat_ofNat] at hu'; omega)
  | binary h8 hlt _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | subBinary h8 hlt _ _ _ _ _ _ _ _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | cons h8 hlt _ _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | tuple h8 hlt _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | closure h8 hlt _ _ _ _ _ _ _ _ _ _ _ _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | flatMap h8 hlt _ _ _ _ _ _ _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | hamtMap h8 hlt _ _ _ _ _ _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | exportFun h8 hlt _ _ _ _ _ _ _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | entity h8 hlt _ => simp only [BitVec.toNat_ofNat] at ht; omega
  | port hn => simp only [BitVec.toNat_ofNat] at ht; omega

/-- The operands of a term add / sub / mul have term lanes (`TypedOps`, `denoteTyped`). -/
theorem term_lanes {f : BeamcCore.Opt.ssa.SsaFunction}
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f V T E) {i o a b : Nat}
    (hT : (BeamcProofs.SsaSym.Ext.absArena T)[i]? = some (.op o a b)) (ho : o = 1 ∨ o = 2 ∨ o = 13)
    {va vb : FullVal}
    (hva : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V a = some va)
    (hb : b ≠ BeamcProofs.SsaSym.NONE)
    (hvb : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V b = some vb) :
    BeamcProofs.SsaSym.valLane va = .Term ∧ BeamcProofs.SsaSym.valLane vb = .Term := by
  obtain ⟨ins, out, hs, hm⟩ := vs.typed i o a b (.inl hT)
  have : BeamcProofs.SsaSym.opSig o = some ([some .Term, some .Term], .Term) := by
    rcases ho with rfl | rfl | rfl <;> rfl
  rw [this] at hs
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨fa, fb⟩ := hm
  have lt : ∀ x, BeamcProofs.SsaSym.LaneFits (some .Term)
      (BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x) → ∀ v,
      BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V x = some v →
      BeamcProofs.SsaSym.valLane v = .Term := by
    intro x hx v hv
    unfold BeamcProofs.SsaSym.LaneFits at hx
    cases hl : BeamcProofs.SsaSym.laneOf f (BeamcProofs.SsaSym.Ext.absArena T) x with
    | none => rw [hl] at hx; cases hx
    | some t =>
      rw [hl] at hx
      have : t = .Term := by
        cases t <;> simp [BeamcProofs.SsaSym.valTypeCode] at hx ⊢
      subst this
      exact vs.denoteTyped _ _ _ hl hv
  refine ⟨lt _ fa _ hva, ?_⟩
  rcases fb with e | fb
  · exact absurd e hb
  · exact lt _ fb _ hvb

set_option maxHeartbeats 800000 in
theorem ev_term {names : List String} {o : Nat} {neg : Bool}
    (ho : (o = 1 ∧ neg = false) ∨ (o = 2 ∧ neg = true)) {x y : Int} {v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names o (.int x) (some (.int y)) = some v) :
    v = .int (if neg then x - y else x + y) := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [.int x, .int y])) rfl] at h
    simp only [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      BeamcProofs.SsaSym.pureArith, BeamcProofs.SsaSym.pureArithOutcome, mixedArithmetic] at h
    split_ifs at h <;> simp_all
  · rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [.int x, .int y])) rfl] at h
    simp only [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
      BeamcProofs.SsaSym.pureArith, BeamcProofs.SsaSym.pureArithOutcome, mixedArithmetic] at h
    split_ifs at h <;> simp_all

/-- **The term add / sub rows**: both operand words carry the small tag, the flag literal says
the word add / sub of `a` and `b - 15` does not overflow, so the result is the small word of the
sum / difference. -/
theorem row_term (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {f' : BeamcCore.Opt.ssa.SsaFunction}
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f' V T E)
    {lits : certcheck_word.Lits} (hlits : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    {ar ar1 ar2 ar3 ar4 ar5 ar' : Arena} {top a0 b0 a b f b15 r : U32} {o : U16} {neg : Bool}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0))
    (ho : (o.val = 1 ∧ neg = false) ∨ (o.val = 2 ∧ neg = true))
    (ga : Good T E V ρ L ar a0 a) (gb : Good T E V ρ L ar b0 b)
    (na : a0 ≠ ssa_sym.sym.NONE → a ≠ ssa_sym.sym.NONE)
    (nb : b0 ≠ ssa_sym.sym.NONE → b ≠ ssa_sym.sym.NONE)
    (hf : ssa_sym.sym.Arena.imm ar 15#u64 = ok (f, ar1))
    (h15 : ssa_sym.sym.Arena.add ar1 b f true = ok (b15, ar2))
    (hsa : certcheck_word.is_small ar2 lits a = ok (true, ar3))
    (hsb : certcheck_word.is_small ar3 lits b = ok (true, ar4))
    (g45 : Grows ar4 ar5)
    (hov : Grows ar5 T → (if neg then (ρ a.val).ssubOverflow (ρ b15.val)
      else (ρ a.val).saddOverflow (ρ b15.val)) = false)
    (hadd : ssa_sym.sym.Arena.add ar5 a b15 neg = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  obtain ⟨g01, hf15⟩ := imm_val hp hovT hf
  obtain ⟨p12, o12, s15⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) h15
  obtain ⟨g23, sa⟩ := is_small_sound hp hovT hsa
  obtain ⟨g34, sb⟩ := is_small_sound hp hovT hsb
  obtain ⟨p5, o5, sr⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) hadd
  have g12 : Grows ar1 ar2 := ⟨p12, o12⟩
  have g5' : Grows ar5 ar' := ⟨p5, o5⟩
  have g2' : Grows ar2 ar' := g23.trans (g34.trans (g45.trans g5'))
  have g : Grows ar ar' := g01.trans (g12.trans g2')
  refine ⟨g, fun hg hl v hv => ?_⟩
  have g0 : Grows ar T := g.trans hg
  have hT := node_in_T hn g0
  have l12 := BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT
  have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small
  have hTa := absArena_op' hT (by omega)
  obtain ⟨va, hva, hcase⟩ := BeamcProofs.RouteB.Cut.Word.denote_op_some hTa hv
  rcases hcase with ⟨-, he⟩ | ⟨hbn, vb, hvb, he⟩
  · exfalso
    have z : ∀ k ∈ [1, 2], BeamcProofs.SsaSym.evalOpX V.names k va none = none := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> cases va <;> rfl
    rcases ho with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, z _ (by simp)] at he <;> cases he
  · have hoN : o.val = 1 ∨ o.val = 2 ∨ o.val = 13 := by omega
    obtain ⟨la, lb⟩ := term_lanes vs hTa hoN hva hbn hvb
    have a0n := ne_none_of_denote small hva
    have b0n := ne_none_of_denote small hvb
    have ta := (sa rfl ((g34.trans (g45.trans g5')).trans hg) (na a0n) hlits).1
    have tb := (sb rfl ((g45.trans g5').trans hg) (nb b0n) hlits).1
    have ra := ga g0 l12.1 _ hva
    have rb := gb g0 l12.2 _ hvb
    rw [la] at ra; rw [lb] at rb
    simp only [LaneRepr] at ra rb
    obtain ⟨x, rfl, fx⟩ := fullRepr_tag15 ra (tag15_toNat ta)
    obtain ⟨y, rfl, fy⟩ := fullRepr_tag15 rb (tag15_toNat tb)
    have wa := fullRepr_int_small ra fx
    have wb := fullRepr_int_small rb fy
    have ovT : ∀ x : Arena, Grows x T → x.overflow = false := fun x h => not_overflow_of_grows h hovT
    have e15 : ρ b15.val = BeamcProofs.Sim.ReprRules.smallWord y - 15#64 := by
      rw [s15 T sv (g2'.trans hg).1 (ovT _ (g2'.trans hg)), hf15 ((g12.trans g2').trans hg), wb]
      simp only [BeamcProofs.CertCheck.AddSound.sgn, ite_true]
      rw [BitVec.sub_eq_add_neg]; rfl
    have er : ρ r.val = ρ a.val + BeamcProofs.CertCheck.AddSound.sgn neg (ρ b15.val) :=
      sr T sv hg.1 (ovT _ hg)
    have hv' := ev_term ho he
    subst hv'
    have hovf := hov (g5'.trans hg)
    rw [e15, wa] at hovf
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr]
    rw [er, e15, wa]
    rcases ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp only [Bool.false_eq_true, ite_false, BeamcProofs.CertCheck.AddSound.sgn] at hovf ⊢
      exact BeamcProofs.Sim.ReprRules.rule_term_add_noOvf fx fy hovf
    · simp only [ite_true, BeamcProofs.CertCheck.AddSound.sgn] at hovf ⊢
      rw [← BitVec.sub_eq_add_neg]
      exact BeamcProofs.Sim.ReprRules.rule_term_sub_noOvf fx fy hovf

set_option maxHeartbeats 800000 in
theorem ev_term_mul {names : List String} {x y : Int} {v : FullVal}
    (h : BeamcProofs.SsaSym.evalOpX names 13 (.int x) (some (.int y)) = some v) :
    v = .int (x * y) := by
  rw [BeamcProofs.SsaSym.evalOpX_of_opRow (r := (_, [.int x, .int y])) rfl] at h
  simp only [BeamcProofs.SsaSym.evalOp, BeamcProofs.SsaSym.opRow, BeamcProofs.SsaSym.pureEval,
    BeamcProofs.SsaSym.pureArith, BeamcProofs.SsaSym.pureArithOutcome, mixedArithmetic] at h
  split_ifs at h <;> simp_all

/-- **The term mul row** (`OP_MUL_TERM`): both operand words carry the small tag, the flag literal
says the signed product `(a >> 4) * (b - 15)` does not overflow, so `((a >> 4) * (b - 15)) | 15`
is the small word of `x * y`. -/
theorem row_term_mul (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {f' : BeamcCore.Opt.ssa.SsaFunction}
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f' V T E)
    {lits : certcheck_word.Lits} (hlits : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    {ar ar1 ar2 ar3 ar4 ar5 ar6 ar7 ar' : Arena} {top a0 b0 a b f b15 a4 p r : U32} {o : U16}
    (hn : ar.nodes.val[top.val]? = some (.Op o a0 b0))
    (ho : o.val = 13)
    (ga : Good T E V ρ L ar a0 a) (gb : Good T E V ρ L ar b0 b)
    (na : a0 ≠ ssa_sym.sym.NONE → a ≠ ssa_sym.sym.NONE)
    (nb : b0 ≠ ssa_sym.sym.NONE → b ≠ ssa_sym.sym.NONE)
    (hf : ssa_sym.sym.Arena.imm ar 15#u64 = ok (f, ar1))
    (h15 : ssa_sym.sym.Arena.add ar1 b f true = ok (b15, ar2))
    (hsa : certcheck_word.is_small ar2 lits a = ok (true, ar3))
    (hsb : certcheck_word.is_small ar3 lits b = ok (true, ar4))
    (hs4 : ssa_sym.sym.Arena.shift ar4 .Sar a 4#u8 = ok (a4, ar5))
    (g56 : Grows ar5 ar6)
    (hov : Grows ar6 T → BeamcProofs.Sim.mulOverflow64 (ρ a4.val) (ρ b15.val) = false)
    (hmul : ssa_sym.sym.Arena.alu ar6 .Mul a4 b15 = ok (p, ar7))
    (hor : ssa_sym.sym.Arena.alu ar7 .Or p f = ok (r, ar')) :
    Grows ar ar' ∧ Good T E V ρ L ar' top r := by
  obtain ⟨g01, hf15⟩ := imm_val hp hovT hf
  obtain ⟨p12, o12, s15⟩ := BeamcProofs.CertCheck.AddSound.add_sound (ρ := ρ) h15
  obtain ⟨g23, sa⟩ := is_small_sound hp hovT hsa
  obtain ⟨g34, sb⟩ := is_small_sound hp hovT hsb
  obtain ⟨g45, sa4⟩ := shift4_sound hp hovT (.inl rfl) hs4
  obtain ⟨g67, sp⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hmul
  obtain ⟨g7', sr⟩ := BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hor
  have g12 : Grows ar1 ar2 := ⟨p12, o12⟩
  have g2' : Grows ar2 ar' := Grows.trans g23 (Grows.trans g34 (Grows.trans g45 (Grows.trans g56 (Grows.trans g67 g7'))))
  have g : Grows ar ar' := Grows.trans g01 (Grows.trans g12 g2')
  refine ⟨g, fun hg hl v hv => ?_⟩
  have g0 : Grows ar T := Grows.trans g hg
  have hT := node_in_T hn g0
  have l12 := BeamcProofs.RouteB.Cut.Word.LiveBy.op2 hl hT
  have sv := BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal hp small
  have hTa := absArena_op' hT (by omega)
  obtain ⟨va, hva, hcase⟩ := BeamcProofs.RouteB.Cut.Word.denote_op_some hTa hv
  rcases hcase with ⟨-, he⟩ | ⟨hbn, vb, hvb, he⟩
  · exfalso
    rw [ho] at he
    cases va <;> cases he
  · have hoN : o.val = 1 ∨ o.val = 2 ∨ o.val = 13 := by omega
    obtain ⟨la, lb⟩ := term_lanes vs hTa hoN hva hbn hvb
    have a0n := ne_none_of_denote small hva
    have b0n := ne_none_of_denote small hvb
    have ta := (sa rfl (Grows.trans (Grows.trans g34 (Grows.trans g45 (Grows.trans g56 (Grows.trans g67 g7')))) hg) (na a0n) hlits).1
    have tb := (sb rfl (Grows.trans (Grows.trans g45 (Grows.trans g56 (Grows.trans g67 g7'))) hg) (nb b0n) hlits).1
    have ra := ga g0 l12.1 _ hva
    have rb := gb g0 l12.2 _ hvb
    rw [la] at ra; rw [lb] at rb
    simp only [LaneRepr] at ra rb
    obtain ⟨x, rfl, fx⟩ := fullRepr_tag15 ra (tag15_toNat ta)
    obtain ⟨y, rfl, fy⟩ := fullRepr_tag15 rb (tag15_toNat tb)
    have wa := fullRepr_int_small ra fx
    have wb := fullRepr_int_small rb fy
    have ovT : ∀ z : Arena, Grows z T → z.overflow = false := fun z h => not_overflow_of_grows h hovT
    have e15 : ρ b15.val = BeamcProofs.Sim.ReprRules.smallWord y - 15#64 := by
      rw [s15 T sv (Grows.trans g2' hg).1 (ovT _ (Grows.trans g2' hg)), hf15 (Grows.trans (Grows.trans g12 g2') hg), wb]
      simp only [BeamcProofs.CertCheck.AddSound.sgn, ite_true]
      rw [BitVec.sub_eq_add_neg]; rfl
    have ea4 : ρ a4.val = (BeamcProofs.Sim.ReprRules.smallWord x).sshiftRight 4 := by
      rw [sa4 (Grows.trans g56 (Grows.trans g67 (Grows.trans g7' hg))), wa]; rfl
    have ep : ρ p.val = ρ a4.val * ρ b15.val :=
      sp T sv (Grows.trans g7' hg).1 (ovT _ (Grows.trans g7' hg))
    have er : ρ r.val = ρ p.val ||| ρ f.val :=
      sr T sv hg.1 (ovT _ hg)
    rw [ho] at he
    have hv' := ev_term_mul he
    subst hv'
    have hovf := hov (Grows.trans (Grows.trans g67 g7') hg)
    rw [ea4, e15] at hovf
    simp only [BeamcProofs.SsaSym.valLane, LaneRepr]
    rw [er, ep, ea4, e15, hf15 (Grows.trans (Grows.trans g12 g2') hg)]
    exact BeamcProofs.Sim.ReprRules.rule_term_mul_noOvf fx fy hovf

/-- The `fits` test of the `BOX_I64` row: an immediate operand in the fixnum range survives the
shift round trip. -/
theorem box_keep (hp : PathVal (wArena T) E ρ) {ar2 : Arena} {a : U32} {c : U64} {i1 i2 : I64}
    (hg : Grows ar2 T)
    (hoc : ssa_sym.sym.Arena.imm_of ar2 a = ok (some c))
    (hi1 : (1#i64 <<< 59#i32 : Result I64) = ok i1) (hi2 : (-. i1 : Result I64) = ok i2)
    (hge : UScalar.hcast .I64 c ≥ i2) (hlt : UScalar.hcast .I64 c < i1) :
    (ρ a.val <<< 4).sshiftRight 4 = ρ a.val := by
  have hn := imm_of_some hoc
  have hT : (wArena T)[a.val]? = some (.Imm c) := by rw [wArena_get, node_in_T hn hg]; rfl
  rw [hp.imm _ _ hT, ofNat_val_u64]
  have hs := IScalar.ShiftLeft_IScalar_spec 1#i64 59#i32 (by decide) (by decide)
  rw [hi1, WP.spec_ok] at hs
  have hiv : i1.val = 2 ^ 59 := by rw [hs.1]; rfl
  have hneg := HNeg.hNeg.step i1 (by
    intro e; rw [e] at hiv
    first | scalar_tac | (simp [IScalar.min] at hiv) | (have := hiv; norm_num [IScalar.min, IScalar.val] at this))
  rw [hi2, WP.spec_ok] at hneg
  have hi2v : i2.val = -(2 ^ 59) := by rw [hneg, hiv]
  have hcv : (UScalar.hcast .I64 c).val = c.bv.toInt := by
    rw [UScalar.hcast_val_eq, BitVec.toInt_eq_toNat_bmod]; rfl
  have lo : -(2 ^ 59) ≤ c.bv.toInt := by
    have := hge; simp only [ge_iff_le, IScalar.le_equiv] at this; omega
  have hi : c.bv.toInt < 2 ^ 59 := by
    have := hlt; simp only [IScalar.lt_equiv] at this; omega
  exact keep_of_range lo hi

/-! ### Frames of the remaining calls -/

theorem none_row {ar0 ar ar' : Arena} {r : U32} {P : Prop} (g : Grows ar0 ar)
    (h : (ok (ssa_sym.sym.NONE, ar) : Result (U32 × Arena)) = ok (r, ar')) :
    Grows ar0 ar' ∧ (r ≠ ssa_sym.sym.NONE → P) := by
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨g, fun hr => absurd rfl hr⟩

theorem no_ovf_loop_grows {ar ar' : Arena} {lits : certcheck_word.Lits} {kn ko : U32}
    {ok1 r : Bool} {sums : Array U32 2#usize} {i : Usize}
    (h : certcheck_word.no_ovf_loop ar lits kn ko ok1 sums i = ok (r, ar')) : Grows ar ar' := by
  unfold certcheck_word.no_ovf_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Arena × Bool × Usize) => Grows ar st.1)
    (fun (res : Bool × Arena) => Grows ar res.2) ?_ ?_ _ _ (Grows.refl _) h
  · rintro ⟨a1, o1, i1⟩ ⟨a2, o2, i2⟩ inv step
    unfold certcheck_word.no_ovf_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨p, ar1⟩, h1, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨⟨q, ar2⟩, h2, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨b, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar3, ok2⟩, h3, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
      obtain ⟨rfl, -, -⟩ := step
      have e3 : ar3 = ar2 := by
        split at h3
        · ok_inj h3; exact h3.1.symm
        · obtain ⟨_, -, h3⟩ := (bind_eq_ok _ _ _).mp h3
          obtain ⟨_, -, h3⟩ := (bind_eq_ok _ _ _).mp h3
          ok_inj h3; exact h3.1.symm
      subst e3
      exact inv.trans ((intern_grows h1).trans (intern_grows h2))
    · ok_inj step
  · rintro ⟨a1, o1, i1⟩ y inv step
    unfold certcheck_word.no_ovf_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      try dsimp only at step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      ok_inj step
    · ok_inj step; subst step; exact inv

theorem no_ovf_grows {ar ar' : Arena} {lits : certcheck_word.Lits} {a b : U32} {neg r : Bool}
    (h : certcheck_word.no_ovf ar lits a b neg = ok (r, ar')) : Grows ar ar' := by
  unfold certcheck_word.no_ovf at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨n1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨n2, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    have g := (intern_grows h1).trans (intern_grows h2)
    split at h
    · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      ok_inj h; obtain ⟨-, rfl⟩ := h; exact g
  · obtain ⟨⟨s1, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨s2, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨kn, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨ko, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have g3 : Grows ar2 ar3 := BeamcProofs.CertCheck.AddSound.imm_grows h3
    have g4 : Grows ar3 ar4 := BeamcProofs.CertCheck.AddSound.imm_grows h4
    exact (intern_grows h1).trans ((intern_grows h2).trans (g3.trans (g4.trans (no_ovf_loop_grows h))))

theorem no_ovf_mul_grows {ar ar' : Arena} {lits : certcheck_word.Lits} {a b : U32} {r : Bool}
    (h : certcheck_word.no_ovf_mul ar lits a b = ok (r, ar')) : Grows ar ar' := by
  unfold certcheck_word.no_ovf_mul at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨km, ar1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m1, ar2⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m2, ar3⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, ar4⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p2, ar5⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have g0' : Grows ar ar1 := BeamcProofs.CertCheck.AddSound.imm_grows h0
  have g := g0'.trans
    ((intern_grows h1).trans ((intern_grows h2).trans ((intern_grows h3).trans (intern_grows h4))))
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g
  · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; obtain ⟨-, rfl⟩ := h; exact g

/-! ### Operation codes -/

theorem c1 : ssa_sym.ssa.OP_ADD_TERM.val = 1 := by unfold ssa_sym.ssa.OP_ADD_TERM; rfl
theorem c2 : ssa_sym.ssa.OP_SUB_TERM.val = 2 := by unfold ssa_sym.ssa.OP_SUB_TERM; rfl
theorem c3 : ssa_sym.ssa.OP_ADD_I64.val = 3 := by unfold ssa_sym.ssa.OP_ADD_I64; rfl
theorem c4 : ssa_sym.ssa.OP_SUB_I64.val = 4 := by unfold ssa_sym.ssa.OP_SUB_I64; rfl
theorem c5 : ssa_sym.ssa.OP_EQ_I64.val = 5 := by unfold ssa_sym.ssa.OP_EQ_I64; rfl
theorem c6 : ssa_sym.ssa.OP_LT_I64.val = 6 := by unfold ssa_sym.ssa.OP_LT_I64; rfl
theorem c7 : ssa_sym.ssa.OP_TUPLE_GET.val = 7 := by unfold ssa_sym.ssa.OP_TUPLE_GET; rfl
theorem c8 : ssa_sym.ssa.OP_CONS_HEAD.val = 8 := by unfold ssa_sym.ssa.OP_CONS_HEAD; rfl
theorem c9 : ssa_sym.ssa.OP_CONS_TAIL.val = 9 := by unfold ssa_sym.ssa.OP_CONS_TAIL; rfl
theorem c12 : ssa_sym.ssa.OP_MUL_I64.val = 12 := by unfold ssa_sym.ssa.OP_MUL_I64; rfl
theorem c13 : ssa_sym.ssa.OP_MUL_TERM.val = 13 := by unfold ssa_sym.ssa.OP_MUL_TERM; rfl
theorem c17 : ssa_sym.ssa.OP_BOX_I64.val = 17 := by unfold ssa_sym.ssa.OP_BOX_I64; rfl
theorem c18 : ssa_sym.ssa.OP_UNBOX_I64.val = 18 := by unfold ssa_sym.ssa.OP_UNBOX_I64; rfl
theorem c19 : ssa_sym.ssa.OP_ADD_I64_WRAP.val = 19 := by unfold ssa_sym.ssa.OP_ADD_I64_WRAP; rfl
theorem c20 : ssa_sym.ssa.OP_SUB_I64_WRAP.val = 20 := by unfold ssa_sym.ssa.OP_SUB_I64_WRAP; rfl
theorem c21 : ssa_sym.ssa.OP_MUL_I64_WRAP.val = 21 := by unfold ssa_sym.ssa.OP_MUL_I64_WRAP; rfl

theorem op_iff {o c : U16} {k : Nat} (hc : c.val = k) : o = c ↔ o.val = k :=
  ⟨fun e => e ▸ hc, fun e => UScalar.eq_of_val_eq (e.trans hc.symm)⟩

theorem kids_of_op {ar : Arena} {top a0 b0 : U32} {o : U16}
    (hn1 : ssa_sym.sym.Arena.get ar top = ok (.Op o a0 b0)) :
    certcheck_word.kids ar top = ok (Array.make 2#usize
      [a0, if o = ssa_sym.ssa.OP_TUPLE_GET then ssa_sym.sym.NONE else b0]) := by
  unfold certcheck_word.kids
  rw [hn1]
  simp only [bind_ok]
  by_cases ht : o = ssa_sym.ssa.OP_TUPLE_GET <;> simp only [ht, ↓reduceIte]

theorem opnd_a (small : T.nodes.val.length ≤ 4294967295) {ar : Arena}
    {memo : Slice (U32 × U32)} {top a0 b0 a : U32} {o : U16}
    (hmemo : ∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) (hkd : KidsDone ar memo top)
    (hn1 : ssa_sym.sym.Arena.get ar top = ok (.Op o a0 b0))
    (ha : (if a0 = ssa_sym.sym.NONE then ok ssa_sym.sym.NONE else certcheck_word.memo_get memo a0 : Result U32) = ok a) :
    Good T E V ρ L ar a0 a ∧ (a0 ≠ ssa_sym.sym.NONE → a ≠ ssa_sym.sym.NONE) :=
  operand_good small hmemo hkd (kids_of_op hn1) (k := 0) (by show 0 < 2; decide) rfl ha

theorem opnd_b (small : T.nodes.val.length ≤ 4294967295) {ar : Arena}
    {memo : Slice (U32 × U32)} {top a0 b0 b : U32} {o : U16}
    (hmemo : ∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) (hkd : KidsDone ar memo top)
    (hn1 : ssa_sym.sym.Arena.get ar top = ok (.Op o a0 b0)) (hnt : ¬ o = ssa_sym.ssa.OP_TUPLE_GET)
    (hb : (if b0 = ssa_sym.sym.NONE then ok ssa_sym.sym.NONE else
      if o = ssa_sym.ssa.OP_TUPLE_GET then ok ssa_sym.sym.NONE else certcheck_word.memo_get memo b0 : Result U32) = ok b) :
    Good T E V ρ L ar b0 b ∧ (b0 ≠ ssa_sym.sym.NONE → b ≠ ssa_sym.sym.NONE) := by
  have hk := kids_of_op hn1
  rw [if_neg hnt] at hk
  refine operand_good small hmemo hkd hk (k := 1) (by show 1 < 2; decide) rfl ?_
  by_cases h0 : b0 = ssa_sym.sym.NONE
  · rw [if_pos h0] at hb ⊢; exact hb
  · rw [if_neg h0, if_neg hnt] at hb; rw [if_neg h0]; exact hb

/-! ### The row dispatcher

Named premises (P1 12-14 rulings): the meaning of the `LitC`, `Fresh` and load rows, and of the
`no_ovf` flag literal. Their frames (`Grows`) are proved here. -/

/-- The value part of `RowSound` on the rows whose node satisfies `P`. -/
def RowSem (lits : certcheck_word.Lits) (alive : Slice U32) (epoch : U32)
    (P : BeamcCore.Opt.ssa_sym.sym.Node → Prop) : Prop :=
  ∀ ar (memo : Slice (U32 × U32)) top r ar' n, ar.nodes.val[top.val]? = some n → P n →
    certcheck_word.row ar lits alive memo top epoch = ok (r, ar') → r ≠ ssa_sym.sym.NONE →
    (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) → KidsDone ar memo top → Good T E V ρ L ar' top r

/-- The flag literals `no_ovf` and `no_ovf_mul` read: the word add / sub / mul of the operands
does not overflow. -/
def NoOvfSem (lits : certcheck_word.Lits) : Prop :=
  (∀ ar ar' a b neg, certcheck_word.no_ovf ar lits a b neg = ok (true, ar') → Grows ar' T →
    BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits →
    (if neg then (ρ a.val).ssubOverflow (ρ b.val) else (ρ a.val).saddOverflow (ρ b.val)) = false ∧
    (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits →
      BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b)) ∧
  (∀ ar ar' a b, certcheck_word.no_ovf_mul ar lits a b = ok (true, ar') → Grows ar' T →
    BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits →
    BeamcProofs.Sim.mulOverflow64 (ρ a.val) (ρ b.val) = false ∧
    (BeamcProofs.RouteB.Cut.Word.LitsLive E T lits →
      BeamcProofs.RouteB.Cut.Word.LiveSub E T a ∧ BeamcProofs.RouteB.Cut.Word.LiveSub E T b))

def IsLitC : BeamcCore.Opt.ssa_sym.sym.Node → Prop
  | .LitC _ => True
  | _ => False

def IsFresh : BeamcCore.Opt.ssa_sym.sym.Node → Prop
  | .Fresh _ => True
  | _ => False

def IsLoadOp : BeamcCore.Opt.ssa_sym.sym.Node → Prop
  | .Op o _ _ => o.val = 7 ∨ o.val = 8 ∨ o.val = 9
  | _ => False

set_option maxHeartbeats 1600000 in
/-- **Every row of `wexpand` is sound** (`RowSound` for `Good`), given the named premises. -/
theorem row_sound (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {f' : BeamcCore.Opt.ssa.SsaFunction}
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f' V T E)
    {lits : certcheck_word.Lits} {alive : Slice U32} {epoch : U32}
    (hlits : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    (litc : @RowSem T E V ρ L lits alive epoch IsLitC) (fresh : @RowSem T E V ρ L lits alive epoch IsFresh)
    (load : @RowSem T E V ρ L lits alive epoch IsLoadOp) (novf : @NoOvfSem T E ρ lits)
    (vl : ∀ (y k : U32), T.nodes.val[y.val]? = some (.Val k) → L y.val → y ∈ alive.val → E.live y.val) :
    RowSound lits alive epoch (Good T E V ρ L) := by
  intro ar memo top r ar' h
  have hrow := h
  unfold certcheck_word.row at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn := BeamcProofs.CertCheck.ArenaOk.get_ok hn1
  have ovT : ∀ x : Arena, Grows x T → x.overflow = false := fun x h => not_overflow_of_grows h hovT
  cases n1 <;> try (dsimp only at h; exact none_row (Grows.refl _) h)
  case Val k =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Grows.refl _, fun hr _ _ => ?_⟩
    have al := alive_leaf_mem hi hr
    rcases alive_leaf_cases hi with rfl | rfl
    · exact row_val hp vs hn fun hT l => vl _ _ hT l al
    · exact absurd rfl hr
  case Fresh k =>
    dsimp only at h
    obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grows.refl _, fun hr hm hk => fresh _ _ _ _ _ _ hn trivial hrow hr hm hk⟩
  case LitC k =>
    dsimp only at h
    exact ⟨intern_grows h, fun hr hm hk => litc _ _ _ _ _ _ hn trivial hrow hr hm hk⟩
  case NilC =>
    dsimp only at h
    obtain ⟨g, gd⟩ := row_imm hp hovT (val_nilC hn) h
    exact ⟨g, fun _ _ _ => gd⟩
  case F64C b =>
    dsimp only at h
    obtain ⟨g, gd⟩ := row_imm hp hovT (val_f64C hn) h
    exact ⟨g, fun _ _ _ => gd⟩
  case I64C c =>
    dsimp only at h
    obtain ⟨k, hk, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hk; ok_inj hk
    obtain ⟨g, gd⟩ := row_imm hp hovT (val_i64C hk.symm hn) h
    exact ⟨g, fun _ _ _ => gd⟩
  case BoolC b =>
    dsimp only at h
    cases b
    · obtain ⟨g, gd⟩ := row_imm hp hovT (val_boolC (b := false) rfl hn) h
      exact ⟨g, fun _ _ _ => gd⟩
    · obtain ⟨g, gd⟩ := row_imm hp hovT (val_boolC (b := true) rfl hn) h
      exact ⟨g, fun _ _ _ => gd⟩
  case AtomC a =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hi; ok_inj hi; subst hi
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift] at hi2; ok_inj hi2; subst hi2
    obtain ⟨g, gd⟩ := row_imm hp hovT (val_atomC hn hi1) h
    exact ⟨g, fun _ _ _ => gd⟩
  case Int c =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [lift] at hi2; ok_inj hi2; subst hi2
        obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
        simp only [lift] at hi4; ok_inj hi4; subst hi4
        obtain ⟨g, gd⟩ := row_imm hp hovT (val_int hn hi hi1 ‹_› ‹_› hi3) h
        exact ⟨g, fun _ _ _ => gd⟩
      · exact none_row (Grows.refl _) h
    · exact none_row (Grows.refl _) h
  case Op o a0 b0 =>
    dsimp only at h
    obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    have A := fun hm hk => opnd_a (T := T) (E := E) (V := V) (ρ := ρ) (L := L) small hm hk hn1 ha
    have B := fun hnt hm hk => opnd_b (T := T) (E := E) (V := V) (ρ := ρ) (L := L) small hm hk hn1 hnt hb
    -- I64 arithmetic
    have arith : ∀ (neg : Bool) (k : Nat), ((k = 3 ∧ neg = false) ∨ (k = 19 ∧ neg = false) ∨
        (k = 4 ∧ neg = true) ∨ (k = 20 ∧ neg = true)) → o.val = k →
        ssa_sym.sym.Arena.add ar a b neg = ok (r, ar') →
        Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
          KidsDone ar memo top → Good T E V ρ L ar' top r) := by
      intro neg k hk ok h
      have hnt : ¬ o = ssa_sym.ssa.OP_TUPLE_GET := fun e => by
        rw [(op_iff c7).1 e] at ok
        rcases hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      refine ⟨add_grows h, fun _ hm hkd => ?_⟩
      exact row_i64arith hp small hovT hn (by rw [ok]; exact hk) (A hm hkd).1 (B hnt hm hkd).1 h
    by_cases t3 : o.val = 3
    · rw [if_pos ((op_iff c3).2 t3)] at h; exact arith false 3 (.inl ⟨rfl, rfl⟩) t3 h
    rw [if_neg (fun e => t3 ((op_iff c3).1 e))] at h
    by_cases t19 : o.val = 19
    · rw [if_pos ((op_iff c19).2 t19)] at h; exact arith false 19 (.inr (.inl ⟨rfl, rfl⟩)) t19 h
    rw [if_neg (fun e => t19 ((op_iff c19).1 e))] at h
    by_cases t4 : o.val = 4
    · rw [if_pos ((op_iff c4).2 t4)] at h; exact arith true 4 (.inr (.inr (.inl ⟨rfl, rfl⟩))) t4 h
    rw [if_neg (fun e => t4 ((op_iff c4).1 e))] at h
    by_cases t20 : o.val = 20
    · rw [if_pos ((op_iff c20).2 t20)] at h; exact arith true 20 (.inr (.inr (.inr ⟨rfl, rfl⟩))) t20 h
    rw [if_neg (fun e => t20 ((op_iff c20).1 e))] at h
    -- I64 mul
    have mul : ∀ (k : Nat), (k = 12 ∨ k = 21) → o.val = k →
        ssa_sym.sym.Arena.alu ar .Mul a b = ok (r, ar') →
        Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
          KidsDone ar memo top → Good T E V ρ L ar' top r) := by
      intro k hk ok h
      have hnt : ¬ o = ssa_sym.ssa.OP_TUPLE_GET := fun e => by
        rw [(op_iff c7).1 e] at ok
        rcases hk with rfl | rfl <;> omega
      refine ⟨(BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) h).1, fun _ hm hkd => ?_⟩
      exact row_i64mul hp small hovT hn (by rw [ok]; exact hk) (A hm hkd).1 (B hnt hm hkd).1 h
    by_cases t12 : o.val = 12
    · rw [if_pos ((op_iff c12).2 t12)] at h; exact mul 12 (.inl rfl) t12 h
    rw [if_neg (fun e => t12 ((op_iff c12).1 e))] at h
    by_cases t21 : o.val = 21
    · rw [if_pos ((op_iff c21).2 t21)] at h; exact mul 21 (.inr rfl) t21 h
    rw [if_neg (fun e => t21 ((op_iff c21).1 e))] at h
    -- term add / sub / mul
    have term : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (o.val = 1 ∧ P) ∨ (o.val = 2 ∧ ¬ P ∧ Q) ∨ (o.val = 13 ∧ ¬ P ∧ ¬ Q) →
        (do
          let (f, ar1) ← ssa_sym.sym.Arena.imm ar 15#u64
          let (b15, ar2) ← ssa_sym.sym.Arena.add ar1 b f true
          let (b1, ar3) ← certcheck_word.is_small ar2 lits a
          if b1 then
            let (b2, ar4) ← certcheck_word.is_small ar3 lits b
            if b2 then
              if P then
                let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 false
                if b3 then ssa_sym.sym.Arena.add ar5 a b15 false
                else ok (ssa_sym.sym.NONE, ar5)
              else if Q then
                let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 true
                if b3 then ssa_sym.sym.Arena.add ar5 a b15 true
                else ok (ssa_sym.sym.NONE, ar5)
              else
                let (a4, ar5) ← ssa_sym.sym.Arena.shift ar4 beamc_core.mach.ShiftOp.Sar a 4#u8
                let (b3, ar6) ← certcheck_word.no_ovf_mul ar5 lits a4 b15
                if b3 then
                  let (p, ar7) ← ssa_sym.sym.Arena.alu ar6 beamc_core.mach.AluOp.Mul a4 b15
                  ssa_sym.sym.Arena.alu ar7 beamc_core.mach.AluOp.Or p f
                else ok (ssa_sym.sym.NONE, ar6)
            else ok (ssa_sym.sym.NONE, ar4)
          else ok (ssa_sym.sym.NONE, ar3) : Result (U32 × Arena)) = ok (r, ar') →
        Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
          KidsDone ar memo top → Good T E V ρ L ar' top r) := by
      intro P Q _ _ ho h
      have hnt : ¬ o = ssa_sym.ssa.OP_TUPLE_GET := fun e => by
        rw [(op_iff c7).1 e] at ho
        rcases ho with ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ <;> omega
      obtain ⟨⟨f, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b15, ar2⟩, h15, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b1, ar3⟩, hsa, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g01 := (imm_val hp hovT hf).1
      have g12 : Grows ar1 ar2 := add_grows h15
      have g23 := (is_small_sound hp hovT hsa).1
      split at h
      case isFalse => exact none_row (g01.trans (g12.trans g23)) h
      rename_i hb1
      subst hb1
      obtain ⟨⟨b2, ar4⟩, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g34 := (is_small_sound hp hovT hsb).1
      split at h
      case isFalse => exact none_row (g01.trans (g12.trans (g23.trans g34))) h
      rename_i hb2
      subst hb2
      have g04 := g01.trans (g12.trans (g23.trans g34))
      have finAS : ∀ neg, ((o.val = 1 ∧ neg = false) ∨ (o.val = 2 ∧ neg = true)) →
          (do
            let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 neg
            if b3 then ssa_sym.sym.Arena.add ar5 a b15 neg
            else ok (ssa_sym.sym.NONE, ar5) : Result (U32 × Arena)) = ok (r, ar') →
          Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
            KidsDone ar memo top → Good T E V ρ L ar' top r) := by
        intro neg hneg h'
        obtain ⟨⟨b3, ar5⟩, hno, h'⟩ := (bind_eq_ok _ _ _).mp h'
        change (if _ then _ else _) = _ at h'
        have g45 := no_ovf_grows hno
        split at h'
        case isFalse => exact none_row (g04.trans g45) h'
        rename_i hb3
        subst hb3
        refine ⟨g04.trans (g45.trans (add_grows h')), fun _ hm hkd => ?_⟩
        obtain ⟨ga, na⟩ := A hm hkd
        obtain ⟨gb, nb⟩ := B hnt hm hkd
        exact (row_term hp small hovT vs hlits hn hneg ga gb na nb hf h15 hsa hsb g45
          (fun hg => (novf.1 _ _ _ _ _ hno hg hlits).1) h').2
      rcases ho with ⟨o1, hP⟩ | ⟨o2, hnP, hQ⟩ | ⟨o13, hnP, hnQ⟩
      · rw [if_pos hP] at h
        exact finAS false (.inl ⟨o1, rfl⟩) h
      · rw [if_neg hnP, if_pos hQ] at h
        exact finAS true (.inr ⟨o2, rfl⟩) h
      · rw [if_neg hnP, if_neg hnQ] at h
        obtain ⟨⟨a4, ar5⟩, hs4, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨b3, ar6⟩, hno, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if _ then _ else _) = _ at h
        have g45 := (shift4_sound hp hovT (.inl rfl) hs4).1
        have g56 := no_ovf_mul_grows hno
        split at h
        case isFalse => exact none_row (g04.trans (g45.trans g56)) h
        rename_i hb3
        subst hb3
        obtain ⟨⟨p, ar7⟩, hmul, hor⟩ := (bind_eq_ok _ _ _).mp h
        change ssa_sym.sym.Arena.alu ar7 .Or p f = ok (r, ar') at hor
        have g67 : Grows ar6 ar7 := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hmul).1
        have g7' : Grows ar7 ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hor).1
        refine ⟨g04.trans (g45.trans (g56.trans (g67.trans g7'))), fun _ hm hkd => ?_⟩
        obtain ⟨ga, na⟩ := A hm hkd
        obtain ⟨gb, nb⟩ := B hnt hm hkd
        exact (row_term_mul hp small hovT vs hlits hn o13 ga gb na nb hf h15 hsa hsb hs4 g56
          (fun hg => (novf.2 _ _ _ _ hno hg hlits).1) hmul hor).2
    by_cases t1 : o.val = 1
    · rw [if_pos ((op_iff c1).2 t1)] at h
      exact term _ _ (.inl ⟨t1, (op_iff c1).2 t1⟩) h
    rw [if_neg (fun e => t1 ((op_iff c1).1 e))] at h
    by_cases t2 : o.val = 2
    · rw [if_pos ((op_iff c2).2 t2)] at h
      exact term _ _ (.inr (.inl ⟨t2, fun e => t1 ((op_iff c1).1 e), (op_iff c2).2 t2⟩)) h
    rw [if_neg (fun e => t2 ((op_iff c2).1 e))] at h
    by_cases t13 : o.val = 13
    · rw [if_pos ((op_iff c13).2 t13)] at h
      exact term _ _ (.inr (.inr ⟨t13, fun e => t1 ((op_iff c1).1 e), fun e => t2 ((op_iff c2).1 e)⟩)) h
    rw [if_neg (fun e => t13 ((op_iff c13).1 e))] at h
    -- I64 compare
    have cmp : ∀ (c : beamc_core.mach.Cond) (k : Nat) (i0 : Nat),
        ((k = 5 ∧ c = .Eq ∧ i0 = 0) ∨ (k = 6 ∧ c = .Lt ∧ i0 = 2)) → o.val = k →
        (do
          let i ← ssa_sym.sym.cond_code c
          ssa_sym.sym.Arena.intern ar (BeamcCore.Opt.ssa_sym.sym.Node.SetCC i a b)
          : Result (U32 × Arena)) = ok (r, ar') →
        Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
          KidsDone ar memo top → Good T E V ρ L ar' top r) := by
      intro c k i0 hk ok h
      have hnt : ¬ o = ssa_sym.ssa.OP_TUPLE_GET := fun e => by
        rw [(op_iff c7).1 e] at ok
        rcases hk with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> omega
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      have hiv : i.val = i0 := by
        rcases hk with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
          (simp only [ssa_sym.sym.cond_code] at hi; ok_inj hi; subst hi; rfl)
      refine ⟨intern_grows h, fun _ hm hkd => ?_⟩
      refine row_i64cmp (c := c) hp hovT hn ?_ (A hm hkd).1 (B hnt hm hkd).1 h
      rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨ok, rfl, hiv⟩
      · exact .inr ⟨ok, rfl, hiv⟩
    by_cases t5 : o.val = 5
    · rw [if_pos ((op_iff c5).2 t5), if_pos ((op_iff c5).2 t5)] at h
      simp only [bind_ok] at h
      exact cmp .Eq 5 0 (.inl ⟨rfl, rfl, rfl⟩) t5 h
    rw [if_neg (fun e => t5 ((op_iff c5).1 e))] at h
    by_cases t6 : o.val = 6
    · rw [if_pos ((op_iff c6).2 t6), if_neg (fun e => t5 ((op_iff c5).1 e))] at h
      simp only [bind_ok] at h
      exact cmp .Lt 6 2 (.inr ⟨rfl, rfl, rfl⟩) t6 h
    rw [if_neg (fun e => t6 ((op_iff c6).1 e))] at h
    -- loads
    have loadG : ∀ k, (k = 7 ∨ k = 8 ∨ k = 9) → o.val = k → Grows ar ar' →
        Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
          KidsDone ar memo top → Good T E V ρ L ar' top r) :=
      fun k hk ok g => ⟨g, fun hr hm hkd => load _ _ _ _ _ _ hn (by show o.val = 7 ∨ o.val = 8 ∨ o.val = 9; omega) hrow hr hm hkd⟩
    by_cases t7 : o.val = 7
    · rw [if_pos ((op_iff c7).2 t7)] at h
      refine loadG 7 (.inl rfl) t7 ?_
      obtain ⟨n2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases n2 <;> try (dsimp only at h; ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _)
      case Int i =>
        dsimp only at h
        split at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨d, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
          try dsimp only at h
          obtain ⟨⟨addr, ar2⟩, had, h⟩ := (bind_eq_ok _ _ _).mp h
          change ssa_sym.sym.Arena.intern _ _ = _ at h
          exact (imm_val hp hovT hd).1.trans ((add_grows had).trans (intern_grows h))
        · ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
    rw [if_neg (fun e => t7 ((op_iff c7).1 e))] at h
    have consG : ∀ (k : Nat) (dd : Result U64), (k = 8 ∨ k = 9) → o.val = k →
        (do
          let d ← dd
          let (dd, ar1) ← ssa_sym.sym.Arena.imm ar d
          let (addr, ar2) ← ssa_sym.sym.Arena.add ar1 a dd false
          ssa_sym.sym.Arena.intern ar2 (BeamcCore.Opt.ssa_sym.sym.Node.Load addr epoch)
          : Result (U32 × Arena)) = ok (r, ar') →
        Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
          KidsDone ar memo top → Good T E V ρ L ar' top r) := by
      intro k dd hk ok h
      refine loadG k (by omega) ok ?_
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨d, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨addr, ar2⟩, had, h⟩ := (bind_eq_ok _ _ _).mp h
      change ssa_sym.sym.Arena.intern _ _ = _ at h
      exact (imm_val hp hovT hd).1.trans ((add_grows had).trans (intern_grows h))
    by_cases t8 : o.val = 8
    · rw [if_pos ((op_iff c8).2 t8)] at h
      exact consG 8 _ (.inl rfl) t8 h
    rw [if_neg (fun e => t8 ((op_iff c8).1 e))] at h
    by_cases t9 : o.val = 9
    · rw [if_pos ((op_iff c9).2 t9)] at h
      exact consG 9 _ (.inr rfl) t9 h
    rw [if_neg (fun e => t9 ((op_iff c9).1 e))] at h
    -- unbox
    by_cases t18 : o.val = 18
    · rw [if_pos ((op_iff c18).2 t18)] at h
      obtain ⟨⟨b1, ar1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g01 := (is_small_sound hp hovT hs).1
      split at h
      case isFalse => exact none_row g01 h
      rename_i hb1
      subst hb1
      refine ⟨g01.trans (shift4_sound hp hovT (.inl rfl) h).1, fun _ hm hkd => ?_⟩
      exact (row_unbox hp hovT hn t18 (A hm hkd).1 hs h).2
    rw [if_neg (fun e => t18 ((op_iff c18).1 e))] at h
    -- box
    by_cases t17 : o.val = 17
    · rw [if_pos ((op_iff c17).2 t17)] at h
      obtain ⟨⟨shl, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨⟨back, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨oc, hoc, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fits, hfits, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      obtain ⟨g01, s1⟩ := shift4_sound hp hovT (.inr rfl) h1
      obtain ⟨g12, s2⟩ := shift4_sound hp hovT (.inl rfl) h2
      have boxG : ∀ ar3 ar4 f, Grows ar2 ar3 →
          ssa_sym.sym.Arena.imm ar3 15#u64 = ok (f, ar4) →
          ssa_sym.sym.Arena.alu ar4 .Or shl f = ok (r, ar') →
          (Grows ar' T → (ρ a.val <<< 4).sshiftRight 4 = ρ a.val) →
          Grows ar ar' ∧ (r ≠ ssa_sym.sym.NONE → (∀ p ∈ memo.val, Good T E V ρ L ar p.1 p.2) →
            KidsDone ar memo top → Good T E V ρ L ar' top r) := by
        intro ar3 ar4 f g23 hf hal hk
        have hal' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) hal).1
        have g4 : Grows ar4 ar' := hal'
        refine ⟨g01.trans (g12.trans (g23.trans ((imm_val hp hovT hf).1.trans g4))),
          fun _ hm hkd => ?_⟩
        exact (row_box_of hp small hovT hn t17 (A hm hkd).1 h1 (g12.trans g23) hf hal hk).2
      split at h
      case isFalse hfl =>
        obtain ⟨⟨b1, ar3⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if _ then _ else _) = _ at h
        obtain ⟨g23, se⟩ := eq_lit_sound hp hovT he
        split at h
        case isFalse => exact none_row (g01.trans (g12.trans g23)) h
        rename_i hb1
        subst hb1
        obtain ⟨⟨f, ar4⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        change ssa_sym.sym.Arena.alu ar4 .Or shl f = ok (r, ar') at h
        have g4 : Grows ar4 ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) h).1
        refine boxG ar3 ar4 f g23 hf h (fun hg => ?_)
        have g3T : Grows ar3 T := ((imm_val hp hovT hf).1.trans g4).trans hg
        have e1 := se rfl g3T hlits
        have h2 := s2 (g23.trans g3T)
        rw [s1 (g12.trans (g23.trans g3T)), e1] at h2
        exact h2.symm
      case isTrue hft =>
        subst hft
        obtain ⟨⟨f, ar3⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        change ssa_sym.sym.Arena.alu ar3 .Or shl f = ok (r, ar') at h
        have g4 : Grows ar3 ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := ρ) h).1
        refine boxG ar2 ar3 f (Grows.refl _) hf h (fun hg => ?_)
        have g2T : Grows ar2 T := ((imm_val hp hovT hf).1.trans g4).trans hg
        cases oc with
        | none => simp at hfits
        | some c =>
          try dsimp only at hfits
          obtain ⟨i, hi, hfits⟩ := (bind_eq_ok _ _ _).mp hfits
          simp only [lift] at hi; ok_inj hi; subst hi
          obtain ⟨i1, hi1, hfits⟩ := (bind_eq_ok _ _ _).mp hfits
          obtain ⟨i2, hi2, hfits⟩ := (bind_eq_ok _ _ _).mp hfits
          split at hfits
          · obtain ⟨i3, hi3, hfits⟩ := (bind_eq_ok _ _ _).mp hfits
            simp only [lift] at hi3; ok_inj hi3; subst hi3
            ok_inj hfits
            exact box_keep hp g2T hoc hi1 hi2 ‹_› (of_decide_eq_true hfits)
          · simp at hfits
    rw [if_neg (fun e => t17 ((op_iff c17).1 e))] at h
    exact none_row (Grows.refl _) h


/-- **`wexpand` is sound** (B3, rule 9): an accepted expansion's word represents the value of the
expanded node over the path valuation, given the named premises (`LitC`, `Fresh`, the load rows,
the `no_ovf` flag literal) and the arena size bound. Liveness is the `LiveVals` argument of
`WexpandSound` (it replaced the false `AddLive`); `wexpandSoundThm` below packages this. -/
theorem wexpand_sound (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {f' : BeamcCore.Opt.ssa.SsaFunction}
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f' V T E)
    {lits : certcheck_word.Lits} {alive : Slice U32} {ep : U32}
    (hlits : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    (litc : @RowSem T E V ρ E.live lits alive ep IsLitC) (fresh : @RowSem T E V ρ E.live lits alive ep IsFresh)
    (load : @RowSem T E V ρ E.live lits alive ep IsLoadOp) (novf : @NoOvfSem T E ρ lits)
    :
    BeamcProofs.RouteB.Cut.Word.WexpandSound V E ρ T lits alive ep := by
  intro ar0 n work wn ar1 work1 h hwn pre ov1 hl v hv
  have hs := (wexpand_sound_of (lits := lits) (alive := alive) (epoch := ep) (Good := Good T E V ρ E.live)
    (fun _ _ _ _ g x => good_mono g x)
    (row_sound hp small hovT vs hlits litc fresh load novf fun _ _ _ l _ => l) h).2 hwn
  exact hs ⟨pre, fun e => by rw [ov1] at e; cases e⟩ hl v hv

/-- **A walk whose memo starts at a seed** (`wexpand_from`): if every seeded name's word represents its node's value
(`hseed`) and the alive nodes are live, an accepted expansion's word represents the node's value. It asks nothing of the
node's leaves: those below a seeded node were not read. -/
theorem wexpand_from_sound (hp : PathVal (wArena T) E ρ) (small : T.nodes.val.length ≤ 4294967295)
    (hovT : T.overflow = false) {f' : BeamcCore.Opt.ssa.SsaFunction}
    (vs : BeamcProofs.RouteB.Cut.Word.ValSem f' V T E)
    {lits : certcheck_word.Lits} {alive : Slice U32} {ep : U32} {seed : Slice (U32 × U32)}
    (hlits : BeamcProofs.RouteB.Cut.Word.LitsTrue ρ lits)
    (litc : @RowSem T E V ρ (fun _ => True) lits alive ep IsLitC)
    (fresh : @RowSem T E V ρ (fun _ => True) lits alive ep IsFresh)
    (load : @RowSem T E V ρ (fun _ => True) lits alive ep IsLoadOp) (novf : @NoOvfSem T E ρ lits)
    (hseed : ∀ p ∈ seed.val, ∀ v, BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V p.1.val = some v →
      LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (ρ p.2.val) v)
    (al : ∀ y ∈ alive.val, ∀ k, T.nodes.val[y.val]? = some (.Val k) → E.live y.val)
    {ar0 ar1 : Arena} {n wn : U32} {work work1 : U64}
    (h : certcheck_word.wexpand_from ar0 lits alive seed n ep work = ok (wn, ar1, work1))
    (hwn : wn ≠ ssa_sym.sym.NONE) (g : Grows ar1 T) {v : FullVal}
    (hv : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V n.val = some v) :
    LaneRepr E.view (BeamcProofs.SsaSym.valLane v) (ρ wn.val) v :=
  (wexpand_from_of (lits := lits) (alive := alive) (epoch := ep) (Good := Good T E V ρ fun _ => True)
    (fun _ _ _ _ g x => good_mono g x)
    (row_sound hp small hovT vs hlits litc fresh load novf fun y k hT _ ha => al y ha k hT)
    (fun p hp _ _ v hv => hseed p hp v hv) h).2 hwn g (fun _ _ _ _ => trivial) v hv

end Rows

/-! ## The frame of `wexpand` (no premises) -/

section Frame

theorem imm_grows' {ar ar' : Arena} {c : U64} {id : U32}
    (h : ssa_sym.sym.Arena.imm ar c = ok (id, ar')) : Grows ar ar' :=
  BeamcProofs.CertCheck.AddSound.imm_grows h

theorem is_small_grows {ar ar' : Arena} {lits : certcheck_word.Lits} {x : U32} {b : Bool}
    (h : certcheck_word.is_small ar lits x = ok (b, ar')) : Grows ar ar' := by
  unfold certcheck_word.is_small at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    dsimp only at h
    obtain ⟨⟨f, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨found, -, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h
    obtain ⟨-, rfl⟩ := h
    exact BeamcProofs.CertCheck.AddSound.imm_grows hf
  | some c =>
    dsimp only at h
    obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h
    obtain ⟨-, rfl⟩ := h
    exact Grows.refl _

theorem shift_grows {ar ar' : Arena} {op : beamc_core.mach.ShiftOp} {a r : U32} {amt : U8}
    (h : ssa_sym.sym.Arena.shift ar op a amt = ok (r, ar')) : Grows ar ar' := by
  unfold ssa_sym.sym.Arena.shift at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
  · obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases o with
    | none =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact intern_grows h
    | some x =>
      dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact BeamcProofs.CertCheck.AddSound.imm_grows h

theorem eq_lit_grows {ar ar' : Arena} {lits : certcheck_word.Lits} {a b : U32} {r : Bool}
    (h : certcheck_word.eq_lit ar lits a b = ok (r, ar')) : Grows ar ar' := by
  unfold certcheck_word.eq_lit at h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨x, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨y, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨nx, ar3⟩, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ny, ar4⟩, h4, h⟩ := (bind_eq_ok _ _ _).mp h
  have g : Grows ar ar4 :=
    (intern_grows h1).trans ((intern_grows h2).trans ((intern_grows h3).trans (intern_grows h4)))
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; exact g
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  ok_inj h; obtain ⟨-, rfl⟩ := h; exact g

theorem none_grows {ar0 ar ar' : Arena} {r : U32} (g : Grows ar0 ar)
    (h : (ok (ssa_sym.sym.NONE, ar) : Result (U32 × Arena)) = ok (r, ar')) : Grows ar0 ar' := by
  ok_inj h; obtain ⟨-, rfl⟩ := h; exact g

set_option maxHeartbeats 1600000 in
/-- **Every row grows the arena** (prefix, sticky overflow). -/
theorem row_grows {ar ar' : Arena} {lits : certcheck_word.Lits} {alive : Slice U32}
    {memo : Slice (U32 × U32)}
    {top r epoch : U32} (h : certcheck_word.row ar lits alive memo top epoch = ok (r, ar')) :
    Grows ar ar' := by
  unfold certcheck_word.row at h
  obtain ⟨n1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases n1 <;> try (dsimp only at h; exact none_grows (Grows.refl _) h)
  case Val k =>
    dsimp only at h; obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
  case Fresh k =>
    dsimp only at h; obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    ok_inj h; obtain ⟨-, rfl⟩ := h; exact Grows.refl _
  case LitC k => dsimp only at h; exact intern_grows h
  case NilC => dsimp only at h; exact BeamcProofs.CertCheck.AddSound.imm_grows h
  case F64C b => dsimp only at h; exact BeamcProofs.CertCheck.AddSound.imm_grows h
  case I64C c =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact BeamcProofs.CertCheck.AddSound.imm_grows h
  case BoolC b =>
    dsimp only at h
    cases b <;> exact BeamcProofs.CertCheck.AddSound.imm_grows h
  case AtomC a =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact BeamcProofs.CertCheck.AddSound.imm_grows h
  case Int c =>
    dsimp only at h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
        exact BeamcProofs.CertCheck.AddSound.imm_grows h
      · exact none_grows (Grows.refl _) h
    · exact none_grows (Grows.refl _) h
  case Op o a0 b0 =>
    dsimp only at h
    obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    -- every branch: split the `if`s, peel the binds, chain the frames
    by_cases e1 : o = ssa_sym.ssa.OP_ADD_I64
    · rw [if_pos e1] at h
      exact add_grows h
    rw [if_neg e1] at h
    by_cases e2 : o = ssa_sym.ssa.OP_ADD_I64_WRAP
    · rw [if_pos e2] at h
      exact add_grows h
    rw [if_neg e2] at h
    by_cases e3 : o = ssa_sym.ssa.OP_SUB_I64
    · rw [if_pos e3] at h
      exact add_grows h
    rw [if_neg e3] at h
    by_cases e4 : o = ssa_sym.ssa.OP_SUB_I64_WRAP
    · rw [if_pos e4] at h
      exact add_grows h
    rw [if_neg e4] at h
    by_cases e4m : o = ssa_sym.ssa.OP_MUL_I64
    · rw [if_pos e4m] at h
      exact (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1
    rw [if_neg e4m] at h
    by_cases e4mw : o = ssa_sym.ssa.OP_MUL_I64_WRAP
    · rw [if_pos e4mw] at h
      exact (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1
    rw [if_neg e4mw] at h
    have termG : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (do
          let (f, ar1) ← ssa_sym.sym.Arena.imm ar 15#u64
          let (b15, ar2) ← ssa_sym.sym.Arena.add ar1 b f true
          let (b1, ar3) ← certcheck_word.is_small ar2 lits a
          if b1 then
            let (b2, ar4) ← certcheck_word.is_small ar3 lits b
            if b2 then
              if P then
                let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 false
                if b3 then ssa_sym.sym.Arena.add ar5 a b15 false
                else ok (ssa_sym.sym.NONE, ar5)
              else if Q then
                let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 true
                if b3 then ssa_sym.sym.Arena.add ar5 a b15 true
                else ok (ssa_sym.sym.NONE, ar5)
              else
                let (a4, ar5) ← ssa_sym.sym.Arena.shift ar4 beamc_core.mach.ShiftOp.Sar a 4#u8
                let (b3, ar6) ← certcheck_word.no_ovf_mul ar5 lits a4 b15
                if b3 then
                  let (p, ar7) ← ssa_sym.sym.Arena.alu ar6 beamc_core.mach.AluOp.Mul a4 b15
                  ssa_sym.sym.Arena.alu ar7 beamc_core.mach.AluOp.Or p f
                else ok (ssa_sym.sym.NONE, ar6)
            else ok (ssa_sym.sym.NONE, ar4)
          else ok (ssa_sym.sym.NONE, ar3) : Result (U32 × Arena)) = ok (r, ar') → Grows ar ar' := by
      intro P Q _ _ h
      obtain ⟨⟨f, ar1⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b15, ar2⟩, h15, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨b1, ar3⟩, hsa, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g3 : Grows ar ar3 := (imm_grows' hf).trans
        ((add_grows h15).trans (is_small_grows hsa))
      split at h
      case isFalse => exact none_grows g3 h
      obtain ⟨⟨b2, ar4⟩, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g4 := g3.trans (is_small_grows hsb)
      split at h
      case isFalse => exact none_grows g4 h
      have fin : ∀ neg, (do
          let (b3, ar5) ← certcheck_word.no_ovf ar4 lits a b15 neg
          if b3 then ssa_sym.sym.Arena.add ar5 a b15 neg
          else ok (ssa_sym.sym.NONE, ar5) : Result (U32 × Arena)) = ok (r, ar') → Grows ar ar' := by
        intro neg h
        obtain ⟨⟨b3, ar5⟩, hno, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if _ then _ else _) = _ at h
        have g5 := g4.trans (no_ovf_grows hno)
        split at h
        · exact g5.trans (add_grows h)
        · exact none_grows g5 h
      split at h
      · exact fin false h
      · split at h
        · exact fin true h
        · obtain ⟨⟨a4, ar5⟩, hs4, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨b3, ar6⟩, hno, h⟩ := (bind_eq_ok _ _ _).mp h
          change (if _ then _ else _) = _ at h
          have g6 := g4.trans ((shift_grows hs4).trans (no_ovf_mul_grows hno))
          split at h
          · obtain ⟨⟨p, ar7⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
            have ga7 : Grows ar6 ar7 := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) hp).1
            change ssa_sym.sym.Arena.alu ar7 .Or p f = ok (r, ar') at h
            have ga' : Grows ar7 ar' := (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1
            exact g6.trans (ga7.trans ga')
          · exact none_grows g6 h
    by_cases e5 : o = ssa_sym.ssa.OP_ADD_TERM
    · rw [if_pos e5] at h
      exact termG _ _ h
    rw [if_neg e5] at h
    by_cases e6 : o = ssa_sym.ssa.OP_SUB_TERM
    · rw [if_pos e6] at h
      exact termG _ _ h
    rw [if_neg e6] at h
    by_cases e6m : o = ssa_sym.ssa.OP_MUL_TERM
    · rw [if_pos e6m] at h
      exact termG _ _ h
    rw [if_neg e6m] at h
    by_cases e7 : o = ssa_sym.ssa.OP_EQ_I64
    · rw [if_pos e7] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact intern_grows h
    rw [if_neg e7] at h
    by_cases e8 : o = ssa_sym.ssa.OP_LT_I64
    · rw [if_pos e8] at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      exact intern_grows h
    rw [if_neg e8] at h
    have loadG : ∀ (dd : Result U64),
        (do
          let d ← dd
          let (dd, ar1) ← ssa_sym.sym.Arena.imm ar d
          let (addr, ar2) ← ssa_sym.sym.Arena.add ar1 a dd false
          ssa_sym.sym.Arena.intern ar2 (BeamcCore.Opt.ssa_sym.sym.Node.Load addr epoch)
          : Result (U32 × Arena)) = ok (r, ar') → Grows ar ar' := by
      intro dd h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨d, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨addr, ar2⟩, had, h⟩ := (bind_eq_ok _ _ _).mp h
      change ssa_sym.sym.Arena.intern _ _ = _ at h
      exact (imm_grows' hd).trans ((add_grows had).trans (intern_grows h))
    by_cases e9 : o = ssa_sym.ssa.OP_TUPLE_GET
    · rw [if_pos e9] at h
      obtain ⟨n2, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases n2 <;> try (dsimp only at h; exact none_grows (Grows.refl _) h)
      case Int i =>
        dsimp only at h
        split at h
        · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨d, ar1⟩, hd, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨addr, ar2⟩, had, h⟩ := (bind_eq_ok _ _ _).mp h
          change ssa_sym.sym.Arena.intern _ _ = _ at h
          exact (imm_grows' hd).trans
            ((add_grows had).trans (intern_grows h))
        · exact none_grows (Grows.refl _) h
    rw [if_neg e9] at h
    by_cases e10 : o = ssa_sym.ssa.OP_CONS_HEAD
    · rw [if_pos e10] at h
      exact loadG _ h
    rw [if_neg e10] at h
    by_cases e11 : o = ssa_sym.ssa.OP_CONS_TAIL
    · rw [if_pos e11] at h
      exact loadG _ h
    rw [if_neg e11] at h
    by_cases e12 : o = ssa_sym.ssa.OP_UNBOX_I64
    · rw [if_pos e12] at h
      obtain ⟨⟨b1, ar1⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      split at h
      · exact (is_small_grows hs).trans (shift_grows h)
      · exact none_grows (is_small_grows hs) h
    rw [if_neg e12] at h
    by_cases e13 : o = ssa_sym.ssa.OP_BOX_I64
    · rw [if_pos e13] at h
      obtain ⟨⟨shl, ar1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨back, ar2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨oc, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨fits, -, h⟩ := (bind_eq_ok _ _ _).mp h
      change (if _ then _ else _) = _ at h
      have g2 : Grows ar ar2 := (shift_grows h1).trans (shift_grows h2)
      split at h
      · obtain ⟨⟨f, ar3⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
        change ssa_sym.sym.Arena.alu ar3 .Or shl f = ok (r, ar') at h
        exact g2.trans ((imm_grows' hf).trans
          (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1)
      · obtain ⟨⟨b1, ar3⟩, he, h⟩ := (bind_eq_ok _ _ _).mp h
        change (if _ then _ else _) = _ at h
        have g3 := g2.trans (eq_lit_grows he)
        split at h
        · obtain ⟨⟨f, ar4⟩, hf, h⟩ := (bind_eq_ok _ _ _).mp h
          change ssa_sym.sym.Arena.alu ar4 .Or shl f = ok (r, ar') at h
          exact g3.trans ((imm_grows' hf).trans
            (BeamcProofs.CertCheck.AddSound.alu_sound (ρ := fun _ => 0#64) h).1)
        · exact none_grows g3 h
    rw [if_neg e13] at h
    exact none_grows (Grows.refl _) h

/-- `wexpand_from` only appends to the arena and keeps `overflow` set. -/
theorem wexpand_from_grows {ar0 ar1 : Arena} {lits : certcheck_word.Lits} {alive : Slice U32}
    {seed : Slice (U32 × U32)} {n ep wn : U32} {work work1 : U64}
    (h : certcheck_word.wexpand_from ar0 lits alive seed n ep work = ok (wn, ar1, work1)) : Grows ar0 ar1 :=
  (wexpand_from_of (lits := lits) (alive := alive) (epoch := ep) (Good := fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => ⟨row_grows h, fun _ _ _ => trivial⟩) (fun _ _ => trivial) h).1

/-- **`WexpandFrameThm`**: `wexpand` only appends to the arena and keeps `overflow` set. -/
theorem wexpandFrameThm : BeamcProofs.RouteB.Cut.Word.WexpandFrameThm := by
  intro ar0 lits alive n ep work wn ar1 work1 h
  exact (wexpand_sound_of (lits := lits) (alive := alive) (epoch := ep) (Good := fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => ⟨row_grows h, fun _ _ _ => trivial⟩) h).1

end Frame

/-- **The side facts of one run** that `wexpand_sound` rests on, for the run's arena `T`,
environment `E`, valuation `ρ`, literals `lits` and epoch `ep` (`SideT`; P1 12-14 / 12-15 rulings;
lead 12-19 00:26: stated per run, never over every arena / environment). Their owners:
* `RowSem IsLitC`: LIT-VALUE-FROM-VERIFY, B3 (the object at the literal symbol represents the
  value);
* `RowSem IsFresh`: V2's effect correspondence (`E.fresh`'s word represents V's effect result;
  paired barrier results are `Val(dst)` since #1616);
* `RowSem IsLoadOp` (`TUPLE_GET`, `CONS_HEAD`, `CONS_TAIL`): from this run's `ViewAgreesYoung` /
  `ViewAgreesOld` (V2 / L1; the same source as TYPESET-RUN);
* `NoOvfSem`: V2's `Walk.opaqueFlagsCond_add` / `_sub` (B3 discharges it).

All four are proved for a run (`SideOf.wexpandSideAt_of`). `RunOk.Ok` does not carry them: a rule's
user supplies them for the run (for `lits_at ps ep` and for `pre`), by `EpochOk.run`; the use for a
decision is `justifiesFails_ok` (`JustifiesSound.lean`). Since `Good` asks
`LiveVals` of the expanded node (not `LiveSub` of the result word), the `LitC` and `Fresh` rows get
no liveness at all: their owners prove them from the environment correspondence (`E.literal` /
`E.fresh` against `V`), not from `PathVal.value`.

The arena bound `T.nodes.length ≤ 2^32-1` is not among them: it is the run's `ArenaWF` (the second
conjunct of `RunOk.Ok`). Liveness is not among them either: the former `AddLive` was false as
stated (cancellation) and is gone; `wexpand_sound` takes the value-side `LiveVals` of the expanded
node (P1 12-15 04:27), which a rule obtains from its literals' `LiveSub` and `value_leaves_kept`
(V1b) through `vlkLive`. -/
def WexpandSideAt (_f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) (E : WEnv)
    (ρ : Nat → BitVec 64) (T : Arena) (lits : certcheck_word.Lits) (alive : Slice U32) (ep : U32) : Prop :=
  @RowSem T E V ρ E.live lits alive ep IsLitC ∧ @RowSem T E V ρ E.live lits alive ep IsFresh ∧
    @RowSem T E V ρ E.live lits alive ep IsLoadOp ∧ @NoOvfSem T E ρ lits

/-- **`wexpand` is sound for every run, under that run's side facts and `ArenaWF`** (no liveness
premise: `LiveVals` is an argument of `WexpandSound` itself). Closes WEXPAND-ADD-LIVE. -/
theorem wexpandSoundThm : BeamcProofs.RouteB.Cut.Word.WexpandSoundThm WexpandSideAt := by
  intro f V E ρ T lits alive ep hov hp hep vs hl hawf hside
  obtain ⟨litc, fresh, load, novf⟩ := hside
  exact wexpand_sound hp hawf.2 hov vs hl litc fresh load novf

/-- The `no_ovf` flag literal's meaning is one of the run's side facts. -/
theorem WexpandSideAt.noOvf {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {E : WEnv} {ρ : Nat → BitVec 64} {T : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {ep : U32}
    (h : WexpandSideAt f V E ρ T lits alive ep) : @NoOvfSem T E ρ lits :=
  h.2.2.2

end BeamcProofs.RouteB.Cut.Wexpand
