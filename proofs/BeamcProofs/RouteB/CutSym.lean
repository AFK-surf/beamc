import BeamcProofs.RouteB.CutValExpr
import BeamcProofs.SsaSym.Arena

/-!
# ⑤ `⟦ValExpr⟧` at E⁺ locations (SsaSsa side, no facts)

The small checker (`certcheck::denote`, P1 `feat/p1-checker`; E⁺ draft r1 §3.1) instantiates a
cut contract by turning every `eqs` entry `(v, e)` of the start cut into an arena symbol over
`f`'s symbols, and re-proves the end cut's entries by comparing symbols. This file is the
`⟦ValExpr⟧` component of `StepsSound`:

* `instSym`: the checker's instantiation, as a function of the arena. `f`'s symbol of a value
  (`f_sym`: walk env, copy root, constant, available value) and of a constant (`konst_sym`)
  are parameters (`Producer`), each with the soundness its owner proves (rows: LV ①; copies and
  constants: their own lemmas).
* `instSym_sound`: the symbol denotes `e.denote c` (`CutValExpr.lean`) in the extended arena,
  which stays well formed and extends the old one.
* `EqsHold`: the contract's meaning, `g`'s value `v` is `⟦invExpr v⟧` of `f`'s state (an
  absent entry is `val v`, as `inv_sym`). `eqs_start` gives the instantiated symbol's
  denotation from it (also through a sound normaliser, r1 "on the normal form"), `eqs_end`
  gives it back from equal symbols at the path end.

`matchCtx` entries are related through the process (`CutMatchCtx.lean`), not by value: they
are outside `ValExpr.byValue` and instantiate to no symbol here.

Rust difference (proposed to P1): `denote_pure` interns `Op(op, NONE, b)` when a pure node's
first leaf is `Absent`, which breaks `Arena.WF` (operands are earlier nodes). The model treats
an absent first leaf as a bad node (`NONE`), as every node the engines emit has one.
-/

namespace BeamcProofs.RouteB.Cut

open Spec FullMachine SsaSym

variable {E : Env}

/-! ## Symbols that denote what they should -/

/-- Symbol `s` of `ar` stands for `x`: unless it is `NONE` (no symbol), it is a node of the
arena denoting `x`. -/
def Sound (ar : Arena) (E : Env) (s : Nat) (x : Option FullVal) : Prop :=
  s ≠ NONE → s < ar.length ∧ denote ar E s = x

theorem Sound.mono {ar ar' : Arena} (pre : ar <+: ar') {s : Nat} {x : Option FullVal}
    (h : Sound ar E s x) : Sound ar' E s x := by
  intro ns
  obtain ⟨lt, d⟩ := h ns
  exact ⟨Nat.lt_of_lt_of_le lt pre.length_le, by rw [denote_prefix E pre s lt, d]⟩

theorem Sound.none (ar : Arena) (E : Env) (x : Option FullVal) : Sound ar E NONE x :=
  fun h => absurd rfl h

/-- A symbol producer threading the arena (`f_sym`, `konst_sym`): it only appends, keeps the
arena well formed, and on every arena extending its `base` (where the symbols it reads, such as
the path environment's, live) its symbol of `u` stands for `meaning u`. -/
structure Producer (E : Env) (meaning : Nat → Option FullVal) where
  base : Arena
  run : Arena → Nat → Arena × Nat
  pre : ∀ ar u, ar <+: (run ar u).1
  wf : ∀ ar u, ar.WF → (run ar u).1.WF
  sound : ∀ (ar : Arena) u, base <+: ar → ar.WF → Sound (run ar u).1 E (run ar u).2 (meaning u)

/-! ## Interning -/

theorem intern_wf {ar : Arena} (wf : ar.WF) {n : Node}
    (hn : ∀ o a b, (n = .op o a b ∨ n = .fails o a b) → a < ar.length ∧ (b = NONE ∨ b < ar.length)) :
    (ar.intern n).1.WF := by
  unfold Arena.intern
  split
  · exact wf
  · intro j o a b h
    by_cases inside : j < ar.length
    · rw [List.getElem?_append_left inside] at h
      exact wf j o a b h
    · have hj : j = ar.length := by
        rcases h with h | h <;>
        · have := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_append, List.length_singleton] at this
          omega
      subst hj
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact hn o a b h

theorem intern_lt (ar : Arena) (n : Node) : (ar.intern n).2 < (ar.intern n).1.length :=
  (List.getElem?_eq_some_iff.mp (intern_get ar n)).1

/-- The denotation of an interned operation node: its operands' values through `evalOp`. -/
theorem denote_intern_op {ar : Arena} (wf : ar.WF) {o a b : Nat} (ha : a < ar.length)
    (hb : b = NONE ∨ b < ar.length) :
    denote (ar.intern (.op o a b)).1 E (ar.intern (.op o a b)).2 =
      match denote ar E a with
      | none => none
      | some va =>
        if b = NONE then evalOp o va none
        else match denote ar E b with
          | none => none
          | some vb => evalOp o va (some vb) := by
  have wf' := intern_wf wf (n := .op o a b) (by
    intro o' a' b' h
    rcases h with h | h <;> simp only [Node.op.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨ha, hb⟩)
  have get := intern_get ar (.op o a b)
  have pre := intern_prefix ar (.op o a b)
  obtain ⟨has, hbs⟩ := wf' _ o a b (Or.inl get)
  rw [denote.eq_def, get]
  dsimp only
  rw [if_pos has, denote_prefix E pre a ha]
  cases denote ar E a with
  | none => rfl
  | some va =>
    dsimp only
    by_cases hbn : b = NONE
    · rw [if_pos hbn, if_pos hbn]
    · rw [if_neg hbn, if_neg hbn, if_pos (hbs.resolve_left hbn),
        denote_prefix E pre b (hb.resolve_left hbn)]
      rfl

theorem denote_intern_int (ar : Arena) (k : Int) :
    denote (ar.intern (.int k)).1 E (ar.intern (.int k)).2 = some (.int k) := by
  rw [denote.eq_def, intern_get]

theorem intern_wf_int {ar : Arena} (wf : ar.WF) (k : Int) : (ar.intern (.int k)).1.WF :=
  intern_wf wf (by intro o a b h; rcases h with h | h <;> cases h)

theorem intern_wf_op {ar : Arena} (wf : ar.WF) {o a b : Nat} (ha : a < ar.length)
    (hb : b = NONE ∨ b < ar.length) : (ar.intern (.op o a b)).1.WF :=
  intern_wf wf (by
    intro o' a' b' h
    rcases h with h | h <;> simp only [Node.op.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨ha, hb⟩)

/-! ## The checker's instantiation (`certcheck::denote`) -/

section Inst

variable {σF const : Nat → Option FullVal} (fs : Producer E σF) (ks : Producer E const)

/-- `unary`: `Op(op, f_sym u, NONE)`, or no symbol. -/
def unarySym (op : Nat) (ar : Arena) (u : Nat) : Arena × Nat :=
  let r := fs.run ar u
  if r.2 = NONE then (r.1, NONE) else r.1.intern (.op op r.2 NONE)

/-- `ValExpr::TupleField(u, k)`: `Op(TUPLE_GET, f_sym u, Int k)`. -/
def tupleSym (ar : Arena) (u k : Nat) : Arena × Nat :=
  let r := fs.run ar u
  if r.2 = NONE then (r.1, NONE)
  else
    let i := r.1.intern (.int k)
    i.1.intern (.op OP_TUPLE_GET r.2 i.2)

/-- `leaf_sym`. -/
def leafSym (built : List Nat) (ar : Arena) : Leaf → Arena × Nat
  | .fval u => fs.run ar u
  | .node k => (ar, built.getD k NONE)
  | .int i => ar.intern (.int i)
  | .absent => (ar, NONE)

/-- One node of `denote_pure`'s loop (an absent first leaf is bad, see the module note). -/
def pureStep (st : Arena × List Nat) (p : PureNode) : Arena × List Nat :=
  let a := leafSym fs st.2 st.1 p.a
  let b := leafSym fs st.2 a.1 p.b
  if a.2 = NONE ∨ (b.2 = NONE ∧ p.b ≠ .absent) then (b.1, st.2 ++ [NONE])
  else
    let s := b.1.intern (.op p.op a.2 b.2)
    (s.1, st.2 ++ [s.2])

/-- `denote_pure`: build nodes `0 ..= n` in order, return node `n`'s symbol. -/
def pureSym (nodes : List PureNode) (ar : Arena) (n : Nat) : Arena × Nat :=
  if n < nodes.length then
    let r := (nodes.take (n + 1)).foldl (pureStep fs) (ar, [])
    (r.1, r.2.getD n NONE)
  else (ar, NONE)

/-- `certcheck::denote` on the by-value expressions (`matchCtx`: no symbol here). -/
def instSym (nodes : List PureNode) (ar : Arena) : ValExpr → Arena × Nat
  | .val u => fs.run ar u
  | .const u => ks.run ar u
  | .unboxI64 u => unarySym fs OP_UNBOX_I64 ar u
  | .boxI64 u => unarySym fs OP_BOX_I64 ar u
  | .unboxF64 u => unarySym fs OP_FLOAT_UNBOX ar u
  | .boxF64 u => unarySym fs OP_FLOAT_BOX ar u
  | .tupleField u k => tupleSym fs ar u k
  | .pure n => pureSym fs nodes ar n
  | .matchCtx _ => (ar, NONE)

/-! ### Single operations -/

theorem evalOp_unbox (x : FullVal) : evalOp OP_UNBOX_I64 x none = unboxI64Val x := by
  cases x <;> simp only [evalOp, opRow, OP_UNBOX_I64, pureEval, unboxI64Val]
  case int n => by_cases r : fixMin ≤ n ∧ n ≤ fixMax <;> simp [r]

theorem evalOp_box (x : FullVal) : evalOp OP_BOX_I64 x none = boxI64Val x := by
  cases x <;> rfl

theorem evalOp_funbox (x : FullVal) : evalOp OP_FLOAT_UNBOX x none = unboxF64Val x := by
  cases x <;> rfl

theorem evalOp_fbox (x : FullVal) : evalOp OP_FLOAT_BOX x none = boxF64Val x := by
  cases x <;> rfl

theorem evalOp_tupleGet (x : FullVal) (k : Nat) :
    evalOp OP_TUPLE_GET x (some (.int k)) = tupleFieldVal k x := by
  cases x <;> simp only [evalOp, opRow, OP_TUPLE_GET, pureEval, tupleFieldVal]
  all_goals simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast]
  all_goals try rfl
  case tuple es => cases es[k]? <;> rfl

/-- What a `unary` symbol stands for, given the meaning `g` of the operation on values. -/
theorem unarySym_sound {op : Nat} {g : FullVal → Option FullVal}
    (hg : ∀ x, evalOp op x none = g x) {ar : Arena} (hb : fs.base <+: ar) (wf : ar.WF) (u : Nat)
    (fits : (unarySym fs op ar u).1.length ≤ NONE) :
    (unarySym fs op ar u).1.WF ∧ ar <+: (unarySym fs op ar u).1 ∧
      Sound (unarySym fs op ar u).1 E (unarySym fs op ar u).2 (σF u >>= g) := by
  unfold unarySym
  have wf1 := fs.wf ar u wf
  have pre1 := fs.pre ar u
  by_cases h : (fs.run ar u).2 = NONE
  · simp only [h, if_true]
    exact ⟨wf1, pre1, Sound.none _ _ _⟩
  · simp only [h, if_false] at fits ⊢
    obtain ⟨lt, d⟩ := fs.sound ar u hb wf h
    refine ⟨intern_wf_op wf1 lt (Or.inl rfl),
      pre1.trans (intern_prefix _ _), fun _ => ⟨intern_lt _ _, ?_⟩⟩
    rw [denote_intern_op wf1 lt (Or.inl rfl), d]
    cases σF u with
    | none => rfl
    | some x => simp only [if_true, hg]; rfl

theorem tupleSym_sound {ar : Arena} (hb : fs.base <+: ar) (wf : ar.WF) (u k : Nat)
    (fits : (tupleSym fs ar u k).1.length ≤ NONE) :
    (tupleSym fs ar u k).1.WF ∧ ar <+: (tupleSym fs ar u k).1 ∧
      Sound (tupleSym fs ar u k).1 E (tupleSym fs ar u k).2 (σF u >>= tupleFieldVal k) := by
  unfold tupleSym at fits ⊢
  have wf1 := fs.wf ar u wf
  have pre1 := fs.pre ar u
  by_cases h : (fs.run ar u).2 = NONE
  · simp only [h, if_true]
    exact ⟨wf1, pre1, Sound.none _ _ _⟩
  · simp only [h, if_false] at fits ⊢
    obtain ⟨lt, d⟩ := fs.sound ar u hb wf h
    set ar1 := (fs.run ar u).1
    set i := ar1.intern (.int (k : Int))
    have wf2 : i.1.WF := intern_wf_int wf1 _
    have pre2 : ar1 <+: i.1 := intern_prefix _ _
    have lt' : (fs.run ar u).2 < i.1.length := Nat.lt_of_lt_of_le lt pre2.length_le
    have ilt : i.2 < i.1.length := intern_lt _ _
    have pre3 := intern_prefix i.1 (.op OP_TUPLE_GET (fs.run ar u).2 i.2)
    have ine : i.2 ≠ NONE := by
      have := pre3.length_le
      intro e; rw [e] at ilt; omega
    refine ⟨intern_wf_op wf2 lt' (Or.inr ilt), pre1.trans (pre2.trans pre3),
      fun _ => ⟨intern_lt _ _, ?_⟩⟩
    rw [denote_intern_op wf2 lt' (Or.inr ilt), denote_prefix E pre2 _ lt, d]
    cases σF u with
    | none => rfl
    | some x =>
      have hi : denote i.1 E i.2 = some (.int (k : Int)) := denote_intern_int ar1 _
      simp only [if_neg ine, hi, evalOp_tupleGet]
      rfl

/-! ### Pure nodes -/

/-- What leaf `l` of node `n` stands for, as `pureDenote` reads it. -/
def leafMeaning (nodes : List PureNode) (n : Nat) : Leaf → Option FullVal
  | .fval v => σF v
  | .int i => some (.int i)
  | .absent => none
  | .node m => if m < n then pureDenote σF nodes m else none

/-- The loop invariant of `pureStep`: the arena is well formed and extends the start, and
every built symbol stands for its node. -/
def Built (nodes : List PureNode) (ar0 : Arena) (st : Arena × List Nat) : Prop :=
  st.1.WF ∧ ar0 <+: st.1 ∧ ∀ k (hk : k < st.2.length), Sound st.1 E st.2[k] (pureDenote σF nodes k)

theorem leafSym_sound {nodes : List PureNode} {n : Nat} {ar : Arena} {built : List Nat}
    (hbase : fs.base <+: ar) (wf : ar.WF) (len : built.length = n)
    (hb : ∀ k (hk : k < built.length), Sound ar E built[k] (pureDenote σF nodes k)) (l : Leaf) :
    (leafSym fs built ar l).1.WF ∧ ar <+: (leafSym fs built ar l).1 ∧
      Sound (leafSym fs built ar l).1 E (leafSym fs built ar l).2
        (leafMeaning (σF := σF) nodes n l) := by
  cases l with
  | fval u => exact ⟨fs.wf ar u wf, fs.pre ar u, fs.sound ar u hbase wf⟩
  | int i =>
    exact ⟨intern_wf_int wf i, intern_prefix _ _,
      fun _ => ⟨intern_lt _ _, denote_intern_int ar i⟩⟩
  | absent => exact ⟨wf, List.prefix_refl _, Sound.none _ _ _⟩
  | node m =>
    refine ⟨wf, List.prefix_refl _, ?_⟩
    simp only [leafSym, leafMeaning, List.getD_eq_getElem?_getD]
    by_cases hm : m < built.length
    · rw [List.getElem?_eq_getElem hm, Option.getD_some, if_pos (len ▸ hm)]
      exact hb m hm
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hm), Option.getD_none]
      exact Sound.none _ _ _

/-- `pureDenote`'s leaf reading (`none`: an absent leaf). -/
def pureLeaf (nodes : List PureNode) (n : Nat) : Leaf → Option (Option FullVal)
  | .fval v => some (σF v)
  | .int i => some (some (.int i))
  | .absent => none
  | .node m => if m < n then some (pureDenote σF nodes m) else some none

theorem pureLeaf_of_ne_absent (nodes : List PureNode) (n : Nat) {l : Leaf} (h : l ≠ .absent) :
    pureLeaf (σF := σF) nodes n l = some (leafMeaning (σF := σF) nodes n l) := by
  cases l with
  | absent => exact absurd rfl h
  | node m => simp only [pureLeaf, leafMeaning]; split <;> rfl
  | _ => rfl

/-- `pureDenote` of node `n` from its leaves. -/
theorem pureDenote_eq (nodes : List PureNode) {n : Nat} {p : PureNode} (hp : nodes[n]? = some p) :
    pureDenote σF nodes n =
      match pureLeaf (σF := σF) nodes n p.a with
      | some (some a) =>
        match p.b with
        | .absent => evalOp p.op a none
        | b =>
          match pureLeaf (σF := σF) nodes n b with
          | some (some vb) => evalOp p.op a (some vb)
          | _ => none
      | _ => none := by
  rw [pureDenote, hp]
  rfl

theorem pureStep_built {nodes : List PureNode} {ar0 : Arena} {st : Arena × List Nat}
    (hbase : fs.base <+: ar0) (inv : Built (E := E) (σF := σF) nodes ar0 st) {p : PureNode}
    (hp : nodes[st.2.length]? = some p) :
    Built (E := E) (σF := σF) nodes ar0 (pureStep fs st p) := by
  obtain ⟨wf, pre, hb⟩ := inv
  set n := st.2.length
  obtain ⟨wfa, prea, sa⟩ := leafSym_sound fs (hbase.trans pre) wf rfl hb p.a
  have hb' : ∀ k (hk : k < st.2.length),
      Sound (leafSym fs st.2 st.1 p.a).1 E st.2[k] (pureDenote σF nodes k) :=
    fun k hk => (hb k hk).mono prea
  obtain ⟨wfb, preb, sb⟩ := leafSym_sound fs ((hbase.trans pre).trans prea) wfa rfl hb' p.b
  have old : ∀ ar', (leafSym fs st.2 (leafSym fs st.2 st.1 p.a).1 p.b).1 <+: ar' →
      ∀ k (hk : k < (st.2 ++ [0]).length) (hk' : k < st.2.length),
        Sound ar' E st.2[k] (pureDenote σF nodes k) :=
    fun ar' pr k _ hk' => ((hb' k hk').mono preb).mono pr
  unfold pureStep
  dsimp only
  split
  · rename_i bad
    refine ⟨wfb, pre.trans (prea.trans preb), fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hk' : k < st.2.length
    · rw [List.getElem_append_left hk']
      exact ((hb' k hk').mono preb)
    · have : k = st.2.length := by omega
      subst this
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact Sound.none _ _ _
  · rename_i good
    simp only [not_or, not_and, not_not] at good
    obtain ⟨an, bn⟩ := good
    set A := leafSym fs st.2 st.1 p.a
    set B := leafSym fs st.2 A.1 p.b
    obtain ⟨alt, ad⟩ := sa an
    have alt' : A.2 < B.1.length := Nat.lt_of_lt_of_le alt preb.length_le
    have hbo : B.2 = NONE ∨ B.2 < B.1.length := by
      by_cases e : B.2 = NONE
      · exact Or.inl e
      · exact Or.inr (sb e).1
    have pre3 := intern_prefix B.1 (.op p.op A.2 B.2)
    refine ⟨intern_wf_op wfb alt' hbo, pre.trans (prea.trans (preb.trans pre3)), fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hk' : k < st.2.length
    · rw [List.getElem_append_left hk']
      exact ((hb' k hk').mono preb).mono pre3
    · have : k = st.2.length := by omega
      subst this
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      intro _
      refine ⟨intern_lt _ _, ?_⟩
      rw [denote_intern_op wfb alt' hbo, denote_prefix E preb _ alt, ad, pureDenote_eq nodes hp]
      -- the first leaf is not absent (it has a symbol)
      have pa : p.a ≠ .absent := by
        intro e; apply an; show (leafSym fs st.2 st.1 p.a).2 = NONE; rw [e]; rfl
      rw [pureLeaf_of_ne_absent nodes _ pa]
      generalize leafMeaning (σF := σF) nodes n p.a = ma
      cases ma with
      | none => rfl
      | some va =>
        dsimp only
        by_cases hbe : p.b = .absent
        · have : B.2 = NONE := by show (leafSym fs st.2 A.1 p.b).2 = NONE; rw [hbe]; rfl
          rw [if_pos this, hbe]
        · have bne : B.2 ≠ NONE := fun e => hbe (bn e)
          obtain ⟨_, bd⟩ := sb bne
          rw [if_neg bne, bd]
          have hpl := pureLeaf_of_ne_absent (σF := σF) nodes n hbe
          generalize leafMeaning (σF := σF) nodes n p.b = mb at hpl ⊢
          cases hbb : p.b with
          | absent => exact absurd hbb hbe
          | _ => all_goals (rw [hbb] at hpl; cases mb <;> simp only [hpl])

/-! ### Arenas only grow -/

theorem unarySym_pre (op : Nat) (ar : Arena) (u : Nat) : ar <+: (unarySym fs op ar u).1 := by
  unfold unarySym; dsimp only; split
  · exact fs.pre ar u
  · exact (fs.pre ar u).trans (intern_prefix _ _)

theorem tupleSym_pre (ar : Arena) (u k : Nat) : ar <+: (tupleSym fs ar u k).1 := by
  unfold tupleSym; dsimp only; split
  · exact fs.pre ar u
  · exact (fs.pre ar u).trans ((intern_prefix _ _).trans (intern_prefix _ _))

theorem leafSym_pre (built : List Nat) (ar : Arena) (l : Leaf) : ar <+: (leafSym fs built ar l).1 := by
  cases l with
  | fval u => exact fs.pre ar u
  | node k => exact List.prefix_refl _
  | int i => exact intern_prefix _ _
  | absent => exact List.prefix_refl _

theorem pureStep_pre (st : Arena × List Nat) (p : PureNode) : st.1 <+: (pureStep fs st p).1 := by
  unfold pureStep; dsimp only; split
  · exact (leafSym_pre fs st.2 st.1 p.a).trans (leafSym_pre fs st.2 _ p.b)
  · exact ((leafSym_pre fs st.2 st.1 p.a).trans (leafSym_pre fs st.2 _ p.b)).trans
      (intern_prefix _ _)

theorem pureFold_pre : ∀ (ps : List PureNode) (st : Arena × List Nat),
    st.1 <+: (ps.foldl (pureStep fs) st).1
  | [], _ => List.prefix_refl _
  | p :: ps, st => (pureStep_pre fs st p).trans (pureFold_pre ps _)

theorem pureSym_pre (nodes : List PureNode) (ar : Arena) (n : Nat) :
    ar <+: (pureSym fs nodes ar n).1 := by
  unfold pureSym; split
  · exact pureFold_pre fs _ (ar, [])
  · exact List.prefix_refl _

theorem instSym_pre (nodes : List PureNode) (ar : Arena) (e : ValExpr) :
    ar <+: (instSym fs ks nodes ar e).1 := by
  cases e with
  | val u => exact fs.pre ar u
  | const u => exact ks.pre ar u
  | unboxI64 u => exact unarySym_pre fs _ ar u
  | boxI64 u => exact unarySym_pre fs _ ar u
  | unboxF64 u => exact unarySym_pre fs _ ar u
  | boxF64 u => exact unarySym_pre fs _ ar u
  | tupleField u k => exact tupleSym_pre fs ar u k
  | pure n => exact pureSym_pre fs nodes ar n
  | matchCtx _ => exact List.prefix_refl _

/-! ### The whole pure list -/

theorem pureStep_len (st : Arena × List Nat) (p : PureNode) :
    (pureStep fs st p).2.length = st.2.length + 1 := by
  unfold pureStep; dsimp only; split <;> simp

theorem pureFold_built {nodes : List PureNode} {ar0 : Arena} (hbase : fs.base <+: ar0) :
    ∀ (ps : List PureNode) (st : Arena × List Nat),
      Built (E := E) (σF := σF) nodes ar0 st →
      (∀ j (hj : j < ps.length), nodes[st.2.length + j]? = some ps[j]) →
      Built (E := E) (σF := σF) nodes ar0 (ps.foldl (pureStep fs) st) ∧
        (ps.foldl (pureStep fs) st).2.length = st.2.length + ps.length
  | [], st, inv, _ => ⟨inv, by simp⟩
  | p :: ps, st, inv, hps => by
    have hp : nodes[st.2.length]? = some p := by
      have := hps 0 (by simp)
      simpa using this
    have inv' := pureStep_built fs hbase inv hp
    obtain ⟨b, l⟩ := pureFold_built hbase ps (pureStep fs st p) inv' (fun j hj => by
      rw [pureStep_len]
      have := hps (j + 1) (by simp only [List.length_cons]; omega)
      have e : st.2.length + 1 + j = st.2.length + (j + 1) := by omega
      rw [e, this]
      simp)
    refine ⟨b, ?_⟩
    rw [List.foldl_cons, l, pureStep_len, List.length_cons]
    omega

theorem pureSym_sound {nodes : List PureNode} {ar : Arena} (hbase : fs.base <+: ar) (wf : ar.WF)
    (n : Nat) :
    (pureSym fs nodes ar n).1.WF ∧
      Sound (pureSym fs nodes ar n).1 E (pureSym fs nodes ar n).2 (pureDenote σF nodes n) := by
  unfold pureSym
  split
  · rename_i hn
    have init : Built (E := E) (σF := σF) nodes ar (ar, []) :=
      ⟨wf, List.prefix_refl _, fun k hk => by simp at hk⟩
    obtain ⟨⟨wf', _, hb⟩, len⟩ := pureFold_built fs hbase (nodes.take (n + 1)) (ar, []) init
      (fun j hj => by
        simp only [List.length_take] at hj
        simp only [List.length_nil, Nat.zero_add, List.getElem_take]
        exact List.getElem?_eq_getElem (by omega))
    refine ⟨wf', ?_⟩
    simp only [List.length_take, List.length_nil, Nat.zero_add] at len
    have hlt : n < (List.foldl (pureStep fs) (ar, []) (List.take (n + 1) nodes)).2.length := by
      rw [len]; omega
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hb n hlt
  · exact ⟨wf, Sound.none _ _ _⟩

/-! ### `instSym_sound` -/

/-- The checker's symbol of `e` denotes `⟦e⟧` (`ValExpr.denote`); the arena stays well formed. -/
theorem instSym_sound {nodes : List PureNode} {ar : Arena} (hf : fs.base <+: ar)
    (hk : ks.base <+: ar) (wf : ar.WF) (e : ValExpr)
    (fits : (instSym fs ks nodes ar e).1.length ≤ NONE) :
    (instSym fs ks nodes ar e).1.WF ∧
      Sound (instSym fs ks nodes ar e).1 E (instSym fs ks nodes ar e).2
        (e.denote ⟨σF, const, nodes⟩) := by
  cases e with
  | val u => exact ⟨fs.wf ar u wf, fs.sound ar u hf wf⟩
  | const u => exact ⟨ks.wf ar u wf, ks.sound ar u hk wf⟩
  | unboxI64 u =>
    obtain ⟨a, _, c⟩ := unarySym_sound fs evalOp_unbox hf wf u fits; exact ⟨a, c⟩
  | boxI64 u =>
    obtain ⟨a, _, c⟩ := unarySym_sound fs evalOp_box hf wf u fits; exact ⟨a, c⟩
  | unboxF64 u =>
    obtain ⟨a, _, c⟩ := unarySym_sound fs evalOp_funbox hf wf u fits; exact ⟨a, c⟩
  | boxF64 u =>
    obtain ⟨a, _, c⟩ := unarySym_sound fs evalOp_fbox hf wf u fits; exact ⟨a, c⟩
  | tupleField u k =>
    obtain ⟨a, _, c⟩ := tupleSym_sound fs hf wf u k fits; exact ⟨a, c⟩
  | pure n => exact pureSym_sound fs hf wf n
  | matchCtx _ => exact ⟨wf, Sound.none _ _ _⟩

end Inst

/-! ## Contracts: `eqs` at the start and the end of a path -/

/-- `inv_sym`'s reading of `eqs`: an absent entry is `val v` (`g`'s `v` is `f`'s `v`). -/
def invExpr (eqs : List (Nat × ValExpr)) (v : Nat) : ValExpr := (eqs.lookup v).getD (.val v)

/-- The `eqs` meaning for meaning `M` of expressions (`ValExpr.denote`, or its normal form):
`g`'s value `v` is `M e` for every by-value entry `(v, e)`. -/
def EqsHold (M : ValExpr → Option FullVal) (σG : Nat → Option FullVal)
    (eqs : List (Nat × ValExpr)) : Prop :=
  ∀ v e, (v, e) ∈ eqs → e.byValue = true → σG v = M e

/-- The contract over `g`'s values `dom`, absent entries read as `val v`. -/
def EqsHoldOn (M : ValExpr → Option FullVal) (σG : Nat → Option FullVal)
    (eqs : List (Nat × ValExpr)) (dom : List Nat) : Prop :=
  EqsHold M σG (dom.map fun v => (v, invExpr eqs v))

/-- A sound instantiation of expressions with meaning `M` (the checker's `denote`, possibly
followed by a normaliser). -/
structure Instantiator (E : Env) (M : ValExpr → Option FullVal) where
  base : Arena
  run : Arena → ValExpr → Arena × Nat
  pre : ∀ ar e, ar <+: (run ar e).1
  sound : ∀ (ar : Arena) e, base <+: ar → ar.WF → (run ar e).1.length ≤ NONE →
    (run ar e).1.WF ∧ Sound (run ar e).1 E (run ar e).2 (M e)

/-- The checker's `denote` as an `Instantiator` for `ValExpr.denote`. -/
def instOf {σF const : Nat → Option FullVal} (fs : Producer E σF) (ks : Producer E const)
    (nodes : List PureNode) (base : Arena) (hf : fs.base <+: base) (hk : ks.base <+: base) :
    Instantiator E (fun e => e.denote ⟨σF, const, nodes⟩) where
  base := base
  run ar e := instSym fs ks nodes ar e
  pre ar e := instSym_pre fs ks nodes ar e
  sound _ e hb wf fits := instSym_sound fs ks (hf.trans hb) (hk.trans hb) wf e fits

/-- Instantiating a start contract: one symbol per entry, in order, threading the arena. -/
def instEqs (P : Arena → ValExpr → Arena × Nat) (ar : Arena) :
    List (Nat × ValExpr) → Arena × List (Nat × Nat)
  | [] => (ar, [])
  | (v, e) :: rest =>
    let r := P ar e
    let t := instEqs P r.1 rest
    (t.1, (v, r.2) :: t.2)

theorem instEqs_pre {M : ValExpr → Option FullVal} (I : Instantiator E M) :
    ∀ (eqs : List (Nat × ValExpr)) (ar : Arena), ar <+: (instEqs I.run ar eqs).1
  | [], _ => List.prefix_refl _
  | (_, e) :: rest, ar => (I.pre ar e).trans (instEqs_pre I rest _)

/-- **Start of a path**: the contract holding of `g`'s values, the symbols the checker binds
them to stand for them in the final arena (well formed). -/
theorem eqs_start {M : ValExpr → Option FullVal} (I : Instantiator E M)
    {σG : Nat → Option FullVal} :
    ∀ (eqs : List (Nat × ValExpr)) (ar : Arena), I.base <+: ar → ar.WF →
      (instEqs I.run ar eqs).1.length ≤ NONE → EqsHold M σG eqs →
      (instEqs I.run ar eqs).1.WF ∧
        List.Forall₂ (fun (ve : Nat × ValExpr) (vs : Nat × Nat) => vs.1 = ve.1 ∧
          (ve.2.byValue = true → Sound (instEqs I.run ar eqs).1 E vs.2 (σG ve.1)))
          eqs (instEqs I.run ar eqs).2
  | [], _, _, wf, _, _ => ⟨wf, List.Forall₂.nil⟩
  | (v, e) :: rest, ar, hb, wf, fits, hold => by
    have fits1 : (I.run ar e).1.length ≤ NONE :=
      Nat.le_trans (instEqs_pre I rest (I.run ar e).1).length_le fits
    obtain ⟨wf1, s1⟩ := I.sound ar e hb wf fits1
    obtain ⟨wf2, rest2⟩ := eqs_start I rest (I.run ar e).1 (hb.trans (I.pre ar e)) wf1 fits
      (fun v' e' h b => hold v' e' (List.mem_cons_of_mem _ h) b)
    refine ⟨wf2, List.Forall₂.cons ⟨rfl, fun b => ?_⟩ rest2⟩
    have hv : σG v = M e := hold v e (by simp) b
    rw [hv]
    exact s1.mono (instEqs_pre I rest _)

/-- **End of a path**, one entry: `g`'s symbol and the instantiated expression's symbol are
the same node, so the values they stand for agree. -/
theorem eq_end {ar : Arena} {t s : Nat} {x y : Option FullVal} (ht : Sound ar E t x)
    (hs : Sound ar E s y) (same : t = s) (ne : t ≠ NONE) : x = y := by
  subst same
  rw [← (ht ne).2, (hs ne).2]

/-- **End of a path**: every by-value entry re-proved by symbol equality gives the contract. -/
theorem eqs_end {M : ValExpr → Option FullVal} {σG : Nat → Option FullVal}
    {eqs : List (Nat × ValExpr)}
    (check : ∀ v e, (v, e) ∈ eqs → e.byValue = true →
      ∃ ar t s, Sound ar E t (σG v) ∧ Sound ar E s (M e) ∧ t = s ∧ t ≠ NONE) :
    EqsHold M σG eqs := by
  intro v e h b
  obtain ⟨_, _, _, ht, hs, same, ne⟩ := check v e h b
  exact eq_end ht hs same ne

end BeamcProofs.RouteB.Cut
