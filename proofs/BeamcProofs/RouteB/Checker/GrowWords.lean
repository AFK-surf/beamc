import BeamcProofs.RouteB.Checker.OkStepSrc

/-!
# `Ok` across word-node growth (B3; row `JUSTIFIES-OK`, replaces LV's `GrowOk`)

The decision check (`word_rule`) and the pairing barrier intern machine-word nodes. `Ok` carries over
an arena that grows by **non-value word nodes only** (`WordGrow`), given that every machine child of
the grown arena is an earlier node (`KidsIn a'`, from `arena_facts_ok` on the final arena): the
epoch's valuation extends to the new nodes in index order (`extV`, `PathVal.extend`), the
environment's keyed leaves are completed for the new keys (`extEnv`), and the new nodes stay out of
`live`. Without the two restrictions the statement is false (B3 12-17 03:2x: `Add(j, j)` breaks
`KidsIn`; an `Op` on wrong lanes breaks `ValSem.typed`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf PathVal)
open BeamcProofs.SsaSym.Ext (absArena)

/-! ## The extended valuation -/

/-- The first narrow-load code (`OPQ_LOAD_NARROW`). -/
abbrev NARROW : Nat := 279773184

/-- The word a new (non-value) node takes, its children's words given by `g`: what `PathVal`
asks of it, `0` where it asks nothing. -/
def leafW (A : WArena) (E : WEnv) (g : Nat → BitVec 64) : Option WNode → BitVec 64
  | some (.Imm c) => BitVec.ofNat 64 c.val
  | some (.Fresh k) => (E.fresh (u k)).getD 0
  | some .SpEntry => E.spEntry
  | some .Ctx => E.ctx
  | some (.Csr k) => (E.csr k.val).getD 0
  | some (.CallRet c k) => (E.callRet (u c) k.val).getD 0
  | some (.CallExc c) => (E.callExc (u c)).getD 0
  | some (.Literal n) => (E.literal (u n)).getD 0
  | some (.XEntry n) => (E.xentry (u n)).getD 0
  | some .XRet => E.xret
  | some (.PrimDesc n) => (E.primDesc (u n)).getD 0
  | some (.Add x y) => g (u x) + g (u y)
  | some (.Sub x y) => g (u x) - g (u y)
  | some (.And x y) => g (u x) &&& g (u y)
  | some (.Or x y) => g (u x) ||| g (u y)
  | some (.Xor x y) => g (u x) ^^^ g (u y)
  | some (.Mul x y) => g (u x) * g (u y)
  | some (.Shift s x k) =>
    match shiftOfCode s.val with
    | some op => shiftVal op (g (u x)) (k.val % 64)
    | none => 0
  | some (.Load x e) =>
    match E.memAt (u e) with
    | some m => m.read64 (g (u x))
    | none => 0
  | some (.SetCC c x y) =>
    match condOfCode c.val with
    | some cond =>
      match cmpCond cond (g (u x)) (g (u y)) with
      | some r => boolWord r
      | none => 0
    | none => 0
  | some (.Opaque k x ei) =>
    if NARROW ≤ k.val ∧ k.val - NARROW < 256 then
      match A[u ei]? with
      | some (.Imm c) =>
        match E.memAt c.val with
        | some m => m.readSized (g (u x)) (k.val - NARROW)
        | none => 0
      | _ => 0
    else
      match E.opaqueOp (u k) (g (u x)) (g (u ei)) with
      | some w => w
      | none => 0
  | _ => 0

/-- **The extended valuation**: ρ on the first `n` nodes and past the arena, `leafW` on the new
nodes (children read through the extension when earlier, through ρ otherwise). -/
def extV (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (n i : Nat) : BitVec 64 :=
  if i < n ∨ A.length ≤ i then ρ i
  else leafW A E (fun j => if j < i then extV A E ρ n j else ρ j) A[i]?
termination_by i
decreasing_by all_goals (simp_wf; omega)

theorem extV_old {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {n i : Nat}
    (h : i < n ∨ A.length ≤ i) : extV A E ρ n i = ρ i := by
  rw [extV, if_pos h]

theorem extV_new {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {n i : Nat}
    (h1 : n ≤ i) (h2 : i < A.length) :
    extV A E ρ n i = leafW A E (fun j => if j < i then extV A E ρ n j else ρ j) A[i]? := by
  rw [extV, if_neg (by omega)]

/-- The environment for the grown arena: the new nodes are not live and have no value meaning; the
keyed leaves are total (a new leaf's key may be fresh); a narrow load's code is not an
uninterpreted operation (its word is the memory read). -/
def extEnv (E : WEnv) (n : Nat) : WEnv :=
  { restrictEnv E n with
    fresh := fun k => some ((E.fresh k).getD 0)
    csr := fun k => some ((E.csr k).getD 0)
    callRet := fun c k => some ((E.callRet c k).getD 0)
    callExc := fun c => some ((E.callExc c).getD 0)
    literal := fun k => some ((E.literal k).getD 0)
    xentry := fun k => some ((E.xentry k).getD 0)
    primDesc := fun k => some ((E.primDesc k).getD 0)
    opaqueOp := fun k x y => if NARROW ≤ k ∧ k - NARROW < 256 then none else E.opaqueOp k x y }

theorem getD_of_some {α : Type} {o : Option α} {x d : α} (h : o = some x) : o.getD d = x := by
  rw [h]; rfl

/-- Every machine child of a node is an earlier node or `NONE`. -/
def KidsBelow (A : WArena) : Prop :=
  ∀ (x : Nat) (w : WNode), A[x]? = some w → ∀ k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w,
    k ≠ ssa_sym.sym.NONE → k.val < x

theorem none_u : u ssa_sym.sym.NONE = 4294967295 := BeamcProofs.CertCheck.Coh.none_val

section extend

variable {A A' : WArena} {E : WEnv} {ρ : Nat → BitVec 64}

/-- A child of node `i` reads the same word through the extension and through `g`. -/
theorem kid_ext (bd : A'.length ≤ 4294967295) (kids : KidsBelow A') {i : Nat} {w : WNode}
    (hi : A'[i]? = some w) {k : U32} (hk : k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w) :
    (if u k < i then extV A' E ρ A.length (u k) else ρ (u k)) = extV A' E ρ A.length (u k) := by
  by_cases hn : k = ssa_sym.sym.NONE
  · have il : i < A'.length := (List.getElem?_eq_some_iff.mp hi).1
    subst hn
    rw [none_u, if_neg (by omega), extV_old (.inr (by omega))]
  · rw [if_pos (show u k < i from kids i w hi k hk hn)]

/-- A child of an old node reads ρ through the extension. -/
theorem kid_old (bd : A'.length ≤ 4294967295) (kids : KidsBelow A') {i : Nat} (il : i < A.length)
    {w : WNode} (hi : A'[i]? = some w) {k : U32} (hk : k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w) :
    extV A' E ρ A.length (u k) = ρ (u k) := by
  by_cases hn : k = ssa_sym.sym.NONE
  · subst hn
    have il' : i < A'.length := (List.getElem?_eq_some_iff.mp hi).1
    exact extV_old (.inr (by rw [none_u]; omega))
  · exact extV_old (.inl (Nat.lt_trans (kids i w hi k hk hn) il))

theorem old_get (pre : A <+: A') {i : Nat} (il : i < A.length) : A'[i]? = A[i]? := by
  obtain ⟨t, rfl⟩ := pre; exact List.getElem?_append_left il

/-- **`PathVal.extend`** (the obligation `Coh.lean:16` names): a valuation of an arena extends to
an extension whose machine children are earlier (new value nodes are not live). -/
theorem PathVal.extend (pre : A <+: A') (bd : A'.length ≤ 4294967295) (kids : KidsBelow A')
    (pv : PathVal A E ρ) : PathVal A' (extEnv E A.length) (extV A' E ρ A.length) := by
  -- the three cases of a node index
  have nodeCase : ∀ {i : Nat} {w : WNode}, A'[i]? = some w →
      (i < A.length ∧ A[i]? = some w ∧ extV A' E ρ A.length i = ρ i) ∨
      (A.length ≤ i ∧ extV A' E ρ A.length i =
        leafW A' E (fun j => if j < i then extV A' E ρ A.length j else ρ j) (some w)) := by
    intro i w hi
    have il : i < A'.length := (List.getElem?_eq_some_iff.mp hi).1
    by_cases h : i < A.length
    · exact .inl ⟨h, by rw [← old_get pre h]; exact hi, extV_old (.inl h)⟩
    · exact .inr ⟨by omega, by rw [extV_new (by omega) il, hi]⟩
  have ko := fun {i} (il : i < A.length) {w} (hi : A'[i]? = some w) {k}
    (hk : k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w) =>
    kid_old (E := E) (ρ := ρ) bd kids il hi hk
  have ke := fun {i} {w} (hi : A'[i]? = some w) {k}
    (hk : k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w) =>
    kid_ext (A := A) (E := E) (ρ := ρ) bd kids hi hk
  refine
    { value := ?_, imm := ?_, fresh := ?_, spEntry := ?_, ctx := ?_, csr := ?_, callRet := ?_,
      callExc := ?_, literal := ?_, xentry := ?_, xret := ?_, primDesc := ?_, add := ?_, sub := ?_,
      band := ?_, bor := ?_, bxor := ?_, mul := ?_, shift := ?_, load := ?_, setCC := ?_,
      opaqueOp := ?_, loadNarrow := ?_ }
  · intro i hl hv
    obtain ⟨hl, il⟩ := hl
    rw [old_get pre il] at hv
    obtain ⟨t, v, hn, hr⟩ := pv.value i hl hv
    refine ⟨t, v, by simp [extEnv, restrictEnv, il, hn], ?_⟩
    rw [extV_old (.inl il)]; exact hr
  · intro i c hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · rw [e]; exact pv.imm i c ho
    · rw [e]; rfl
  · intro i k hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.fresh i k ho)]
    · rw [e]; rfl
  · intro i hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · rw [e]; exact pv.spEntry i ho
    · rw [e]; rfl
  · intro i hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · rw [e]; exact pv.ctx i ho
    · rw [e]; rfl
  · intro i k hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.csr i k ho)]
    · rw [e]; rfl
  · intro i c k hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.callRet i c k ho)]
    · rw [e]; rfl
  · intro i c hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.callExc i c ho)]
    · rw [e]; rfl
  · intro i n hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.literal i n ho)]
    · rw [e]; rfl
  · intro i n hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.xentry i n ho)]
    · rw [e]; rfl
  · intro i hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · rw [e]; exact pv.xret i ho
    · rw [e]; rfl
  · intro i n hi
    rcases nodeCase hi with ⟨-, ho, e⟩ | ⟨-, e⟩
    · show some _ = _; rw [e, getD_of_some (pv.primDesc i n ho)]
    · rw [e]; rfl
  · intro i x y hi
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.add i x y ho
    · rw [e]; simp only [leafW]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i x y hi
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.sub i x y ho
    · rw [e]; simp only [leafW]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i x y hi
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.band i x y ho
    · rw [e]; simp only [leafW]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i x y hi
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.bor i x y ho
    · rw [e]; simp only [leafW]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i x y hi
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.bxor i x y ho
    · rw [e]; simp only [leafW]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i x y hi
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.mul i x y ho
    · rw [e]; simp only [leafW]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i s x k op hi hop
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.shift i s x k op ho hop
    · rw [e]; simp only [leafW, hop]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i x ep m hi hm
    change E.memAt (u ep) = some m at hm
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.load i x ep m ho hm
    · rw [e]; simp only [leafW, hm]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
  · intro i c x y cond r hi hc hr
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])] at hr
      rw [e]; exact pv.setCC i c x y cond r ho hc hr
    · rw [e]; simp only [leafW, hc]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), hr]
  · intro i k x y w hi hw
    change (if NARROW ≤ u k ∧ u k - NARROW < 256 then none else E.opaqueOp (u k) _ _) = some w at hw
    split at hw
    · cases hw
    rename_i hn
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · rw [ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ko il hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])] at hw
      rw [e]; exact pv.opaqueOp i k x y w ho hw
    · rw [e]; simp only [leafW]
      rw [if_neg (show ¬(NARROW ≤ k.val ∧ k.val - NARROW < 256) from hn), ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), ke hi (k := y) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]), hw]
  · intro i k x ei c m hi h1 h2 hei hm
    change E.memAt c.val = some m at hm
    rcases nodeCase hi with ⟨il, ho, e⟩ | ⟨-, e⟩
    · have eil : u ei < A.length := by
        by_cases hn : ei = ssa_sym.sym.NONE
        · subst hn
          have := (List.getElem?_eq_some_iff.mp hei).1
          rw [none_u] at this; omega
        · exact Nat.lt_trans (kids i _ hi ei (by simp [BeamcProofs.CertCheck.EvalStable.kidsW]) hn) il
      rw [old_get pre eil] at hei
      rw [e, ko il hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]
      exact pv.loadNarrow i k x ei c m ho h1 h2 hei hm
    · rw [e]; simp only [leafW]
      rw [if_pos (show NARROW ≤ k.val ∧ k.val - NARROW < 256 from ⟨h1, h2⟩), hei]
      simp only [hm]
      rw [ke hi (k := x) (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])]

end extend

/-! ## `Ok` across word growth -/

variable {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}

/-- `a'` extends `a` by machine-word (non-value) nodes only. -/
structure WordGrow (a a' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  pre : a.nodes.val <+: a'.nodes.val
  words : ∀ j n, a.nodes.val.length ≤ j → a'.nodes.val[j]? = some n →
    isValueNode (ofExtractedLeaf n) = false

theorem WordGrow.old (g : WordGrow a a') {i : Nat} (hi : i < a.nodes.val.length) :
    (wArena a')[i]? = (wArena a)[i]? := by
  obtain ⟨t, ht⟩ := g.pre
  simp only [wArena, List.getElem?_map, ← ht, List.getElem?_append_left hi]

theorem WordGrow.wpre (g : WordGrow a a') : wArena a <+: wArena a' := by
  obtain ⟨t, ht⟩ := g.pre
  exact ⟨t.map ofExtractedLeaf, by simp [wArena, ← ht]⟩

theorem WordGrow.absPre (g : WordGrow a a') : absArena a <+: absArena a' := by
  obtain ⟨t, ht⟩ := g.pre
  exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩

theorem WordGrow.wwords (g : WordGrow a a') :
    ∀ j w, (wArena a).length ≤ j → (wArena a')[j]? = some w → isValueNode w = false := by
  intro j w hj hw
  simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hw
  obtain ⟨n, hn, rfl⟩ := hw
  exact g.words j n (by simpa [wArena] using hj) hn

/-- A non-value node abstracts to a `fresh` or a machine-word leaf of the value layer. -/
theorem absNode_word {n : BeamcCore.Opt.ssa_sym.sym.Node} (hv : isValueNode (ofExtractedLeaf n) = false) :
    (∃ k, BeamcProofs.SsaSym.Ext.absNode n = .fresh k) ∨
      (∃ w, BeamcProofs.SsaSym.Ext.absNode n = .word w) := by
  cases n
  case Fresh k => exact .inl ⟨_, rfl⟩
  case Val => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case Int => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case AtomC => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case NilC => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case FloatC => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case LitC => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case I64C => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case BoolC => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case F64C => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case Op => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  case Fails => simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv
  all_goals exact .inr ⟨_, rfl⟩

/-- A node the growth added has no lane and is no operation. -/
theorem new_node {g : WordGrow a a'} {f : BeamcCore.Opt.ssa.SsaFunction} {i : Nat}
    (hi : a.nodes.val.length ≤ i) :
    BeamcProofs.SsaSym.laneOf f (absArena a') i = none ∧
      ∀ o x y, (absArena a')[i]? ≠ some (.op o x y) ∧ (absArena a')[i]? ≠ some (.fails o x y) := by
  cases hn : a'.nodes.val[i]? with
  | none =>
    have : (absArena a')[i]? = none := by simp [absArena, hn]
    exact ⟨by simp [BeamcProofs.SsaSym.laneOf, this], fun o x y => by simp [this]⟩
  | some n =>
    have hget : (absArena a')[i]? = some (BeamcProofs.SsaSym.Ext.absNode n) := by simp [absArena, hn]
    rcases absNode_word (g.words i n hi hn) with ⟨k, hk⟩ | ⟨w, hk⟩ <;> rw [hk] at hget <;>
      exact ⟨by simp [BeamcProofs.SsaSym.laneOf, hget], fun o x y => by simp [hget]⟩

theorem typedOps_wordGrow (g : WordGrow a a') {f : BeamcCore.Opt.ssa.SsaFunction}
    (wf : BeamcProofs.SsaSym.Arena.WF (absArena a')) (bd : a'.nodes.val.length ≤ 4294967295)
    (ty : BeamcProofs.SsaSym.TypedOps f (absArena a)) : BeamcProofs.SsaSym.TypedOps f (absArena a') := by
  rw [BeamcProofs.SsaSym.Ext.typedOps_iff] at ty ⊢
  intro j o x y hj
  by_cases jl : j < a.nodes.val.length
  · have jl' : j < (absArena a).length := by simpa [absArena] using jl
    have same : (absArena a')[j]? = (absArena a)[j]? := by
      obtain ⟨t, ht⟩ := g.absPre; rw [← ht, List.getElem?_append_left jl']
    obtain ⟨xl, yl⟩ := wf j o x y hj
    rw [same] at hj
    have lx : BeamcProofs.SsaSym.laneOf f (absArena a') x = BeamcProofs.SsaSym.laneOf f (absArena a) x :=
      BeamcProofs.SsaSym.Ext.laneOf_prefix g.absPre (by omega)
    have ly : BeamcProofs.SsaSym.laneOf f (absArena a') y = BeamcProofs.SsaSym.laneOf f (absArena a) y := by
      rcases yl with rfl | yl
      · rw [BeamcProofs.SsaSym.Ext.laneOf_none (by simp [absArena, BeamcProofs.SsaSym.NONE]; omega),
          BeamcProofs.SsaSym.Ext.laneOf_none (by
            have := g.absPre.length_le; simp [absArena, BeamcProofs.SsaSym.NONE] at this ⊢; omega)]
      · exact BeamcProofs.SsaSym.Ext.laneOf_prefix g.absPre (by omega)
    exact BeamcProofs.SsaSym.Ext.OpFits.congr lx.symm ly.symm Iff.rfl (ty j o x y hj)
  · obtain ⟨-, hno⟩ := new_node (g := g) (f := f) (by omega : a.nodes.val.length ≤ j)
    rcases hj with hj | hj
    · exact absurd hj (hno o x y).1
    · exact absurd hj (hno o x y).2

theorem ValSem.growW (g : WordGrow a a') {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {E : WEnv} (vs : ValSem f V a E)
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena a')) :
    ValSem f V a' (extEnv E a.nodes.val.length) where
  sem i t v hv := by
    change (if i < a.nodes.val.length then E.valNode i else none) = some (t, v) at hv
    split at hv
    · rename_i il
      have il' : i < (absArena a).length := by simpa [absArena] using il
      have same : a'.nodes.val[i]? = a.nodes.val[i]? := by
        obtain ⟨t, ht⟩ := g.pre; rw [← ht, List.getElem?_append_left il]
      obtain ⟨hl, hf, hnf⟩ := vs.sem i t v hv
      refine ⟨hl, fun e => ?_, fun e => ?_⟩
      · rw [same] at e
        obtain ⟨b, hb, hd⟩ := hf e
        exact ⟨b, hb, by rw [BeamcProofs.SsaSym.denoteFails_prefix V g.absPre il']; exact hd⟩
      · rw [same] at e
        rw [BeamcProofs.SsaSym.denote_prefix V g.absPre i il']
        exact hnf e
    · cases hv
  typed := typed
  denoteTyped i t v hl hd := by
    by_cases il : i < a.nodes.val.length
    · have il' : i < (absArena a).length := by simpa [absArena] using il
      rw [BeamcProofs.SsaSym.Ext.laneOf_prefix g.absPre il'] at hl
      rw [BeamcProofs.SsaSym.denote_prefix V g.absPre i il'] at hd
      exact vs.denoteTyped i t v hl hd
    · rw [(new_node (g := g) (f := f) (by omega : a.nodes.val.length ≤ i)).1] at hl
      cases hl

theorem reaches_oldW (g : WordGrow a a') (k : KidsIn a) (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
    {r z : Nat} (hr : r < a.nodes.val.length)
    (h : BeamcProofs.CertCheck.Live.Reaches (wArena a') r z) :
    (z < a.nodes.val.length ∧ BeamcProofs.CertCheck.Live.Reaches (wArena a) r z) ∨ (wArena a')[z]? = none := by
  induction h with
  | refl => exact .inl ⟨hr, Relation.ReflTransGen.refl⟩
  | tail _ hk ih =>
    obtain ⟨w, hw, hv, kk, hkk, rfl⟩ := hk
    rcases ih with ⟨hb, rb⟩ | hnone
    · rw [g.old hb] at hw
      by_cases hn : kk = ssa_sym.sym.NONE
      · right
        subst hn
        simp only [wArena, List.getElem?_map, Option.map_eq_none_iff]
        apply List.getElem?_eq_none
        have := BeamcProofs.SsaSym.Ext.none_val
        simp only [BeamcProofs.SsaSym.W.u] at *
        omega
      · have lt := k _ w hw kk hkk hn
        exact .inl ⟨by simp only [BeamcProofs.SsaSym.W.u]; omega,
          Relation.ReflTransGen.tail rb ⟨w, hw, hv, kk, hkk, rfl⟩⟩
    · rw [hnone] at hw; cases hw

theorem LiveSub.growW (g : WordGrow a a') (k : KidsIn a) (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
    {E : WEnv} {r : Std.U32}
    (hr : r.val < a.nodes.val.length) (h : LiveSub E a r) :
    LiveSub (extEnv E a.nodes.val.length) a' r := by
  intro z hz hzv
  rcases reaches_oldW g k bd hr hz with ⟨zl, rz⟩ | hn
  · rw [g.old zl] at hzv
    exact ⟨h z rz hzv, zl⟩
  · rw [hn] at hzv; cases hzv

/-- **`Ok` across word growth** (replaces `GrowOk`): an arena that grows by non-value word nodes,
every machine child earlier (`KidsIn a'`, from `arena_facts_ok`) and well formed, keeps `Ok`. -/
theorem Ok.growWords {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {q : certcheck_mach.path_check.P} (g : WordGrow a a') (kids : KidsIn a') (wf : ArenaWF a')
    (h : Ok f V a q) : Ok f V a' q := by
  refine ⟨kids, wf, typedOps_wordGrow g wf.1 wf.2 h.2.2.1, fun step0 lit0 pol0 ep e => ?_⟩
  obtain ⟨Ew, ρ, pv, hep, vs, lt, ll, lslt, alv, inner⟩ := h.2.2.2 step0 lit0 pol0 ep e
  have hn : (wArena a).length = a.nodes.val.length := by simp [wArena]
  have bdw : (wArena a').length ≤ 4294967295 := by simpa [wArena] using wf.2
  have pv' := PathVal.extend g.wpre bdw kids pv
  rw [hn] at pv'
  have hold : ∀ x, x < a.nodes.val.length →
      extV (wArena a') Ew ρ a.nodes.val.length x = ρ x := fun x hx => extV_old (.inl hx)
  have len := g.pre.length_le
  have bdN : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE := wf.2
  refine ⟨extEnv Ew a.nodes.val.length, extV (wArena a') Ew ρ a.nodes.val.length, pv', hep,
    ValSem.growW g vs (typedOps_wordGrow g wf.1 wf.2 vs.typed),
    BeamcProofs.RouteB.Checker.MachInv.LitsTrue.extend lt lslt hold,
    fun p hp => LiveSub.growW g h.1 bdN (lslt p hp) (ll p hp),
    fun p hp => Nat.lt_of_lt_of_le (lslt p hp) len,
    fun e1 he hep1 x hx => ⟨⟨(alv e1 he hep1 x hx).1, (alv e1 he hep1 x hx).2⟩,
      Nat.lt_of_lt_of_le (alv e1 he hep1 x hx).2 len⟩, fun st l p e2 => ?_⟩
  obtain ⟨l1, ls, litlt⟩ := inner st l p e2
  refine ⟨?_, LiveSub.growW g h.1 bdN litlt ls, Nat.lt_of_lt_of_le litlt len⟩
  unfold LitTrue; rw [hold _ litlt]; exact l1


/-! ## `Ok` across a typed growth (value and word nodes) -/

theorem old_of_pre (pre : a.nodes.val <+: a'.nodes.val) {i : Nat} (hi : i < a.nodes.val.length) :
    (wArena a')[i]? = (wArena a)[i]? := by
  obtain ⟨t, ht⟩ := pre
  simp only [wArena, List.getElem?_map, ← ht, List.getElem?_append_left hi]

theorem wpre_of_pre (pre : a.nodes.val <+: a'.nodes.val) : wArena a <+: wArena a' := by
  obtain ⟨t, ht⟩ := pre
  exact ⟨t.map ofExtractedLeaf, by simp [wArena, ← ht]⟩

theorem absPre_of_pre (pre : a.nodes.val <+: a'.nodes.val) : absArena a <+: absArena a' := by
  obtain ⟨t, ht⟩ := pre
  exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩

theorem reaches_oldP (pre : a.nodes.val <+: a'.nodes.val) (k : KidsIn a)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
    {r z : Nat} (hr : r < a.nodes.val.length)
    (h : BeamcProofs.CertCheck.Live.Reaches (wArena a') r z) :
    (z < a.nodes.val.length ∧ BeamcProofs.CertCheck.Live.Reaches (wArena a) r z) ∨ (wArena a')[z]? = none := by
  induction h with
  | refl => exact .inl ⟨hr, Relation.ReflTransGen.refl⟩
  | tail _ hk ih =>
    obtain ⟨w, hw, hv, kk, hkk, rfl⟩ := hk
    rcases ih with ⟨hb, rb⟩ | hnone
    · rw [old_of_pre pre hb] at hw
      by_cases hn : kk = ssa_sym.sym.NONE
      · right
        subst hn
        simp only [wArena, List.getElem?_map, Option.map_eq_none_iff]
        apply List.getElem?_eq_none
        have := BeamcProofs.SsaSym.Ext.none_val
        simp only [BeamcProofs.SsaSym.W.u] at *
        omega
      · have lt := k _ w hw kk hkk hn
        exact .inl ⟨by simp only [BeamcProofs.SsaSym.W.u]; omega,
          Relation.ReflTransGen.tail rb ⟨w, hw, hv, kk, hkk, rfl⟩⟩
    · rw [hnone] at hw; cases hw

theorem LiveSub.growP (pre : a.nodes.val <+: a'.nodes.val) (k : KidsIn a)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
    {E : WEnv} {r : Std.U32}
    (hr : r.val < a.nodes.val.length) (h : LiveSub E a r) :
    LiveSub (extEnv E a.nodes.val.length) a' r := by
  intro z hz hzv
  rcases reaches_oldP pre k bd hr hz with ⟨zl, rz⟩ | hn
  · rw [old_of_pre pre zl] at hzv
    exact ⟨h z rz hzv, zl⟩
  · rw [hn] at hzv; cases hzv

theorem ValSem.growT (pre : a.nodes.val <+: a'.nodes.val) {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {E : WEnv} (vs : ValSem f V a E)
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (dty : ∀ i t v, BeamcProofs.SsaSym.laneOf f (absArena a') i = some t →
      BeamcProofs.SsaSym.denote (absArena a') V i = some v → BeamcProofs.SsaSym.valLane v = t) :
    ValSem f V a' (extEnv E a.nodes.val.length) where
  sem i t v hv := by
    change (if i < a.nodes.val.length then E.valNode i else none) = some (t, v) at hv
    split at hv
    · rename_i il
      have il' : i < (absArena a).length := by simpa [absArena] using il
      have same : a'.nodes.val[i]? = a.nodes.val[i]? := by
        obtain ⟨t, ht⟩ := pre; rw [← ht, List.getElem?_append_left il]
      obtain ⟨hl, hf, hnf⟩ := vs.sem i t v hv
      refine ⟨hl, fun e => ?_, fun e => ?_⟩
      · rw [same] at e
        obtain ⟨b, hb, hd⟩ := hf e
        exact ⟨b, hb, by rw [BeamcProofs.SsaSym.denoteFails_prefix V (absPre_of_pre pre) il']; exact hd⟩
      · rw [same] at e
        rw [BeamcProofs.SsaSym.denote_prefix V (absPre_of_pre pre) i il']
        exact hnf e
    · cases hv
  typed := typed
  denoteTyped := dty

/-- **`Ok` across a typed growth**: any growth of the arena (value or word nodes) keeps `Ok` when the
grown arena has its machine children earlier (`KidsIn`), is well formed (`ArenaWF`) and typed
(`TypedOps`), and the environment is typed (`EnvTyped`). New value nodes are not live. -/
theorem Ok.growTyped {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {q : certcheck_mach.path_check.P} (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a')
    (wf : ArenaWF a') (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : BeamcProofs.SsaSym.EnvTyped f V) (h : Ok f V a q) : Ok f V a' q := by
  refine ⟨kids, wf, typed, fun step0 lit0 pol0 ep e => ?_⟩
  obtain ⟨Ew, ρ, pv, hep, vs, lt, ll, lslt, alv, inner⟩ := h.2.2.2 step0 lit0 pol0 ep e
  have hn : (wArena a).length = a.nodes.val.length := by simp [wArena]
  have bdw : (wArena a').length ≤ 4294967295 := by simpa [wArena] using wf.2
  have pv' := PathVal.extend (wpre_of_pre pre) bdw kids pv
  rw [hn] at pv'
  have hold : ∀ x, x < a.nodes.val.length →
      extV (wArena a') Ew ρ a.nodes.val.length x = ρ x := fun x hx => extV_old (.inl hx)
  have len := pre.length_le
  have bdN : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE := wf.2
  refine ⟨extEnv Ew a.nodes.val.length, extV (wArena a') Ew ρ a.nodes.val.length, pv', hep,
    ValSem.growT pre vs typed (BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf.1),
    BeamcProofs.RouteB.Checker.MachInv.LitsTrue.extend lt lslt hold,
    fun p hp => LiveSub.growP pre h.1 bdN (lslt p hp) (ll p hp),
    fun p hp => Nat.lt_of_lt_of_le (lslt p hp) len,
    fun e1 he hep1 x hx => ⟨⟨(alv e1 he hep1 x hx).1, (alv e1 he hep1 x hx).2⟩,
      Nat.lt_of_lt_of_le (alv e1 he hep1 x hx).2 len⟩, fun st l p e2 => ?_⟩
  obtain ⟨l1, ls, litlt⟩ := inner st l p e2
  refine ⟨?_, LiveSub.growP pre h.1 bdN litlt ls, Nat.lt_of_lt_of_le litlt len⟩
  unfold LitTrue; rw [hold _ litlt]; exact l1

end BeamcProofs.RouteB.Cut.Word
