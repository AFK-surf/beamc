import BeamcProofs.RouteB.Checker.RunOk
import BeamcProofs.SsaSym.SrcGrow

/-! # `OkStep`, the src half (P2, rule 8; Draft 12-16 08:00)

The src side of a `Next` row adds value nodes only, after the old ones (`SrcGrow`). Then `Ok` (B3's
run invariant, `RunOk.lean`) carries over: keep ρ, restrict the word environment's value nodes and
liveness to the old arena (the new nodes are neither live nor named), and every clause reads old
nodes only — the word clauses because a new node is a value node, `LiveSub` because no old node has
a machine child past the old arena (`KidsIn`), `ValSem.sem` because the value layer's denotation of
an old node is stable under a prefix. `ValSem.typed` / `denoteTyped` of the new arena are rule 8's
(premises here, discharged from `instr_sym`'s lanes and `denoteTyped_of_envTyped`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf PathVal)
open BeamcProofs.SsaSym.Ext (absArena)

variable {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}

/-- The src side's growth at the extracted level: the old nodes stay, the new ones are value
nodes. -/
structure SrcGrowW (a a' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  pre : a.nodes.val <+: a'.nodes.val
  vals : ∀ j n, a.nodes.val.length ≤ j → a'.nodes.val[j]? = some n →
    isValueNode (ofExtractedLeaf n) = true

theorem SrcGrowW.old (g : SrcGrowW a a') {i : Nat} (hi : i < a.nodes.val.length) :
    (wArena a')[i]? = (wArena a)[i]? := by
  obtain ⟨t, ht⟩ := g.pre
  simp only [wArena, List.getElem?_map, ← ht, List.getElem?_append_left hi]

/-- A non-value node of the new word arena is an old one. -/
theorem SrcGrowW.word (g : SrcGrowW a a') {i : Nat} {w : WNode} (hi : (wArena a')[i]? = some w)
    (hw : isValueNode w = false) : i < a.nodes.val.length ∧ (wArena a)[i]? = some w := by
  by_cases hl : i < a.nodes.val.length
  · exact ⟨hl, by rw [← g.old hl]; exact hi⟩
  · exfalso
    simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨n, hn, rfl⟩ := hi
    rw [g.vals _ n (by omega) hn] at hw
    cases hw

theorem SrcGrowW.len (g : SrcGrowW a a') : a.nodes.val.length ≤ a'.nodes.val.length :=
  g.pre.length_le

theorem SrcGrowW.absPre (g : SrcGrowW a a') : absArena a <+: absArena a' := by
  obtain ⟨t, ht⟩ := g.pre
  exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩

/-- The word environment restricted to the old arena. -/
def restrictEnv (E : WEnv) (n : Nat) : WEnv :=
  { E with valNode := fun i => if i < n then E.valNode i else none,
           live := fun i => E.live i ∧ i < n }

theorem none_ne {k : Std.U32} (h : k ≠ ssa_sym.sym.NONE) : k.val ≠ BeamcProofs.SsaSym.NONE := by
  intro e; apply h; apply UScalar.eq_of_val_eq; rw [e]; exact BeamcProofs.SsaSym.Ext.none_val.symm

/-- The kids of a value node are its abstract operands. -/
theorem kids_value {n : BeamcCore.Opt.ssa_sym.sym.Node} {k : Std.U32}
    (hk : k ∈ BeamcProofs.CertCheck.EvalStable.kidsW (ofExtractedLeaf n))
    (hv : isValueNode (ofExtractedLeaf n) = true) :
    ∃ o a b, (BeamcProofs.SsaSym.Ext.absNode n = .op o a b ∨ BeamcProofs.SsaSym.Ext.absNode n = .fails o a b) ∧
      (k.val = a ∨ k.val = b) := by
  cases n
  case Opaque k0 a0 b0 =>
    exfalso
    have : isValueNode (ofExtractedLeaf (.Opaque k0 a0 b0)) = false := by
      simp only [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf]
      split_ifs <;> rfl
    rw [this] at hv; cases hv
  all_goals simp_all [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted,
    BeamcProofs.CertCheck.EvalStable.kidsW, isValueNode, BeamcProofs.SsaSym.Ext.absNode]
  all_goals first
    | (rcases hk with rfl | rfl <;> split <;> simp_all)
    | (rcases hk with rfl | rfl <;> simp_all)
    | skip

theorem KidsIn.grow (g : SrcGrowW a a') (wf : (absArena a').WF) (k : KidsIn a) : KidsIn a' := by
  intro x w hx c hc hne
  by_cases xl : x < a.nodes.val.length
  · rw [g.old xl] at hx
    exact k x w hx c hc hne
  · simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have hv := g.vals x n (by omega) hn
    obtain ⟨o, a1, b1, ho, hk⟩ := kids_value hc hv
    have hget : (absArena a')[x]? = some (BeamcProofs.SsaSym.Ext.absNode n) := by
      simp [absArena, hn]
    have cne := none_ne hne
    rcases ho with ho | ho <;> rw [ho] at hget <;>
    · obtain ⟨al, bl⟩ := wf x o a1 b1 (by first | exact .inl hget | exact .inr hget)
      rcases hk with hk | hk <;> rw [hk]
      · exact al
      · rcases bl with bl | bl
        · exact absurd (hk.trans bl) cne
        · exact bl

theorem reaches_old (g : SrcGrowW a a') (k : KidsIn a) (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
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

theorem LiveSub.grow (g : SrcGrowW a a') (k : KidsIn a) (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE)
    {E : WEnv} {r : Std.U32}
    (hr : r.val < a.nodes.val.length) (h : LiveSub E a r) :
    LiveSub (restrictEnv E a.nodes.val.length) a' r := by
  intro z hz hzv
  rcases reaches_old g k bd hr hz with ⟨zl, rz⟩ | hn
  · rw [g.old zl] at hzv
    exact ⟨h z rz hzv, zl⟩
  · rw [hn] at hzv; cases hzv

theorem PathVal.grow (g : SrcGrowW a a') {E : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal (wArena a) E ρ) : PathVal (wArena a') (restrictEnv E a.nodes.val.length) ρ where
  value i hl hv := by
    obtain ⟨hl, il⟩ := hl
    rw [g.old il] at hv
    obtain ⟨t, v, hn, hr⟩ := pv.value i hl hv
    exact ⟨t, v, by simp [restrictEnv, il, hn], hr⟩
  imm i c hi := pv.imm i c (g.word hi rfl).2
  fresh i k hi := pv.fresh i k (g.word hi rfl).2
  spEntry i hi := pv.spEntry i (g.word hi rfl).2
  ctx i hi := pv.ctx i (g.word hi rfl).2
  csr i k hi := pv.csr i k (g.word hi rfl).2
  callRet i c k hi := pv.callRet i c k (g.word hi rfl).2
  callExc i c hi := pv.callExc i c (g.word hi rfl).2
  literal i n hi := pv.literal i n (g.word hi rfl).2
  xentry i n hi := pv.xentry i n (g.word hi rfl).2
  xret i hi := pv.xret i (g.word hi rfl).2
  primDesc i n hi := pv.primDesc i n (g.word hi rfl).2
  add i x y hi := pv.add i x y (g.word hi rfl).2
  sub i x y hi := pv.sub i x y (g.word hi rfl).2
  band i x y hi := pv.band i x y (g.word hi rfl).2
  bor i x y hi := pv.bor i x y (g.word hi rfl).2
  bxor i x y hi := pv.bxor i x y (g.word hi rfl).2
  mul i x y hi := pv.mul i x y (g.word hi rfl).2
  shift i s x k op hi ho := pv.shift i s x k op (g.word hi rfl).2 ho
  load i x e m hi hm := pv.load i x e m (g.word hi rfl).2 hm
  setCC i c x y cond r hi hc hr := pv.setCC i c x y cond r (g.word hi rfl).2 hc hr
  opaqueOp i k x y w hi ho := pv.opaqueOp i k x y w (g.word hi rfl).2 ho
  loadNarrow i k x ei c m hi h1 h2 he hm :=
    pv.loadNarrow i k x ei c m (g.word hi rfl).2 h1 h2 (g.word he rfl).2 hm

theorem ValSem.grow (g : SrcGrowW a a') {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {E : WEnv} (vs : ValSem f V a E)
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (dty : ∀ i t v, BeamcProofs.SsaSym.laneOf f (absArena a') i = some t →
      BeamcProofs.SsaSym.denote (absArena a') V i = some v → BeamcProofs.SsaSym.valLane v = t) :
    ValSem f V a' (restrictEnv E a.nodes.val.length) where
  sem i t v hv := by
    simp only [restrictEnv] at hv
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
  denoteTyped := dty

/-- **The src half of `OkStep`**: a growth by value nodes keeps `Ok`, given the new arena's lanes. -/
theorem Ok.grow (g : SrcGrowW a a') (wf : (absArena a').WF)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE) {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {q : certcheck_mach.path_check.P} (h : Ok f V a q)
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (dty : ∀ i t v, BeamcProofs.SsaSym.laneOf f (absArena a') i = some t →
      BeamcProofs.SsaSym.denote (absArena a') V i = some v → BeamcProofs.SsaSym.valLane v = t) :
    Ok f V a' q := by
  refine ⟨KidsIn.grow g wf h.1, fun step lit pol ep e => ?_⟩
  obtain ⟨Ew, ρ, pv, hep, vs, lt, ll, l1, ls, litlt, lslt⟩ := h.2 step lit pol ep e
  refine ⟨restrictEnv Ew a.nodes.val.length, ρ, PathVal.grow g pv, hep, ValSem.grow g vs typed dty,
    lt, fun p hp => LiveSub.grow g h.1 bd (lslt p hp) (ll p hp), l1, LiveSub.grow g h.1 bd litlt ls,
    Nat.lt_of_lt_of_le litlt g.len, fun p hp => Nat.lt_of_lt_of_le (lslt p hp) g.len⟩

end BeamcProofs.RouteB.Cut.Word
