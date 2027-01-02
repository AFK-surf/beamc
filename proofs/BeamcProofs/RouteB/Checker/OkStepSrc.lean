import BeamcProofs.RouteB.Checker.RunOk
import BeamcProofs.SsaSym.SrcGrow
import BeamcProofs.SsaSym.SrcWalk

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

variable {a a' : BeamcCore.Opt.ssa_sym.sym.Arena} {S : Nat → Prop}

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

theorem SrcGrowW.wPre (g : SrcGrowW a a') : wArena a <+: wArena a' := by
  obtain ⟨t, ht⟩ := g.pre
  exact ⟨t.map ofExtractedLeaf, by simp [wArena, ← ht]⟩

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
        exact (hnf e).imp_right fun ⟨ht, hw, h⟩ => ⟨ht, hw, by rwa [same]⟩
    · cases hv
  typed := typed
  denoteTyped := dty

/-- A growth by value nodes adds no literal. -/
theorem LitsIn.grow (g : SrcGrowW a a') (h : LitsIn S a) : LitsIn S a' := by
  intro i n hi
  by_cases il : i < a.nodes.val.length
  · obtain ⟨t, ht⟩ := g.pre
    exact h i n (by rw [← ht, List.getElem?_append_left il] at hi; exact hi)
  · have hv := g.vals i _ (by omega) hi
    simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode] at hv

/-- **The src half of `OkStep`**: a growth by value nodes keeps `Ok` (the new arena well-formed,
its operations typed whenever the old ones were). -/
theorem Ok.grow (g : SrcGrowW a a') (wf : (absArena a').WF)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE) {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {q : certcheck_mach.path_check.P} (h : Ok S f V a q)
    (ty : BeamcProofs.SsaSym.TypedOps f (absArena a) → BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : BeamcProofs.SsaSym.EnvTyped f V) :
    Ok S f V a' q := by
  refine ⟨KidsIn.grow g wf h.1, ⟨wf, bd⟩, LitsIn.grow g h.2.2.1, h.2.2.2.1.prefix g.absPre,
    fun step0 lit0 pol0 ep e bn => ?_⟩
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, inner, cmp, ltOk, pb⟩ := h.2.2.2.2 step0 lit0 pol0 ep e bn
  have typed := ty vs.typed
  have flag : ∀ {l : Nat}, l < a.nodes.val.length → LitFlag (wArena a) ρ l →
      LitFlag (wArena a') ρ l := fun hl => LitFlag.grow g.wPre
    (by simp only [wArena, List.length_map]; exact bd)
    (KidsIn.grow g wf h.1) (fun _ _ => rfl) (by simpa [wArena] using hl)
  refine ⟨restrictEnv Ew a.nodes.val.length, ρ, PathVal.grow g pv, hep,
    ValSem.grow g vs typed (BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf),
    es.keep rfl rfl rfl rfl (fun _ _ h => h), al.grow g.len (fun _ h hi => ⟨h, hi⟩),
    fun now hn => ?_, fun st l p e2 => ?_,
    fun floor hf => (cmp floor hf).extend g.pre h.1 bd rfl (fun _ _ => rfl)
      fun l hl => by obtain ⟨st, p, hm⟩ := hl; exact (inner st l p hm).2.2.1,
    ltOk,
    fun cond v hv hlv hq t w hvn => by
      obtain ⟨hlv0, hc⟩ := hlv
      have hvn' : Ew.valNode cond.val = some (t, w) := by
        change (if cond.val < a.nodes.val.length then Ew.valNode cond.val else none) = some (t, w) at hvn
        rwa [if_pos hc] at hvn
      obtain ⟨tl, htl⟩ := g.pre
      have hv0 : a.nodes.val[cond.val]? = some (.Val v) := by
        rw [← htl, List.getElem?_append_left hc] at hv; exact hv
      exact pb cond v hv0 hlv0 hq t w hvn'⟩
  · obtain ⟨lt, ll, lslt, lf⟩ := lts now hn
    exact ⟨lt, fun p hp => LiveSub.grow g h.1 bd (lslt p hp) (ll p hp),
      fun p hp => Nat.lt_of_lt_of_le (lslt p hp) g.len, fun p hp => flag (lslt p hp) (lf p hp)⟩
  obtain ⟨l1, ls, litlt, lf⟩ := inner st l p e2
  exact ⟨l1, LiveSub.grow g h.1 bd litlt ls, Nat.lt_of_lt_of_le litlt g.len, flag litlt lf⟩

/-- An extracted node whose abstraction is a src node is a value node of the word arena. -/
theorem srcNode_value {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : BeamcProofs.SsaSym.Ext.SrcNode (BeamcProofs.SsaSym.Ext.absNode n)) :
    isValueNode (ofExtractedLeaf n) = true := by
  cases n <;> simp_all [BeamcProofs.SsaSym.Ext.absNode, BeamcProofs.SsaSym.Ext.SrcNode, ofExtractedLeaf,
    BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted, isValueNode]

theorem SrcGrowW.of_abs (pre : absArena a <+: absArena a')
    (ns : BeamcProofs.SsaSym.Ext.NewSrc (absArena a) (absArena a')) : SrcGrowW a a' where
  pre := BeamcProofs.SsaSym.Ext.ext_prefix pre
  vals j n hj hn := srcNode_value (ns j _ (by simpa [absArena] using hj) (by simp [absArena, hn]))

/-- `KidsIn ∧ ArenaWF ∧ LitsIn` of every prefix of `e` (DECIDE, 12-19): what `justOk` needs of the arena
after a `justifies` call, which `justifies` does not keep step by step; it comes from the final
arena's `arena_facts_ok` (LV's composition, `OkStep`'s `Fin` / `src_rows_sound`'s `finPre`). -/
def FinUnder (S : Nat → Prop) (e : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ a : BeamcCore.Opt.ssa_sym.sym.Arena, a.nodes.val <+: e.nodes.val → KidsIn a ∧ ArenaWF a ∧ LitsIn S a

theorem FinUnder.of_prefix {e e' : BeamcCore.Opt.ssa_sym.sym.Arena} (pre : e.nodes.val <+: e'.nodes.val)
    (h : FinUnder S e') : FinUnder S e :=
  fun a ha => h a (ha.trans pre)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`OkStep` for B3's `Ok`** (rule 8's half): the src side of a `Next` row keeps `Ok`, for its output once the
decision it records is true. The
`justifies` half is B3's (`justOk`, with its frame `jframe`: the clauses of `JustifiesFails`). -/
theorem okStep_src {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize}
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps) :
    OkStep V (Ok S f V) (fun a => KidsIn a ∧ ArenaWF a ∧ LitsIn S a) f px b := by
  intro a1 q1 kk w1 a2 q2 w2 row noPair wf lanes nov bound fin ok1
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  -- ar2 ⊑ a2
  obtain ⟨pre2, wfup⟩ : absArena ar2 <+: absArena a2 ∧ ((absArena ar2).WF → (absArena a2).WF) := by
    rcases tn with ⟨-, rfl, -, -⟩ | ⟨-, -, rfl, -, -⟩ | ⟨-, hfa, -, vi, i0, i2, i3, i4, -, ha, -, -, hin, -, hft⟩ | ⟨-, vi, i1, d, ps1, -, -, hj, nov', -, -⟩
    · exact ⟨List.prefix_refl _, id⟩
    · exact ⟨List.prefix_refl _, id⟩
    · have hIR := intern_spec hin nov (by omega)
      refine ⟨hIR.pre, fun wf2 => ?_⟩
      rcases hIR.shape with heq | heq
      · rw [heq]; exact wf2
      · rw [heq]
        intro j o a b node
        by_cases inside : j < (absArena ar2).length
        · rw [List.getElem?_append_left inside] at node
          exact wf2 j o a b node
        · have hj : j = (absArena ar2).length := by
            rcases node with node | node <;>
            · have := (List.getElem?_eq_some_iff.mp node).1; simp at this; omega
          subst hj
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, absNode, BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY] at node
          rcases node with node | node
          · have ⟨_, h1, h2⟩ : o = 28673 ∧ i2.val = a ∧ i3.val = b := by
              simpa using node
            rw [← h1, ← h2]
            have hbound2 : (absArena ar2).length < NONE := by have := hIR.pre.length_le; omega
            have hrel := instr_sym_realizes hq nov2 hbound2
            have hl1 : (absArena ar1).length ≤ (absArena ar2).length := hrel.1.length_le
            have hbound1 : (absArena ar1).length < NONE := by omega
            have g01 : SGrow f a1 ar1 := by
              unfold certcheck_mach.path_check.syms at hs
              exact syms_loop_grow a1 _ _ _ _ _ (SGrow.refl f a1) hs
            obtain ⟨inS0, -, -⟩ := syms_lanes hs nov1 hbound1 hn (fun v i hv ne => (lanes v i hv ne).1)
              (fun v i hv ne => (lanes v i hv ne).2)
              (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))
            exact ⟨Nat.lt_of_lt_of_le (inS0 i2 (by simp [ha])) hl1,
              .inr (Nat.lt_of_lt_of_le (inS0 i3 (by simp [ha])) hl1)⟩
          · have e : Node.fails o a b = Node.op 28673 i2.val i3.val := by
              simp at node
            cases e
    · exact jframe _ _ _ _ _ _ _ _ _ hj nov' (by omega)
  have l2 := pre2.length_le
  have bound2 : (absArena ar2).length < NONE := by omega
  have rel := instr_sym_realizes hq nov2 bound2
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  -- syms
  have g01 : SGrow f a1 ar1 := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow a1 _ _ _ _ _ (SGrow.refl f a1) hs
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  obtain ⟨inS, slen, alanes⟩ := syms_lanes hs nov1 bound1 hn (fun v i hv ne => (lanes v i hv ne).1)
    (fun v i hv ne => (lanes v i hv ne).2)
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))
  rw [BeamcProofs.Ssa.deref_val, huses] at alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := by
    rw [BeamcProofs.Ssa.deref_val, huses] at slen; simpa using slen.symm
  have inS' : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inS y hy
  have hkind : (absInstrSym s3).kind ≠ .unsupported := by
    rcases tn with ⟨hk', -⟩ | ⟨hk', -⟩ | ⟨hk' | hk', -⟩ | ⟨hk' | ⟨hk', -⟩, -⟩ <;> simp [absInstrSym, absKind, hk']
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel hkind hlen inS' alanes dsafe bound2
  -- a1 ⊑ ar2: value nodes, well-formed, typed
  have gW : SrcGrowW a1 ar2 := SrcGrowW.of_abs (p01.trans p12) (NewSrc.trans p12 ns01 ns12)
  have wf2 : (absArena ar2).WF := (w12 (w01 wf).1).1
  have ok2 : Ok S f V ar2 q1 := Ok.grow gW wf2 (by simp [absArena] at bound2; omega) ok1
    (fun t => (w12 (w01 wf).1).2 ((w01 wf).2 t)) envT
  rcases tn with ⟨-, rfl, rfl, -⟩ | ⟨-, -, rfl, -, vi, i1, -, -, -, -, hl⟩ |
      ⟨-, -, -, vi, i0, i2, i3, i4, -, ha, -, -, hin, -, -, ⟨hql, hl⟩, hft⟩ |
      ⟨-, vi, i1, d, ps1, -, hnd, hj, nov', -, -, hl, -⟩
  · exact ⟨ok2, fun _ => ok2⟩
  · exact ⟨ok2, fun _ => Ok.lits hl.1 hl.2 ok2⟩
  · have hIR := intern_spec hin nov (by omega)
    have ns2' : NewSrc (absArena ar2) (absArena a2) := by
      intro j nd hj hnd
      rcases hIR.shape with heq | heq
      · exfalso
        have := (List.getElem?_eq_some_iff.mp hnd).1
        rw [heq] at this; omega
      · rw [heq] at hnd
        have hj' : j = (absArena ar2).length := by
          have := (List.getElem?_eq_some_iff.mp hnd).1; simp at this; omega
        subst hj'
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hnd
        rw [← hnd]
        simp [absNode, BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY, BeamcProofs.SsaSym.Ext.SrcNode]
    have ty2' : TypedOps f (absArena ar2) → TypedOps f (absArena a2) := by
      intro t2
      rcases hIR.shape with heq | heq
      · rw [heq]; exact t2
      · rw [heq]
        intro j o a b node
        by_cases inside : j < (absArena ar2).length
        · have node' : (absArena ar2)[j]? = some (Node.op o a b) ∨ (absArena ar2)[j]? = some (Node.fails o a b) := by
            simpa [List.getElem?_append_left inside] using node
          obtain ⟨ins', out', hsig, hfit⟩ := t2 j o a b node'
          refine ⟨ins', out', hsig, ?_⟩
          have hl2 := fun k (hk : k < (absArena ar2).length) =>
            laneOf_prefix (f := f) (List.prefix_append (absArena ar2)
              [absNode (BeamcCore.Opt.ssa_sym.sym.Node.Op certcheck_mach.OP_IS_FUN_ARITY i2 i3)]) hk
          have wfj := wf2 j o a b node'
          cases ins' with
          | nil => exact hfit
          | cons x xs =>
            cases xs with
            | nil =>
              refine ⟨?_, hfit.2⟩
              rw [hl2 a (Nat.lt_trans wfj.1 inside)]; exact hfit.1
            | cons y ys =>
              cases ys with
              | nil =>
                refine ⟨by rw [hl2 a (Nat.lt_trans wfj.1 inside)]; exact hfit.1, ?_⟩
                cases y with
                | none => exact .inr trivial
                | some t =>
                  rcases hfit.2 with hb | hb
                  · exact .inl hb
                  · exact .inr (by
                      have hblt : b < j := wfj.2.resolve_left (by
                        intro e; simp [e] at hb
                        rw [laneOf, List.getElem?_eq_none (by simp [absArena] at bound; omega)] at hb
                        simp [LaneFits] at hb)
                      rw [hl2 b (Nat.lt_trans hblt inside)]; exact hb)
              | cons _ _ => exact hfit
        · have hj : j = (absArena ar2).length := by
            rcases node with node | node <;>
            · have := (List.getElem?_eq_some_iff.mp node).1; simp at this; omega
          subst hj
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, absNode, BeamcCore.CertCheck.certcheck_mach.OP_IS_FUN_ARITY] at node
          rcases node with node | node
          · have ⟨h0, h1, h2⟩ : o = 28673 ∧ i2.val = a ∧ i3.val = b := by
              simpa using node
            rw [h0, ← h1, ← h2]
            obtain ⟨dsts, pargs, d, u0, u1, rfl, -, hpa, -, hu0t, hu1t⟩ := hft
            have hsyms : symOperands (.Prim dsts .IsFunctionArity pargs none) = [u0, u1] := by
              simp [symOperands, Opt.Extracted.CoreToFullSsa.instrOperands, hpa]
            rw [hsyms, ha] at alanes
            simp only [List.map_cons, List.map_nil] at alanes
            have al0 := alanes 0 u0 rfl
            have al1' := alanes 1 u1 rfl
            have h2lt1 : i2.val < (absArena ar1).length := inS i2 (by simp [ha])
            have h3lt1 : i3.val < (absArena ar1).length := inS i3 (by simp [ha])
            have h2lt2 : i2.val < (absArena ar2).length := Nat.lt_of_lt_of_le h2lt1 l1
            have h3lt2 : i3.val < (absArena ar2).length := Nat.lt_of_lt_of_le h3lt1 l1
            have hl2a : laneOf f (absArena ar2 ++ [absNode (.Op certcheck_mach.OP_IS_FUN_ARITY i2 i3)]) i2.val = laneOf f (absArena ar1) i2.val :=
              laneOf_prefix (p12.trans (List.prefix_append _ _)) h2lt1
            have hl3a : laneOf f (absArena ar2 ++ [absNode (.Op certcheck_mach.OP_IS_FUN_ARITY i2 i3)]) i3.val = laneOf f (absArena ar1) i3.val :=
              laneOf_prefix (p12.trans (List.prefix_append _ _)) h3lt1
            refine ⟨[some .Term, some .Term], .Bool, by unfold opSig; norm_num, ?_, ?_⟩
            · rw [hl2a]; simp [LaneFits, valType, hu0t, valTypeCode, arg] at al0 ⊢; exact al0
            · exact .inr (by rw [hl3a]; simp [LaneFits, valType, hu1t, valTypeCode, arg] at al1' ⊢; exact al1')
          · have e : Node.fails o a b = Node.op 28673 i2.val i3.val := by
              simp at node
            cases e
    have ok2' : Ok S f V a2 q1 :=
      Ok.grow (SrcGrowW.of_abs hIR.pre ns2') (wfup wf2) (by simp [absArena] at bound; omega) ok2
        ty2' envT
    exact ⟨ok2', fun _ => Ok.lits hql hl ok2'⟩
  · obtain ⟨n, rfl⟩ := next_dec_shape hnd
    have okj := justOk _ _ _ _ _ _ _ _ _ hj nov' fin (Ok.lits rfl rfl ok2)
    have okq : Ok S f V a2 q1 := Ok.lits rfl rfl okj
    exact ⟨okq, fun hd => Ok.dec hl.1 hl.2 hd okq⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **A BRANCH-JOIN row keeps `Ok`** (`join_row … = ok (true, …)`, a `Line` marker or a pure
one-def row): the arena grows by source nodes as for a source row (`okStep_src`), the lanes of
the env hold of its new binding, and the literals are untouched. -/
theorem join_row_ok {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' q : certcheck_mach.path_check.P}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (lanes : EnvLanes f ar ps) (ok : Ok S f V ar q) :
    Ok S f V ar' q ∧ (absArena ar').WF ∧ absArena ar <+: absArena ar' ∧ EnvLanes f ar' ps' ∧
      ps'.lits = ps.lits ∧ (ps'.decided, ps'.gc_epochs, ps'.lit_at, ps'.lits_ep, ps'.bars, ps'.next_bar, ps'.alive, ps'.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, hq, -, tk⟩ := join_row_true h
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  have rel := instr_sym_realizes hq nov bound
  have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
  have g01 : SGrow f ar ar1 := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  obtain ⟨inS, slen, alanes⟩ := syms_lanes hs nov1 bound1 hn (fun v i hv ne => (lanes v i hv ne).1)
    (fun v i hv ne => (lanes v i hv ne).2)
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))
  rw [BeamcProofs.Ssa.deref_val, huses] at alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := by
    rw [BeamcProofs.Ssa.deref_val, huses] at slen; simpa using slen.symm
  have inS' : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inS y hy
  have hkind : (absInstrSym s3).kind ≠ .unsupported := by
    rcases tk with ⟨hk', -⟩ | ⟨hk', -⟩ <;> simp [absInstrSym, absKind, hk']
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel hkind hlen inS' alanes dsafe bound
  have gW : SrcGrowW ar ar' := SrcGrowW.of_abs (p01.trans p12) (NewSrc.trans p12 ns01 ns12)
  have wf2 : (absArena ar').WF := (w12 (w01 wf).1).1
  have ok2 : Ok S f V ar' q := Ok.grow gW wf2 (by simp [absArena] at bound; omega) ok
    (fun t => (w12 (w01 wf).1).2 ((w01 wf).2 t)) envT
  refine ⟨ok2, wf2, p01.trans p12, ?_⟩
  rcases tk with ⟨-, rfl, -⟩ | ⟨hk, vi, i1, hv, hne, henv, hl1, hl2, -⟩
  · exact ⟨EnvLanes.grow (p01.trans p12) lanes, rfl, rfl⟩
  refine ⟨fun v i hv' ne => ?_, hl1, hl2⟩
  rw [henv] at hv'
  by_cases e : vi.val = v.val
  · rw [← e] at hv'
    have hi : i = i1.val := by
      have h2 : ((envOf ps).set vi.val i1.val)[vi.val]? = some i := hv'
      rw [List.getElem?_set_self'] at h2
      cases hx : (envOf ps)[vi.val]? <;> simp_all
    subst hi
    have hd : (absInstrSym s3).defs = [(vi, i1.val)] := by simp [absInstrSym, hv]
    have hk' : (absInstrSym s3).kind = .pure := by simp [absInstrSym, absKind, hk]
    obtain ⟨lt, ln⟩ := pure_def_lane rel hk' hd hne hlen inS' alanes dsafe (Nat.le_of_lt bound)
    have ev : v = vi := UScalar.eq_of_val_eq e.symm
    subst ev
    exact ⟨lt, ln⟩
  · rw [List.getElem?_set_ne e] at hv'
    obtain ⟨lt, ln⟩ := lanes v i hv' ne
    exact ⟨Nat.lt_of_lt_of_le lt (p01.trans p12).length_le, by rw [laneOf_prefix (p01.trans p12) lt]; exact ln⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- An accepted join row only extends the arena (whatever the walk invariant). -/
theorem join_row_prefix {f : BeamcCore.Opt.ssa.SsaFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (h : certcheck_mach.path_check.join_row ar f ps ins saved = ok (true, ar', ps', saved'))
    (bound : (absArena ar').length < NONE) : absArena ar <+: absArena ar' ∧ ar'.overflow = false := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, hq, nov, -⟩ := join_row_true h
  have pre12 := (instr_sym_realizes hq nov bound).1
  have bound1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt pre12.length_le bound
  unfold certcheck_mach.path_check.syms at hs
  exact ⟨(syms_loop_prefix ar ar _ _ _ _ (fun _ _ => List.prefix_refl _) hs nov1 bound1).trans pre12, nov⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- What `join_cond`'s first loop keeps, from its start `(ar0, ps0)`: no overflow; the arena
extends `ar0`; and, given the walk invariant at the start, the walk invariant, well-formedness and
lanes of the env, with the literals untouched. -/
def JInv (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (q ps0 : certcheck_mach.path_check.P)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ar.overflow = false ∧ ((absArena ar).length < NONE →
    absArena ar0 <+: absArena ar ∧
    (Ok S f V ar0 q → (absArena ar0).WF → EnvLanes f ar0 ps0 →
      Ok S f V ar q ∧ (absArena ar).WF ∧ EnvLanes f ar ps ∧ ps.lits = ps0.lits ∧ (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples) = (ps0.decided, ps0.gc_epochs, ps0.lit_at, ps0.lits_ep, ps0.bars, ps0.next_bar, ps0.alive, ps0.lit_tuples)))

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
theorem JInv.start {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {q ps0 : certcheck_mach.path_check.P}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} (nov : ar0.overflow = false) : JInv S f V q ps0 ar0 ar0 ps0 :=
  ⟨nov, fun _ => ⟨List.prefix_refl _, fun ok wf ln => ⟨ok, wf, ln, rfl, rfl⟩⟩⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `join_cond`'s first loop, accepted (every row a join row): `JInv` from start to end. -/
theorem join_loop0_ok {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {q ps0 : certcheck_mach.path_check.P}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} (envT : EnvTyped f V) (dsafe : DstSafe f) {t : Std.Usize}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)} {k : Std.Usize}
    (h : certcheck_mach.path_check.join_cond_loop0 ar f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types ps t saved true k = ok (ar', ps', saved', true))
    (inv : JInv S f V q ps0 ar0 ar ps) : JInv S f V q ps0 ar0 ar' ps' := by
  unfold certcheck_mach.path_check.join_cond_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
        alloc.vec.Vec (Std.Usize × Std.U32) × Bool × Std.Usize) =>
      st.2.2.2.1 = true → JInv S f V q ps0 ar0 st.1 st.2.1)
    (fun (r : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P ×
        alloc.vec.Vec (Std.Usize × Std.U32) × Bool) =>
      r.2.2.2 = true → JInv S f V q ps0 ar0 r.1 r.2.1) ?_ ?_ _ _ (fun _ => inv) h rfl
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ x' I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, ex, hok1, -, sb, si, -, -, hj⟩ | ⟨e, -⟩
    · cases ex
      intro hok2
      have hok2' : ok2 = true := hok2
      subst hok2'
      have J1 := I1 hok1
      obtain ⟨-, -, -, -, -, -, -, -, -, nov2, -⟩ := join_row_true hj
      refine ⟨nov2, fun bound2 => ?_⟩
      obtain ⟨pre12, -⟩ := join_row_prefix hj bound2
      obtain ⟨pre01, cond⟩ := J1.2 (Nat.lt_of_le_of_lt pre12.length_le bound2)
      refine ⟨pre01.trans pre12, fun ok0 wf0 ln0 => ?_⟩
      obtain ⟨ok1', wf1, ln1, l1, l2⟩ := cond ok0 wf0 ln0
      obtain ⟨ok2', wf2, -, ln2, m1, m2⟩ := join_row_ok hj envT dsafe wf1 nov2 bound2 ln1 ok1'
      exact ⟨ok2', wf2, ln2, m1.trans l1, m2.trans l2⟩
    · cases e
  · rintro ⟨ar1, ps1, sv1, ok1, k1⟩ r I1 step
    dsimp only at step
    rcases join_loop0_body step with ⟨ar2, ps2, sv2, ok2, k2, e, -⟩ | ⟨e, -⟩
    · cases e
    · cases e
      exact I1

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`ok_src_join`** (BRANCH-JOIN, #1820): the walk invariant across a branch's false edge taken
by joining (`justifies` did not decide `cond`; `branch_join_step` justified the true successor's
`c2 = false` on the same false edge). From `Ok` at the arena after the terminator's operands to
`Ok` at the arena after the join, for the walk state the join leaves and for the one it started from. -/
theorem ok_src_join {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {arm : Std.U32}
    {ar1 ar2 ar3 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps1 ps' : certcheck_mach.path_check.P}
    {d : BeamcCore.Opt.certfmt.Decision} {cond : Std.U32} {holds : Bool} {w w1 w2 w' : Std.U64}
    {edges : Slice (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)}
    (hjs : certcheck_mach.path_check.justifies ar1 ps1 px d cond holds w = ok (false, ar2, w1))
    (nov2 : ar2.overflow = false)
    (hbvj : certcheck_mach.path_check.bool_val_justified ar2 f ps1 d cond holds w1 = ok (false, ar3, w2))
    (nov3 : ar3.overflow = false)
    (hbj : certcheck_mach.path_check.branch_join_step ar3 f px ps1 d b edges arm false w2 = ok (true, ar', ps', w'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframeAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOkAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps)
    (bvjFrameAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (bvjOkAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps)
    (fin : FinUnder S ar') (lits1 : ps1.lits = ps.lits) (litat1 : (ps1.decided, ps1.gc_epochs, ps1.lit_at, ps1.lits_ep, ps1.bars, ps1.next_bar, ps1.alive, ps1.lit_tuples) = (ps.decided, ps.gc_epochs, ps.lit_at, ps.lits_ep, ps.bars, ps.next_bar, ps.alive, ps.lit_tuples)) :
    absArena ar1 <+: absArena ar' ∧
      (Ok S f V ar1 ps → (absArena ar1).WF → EnvLanes f ar1 ps1 →
        Ok S f V ar' ps' ∧ Ok S f V ar' ps ∧ (absArena ar').WF) := by
  obtain ⟨-, c2, arJ, hjc, hc, hj2⟩ := branch_join_step_join hbj
  obtain ⟨t, arL, psL, saved, uses, ops, hl0, novL, hs, novJ, hl1⟩ := join_cond_some hjc hc
  -- prefixes, from the end back
  obtain ⟨preJ, wfJ⟩ := jframeAny _ _ _ _ _ _ _ _ _ _ hj2 nov bound
  have boundJ : (absArena arJ).length < NONE := Nat.lt_of_le_of_lt preJ.length_le bound
  have g : SGrow f arL arJ := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow arL _ _ _ _ _ (SGrow.refl f arL) hs
  obtain ⟨pLJ, nsLJ, wLJ⟩ := g novJ boundJ
  have boundL : (absArena arL).length < NONE := Nat.lt_of_le_of_lt pLJ.length_le boundJ
  have JL := join_loop0_ok (S := S) (q := ps1) envT dsafe hl0 (JInv.start nov3)
  obtain ⟨p3L, condL⟩ := JL.2 boundL
  have bound3 : (absArena ar3).length < NONE := Nat.lt_of_le_of_lt p3L.length_le boundL
  obtain ⟨p23, wf23⟩ := bvjFrameAny _ _ _ _ _ _ _ _ _ hbvj nov3 bound3
  have bound2 : (absArena ar2).length < NONE := Nat.lt_of_le_of_lt p23.length_le bound3
  obtain ⟨p12, wf12⟩ := jframeAny _ _ _ _ _ _ _ _ _ _ hjs nov2 bound2
  refine ⟨p12.trans (p23.trans (p3L.trans (pLJ.trans preJ))), fun ok1 wf1 ln1 => ?_⟩
  -- the walk invariant along the chain
  have fin2 := fin ar2 (ext_prefix (p23.trans (p3L.trans (pLJ.trans preJ))))
  have fin3 := fin ar3 (ext_prefix (p3L.trans (pLJ.trans preJ)))
  have ok2 : Ok S f V ar2 ps1 := justOkAny _ _ _ _ _ _ _ _ _ _ hjs fin2 (Ok.lits lits1 litat1 ok1)
  have ok3 : Ok S f V ar3 ps1 := bvjOkAny _ _ _ _ _ _ _ _ _ hbvj fin3 ok2
  have wf3 := wf23 (wf12 wf1)
  have ln3 : EnvLanes f ar3 ps1 := EnvLanes.grow (p12.trans p23) ln1
  obtain ⟨okL, wfL, -, lL1, lL2⟩ := condL ok3 wf3 ln3
  have okJ : Ok S f V arJ ps1 := Ok.grow (SrcGrowW.of_abs pLJ nsLJ) (wLJ wfL).1
    (by simp [absArena] at boundJ; omega) okL (wLJ wfL).2 envT
  obtain ⟨m1, m2⟩ := join_loop1_lits hl1
  have okJ' : Ok S f V arJ ps' := Ok.lits (m1.trans lL1) (m2.trans lL2) okJ
  have okE := justOkAny _ _ _ _ _ _ _ _ _ _ hj2 (fin ar' (List.prefix_refl _)) okJ'
  exact ⟨okE, Ok.lits ((m1.trans lL1).trans lits1).symm ((m2.trans lL2).trans litat1).symm okE, wfJ (wLJ wfL).1⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `Ok` across a `Jump` / `Branch` terminator (`src_term = Edge`): forward, from the segment's
`Ok ar ps` to the arena of the edge and, once the decision recorded is true (`NewDec`, from the edge's run:
`src_edge_sound`), to its walk state (before `bind_params`). -/
theorem ok_src_goto {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {arm : Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hterm : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Edge t a, ar', ps', w'))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (envT : EnvTyped f V)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps)
    (dsafe : DstSafe f) (lanes : EnvLanes f ar ps)
    (jframeAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOkAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (b, ar', w') →
      KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps)
    (bvjFrameAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (bvjOkAny : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps d (node : Std.U32) (holds b : Bool) w ar' w',
      certcheck_mach.path_check.bool_val_justified ar f ps d node holds w = ok (b, ar', w') →
      KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps)
    (fin : FinUnder S ar') (ok : Ok S f V ar ps) :
    Ok S f V ar' ps ∧ (NewDec (absArena ar') V ps ps' → Ok S f V ar' ps') ∧ (absArena ar').WF := by
  obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, hcase⟩ :=
    src_term_goto hterm hb hj
  have bound1 : (absArena ar1).length < NONE := by
    rcases hcase with ⟨-, rfl, -, -⟩ | ⟨-, -, d, ps1, -, hjs, nov', -⟩ |
        ⟨-, -, d, ps1, ar2, w1, ar3, w2, hnd, hjs, nov2, hbvj, nov3, hbj, nov'⟩
    · omega
    · rcases hjs with hj0 | ⟨ar2, w1, hj0, nov2, hbv⟩
      · have := (jframe _ _ _ _ _ _ _ _ _ hj0 nov' (by omega)).1.length_le; omega
      · have p2 := (bvjFrameAny _ _ _ _ _ _ _ _ _ hbv nov' (by omega)).1
        have := (jframeAny _ _ _ _ _ _ _ _ _ _ hj0 nov2 (by have := p2.length_le; omega)).1.length_le
        have := p2.length_le; omega
    · obtain ⟨n, rfl⟩ := next_dec_shape hnd
      have := (ok_src_join hjs nov2 hbvj nov3 hbj nov' (by omega) envT dsafe jframeAny justOkAny bvjFrameAny bvjOkAny fin rfl rfl).1.length_le
      omega
  have g01 : SGrow f ar ar1 := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  have ok1 : Ok S f V ar1 ps := Ok.grow (SrcGrowW.of_abs p01 ns01) (w01 wf).1
    (by simp [absArena] at bound1; omega) ok (w01 wf).2 envT
  rcases hcase with ⟨-, rfl, rfl, -⟩ | ⟨-, -, d, ps1, hnd, hjs, nov', _, -, rfl⟩ | ⟨-, -, d, ps1, ar2, w1, ar3, w2, hnd, hjs, nov2, hbvj, nov3, hbj, nov'⟩
  · exact ⟨ok1, fun _ => ok1, (w01 wf).1⟩
  · obtain ⟨n, rfl⟩ := next_dec_shape hnd
    rcases hjs with hj0 | ⟨ar2, w1, hj0, nov2, hbv⟩
    · have okj := justOk _ _ _ _ _ _ _ _ _ hj0 nov' (fin _ (List.prefix_refl _)) (Ok.lits rfl rfl ok1)
      have okq : Ok S f V ar' ps := Ok.lits rfl rfl okj
      exact ⟨okq, fun hd => Ok.dec (q := ps) rfl rfl hd okq, (jframe _ _ _ _ _ _ _ _ _ hj0 nov' (by omega)).2 (w01 wf).1⟩
    · have p2 := bvjFrameAny _ _ _ _ _ _ _ _ _ hbv nov' (by omega)
      have p1 := jframeAny _ _ _ _ _ _ _ _ _ _ hj0 nov2 (by have := p2.1.length_le; omega)
      have fin2 := fin ar2 (ext_prefix p2.1)
      have ok2 := justOkAny _ _ _ _ _ _ _ _ _ _ hj0 fin2 (Ok.lits rfl rfl ok1)
      have okj := bvjOkAny _ _ _ _ _ _ _ _ _ hbv (fin _ (List.prefix_refl _)) ok2
      have okq : Ok S f V ar' ps := Ok.lits rfl rfl okj
      exact ⟨okq, fun hd => Ok.dec (q := ps) rfl rfl hd okq, p2.2 (p1.2 (w01 wf).1)⟩
  · -- BRANCH-JOIN (#1820)
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    obtain ⟨okJ, okp, wfJ⟩ := (ok_src_join hjs nov2 hbvj nov3 hbj nov' (by omega) envT dsafe jframeAny justOkAny bvjFrameAny bvjOkAny fin rfl rfl).2
      ok1 (w01 wf).1 (EnvLanes.grow p01 lanes)
    exact ⟨okp, fun _ => okJ, wfJ⟩

set_option maxHeartbeats 1000000 in
open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `Ok` across a taken failure row (`src_row … true = Left t a`): at the new arena, and for the new walk state once
the decision recorded is true (`src_taken_sound`). -/
theorem ok_src_taken {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {b k : Std.Usize}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (row : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w'))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (lanes : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
      i < (absArena ar).length ∧ (laneOf f (absArena ar) i).map valTypeCode = (valType f v).map valTypeCode)
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → Ok S f V ar ps → Ok S f V ar' ps)
    (fin : FinUnder S ar') (ok : Ok S f V ar ps)
    -- U1 (a BIF call whose exception check decided it raised): rule 6's barrier pairing
    -- (`pair_barrier_ok`, P1) and the exception check's decision keep `Ok`.
    (u1 : ∀ blk ins s3 ar2, f.blocks.val[b.val]? = some blk → blk.instrs.val[k.val]? = some ins →
      TakenExc f px ps w ins s3 ar2 ar' ps' w' t →
      Ok S f V ar' ps ∧ (NewDec (absArena ar') V ps ps' → Ok S f V ar' ps') ∧ (absArena ar').WF)
    (u1p : ∀ blk ins s3 ar2, f.blocks.val[b.val]? = some blk → blk.instrs.val[k.val]? = some ins →
      TakenPrimBo f px ps w ins s3 ar2 ar' ps' w' t →
      Ok S f V ar' ps ∧ (NewDec (absArena ar') V ps ps' → Ok S f V ar' ps') ∧ (absArena ar').WF)
    (u1b : ∀ blk dst m fn bargs exc b2 (args : alloc.vec.Vec Std.U32) ar1, f.blocks.val[b.val]? = some blk →
      blk.instrs.val[k.val]? = some (.CallBif dst m fn bargs exc) →
      ps.bars.val[ps.next_bar.val]? = some b2 →
      b2.op = certcheck_mach.path_check.B_CALL_APPLY →
      certcheck_mach.path_check.exit_block exc = Result.ok t →
      t ≠ ssa_sym.sym.NONE →
      certcheck_mach.path_check.call_bif_apply_row ar1 f px ps dst m fn bargs.deref args.deref
        (.CallBif dst m fn bargs exc) t true w = Result.ok (.Left t a, ar', ps', w') →
      Ok S f V ar' ps ∧ (NewDec (absArena ar') V ps ps' → Ok S f V ar' ps') ∧ (absArena ar').WF) :
    Ok S f V ar' ps ∧ (NewDec (absArena ar') V ps ps' → Ok S f V ar' ps') ∧ (absArena ar').WF := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, htk⟩ :=
    src_row_taken row
  rcases htk with ⟨-, s3, ar2, hq, nov2, tk⟩ | ⟨dst, m, fn, bargs, exc, b2, rfl, hb2, hb2op, hexc, hne, -, hcb⟩
  swap
  · exact u1b blk dst m fn bargs exc b2 args ar1 hb hk hb2 hb2op hexc hne hcb
  rcases tk with tk | tk | tk
  case inr.inl => exact u1 blk ins s3 ar2 hb hk tk
  case inr.inr => exact u1p blk ins s3 ar2 hb hk tk
  obtain ⟨hk', vi, i1, d, ps1, hdefs, hnd, hj, nov', hx, _, -, rfl⟩ := tk
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  obtain ⟨pre2, wfup⟩ := jframe _ _ _ _ _ _ _ _ _ hj nov' (by omega)
  have bound2 : (absArena ar2).length < NONE := by have := pre2.length_le; omega
  have rel := instr_sym_realizes hq nov2 bound2
  have bound1 : (absArena ar1).length < NONE := by have := rel.1.length_le; omega
  have g01 : SGrow f ar ar1 := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  obtain ⟨inS, slen, alanes⟩ := syms_lanes hs nov1 bound1 hn (fun v i hv ne => (lanes v i hv ne).1)
    (fun v i hv ne => (lanes v i hv ne).2)
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))
  rw [BeamcProofs.Ssa.deref_val, huses] at alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := by
    rw [BeamcProofs.Ssa.deref_val, huses] at slen; simpa using slen.symm
  have inS' : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inS y hy
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel (by rcases hk' with hk' | ⟨hk', -⟩ <;> simp [absInstrSym, absKind, hk']) hlen inS' alanes dsafe bound2
  have gW : SrcGrowW ar ar2 := SrcGrowW.of_abs (p01.trans p12) (NewSrc.trans p12 ns01 ns12)
  have wf2 : (absArena ar2).WF := (w12 (w01 wf).1).1
  have ok2 : Ok S f V ar2 ps := Ok.grow gW wf2 (by simp [absArena] at bound2; omega) ok
    (fun t => (w12 (w01 wf).1).2 ((w01 wf).2 t)) envT
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  have okj := justOk _ _ _ _ _ _ _ _ _ hj nov' (fin _ (List.prefix_refl _)) (Ok.lits rfl rfl ok2)
  have okq : Ok S f V ar' ps := Ok.lits rfl rfl okj
  exact ⟨okq, fun hd => Ok.dec (q := ps) rfl rfl hd okq, wfup wf2⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- One src intern keeps `Ok` (a value node over existing operands, typed if the arena was). -/
theorem Ok.intern {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {A A' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q : certcheck_mach.path_check.P} {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern A n = ok (id, A')) (nov : A'.overflow = false)
    (bound : (absArena A').length < NONE) (src : SrcNode (absNode n))
    (below : (absNode n).Below (absArena A).length)
    (ty : TypedOps f (absArena A) → TypedOps f (absArena A'))
    (envT : EnvTyped f V) (ok : Ok S f V A q) :
    Ok S f V A' q ∧ InternR (absArena A) (absNode n) (absArena A') id.val := by
  obtain ⟨-, r⟩ := intern_full h nov bound
  have wf := ok.2.1.1
  refine ⟨Ok.grow (SrcGrowW.of_abs r.pre (r.newSrc src)) (r.wf wf below)
    (by simp [absArena] at bound; omega) ok ty envT, r⟩

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

local macro "bad_if " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (cases $hc:ident : $c
             case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := BeamcProofs.SsaSym.Ext.iteB_f $hc:ident $h:ident))

local macro "bad_ifp " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (by_cases $hc:ident : $c
             · exact absurd (BeamcProofs.SsaSym.Ext.iteP_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := BeamcProofs.SsaSym.Ext.iteP_f $hc:ident $h:ident))

/-- The select kind `switch_cond` decides: `ta` for a `TupleArity` switch (U2). -/
def swKind : Bool → BeamcProofs.Spec.FullSsa.SelectKind
  | true => .tupleArity
  | false => .exact

/-- A tuple of arity `n`, as the `TupleArity` select tests it. -/
theorem arity_matches (fs : List BeamcProofs.Spec.FullVal) {n : Int} (hn : 0 ≤ n) :
    BeamcProofs.Spec.FullSsa.SelectKind.tupleArity.matches (.tuple fs) (.int n) = (fs.length == n.toNat) := by
  change (BeamcProofs.Spec.FullVal.int ((fs.length : Nat) : Int)).exactEq (.int n) = _
  simp only [BeamcProofs.Spec.FullVal.exactEq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor <;> intro h <;> omega

open BeamcProofs.SsaSym in
/-- `OP_TEST_ARITY` on a tuple and a key `n ≥ 0`. -/
theorem evalOpX_arity (names : List String) (fs : List BeamcProofs.Spec.FullVal) {n : Int} (hn : 0 ≤ n) :
    evalOpX names 10 (.tuple fs) (some (.int n)) = some (.bool (fs.length == n.toNat)) :=
  (if_pos hn : (if 0 ≤ n then some (BeamcProofs.Spec.FullVal.bool (fs.length == n.toNat)) else none) = _)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `switch_cond`, not refused: the case key's leaf, then the test node `Op(o, v, k)` over it —
`OP_CMP` for an exact switch, `OP_TEST_ARITY` for a `TupleArity` one (U2) — whose value says whether the
select's case matches (on a tuple, for `OP_TEST_ARITY`). -/
theorem switchCond_ok {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ta : Bool} {key : BeamcCore.Opt.ssa.SwitchKey}
    {v cond : Std.U32} (h : certcheck_mach.path_check.switch_cond A ta v key = ok (cond, A'))
    (hcn : cond ≠ ssa_sym.sym.NONE) :
    ∃ (k : Std.U32) (A1 : BeamcCore.Opt.ssa_sym.sym.Arena) (n : BeamcCore.Opt.ssa_sym.sym.Node) (o : Std.U16),
      ssa_sym.sym.Arena.intern A n = ok (k, A1) ∧ IsLeafNode (absNode n) ∧ SrcNode (absNode n) ∧
      (∀ (E : Env), denote [absNode n] E 0 = some (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey key)) ∧
      (∀ g, laneOf g [absNode n] 0 = some .Term) ∧
      ssa_sym.sym.Arena.intern A1 (.Op o v k) = ok (cond, A') ∧
      opSig o.val = some ([some .Term, some .Term], .Bool) ∧
      ∀ (names : List String) (x : BeamcProofs.Spec.FullVal), (ta = true → ∃ fs, x = .tuple fs) →
        evalOpX names o.val x (some (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey key)) =
          some (.bool ((swKind ta).matches x (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey key))) := by
  have cmpv : (ssa_sym.ssa.OP_CMP : Std.U16).val = 200 := by unfold ssa_sym.ssa.OP_CMP; rfl
  have arv : (ssa_sym.ssa.OP_TEST_ARITY : Std.U16).val = 10 := by unfold ssa_sym.ssa.OP_TEST_ARITY; rfl
  unfold certcheck_mach.path_check.switch_cond at h
  cases key with
  | Small x =>
    cases ta with
    | false =>
      replace h := iteB_f (c := false) rfl h
      bindv h as ⟨k, A1⟩ with hk
      exact ⟨k, A1, _, _, hk, by simp [absNode, IsLeafNode], by simp [absNode, SrcNode],
        fun E => by simp [absNode, denote, BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey],
        fun g => by simp [absNode, laneOf_single], iteB_f (c := false) rfl h,
        by rw [cmpv]; exact opSig_cmp (c := 0) (by omega), fun _ _ _ => by rw [cmpv]; rfl⟩
    | true =>
      replace h := iteB_t (c := true) rfl h
      by_cases hx : x < 0#i64
      · obtain ⟨e, -⟩ := Prod.mk.inj (Result.ok_injective (iteP_t hx h))
        exact absurd e.symm hcn
      replace h := iteP_f hx h
      have hx0 : 0 ≤ x.val := by scalar_tac
      bindv h as ⟨k, A1⟩ with hk
      refine ⟨k, A1, _, _, hk, by simp [absNode, IsLeafNode], by simp [absNode, SrcNode],
        fun E => by simp [absNode, denote, BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey],
        fun g => by simp [absNode, laneOf_single], iteB_t (c := true) rfl h,
        by rw [arv]; rfl, fun names y hy => ?_⟩
      obtain ⟨fs, rfl⟩ := hy rfl
      have e : (swKind true).matches (.tuple fs)
          (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (.Small x)) = (fs.length == x.val.toNat) :=
        arity_matches fs hx0
      rw [arv, e]
      exact evalOpX_arity names fs hx0
  | Atom x =>
    cases ta with
    | true =>
      obtain ⟨e, -⟩ := Prod.mk.inj (Result.ok_injective (iteB_t (c := true) rfl h))
      exact absurd e.symm hcn
    | false =>
      replace h := iteB_f (c := false) rfl h
      bindv h as ⟨k, A1⟩ with hk
      exact ⟨k, A1, _, _, hk, by simp [absNode, IsLeafNode], by simp [absNode, SrcNode],
        fun E => by simp [absNode, denote, BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey],
        fun g => by simp [absNode, laneOf_single], h,
        by rw [cmpv]; exact opSig_cmp (c := 0) (by omega), fun _ _ _ => by rw [cmpv]; rfl⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
theorem denoteFails_op {A : Arena} {E : Env} {i o a b : Nat} (h : A[i]? = some (.op o a b)) :
    denoteFails A E i = none := by
  unfold denoteFails; rw [h]

/-- Whether a value is a tuple: `OP_TYPE_TEST + 12`. -/
def isTup : BeamcProofs.Spec.FullVal → Bool
  | .tuple _ => true
  | _ => false

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- The denotation of `is_tuple`'s node `Op(OP_TYPE_TEST + 12, a, NONE)` (U2). -/
theorem denote_isTuple {A : Arena} {E : Env} {i a : Nat} {va : BeamcProofs.Spec.FullVal} (wf : A.WF)
    (h : A[i]? = some (.op 112 a NONE)) (da : denote A E a = some va) :
    denote A E i = some (.bool (isTup va)) := by
  rw [BeamcProofs.SsaSym.denote_op E wf h, da]
  dsimp only
  rw [if_pos rfl]
  cases va <;> rfl

set_option maxHeartbeats 1000000 in
open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **One case of `src_switch`'s loop** (accepted, not overflowed): the case's key and the compare
node are src nodes (`Ok` kept, typed), the decision is justified, and its value says whether the
select's case matches the selector (a tuple, for a `TupleArity` switch). -/
theorem switch_step {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {ta : Bool} {a : Std.Usize} {vsym : Std.U32} {last : Std.Usize}
    {v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {v2 : alloc.vec.Vec Std.U32} {i : Std.U32}
    {ps : certcheck_mach.path_check.P} {work : Std.U64} {j : Std.Usize}
    {n1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {t1 : alloc.vec.Vec Std.U32} {i1 : Std.U32}
    {ps1 : certcheck_mach.path_check.P} {w1 : Std.U64} {j1 : Std.Usize}
    (h : certcheck_mach.path_check.src_switch_loop.body px cases ta a vsym last v1 v2 i false ps work true j =
      ok (ControlFlow.cont (n1, t1, i1, false, ps1, w1, true, j1)))
    (bound : (absArena ⟨n1, t1, i1, false⟩).length < NONE)
    (vlt : vsym.val < (absArena ⟨v1, v2, i, false⟩).length)
    (vlane : (laneOf f (absArena ⟨v1, v2, i, false⟩) vsym.val).map valTypeCode = some (valTypeCode .Term))
    (envT : EnvTyped f V)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (just : JustifiesFails V (Ok S f V)) (swr : SwRangeOk S f V) (fin : FinUnder S ⟨n1, t1, i1, false⟩)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    {q : certcheck_mach.path_check.P} (hq : ∃ n dv, ps = {q with next_dec := n, decided := dv})
    (ok : Ok S f V ⟨v1, v2, i, false⟩ q) :
    j.val + 1 = j1.val ∧ j < last ∧ absArena ⟨v1, v2, i, false⟩ <+: absArena ⟨n1, t1, i1, false⟩ ∧
      Ok S f V ⟨n1, t1, i1, false⟩ q ∧ (∃ n dv, ps1 = {q with next_dec := n, decided := dv}) ∧
      ∀ vval, (ta = true → ∃ fs, vval = .tuple fs) →
        denote (absArena ⟨v1, v2, i, false⟩) V vsym.val = some vval →
        NewDec (absArena ⟨v1, v2, i, false⟩) V q ps →
        NewDec (absArena ⟨n1, t1, i1, false⟩) V q ps1 ∧ ∃ hj : j.val < cases.val.length,
          ((swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j.val]'hj).key) =
            decide (j = a)) ∨
          (j = a ∧ ∃ j' : Nat, ∃ hj' : j' < cases.val.length,
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hj').key) = true ∧
            (∀ i (hi : i < j'),
              (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[i]'(Nat.lt_trans hi hj')).key) = false) ∧
            (cases.val[j']'hj').target = (cases.val[j.val]'hj).target ∧
            (cases.val[j']'hj').args = (cases.val[j.val]'hj).args) := by
  unfold certcheck_mach.path_check.src_switch_loop.body at h
  replace h := iteB_t (c := true) rfl h
  by_cases hjl : j < last
  swap
  · have e := Result.ok_injective (iteP_f hjl h); simp at e
  replace h := iteP_t hjl h
  bindv h as sc with hsc
  bindv h as ⟨cond, ar1⟩ with hc0
  bindv h as ⟨ar2, psx, work1, ok2⟩ with hjs
  bindv h as ok3 with hok3
  bindv h as j2 with hj2
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨en, et, ei, eo, rfl, rfl, rfl, rfl⟩ := e
  have ar2eq : ar2 = ⟨n1, t1, i1, false⟩ := by
    cases ar2; simp only at en et ei eo; subst en et ei eo; rfl
  subst ar2eq
  by_cases hcn : cond = ssa_sym.sym.NONE
  · rw [if_pos hcn] at hjs
    have := Result.ok_injective hjs; simp at this; obtain ⟨-, -, -, rfl⟩ := this
    simp at hok3
  obtain ⟨k, ar, kn, o, hki, kleaf, ksrc, kden, klane, hc, osig, oev⟩ := switchCond_ok hc0 hcn
  rw [if_neg hcn] at hjs
  bindv hjs as ⟨od, ps2⟩ with hnd
  -- the decision was taken and justified
  rcases od with _ | d
  · have := Result.ok_injective hjs; simp at this; obtain ⟨-, -, -, rfl⟩ := this
    simp at hok3
  bindv hjs as ⟨jb, ar3, work2⟩ with hjust
  have nov3_out : (⟨n1, t1, i1, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena).overflow = false := rfl
  obtain ⟨nn, hps2_eq⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  obtain ⟨nq, dq, hq⟩ := hq
  -- helper for `ar -> ar1` common to both `jb = true` and `jb = false` (range-taken)
  have step_init (pre13 : absArena ar1 <+: absArena ⟨n1, t1, i1, false⟩)
      (nov1 : ar1.overflow = false) :
      (absArena ar).length < NONE ∧ absArena ⟨v1, v2, i, false⟩ <+: absArena ar1 ∧
      Ok S f V ar1 q ∧ k.val < (absArena ar).length ∧ k.val ≠ NONE ∧
      (absArena ar1)[cond.val]? = some (.op o.val vsym.val k.val) ∧
      denote (absArena ar1) V k.val =
        some (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey
          (cases.val[j.val]'(BeamcProofs.Ssa.sidx_ok _ _ _ hsc).1).key) := by
    have l13 := pre13.length_le
    have bound1 : (absArena ar1).length < NONE := by omega
    obtain ⟨-, r2⟩ := intern_full hc nov1 bound1
    have boundk : (absArena ar).length < NONE := by have := r2.pre.length_le; omega
    have novk : ar.overflow = false := by
      cases e : ar.overflow
      · rfl
      · have := intern_ov hc e; rw [nov1] at this; cases this
    obtain ⟨-, r1⟩ := intern_full hki novk boundk
    have wf0 := ok.2.1.1
    obtain ⟨okk, -⟩ := Ok.intern hki novk boundk ksrc (by cases h : absNode kn <;> simp_all [IsLeafNode, Node.Below])
      (fun t => r1.typed_leaf kleaf t wf0 (by omega)) envT ok
    have klt : k.val < (absArena ar).length := (List.getElem?_eq_some_iff.mp r1.get).1
    have vlt' : vsym.val < (absArena ar).length := Nat.lt_of_lt_of_le vlt r1.pre.length_le
    have wfk : (absArena ar).WF := okk.2.1.1
    have o14 : o.val ≠ 14 := by
      intro e; rw [e] at osig; simp [opSig] at osig
    have opn : absNode (.Op o vsym k) = .op o.val vsym.val k.val := by simp [absNode, o14]
    have knn : k.val ≠ NONE := by omega
    obtain ⟨ok1', -⟩ := Ok.intern hc nov1 bound1 (by rw [opn]; trivial)
      (by rw [opn]; exact ⟨vlt', .inr klt⟩)
      (fun t => by
        refine r2.typed_op (o := o.val) (a := vsym.val) (b := k.val) (by rw [opn]; exact .inl rfl) ?_ vlt'
          (.inr klt) t wfk (by omega)
        refine ⟨[some .Term, some .Term], .Bool, osig, ?_, .inr ?_⟩
        · simp only [LaneFits]; rw [laneOf_prefix r1.pre vlt]; exact vlane
        · simp only [LaneFits]; rw [laneOf_get r1.get, klane]; rfl) envT okk
    refine ⟨boundk, r1.pre.trans r2.pre, ok1', klt, knn, ?_, ?_⟩
    · rw [← opn]; exact r2.get
    · rw [denote_prefix V r2.pre _ klt, denote_leaf V kleaf r1.get]
      have hsc_eq := (BeamcProofs.Ssa.sidx_ok _ _ _ hsc).2
      rw [← hsc_eq]; exact kden V
  cases jb
  · -- `jb = false`: only `switch_small_range_taken` with `ta = false` and `j = a` can accept
    split at hjs
    · simp_all
    · bindv hjs as ⟨a4, w4, b4⟩ with hb4
      have e3 := Result.ok_injective hjs
      simp only [Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
      have hta_split : ∃ ar4 work4,
          (ta = false ∨ ta = true) ∧
          certcheck_mach.path_check.switch_small_range_taken ar3 ps2 px d vsym cases a work2 =
            Result.ok (true, ar4, work4) ∧ j = a ∧
          (⟨n1, t1, i1, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena) = ar4 := by
        cases ta
        · split at hb4
          · bindv hb4 as ⟨b3, ar4, work4⟩ with hswr
            bindv hb4 as b5 with hb5
            have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4
            cases b3
            · simp at hb5; subst hb5; simp at hok3
            · have hj_eq : j = a := by assumption
              exact ⟨⟨n1, t1, i1, false⟩, work4, .inl rfl, hswr, hj_eq, rfl⟩
          · have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4; simp at hok3
        · split at hb4
          · bindv hb4 as ⟨b3, ar4, work4⟩ with hswr
            bindv hb4 as b5 with hb5
            have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4
            cases b3
            · simp at hb5; subst hb5; simp at hok3
            · have hj_eq : j = a := by assumption
              exact ⟨⟨n1, t1, i1, false⟩, work4, .inr rfl, hswr, hj_eq, rfl⟩
          · have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4; simp at hok3
      obtain ⟨ar4, work4, hta_or, hswr, hj_eq, har4⟩ := hta_split
      subst har4
      obtain ⟨pre34, wf34, nov3, okKeep34, hsw_sound⟩ := swr _ _ _ _ _ _ _ _ _ _ hswr nov3_out bound
      obtain ⟨pre13, wf13, nov1⟩ := jframeF _ _ _ _ _ _ _ _ _ hjust nov3
        (Nat.lt_of_le_of_lt pre34.length_le bound)
      obtain ⟨-, pre01, ok1', -, -, -, -⟩ := step_init (pre13.trans pre34) nov1
      have ok3 : Ok S f V ar3 q := justOkF _ _ _ _ _ _ _ _ _ hjust nov3
        (fin.of_prefix (ext_prefix pre34) _ (List.prefix_refl _)) q ok1'
      have okj : Ok S f V ⟨n1, t1, i1, false⟩ q := okKeep34 (fin _ (List.prefix_refl _)) q ok3
      refine ⟨?_, hjl, pre01.trans (pre13.trans pre34), okj, ⟨nn, _, by rw [hps2_eq, hq]⟩, fun vval ht dv nd => ?_⟩
      · have := UScalar.add_equiv j 1#usize; rw [hj2] at this; simp at this; omega
      obtain ⟨hjc, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsc
      have nd' := NewDec.prefix (pre01.trans (pre13.trans pre34)) nd
      have ok4_ps : Ok S f V ⟨n1, t1, i1, false⟩ ps2 := Ok.dec (by rw [hps2_eq, hq]) (by rw [hps2_eq, hq])
        (nd'.congr rfl (by rw [hps2_eq])) okj
      have dv4 : denote (absArena ⟨n1, t1, i1, false⟩) V vsym.val = some vval := by
        rw [denote_prefix V (pre01.trans (pre13.trans pre34)) _ vlt]; exact dv
      obtain ⟨sv, hv_int, j', hj', ha, hkey, hfirst, htgt, hargs⟩ :=
        hsw_sound ok4_ps (by rw [laneOf_prefix (pre01.trans (pre13.trans pre34)) vlt]; exact vlane) vval dv4
      rcases hta_or with hta | hta
      · refine ⟨nd'.congr rfl (by rw [hps2_eq]), hjc, .inr ⟨hj_eq, j', hj', ?_, ?_, ?_, ?_⟩⟩
        · simp [swKind, hta, BeamcProofs.Spec.FullSsa.SelectKind.matches, hv_int,
            BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey, hkey, BeamcProofs.Spec.FullVal.exactEq]
        · intro ii hii
          cases ek : (cases.val[ii]'(Nat.lt_trans hii hj')).key with
          | Small s =>
            have hne : s ≠ sv := fun e => hfirst ii hii (by rw [ek, e])
            have hnev : s.val ≠ sv.val := fun e => hne (IScalar.eq_of_val_eq e)
            simp [swKind, hta, BeamcProofs.Spec.FullSsa.SelectKind.matches, hv_int,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey, ek, BeamcProofs.Spec.FullVal.exactEq,
              Ne.symm hnev]
          | Atom _ =>
            simp [swKind, hta, BeamcProofs.Spec.FullSsa.SelectKind.matches, hv_int,
              BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey, ek, BeamcProofs.Spec.FullVal.exactEq]
        · simpa [hj_eq] using htgt
        · simpa [hj_eq] using hargs
      · obtain ⟨fs, hfs⟩ := ht hta
        rw [hfs] at hv_int; cases hv_int
  · -- `jb = true`: existing `justifies` path
    subst hps2_eq
    replace hjs : (do let v3 ← alloc.vec.Vec.push ps.decided (cond, decide (j = a)); Result.ok (ar3, { ps with next_dec := nn, decided := v3 }, work2, true)) = Result.ok (⟨n1, t1, i1, false⟩, psx, work1, ok2) := by
      split at hjs
      · exact hjs
      · simp_all
    bindv hjs as v3 with hv3
    have e3 := Result.ok_injective hjs
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
    obtain ⟨pre13, wf13, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hjust nov3_out bound
    obtain ⟨-, pre01, ok1', klt, knn, hcond, dk1⟩ := step_init pre13 nov1
    have okj : Ok S f V ⟨n1, t1, i1, false⟩ q := justOk _ _ _ _ _ _ _ _ _ hjust nov3_out (fin _ (List.prefix_refl _)) q ok1'
    refine ⟨?_, hjl, pre01.trans pre13, okj, ⟨nn, _, by rw [hq]⟩, fun vval ht dv nd => ?_⟩
    · have := UScalar.add_equiv j 1#usize; rw [hj2] at this; simp at this; omega
    obtain ⟨hjc, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsc
    have nd' := NewDec.prefix (pre01.trans pre13) nd
    have okp := Ok.dec (q' := { ps with next_dec := nn }) (by rw [hq]) (by rw [hq]) (nd'.congr rfl rfl) okj
    obtain ⟨-, -, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hjust nov3_out bound
    have clt : cond.val < (absArena ar1).length := (List.getElem?_eq_some_iff.mp hcond).1
    have dv1 : denote (absArena ar1) V vsym.val = some vval := by
      rw [denote_prefix V (pre01) _ vlt]; exact dv
    have dc : denote (absArena ar1) V cond.val = some (.bool ((swKind ta).matches vval
        (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j.val]'hjc).key))) := by
      rw [BeamcProofs.SsaSym.denote_op V ok1'.2.1.1 hcond, dv1]
      dsimp only
      rw [if_neg knn, dk1]
      exact oev _ _ ht
    have dn := dn okp (.inr (by rw [denote_prefix V pre13 _ clt, dc]; rfl))
    rw [denote_prefix V pre13 _ clt, dc] at dn
    rw [denoteFails_prefix V pre13 clt, denoteFails_op hcond] at dn
    rcases dn with dn | dn
    · cases dn
    · simp only [Option.some.injEq, BeamcProofs.Spec.FullVal.bool.injEq] at dn
      refine ⟨?_, hjc, .inl dn⟩
      refine nd'.trans (NewDec.of_push (x := (cond, decide (j = a))) (BeamcProofs.Ssa.push_ok _ _ _ hv3) (.value ?_))
      rw [denote_prefix V pre13 _ clt, dc, dn]

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- A case that was not rejected ran on an arena that had not overflowed, and only grew it. -/
theorem switch_body_nov {px : BeamcCore.Opt.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {ta : Bool} {a : Std.Usize} {vsym : Std.U32} {last : Std.Usize}
    {v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {v2 : alloc.vec.Vec Std.U32} {i : Std.U32} {b : Bool}
    {ps : certcheck_mach.path_check.P} {work : Std.U64} {j : Std.Usize}
    {n1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {t1 : alloc.vec.Vec Std.U32} {i1 : Std.U32}
    {ps1 : certcheck_mach.path_check.P} {w1 : Std.U64} {j1 : Std.Usize}
    (h : certcheck_mach.path_check.src_switch_loop.body px cases ta a vsym last v1 v2 i b ps work true j =
      ok (ControlFlow.cont (n1, t1, i1, false, ps1, w1, true, j1)))
    (bound : (absArena ⟨n1, t1, i1, false⟩).length < NONE)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (swrF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (vsym : Std.U32)
      (cases : Slice BeamcCore.Opt.ssa.SwitchCase) (a : Std.Usize) work ar' work',
      certcheck_mach.path_check.switch_small_range_taken ar ps px d vsym cases a work = ok (true, ar', work') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ar.overflow = false) :
    b = false ∧ absArena ⟨v1, v2, i, b⟩ <+: absArena ⟨n1, t1, i1, false⟩ := by
  unfold certcheck_mach.path_check.src_switch_loop.body at h
  replace h := iteB_t (c := true) rfl h
  by_cases hjl : j < last
  swap
  · have e := Result.ok_injective (iteP_f hjl h); simp at e
  replace h := iteP_t hjl h
  bindv h as sc with hsc
  bindv h as ⟨cond, ar1⟩ with hc0
  bindv h as ⟨ar2, psx, work1, ok2⟩ with hjs
  bindv h as ok3 with hok3
  bindv h as j2 with hj2
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨en, et, ei, eo, rfl, rfl, rfl, rfl⟩ := e
  have ar2eq : ar2 = ⟨n1, t1, i1, false⟩ := by
    cases ar2; simp only at en et ei eo; subst en et ei eo; rfl
  subst ar2eq
  by_cases hcn : cond = ssa_sym.sym.NONE
  · rw [if_pos hcn] at hjs
    have := Result.ok_injective hjs; simp at this; obtain ⟨-, -, -, rfl⟩ := this
    simp at hok3
  obtain ⟨k, ar, kn, o, hki, kleaf, ksrc, kden, klane, hc, osig, oev⟩ := switchCond_ok hc0 hcn
  rw [if_neg hcn] at hjs
  bindv hjs as ⟨od, ps2⟩ with hnd
  rcases od with _ | d
  · have := Result.ok_injective hjs; simp at this; obtain ⟨-, -, -, rfl⟩ := this
    simp at hok3
  bindv hjs as ⟨jb, ar3, work2⟩ with hjust
  cases jb
  · split at hjs
    · simp_all
    · bindv hjs as ⟨a4, w4, b4⟩ with hb4
      have e3 := Result.ok_injective hjs
      simp only [Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
      have hswr_ex : ∃ ar4 work4,
          certcheck_mach.path_check.switch_small_range_taken ar3 ps2 px d vsym cases a work2 =
            ok (true, ar4, work4) ∧
          (⟨n1, t1, i1, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena) = ar4 := by
        cases ta
        · split at hb4
          · bindv hb4 as ⟨b3, ar4, work4⟩ with hswr
            bindv hb4 as b5 with hb5
            have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4
            cases b3
            · simp at hb5; subst hb5; simp at hok3
            · exact ⟨⟨n1, t1, i1, false⟩, work4, hswr, rfl⟩
          · have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4; simp at hok3
        · split at hb4
          · bindv hb4 as ⟨b3, ar4, work4⟩ with hswr
            bindv hb4 as b5 with hb5
            have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4
            cases b3
            · simp at hb5; subst hb5; simp at hok3
            · exact ⟨⟨n1, t1, i1, false⟩, work4, hswr, rfl⟩
          · have e4 := Result.ok_injective hb4
            simp only [Prod.mk.injEq] at e4
            obtain ⟨rfl, rfl, rfl⟩ := e4; simp at hok3
      obtain ⟨ar4, work4, hswr, har4⟩ := hswr_ex
      have hswr' : certcheck_mach.path_check.switch_small_range_taken ar3 ps2 px d vsym cases a work2 =
          ok (true, ⟨n1, t1, i1, false⟩, work4) := har4 ▸ hswr
      obtain ⟨pre34, nov3⟩ := swrF _ _ _ _ _ _ _ _ _ _ hswr' rfl bound
      obtain ⟨pre13, -, nov1⟩ := jframeF _ _ _ _ _ _ _ _ _ hjust nov3
        (Nat.lt_of_le_of_lt pre34.length_le bound)
      have ⟨_, r2⟩ := intern_full hc nov1 (Nat.lt_of_le_of_lt (pre13.trans pre34).length_le bound)
      have novk : ar.overflow = false := by
        cases e : ar.overflow
        · rfl
        · have := intern_ov hc e; rw [nov1] at this; cases this
      have ⟨nova, r1⟩ := intern_full hki novk
        (Nat.lt_of_le_of_lt (r2.pre.trans (pre13.trans pre34)).length_le bound)
      exact ⟨nova, (r1.pre.trans r2.pre).trans (pre13.trans pre34)⟩
  · replace hjs : (do let v3 ← alloc.vec.Vec.push ps2.decided (cond, decide (j = a)); Result.ok (ar3, { ps2 with decided := v3 }, work2, true)) = Result.ok (⟨n1, t1, i1, false⟩, psx, work1, ok2) := by
      split at hjs
      · exact hjs
      · simp_all
    bindv hjs as v3 with hv3
    have e3 := Result.ok_injective hjs
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
    clear hv3
    obtain ⟨pre13, -, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hjust rfl bound
    have bound1 : (absArena ar1).length < NONE := by have := pre13.length_le; omega
    have novk : ar.overflow = false := by
      cases e : ar.overflow
      · rfl
      · have := intern_ov hc e; rw [nov1] at this; cases this
    obtain ⟨-, r2⟩ := intern_full hc nov1 bound1
    have boundk : (absArena ar).length < NONE := by have := r2.pre.length_le; omega
    obtain ⟨nova, r1⟩ := intern_full hki novk boundk
    exact ⟨nova, (r1.pre.trans r2.pre).trans pre13⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`src_switch`'s loop** (accepted, not overflowed): `Ok` of the walk state before it kept along the cases tried;
once the selector has a value, each case `j < last` decided whether it matches it (`j = a`; a tuple, for a
`TupleArity` switch), and the decisions recorded say so. -/
theorem switch_loop {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {ta : Bool} {a : Std.Usize} {vsym : Std.U32} {last : Std.Usize}
    (A0 : BeamcCore.Opt.ssa_sym.sym.Arena) (ps0 : certcheck_mach.path_check.P)
    (vlt : (absArena A0).length < NONE → vsym.val < (absArena A0).length)
    (vlane : (absArena A0).length < NONE →
      (laneOf f (absArena A0) vsym.val).map valTypeCode = some (valTypeCode .Term))
    (envT : EnvTyped f V)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (just : JustifiesFails V (Ok S f V)) (swr : SwRangeOk S f V)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q) :
    ∀ (v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node) (v2 : alloc.vec.Vec Std.U32) (i : Std.U32) (b : Bool)
      (ps : certcheck_mach.path_check.P) (work : Std.U64) (j : Std.Usize) (ok1 : Bool) r,
      (ok1 = true → b = false → (absArena ⟨v1, v2, i, false⟩).length < NONE →
        FinUnder S ⟨v1, v2, i, false⟩ →
        absArena A0 <+: absArena ⟨v1, v2, i, false⟩ ∧ Ok S f V ⟨v1, v2, i, false⟩ ps0 ∧
        (∃ n dv, ps = {ps0 with next_dec := n, decided := dv}) ∧ j.val ≤ last.val ∧
        ∀ vval, (ta = true → ∃ fs, vval = .tuple fs) → denote (absArena A0) V vsym.val = some vval →
          NewDec (absArena ⟨v1, v2, i, false⟩) V ps0 ps ∧
          ((∀ j' (hj : j' < j.val) (hc : j' < cases.val.length),
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hc).key) =
              decide (j' = a.val)) ∨
          (∃ hj : a.val < cases.val.length, a.val < j.val ∧ ∃ j' : Nat, ∃ hj' : j' < cases.val.length,
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hj').key) = true ∧
            (∀ ii (hi : ii < j'),
              (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[ii]'(Nat.lt_trans hi hj')).key) = false) ∧
            (cases.val[j']'hj').target = (cases.val[a.val]'hj).target ∧
            (cases.val[j']'hj').args = (cases.val[a.val]'hj).args))) →
      certcheck_mach.path_check.src_switch_loop v1 v2 i b px ps cases work ta a vsym ok1 last j = ok r →
      (r.2.2.2.2.2.2 = true → r.2.2.2.1 = false →
        (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩).length < NONE →
        FinUnder S ⟨r.1, r.2.1, r.2.2.1, false⟩ →
        absArena A0 <+: absArena ⟨r.1, r.2.1, r.2.2.1, false⟩ ∧ Ok S f V ⟨r.1, r.2.1, r.2.2.1, false⟩ ps0 ∧
        (∃ n dv, r.2.2.2.2.1 = {ps0 with next_dec := n, decided := dv}) ∧
        ∀ vval, (ta = true → ∃ fs, vval = .tuple fs) → denote (absArena A0) V vsym.val = some vval →
          NewDec (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩) V ps0 r.2.2.2.2.1 ∧
          ((∀ j' (hj : j' < last.val) (hc : j' < cases.val.length),
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hc).key) =
              decide (j' = a.val)) ∨
          (∃ hj : a.val < cases.val.length, a.val < last.val ∧ ∃ j' : Nat, ∃ hj' : j' < cases.val.length,
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hj').key) = true ∧
            (∀ ii (hi : ii < j'),
              (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[ii]'(Nat.lt_trans hi hj')).key) = false) ∧
            (cases.val[j']'hj').target = (cases.val[a.val]'hj).target ∧
            (cases.val[j']'hj').args = (cases.val[a.val]'hj).args))) := by
  intro v1 v2 i b ps work j ok1 r inv h
  unfold certcheck_mach.path_check.src_switch_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
        certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) =>
      st.2.2.2.2.2.2.1 = true → st.2.2.2.1 = false → (absArena ⟨st.1, st.2.1, st.2.2.1, false⟩).length < NONE →
        FinUnder S ⟨st.1, st.2.1, st.2.2.1, false⟩ →
        absArena A0 <+: absArena ⟨st.1, st.2.1, st.2.2.1, false⟩ ∧ Ok S f V ⟨st.1, st.2.1, st.2.2.1, false⟩ ps0 ∧
        (∃ n dv, st.2.2.2.2.1 = {ps0 with next_dec := n, decided := dv}) ∧ st.2.2.2.2.2.2.2.val ≤ last.val ∧
        ∀ vval, (ta = true → ∃ fs, vval = .tuple fs) → denote (absArena A0) V vsym.val = some vval →
          NewDec (absArena ⟨st.1, st.2.1, st.2.2.1, false⟩) V ps0 st.2.2.2.2.1 ∧
          ((∀ j' (hj : j' < st.2.2.2.2.2.2.2.val) (hc : j' < cases.val.length),
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hc).key) =
              decide (j' = a.val)) ∨
          (∃ hj : a.val < cases.val.length, a.val < st.2.2.2.2.2.2.2.val ∧ ∃ j' : Nat, ∃ hj' : j' < cases.val.length,
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hj').key) = true ∧
            (∀ ii (hi : ii < j'),
              (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[ii]'(Nat.lt_trans hi hj')).key) = false) ∧
            (cases.val[j']'hj').target = (cases.val[a.val]'hj).target ∧
            (cases.val[j']'hj').args = (cases.val[a.val]'hj).args)))
    (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
        certcheck_mach.path_check.P × Std.U64 × Bool) =>
      r.2.2.2.2.2.2 = true → r.2.2.2.1 = false →
        (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩).length < NONE →
        FinUnder S ⟨r.1, r.2.1, r.2.2.1, false⟩ →
        absArena A0 <+: absArena ⟨r.1, r.2.1, r.2.2.1, false⟩ ∧ Ok S f V ⟨r.1, r.2.1, r.2.2.1, false⟩ ps0 ∧
        (∃ n dv, r.2.2.2.2.1 = {ps0 with next_dec := n, decided := dv}) ∧
        ∀ vval, (ta = true → ∃ fs, vval = .tuple fs) → denote (absArena A0) V vsym.val = some vval →
          NewDec (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩) V ps0 r.2.2.2.2.1 ∧
          ((∀ j' (hj : j' < last.val) (hc : j' < cases.val.length),
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hc).key) =
              decide (j' = a.val)) ∨
          (∃ hj : a.val < cases.val.length, a.val < last.val ∧ ∃ j' : Nat, ∃ hj' : j' < cases.val.length,
            (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hj').key) = true ∧
            (∀ ii (hi : ii < j'),
              (swKind ta).matches vval (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[ii]'(Nat.lt_trans hi hj')).key) = false) ∧
            (cases.val[j']'hj').target = (cases.val[a.val]'hj).target ∧
            (cases.val[j']'hj').args = (cases.val[a.val]'hj).args)))
    ?_ ?_ _ _ inv h
  · rintro ⟨w1, w2, wi, wb, wps, ww, wok, wj⟩ ⟨n1, t1, ni, nb, nps, nw, nok, nj⟩ inv1 step nok1 nb1 nbd nfin
    simp only at inv1 nok1 nb1 nbd nfin ⊢
    subst nok1 nb1
    cases wok
    · unfold certcheck_mach.path_check.src_switch_loop.body at step
      have := Result.ok_injective step; simp at this
    obtain ⟨wbf, pre⟩ := switch_body_nov step nbd jframe jframeF
      (fun ar ps px d vsym cases a work ar' work' h nov bd =>
        let r := swr ar ps px d vsym cases a work ar' work' h nov bd
        ⟨r.1, r.2.2.1⟩)
    subst wbf
    obtain ⟨p0, ok0, ⟨n0, d0, e0⟩, jl, facts⟩ := inv1 rfl rfl (Nat.lt_of_le_of_lt pre.length_le nbd)
      (nfin.of_prefix (BeamcProofs.SsaSym.Ext.ext_prefix pre))
    have bd0 : (absArena A0).length < NONE :=
      Nat.lt_of_le_of_lt p0.length_le (Nat.lt_of_le_of_lt pre.length_le nbd)
    have vlt := vlt bd0
    have vlane := vlane bd0
    obtain ⟨hj1, hjl, pre', okn, e1, dec⟩ := switch_step step nbd (Nat.lt_of_lt_of_le vlt p0.length_le)
      (by rw [laneOf_prefix p0 vlt]; exact vlane) envT jframe justOk just swr nfin jframeF justOkF ⟨n0, d0, e0⟩ ok0
    refine ⟨p0.trans pre', okn, e1, ?_, fun vval ht hv => ?_⟩
    · have : wj.val < last.val := by simpa using hjl
      omega
    · obtain ⟨nd, facts⟩ := facts vval ht hv
      obtain ⟨nd', hjc, hd⟩ := dec vval ht (by rw [denote_prefix V p0 _ vlt]; exact hv) nd
      refine ⟨nd', ?_⟩
      rcases facts with facts | ⟨ha, hal, hrest⟩
      · rcases hd with hd | ⟨hj_eq, j', hj', hm, hnone, htgt, hargs⟩
        · refine .inl fun j' hj hc => ?_
          by_cases hlt : j' < wj.val
          · exact facts j' hlt hc
          · have e : j' = wj.val := by omega
            subst e
            rw [hd]
            simp only [decide_eq_decide]
            constructor
            · rintro rfl; rfl
            · intro e; exact UScalar.eq_of_val_eq e
        · subst hj_eq
          exact .inr ⟨hjc, by omega, j', hj', hm, hnone, htgt, hargs⟩
      · exact .inr ⟨ha, by omega, hrest⟩
  · rintro ⟨w1, w2, wi, wb, wps, ww, wok, wj⟩ ⟨r1, r2, ri, rb, rps, rw', rok⟩ inv1 step rok1 rb1 rbd rfin
    simp only at inv1 rok1 rb1 rbd rfin ⊢
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    cases wok
    · have := Result.ok_injective step
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at this
      obtain ⟨-, -, -, -, -, -, rfl⟩ := this
      cases rok1
    replace step := iteB_t (c := true) rfl step
    by_cases hjl : wj < last
    · replace step := iteP_t hjl step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have := Result.ok_injective step; simp at this
    · have e := Result.ok_injective (iteP_f hjl step)
      simp only [ControlFlow.done.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨p0, ok0, l0, jl, facts⟩ := inv1 rfl rb1 rbd rfin
      have : wj.val = last.val := by
        have : ¬ wj.val < last.val := fun h => hjl (by simpa using h)
        omega
      exact ⟨p0, ok0, l0, fun vval ht hv => ⟨(facts vval ht hv).1, by
        rcases (facts vval ht hv).2 with h | ⟨ha, hal, hr⟩
        · exact .inl fun j' hj hc => h j' (by omega) hc
        · exact .inr ⟨ha, by omega, hr⟩⟩⟩

/-- `src_switch`'s loop started refused stays refused. -/
theorem switch_loop_off {px : BeamcCore.Opt.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {ta : Bool} {a : Std.Usize} {vsym : Std.U32} {last : Std.Usize}
    {v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {v2 : alloc.vec.Vec Std.U32} {i : Std.U32} {b : Bool}
    {ps : certcheck_mach.path_check.P} {work : Std.U64} {j : Std.Usize} {r}
    (h : certcheck_mach.path_check.src_switch_loop v1 v2 i b px ps cases work ta a vsym false last j = ok r) :
    r.2.2.2.2.2.2 = false := by
  unfold certcheck_mach.path_check.src_switch_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
        certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) => st.2.2.2.2.2.2.1 = false)
    (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
        certcheck_mach.path_check.P × Std.U64 × Bool) => r.2.2.2.2.2.2 = false)
    ?_ ?_ _ _ rfl h
  · rintro ⟨w1, w2, wi, wb, wps, ww, wok, wj⟩ st1 inv1 step
    simp only at inv1
    subst inv1
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    have := Result.ok_injective step; simp at this
  · rintro ⟨w1, w2, wi, wb, wps, ww, wok, wj⟩ ⟨r1, r2, ri, rb, rps, rw', rok⟩ inv1 step
    simp only at inv1 ⊢
    subst inv1
    unfold certcheck_mach.path_check.src_switch_loop.body at step
    have := Result.ok_injective step
    simp only [ControlFlow.done.injEq, Prod.mk.injEq] at this
    exact this.2.2.2.2.2.2.symm

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `is_tuple`'s decision before a `TupleArity` switch (U2), accepted: the type-test node interned and
justified true; an exact switch takes no decision. -/
theorem switch_tuple_inv {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple A ps px ta v w = ok (1#u8, A', ps', w')) :
    (∃ n dv, ps' = {ps with next_dec := n, decided := dv}) ∧
      ((ta = false ∧ A' = A ∧ ps'.decided = ps.decided) ∨
        ∃ (cond : Std.U32) (A1 : BeamcCore.Opt.ssa_sym.sym.Arena) (n : Std.Usize) (d : BeamcCore.Opt.certfmt.Decision),
          ssa_sym.sym.Arena.intern A (.Op 112#u16 v ssa_sym.sym.NONE) = ok (cond, A1) ∧
          certcheck_mach.path_check.justifies A1 {ps with next_dec := n} px d cond true w = ok (true, A', w') ∧
          ps'.decided.val = ps.decided.val ++ [(cond, true)]) := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · have e := Result.ok_injective (iteB_f (c := false) rfl h)
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, eA, eP, -⟩ := e
    exact ⟨⟨ps.next_dec, ps.decided, eP.symm⟩, .inl ⟨rfl, eA.symm, by rw [← eP]⟩⟩
  replace h := iteB_t (c := true) rfl h
  bindv h as i with hi
  have e12 : (ssa_sym.ssa.OP_TYPE_TEST + 12#u16 : Result Std.U16) = ok 112#u16 := by
    unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
  rw [e12] at hi
  obtain rfl := Result.ok_injective hi
  bindv h as ⟨cond, A1⟩ with hc
  bindv h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  cases o with
  | none => exact absurd (Result.ok_injective h) (by simp)
  | some d =>
    bindv h as ⟨jj, A2, w1⟩ with hj
    cases jj
    · bindv h as ⟨b1, A3, w2⟩ with hj2
      cases b1
      · exact absurd (Result.ok_injective h) (by simp)
      · bindv h as dv with hdv
        exact absurd (Result.ok_injective h) (by simp)
    bindv h as dv with hdv
    cases Result.ok_injective h
    exact ⟨⟨_, _, rfl⟩, .inr ⟨cond, A1, n, d, hc, hj, BeamcProofs.Ssa.push_ok _ _ _ hdv⟩⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `is_tuple`'s decision before a `TupleArity` switch (U2), decided false (non-tuple routes to `default`). -/
theorem switch_tuple_false_inv {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple A ps px ta v w = ok (2#u8, A', ps', w')) :
    (∃ n dv, ps' = {ps with next_dec := n, decided := dv}) ∧ ta = true ∧
      ∃ (cond : Std.U32) (A1 A2 : BeamcCore.Opt.ssa_sym.sym.Arena) (n : Std.Usize)
        (d : BeamcCore.Opt.certfmt.Decision) (w1 : Std.U64),
        ssa_sym.sym.Arena.intern A (.Op 112#u16 v ssa_sym.sym.NONE) = ok (cond, A1) ∧
        certcheck_mach.path_check.justifies A1 {ps with next_dec := n} px d cond true w = ok (false, A2, w1) ∧
        certcheck_mach.path_check.justifies A2 {ps with next_dec := n} px d cond false w1 = ok (true, A', w') ∧
        ps'.decided.val = ps.decided.val ++ [(cond, false)] := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · exact absurd (Result.ok_injective (iteB_f (c := false) rfl h)) (by simp)
  replace h := iteB_t (c := true) rfl h
  bindv h as i with hi
  have e12 : (ssa_sym.ssa.OP_TYPE_TEST + 12#u16 : Result Std.U16) = ok 112#u16 := by
    unfold ssa_sym.ssa.OP_TYPE_TEST; rfl
  rw [e12] at hi
  obtain rfl := Result.ok_injective hi
  bindv h as ⟨cond, A1⟩ with hc
  bindv h as ⟨o, ps1⟩ with hnd
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  cases o with
  | none => exact absurd (Result.ok_injective h) (by simp)
  | some d =>
    bindv h as ⟨jj, A2, w1⟩ with hj
    cases jj
    · bindv h as ⟨b1, A3, w2⟩ with hj2
      cases b1
      · exact absurd (Result.ok_injective h) (by simp)
      · bindv h as dv with hdv
        cases Result.ok_injective h
        exact ⟨⟨_, _, rfl⟩, rfl, cond, A1, A2, n, d, w1, hc, hj, hj2, BeamcProofs.Ssa.push_ok _ _ _ hdv⟩
    · bindv h as dv with hdv
      exact absurd (Result.ok_injective h) (by simp)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `is_tuple`'s decision only grows the arena. -/
theorem switch_tuple_pre {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple A ps px ta v w = ok (1#u8, A', ps', w'))
    (nov : A'.overflow = false) (bound : (absArena A').length < NONE)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false) :
    absArena A <+: absArena A' := by
  obtain ⟨-, ⟨-, rfl, -⟩ | ⟨cond, A1, n, d, hc, hj, -⟩⟩ := switch_tuple_inv h
  · exact List.prefix_refl _
  obtain ⟨p1, -, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hj nov bound
  obtain ⟨-, r⟩ := intern_full hc nov1 (Nat.lt_of_le_of_lt p1.length_le bound)
  exact r.pre.trans p1

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `is_tuple`'s false decision only grows the arena. -/
theorem switch_tuple_false_pre {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple A ps px ta v w = ok (2#u8, A', ps', w'))
    (nov : A'.overflow = false) (bound : (absArena A').length < NONE)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false) :
    absArena A <+: absArena A' := by
  obtain ⟨-, -, cond, A1, A2, n, d, w1, hc, hj1, hj2, -⟩ := switch_tuple_false_inv h
  obtain ⟨p2, -, nov2⟩ := jframe _ _ _ _ _ _ _ _ _ hj2 nov bound
  have b2 := Nat.lt_of_le_of_lt p2.length_le bound
  obtain ⟨p1, -, nov1⟩ := jframeF _ _ _ _ _ _ _ _ _ hj1 nov2 b2
  obtain ⟨-, r⟩ := intern_full hc nov1 (Nat.lt_of_le_of_lt p1.length_le b2)
  exact (r.pre.trans p1).trans p2

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`is_tuple`'s decision** (U2; accepted, not overflowed): `Ok` of the walk state before it
kept; once the selector has a value, the decision recorded is true and the selector of a `TupleArity` switch is a
tuple. -/
theorem switch_tuple_ok {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple A ps px ta v w = ok (1#u8, A', ps', w'))
    (nov : A'.overflow = false) (bound : (absArena A').length < NONE)
    (vlt : v.val < (absArena A).length)
    (vlane : (laneOf f (absArena A) v.val).map valTypeCode = some (valTypeCode .Term))
    (envT : EnvTyped f V)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (just : JustifiesFails V (Ok S f V)) (fin : FinUnder S A') (okA : Ok S f V A ps) :
    Ok S f V A' ps ∧
      ∀ vval, denote (absArena A) V v.val = some vval →
        NewDec (absArena A') V ps ps' ∧ (ta = true → ∃ fs, vval = .tuple fs) := by
  obtain ⟨-, ⟨rfl, rfl, hd0⟩ | ⟨cond, A1, n, d, hc, hj, hpush⟩⟩ := switch_tuple_inv h
  · exact ⟨okA, fun _ _ => ⟨.of_eq hd0, fun e => by cases e⟩⟩
  obtain ⟨p1, -, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hj nov bound
  have bound1 : (absArena A1).length < NONE := Nat.lt_of_le_of_lt p1.length_le bound
  have opn : absNode (.Op 112#u16 v ssa_sym.sym.NONE) = .op 112 v.val NONE := by
    simp [absNode, none_val]
  obtain ⟨-, r⟩ := intern_full hc nov1 bound1
  obtain ⟨ok1, -⟩ := Ok.intern hc nov1 bound1 (by rw [opn]; trivial) (by rw [opn]; exact ⟨vlt, .inl rfl⟩)
    (fun t => by
      refine r.typed_op (o := 112) (a := v.val) (b := NONE) (by rw [opn]; exact .inl rfl) ?_ vlt
        (.inl rfl) t okA.2.1.1 (by omega)
      refine ⟨[some .Term], .Bool, opSig_tt (c := 12) (by omega), ?_, rfl⟩
      simp only [LaneFits]; exact vlane) envT okA
  have okj : Ok S f V A' ps := justOk _ _ _ _ _ _ _ _ _ hj nov (fin _ (List.prefix_refl _)) ps ok1
  refine ⟨okj, fun vval dv => ?_⟩
  have hcond : (absArena A1)[cond.val]? = some (.op 112 v.val NONE) := by rw [← opn]; exact r.get
  have clt : cond.val < (absArena A1).length := (List.getElem?_eq_some_iff.mp hcond).1
  have dc : denote (absArena A1) V cond.val = some (.bool (isTup vval)) :=
    denote_isTuple ok1.2.1.1 hcond (by rw [denote_prefix V r.pre _ vlt]; exact dv)
  obtain ⟨-, -, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hj nov bound
  have dn := dn (Ok.lits rfl rfl okj) (.inr (by rw [denote_prefix V p1 _ clt, dc]; rfl))
  rw [denote_prefix V p1 _ clt, dc] at dn
  rw [denoteFails_prefix V p1 clt, denoteFails_op hcond] at dn
  rcases dn with dn | dn
  · cases dn
  · simp only [Option.some.injEq, BeamcProofs.Spec.FullVal.bool.injEq] at dn
    refine ⟨NewDec.of_push hpush (.value ?_), fun _ => ?_⟩
    · rw [denote_prefix V p1 _ clt, dc, dn]
    · cases vval <;> first | exact ⟨_, rfl⟩ | cases dn

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`is_tuple`'s false decision** (U2): `Ok` kept, decision `(cond, false)` recorded, and the
selector of a `TupleArity` switch is not a tuple. -/
theorem switch_tuple_false_ok {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple A ps px ta v w = ok (2#u8, A', ps', w'))
    (nov : A'.overflow = false) (bound : (absArena A').length < NONE)
    (vlt : v.val < (absArena A).length)
    (vlane : (laneOf f (absArena A) v.val).map valTypeCode = some (valTypeCode .Term))
    (envT : EnvTyped f V)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (just : JustifiesFails V (Ok S f V)) (fin : FinUnder S A') (okA : Ok S f V A ps) :
    Ok S f V A' ps ∧ ta = true ∧
      ∀ vval, denote (absArena A) V v.val = some vval →
        NewDec (absArena A') V ps ps' ∧ (∀ fs, vval ≠ .tuple fs) := by
  obtain ⟨-, rfl, cond, A1, A2, n, d, w1, hc, hj1, hj2, hpush⟩ := switch_tuple_false_inv h
  obtain ⟨p2, -, nov2⟩ := jframe _ _ _ _ _ _ _ _ _ hj2 nov bound
  have b2 : (absArena A2).length < NONE := Nat.lt_of_le_of_lt p2.length_le bound
  obtain ⟨p1, -, nov1⟩ := jframeF _ _ _ _ _ _ _ _ _ hj1 nov2 b2
  have bound1 : (absArena A1).length < NONE := Nat.lt_of_le_of_lt p1.length_le b2
  have opn : absNode (.Op 112#u16 v ssa_sym.sym.NONE) = .op 112 v.val NONE := by
    simp [absNode, none_val]
  obtain ⟨-, r⟩ := intern_full hc nov1 bound1
  obtain ⟨ok1, -⟩ := Ok.intern hc nov1 bound1 (by rw [opn]; trivial) (by rw [opn]; exact ⟨vlt, .inl rfl⟩)
    (fun t => by
      refine r.typed_op (o := 112) (a := v.val) (b := NONE) (by rw [opn]; exact .inl rfl) ?_ vlt
        (.inl rfl) t okA.2.1.1 (by omega)
      refine ⟨[some .Term], .Bool, opSig_tt (c := 12) (by omega), ?_, rfl⟩
      simp only [LaneFits]; exact vlane) envT okA
  have f2 : FinUnder S A2 := fin.of_prefix (ext_prefix p2)
  have ok2 : Ok S f V A2 ps := justOkF _ _ _ _ _ _ _ _ _ hj1 nov2 (f2 _ (List.prefix_refl _)) ps ok1
  have okj : Ok S f V A' ps := justOk _ _ _ _ _ _ _ _ _ hj2 nov (fin _ (List.prefix_refl _)) ps ok2
  refine ⟨okj, rfl, fun vval dv => ?_⟩
  have hcond : (absArena A1)[cond.val]? = some (.op 112 v.val NONE) := by rw [← opn]; exact r.get
  have clt : cond.val < (absArena A1).length := (List.getElem?_eq_some_iff.mp hcond).1
  have dc : denote (absArena A1) V cond.val = some (.bool (isTup vval)) :=
    denote_isTuple ok1.2.1.1 hcond (by rw [denote_prefix V r.pre _ vlt]; exact dv)
  obtain ⟨-, -, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hj2 nov bound
  have dn := dn (Ok.lits rfl rfl okj) (.inr (by rw [denote_prefix V (p1.trans p2) _ clt, dc]; rfl))
  rw [denote_prefix V (p1.trans p2) _ clt, dc] at dn
  rw [denoteFails_prefix V (p1.trans p2) clt, denoteFails_op hcond] at dn
  rcases dn with dn | dn
  · cases dn
  · simp only [Option.some.injEq, BeamcProofs.Spec.FullVal.bool.injEq] at dn
    refine ⟨NewDec.of_push hpush (.value ?_), fun fs e => ?_⟩
    · rw [denote_prefix V (p1.trans p2) _ clt, dc, dn]
    · subst e; simp [isTup] at dn

deriving instance DecidableEq for BeamcCore.Opt.ssa.SwitchKind

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`src_switch` taking an edge**: a switch on a `Term` value, the selector's symbol, `is_tuple`'s
decision for a `TupleArity` switch (U2: `1#u8` followed by the loop, or `2#u8` straight to `default`),
and the edge's arguments symbolised. -/
theorem src_switch_edge {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {val : BeamcCore.Opt.ssa.ValId} {kind : BeamcCore.Opt.ssa.SwitchKind}
    {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {dflt : BeamcCore.Opt.ssa.BlockId}
    {dargs : Slice BeamcCore.Opt.ssa.ValId} {arm : Std.U32} {w w' : Std.U64}
    {tb : BeamcCore.Opt.ssa.BlockId} {ea : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (.Edge tb ea, ar', ps', w')) :
    ∃ ta, BeamcProofs.Opt.Extracted.CoreToFullSsa.selectKind kind = swKind ta ∧ hasType f val .Term = true ∧
    ∃ (a : Std.Usize) (vsym : Std.U32) (arv : BeamcCore.Opt.ssa_sym.sym.Arena),
      ∃ (arT : BeamcCore.Opt.ssa_sym.sym.Arena) (psT : certcheck_mach.path_check.P) (wT : Std.U64),
      a.val = arm.val ∧ a.val ≤ cases.val.length ∧
      certcheck_mach.path_check.src_val ar f ps val = ok (vsym, arv) ∧ arv.overflow = false ∧
      vsym ≠ ssa_sym.sym.NONE ∧ arT.overflow = false ∧
      certcheck_mach.path_check.has_none ea.deref = ok false ∧ ar'.overflow = false ∧
      ((∃ (last : Std.Usize), ∃ v1 v2 i ps1 w1, ∃ (targs : Slice BeamcCore.Opt.ssa.ValId),
          last.val = (if a.val < cases.val.length then a.val + 1 else cases.val.length) ∧
          certcheck_mach.path_check.switch_is_tuple arv ps px ta vsym w = ok (1#u8, arT, psT, wT) ∧
          certcheck_mach.path_check.src_switch_loop arT.nodes arT.table arT.fresh arT.overflow px psT cases wT ta a
            vsym true last 0#usize = ok (v1, v2, i, false, ps1, w1, true) ∧
          ((∃ hlt : a.val < cases.val.length, tb = (cases.val[a.val]'hlt).target ∧
              targs = alloc.vec.Vec.deref (cases.val[a.val]'hlt).args) ∨
            (cases.val.length ≤ a.val ∧ tb = dflt ∧ targs = dargs)) ∧
          certcheck_mach.path_check.syms ⟨v1, v2, i, false⟩ f ps1 targs = ok (ea, ar') ∧ ps' = ps1) ∨
        (a.val = cases.val.length ∧ tb = dflt ∧
          certcheck_mach.path_check.switch_is_tuple arv ps px ta vsym w = ok (2#u8, arT, psT, wT) ∧
          certcheck_mach.path_check.syms arT f psT dargs = ok (ea, ar') ∧ ps' = psT)) := by
  unfold certcheck_mach.path_check.src_switch at h
  bindv h as ta with hta
  have hsk : BeamcProofs.Opt.Extracted.CoreToFullSsa.selectKind kind = swKind ta := by
    cases kind <;> (cases Result.ok_injective hta; rfl)
  bindv h as vi with hvi
  bad_ifp vi >= alloc.vec.Vec.len f.val_types as cv in h
  bindv h as vt with hvt
  rw [vtne] at h
  simp only [Std.bind_ok] at h
  by_cases hvtT : valTypeCode vt = valTypeCode .Term
  swap
  · have e := Result.ok_injective (iteB_t (by simp [hvtT]) h); simp at e
  replace h := iteB_f (by simp [hvtT]) h
  have viv := cast_usize_val hvi
  obtain ⟨vlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
  have hty : hasType f val .Term = true := by
    unfold hasType valType
    rw [← viv, List.getElem?_eq_getElem vlt]
    simpa using hvtT
  refine ⟨ta, hsk, hty, ?_⟩
  bindv h as a with ha
  have av := cast_usize_val ha
  bad_ifp a > Slice.len cases as c2 in h
  bindv h as ⟨vsym, arv⟩ with hsv
  bad_if arv.overflow as c3 in h
  bad_ifp vsym = ssa_sym.sym.NONE as c4 in h
  bindv h as ⟨tok, arT, psT, wT⟩ with hit
  bad_if arT.overflow as cT in h
  have alen : a.val ≤ cases.val.length := by
    have : ¬ (Slice.len cases < a) := c2
    simp [Slice.len] at this; omega
  by_cases hnt : tok = 2#u8
  · replace h := iteP_t hnt h
    by_cases hne : a != Slice.len cases
    · have e := Result.ok_injective (iteP_t hne h); simp at e
    replace h := iteP_f hne h
    bindv h as ⟨ea0, ar2⟩ with hea
    bad_if ar2.overflow as c7 in h
    bindv h as b3 with hb3
    bad_if b3 as c8 in h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, certcheck_mach.path_check.SrcOut.Edge.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    have aeq : a.val = cases.val.length := by
      simp [bne, Slice.len] at hne; omega
    subst hnt
    exact ⟨a, vsym, arv, arT, psT, wT, av, alen, hsv, c3, c4, cT, c8 ▸ hb3, c7,
      .inr ⟨aeq, rfl, hit, hea, rfl⟩⟩
  replace h := iteP_f hnt h
  bindv h as last with hl
  bindv h as ⟨v1, v2, i1, b2, ps1, w1, ok1⟩ with hlp
  bad_if b2 as c5 in h
  cases c6 : ok1
  · exact absurd (iteB_f c6 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_t c6 h
  bindv h as ⟨tb0, targs⟩ with htg
  bindv h as ⟨ea0, ar2⟩ with hea
  bad_if ar2.overflow as c7 in h
  bindv h as b3 with hb3
  bad_if b3 as c8 in h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, certcheck_mach.path_check.SrcOut.Edge.injEq] at e
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
  subst c5; subst c6
  by_cases h1 : tok = 1#u8
  swap
  · have := switch_loop_off (by simpa [h1] using hlp); simp at this
  subst h1
  refine ⟨a, vsym, arv, arT, psT, wT, av, alen, hsv, c3, c4, cT, c8 ▸ hb3, c7, .inl ⟨last, v1, v2, i1, ps1, w1, targs, ?_, hit, ?_, ?_, hea, rfl⟩⟩
  · by_cases hlt : a < Slice.len cases
    · rw [if_pos hlt] at hl
      have := UScalar.add_equiv a 1#usize; rw [hl] at this; simp at this
      have : a.val < cases.val.length := by simpa [Slice.len] using hlt
      rw [if_pos this]; omega
    · rw [if_neg hlt] at hl
      cases Result.ok_injective hl
      have : ¬ a.val < cases.val.length := by simpa [Slice.len] using hlt
      rw [if_neg this]; simp [Slice.len]
  · simpa using hlp
  · by_cases hlt : a < Slice.len cases
    · rw [if_pos hlt] at htg
      bindv htg as sc with hsc
      obtain ⟨hlt', rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsc
      have e := Result.ok_injective htg
      simp only [Prod.mk.injEq] at e
      exact .inl ⟨hlt', e.1.symm, e.2.symm⟩
    · rw [if_neg hlt] at htg
      have e := Result.ok_injective htg
      simp only [Prod.mk.injEq] at e
      exact .inr ⟨by simpa [Slice.len] using hlt, e.1.symm, e.2.symm⟩

/-- The first element satisfying `p` is element `a` when `p` holds of element `j ≤ a` exactly
at `j = a` (none if `a` is past the end). -/
theorem find_first_sel {α : Type} (p : BeamcProofs.Spec.FullVal × α → Bool) (fb : α) :
    ∀ (l : List (BeamcProofs.Spec.FullVal × α)) (a : Nat),
      (∀ j (hj : j < l.length), j ≤ a → p (l[j]'hj) = decide (j = a)) →
      ((l.find? p).map Prod.snd).getD fb = if h : a < l.length then (l[a]'h).2 else fb
  | [], _, _ => by simp
  | x :: xs, 0, hm => by
      have h0 := hm 0 (by simp) (Nat.le_refl _)
      simp only [List.getElem_cons_zero, decide_true] at h0
      simp [List.find?_cons, h0]
  | x :: xs, a + 1, hm => by
      have h0 := hm 0 (by simp) (by omega)
      simp only [List.getElem_cons_zero] at h0
      have ih := find_first_sel p fb xs a (fun j hj hja => by
        have := hm (j + 1) (by simp; omega) (by omega)
        simpa using this)
      have h0' : p x = false := by simpa using h0
      simp [List.find?_cons, h0', ih]

/-- **A select picks case `a`**, or the fallback when `a` is past the cases, when the value matches
key `j ≤ a` exactly at `j = a`. -/
theorem select_matches {α : Type} (sk : BeamcProofs.Spec.FullSsa.SelectKind) (v : BeamcProofs.Spec.FullVal) (fb : α)
    (l : List (BeamcProofs.Spec.FullVal × α)) (a : Nat)
    (hm : ∀ j (hj : j < l.length), j ≤ a → sk.matches v (l[j]'hj).1 = decide (j = a)) :
    BeamcProofs.Spec.FullSsa.selectDestination sk v l fb =
      if h : a < l.length then (l[a]'h).2 else fb := by
  unfold BeamcProofs.Spec.FullSsa.selectDestination
  exact find_first_sel _ fb l a (fun j hj hja => hm j hj hja)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`Ok` across a switch terminator taking an edge** (forward: `Ok ar ps` before, `Ok ar' ps` after),
with the decisions: the selector's value matches key `j'` exactly at `j' = a`, for every case tried, and the
decisions recorded are true. -/
theorem ok_src_switch {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.Opt.certfmt.PathExt} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P}
    {val : BeamcCore.Opt.ssa.ValId} {kind : BeamcCore.Opt.ssa.SwitchKind}
    {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {dflt : BeamcCore.Opt.ssa.BlockId}
    {dargs : Slice BeamcCore.Opt.ssa.ValId} {arm : Std.U32} {w w' : Std.U64}
    {tb : BeamcCore.Opt.ssa.BlockId} {ea : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (.Edge tb ea, ar', ps', w'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (lanes : (absArena ar).length < NONE → ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat),
      (envOf ps)[v.val]? = some i → i ≠ NONE →
      i < (absArena ar).length ∧ (laneOf f (absArena ar) i).map valTypeCode = (valType f v).map valTypeCode)
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q)
    (just : JustifiesFails V (Ok S f V)) (swr : SwRangeOk S f V) (fin : FinUnder S ar')
    (okIn : (absArena ar).length < NONE → Ok S f V ar ps) :
    Ok S f V ar' ps ∧ (absArena ar').WF ∧ absArena ar <+: absArena ar' ∧ (∃ n dv, ps' = {ps with next_dec := n, decided := dv}) ∧
      ∃ (a : Std.Usize) (vsym : Std.U32) (arv : BeamcCore.Opt.ssa_sym.sym.Arena),
        a.val = arm.val ∧ a.val ≤ cases.val.length ∧
        certcheck_mach.path_check.src_val ar f ps val = ok (vsym, arv) ∧ arv.overflow = false ∧
        vsym ≠ ssa_sym.sym.NONE ∧ absArena arv <+: absArena ar' ∧
        (∀ vval, denote (absArena arv) V vsym.val = some vval →
          NewDec (absArena ar') V ps ps' ∧
          ((∀ j' (hj : j' ≤ a.val) (hc : j' < cases.val.length),
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.selectKind kind).matches vval
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hc).key) =
              decide (j' = a.val)) ∨
          (∃ hj : a.val < cases.val.length, ∃ j' : Nat, ∃ hj' : j' < cases.val.length,
            (BeamcProofs.Opt.Extracted.CoreToFullSsa.selectKind kind).matches vval
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j']'hj').key) = true ∧
            (∀ ii (hi : ii < j'),
              (BeamcProofs.Opt.Extracted.CoreToFullSsa.selectKind kind).matches vval
                (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[ii]'(Nat.lt_trans hi hj')).key) = false) ∧
            (cases.val[j']'hj').target = (cases.val[a.val]'hj).target ∧
            (cases.val[j']'hj').args = (cases.val[a.val]'hj).args))) ∧
        ∃ (targs : Slice BeamcCore.Opt.ssa.ValId) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena),
          ((∃ hlt : a.val < cases.val.length, tb = (cases.val[a.val]'hlt).target ∧
              targs = alloc.vec.Vec.deref (cases.val[a.val]'hlt).args) ∨
            (cases.val.length ≤ a.val ∧ tb = dflt ∧ targs = dargs)) ∧
          (absArena ar1).WF ∧ absArena arv <+: absArena ar1 ∧ ar1.overflow = false ∧
          certcheck_mach.path_check.syms ar1 f ps' targs = ok (ea, ar') := by
  obtain ⟨ta, hsk, hty, a, vsym, arv, arT, psT, wT, av, alen, hsv, novv, vne, novT, -, -, hbr⟩ :=
    src_switch_edge h
  have gV := src_val_grow hsv
  have bdA : (absArena arv).length < NONE → (absArena ar).length < NONE := fun bd =>
    Nat.lt_of_le_of_lt (gV novv bd).1.length_le bd
  have dchk : ∀ ins (d : BeamcCore.Opt.ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) →
      DstChecked f ins :=
    fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr []))
  have vne' : vsym.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, none_val]))
  have hty' := hasType_code hty
  have okv : (absArena arv).length < NONE → Ok S f V arv ps := by
    intro bd
    obtain ⟨p0, ns0, w0⟩ := gV novv bd
    have okA := okIn (bdA bd)
    have wf : (absArena ar).WF := okA.2.1.1
    exact Ok.grow (SrcGrowW.of_abs p0 ns0) (w0 wf).1 (by simp [absArena] at bd; omega) okA (w0 wf).2 envT
  have vl := fun bd => src_val_lane hsv novv bd (fun v j hv hn => (lanes (bdA bd) v j hv hn).1)
    (fun v j hv hn => (lanes (bdA bd) v j hv hn).2) dchk vne'
  rcases hbr with ⟨last, v1, v2, i1, ps1, w1, targs, hlast, hit, hlp, htg, hea, rfl⟩ |
    ⟨aeq, rfl, hit, hea, rfl⟩
  · -- `syms`: the loop's arena grows to `ar'`
    have gS : SGrow f ⟨v1, v2, i1, false⟩ ar' := by
      unfold certcheck_mach.path_check.syms at hea
      exact syms_loop_grow _ _ _ _ _ _ (SGrow.refl _ _) hea
    obtain ⟨pS, nsS, wS⟩ := gS nov (by omega)
    have bL : (absArena ⟨v1, v2, i1, false⟩).length < NONE := by have := pS.length_le; omega
    have hlp' := hlp
    rw [novT] at hlp'
    have pT : (absArena arT).length < NONE → absArena arv <+: absArena arT :=
      fun bd => switch_tuple_pre hit novT bd jframe
    have bdT : (absArena arT).length < NONE → (absArena arv).length < NONE :=
      fun bd => Nat.lt_of_le_of_lt (pT bd).length_le bd
    have tup := fun (bd : (absArena arT).length < NONE) (fT : FinUnder S arT) =>
      switch_tuple_ok hit novT bd (vl (bdT bd)).1 (by rw [(vl (bdT bd)).2]; exact hty') envT jframe justOk just fT
        (okv (bdT bd))
    have eA : (⟨arT.nodes, arT.table, arT.fresh, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena) = arT := by
      rw [← novT]
    obtain ⟨pL, okL, ⟨n, dv, en⟩, facts⟩ := switch_loop (f := f) (V := V) (px := px) (cases := cases) (ta := ta)
      (a := a) (vsym := vsym) (last := last) arT ps
      (fun bd => Nat.lt_of_lt_of_le (vl (bdT bd)).1 (pT bd).length_le)
      (fun bd => by rw [laneOf_prefix (pT bd) (vl (bdT bd)).1, (vl (bdT bd)).2]; exact hty')
      envT jframe justOk just swr jframeF justOkF _ _ _ _ _ _ _ _ _
      (fun _ _ bd fn => by
        rw [eA] at bd fn ⊢
        exact ⟨List.prefix_refl _, (tup bd fn).1, (switch_tuple_inv hit).1, by simp,
          fun vval _ hv => ⟨((tup bd fn).2 vval (by
            rw [← denote_prefix V (pT bd) _ (vl (bdT bd)).1]; exact hv)).1, .inl fun j' hj => by simp at hj⟩⟩)
      hlp' rfl rfl bL (fin.of_prefix (ext_prefix pS))
    have wL : (absArena ⟨v1, v2, i1, false⟩).WF := okL.2.1.1
    have okE : Ok S f V ar' ps := Ok.grow (SrcGrowW.of_abs pS nsS) (wS wL).1
      (by have := bound; simp [absArena] at this; omega) okL (wS wL).2 envT
    have bT : (absArena arT).length < NONE := by have := (pL.trans pS).length_le; omega
    have bV := bdT bT
    have pVL := (pT bT).trans pL
    refine ⟨okE, (wS wL).1, (gV novv bV).1.trans (pVL.trans pS), ⟨n, dv, en⟩, a, vsym, arv, av, alen, hsv, novv,
      vne, pVL.trans pS, ?_, targs, _, htg, wL, pVL, rfl, hea⟩
    intro vval hv
    rw [hsk]
    obtain ⟨nd, facts⟩ := facts vval ((tup bT (fin.of_prefix (ext_prefix (pL.trans pS)))).2 vval hv).2
      (by rw [denote_prefix V (pT bT) _ (vl bV).1]; exact hv)
    refine ⟨nd.prefix pS, ?_⟩
    rcases facts with facts | ⟨ha, -, hrest⟩
    · exact .inl fun j' hj hc => facts j' (by rw [hlast]; split <;> omega) hc
    · exact .inr ⟨ha, hrest⟩
  · -- `is_tuple` decided false: route directly to `default`, no key decisions.
    have gS : SGrow f arT ar' := by
      unfold certcheck_mach.path_check.syms at hea
      exact syms_loop_grow _ _ _ _ _ _ (SGrow.refl _ _) hea
    obtain ⟨pS, nsS, wS⟩ := gS nov (by omega)
    have bT : (absArena arT).length < NONE := by have := pS.length_le; omega
    have pT : absArena arv <+: absArena arT :=
      switch_tuple_false_pre hit novT bT jframe jframeF
    have bV : (absArena arv).length < NONE := Nat.lt_of_le_of_lt pT.length_le bT
    have tupF := switch_tuple_false_ok hit novT bT (vl bV).1 (by rw [(vl bV).2]; exact hty')
      envT jframe jframeF justOk justOkF just (fin.of_prefix (ext_prefix pS)) (okv bV)
    have wT : (absArena arT).WF := tupF.1.2.1.1
    have okE : Ok S f V ar' ps := Ok.grow (SrcGrowW.of_abs pS nsS) (wS wT).1
      (by have := bound; simp [absArena] at this; omega) tupF.1 (wS wT).2 envT
    obtain ⟨n, dv, en⟩ := (switch_tuple_false_inv hit).1
    refine ⟨okE, (wS wT).1, (gV novv bV).1.trans (pT.trans pS), ⟨n, dv, en⟩, a, vsym, arv, av, alen, hsv, novv,
      vne, pT.trans pS, ?_, dargs, arT, .inr ⟨by omega, rfl, rfl⟩, wT, pT, novT, hea⟩
    intro vval hv
    refine ⟨NewDec.prefix pS (tupF.2.2 vval hv).1, .inl fun j' hj hc => ?_⟩
    rw [hsk, tupF.2.1]
    have hnt : ∀ fs, vval ≠ .tuple fs := (tupF.2.2 vval hv).2
    have hne : decide (j' = a.val) = false := by simp; omega
    rw [hne]
    simp only [swKind, BeamcProofs.Spec.FullSsa.SelectKind.matches]

end BeamcProofs.RouteB.Cut.Word
