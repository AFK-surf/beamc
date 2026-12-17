import BeamcProofs.RouteB.Checker.RunOk
import BeamcProofs.SsaSym.SrcGrow
import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.SsaSym.AssumeStep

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

/-- **The src half of `OkStep`**: a growth by value nodes keeps `Ok` (the new arena well-formed,
its operations typed whenever the old ones were). -/
theorem Ok.grow (g : SrcGrowW a a') (wf : (absArena a').WF)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE) {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {q : certcheck_mach.path_check.P} (h : Ok f V a q)
    (ty : BeamcProofs.SsaSym.TypedOps f (absArena a) → BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : BeamcProofs.SsaSym.EnvTyped f V) :
    Ok f V a' q := by
  refine ⟨KidsIn.grow g wf h.1, ⟨wf, bd⟩, ty h.2.2.1, fun step0 lit0 pol0 ep e => ?_⟩
  obtain ⟨Ew, ρ, pv, hep, vs, lt, ll, lslt, alv, inner⟩ := h.2.2.2 step0 lit0 pol0 ep e
  have typed := ty vs.typed
  refine ⟨restrictEnv Ew a.nodes.val.length, ρ, PathVal.grow g pv, hep,
    ValSem.grow g vs typed (BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf),
    lt, fun p hp => LiveSub.grow g h.1 bd (lslt p hp) (ll p hp),
    fun p hp => Nat.lt_of_lt_of_le (lslt p hp) g.len,
    fun e he hep x hx => ⟨⟨(alv e he hep x hx).1, (alv e he hep x hx).2⟩,
      Nat.lt_of_lt_of_le (alv e he hep x hx).2 g.len⟩, fun st l p e2 => ?_⟩
  obtain ⟨l1, ls, litlt⟩ := inner st l p e2
  exact ⟨l1, LiveSub.grow g h.1 bd litlt ls, Nat.lt_of_lt_of_le litlt g.len⟩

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

/-- `KidsIn` holds of a prefix of the arena. -/
theorem KidsIn.ofPrefix {a b : BeamcCore.Opt.ssa_sym.sym.Arena} (h : a.nodes.val <+: b.nodes.val)
    (k : KidsIn b) : KidsIn a := by
  intro x w hx c hc hne
  apply k x w _ c hc hne
  obtain ⟨t, ht⟩ := h
  have hl : x < a.nodes.val.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1; simpa [wArena] using this
  simp only [wArena, List.getElem?_map, ← ht, List.getElem?_append_left hl] at hx ⊢
  exact hx

/-- `ArenaWF` holds of a prefix of the arena. -/
theorem ArenaWF.ofPrefix {a b : BeamcCore.Opt.ssa_sym.sym.Arena} (h : a.nodes.val <+: b.nodes.val)
    (w : ArenaWF b) : ArenaWF a :=
  ⟨BeamcProofs.SsaSym.Ext.wf_prefix (by
      obtain ⟨t, ht⟩ := h
      exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩) w.1,
    le_trans h.length_le w.2⟩

/-- `Ok` on every arena that is a prefix of the end arena `E` (the walk's `Ok` for `OkStep`: the
end arena's `KidsIn` / `ArenaWF`, from `arena_facts_ok`, reach every arena on the path). -/
def OkB (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (E : BeamcCore.Opt.ssa_sym.sym.Arena) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (q : certcheck_mach.path_check.P) : Prop :=
  a.nodes.val <+: E.nodes.val → Ok f V a q

theorem okLits_OkB (f V E) : BeamcProofs.SsaSym.Ext.OkLits (OkB f V E) :=
  fun _ _ _ h1 h2 h3 _ h hp => Ok.lits h1 h2 h3 (h hp)

/-- `RunOk`'s `Ok` reads `lits`, `lit_at`, `alive` only: it meets ASSUME-STEP's `OkLitsAnyDecided`
(the `c2` justification runs with `(c1, true)` pushed on `decided`). -/
theorem ok_okLitsAnyDecided (f V) : BeamcProofs.SsaSym.Ext.OkLitsAnyDecided (Ok f V) :=
  fun _ _ _ hl ha hal h => Ok.lits hl ha hal h

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`OkStep` for B3's `Ok`** (rule 8's half): the src side of a `Next` row keeps `Ok`. The
`justifies` half is B3's (`justOk`, with its frame `jframe`: the clauses of `JustifiesFails`). -/
theorem okStep_src {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Std.Usize}
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    {E : BeamcCore.Opt.ssa_sym.sym.Arena} (kE : KidsIn E) (wE : ArenaWF E) :
    OkStep (OkB f V E) f px b := by
  intro a1 q1 kk w1 a2 q2 w2 row noPair wf lanes nov bound ok1B
  suffices H : a2.nodes.val <+: E.nodes.val → Ok f V a2 q1 ∧ Ok f V a2 q2 from
    ⟨fun h => (H h).1, fun h => (H h).2⟩
  intro h2E
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tn⟩ :=
    src_row_next row noPair
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  -- ar2 ⊑ a2
  obtain ⟨pre2, wfup⟩ : absArena ar2 <+: absArena a2 ∧ ((absArena ar2).WF → (absArena a2).WF) := by
    rcases tn with ⟨-, rfl, -, -⟩ | ⟨-, rfl, -, -⟩ | ⟨-, vi, i1, d, ps1, -, -, hj, nov', -, -⟩
    · exact ⟨List.prefix_refl _, id⟩
    · exact ⟨List.prefix_refl _, id⟩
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
  have hkind : (absInstrSym s3).kind ≠ .unsupported ∧ (absInstrSym s3).kind ≠ .raising := by
    rcases tn with ⟨hk', -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩ <;> simp [absInstrSym, absKind, hk']
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel hkind.1 hkind.2 hlen inS' alanes dsafe bound2
  -- a1 ⊑ ar2: value nodes, well-formed, typed
  have gW : SrcGrowW a1 ar2 := SrcGrowW.of_abs (p01.trans p12) (NewSrc.trans p12 ns01 ns12)
  have wf2 : (absArena ar2).WF := (w12 (w01 wf).1).1
  have ok2 : Ok f V ar2 q1 := Ok.grow gW wf2 (by simp [absArena] at bound2; omega)
    (ok1B (gW.pre.trans ((ext_prefix pre2).trans h2E)))
    (fun t => (w12 (w01 wf).1).2 ((w01 wf).2 t)) envT
  rcases tn with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, -, vi, i1, -, -, -, -, hl⟩ |
      ⟨-, vi, i1, d, ps1, -, hnd, hj, nov', -, -, hl⟩
  · exact ⟨ok2, ok2⟩
  · exact ⟨ok2, Ok.lits hl.1 hl.2.1 hl.2.2.1 ok2⟩
  · obtain ⟨n, rfl⟩ := next_dec_shape hnd
    have okj := justOk _ _ _ _ _ _ _ _ _ hj nov' (KidsIn.ofPrefix h2E kE) (ArenaWF.ofPrefix h2E wE)
      (Ok.lits rfl rfl rfl ok2)
    exact ⟨Ok.lits rfl rfl rfl okj, Ok.lits hl.1 hl.2.1 hl.2.2.1 okj⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `Ok` across a `Jump` / `Branch` terminator (`src_term = Edge`): forward, from the segment's
`Ok ar ps` to the arena and walk state of the edge (before `bind_params`). -/
theorem ok_src_goto {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Std.Usize} {arm : Std.U32}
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
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (kOut : KidsIn ar') (wOut : ArenaWF ar') (ok : Ok f V ar ps)
    -- the joined step (ASSUME-STEP) is covered separately
    (nassume : ∀ uses ops ar1 cond edges,
      BeamcCore.CertCheck.ssa.verify.term_uses blk.term (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = .ok uses →
      certcheck_mach.path_check.syms ar f ps uses.deref = .ok (ops, ar1) →
      BeamcCore.CertCheck.ssa_sym.ssa.term_sym blk.term ops.deref =
        .ok (BeamcCore.CertCheck.ssa_sym.ssa.TermSym.Goto cond edges) →
      ¬ AssumeOut ar1 f px ps cond edges arm w ar' ps' w') : Ok f V ar' ps' ∧ (absArena ar').WF := by
  obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, e, he, het, hav, hcase⟩ :=
    src_term_goto hterm hb hj
  replace hcase := hcase.imp_right (fun h => h.resolve_right (nassume _ _ _ _ _ hu hs hts))
  obtain ⟨pre1, wfup⟩ : absArena ar1 <+: absArena ar' ∧ ((absArena ar1).WF → (absArena ar').WF) := by
    rcases hcase with ⟨-, rfl, -, -⟩ | ⟨-, -, d, ps1, -, hjs, nov', -⟩
    · exact ⟨List.prefix_refl _, id⟩
    · exact jframe _ _ _ _ _ _ _ _ _ hjs nov' (by omega)
  have bound1 : (absArena ar1).length < NONE := by have := pre1.length_le; omega
  have g01 : SGrow f ar ar1 := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  have ok1 : Ok f V ar1 ps := Ok.grow (SrcGrowW.of_abs p01 ns01) (w01 wf).1
    (by simp [absArena] at bound1; omega) ok (w01 wf).2 envT
  rcases hcase with ⟨-, rfl, rfl, -⟩ | ⟨-, -, d, ps1, hnd, hjs, nov', _, -, rfl⟩
  · exact ⟨ok1, (w01 wf).1⟩
  · obtain ⟨n, rfl⟩ := next_dec_shape hnd
    have o1 : Ok f V ar1 { ps with next_dec := n } := Ok.lits rfl rfl rfl ok1
    have o2 := justOk _ _ _ _ _ _ _ _ _ hjs nov' kOut wOut o1
    exact ⟨Ok.lits (q := { ps with next_dec := n }) rfl rfl rfl o2, wfup (w01 wf).1⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- The walk's entries lie in the arena with their declared lanes (`OkStep`'s `lanes`). -/
def EnvLanes (f : BeamcCore.Opt.ssa.SsaFunction) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat), (envOf ps)[v.val]? = some i → i ≠ NONE →
    i < (absArena ar).length ∧ (laneOf f (absArena ar) i).map valTypeCode = (valType f v).map valTypeCode

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `Ok` across one of T's rows accepted by `assume_row` (ASSUME-STEP): the src side of a pure or
marker row; the walk's entries keep their lanes. -/
theorem ok_assume_row {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {saved saved' : alloc.vec.Vec (Std.Usize × Std.U32)}
    (row : certcheck_mach.path_check.assume_row ar f ps ins saved = .ok (true, ar', ps', saved'))
    (wf : (absArena ar).WF) (bound : (absArena ar').length + 4 < NONE) (lanes : EnvLanes f ar ps)
    (envT : EnvTyped f V) (dsafe : DstSafe f) (hok : Ok f V ar ps) :
    Ok f V ar' ps' ∧ (absArena ar').WF ∧ EnvLanes f ar' ps' := by
  obtain ⟨uses, args, ar1, s3, hu, hs, nov1, hn, -, hq, nov2, hd⟩ := assume_row_ok row
  have huses : uses.val = symOperands ins := cc_uses_eq hu
  have bound2 : (absArena ar').length < NONE := by omega
  have rel := instr_sym_realizes hq nov2 bound2
  have l1 := rel.1.length_le
  have bound1 : (absArena ar1).length < NONE := by omega
  have g01 : SGrow f ar ar1 := by
    have hs' := hs
    unfold certcheck_mach.path_check.syms at hs'
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs'
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bound1
  have dchk : ∀ ins (d : BeamcCore.Opt.ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) → DstChecked f ins :=
    fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr []))
  obtain ⟨inS, slen, alanes⟩ := syms_lanes hs nov1 bound1 hn (fun v i hv ne => (lanes v i hv ne).1)
    (fun v i hv ne => (lanes v i hv ne).2) dchk
  rw [BeamcProofs.Ssa.deref_val, huses] at alanes
  rw [BeamcProofs.Ssa.deref_val] at rel
  have hlen : (symOperands ins).length = (args.val.map (·.val)).length := by
    rw [BeamcProofs.Ssa.deref_val, huses] at slen; simpa using slen.symm
  have inS' : ∀ x ∈ args.val.map (·.val), x < (absArena ar1).length :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact inS y hy
  have hkind : (absInstrSym s3).kind ≠ .unsupported ∧ (absInstrSym s3).kind ≠ .raising := by
    rcases hd with ⟨hk', -⟩ | ⟨hk', -⟩ <;> simp [absInstrSym, absKind, hk']
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel hkind.1 hkind.2 hlen inS' alanes dsafe bound2
  have gW : SrcGrowW ar ar' := SrcGrowW.of_abs (p01.trans p12) (NewSrc.trans p12 ns01 ns12)
  have wf2 : (absArena ar').WF := (w12 (w01 wf).1).1
  have ok2 : Ok f V ar' ps := Ok.grow gW wf2 (by simp [absArena] at bound2; omega) hok
    (fun t => (w12 (w01 wf).1).2 ((w01 wf).2 t)) envT
  have p02 := p01.trans p12
  have old : EnvLanes f ar' ps := fun v i hv ne =>
    ⟨Nat.lt_of_lt_of_le (lanes v i hv ne).1 p02.length_le,
      by rw [laneOf_prefix p02 (lanes v i hv ne).1]; exact (lanes v i hv ne).2⟩
  rcases hd with ⟨hk, rfl, -⟩ | ⟨hk, vi, i1, hdefs, ne, lenv, -, e, r, rfl, henv, -⟩
  · exact ⟨ok2, wf2, old⟩
  · refine ⟨Ok.lits rfl rfl rfl ok2, wf2, fun v j hv nj => ?_⟩
    rw [henv] at hv
    by_cases hvv : v.val = vi.val
    · rw [hvv, List.getElem?_set_self (by simpa [envOf] using lenv)] at hv
      cases hv
      have hv' : v = vi := UScalar.eq_of_val_eq hvv
      subst hv'
      obtain ⟨t, hrc, R⟩ := rel_pure rel hk hdefs
      have tok := (recipe_ok (f := f) hlen inS').1 v t hrc
      refine ⟨?_, ?_⟩
      · rcases realized_lt_or_none R tok with lt | hn'
        · exact lt
        · exact absurd hn' ne
      · rw [realized_lane R (by omega)]
        exact ((recipe_typed alanes (dsafe ins _ v t (.inl hrc)) hlen).1 v t hrc).2
    · rw [List.getElem?_set_ne (Ne.symm hvv)] at hv
      exact old v j hv nj

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
theorem ok_assumeRows {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps0 : certcheck_mach.path_check.P}
    (wf0 : (absArena ar0).WF) (lanes0 : EnvLanes f ar0 ps0) (ok0 : Ok f V ar0 ps0)
    (envT : EnvTyped f V) (dsafe : DstSafe f) :
    ∀ {k ar ps}, AssumeRows f sb ar0 ps0 k ar ps → (absArena ar).length + 4 < NONE →
      Ok f V ar ps ∧ (absArena ar).WF ∧ EnvLanes f ar ps := by
  intro k ar ps h
  induction h with
  | nil => intro _; exact ⟨ok0, wf0, lanes0⟩
  | snoc kk hkk prev hk row ih =>
    intro bound
    have p := (assume_row_prefix row (by omega)).1
    obtain ⟨o1, w1, l1⟩ := ih (by have := p.length_le; omega)
    exact ok_assume_row row w1 bound l1 envT dsafe o1

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`Ok` across ASSUME-STEP** (`src_term`'s `Goto` accepted by `assume_step`): the src side of the
operand interning, the rejected `c1` justification (`justOkF`, row `JUSTIFIES-OK`; its arena half `JUSTIFIES-GROW`), T's rows, T's
terminator operands and the accepted `c2` justification (`justOk`), then `decided` restored. -/
theorem ok_src_assume {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {arm : Std.U32}
    {ar ar1 ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {ops : alloc.vec.Vec Std.U32} {cond : Std.U32}
    {edges : alloc.vec.Vec (BeamcCore.Opt.ssa.BlockId × alloc.vec.Vec Std.U32)}
    (hs : certcheck_mach.path_check.syms ar f ps uses.deref = .ok (ops, ar1)) (nov1 : ar1.overflow = false)
    (hA : AssumeOut ar1 f px ps cond edges arm w ar' ps' w')
    (wf : (absArena ar).WF) (bound : (absArena ar').length + 4 < NONE) (lanes : EnvLanes f ar ps)
    (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = .ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = .ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (jgrow : JustifiesGrow)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = .ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (kOut : KidsIn ar') (wOut : ArenaWF ar')
    (hok : Ok f V ar ps) : Ok f V ar' ps' ∧ (absArena ar').WF := by
  obtain ⟨-, -, d, ps1, ar2, w1, hnd, hj1, nov2, hst, nov'⟩ := hA
  obtain ⟨-, c2, ar3, ps3, v, hac, hc2, -, hj2, v1, -, rfl⟩ := assume_step_ok hst
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  obtain ⟨bi, tu, vT, sb, arR, psR, saved, usesT, opsT, edges2, e2, e1, -, -, -, -, -, rowsR, -, -,
    -, hsT, nov3, -, -, -, -, -, -, -, eT, rfl, -, -⟩ := assume_cond_ok hac hc2
  have bnd' : (absArena ar').length < NONE := by omega
  obtain ⟨p3, wk3⟩ := jframe _ _ _ _ _ _ _ _ _ hj2 nov' bnd'
  have bnd3 : (absArena ar3).length < NONE := Nat.lt_of_le_of_lt p3.length_le bnd'
  have hsT' := hsT
  unfold certcheck_mach.path_check.syms at hsT'
  have gR3 : SGrow f arR ar3 := syms_loop_grow arR _ _ _ _ _ (SGrow.refl f arR) hsT'
  obtain ⟨pR3, nsR3, wR3⟩ := gR3 nov3 bnd3
  have bndR : (absArena arR).length < NONE := Nat.lt_of_le_of_lt pR3.length_le bnd3
  have p2R : absArena ar2 <+: absArena arR := assumeRows_prefix rowsR bndR
  have bnd2 : (absArena ar2).length < NONE := Nat.lt_of_le_of_lt p2R.length_le bndR
  have p12 := jgrow _ _ _ _ _ _ _ _ _ hj1 nov2 bnd2
  have bnd1 : (absArena ar1).length < NONE := Nat.lt_of_le_of_lt p12.length_le bnd2
  have hs' := hs
  unfold certcheck_mach.path_check.syms at hs'
  have g01 : SGrow f ar ar1 := syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs'
  obtain ⟨p01, ns01, w01⟩ := g01 nov1 bnd1
  have ok1 : Ok f V ar1 ps := Ok.grow (SrcGrowW.of_abs p01 ns01) (w01 wf).1
    (by simp [absArena] at bnd1; omega) hok (w01 wf).2 envT
  have n2E : ar2.nodes.val <+: ar'.nodes.val := ext_prefix (p2R.trans (pR3.trans p3))
  have ok2 := justOkF _ _ _ _ _ _ _ _ _ hj1 nov2 (KidsIn.ofPrefix n2E kOut) (ArenaWF.ofPrefix n2E wOut) (Ok.lits (q' := { ps with next_dec := n }) rfl rfl rfl ok1)
  have p02 := p01.trans p12
  have lanes2 : EnvLanes f ar2 { ps with next_dec := n } := fun v i hv ne =>
    ⟨Nat.lt_of_lt_of_le (lanes v i hv ne).1 p02.length_le,
      by rw [laneOf_prefix p02 (lanes v i hv ne).1]; exact (lanes v i hv ne).2⟩
  obtain ⟨okR, wfR, -⟩ := ok_assumeRows ok2.2.1.1 lanes2 ok2 envT dsafe rowsR
    (by have := pR3.length_le; have := p3.length_le; omega)
  have ok3 : Ok f V ar3 psR := Ok.grow (SrcGrowW.of_abs pR3 nsR3) (wR3 wfR).1
    (by simp [absArena] at bnd3; omega) okR (wR3 wfR).2 envT
  have ok4 := justOk _ _ _ _ _ _ _ _ _ hj2 nov' kOut wOut
    (Ok.lits (q' := { { psR with env := eT } with decided := v }) rfl rfl rfl ok3)
  exact ⟨Ok.lits rfl rfl rfl ok4, wk3 (wR3 wfR).1⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `Ok` across a `Jump` / `Branch` terminator, whichever way `srcGoto` accepted the edge (ordinary
or ASSUME-STEP). -/
theorem ok_src_goto_any {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b : Std.Usize} {arm : Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (hb : f.blocks.val[b.val]? = some blk)
    (hj : (∃ d a, blk.term = .Jump d a) ∨ ∃ c t1 a1 t2 a2, blk.term = .Branch c t1 a1 t2 a2)
    (hterm : certcheck_mach.path_check.src_term ar f px ps b arm w = .ok (.Edge t a, ar', ps', w'))
    (wf : (absArena ar).WF) (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (lanes : EnvLanes f ar ps) (envT : EnvTyped f V) (dsafe : DstSafe f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = .ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF))
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = .ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (jgrow : JustifiesGrow)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = .ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (kOut : KidsIn ar') (wOut : ArenaWF ar')
    (hok : Ok f V ar ps) : Ok f V ar' ps' ∧ (absArena ar').WF := by
  obtain ⟨uses, ops, ar1, cond, edges, hu, hs, nov1, hn, hts, -⟩ := src_term_goto hterm hb hj
  by_cases hA : AssumeOut ar1 f px ps cond edges arm w ar' ps' w'
  · exact ok_src_assume hs nov1 hA wf bound lanes envT dsafe jframe justOk jgrow justOkF kOut wOut hok
  · exact ok_src_goto hb hj hterm wf nov bound envT jframe justOk kOut wOut hok
      (fun uses' ops' ar1' cond' edges' hu' hs' hts' => by
        rw [hu] at hu'
        cases Result.ok_injective hu'
        rw [hs] at hs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs')
        rw [hts] at hts'
        cases Result.ok_injective hts'
        exact hA)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `Ok` across a taken failure row (`src_row … true = Left t a`). -/
theorem ok_src_taken {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {b k : Std.Usize}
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
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (kOut : KidsIn ar') (wOut : ArenaWF ar') (ok : Ok f V ar ps)
    -- U1 (a BIF call whose exception check decided it raised): rule 6's barrier pairing
    -- (`pair_barrier_ok`, P1) and the exception check's decision keep `Ok`.
    (u1 : ∀ blk ins s3 ar2, f.blocks.val[b.val]? = some blk → blk.instrs.val[k.val]? = some ins →
      TakenExc f px ps w ins s3 ar2 ar' ps' w' t → Ok f V ar' ps' ∧ (absArena ar').WF) :
    Ok f V ar' ps' ∧ (absArena ar').WF := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hk, hu, hs, nov1, hn, -, s3, ar2, hq, nov2, tk, -⟩ :=
    src_row_taken row
  rcases tk with tk | tk
  case inr => exact u1 blk ins s3 ar2 hb hk tk
  obtain ⟨hk', vi, i1, d, ps1, hdefs, hnd, hj, nov', hx, _, rfl⟩ := tk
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
  obtain ⟨p12, ns12, w12⟩ := instr_grow rel (by simp [absInstrSym, absKind, hk'])
    (by simp [absInstrSym, absKind, hk']) hlen inS' alanes dsafe bound2
  have gW : SrcGrowW ar ar2 := SrcGrowW.of_abs (p01.trans p12) (NewSrc.trans p12 ns01 ns12)
  have wf2 : (absArena ar2).WF := (w12 (w01 wf).1).1
  have ok2 : Ok f V ar2 ps := Ok.grow gW wf2 (by simp [absArena] at bound2; omega) ok
    (fun t => (w12 (w01 wf).1).2 ((w01 wf).2 t)) envT
  obtain ⟨n, rfl⟩ := next_dec_shape hnd
  have o1 : Ok f V ar2 { ps with next_dec := n } := Ok.lits rfl rfl rfl ok2
  have o2 := justOk _ _ _ _ _ _ _ _ _ hj nov' kOut wOut o1
  exact ⟨Ok.lits (q := { ps with next_dec := n }) rfl rfl rfl o2, wfup wf2⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- One src intern keeps `Ok` (a value node over existing operands, typed if the arena was). -/
theorem Ok.intern {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {A A' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q : certcheck_mach.path_check.P} {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern A n = ok (id, A')) (nov : A'.overflow = false)
    (bound : (absArena A').length < NONE) (src : SrcNode (absNode n))
    (below : (absNode n).Below (absArena A).length)
    (ty : TypedOps f (absArena A) → TypedOps f (absArena A'))
    (envT : EnvTyped f V) (ok : Ok f V A q) :
    Ok f V A' q ∧ InternR (absArena A) (absNode n) (absArena A') id.val := by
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

/-- Whether a switch key matches the selected value, as the lowered select reads it: exact
equality (`Exact`, `ta = false`) or the tuple's arity (`TupleArity`, `ta = true`). -/
def swMatch (ta : Bool) (v : BeamcProofs.Spec.FullVal) (key : BeamcCore.Opt.ssa.SwitchKey) : Bool :=
  BeamcProofs.Spec.FullSsa.SelectKind.matches (if ta then .tupleArity else .exact) v
    (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey key)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `switch_cond` on an accepted key: the key's constant node, then the compare node over it
(`OP_TEST_ARITY` for a tuple-arity switch, `OP_CMP` otherwise); a tuple-arity key is a small
`>= 0`. -/
theorem switch_cond_ok {A A' : BeamcCore.Opt.ssa_sym.sym.Arena} {ta : Bool} {v : Std.U32}
    {key : BeamcCore.Opt.ssa.SwitchKey} {c : Std.U32}
    (h : certcheck_mach.path_check.switch_cond A ta v key = ok (c, A')) (hc : c ≠ ssa_sym.sym.NONE) :
    ∃ (n : BeamcCore.Opt.ssa_sym.sym.Node) (k : Std.U32) (A1 : BeamcCore.Opt.ssa_sym.sym.Arena),
      ssa_sym.sym.Arena.intern A n = ok (k, A1) ∧ IsLeafNode (absNode n) ∧ SrcNode (absNode n) ∧
      (∀ (E : Env), denote [absNode n] E 0 = some (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey key)) ∧
      (∀ g, laneOf g [absNode n] 0 = some .Term) ∧
      ssa_sym.sym.Arena.intern A1 (BeamcCore.Opt.ssa_sym.sym.Node.Op
        (if ta then ssa_sym.ssa.OP_TEST_ARITY else ssa_sym.ssa.OP_CMP) v k) = ok (c, A') ∧
      (ta = true → ∃ x : Std.I64, key = .Small x ∧ 0 ≤ x.val) := by
  unfold certcheck_mach.path_check.switch_cond at h
  cases key with
  | Small x =>
    cases ta
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨k, A1⟩, hk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨_, k, A1, hk, by simp [absNode, IsLeafNode], by simp [absNode, SrcNode],
        fun E => by simp [absNode, denote, BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey],
        fun g => by simp [absNode, laneOf_single], by simpa using h, fun e => by cases e⟩
    · simp only [↓reduceIte] at h
      by_cases hx : x < 0#i64
      · rw [if_pos hx] at h
        have e := Result.ok_injective h
        simp only [Prod.mk.injEq] at e
        exact absurd e.1.symm hc
      · rw [if_neg hx] at h
        obtain ⟨⟨k, A1⟩, hk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        try simp only [↓reduceIte] at h
        refine ⟨_, k, A1, hk, by simp [absNode, IsLeafNode], by simp [absNode, SrcNode],
          fun E => by simp [absNode, denote, BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey],
          fun g => by simp [absNode, laneOf_single], by simpa using h, fun _ => ⟨x, rfl, ?_⟩⟩
        scalar_tac
  | Atom x =>
    cases ta
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨k, A1⟩, hk, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      exact ⟨_, k, A1, hk, by simp [absNode, IsLeafNode], by simp [absNode, SrcNode],
        fun E => by simp [absNode, denote, BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey],
        fun g => by simp [absNode, laneOf_single], by simpa using h, fun e => by cases e⟩
    · simp only [↓reduceIte] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact absurd e.1.symm hc

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
theorem denoteFails_op {A : Arena} {E : Env} {i o a b : Nat} (h : A[i]? = some (.op o a b)) :
    denoteFails A E i = none := by
  unfold denoteFails; rw [h]

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- The denotation of a binary node `Op(o, a, b)` over well-formed operands. -/
theorem denote_op2 {A : Arena} {E : Env} {i o a b : Nat} {va vb : BeamcProofs.Spec.FullVal}
    (h : A[i]? = some (.op o a b)) (al : a < i) (bl : b < i) (bn : b ≠ NONE)
    (da : denote A E a = some va) (db : denote A E b = some vb) :
    denote A E i = evalOpX E.names o va (some vb) := by
  rw [denote.eq_def, h]
  simp only [if_pos al, da, if_neg bn, if_pos bl, db]

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- The denotation of a unary node `Op(o, a, NONE)`. -/
theorem denote_op1 {A : Arena} {E : Env} {i o a : Nat} {va : BeamcProofs.Spec.FullVal}
    (h : A[i]? = some (.op o a NONE)) (al : a < i) (da : denote A E a = some va) :
    denote A E i = evalOpX E.names o va none := by
  rw [denote.eq_def, h]
  simp only [if_pos al, da, ↓reduceIte]

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- The selected value's key decision, as the compare node denotes it. -/
theorem swMatch_cond (names : List String) (ta : Bool) (vval : BeamcProofs.Spec.FullVal)
    (key : BeamcCore.Opt.ssa.SwitchKey) (tup : ta = true → (∃ fs, vval = .tuple fs) ∧ ∃ x : Std.I64, key = .Small x ∧ 0 ≤ x.val) :
    evalOpX names (if ta then 10 else 200) vval (some (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey key)) =
      some (.bool (swMatch ta vval key)) := by
  cases ta
  · simp only [Bool.false_eq_true, ↓reduceIte, swMatch, BeamcProofs.Spec.FullSsa.SelectKind.matches]
    rfl
  · obtain ⟨⟨fs, rfl⟩, x, rfl, hx⟩ := tup rfl
    simp only [↓reduceIte, swMatch, BeamcProofs.Spec.FullSsa.SelectKind.matches,
      BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey]
    show ext10 (.tuple fs) (some (.int x.val)) = _
    simp only [ext10, if_pos hx, BeamcProofs.Spec.FullVal.exactEq]
    congr 2
    try simp only [BeamcProofs.Spec.FullVal.exactEq]
    by_cases e : fs.length = x.val.toNat
    · have e' : (fs.length : Int) = x.val := by omega
      simp [e, e', hx]
    · have e' : ¬ ((fs.length : Int) = x.val) := by omega
      simp [e, e']

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **One case of `src_switch`'s loop, unpacked** (accepted): the key's condition is not `NONE`, a
decision was taken and justified with `holds = (j = a)`. -/
theorem switch_body_ok {px : BeamcCore.CertCheck.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {ta : Bool} {a : Std.Usize} {vsym : Std.U32} {last : Std.Usize}
    {v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {v2 : alloc.vec.Vec Std.U32} {i : Std.U32} {b : Bool}
    {ps : certcheck_mach.path_check.P} {work : Std.U64} {j : Std.Usize}
    {n1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {t1 : alloc.vec.Vec Std.U32} {i1 : Std.U32}
    {ps1 : certcheck_mach.path_check.P} {w1 : Std.U64} {j1 : Std.Usize}
    (h : certcheck_mach.path_check.src_switch_loop.body px cases ta a vsym last v1 v2 i b ps work true j =
      ok (ControlFlow.cont (n1, t1, i1, false, ps1, w1, true, j1))) :
    j < last ∧ ∃ (sc : BeamcCore.Opt.ssa.SwitchCase) (cond : Std.U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (d : BeamcCore.CertCheck.certfmt.Decision) (ps3 : certcheck_mach.path_check.P) (v3 : alloc.vec.Vec (Std.U32 × Bool)),
      Slice.index_usize cases j = ok sc ∧
      certcheck_mach.path_check.switch_cond ⟨v1, v2, i, b⟩ ta vsym sc.key = ok (cond, ar1) ∧
      cond ≠ ssa_sym.sym.NONE ∧
      certcheck_mach.path_check.next_dec ps px = ok (some d, ps3) ∧
      certcheck_mach.path_check.justifies ar1 ps3 px d cond (decide (j = a)) work =
        ok (true, ⟨n1, t1, i1, false⟩, w1) ∧
      alloc.vec.Vec.push ps3.decided (cond, decide (j = a)) = ok v3 ∧
      ps1 = { ps3 with decided := v3 } ∧
      j + 1#usize = ok j1 := by
  unfold certcheck_mach.path_check.src_switch_loop.body at h
  replace h := iteB_t (c := true) rfl h
  by_cases hjl : j < last
  swap
  · have e := Result.ok_injective (iteP_f hjl h); simp at e
  replace h := iteP_t hjl h
  refine ⟨hjl, ?_⟩
  bindv h as sc with hsc
  bindv h as ⟨cond, ar1⟩ with hc
  bindv h as ⟨ar2, ps2, work1, ok2⟩ with hif
  bindv h as ok3 with hok3
  bindv h as j2 with hj2
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨en, et, ei, eo, eps, ew, eok, ej⟩ := e
  have hov : ar2.overflow = false := eo
  have hok2 : ok2 = true := by
    rw [hov] at hok3; simp only [Bool.false_eq_true, ↓reduceIte] at hok3
    have := Result.ok_injective hok3; rw [this]; exact eok
  by_cases hcn : cond = ssa_sym.sym.NONE
  · rw [if_pos hcn] at hif
    have e2 := Result.ok_injective hif
    simp only [Prod.mk.injEq] at e2
    rw [hok2] at e2; exact absurd e2.2.2.2 (by simp)
  rw [if_neg hcn] at hif
  bindv hif as ⟨o, ps3⟩ with hnd
  rcases o with _ | d
  · exfalso
    have e2 := Result.ok_injective hif
    simp only [Prod.mk.injEq] at e2
    have : ok2 = false := e2.2.2.2.symm
    rw [this] at hok2; cases hok2
  try simp only at hif
  bindv hif as ⟨jb, ar3, work2⟩ with hjust
  bindv hif as ⟨pp, bb⟩ with hpb
  have e2 := Result.ok_injective hif
  simp only [Prod.mk.injEq] at e2
  obtain ⟨ea3, epp, ew2, ebb⟩ := e2
  cases jb
  · exfalso
    have e4 := Result.ok_injective (iteB_f (c := false) rfl hpb)
    simp only [Prod.mk.injEq] at e4
    rw [← e4.2] at ebb; rw [← ebb] at hok2; cases hok2
  replace hpb := iteB_t (c := true) rfl hpb
  bindv hpb as v3 with hv3
  have e4 := Result.ok_injective hpb
  simp only [Prod.mk.injEq] at e4
  obtain ⟨epp2, -⟩ := e4
  have ar2eq : ar2 = ⟨n1, t1, i1, false⟩ := by
    cases ar2; simp only at en et ei eo; subst en et ei eo; rfl
  refine ⟨sc, cond, ar1, d, ps3, v3, hsc, hc, hcn, hnd, ?_, hv3, ?_, by rw [hj2, ej]⟩
  · rw [hjust, ea3, ar2eq, ew2, ew]
  · rw [← eps, ← epp, ← epp2]

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **One case of `src_switch`'s loop** (accepted, not overflowed): the key and its compare node are
src nodes (`Ok` kept, typed), the decision is justified, and (the value a tuple for a tuple-arity
switch) its value says whether the key matches the selected value. -/
theorem switch_step {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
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
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (just : JustifiesFails V (Ok f V))
    -- `JUSTIFIESFAILS-DECIDED`: the decided entries are true whenever the scrutinee has a value
    (dtr : ∀ vval, denote (absArena ⟨v1, v2, i, false⟩) V vsym.val = some vval →
      (ta = true → ∃ fs, vval = .tuple fs) → BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨v1, v2, i, false⟩) ps)
    (kN : KidsIn (⟨n1, t1, i1, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena))
    (wN : ArenaWF (⟨n1, t1, i1, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena))
    (ok : Ok f V ⟨v1, v2, i, false⟩ ps) :
    j.val + 1 = j1.val ∧ j < last ∧ absArena ⟨v1, v2, i, false⟩ <+: absArena ⟨n1, t1, i1, false⟩ ∧
      Ok f V ⟨n1, t1, i1, false⟩ ps1 ∧ (∃ n dv, ps1 = {ps with next_dec := n, decided := dv}) ∧
      ∀ vval, denote (absArena ⟨v1, v2, i, false⟩) V vsym.val = some vval →
        (ta = true → ∃ fs, vval = .tuple fs) →
        ∃ hj : j.val < cases.val.length,
          swMatch ta vval (cases.val[j.val]'hj).key = decide (j = a) ∧
          BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨n1, t1, i1, false⟩) ps1 := by
  obtain ⟨hjl, sc, cond, ar1, d, ps3, v3, hsc, hc, hcn, hnd, hjust, hv3, hps1, hj2⟩ := switch_body_ok h
  have nov3 : (⟨n1, t1, i1, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena).overflow = false := rfl
  obtain ⟨pre13, wf13, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hjust nov3 bound
  have bound1 : (absArena ar1).length < NONE := by have := pre13.length_le; omega
  obtain ⟨kn, k, ar, hki, kleaf, ksrc, kden, klane, hci, hta⟩ := switch_cond_ok hc hcn
  have novk : ar.overflow = false := by
    cases e : ar.overflow
    · rfl
    · have := intern_ov hci e; rw [nov1] at this; cases this
  obtain ⟨-, r2⟩ := intern_full hci nov1 bound1
  have boundk : (absArena ar).length < NONE := by have := r2.pre.length_le; omega
  obtain ⟨-, r1⟩ := intern_full hki novk boundk
  have wf0 := ok.2.1.1
  obtain ⟨okk, -⟩ := Ok.intern hki novk boundk ksrc (by clear * - kleaf; cases h : absNode kn <;> simp_all [IsLeafNode, Node.Below])
    (fun t => r1.typed_leaf kleaf t wf0 (by omega)) envT ok
  have klt : k.val < (absArena ar).length := (List.getElem?_eq_some_iff.mp r1.get).1
  have vlt' : vsym.val < (absArena ar).length := Nat.lt_of_lt_of_le vlt r1.pre.length_le
  have wfk : (absArena ar).WF := okk.2.1.1
  have opn : absNode (.Op (if ta then ssa_sym.ssa.OP_TEST_ARITY else ssa_sym.ssa.OP_CMP) vsym k) =
      .op (if ta then 10 else 200) vsym.val k.val := by
    cases ta <;> simp [absNode, ssa_sym.ssa.OP_CMP, ssa_sym.ssa.OP_TEST_ARITY]
  have knn : k.val ≠ NONE := by omega
  have sig : opSig (if ta then 10 else 200) = some ([some .Term, some .Term], .Bool) := by
    cases ta
    · exact opSig_cmp (c := 0) (by omega)
    · rfl
  obtain ⟨ok1', -⟩ := Ok.intern hci nov1 bound1 (by rw [opn]; trivial)
    (by rw [opn]; exact ⟨vlt', .inr klt⟩)
    (fun t => by
      refine r2.typed_op (o := if ta then 10 else 200) (a := vsym.val) (b := k.val) (by rw [opn]; exact .inl rfl) ?_ vlt'
        (.inr klt) t wfk (by omega)
      refine ⟨[some .Term, some .Term], .Bool, sig, ?_, .inr ?_⟩
      · simp only [LaneFits]; rw [laneOf_prefix r1.pre vlt]; exact vlane
      · simp only [LaneFits]; rw [laneOf_get r1.get, klane]; rfl) envT okk
  obtain ⟨nn, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  have okj := justOk _ _ _ _ _ _ _ _ _ hjust nov3 kN wN (Ok.lits rfl rfl rfl ok1')
  refine ⟨?_, hjl, (r1.pre.trans r2.pre).trans pre13, by rw [hps1]; exact Ok.lits rfl rfl rfl okj, ⟨nn, v3, hps1⟩,
    fun vval dv tup => ?_⟩
  · have := UScalar.add_equiv j 1#usize; rw [hj2] at this; simp at this; omega
  obtain ⟨hjc, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsc
  refine ⟨hjc, ?_⟩
  obtain ⟨-, -, -, dn⟩ := just _ _ _ _ _ _ _ _ _ hjust nov3 bound
  have hcond : (absArena ar1)[cond.val]? = some (.op (if ta then 10 else 200) vsym.val k.val) := by
    rw [← opn]; exact r2.get
  have clt : cond.val < (absArena ar1).length := (List.getElem?_eq_some_iff.mp hcond).1
  obtain ⟨al, bl⟩ := ok1'.2.1.1 cond.val _ vsym.val k.val (.inl hcond)
  have bl' : k.val < cond.val := by rcases bl with bl | bl; exact absurd bl knn; exact bl
  have dv1 : denote (absArena ar1) V vsym.val = some vval := by
    rw [denote_prefix V (r1.pre.trans r2.pre) _ vlt]; exact dv
  have dk1 : denote (absArena ar1) V k.val = some (BeamcProofs.Opt.Extracted.CoreToFullSsa.switchKey (cases.val[j.val]'hjc).key) := by
    rw [denote_prefix V r2.pre _ klt, denote_leaf V kleaf r1.get]; exact kden V
  have dc : denote (absArena ar1) V cond.val = some (.bool (swMatch ta vval (cases.val[j.val]'hjc).key)) := by
    rw [denote_op2 hcond al bl' knn dv1 dk1]
    exact swMatch_cond _ ta vval _ (fun e => ⟨tup e, hta e⟩)
  have dt0 : BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨n1, t1, i1, false⟩) ps :=
    (dtr vval dv tup).mono ((r1.pre.trans r2.pre).trans pre13)
  have dn := dn okj (dt0.of_decided rfl) (.inr (by rw [denote_prefix V pre13 _ clt, dc]; rfl))
  rw [denote_prefix V pre13 _ clt, dc] at dn
  rw [denoteFails_prefix V pre13 clt, denoteFails_op hcond] at dn
  have hm : swMatch ta vval (cases.val[j.val]'hjc).key = decide (j = a) := by
    rcases dn with dn | dn
    · cases dn
    · simp only [Option.some.injEq, BeamcProofs.Spec.FullVal.bool.injEq] at dn
      exact dn
  refine ⟨hm, ?_⟩
  -- the pushed `(cond, decide (j = a))` is true: `cond` denotes `swMatch …` (`dc`)
  intro p hp hnw
  rw [hps1] at hp
  change p ∈ v3.val at hp
  rw [BeamcProofs.Ssa.push_ok _ _ _ hv3] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact dt0 p hp hnw
  simp only [List.mem_singleton] at hp
  subst hp
  exact .inr (by rw [denote_prefix V pre13 _ clt, dc, hm])

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- A case that was not rejected ran on an arena that had not overflowed, and only grew it. -/
theorem switch_body_nov {px : BeamcCore.CertCheck.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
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
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false) :
    b = false ∧ absArena ⟨v1, v2, i, b⟩ <+: absArena ⟨n1, t1, i1, false⟩ := by
  obtain ⟨-, sc, cond, ar1, d, ps3, v3, -, hc, hcn, -, hjust, -, -, -⟩ := switch_body_ok h
  obtain ⟨pre13, -, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hjust rfl bound
  have bound1 : (absArena ar1).length < NONE := by have := pre13.length_le; omega
  obtain ⟨kn, k, ar, hki, -, -, -, -, hci, -⟩ := switch_cond_ok hc hcn
  have novk : ar.overflow = false := by
    cases e : ar.overflow
    · rfl
    · have := intern_ov hci e; rw [nov1] at this; cases this
  obtain ⟨-, r2⟩ := intern_full hci nov1 bound1
  have boundk : (absArena ar).length < NONE := by have := r2.pre.length_le; omega
  obtain ⟨nova, r1⟩ := intern_full hki novk boundk
  exact ⟨nova, (r1.pre.trans r2.pre).trans pre13⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`src_switch`'s loop** (accepted, not overflowed): `Ok` kept along the cases tried, and each
case `j < last` decided whether its key matches the selected value (`j = a`); for a tuple-arity
switch, while the value is a tuple (`tup`). -/
theorem switch_loop {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {cases : Slice BeamcCore.Opt.ssa.SwitchCase}
    {ta : Bool} {a : Std.Usize} {vsym : Std.U32} {last : Std.Usize}
    (A0 : BeamcCore.Opt.ssa_sym.sym.Arena) (ps0 : certcheck_mach.path_check.P)
    (vlt : (absArena A0).length < NONE → vsym.val < (absArena A0).length)
    (vlane : (absArena A0).length < NONE →
      (laneOf f (absArena A0) vsym.val).map valTypeCode = some (valTypeCode .Term))
    (Eend : BeamcCore.Opt.ssa_sym.sym.Arena) (kE : KidsIn Eend) (wE : ArenaWF Eend)
    (tup : (absArena A0).length < NONE → A0.nodes.val <+: Eend.nodes.val →
      ∀ vval, denote (absArena A0) V vsym.val = some vval → ta = true → ∃ fs, vval = .tuple fs)
    (envT : EnvTyped f V)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (just : JustifiesFails V (Ok f V)) :
    ∀ (v1 : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node) (v2 : alloc.vec.Vec Std.U32) (i : Std.U32) (b : Bool)
      (ps : certcheck_mach.path_check.P) (work : Std.U64) (ok1 : Bool) (j : Std.Usize) r,
      (ok1 = true → b = false → (absArena ⟨v1, v2, i, false⟩).length < NONE → v1.val <+: Eend.nodes.val →
        absArena A0 <+: absArena ⟨v1, v2, i, false⟩ ∧ Ok f V ⟨v1, v2, i, false⟩ ps ∧
        (∃ n dv, ps = {ps0 with next_dec := n, decided := dv}) ∧ j.val ≤ last.val ∧
        (∀ vval, denote (absArena A0) V vsym.val = some vval → ∀ j' (hj : j' < j.val) (hc : j' < cases.val.length),
          swMatch ta vval (cases.val[j']'hc).key = decide (j' = a.val)) ∧
        ∀ vval, denote (absArena A0) V vsym.val = some vval → (ta = true → ∃ fs, vval = .tuple fs) →
          BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨v1, v2, i, false⟩) ps) →
      certcheck_mach.path_check.src_switch_loop v1 v2 i b px ps cases work ta a vsym ok1 last j = ok r →
      (r.2.2.2.2.2.2 = true → r.2.2.2.1 = false →
        (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩).length < NONE → r.1.val <+: Eend.nodes.val →
        absArena A0 <+: absArena ⟨r.1, r.2.1, r.2.2.1, false⟩ ∧ Ok f V ⟨r.1, r.2.1, r.2.2.1, false⟩ r.2.2.2.2.1 ∧
        (∃ n dv, r.2.2.2.2.1 = {ps0 with next_dec := n, decided := dv}) ∧
        (∀ vval, denote (absArena A0) V vsym.val = some vval → ∀ j' (hj : j' < last.val) (hc : j' < cases.val.length),
          swMatch ta vval (cases.val[j']'hc).key = decide (j' = a.val)) ∧
        ∀ vval, denote (absArena A0) V vsym.val = some vval → (ta = true → ∃ fs, vval = .tuple fs) →
          BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩) r.2.2.2.2.1) := by
  intro v1 v2 i b ps work ok1 j r inv h
  unfold certcheck_mach.path_check.src_switch_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
        certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) =>
      st.2.2.2.2.2.2.1 = true → st.2.2.2.1 = false → (absArena ⟨st.1, st.2.1, st.2.2.1, false⟩).length < NONE →
        st.1.val <+: Eend.nodes.val →
        absArena A0 <+: absArena ⟨st.1, st.2.1, st.2.2.1, false⟩ ∧ Ok f V ⟨st.1, st.2.1, st.2.2.1, false⟩ st.2.2.2.2.1 ∧
        (∃ n dv, st.2.2.2.2.1 = {ps0 with next_dec := n, decided := dv}) ∧ st.2.2.2.2.2.2.2.val ≤ last.val ∧
        (∀ vval, denote (absArena A0) V vsym.val = some vval → ∀ j' (hj : j' < st.2.2.2.2.2.2.2.val) (hc : j' < cases.val.length),
          swMatch ta vval (cases.val[j']'hc).key = decide (j' = a.val)) ∧
        ∀ vval, denote (absArena A0) V vsym.val = some vval → (ta = true → ∃ fs, vval = .tuple fs) →
          BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨st.1, st.2.1, st.2.2.1, false⟩) st.2.2.2.2.1)
    (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
        certcheck_mach.path_check.P × Std.U64 × Bool) =>
      r.2.2.2.2.2.2 = true → r.2.2.2.1 = false →
        (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩).length < NONE → r.1.val <+: Eend.nodes.val →
        absArena A0 <+: absArena ⟨r.1, r.2.1, r.2.2.1, false⟩ ∧ Ok f V ⟨r.1, r.2.1, r.2.2.1, false⟩ r.2.2.2.2.1 ∧
        (∃ n dv, r.2.2.2.2.1 = {ps0 with next_dec := n, decided := dv}) ∧
        (∀ vval, denote (absArena A0) V vsym.val = some vval → ∀ j' (hj : j' < last.val) (hc : j' < cases.val.length),
          swMatch ta vval (cases.val[j']'hc).key = decide (j' = a.val)) ∧
        ∀ vval, denote (absArena A0) V vsym.val = some vval → (ta = true → ∃ fs, vval = .tuple fs) →
          BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ⟨r.1, r.2.1, r.2.2.1, false⟩) r.2.2.2.2.1)
    ?_ ?_ _ _ inv h
  · rintro ⟨w1, w2, wi, wb, wps, ww, wok, wj⟩ ⟨n1, t1, ni, nb, nps, nw, nok, nj⟩ inv1 step nok1 nb1 nbd nE
    simp only at inv1 nok1 nb1 nbd nE ⊢
    subst nok1 nb1
    cases wok
    · unfold certcheck_mach.path_check.src_switch_loop.body at step
      have := Result.ok_injective step; simp at this
    obtain ⟨wbf, pre⟩ := switch_body_nov step nbd jframe
    subst wbf
    have cE : w1.val <+: Eend.nodes.val := (ext_prefix pre).trans nE
    obtain ⟨p0, ok0, ⟨n0, dv0, e0⟩, jl, facts, dts⟩ := inv1 rfl rfl (Nat.lt_of_le_of_lt pre.length_le nbd) cE
    have bd0 : (absArena A0).length < NONE :=
      Nat.lt_of_le_of_lt p0.length_le (Nat.lt_of_le_of_lt pre.length_le nbd)
    have vlt := vlt bd0
    have vlane := vlane bd0
    obtain ⟨hj1, hjl, pre', okn, ⟨n1, dv1, e1⟩, dec⟩ := switch_step step nbd (Nat.lt_of_lt_of_le vlt p0.length_le)
      (by rw [laneOf_prefix p0 vlt]; exact vlane) envT jframe justOk just
      (fun vval hv tp => dts vval (by rw [← denote_prefix V p0 _ vlt]; exact hv) tp)
      (KidsIn.ofPrefix nE kE) (ArenaWF.ofPrefix nE wE) ok0
    refine ⟨p0.trans pre', okn, ⟨n1, dv1, by rw [e1, e0]⟩, ?_, fun vval hv j' hj hc => ?_, fun vval hv tp => ?_⟩
    · have : wj.val < last.val := by simpa using hjl
      omega
    · by_cases hlt : j' < wj.val
      · exact facts vval hv j' hlt hc
      · have e : j' = wj.val := by omega
        subst e
        obtain ⟨hjc, hd, -⟩ := dec vval (by rw [denote_prefix V p0 _ vlt]; exact hv) (tup bd0 ((ext_prefix p0).trans cE) vval hv)
        rw [hd]
        simp only [decide_eq_decide]
        constructor
        · rintro rfl; rfl
        · intro e; exact UScalar.eq_of_val_eq e
    · obtain ⟨-, -, d⟩ := dec vval (by rw [denote_prefix V p0 _ vlt]; exact hv) tp
      exact d
  · rintro ⟨w1, w2, wi, wb, wps, ww, wok, wj⟩ ⟨r1, r2, ri, rb, rps, rw', rok⟩ inv1 step rok1 rb1 rbd rE
    simp only at inv1 rok1 rb1 rbd rE ⊢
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
      obtain ⟨p0, ok0, l0, jl, facts, dts⟩ := inv1 rfl rb1 rbd rE
      have : wj.val = last.val := by
        have : ¬ wj.val < last.val := fun h => hjl (by simpa using h)
        omega
      exact ⟨p0, ok0, l0, fun vval hv j' hj hc => facts vval hv j' (by omega) hc, dts⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `switch_is_tuple` accepting: nothing for an exact switch; for a tuple-arity switch the
`TypeTest(Tuple)` node of the value, one decision, justified true. -/
theorem switch_is_tuple_ok {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ta : Bool} {v : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.switch_is_tuple ar ps px ta v w = ok (true, ar', ps', w')) :
    (ta = false ∧ ar' = ar ∧ ps' = ps ∧ w' = w) ∨
    (ta = true ∧ ∃ (i : Std.U16) (cond : Std.U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (d : BeamcCore.CertCheck.certfmt.Decision) (ps1 : certcheck_mach.path_check.P) (v1 : alloc.vec.Vec (Std.U32 × Bool)),
      ssa_sym.ssa.OP_TYPE_TEST + 12#u16 = ok i ∧
      ssa_sym.sym.Arena.intern ar (BeamcCore.Opt.ssa_sym.sym.Node.Op i v ssa_sym.sym.NONE) = ok (cond, ar1) ∧
      certcheck_mach.path_check.next_dec ps px = ok (some d, ps1) ∧
      certcheck_mach.path_check.justifies ar1 ps1 px d cond true w = ok (true, ar', w') ∧
      alloc.vec.Vec.push ps1.decided (cond, true) = ok v1 ∧
      ps' = { ps1 with decided := v1 }) := by
  unfold certcheck_mach.path_check.switch_is_tuple at h
  cases ta
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact .inl ⟨rfl, e.2.1.symm, e.2.2.1.symm, e.2.2.2.symm⟩
  · simp only [↓reduceIte] at h
    refine .inr ⟨rfl, ?_⟩
    bindv h as i with hi
    bindv h as ⟨cond, ar1⟩ with hc
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · have e := Result.ok_injective h; simp at e
    try simp only at h
    bindv h as ⟨b, ar2, w1⟩ with hj
    try dsimp only at h
    cases b
    · try simp only [Bool.false_eq_true, ↓reduceIte] at h
      have e := Result.ok_injective h; simp at e
    · try simp only [↓reduceIte] at h
      bindv h as v1 with hv1
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl, rfl⟩ := e
      exact ⟨i, cond, ar1, d, ps1, v1, hi, hc, hnd, hj, hv1, rfl⟩

deriving instance DecidableEq for BeamcCore.Opt.ssa.SwitchKind

theorem skeq (k : BeamcCore.Opt.ssa.SwitchKind) :
    ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq k BeamcCore.Opt.ssa.SwitchKind.TupleArity =
      ok (decide (k = .TupleArity)) := by
  cases k <;> simp [ssa.SwitchKind.Insts.CoreCmpPartialEqSwitchKind.eq, read_discriminant,
    BeamcCore.Opt.ssa.SwitchKind.read_discriminant]

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`src_switch` taking an edge**: a switch on a `Term` value (`ta`: tuple-arity), the selector's
symbol, the value decided a tuple for a tuple-arity switch, the loop over cases `< last` accepted,
and the edge's arguments symbolised. -/
theorem src_switch_edge {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {val : BeamcCore.Opt.ssa.ValId} {kind : BeamcCore.Opt.ssa.SwitchKind}
    {cases : Slice BeamcCore.Opt.ssa.SwitchCase} {dflt : BeamcCore.Opt.ssa.BlockId}
    {dargs : Slice BeamcCore.Opt.ssa.ValId} {arm : Std.U32} {w w' : Std.U64}
    {tb : BeamcCore.Opt.ssa.BlockId} {ea : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_switch ar f px ps val kind cases dflt dargs arm w =
      ok (.Edge tb ea, ar', ps', w')) :
    hasType f val .Term = true ∧
    ∃ (a : Std.Usize) (vsym : Std.U32) (arv arT : BeamcCore.Opt.ssa_sym.sym.Arena) (psT : certcheck_mach.path_check.P)
      (wT : Std.U64) (last : Std.Usize),
      ∃ v1 v2 i ps1 w1, ∃ (targs : Slice BeamcCore.Opt.ssa.ValId),
      a.val = arm.val ∧ a.val ≤ cases.val.length ∧
      certcheck_mach.path_check.src_val ar f ps val = ok (vsym, arv) ∧ arv.overflow = false ∧
      vsym ≠ ssa_sym.sym.NONE ∧
      certcheck_mach.path_check.switch_is_tuple arv ps px (decide (kind = .TupleArity)) vsym w = ok (true, arT, psT, wT) ∧
      arT.overflow = false ∧
      last.val = (if a.val < cases.val.length then a.val + 1 else cases.val.length) ∧
      certcheck_mach.path_check.src_switch_loop arT.nodes arT.table arT.fresh arT.overflow px psT cases wT
        (decide (kind = .TupleArity)) a vsym true last 0#usize = ok (v1, v2, i, false, ps1, w1, true) ∧
      ((∃ hlt : a.val < cases.val.length, tb = (cases.val[a.val]'hlt).target ∧
          targs = alloc.vec.Vec.deref (cases.val[a.val]'hlt).args) ∨
        (cases.val.length ≤ a.val ∧ tb = dflt ∧ targs = dargs)) ∧
      certcheck_mach.path_check.syms ⟨v1, v2, i, false⟩ f ps1 targs = ok (ea, ar') ∧
      ar'.overflow = false ∧ certcheck_mach.path_check.has_none ea.deref = ok false ∧ ps' = ps1 := by
  unfold certcheck_mach.path_check.src_switch at h
  rw [skeq] at h
  simp only [Std.bind_ok] at h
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
  refine ⟨hty, ?_⟩
  bindv h as a with ha
  have av := cast_usize_val ha
  bad_ifp a > Slice.len cases as c2 in h
  bindv h as ⟨vsym, arv⟩ with hsv
  bad_if arv.overflow as c3 in h
  bad_ifp vsym = ssa_sym.sym.NONE as c4 in h
  bindv h as ⟨tt, arT, psT, wT⟩ with htup
  bad_if arT.overflow as c4b in h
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
  have alen : a.val ≤ cases.val.length := by
    have : ¬ (Slice.len cases < a) := c2
    simp [Slice.len] at this; omega
  subst c5; subst c6
  -- the loop ran with `ok = tt`; it accepted, so `tt` was true
  have htt : tt = true := by
    cases tt
    · exfalso
      unfold certcheck_mach.path_check.src_switch_loop at hlp
      have := BeamcProofs.Opt.Escape.loop_success _
        (fun (st : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
            certcheck_mach.path_check.P × Std.U64 × Bool × Std.Usize) => st.2.2.2.2.2.2.1 = false)
        (fun (r : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node × alloc.vec.Vec Std.U32 × Std.U32 × Bool ×
            certcheck_mach.path_check.P × Std.U64 × Bool) => r.2.2.2.2.2.2 = false)
        (by
          rintro ⟨_, _, _, _, _, _, o, _⟩ x' h1 step
          simp only at h1; subst h1
          unfold certcheck_mach.path_check.src_switch_loop.body at step
          have := Result.ok_injective step; simp at this)
        (by
          rintro ⟨_, _, _, _, _, _, o, _⟩ y h1 step
          simp only at h1; subst h1
          unfold certcheck_mach.path_check.src_switch_loop.body at step
          have := Result.ok_injective step
          simp only [Bool.false_eq_true, ↓reduceIte, ControlFlow.done.injEq] at this
          rw [← this])
        _ _ rfl hlp
      simp at this
    · rfl
  subst htt
  refine ⟨a, vsym, arv, arT, psT, wT, last, v1, v2, i1, ps1, w1, targs, av, alen, hsv, c3, c4, htup, c4b, ?_, ?_, ?_, hea, c7, c8 ▸ hb3, rfl⟩
  · by_cases hlt : a < Slice.len cases
    · rw [if_pos hlt] at hl
      have := UScalar.add_equiv a 1#usize; rw [hl] at this; simp at this
      have : a.val < cases.val.length := by simpa [Slice.len] using hlt
      rw [if_pos this]; omega
    · rw [if_neg hlt] at hl
      cases Result.ok_injective hl
      have : ¬ a.val < cases.val.length := by simpa [Slice.len] using hlt
      rw [if_neg this]; simp [Slice.len]
  · simpa [c4b] using hlp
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

/-- **A select picks case `a`**, or the fallback when `a` is past the cases, when key `j ≤ a`
matches the value exactly at `j = a`. -/
theorem select_sel {α : Type} (k : BeamcProofs.Spec.FullSsa.SelectKind) (v : BeamcProofs.Spec.FullVal) (fb : α)
    (l : List (BeamcProofs.Spec.FullVal × α)) (a : Nat)
    (hm : ∀ j (hj : j < l.length), j ≤ a → k.matches v (l[j]'hj).1 = decide (j = a)) :
    BeamcProofs.Spec.FullSsa.selectDestination k v l fb =
      if h : a < l.length then (l[a]'h).2 else fb := by
  unfold BeamcProofs.Spec.FullSsa.selectDestination
  exact find_first_sel _ fb l a (fun j hj hja => hm j hj hja)

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- `TypeTest(Tuple)` true says the value is a tuple. -/
theorem tuple_of_test {names : List String} {v : BeamcProofs.Spec.FullVal}
    (h : evalOpX names 112 v none = some (.bool true)) : ∃ fs, v = .tuple fs := by
  have e : evalOpX names 112 v none = (typeTestVal 12 v).map .bool := by cases v <;> rfl
  rw [e] at h
  cases v <;> simp [typeTestVal] at h
  exact ⟨_, rfl⟩

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
theorem evalOpX_112_isSome (names : List String) (v : BeamcProofs.Spec.FullVal) :
    (evalOpX names 112 v none).isSome := by
  cases v <;> rfl

open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext in
/-- **`Ok` across a switch terminator taking an edge** (forward: `Ok ar ps` before, `Ok ar' ps` after),
with the decisions: key `j' ≤ a` matches the selector's value exactly at `j' = a` (`swMatch`, the
tuple-arity switch's value decided a tuple first). -/
theorem ok_src_switch {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env}
    {px : BeamcCore.CertCheck.certfmt.PathExt} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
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
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' → ArenaWF ar' → Ok f V ar ps → Ok f V ar' ps)
    (just : JustifiesFails V (Ok f V))
    -- `JUSTIFIESFAILS-DECIDED`: the decided entries are true before the switch
    (dtrue : (absArena ar).length < NONE → BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ar) ps)
    (kOut : KidsIn ar') (wOut : ArenaWF ar')
    (okIn : (absArena ar).length < NONE → Ok f V ar ps) :
    Ok f V ar' ps ∧ (absArena ar').WF ∧ absArena ar <+: absArena ar' ∧ (∃ n dv, ps' = {ps with next_dec := n, decided := dv}) ∧
      ∃ (a : Std.Usize) (vsym : Std.U32) (arv : BeamcCore.Opt.ssa_sym.sym.Arena),
        a.val = arm.val ∧ a.val ≤ cases.val.length ∧
        certcheck_mach.path_check.src_val ar f ps val = ok (vsym, arv) ∧ arv.overflow = false ∧
        vsym ≠ ssa_sym.sym.NONE ∧ absArena arv <+: absArena ar' ∧
        (∀ vval, denote (absArena arv) V vsym.val = some vval →
          ∀ j' (hj : j' ≤ a.val) (hc : j' < cases.val.length),
            swMatch (decide (kind = .TupleArity)) vval (cases.val[j']'hc).key = decide (j' = a.val)) ∧
        -- the decided entries after the switch are true once the scrutinee has a value
        (∀ vval, denote (absArena arv) V vsym.val = some vval →
          BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena ar') ps') ∧
        ∃ (targs : Slice BeamcCore.Opt.ssa.ValId) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena),
          ((∃ hlt : a.val < cases.val.length, tb = (cases.val[a.val]'hlt).target ∧
              targs = alloc.vec.Vec.deref (cases.val[a.val]'hlt).args) ∨
            (cases.val.length ≤ a.val ∧ tb = dflt ∧ targs = dargs)) ∧
          (absArena ar1).WF ∧ absArena arv <+: absArena ar1 ∧ ar1.overflow = false ∧
          certcheck_mach.path_check.syms ar1 f ps' targs = ok (ea, ar') := by
  obtain ⟨hty, a, vsym, arv, arT, psT, wT, last, v1, v2, i1, ps1, w1, targs, av, alen, hsv, novv, vne,
    htup, novT, hlast, hlp, htg, hea, -, -, rfl⟩ := src_switch_edge h
  set ta := decide (kind = .TupleArity) with hta
  -- `syms`: the loop's arena grows to `ar'`
  have gS : SGrow f ⟨v1, v2, i1, false⟩ ar' := by
    unfold certcheck_mach.path_check.syms at hea
    exact syms_loop_grow _ _ _ _ _ _ (SGrow.refl _ _) hea
  obtain ⟨pS, nsS, wS⟩ := gS nov (by omega)
  have bL : (absArena ⟨v1, v2, i1, false⟩).length < NONE := by have := pS.length_le; omega
  -- `src_val`: `ar` grows to `arv`
  have gV := src_val_grow hsv
  have bdA : (absArena arv).length < NONE → (absArena ar).length < NONE := fun bd =>
    Nat.lt_of_le_of_lt (gV novv bd).1.length_le bd
  have dchk : ∀ ins (d : BeamcCore.Opt.ssa.ValId) n, baseRecipe f ins [] = .pure d (.leaf n) →
      DstChecked f ins :=
    fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr []))
  have vne' : vsym.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, none_val]))
  have hty' := hasType_code hty
  have okv : (absArena arv).length < NONE → Ok f V arv ps := by
    intro bd
    obtain ⟨p0, ns0, w0⟩ := gV novv bd
    have okA := okIn (bdA bd)
    have wf : (absArena ar).WF := okA.2.1.1
    exact Ok.grow (SrcGrowW.of_abs p0 ns0) (w0 wf).1 (by simp [absArena] at bd; omega) okA (w0 wf).2 envT
  have vsl : (absArena arv).length < NONE → vsym.val < (absArena arv).length ∧
      (laneOf f (absArena arv) vsym.val).map valTypeCode = some (valTypeCode .Term) := fun bd => by
    have := src_val_lane hsv novv bd (fun v j hv hn => (lanes (bdA bd) v j hv hn).1)
      (fun v j hv hn => (lanes (bdA bd) v j hv hn).2) dchk vne'
    exact ⟨this.1, by rw [this.2]; exact hty'⟩
  -- `switch_is_tuple`: `arv` grows to `arT`; `Ok` kept; the value is a tuple if `ta`
  have hT := switch_is_tuple_ok htup
  have tupP : (absArena arT).length < NONE → absArena arv <+: absArena arT := by
    intro bT
    rcases hT with ⟨hf, ear, eps, -⟩ | ⟨ht, i, cond, ar1, d, ps1, v1, hi, hc, hnd, hjust, hv1, hpsT⟩
    · rw [ear]
    · obtain ⟨pre1T, -, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hjust novT bT
      have bd1 : (absArena ar1).length < NONE := by have := pre1T.length_le; omega
      obtain ⟨-, r⟩ := intern_full hc nov1 bd1
      exact r.pre.trans pre1T
  have tupT : (absArena arT).length < NONE → arT.nodes.val <+: ar'.nodes.val →
      absArena arv <+: absArena arT ∧ Ok f V arT psT ∧ (∃ n dv, psT = {ps with next_dec := n, decided := dv}) ∧
      (∀ vval, denote (absArena arT) V vsym.val = some vval → ta = true → ∃ fs, vval = .tuple fs) ∧
      ∀ vval, denote (absArena arT) V vsym.val = some vval →
        BeamcProofs.SsaSym.Ext.DecidedTrue V (absArena arT) psT := by
    intro bT hTE
    rcases hT with ⟨hf, ear, eps, -⟩ | ⟨ht, i, cond, ar1, d, ps1, v1, hi, hc, hnd, hjust, hv1, hpsT⟩
    · rw [ear] at bT ⊢; rw [eps]
      refine ⟨List.prefix_refl _, okv bT, ⟨ps.next_dec, ps.decided, rfl⟩, fun _ _ e => ?_,
        fun _ _ => (dtrue (bdA bT)).mono (gV novv bT).1⟩
      rw [hf] at e; cases e
    · obtain ⟨pre1T, -, nov1⟩ := jframe _ _ _ _ _ _ _ _ _ hjust novT bT
      have bd1 : (absArena ar1).length < NONE := by have := pre1T.length_le; omega
      obtain ⟨-, r⟩ := intern_full hc nov1 bd1
      have bdv : (absArena arv).length < NONE := by have := r.pre.length_le; omega
      obtain ⟨vlt, vlane⟩ := vsl bdv
      have okA := okv bdv
      have iv : i.val = 112 := by
        have := UScalar.add_equiv ssa_sym.ssa.OP_TYPE_TEST 12#u16
        rw [hi] at this
        simp [ssa_sym.ssa.OP_TYPE_TEST] at this
        omega
      have hn : absNode (BeamcCore.Opt.ssa_sym.sym.Node.Op i vsym ssa_sym.sym.NONE) = .op 112 vsym.val NONE := by
        rw [absNode]; simp only [iv]; rw [if_neg (by omega)]; simp [none_val]
      have wfv : (absArena arv).WF := okA.2.1.1
      obtain ⟨ok1, -⟩ := Ok.intern hc nov1 bd1 (by rw [hn]; trivial) (by rw [hn]; exact ⟨vlt, .inl rfl⟩)
        (fun t => by
          refine r.typed_op (o := 112) (a := vsym.val) (b := NONE) (by rw [hn]; exact .inl rfl) ?_ vlt
            (.inl rfl) t wfv (by omega)
          refine ⟨[some .Term], .Bool, opSig_tt (c := 12) (by omega), ?_, rfl⟩
          simp only [LaneFits]; exact vlane) envT okA
      obtain ⟨nn, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
      have okT := justOk _ _ _ _ _ _ _ _ _ hjust novT (KidsIn.ofPrefix hTE kOut) (ArenaWF.ofPrefix hTE wOut)
        (Ok.lits rfl rfl rfl ok1)
      have pAT : absArena ar <+: absArena arT := ((gV novv bdv).1.trans r.pre).trans pre1T
      have dtA := dtrue (bdA bdv)
      obtain ⟨-, -, -, dn0⟩ := just _ _ _ _ _ _ _ _ _ hjust novT bT
      have hcond : (absArena ar1)[cond.val]? = some (.op 112 vsym.val NONE) := by rw [← hn]; exact r.get
      have clt : cond.val < (absArena ar1).length := (List.getElem?_eq_some_iff.mp hcond).1
      have al : vsym.val < cond.val := (ok1.2.1.1 cond.val 112 vsym.val NONE (.inl hcond)).1
      -- the decision says `is_tuple(v)` holds once `v` has a value
      have truth : ∀ vval, denote (absArena arT) V vsym.val = some vval →
          denote (absArena ar1) V cond.val = some (.bool true) ∧
          ∃ fs, vval = .tuple fs := by
        intro vval dv
        have dv1 : denote (absArena ar1) V vsym.val = some vval := by
          rw [← denote_prefix V pre1T _ (Nat.lt_of_lt_of_le vlt r.pre.length_le)]; exact dv
        have dc := denote_op1 hcond al dv1
        have dn := dn0 okT ((dtA.mono pAT).of_decided rfl)
          (.inr (by rw [denote_prefix V pre1T _ clt, dc]; exact evalOpX_112_isSome _ _))
        rw [denote_prefix V pre1T _ clt, dc, denoteFails_prefix V pre1T clt, denoteFails_op hcond] at dn
        rcases dn with dn | dn
        · cases dn
        · exact ⟨by rw [dc]; exact dn, tuple_of_test dn⟩
      refine ⟨r.pre.trans pre1T, by rw [hpsT]; exact Ok.lits rfl rfl rfl okT, ⟨nn, v1, hpsT⟩,
        fun vval dv _ => (truth vval dv).2, fun vval dv => ?_⟩
      -- `JUSTIFIESFAILS-DECIDED`: old entries carried, the new `(cond, true)` true (`truth`)
      intro p hp hnw
      rw [hpsT] at hp
      change p ∈ v1.val at hp
      rw [BeamcProofs.Ssa.push_ok _ _ _ hv1] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact (dtA.mono pAT) p hp hnw
      simp only [List.mem_singleton] at hp
      subst hp
      exact .inr (by rw [denote_prefix V pre1T _ clt]; exact (truth vval dv).1)
  -- the loop, from `arT`
  obtain ⟨pL, okL, ⟨n, dvn, en⟩, facts, dts⟩ := switch_loop (f := f) (V := V) (px := px) (cases := cases) (ta := ta) (a := a)
    (vsym := vsym) (last := last) arT psT
    (fun bd => Nat.lt_of_lt_of_le (vsl (by have := (tupP bd).length_le; omega)).1 (tupP bd).length_le)
    (fun bd => by
      have pv := tupP bd
      have := vsl (by have := pv.length_le; omega)
      rw [laneOf_prefix pv this.1]; exact this.2)
    ⟨v1, v2, i1, false⟩ (KidsIn.ofPrefix (ext_prefix pS) kOut) (ArenaWF.ofPrefix (ext_prefix pS) wOut)
    (fun bd hE => (tupT bd (hE.trans (ext_prefix pS))).2.2.2.1)
    envT jframe justOk just _ _ _ _ _ _ _ 0#usize _
    (fun _ _ bd hE => by
      have e : (⟨arT.nodes, arT.table, arT.fresh, false⟩ : BeamcCore.Opt.ssa_sym.sym.Arena) = arT := by
        rw [← novT]
      rw [e] at bd ⊢
      exact ⟨List.prefix_refl _, (tupT bd (hE.trans (ext_prefix pS))).2.1, ⟨psT.next_dec, psT.decided, rfl⟩, by simp, fun vval hv j' hj => by simp at hj,
        fun vval hv _ => (tupT bd (hE.trans (ext_prefix pS))).2.2.2.2 vval hv⟩)
    (by rw [novT] at hlp; exact hlp) rfl rfl bL (List.prefix_refl _)
  dsimp only at pL okL en facts dts
  have bT : (absArena arT).length < NONE := by have := pL.length_le; omega
  obtain ⟨pVT, okT, ⟨n0, dv0, e0⟩, tupf, -⟩ := tupT bT (ext_prefix (pL.trans pS))
  have okL' : Ok f V ⟨v1, v2, i1, false⟩ ps := Ok.lits (by rw [en, e0]) (by rw [en, e0]) (by rw [en, e0]) okL
  have wL : (absArena ⟨v1, v2, i1, false⟩).WF := okL.2.1.1
  have okE : Ok f V ar' ps := Ok.grow (SrcGrowW.of_abs pS nsS) (wS wL).1
    (by have := bound; simp [absArena] at this; omega) okL' (wS wL).2 envT
  have bV : (absArena arv).length < NONE := by have := (pVT.trans pL).length_le; omega
  refine ⟨okE, (wS wL).1, (gV novv bV).1.trans ((pVT.trans pL).trans pS), ⟨n, dvn, by rw [en, e0]⟩, a, vsym, arv, av, alen,
    hsv, novv, vne, (pVT.trans pL).trans pS, ?_, ?_, targs, _, htg, wL, pVT.trans pL, rfl, hea⟩
  · intro vval hv j' hj hc
    have vlt := (vsl bV).1
    exact facts vval (by rw [denote_prefix V pVT _ vlt]; exact hv) j' (by rw [hlast]; split <;> omega) hc
  · intro vval hv
    have vlt := (vsl bV).1
    have hvT : denote (absArena arT) V vsym.val = some vval := by rw [denote_prefix V pVT _ vlt]; exact hv
    exact (dts vval hvT (fun e => tupf vval hvT e)).mono pS

end BeamcProofs.RouteB.Cut.Word
