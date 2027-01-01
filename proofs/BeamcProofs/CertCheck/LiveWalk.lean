import BeamcProofs.CertCheck.LiveRebuild
import BeamcProofs.CertCheck.SubstState
import BeamcProofs.CertCheck.SegStep
import BeamcProofs.CertCheck.NameField

/-!
# `LiveCover` along the walk's moves

`Cov L ar st`: every node the target state names (`Live.StateNode`, and the flags node) reaches only
`L` value nodes, in every later arena without overflow, small and well formed (so it survives the
arena growing without a bound on the nodes). A substitution keeps it and its result reaches only `L`
value nodes (`LiveRebuild.subst_goodL`): the checker never builds a value node, and what it rebuilds
it builds over what the state reaches.
-/

namespace BeamcProofs.CertCheck.LiveWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Coh (wArena_prefix)
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.Ssa (push_ok)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- A node the target state names, the flags node included. -/
def StateNodeF (st : MState) (x : Nat) : Prop :=
  StateNode st x ∨ (st.flags ≠ ssa_sym.sym.NONE ∧ x = st.flags.val)

/-- `x` reaches only `L` value nodes in every later arena without overflow, small, well formed. -/
def RL (L : Nat → Prop) (ar : Arena) (x : Nat) : Prop :=
  ∀ T : Arena, Grows ar T → T.overflow = false → T.nodes.val.length ≤ 4294967295 →
    BeamcProofs.SsaSym.W.Arena.WF (wArena T) → ReachL L (wArena T) x

/-- **The walk's cover**: every node the state names reaches only `L` value nodes. -/
def Cov (L : Nat → Prop) (ar : Arena) (st : MState) : Prop :=
  ∀ x, StateNodeF st x → RL L ar x

/-- Every literal's node reaches only `L` value nodes (`LitsLive`, robust to growth). -/
def LitsRL (L : Nat → Prop) (ar : Arena) (lits : certcheck_word.Lits) : Prop :=
  ∀ p ∈ lits.v.val, RL L ar p.1.val

theorem grows_trans {a b c : Arena} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h1.1.trans h2.1, fun e => h2.2 (h1.2 e)⟩

theorem RL.mono {L : Nat → Prop} {ar ar' : Arena} {x : Nat} (g : Grows ar ar') (h : RL L ar x) :
    RL L ar' x :=
  fun T g' no sm wf => h T (grows_trans g g') no sm wf

theorem RL.monoL {L L' : Nat → Prop} {ar : Arena} {x : Nat} (hL : ∀ i, L i → L' i) (h : RL L ar x) :
    RL L' ar x :=
  fun T g no sm wf y hy hv => hL y (h T g no sm wf y hy hv)

theorem Cov.monoL {L L' : Nat → Prop} {ar : Arena} {st : MState} (hL : ∀ i, L i → L' i)
    (h : Cov L ar st) : Cov L' ar st :=
  fun x hx => (h x hx).monoL hL

/-- A `Fresh` node reaches no value node. -/
theorem rl_fresh {L : Nat → Prop} {ar : Arena} {x : Nat} {k : U32}
    (hk : ar.nodes.val[x]? = some (.Fresh k)) : RL L ar x := by
  intro T g _ _ _
  exact reachL_leaf (BeamcProofs.CertCheck.SegStep.wArena_plain
    (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hk) (by simp [decodeLeaf]))
    (by simp [ofExtracted, isValueNode]) (by simp [ofExtracted, kidsW])

/-- A `Val` leaf in the live set reaches only itself. -/
theorem rl_val {L : Nat → Prop} {ar : Arena} {x : Nat} {k : U32}
    (hk : ar.nodes.val[x]? = some (.Val k)) (hL : L x) : RL L ar x := by
  intro T g _ _ _ y hy _
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, hc, -⟩
  · exact hL
  · obtain ⟨w', hw', -, k', hk', rfl⟩ := hc
    rw [BeamcProofs.CertCheck.SegStep.wArena_plain
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hk) (by simp [decodeLeaf])] at hw'
    cases hw'
    simp [ofExtracted, kidsW] at hk'

/-- The cover gives `StateL` in a later arena. -/
theorem cov_stateL {L : Nat → Prop} {ar T : Arena} {st : MState} (h : Cov L ar st) (g : Grows ar T)
    (no : T.overflow = false) (sm : T.nodes.val.length ≤ 4294967295)
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena T)) : StateL L T st :=
  ⟨fun r x ⟨e, he, _, hx⟩ => h x (.inl (.inl ⟨e, he, hx⟩)) T g no sm wf,
    fun hne => h _ (.inr ⟨hne, rfl⟩) T g no sm wf,
    fun e he => ⟨h _ (.inl (.inr (.inl ⟨e, he, .inl rfl⟩))) T g no sm wf,
      h _ (.inl (.inr (.inl ⟨e, he, .inr rfl⟩))) T g no sm wf⟩⟩

theorem ovf_of_grows {a b : Arena} (g : Grows a b) (no : b.overflow = false) : a.overflow = false := by
  cases e : a.overflow
  · rfl
  · have := g.2 e; rw [no] at this; cases this

/-- **A move with fresh bookkeeping keeps the cover**: its new registers and flags are `Fresh`. -/
theorem cov_sstep {L : Nat → Prop} {ar ar' : Arena} {st st' : MState}
    (ba : ar.overflow = false → Below (ar, st)) (ss : SStep (ar, st) (ar', st')) (h : Cov L ar st) :
    Cov L ar' st' := by
  intro x hx T g no sm wf
  have g0 : Grows ar' T := g
  have no' : ar'.overflow = false := ovf_of_grows g0 no
  obtain ⟨-, af⟩ := ss.2 (ba (ovf_of_grows ss.1.1 no')) no'
  have gT : Grows ar T := grows_trans ss.1.1 g0
  have old : StateNodeF st x → ReachL L (wArena T) x := fun hx => h x hx T gT no sm wf
  obtain ⟨-, -, -, hmem, -, rs⟩ := ss.1
  obtain ⟨-, -, e3, e4, -, -, -, e8, -⟩ := rs
  rcases hx with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
  · rcases af.1 e.1.val e.2.val ⟨e, he, rfl, rfl⟩ with ⟨e', he', -, hx'⟩ | ⟨-, k, hk⟩
    · exact old (.inl (.inl ⟨e', he', hx'⟩))
    · exact rl_fresh hk T g no sm wf
  · try simp only at hmem
    rw [hmem] at he
    exact old (.inl (.inr (.inl ⟨e, he, hx⟩)))
  · try simp only at e4
    rw [e4] at he
    exact old (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
  · try simp only at e8
    rw [e8] at he
    exact old (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
  · try simp only at e3
    rw [e3] at ht
    exact old (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
  · by_cases hf : st'.flags = st.flags
    · have := h _ (.inr ⟨by rw [← hf]; exact hne, rfl⟩) T gT no sm wf
      rw [hf]; exact this
    · obtain ⟨-, -, k, hk⟩ := af.2.2 hf
      exact rl_fresh hk T g no sm wf

/-- **A substitution keeps the cover, and its result reaches only `L` value nodes** (on a machine
tree). -/
theorem cov_subst (R : Reads) {L : Nat → Prop} {ar ar' : Arena} {st st' : MState} {n r : U32}
    (ba : ar.overflow = false → Below (ar, st)) (h : certcheck_mach.subst ar st n = ok (r, ar', st'))
    (c : Cov L ar st) :
    Cov L ar' st' ∧ (r ≠ ssa_sym.sym.NONE → ∀ T : Arena, Grows ar' T → T.overflow = false →
      T.nodes.val.length ≤ 4294967295 → BeamcProofs.SsaSym.W.Arena.WF (wArena T) →
      MachTree (wArena T) n.val → ReachL L (wArena T) r.val) := by
  have ss := (substS R h).1
  have c' := cov_sstep ba ss c
  refine ⟨c', fun hr T g no sm wf mt => ?_⟩
  have gl := ((BeamcProofs.CertCheck.LiveRebuild.subst_goodL L R h).2 hr).2
  exact gl T st' (BeamcProofs.CertCheck.Rebuild.step_of_grows g) no sm wf mt
    (cov_stateL c' g no sm wf)

theorem Cov.mono {L : Nat → Prop} {ar ar' : Arena} {st : MState} (g : Grows ar ar')
    (h : Cov L ar st) : Cov L ar' st :=
  fun x hx => (h x hx).mono g

/-- `NONE` names no node of a small arena. -/
theorem rl_none {L : Nat → Prop} {ar : Arena} : RL L ar ssa_sym.sym.NONE.val := by
  intro T _ _ sm _ y hy hv
  have hn : (wArena T)[ssa_sym.sym.NONE.val]? = none := by
    apply List.getElem?_eq_none
    simp only [wArena, List.length_map]
    rw [none_val]; exact sm
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w, hw, -⟩, -⟩
  · rw [hn] at hv; simp at hv
  · rw [hn] at hw; cases hw

theorem below_next {ar ar1 : Arena} {st st1 : MState} (ba : ar.overflow = false → Below (ar, st))
    (ss : SStep (ar, st) (ar1, st1)) : ar1.overflow = false → Below (ar1, st1) :=
  fun no => (ss.2 (ba (ovf_of_grows ss.1.1 no)) no).1

/-- The result of a substitution, as `RL` given the node's machine tree in every arena. -/
theorem rl_of_subst {L : Nat → Prop} {ar0 ar : Arena} {n r : U32}
    (h : r ≠ ssa_sym.sym.NONE → ∀ T : Arena, Grows ar T → T.overflow = false →
      T.nodes.val.length ≤ 4294967295 → BeamcProofs.SsaSym.W.Arena.WF (wArena T) →
      MachTree (wArena T) n.val → ReachL L (wArena T) r.val)
    (mt : MachTree (wArena ar0) n.val) (g0 : ar0.nodes.val <+: ar.nodes.val) : RL L ar r.val := by
  by_cases hr : r = ssa_sym.sym.NONE
  · rw [hr]; exact rl_none
  · exact fun T g no sm wf => h hr T g no sm wf (MachTree.mono (wArena_prefix (g0.trans g.1)) mt)

/-- **`subst_flags` keeps the cover**; its result reaches only `L` value nodes (on a machine
tree). -/
theorem cov_substFlags (R : Reads) {L : Nat → Prop} {ar ar' : Arena} {st st' : MState} {n v : U32}
    (ba : ar.overflow = false → Below (ar, st))
    (h : certcheck_mach.subst_flags ar st n = ok (v, ar', st')) (c : Cov L ar st)
    (mt : MachTree (wArena ar) n.val) : Cov L ar' st' ∧ RL L ar' v.val := by
  unfold certcheck_mach.subst_flags at h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn1' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn1
  -- the two rebuilt shapes
  have two : ∀ (a b : U32) (mk : U32 → U32 → BeamcCore.Opt.ssa_sym.sym.Node),
      (∀ x y, decodeLeaf (mk x y) = none ∧ isValueNode (ofExtracted (mk x y)) = false ∧
        kidsW (ofExtracted (mk x y)) = [x, y]) →
      (ofExtracted (mk a b) = ofExtracted (mk a b) → kidsW (ofExtracted (mk a b)) = [a, b]) →
      ar.nodes.val[n.val]? = some (mk a b) →
      (do
        let (x, ar1, st1) ← certcheck_mach.subst ar st a
        let (y, ar2, st2) ← certcheck_mach.subst ar1 st1 b
        if x = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else if y = ssa_sym.sym.NONE then ok (ssa_sym.sym.NONE, ar2, st2)
        else
          let (i, ar3) ← ssa_sym.sym.Arena.intern ar2 (mk x y)
          ok (i, ar3, st2)) = ok (v, ar', st') →
      Cov L ar' st' ∧ RL L ar' v.val := by
    intro a b mk hmk hkab hn h
    obtain ⟨⟨x, ar1, st1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨y, ar2, st2⟩, h2, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    have ss1 := (substS R h1).1
    have ss2 := (substS R h2).1
    obtain ⟨c1, r1⟩ := cov_subst R ba h1 c
    obtain ⟨c2, r2⟩ := cov_subst R (below_next ba ss1) h2 c1
    -- the operands are machine trees in every arena where `n` is
    have kmt : ∀ T : Arena, Grows ar T → MachTree (wArena T) a.val ∧ MachTree (wArena T) b.val := by
      intro T g
      obtain ⟨w, hw, -, -, -, hkmt⟩ := BeamcProofs.CertCheck.Rebuild.machTree_inv
        (MachTree.mono (wArena_prefix g.1) mt)
      rw [BeamcProofs.CertCheck.Rebuild.w_plain (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hn)
        (hmk a b).1] at hw
      cases hw
      exact ⟨hkmt a (by rw [(hmk a b).2.2]; simp), hkmt b (by rw [(hmk a b).2.2]; simp)⟩
    split at h
    · okc h; exact ⟨c2, rl_none⟩
    · change (if y = ssa_sym.sym.NONE then _ else _) = _ at h
      split at h
      · okc h; exact ⟨c2, rl_none⟩
      · rename_i hx hy
        obtain ⟨⟨i, ar3⟩, hint, h⟩ := (bind_eq_ok _ _ _).mp h
        okc h
        have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
        refine ⟨c2.mono g3, fun T g no sm wf => ?_⟩
        have hnode := (BeamcProofs.CertCheck.AddSound.intern_node hint g.1 (ovf_of_grows g no)).1
        have g1T : Grows ar1 T := grows_trans ss2.1.1 (grows_trans g3 g)
        have g2T : Grows ar2 T := grows_trans g3 g
        have g0T : Grows ar T := grows_trans ss1.1.1 g1T
        refine BeamcProofs.CertCheck.AddReach.rl_node L hnode (hmk x y).1 (hmk x y).2.1 ?_
        rw [(hmk x y).2.2]
        intro k hk
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · exact r1 hx T g1T no sm wf (kmt T g0T).1
        · exact r2 hy T g2T no sm wf (kmt T g0T).2
  cases n1 with
  | Add a b =>
    exact two a b (fun x y => .Add x y) (fun x y => ⟨by simp [decodeLeaf], by simp [ofExtracted, isValueNode],
      by simp [ofExtracted, kidsW]⟩) (fun _ => by simp [ofExtracted, kidsW]) hn1' h
  | Sub a b =>
    exact two a b (fun x y => .Sub x y) (fun x y => ⟨by simp [decodeLeaf], by simp [ofExtracted, isValueNode],
      by simp [ofExtracted, kidsW]⟩) (fun _ => by simp [ofExtracted, kidsW]) hn1' h
  | Mul a b =>
    exact two a b (fun x y => .Mul x y) (fun x y => ⟨by simp [decodeLeaf], by simp [ofExtracted, isValueNode],
      by simp [ofExtracted, kidsW]⟩) (fun _ => by simp [ofExtracted, kidsW]) hn1' h
  | _ =>
    try dsimp only at h
    obtain ⟨c', r'⟩ := cov_subst R ba h c
    exact ⟨c', rl_of_subst r' mt (substS R h).1.1.1.1⟩

/-- **`write_val`**: a clobber's `Fresh`, or a substitution's result (on a machine tree). -/
theorem cov_writeVal (R : Reads) {L : Nat → Prop} {ar ar' : Arena} {st st' : MState}
    {w : SegWrite} {v : U32} (ba : ar.overflow = false → Below (ar, st))
    (h : certcheck_mach.write_val ar st w = ok (v, ar', st')) (c : Cov L ar st) :
    Cov L ar' st' ∧
      ((w.val ≠ ssa_sym.sym.NONE → MachTree (wArena ar) w.val.val) → RL L ar' v.val) := by
  have wv := BeamcProofs.CertCheck.ApplyWrites.writeVal R h
  refine ⟨cov_sstep ba wv.1 c, fun mt => ?_⟩
  by_cases hn : w.val = ssa_sym.sym.NONE
  · obtain ⟨-, hf⟩ := wv.2.1 hn
    intro T g no sm wf
    obtain ⟨-, k, hk⟩ := hf (ovf_of_grows g no)
    exact rl_fresh hk T g no sm wf
  · unfold certcheck_mach.write_val at h
    rw [if_neg hn] at h
    obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact (cov_substFlags R ba h c (mt hn)).2
    · exact rl_of_subst (cov_subst R ba h c).2 (mt hn) (substS R h).1.1.1.1

/-- **`write_addr`**: a memory write's address is a substitution's result. -/
theorem cov_writeAddr (R : Reads) {L : Nat → Prop} {ar ar' : Arena} {st st' : MState}
    {w : SegWrite} {a : U32} (ba : ar.overflow = false → Below (ar, st))
    (h : certcheck_mach.write_addr ar st w = ok (a, ar', st')) (c : Cov L ar st)
    (mt : ∀ an wd, w.loc = .Mem an wd → MachTree (wArena ar) an.val) :
    Cov L ar' st' ∧ (∀ an wd, w.loc = .Mem an wd → RL L ar' a.val) := by
  refine ⟨cov_sstep ba (BeamcProofs.CertCheck.ApplyWrites.writeAddr R h).1 c, fun an wd hl => ?_⟩
  unfold certcheck_mach.write_addr at h
  rw [hl] at h
  exact rl_of_subst (cov_subst R ba h c).2 (mt an wd hl) (substS R h).1.1.1.1

/-- A `memList` entry: a memory write's address and value. -/
theorem mem_memList {ws : List SegWrite} {vs ads : List U32} {e : U32 × U8 × U32}
    (he : e ∈ BeamcProofs.CertCheck.ApplyWrites.memList ws vs ads) :
    ∃ k, ∃ (hw : k < ws.length) (hv : k < vs.length) (ha : k < ads.length), ∃ a wd,
      ws[k].loc = .Mem a wd ∧ e = (ads[k], wd, vs[k]) := by
  unfold BeamcProofs.CertCheck.ApplyWrites.memList at he
  obtain ⟨p, hp, hf⟩ := List.mem_filterMap.mp he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  simp only [List.length_zip] at hk
  have hw : k < ws.length := by omega
  have hv : k < vs.length := by omega
  have ha : k < ads.length := by omega
  refine ⟨k, hw, hv, ha, ?_⟩
  simp only [List.getElem_zip] at hf
  cases hl : ws[k].loc with
  | Mem a wd => simp [hl] at hf; exact ⟨a, wd, rfl, hf.symm⟩
  | Reg r => simp [hl] at hf
  | Flags => simp [hl] at hf

/-- Loop 0's invariant for the cover (a written value: where the write is a machine tree). -/
def CovInv0 (L : Nat → Prop) (a0 : Arena × MState) (ws : Slice SegWrite)
    (x : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool × Usize) : Prop :=
  SStep a0 (x.1, x.2.1) ∧ Cov L x.1 x.2.1 ∧ x.2.2.1.val.length = x.2.2.2.2.2.val ∧
    x.2.2.2.1.val.length = x.2.2.2.2.2.val ∧
    (∀ (k : Nat) (v : U32) (hw : k < ws.val.length), x.2.2.1.val[k]? = some v →
      (ws.val[k].val ≠ ssa_sym.sym.NONE → MachTree (wArena a0.1) ws.val[k].val.val) →
      RL L x.1 v.val) ∧
    (∀ (k : Nat) (a : U32) (w : SegWrite) (an : U32) (wd : U8), x.2.2.2.1.val[k]? = some a → ws.val[k]? = some w →
      w.loc = .Mem an wd → RL L x.1 a.val)

/-- Loop 0's result for the cover. -/
def CovPost0 (L : Nat → Prop) (a0 : Arena × MState) (ws : Slice SegWrite)
    (y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) : Prop :=
  SStep a0 (y.1, y.2.1) ∧ Cov L y.1 y.2.1 ∧
    (∀ (k : Nat) (v : U32) (hw : k < ws.val.length), y.2.2.1.val[k]? = some v →
      (ws.val[k].val ≠ ssa_sym.sym.NONE → MachTree (wArena a0.1) ws.val[k].val.val) →
      RL L y.1 v.val) ∧
    (∀ (k : Nat) (a : U32) (w : SegWrite) (an : U32) (wd : U8), y.2.2.2.1.val[k]? = some a → ws.val[k]? = some w →
      w.loc = .Mem an wd → RL L y.1 a.val)

theorem getElem?_snoc {α} {l : List α} {x y : α} {k : Nat} (h : (l ++ [x])[k]? = some y) :
    l[k]? = some y ∨ (k = l.length ∧ y = x) := by
  by_cases hk : k < l.length
  · left; rwa [List.getElem?_append_left hk] at h
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have : k - l.length = 0 := by
      cases e : k - l.length with
      | zero => rfl
      | succ j => rw [e] at h; simp at h
    rw [this] at h
    simp at h
    exact ⟨by omega, h.symm⟩

set_option maxHeartbeats 3000000 in
theorem cov_loop0 (R : Reads) {L : Nat → Prop} {ar : Arena} {st : MState} {ws : Slice SegWrite}
    (ba : ar.overflow = false → Below (ar, st)) (c : Cov L ar st)
    (mta : ∀ k (hk : k < ws.val.length) an wd, ws.val[k].loc = .Mem an wd →
      MachTree (wArena ar) an.val)
    {y : Arena × MState × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool}
    (h : certcheck_mach.apply_writes_loop0 ar st ws (alloc.vec.Vec.new U32)
      (alloc.vec.Vec.new U32) true 0#usize = ok y) : CovPost0 L (ar, st) ws y := by
  unfold certcheck_mach.apply_writes_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _ (CovInv0 L (ar, st) ws) (CovPost0 L (ar, st) ws)
    ?cont ?done _ _ ⟨sstep_refl _, c, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
      fun k v _ hv => by simp [alloc.vec.Vec.new] at hv,
      fun k a w an wd ha => by simp [alloc.vec.Vec.new] at ha⟩ h
  case done =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ y ⟨hs, hc, -, -, hk1, hk2⟩ hb
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨⟨_, _, _⟩, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
      · rw [if_neg hok] at hb; okc hb
        exact ⟨hs, hc, hk1, hk2⟩
    · rw [if_neg hlt] at hb; okc hb
      exact ⟨hs, hc, hk1, hk2⟩
  case cont =>
    rintro ⟨arC, stC, vals, addrs, ok1, i⟩ x' ⟨hs, hc, hlv, hla, hk1, hk2⟩ hb
    dsimp only at hs hc hlv hla hk1 hk2
    unfold certcheck_mach.apply_writes_loop0.body at hb
    change (if i < Slice.len ws then if ok1 = true then _ else _ else _) = _ at hb
    by_cases hlt : i < Slice.len ws
    · rw [if_pos hlt] at hb
      by_cases hok : ok1 = true
      · rw [if_pos hok] at hb
        obtain ⟨w, hw, hb1⟩ := (bind_eq_ok _ _ _).mp hb
        clear hb
        obtain ⟨hiw, hwe⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hw
        rw [hwe] at hb1
        obtain ⟨⟨v, ar1, st1⟩, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb1
        try dsimp only at hb
        obtain ⟨⟨a, ar2, st2⟩, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        have bC : arC.overflow = false → Below (arC, stC) := below_next ba hs
        have ss1 := (BeamcProofs.CertCheck.ApplyWrites.writeVal R hv).1
        have ss2 := (BeamcProofs.CertCheck.ApplyWrites.writeAddr R ha).1
        obtain ⟨c1, rv⟩ := cov_writeVal R bC hv hc
        obtain ⟨c2, ra⟩ := cov_writeAddr R (below_next bC ss1) ha c1
          (fun an wd hl => MachTree.mono (wArena_prefix (hs.1.1.1.trans ss1.1.1.1))
            (mta i.val hiw an wd hl))
        obtain ⟨⟨ar3, st3, ok2⟩, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        try dsimp only at hb
        obtain ⟨vals1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨addrs1, ha1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
        okc hb
        have hst : ar3 = ar2 ∧ st3 = st2 := by
          split at hok2
          · okc hok2; exact ⟨rfl, rfl⟩
          · split at hok2
            · okc hok2; exact ⟨rfl, rfl⟩
            · obtain ⟨_, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              obtain ⟨⟨m, b1⟩, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
              okc hok2
              split at hb1
              · okc hb1; exact ⟨rfl, rfl⟩
              · obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                split at hb1
                · okc hb1; exact ⟨rfl, rfl⟩
                · -- BITMAP-PROVENANCE: `stores_bitmap_base` may refuse; the state stays `st2`
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  obtain ⟨_, -, hb1⟩ := (bind_eq_ok _ _ _).mp hb1
                  okc hb1; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hst
        have hv1' := push_ok _ _ _ hv1
        have ha1' := push_ok _ _ _ ha1
        have hi2v := BeamcProofs.Ssa.add1_ok _ _ hi2
        have g1 : Grows arC ar1 := ss1.1.1
        have g2 : Grows ar1 ar3 := ss2.1.1
        refine ⟨sstep_trans _ _ _ hs (sstep_trans _ _ _ ss1 ss2), c2, ?_, ?_, ?_, ?_⟩
        · show vals1.val.length = i2.val
          rw [hv1', hi2v]; simp [hlv]
        · show addrs1.val.length = i2.val
          rw [ha1', hi2v]; simp [hla]
        · intro k v' hwk hk mt
          change vals1.val[k]? = some v' at hk
          rw [hv1'] at hk
          rcases getElem?_snoc hk with hk | ⟨hki, rfl⟩
          · exact ((hk1 k v' hwk hk mt).mono g1).mono g2
          · have hki' : k = i.val := by rw [hki, hlv]
            subst hki'
            exact (rv (fun hn => MachTree.mono (wArena_prefix hs.1.1.1) (mt hn))).mono g2
        · intro k a' w' an wd hk hwk hl
          change addrs1.val[k]? = some a' at hk
          rw [ha1'] at hk
          rcases getElem?_snoc hk with hk | ⟨hki, rfl⟩
          · exact ((hk2 k a' w' an wd hk hwk hl).mono g1).mono g2
          · rw [hki, hla, List.getElem?_eq_getElem hiw] at hwk
            have e := Option.some.inj hwk
            subst e
            exact ra an wd hl
      · rw [if_neg hok] at hb; okc hb
    · rw [if_neg hlt] at hb; okc hb

/-- **An accepted `apply_writes` keeps the cover**: the new registers, flags and memory writes are
the writes' values and addresses (substitutions' results or clobbers' `Fresh`). -/
theorem cov_applyWrites (R : Reads) {L : Nat → Prop} {ar ar' : Arena} {st st' : MState}
    {ws : Slice SegWrite} (ba : ar.overflow = false → Below (ar, st))
    (h : certcheck_mach.apply_writes ar st ws = ok (true, ar', st')) (c : Cov L ar st)
    (mtv : ∀ k (hk : k < ws.val.length), ws.val[k].val ≠ ssa_sym.sym.NONE →
      MachTree (wArena ar) ws.val[k].val.val ∨
        (∃ r, ws.val[k].loc = .Reg r) ∧ BeamcProofs.CertCheck.TermCmpSubst.TermCmpNode (wArena ar) ws.val[k].val.val)
    (mta : ∀ k (hk : k < ws.val.length) an wd, ws.val[k].loc = .Mem an wd →
      MachTree (wArena ar) an.val) :
    Cov L ar' st' := by
  unfold certcheck_mach.apply_writes at h
  obtain ⟨⟨ar1, st1, vals, addrs, ok1⟩, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st2, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  subst ok1 ar1 st2
  have cmpv := BeamcProofs.CertCheck.TermCmpSubst.cmp_loop0 (G := BeamcProofs.CertCheck.LiveStep.GoodL L)
    R (BeamcProofs.CertCheck.LiveStep.goodL_mono L) (BeamcProofs.CertCheck.LiveRebuild.rebuild_goodL L R) h0
  obtain ⟨s01, c1, rv, ra⟩ := cov_loop0 R ba c mta h0
  dsimp only at s01 c1 rv ra
  intro x hx T g no sm wf
  have no' : ar'.overflow = false := ovf_of_grows g no
  have no0 : ar.overflow = false := ovf_of_grows s01.1.1 no'
  obtain ⟨-, hpost⟩ := BeamcProofs.CertCheck.ApplyWrites.loop0_spec R (ba no0) h0
  dsimp only at hpost
  obtain ⟨hlv, hla, wok, -⟩ := hpost rfl
  have b1 : Below (ar', st1) := (s01.2 (ba no0) no').1
  obtain ⟨-, ⟨-, rs⟩, -, hmem, hreg, hfl⟩ :=
    BeamcProofs.CertCheck.ApplyWrites.loop1_spec b1.1 hlv hla h1
  obtain ⟨-, -, e3, e4, -, -, -, e8, -⟩ := rs
  have old : StateNodeF st1 x → ReachL L (wArena T) x := fun hx => c1 x hx T g no sm wf
  have val : ∀ k (hk : k < vals.val.length), ReachL L (wArena T) vals.val[k].val := by
    intro k hk
    have hw : k < ws.val.length := by omega
    by_cases hv : ws.val[k].val = ssa_sym.sym.NONE
    · exact rv k _ hw (List.getElem?_eq_getElem hk) (fun h => absurd hv h) T g no sm wf
    rcases mtv k hw hv with mt | ⟨⟨r, hr⟩, tc⟩
    · exact rv k _ hw (List.getElem?_eq_getElem hk) (fun _ => mt) T g no sm wf
    · -- a term comparison's path code reaches what its operands reach
      obtain ⟨c0, a, b, y, hn, hcc, hy, na, nb, ma, mb, -, -⟩ := tc
      have ha : k < addrs.val.length := by omega
      have hvn := (wok k hk ha hw).1
      have preW : wArena ar <+: wArena ar' := wArena_prefix s01.1.1.1
      obtain ⟨c', a', b', hnode, ga, gb, -⟩ :=
        (cmpv k vals.val[k] ws.val[k] (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hw) hv
          (by rw [hr]; simp) hvn).2 c0 a b y
          (BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hn) hcc hy na nb
      have preT : wArena ar <+: wArena T := preW.trans (wArena_prefix g.1)
      have sg := BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st1) g
      have sl := cov_stateL c1 g no sm wf
      obtain ⟨nv, ks⟩ := BeamcProofs.CertCheck.LiveRebuild.opaque_leaf c' a' b'
      exact BeamcProofs.CertCheck.AddReach.rl_built L
        (BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 (hnode no')) nv (fun j hj => by
          rcases ks j hj with rfl | rfl
          · exact ga.2 T st1 sg no sm wf (MachTree.mono preT ma) sl
          · exact gb.2 T st1 sg no sm wf (MachTree.mono preT mb) sl)
  rcases hx with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
  · rcases hreg e.1.val e.2.val ⟨e, he, rfl, rfl⟩ with ⟨k, hk, -, hx⟩ | ⟨-, ⟨e', he', -, hx'⟩⟩
    · rw [hx]; exact val k hk
    · exact old (.inl (.inl ⟨e', he', hx'⟩))
  · rw [hmem, List.take_length, List.take_of_length_le (le_of_eq hlv),
      List.take_of_length_le (le_of_eq hla)] at he
    rcases List.mem_append.mp he with he | he
    · exact old (.inl (.inr (.inl ⟨e, he, hx⟩)))
    · obtain ⟨k, hw, hv, ha, an, wd, hl, rfl⟩ := mem_memList he
      rcases hx with rfl | rfl
      · exact ra k _ _ an wd (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hw) hl T g no sm wf
      · exact val k hv
  · rw [e4] at he
    exact old (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
  · rw [e8] at he
    exact old (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
  · rw [e3] at ht
    exact old (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
  · rcases hfl with ⟨k, hk, -, hf⟩ | ⟨-, hf⟩
    · rw [hf]; exact val k hk
    · rw [hf] at hne ⊢
      exact c1 _ (.inr ⟨hne, rfl⟩) T g no sm wf


/-- A machine-side child of an extracted node with no leaf decoding. -/
theorem kid_plain {ar : Arena} {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node} {k : U32}
    (hn : ar.nodes.val[i]? = some n) (hd : decodeLeaf n = none)
    (nv : isValueNode (ofExtracted n) = false) (hk : k ∈ kidsW (ofExtracted n)) :
    Kid (wArena ar) i k.val :=
  ⟨_, BeamcProofs.CertCheck.Rebuild.w_plain hn hd, nv, k, hk, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **`branch_facts`' new tag facts, and its new term, name nodes the condition reaches.** -/
theorem branchFacts_tags {ar ar' : Arena} {st st' : MState} {c : U32} {taken : Bool}
    (h : certcheck_mach.branch_facts ar st c taken = ok (ar', st')) :
    ar' = ar ∧ st'.regs = st.regs ∧ st'.flags = st.flags ∧ st'.mem = st.mem ∧
      st'.epoch_regs = st.epoch_regs ∧
      (∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val) ∧
      ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val := by
  have fin : ∀ t z tm, (∀ e ∈ t.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val) →
      (∀ t ∈ tm.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val) →
      (ok (ar, { st with tags := t, sizes := z, terms := tm }) : Result (Arena × MState)) = ok (ar', st') →
      ar' = ar ∧ st'.regs = st.regs ∧ st'.flags = st.flags ∧ st'.mem = st.mem ∧
      st'.epoch_regs = st.epoch_regs ∧
      (∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val) ∧
      ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val := by
    intro t z tm ht hm e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, rfl, rfl, hm, ht⟩
  have triv : (ok (ar, st) : Result (Arena × MState)) = ok (ar', st') →
      ar' = ar ∧ st'.regs = st.regs ∧ st'.flags = st.flags ∧ st'.mem = st.mem ∧
      st'.epoch_regs = st.epoch_regs ∧
      (∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val) ∧
      ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val :=
    fun e => fin st.tags st.sizes st.terms (fun e he => .inl he) (fun t ht => .inl ht) e
  have trivCrb : ∀ crb, (ok (ar, { st with ctx_rem_bounds := crb }) : Result (Arena × MState)) = ok (ar', st') →
      ar' = ar ∧ st'.regs = st.regs ∧ st'.flags = st.flags ∧ st'.mem = st.mem ∧
      st'.epoch_regs = st.epoch_regs ∧
      (∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val) ∧
      ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val := by
    intro crb e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun t ht => .inl ht, fun e he => .inl he⟩
  have ugeLoad : ∀ {a e : U32} {size_off : I64} {k : U64},
      (do
        let (b, off) ← certcheck_mach.base_off ar a
        if e = st.epoch then
          if off = size_off then
            let s := alloc.vec.Vec.deref st.ctx_slots
            let b1 ← certcheck_mach.contains s b
            if b1 then
              let b2 ← certcheck_mach.mem_unmodified_base_off ar st b size_off 8#u8
              if b2 then
                let v ← alloc.vec.Vec.push st.ctx_rem_bounds (b, st.epoch, k)
                ok (ar, { st with ctx_rem_bounds := v })
              else ok (ar, st)
            else ok (ar, st)
          else ok (ar, st)
        else ok (ar, st)) = ok (ar', st') →
      ar' = ar ∧ st'.regs = st.regs ∧ st'.flags = st.flags ∧ st'.mem = st.mem ∧
      st'.epoch_regs = st.epoch_regs ∧
      (∀ t ∈ st'.terms.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val) ∧
      ∀ e ∈ st'.tags.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val := by
    intro a e size_off k hu
    obtain ⟨⟨b, off⟩, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
    split at hu
    · change (if off = size_off then _ else _) = ok (ar', st') at hu
      split at hu
      · obtain ⟨b1, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
        split at hu
        · obtain ⟨b2, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
          split at hu
          · obtain ⟨v, -, hu⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hu
            exact trivCrb v hu
          · exact triv hu
        · exact triv hu
      · exact triv hu
    · exact triv hu
  unfold certcheck_mach.branch_facts at h
  obtain ⟨n, hn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hn' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
  cases n
  case SetCC cc p q =>
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨eq, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨uge, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases eq
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases uge
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact triv h
      · simp only [↓reduceIte] at h
        obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases n1
        case Imm k =>
          dsimp only at h
          obtain ⟨flag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨size_off, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          split at h
          · obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            cases n2
            case Load a e => exact ugeLoad h
            all_goals exact triv h
          · exact triv h
        all_goals exact triv h
    simp only [↓reduceIte] at h
    obtain ⟨n1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases n1
    case Imm k =>
      cases uge
      case true =>
        simp only [↓reduceIte] at h
        obtain ⟨flag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨size_off, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨n2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases n2
          case Load a e => exact ugeLoad h
          all_goals exact triv h
        · exact triv h
      case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨n2, hn2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have hn2' := BeamcProofs.CertCheck.ArenaFacts.get_ok hn2
      cases n2
      case And x y =>
        dsimp only at h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨w, m⟩, hwm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have reach : Reaches (wArena ar) c.val w.val := by
          have k1 : Kid (wArena ar) c.val p.val :=
            kid_plain hn' (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
              (by simp [ofExtracted, kidsW])
          have hw : w = x ∨ w = y := by
            split at hwm
            · have e := Result.ok_injective hwm; simp only [Prod.mk.injEq] at e; exact .inl e.1.symm
            · have e := Result.ok_injective hwm; simp only [Prod.mk.injEq] at e; exact .inr e.1.symm
          have k2 : Kid (wArena ar) p.val w.val :=
            kid_plain hn2' (by simp [decodeLeaf]) (by simp [ofExtracted, isValueNode])
              (by rcases hw with rfl | rfl <;> simp [ofExtracted, kidsW])
          exact Relation.ReflTransGen.head k1 (Relation.ReflTransGen.single k2)
        have pushed : ∀ v, alloc.vec.Vec.push st.tags (w, k) = ok v →
            ∀ e ∈ v.val, e ∈ st.tags.val ∨ Reaches (wArena ar) c.val e.1.val := by
          intro v hv e he
          rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at he
          rcases List.mem_append.mp he with he | he
          · exact .inl he
          · rw [List.mem_singleton.mp he]; exact .inr reach
        have named : ∀ {tm : alloc.vec.Vec U32} {P : Prop}, (tm = st.terms ∨ tm.val = st.terms.val ++ [w] ∧ P) →
            ∀ t ∈ tm.val, t ∈ st.terms.val ∨ Reaches (wArena ar) c.val t.val := by
          rintro tm P (rfl | ⟨e, -⟩) t ht
          · exact .inl ht
          · rw [e] at ht
            rcases List.mem_append.mp ht with ht | ht
            · exact .inl ht
            · rw [List.mem_singleton.mp ht]; exact .inr reach
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact triv h
        simp only [↓reduceIte] at h
        by_cases hk1 : k = abi.TAG_PRIMARY_BOXED
        · rw [if_pos hk1] at h
          obtain ⟨st1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨tm, rfl, g⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact fin v st.sizes tm (pushed v hv) (named g) h
        rw [if_neg hk1] at h
        by_cases hk2 : k = abi.TAG_PRIMARY_LIST
        · rw [if_pos hk2] at h
          obtain ⟨st1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨tm, rfl, g⟩ := BeamcProofs.CertCheck.NameField.nameField_grown h1
          obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          exact fin v st.sizes tm (pushed v hv) (named g) h
        rw [if_neg hk2] at h
        exact triv h
      case Load a e =>
        dsimp only at h
        obtain ⟨⟨w, off⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if off = (-2)#i64 then _ else _) = ok (ar', st') at h
        rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
        · rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
          · obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
            · try dsimp only at h
              obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
              · obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                rcases ite_eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
                · exact triv h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                obtain ⟨v, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                exact fin st.tags v st.terms (fun e he => .inl he) (fun t ht => .inl ht) h
              · exact triv h
            · exact triv h
          · exact triv h
        · exact triv h
      all_goals exact triv h
    all_goals exact triv h
  all_goals exact triv h

/-- **A branch's facts keep the cover**: the new tag facts and the new term are nodes the condition's result
reaches. -/
theorem cov_branchFacts {L : Nat → Prop} {ar1 ar2 : Arena} {st1 st2 : MState} {c : U32}
    {taken : Bool} (hb : certcheck_mach.branch_facts ar1 st1 c taken = ok (ar2, st2))
    (c1 : Cov L ar1 st1) (rc' : RL L ar1 c.val) : Cov L ar2 st2 := by
  obtain ⟨rfl, er, ef, em, ee, et, htag⟩ := branchFacts_tags hb
  intro x hx T g no sm wf
  have old : StateNodeF st1 x → ReachL L (wArena T) x := fun hx => c1 x hx T g no sm wf
  rcases hx with ((⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, rfl⟩)
  · rw [er] at he; exact old (.inl (.inl ⟨e, he, rfl⟩))
  · rw [em] at he; exact old (.inl (.inr (.inl ⟨e, he, hx⟩)))
  · rcases htag e he with he | hr
    · exact old (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
    · have r := rc' T g no sm wf
      exact fun y hy hv => r y ((Reaches.of_prefix (wArena_prefix g.1) hr).trans hy) hv
  · rw [ee] at he; exact old (.inl (.inr (.inr (.inr (.inl ⟨e, he, rfl⟩)))))
  · rcases et t ht with ht | hr
    · exact old (.inl (.inr (.inr (.inr (.inr ⟨t, ht, rfl⟩)))))
    · have r := rc' T g no sm wf
      exact fun y hy hv => r y ((Reaches.of_prefix (wArena_prefix g.1) hr).trans hy) hv
  · rw [ef] at hne ⊢; exact c1 _ (.inr ⟨hne, rfl⟩) T g no sm wf

end BeamcProofs.CertCheck.LiveWalk
