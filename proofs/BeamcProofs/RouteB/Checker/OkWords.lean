import BeamcProofs.RouteB.Checker.RunOk
import BeamcProofs.SsaSym.Arena
import BeamcProofs.CertCheck.Extend

/-! # `Ok` across a growth by word nodes (B3, 12-15; `JustifiesFails`' `justOk`, P1's `pair_barrier_ok`)

A step that only appends **word** nodes (no value node, no `Fresh`; each node's kids below it) keeps
the run invariant `Ok`: in every epoch the valuation extends to the new nodes
(`Extend.extend_pathVal`), the environment keeps the old value nodes' meaning (`restrictOldEnv`, as
the src growth `Ok.grow`), and the literals, all old nodes, keep their words and liveness.

Named premise, until R3's `intern_ck` lands (P1 12-15 10:06): **ARENA-CHILDREN-BELOW** in
`Extend`'s strict form, `Arena.WF (wArena a')`.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal ofExtractedLeaf ofExtracted)
open BeamcProofs.SsaSym.Ext (absArena)

variable {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}

/-- Keep the value-node meaning and liveness of the first `n` nodes only (as P2's `restrictEnv`). -/
def restrictOldEnv (E : WEnv) (n : Nat) : WEnv :=
  { E with valNode := fun i => if i < n then E.valNode i else none,
           live := fun i => E.live i ∧ i < n }

/-- `TypedOps` survives a growth with no new `op` / `fails`. -/
theorem typedOps_growW {f : BeamcCore.Opt.ssa.SsaFunction} {A A' : BeamcProofs.SsaSym.Arena}
    (ty : BeamcProofs.SsaSym.TypedOps f A) (wf : BeamcProofs.SsaSym.Arena.WF A) (pre : A <+: A')
    (new : ∀ j o x y, A.length ≤ j →
      (A'[j]? = some (.op o x y) ∨ A'[j]? = some (.fails o x y)) → False) :
    BeamcProofs.SsaSym.TypedOps f A' := by
  intro j o x y hj
  by_cases jl : j < A.length
  · have hj' : A[j]? = some (.op o x y) ∨ A[j]? = some (.fails o x y) := by
      rwa [BeamcProofs.SsaSym.getElem?_of_prefix pre jl] at hj
    obtain ⟨xl, yl⟩ := wf j o x y hj'
    have lx : BeamcProofs.SsaSym.laneOf f A' x = BeamcProofs.SsaSym.laneOf f A x := by
      unfold BeamcProofs.SsaSym.laneOf; rw [BeamcProofs.SsaSym.getElem?_of_prefix pre (by omega)]
    have ly : y = BeamcProofs.SsaSym.NONE ∨
        BeamcProofs.SsaSym.laneOf f A' y = BeamcProofs.SsaSym.laneOf f A y := by
      rcases yl with e | yl
      · exact .inl e
      · right; unfold BeamcProofs.SsaSym.laneOf; rw [BeamcProofs.SsaSym.getElem?_of_prefix pre (by omega)]
    obtain ⟨ins, out, hs, hm⟩ := ty j o x y hj'
    refine ⟨ins, out, hs, ?_⟩
    revert hm
    rcases ins with _ | ⟨z, _ | ⟨z2, _ | _⟩⟩
    · exact fun hm => hm.elim
    · exact fun hm => ⟨by rw [lx]; exact hm.1, hm.2⟩
    · intro hm
      refine ⟨by rw [lx]; exact hm.1, ?_⟩
      rcases hm.2 with e | e
      · exact .inl e
      · rcases ly with e2 | e2
        · exact .inl e2
        · exact .inr (by rw [e2]; exact e)
    · exact fun hm => hm.elim
  · exact (new j o x y (by omega) hj).elim

/-- `a'` extends `a` by word nodes only: no value node, no `Fresh`, each node's kids below it. -/
structure WordGrow (a a' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop where
  pre : a.nodes.val <+: a'.nodes.val
  word : ∀ j n, a.nodes.val.length ≤ j → a'.nodes.val[j]? = some n →
    isValueNode (ofExtractedLeaf n) = false ∧ ∀ k, ofExtractedLeaf n ≠ .Fresh k
  kids : ∀ j n, a.nodes.val.length ≤ j → a'.nodes.val[j]? = some n →
    ∀ k ∈ BeamcProofs.CertCheck.EvalStable.kidsW (ofExtractedLeaf n), k ≠ ssa_sym.sym.NONE → k.val < j

theorem WordGrow.old (g : WordGrow a a') {i : Nat} (hi : i < a.nodes.val.length) :
    (wArena a')[i]? = (wArena a)[i]? := by
  obtain ⟨t, ht⟩ := g.pre
  simp only [wArena, List.getElem?_map, ← ht, List.getElem?_append_left hi]

theorem WordGrow.oldN (g : WordGrow a a') {i : Nat} (hi : i < a.nodes.val.length) :
    a'.nodes.val[i]? = a.nodes.val[i]? := by
  obtain ⟨t, ht⟩ := g.pre
  rw [← ht, List.getElem?_append_left hi]

theorem WordGrow.absPre (g : WordGrow a a') : absArena a <+: absArena a' := by
  obtain ⟨t, ht⟩ := g.pre
  exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩

theorem WordGrow.len (g : WordGrow a a') : a.nodes.val.length ≤ a'.nodes.val.length :=
  g.pre.length_le

/-- A non-value extracted node abstracts to no `op` / `fails`. -/
theorem abs_not_op {n : BeamcCore.Opt.ssa_sym.sym.Node} (h : isValueNode (ofExtractedLeaf n) = false)
    {o a b : Nat} : BeamcProofs.SsaSym.Ext.absNode n ≠ .op o a b ∧
      BeamcProofs.SsaSym.Ext.absNode n ≠ .fails o a b := by
  cases n
  case Opaque k x y =>
    exact ⟨by simp [BeamcProofs.SsaSym.Ext.absNode], by simp [BeamcProofs.SsaSym.Ext.absNode]⟩
  all_goals first
    | (simp [ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, ofExtracted,
        isValueNode] at h)
    | exact ⟨by simp [BeamcProofs.SsaSym.Ext.absNode], by simp [BeamcProofs.SsaSym.Ext.absNode]⟩
    | (constructor <;> intro e <;> simp [BeamcProofs.SsaSym.Ext.absNode] at e <;> split at e <;> cases e)

/-- A new node is no `op` / `fails` of the value arena. -/
theorem WordGrow.newAbs (g : WordGrow a a') {j o x y : Nat} (hj : a.nodes.val.length ≤ j)
    (h : (absArena a')[j]? = some (.op o x y) ∨ (absArena a')[j]? = some (.fails o x y)) : False := by
  have hj' : j < a'.nodes.val.length := by
    rcases h with h | h <;> simpa [absArena] using (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨n, hn⟩ : ∃ n, a'.nodes.val[j]? = some n := ⟨_, List.getElem?_eq_getElem hj'⟩
  have habs : (absArena a')[j]? = some (BeamcProofs.SsaSym.Ext.absNode n) := by simp [absArena, hn]
  obtain ⟨n1, n2⟩ := abs_not_op (o := o) (a := x) (b := y) (g.word j n hj hn).1
  rcases h with h | h <;> rw [habs] at h <;> simp only [Option.some.injEq] at h
  · exact n1 h
  · exact n2 h

theorem KidsIn.growW (g : WordGrow a a') (k : KidsIn a) : KidsIn a' := by
  intro x w hx c hc hne
  by_cases xl : x < a.nodes.val.length
  · rw [g.old xl] at hx
    exact k x w hx c hc hne
  · simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    exact g.kids x n (by omega) hn c hc hne

theorem ArenaWF.growW (g : WordGrow a a') (w : ArenaWF a) (bd : a'.nodes.val.length ≤ 4294967295) :
    ArenaWF a' := by
  refine ⟨fun j o x y hj => ?_, bd⟩
  by_cases jl : j < a.nodes.val.length
  · have jl' : j < (absArena a).length := by simpa [absArena] using jl
    have hj' : (absArena a)[j]? = some (.op o x y) ∨ (absArena a)[j]? = some (.fails o x y) := by
      rwa [BeamcProofs.SsaSym.getElem?_of_prefix g.absPre jl'] at hj
    exact w.1 j o x y hj'
  · exact (g.newAbs (by omega) hj).elim

theorem FreshUnique.growW (g : WordGrow a a')
    (fu : BeamcProofs.CertCheck.Extend.FreshUnique (wArena a)) :
    BeamcProofs.CertCheck.Extend.FreshUnique (wArena a') := by
  have oldF : ∀ {i k}, (wArena a')[i]? = some (WNode.Fresh k) → (wArena a)[i]? = some (WNode.Fresh k) := by
    intro i k hi
    by_cases il : i < a.nodes.val.length
    · rwa [g.old il] at hi
    · exfalso
      simp only [wArena, List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨n, hn, he⟩ := hi
      exact (g.word i n (by omega) hn).2 k he
  intro i j k hi hj
  exact fu i j k (oldF hi) (oldF hj)

theorem reaches_oldW (g : WordGrow a a') (k : KidsIn a) (bd : a'.nodes.val.length ≤ 4294967295)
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

/-- The environment after a word growth: `Extend`'s, restricted to the old value nodes. -/
noncomputable def growEnv (A : WArena) (n0 : Nat) (E : WEnv) (ρ : Nat → BitVec 64) : WEnv :=
  restrictOldEnv (BeamcProofs.CertCheck.Extend.Ex A n0 E ρ (fun _ => (none, none)) (fun _ => 0)
    (fun _ => (none, none))) n0

/-- The valuation after a word growth (`Extend`'s). -/
noncomputable def growVal (A : WArena) (n0 : Nat) (E : WEnv) (ρ : Nat → BitVec 64) : Nat → BitVec 64 :=
  BeamcProofs.CertCheck.Extend.ρx A n0 E ρ (fun _ => (none, none)) (fun _ => 0) (fun _ => (none, none))

theorem growVal_old {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} {i : Nat} (hi : i < n0) :
    growVal A n0 E ρ i = ρ i :=
  BeamcProofs.CertCheck.Extend.ρx_old _ _ _ _ _ _ _ hi

theorem growEnv_valNode {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} (i : Nat) :
    (growEnv A n0 E ρ).valNode i = if i < n0 then E.valNode i else none := by
  simp only [growEnv, restrictOldEnv, BeamcProofs.CertCheck.Extend.Ex]
  split <;> simp_all

theorem growEnv_live {A : WArena} {n0 : Nat} {E : WEnv} {ρ : Nat → BitVec 64} (i : Nat) :
    (growEnv A n0 E ρ).live i ↔ E.live i ∧ i < n0 := by
  simp only [growEnv, restrictOldEnv, BeamcProofs.CertCheck.Extend.Ex]
  constructor
  · rintro ⟨h | h, hi⟩
    · exact ⟨h, hi⟩
    · omega
  · rintro ⟨h, hi⟩; exact ⟨.inl h, hi⟩

/-- Restricting the value nodes keeps the coherence (the other fields are untouched). -/
theorem PathVal.restrictOld {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {n0 : Nat}
    (pv : PathVal A E ρ) : PathVal A (restrictOldEnv E n0) ρ where
  value i hl hv := by
    obtain ⟨hl, il⟩ := hl
    obtain ⟨t, v, hn, hr⟩ := pv.value i hl hv
    exact ⟨t, v, by simp [restrictOldEnv, il, hn], hr⟩
  imm := pv.imm
  fresh := pv.fresh
  spEntry := pv.spEntry
  ctx := pv.ctx
  csr := pv.csr
  callRet := pv.callRet
  callExc := pv.callExc
  literal := pv.literal
  xentry := pv.xentry
  xret := pv.xret
  primDesc := pv.primDesc
  add := pv.add
  sub := pv.sub
  band := pv.band
  bor := pv.bor
  bxor := pv.bxor
  mul := pv.mul
  shift := pv.shift
  load := pv.load
  setCC := pv.setCC
  opaqueOp := pv.opaqueOp
  loadNarrow := pv.loadNarrow

theorem ValSem.growW (g : WordGrow a a') {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {E : WEnv} {ρ : Nat → BitVec 64} (vs : ValSem f V a E)
    (wf' : BeamcProofs.SsaSym.Arena.WF (absArena a')) (bd : a'.nodes.val.length ≤ 4294967295)
    (envT : BeamcProofs.SsaSym.EnvTyped f V) :
    ValSem f V a' (growEnv (wArena a') a.nodes.val.length E ρ) := by
  have absLen : (absArena a).length = a.nodes.val.length := by simp [absArena]
  have typed : BeamcProofs.SsaSym.TypedOps f (absArena a') :=
    typedOps_growW vs.typed
      (fun j o x y hj => wf' j o x y (by
        have jl : j < (absArena a).length := by
          rcases hj with h | h <;> exact (List.getElem?_eq_some_iff.mp h).1
        rwa [← BeamcProofs.SsaSym.getElem?_of_prefix g.absPre jl]))
      g.absPre (fun j o x y hj h => g.newAbs (by simpa [absArena] using hj) h)
  refine ⟨fun i t v hv => ?_, typed,
    BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf'⟩
  rw [growEnv_valNode] at hv
  split at hv
  · rename_i il
    have il' : i < (absArena a).length := by rw [absLen]; exact il
    obtain ⟨hl, hf, hnf⟩ := vs.sem i t v hv
    refine ⟨hl, fun e => ?_, fun e => ?_⟩
    · rw [g.oldN il] at e
      obtain ⟨b, hb, hd⟩ := hf e
      exact ⟨b, hb, by rw [BeamcProofs.SsaSym.denoteFails_prefix V g.absPre il']; exact hd⟩
    · rw [g.oldN il] at e
      rw [BeamcProofs.SsaSym.denote_prefix V g.absPre i il']
      exact hnf e
  · cases hv

/-- **`Ok` across a growth by word nodes.** -/
theorem Ok.growWords (g : WordGrow a a') {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} {q : certcheck_mach.path_check.P}
    (wfW : BeamcProofs.SsaSym.W.Arena.WF (wArena a'))
    (bd : a'.nodes.val.length ≤ 4294967295) (envT : BeamcProofs.SsaSym.EnvTyped f V)
    (h : Ok f V a q) : Ok f V a' q := by
  obtain ⟨kin, awf, fu, per⟩ := h
  have awf' := ArenaWF.growW g awf bd
  refine ⟨KidsIn.growW g kin, awf', FreshUnique.growW g fu, fun step0 lit0 pol0 ep e => ?_⟩
  obtain ⟨Ew, ρ, pv, hep, opq, vs, lt, ll, lslt, inner⟩ := per step0 lit0 pol0 ep e
  have hn0 : (wArena a).length = a.nodes.val.length := by simp [wArena]
  have pre : wArena a <+: wArena a' := g.pre.map _
  have pvx := BeamcProofs.CertCheck.Extend.extend_pathVal (A := wArena a') (n0 := a.nodes.val.length)
    (ρ := ρ) (φ := fun _ => (none, none)) (fv := fun _ => 0) (flv := fun _ => (none, none))
    wfW (FreshUnique.growW g fu) opq pre hn0 pv
  have live : ∀ {r : Std.U32}, r.val < a.nodes.val.length → LiveSub Ew a r →
      LiveSub (growEnv (wArena a') a.nodes.val.length Ew ρ) a' r := by
    intro r hr hl z hz hzv
    rcases reaches_oldW g kin bd hr hz with ⟨zl, rz⟩ | hn
    · rw [g.old zl] at hzv
      exact (growEnv_live z).mpr ⟨hl z rz hzv, zl⟩
    · rw [hn] at hzv; cases hzv
  refine ⟨growEnv (wArena a') a.nodes.val.length Ew ρ, growVal (wArena a') a.nodes.val.length Ew ρ,
    PathVal.restrictOld pvx, hep, fun k x y hk => opq k x y hk,
    ValSem.growW g vs awf'.1 bd envT, fun p hp => ?_, fun p hp => live (lslt p hp) (ll p hp),
    fun p hp => Nat.lt_of_lt_of_le (lslt p hp) g.len, fun st l pl e2 => ?_⟩
  · have := lt p hp
    simp only [LitTrue] at this ⊢
    rw [growVal_old (lslt p hp)]; exact this
  · obtain ⟨l1, ls, litlt⟩ := inner st l pl e2
    refine ⟨?_, live litlt ls, Nat.lt_of_lt_of_le litlt g.len⟩
    simp only [LitTrue] at l1 ⊢
    rw [growVal_old litlt]; exact l1

end BeamcProofs.RouteB.Cut.Word
