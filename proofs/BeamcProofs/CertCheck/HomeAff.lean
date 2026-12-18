import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.AddReach

/-!
# CSR home addresses are affine in `SpEntry` (CSR-HOME-STABLE, SLOT-ADDR-NOVAL's homes)

`csr_home_nodes` builds each CSR home as `SpEntry` (offset 0) or `Arena.add(SpEntry, Imm off)`;
`add` only builds `Add` / `Sub` / `Imm` nodes over what its operands reach (`AddReach.add_reach`).
So every node a home reaches is `SpEntry`, `Imm`, `Add` or `Sub` (`SpAff`), in every later arena.
Such an address is GC-stable (`HomesStable`, CSR-HOME-STABLE), reaches no value node
(`gcMach_of_site`'s `homeNoVal`) and no read leaf. `MState.csr_homes` is set once, at the path's
start, by `csr_home_nodes` (`check_mach` `path`) and every move keeps it (`Step`'s `csr_homes`).
-/

namespace BeamcProofs.CertCheck.HomeAff

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.AddReach
open BeamcProofs.CertCheck.SubstNoVal (KidA NoLeaf)
open BeamcProofs.CertCheck.AddSound (Grows intern_grows imm_grows intern_node)

local macro "okc " h:ident : tactic =>
  `(tactic| first
    | (have h' := Result.ok_injective $h:ident; cases h')
    | (simp at $h:ident))

/-- The node kinds of an `SpEntry`-affine address. -/
def affW : WNode → Bool
  | .SpEntry | .Imm _ | .Add _ _ | .Sub _ _ => true
  | _ => false

/-- Every node `a` reaches (through operands) is `SpEntry`, `Imm`, `Add` or `Sub`. -/
def SpAff (A : WArena) (a : Nat) : Prop :=
  ∀ y, Relation.ReflTransGen (KidA A) a y → ∃ w, A[y]? = some w ∧ affW w = true

theorem reaches_kidA {A : WArena} {x y : Nat} (h : Reaches A x y) :
    Relation.ReflTransGen (KidA A) x y := by
  induction h with
  | refl => exact .refl
  | tail _ hk ih =>
    obtain ⟨w, hw, -, k, hk, e⟩ := hk
    exact ih.tail ⟨w, hw, k, hk, e⟩

theorem spAff_noLeaf {A : WArena} {a : Nat} (h : SpAff A a) : NoLeaf A a := by
  intro y w hy hw
  obtain ⟨w', hw', ha⟩ := h y hy
  rw [hw] at hw'; cases hw'
  cases w <;> simp_all [affW, isReadLeaf]

theorem spAff_noVal {A : WArena} {a : Nat} (h : SpAff A a) :
    ∀ y w, Reaches A a y → A[y]? = some w → isValueNode w = false := by
  intro y w hy hw
  obtain ⟨w', hw', ha⟩ := h y (reaches_kidA hy)
  rw [hw] at hw'; cases hw'
  cases w <;> simp_all [affW, isValueNode]

theorem spAff_stable {A : WArena} {a ep : Nat} {ub : Nat → Bool} (h : SpAff A a) :
    Stable A ep ub a := by
  intro y hy
  obtain ⟨w, hw, ha⟩ := h y (reaches_kidA hy)
  refine ⟨w, hw, ?_⟩
  cases w <;> simp_all [affW, isValueNode, isReadLeaf, epOK, isCsr]

/-- An affine node whose operands are affine is affine. -/
theorem spAff_node {A : WArena} {x : Nat} {w : WNode} (hw : A[x]? = some w) (ha : affW w = true)
    (kids : ∀ k ∈ kidsW w, SpAff A (u k)) : SpAff A x := by
  intro y hy
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, hk, hr⟩
  · exact ⟨w, hw, ha⟩
  · obtain ⟨w', hw', k, hk', rfl⟩ := hk
    rw [hw] at hw'; cases hw'
    exact kids k hk' y hr

/-- `SpAff` in a later arena (the nodes it reaches are the same). -/
theorem spAff_mono {A A' : WArena} (pre : A <+: A') {a : Nat} (h : SpAff A a) : SpAff A' a := by
  have back : ∀ y, Relation.ReflTransGen (KidA A') a y → Relation.ReflTransGen (KidA A) a y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | tail hr hk ih =>
      obtain ⟨w, hw, k, hk, rfl⟩ := hk
      obtain ⟨w0, hw0, -⟩ := h _ ih
      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw0
      have e : w = w0 := by rw [hw] at this; exact Option.some.inj this
      subst e
      exact ih.tail ⟨w, hw0, k, hk, rfl⟩
  intro y hy
  obtain ⟨w, hw, ha⟩ := h y (back y hy)
  exact ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, ha⟩

/-- The goodness predicate for `add_reach`: affine in the arena. -/
def G (T : Arena) (x : U32) : Prop := SpAff (wArena T) x.val

theorem closed : Closed (fun _ => True) G where
  add T _ id a b hn ha hb := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
    exact spAff_node hw (by simp [ofExtracted, affW]) (by
      intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl
      · exact ha
      · exact hb)
  sub T _ id a b hn ha hb := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
    exact spAff_node hw (by simp [ofExtracted, affW]) (by
      intro k hk; simp [ofExtracted, kidsW] at hk; rcases hk with rfl | rfl
      · exact ha
      · exact hb)
  imm T _ id c hn := by
    have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
    exact spAff_node hw (by simp [ofExtracted, affW]) (by intro k hk; simp [ofExtracted, kidsW] at hk)

/-- A leaf (no operands) reaches only itself. -/
theorem reaches_leaf {A : WArena} {x y : Nat} {w : WNode} (hw : A[x]? = some w) (hk : kidsW w = [])
    (h : Reaches A x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, hc, -⟩
  · rfl
  · obtain ⟨w', hw', -, k, hk', -⟩ := hc
    rw [hw] at hw'; cases hw'; rw [hk] at hk'; cases hk'

/-- `SpEntry`, interned: affine in every later arena. -/
theorem spEntry_later {ar ar' : Arena} {b : U32}
    (h : ssa_sym.sym.Arena.intern ar BeamcCore.Opt.ssa_sym.sym.Node.SpEntry = ok (b, ar')) :
    Later (fun _ => True) G ar' b := by
  intro T _ hT ho
  obtain ⟨hn, -, -⟩ := intern_node h hT ho
  have hw := BeamcProofs.CertCheck.Rebuild.w_plain hn (by simp [decodeLeaf])
  exact spAff_node hw (by simp [ofExtracted, affW]) (by intro k hk; simp [ofExtracted, kidsW] at hk)

/-- **`csr_home_nodes` builds affine homes**, in every later arena without overflow. -/
theorem csr_home_nodes_aff {ar ar' : Arena} {slots : Slice (U32 × I64)}
    {out : alloc.vec.Vec (U32 × U32)}
    (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar')) :
    Grows ar ar' ∧ ∀ p ∈ out.val, Later (fun _ => True) G ar' p.2 := by
  unfold certcheck_mach.csr_home_nodes certcheck_mach.csr_home_nodes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Arena × alloc.vec.Vec (U32 × U32) × Usize) =>
      certcheck_mach.csr_home_nodes_loop.body slots y.1 y.2.1 y.2.2)
    (fun (y : Arena × alloc.vec.Vec (U32 × U32) × Usize) =>
      Grows ar y.1 ∧ ∀ p ∈ y.2.1.val, Later (fun _ => True) G y.1 p.2)
    (fun (r : alloc.vec.Vec (U32 × U32) × Arena) =>
      Grows ar r.2 ∧ ∀ p ∈ r.1.val, Later (fun _ => True) G r.2 p.2) ?_ ?_ _ _
    ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, by simp⟩ h
  · rintro ⟨a0, o, i⟩ y' ⟨g0, inv⟩ step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step g0 inv
    split at step
    · obtain ⟨⟨base, ar1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, off⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, a⟩, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
      have g1 := intern_grows hb
      have lb := spEntry_later hb
      -- the new home and the arena growth
      have key : Grows ar1 ar2 ∧ Later (fun _ => True) G ar2 a := by
        split at ha
        · okc ha; exact ⟨BeamcProofs.CertCheck.AddSound.grows_refl _, lb⟩
        · obtain ⟨i4, -, ha⟩ := (bind_eq_ok _ _ _).mp ha
          obtain ⟨⟨k, ar3⟩, hk, ha⟩ := (bind_eq_ok _ _ _).mp ha
          obtain ⟨⟨a1, ar4⟩, hadd, ha⟩ := (bind_eq_ok _ _ _).mp ha
          okc ha
          have g3 := imm_grows hk
          have lk := imm_later closed hk
          have lb3 := lb.mono g3
          obtain ⟨g4, la⟩ := add_reach closed (fun t ht => by
            intro T hc hT ho
            have ho1 : ar1.overflow = false := by
              cases e : ar1.overflow
              · rfl
              · rw [g3.2 e] at ho; cases ho
            have nb : ar3.nodes.val[base.val]? = some .SpEntry := (intern_node hb g3.1 ho1).1
            have nk : ar3.nodes.val[k.val]? = some (.Imm i4) := by
              unfold ssa_sym.sym.Arena.imm at hk
              exact (intern_node hk (List.prefix_refl _) ho).1
            have wb := BeamcProofs.CertCheck.Rebuild.w_plain nb (by simp [decodeLeaf])
            have wk := BeamcProofs.CertCheck.Rebuild.w_plain nk (by simp [decodeLeaf])
            rcases ht with ht | ht
            · have e := reaches_leaf wb (by simp [ofExtracted, kidsW]) ht
              show SpAff (wArena T) t.val
              rw [e]; exact lb3 T hc hT ho
            · have e := reaches_leaf wk (by simp [ofExtracted, kidsW]) ht
              show SpAff (wArena T) t.val
              rw [e]; exact lk T hc hT ho) hadd
          exact ⟨grows_trans' g3 g4, la⟩
      refine ⟨BeamcProofs.CertCheck.AddReach.grows_trans' g0 (BeamcProofs.CertCheck.AddReach.grows_trans' g1 key.1), ?_⟩
      rw [push_ok _ _ _ ho1]
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact ((inv p hp).mono g1).mono key.1
      · exact key.2
    · okc step
  · rintro ⟨a0, o, i⟩ y' ⟨g0, inv⟩ step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step g0 inv
    split at step
    · obtain ⟨⟨base, ar1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      okc step
    · okc step; exact ⟨g0, inv⟩

/-! ## The homes of a state -/

/-- Every CSR home of the state is affine in the arena. -/
def HomesAff (ar : Arena) (st : MState) : Prop :=
  ∀ r a, (r, a) ∈ st.csr_homes.val → SpAff (wArena ar) a.val

/-- **CSR-HOME-STABLE** from affine homes. -/
theorem HomesAff.stable {ar : Arena} {st : MState} (h : HomesAff ar st) :
    BeamcProofs.CertCheck.WalkGcStep.HomesStable ar st :=
  fun r a hm => spAff_stable (h r a hm)

/-- Every move keeps the homes and grows the arena: affine homes stay affine. -/
theorem HomesAff.step {ar ar' : Arena} {st st' : MState} (h : HomesAff ar st)
    (hs : Step (ar, st) (ar', st')) : HomesAff ar' st' := fun r a hm =>
  spAff_mono (wArena_prefix hs.1.1)
    (h r a (by rw [← BeamcProofs.CertCheck.ApplyGcMem.Step.homes hs]; exact hm))

/-- **The path's start**: homes set by `csr_home_nodes` are affine in its arena (no overflow). -/
theorem homesAff_start {ar ar' : Arena} {slots : Slice (U32 × I64)}
    {out : alloc.vec.Vec (U32 × U32)} (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar'))
    (no : ar'.overflow = false) {st : MState} (hst : st.csr_homes = out) : HomesAff ar' st :=
  fun r a hm => (csr_home_nodes_aff h).2 (r, a) (hst ▸ hm) ar' trivial (List.prefix_refl _) no

end BeamcProofs.CertCheck.HomeAff
