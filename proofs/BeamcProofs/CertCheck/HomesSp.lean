import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.CertCheck.SpTerm
import BeamcProofs.CertCheck.AddReach

/-!
# CSR home addresses are stack-address trees (`CSR-HOME-STABLE`, P3 12-20)

`csr_home_nodes` builds every CSR home as `SpEntry` or `Arena::add(SpEntry, Imm off)`; `add`
builds only `Add` / `Sub` / `Imm` nodes over what its operands reach (`AddReach.add_reach`). So
every node a home reaches is `SpEntry`, `Imm`, `Add` or `Sub` (`SpTerm`), in every later arena
without overflow (`Later`): such a node is GC-stable (`spTerm_stable`) and reaches no value node
(`spTerm_noVal`).

* `csr_home_nodes_later`: every home `csr_home_nodes` returns is `SpTerm` in every later arena;
* `homesStable_of_later`: homes that are so (`csr_homes` is set once, by `csr_home_nodes`, and
  kept by every walk `Step`, `Step.homes`) are `HomesStable` at a later arena without overflow:
  the walk's `Gc` premise `CSR-HOME-STABLE`;
* `homesNoVal_of_later`: the same homes reach no value node (the CSR-home half of
  `SLOT-ADDR-NOVAL`).
-/

namespace BeamcProofs.CertCheck.HomesSp

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.ArenaFacts (Arena)
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Collect (Stable isCsr epOK isReadLeaf)
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows imm_grows intern_node)
open BeamcProofs.CertCheck.AddReach (Closed Later Later.mono grows_trans' imm_later add_reach)

/-- `SpEntry + Imm c` is a stack-address tree. -/
theorem SpImm.spTerm {A : WArena} {a : Nat} (h : WalkGcStep.SpImm A a) : SpTerm A a := by
  obtain ⟨s, i, c, ha, hs, hi⟩ := h
  refine spTerm_of_node ha rfl ?_
  intro k hk
  simp only [kidsW, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact spTerm_of_node hs rfl (by simp [kidsW])
  · exact spTerm_of_node hi rfl (by simp [kidsW])

/-! ## `csr_home_nodes` -/

/-- The goodness `add_reach` carries: a stack-address tree. -/
def G (T : Arena) (x : Std.U32) : Prop := SpTerm (wArena T) x.val

/-- The extracted node as a word node (no read leaf among these). -/
theorem w_node {T : Arena} {id : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : T.nodes.val[id.val]? = some n) : (wArena T)[id.val]? = some (ofExtractedLeaf n) :=
  BeamcProofs.CertCheck.PathValBridge.w_of h

theorem closed : Closed (fun _ => True) G where
  add T _ id a b hn ga gb := by
    refine spTerm_of_node (w_node hn) rfl ?_
    intro k hk
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, kidsW, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ga
    · exact gb
  sub T _ id a b hn ga gb := by
    refine spTerm_of_node (w_node hn) rfl ?_
    intro k hk
    simp only [ofExtractedLeaf, decodeLeaf, Option.getD, ofExtracted, kidsW, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ga
    · exact gb
  imm T _ id c hn := spTerm_of_node (w_node hn) rfl (by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW])

/-- The interned `SpEntry` node is a stack-address tree in every later arena. -/
theorem spEntry_later {ar ar' : Arena} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern ar BeamcCore.Opt.ssa_sym.sym.Node.SpEntry = ok (id, ar')) :
    Later (fun _ => True) G ar' id := by
  intro T _ hT ho
  obtain ⟨hn, -, -⟩ := intern_node h hT ho
  exact spTerm_of_node (w_node hn) rfl (by simp [ofExtractedLeaf, decodeLeaf, ofExtracted, kidsW])

/-- A good node reaches only good nodes: what `add_reach` asks of its operands. -/
theorem later_reach {ar : Arena} {x t : Std.U32} (hx : Later (fun _ => True) G ar x)
    (no : ar.overflow = false) (hr : Reaches (wArena ar) x.val t.val) :
    Later (fun _ => True) G ar t := by
  intro T _ hT ho
  have gx : SpTerm (wArena ar) x.val := hx ar trivial (List.prefix_refl _) no
  have pre := BeamcProofs.CertCheck.Coh.wArena_prefix hT
  -- every node of `ar` that `x` reaches keeps its kids in `T`
  have up : ∀ y, Reaches (wArena ar) x.val y → Reaches (wArena T) x.val y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | tail _ hk ih =>
      obtain ⟨w, hw, nv, k, hk, rfl⟩ := hk
      exact .tail ih ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, nv, k, hk, rfl⟩
  intro y hy
  have gT : SpTerm (wArena T) x.val := hx T trivial hT ho
  exact gT y (Relation.ReflTransGen.trans (up _ hr) hy)

/-- **`csr_home_nodes`'s homes are stack-address trees** in every later arena without overflow. -/
theorem csr_home_nodes_later {ar ar' : Arena} {slots : Slice (Std.U32 × Std.I64)}
    {out : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar')) :
    Grows ar ar' ∧ ∀ p ∈ out.val, Later (fun _ => True) G ar' p.2 := by
  unfold certcheck_mach.csr_home_nodes certcheck_mach.csr_home_nodes_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : Arena × alloc.vec.Vec (Std.U32 × Std.U32) × Std.Usize) =>
      certcheck_mach.csr_home_nodes_loop.body slots y.1 y.2.1 y.2.2)
    (fun y => Grows ar y.1 ∧ ∀ p ∈ y.2.1.val, Later (fun _ => True) G y.1 p.2)
    (fun r => Grows ar r.2 ∧ ∀ p ∈ r.1.val, Later (fun _ => True) G r.2 p.2) ?_ ?_ _ _
    ⟨grows_refl ar, by simp [alloc.vec.Vec.new]⟩ h
  · rintro ⟨a0, o, i⟩ y' ⟨g0, inv⟩ step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨base, ar1⟩, hb, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, off⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, a⟩, ha, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have g1 := intern_grows hb
      have lb := spEntry_later hb
      -- the new home and the arena it is good in
      have hnew : Grows ar1 ar2 ∧ Later (fun _ => True) G ar2 a := by
        split at ha
        · have e := Result.ok_injective ha
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨grows_refl _, lb⟩
        · obtain ⟨c, -, ha⟩ := (bind_eq_ok _ _ _).mp ha
          obtain ⟨⟨k, ar3⟩, hk, ha⟩ := (bind_eq_ok _ _ _).mp ha
          obtain ⟨⟨a1, ar4⟩, hadd, ha⟩ := (bind_eq_ok _ _ _).mp ha
          have e := Result.ok_injective ha
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have g3 := imm_grows hk
          have lk := imm_later closed hk
          have lb3 := lb.mono g3
          obtain ⟨g4, la⟩ := add_reach closed (fun t ht => by
            cases e3 : ar3.overflow
            · rcases ht with ht | ht
              · exact later_reach lb3 e3 ht
              · exact later_reach lk e3 ht
            · intro T _ _ ho
              rw [e3] at ho; cases ho) hadd
          exact ⟨grows_trans' g3 g4, la⟩
      obtain ⟨g2, la⟩ := hnew
      refine ⟨grows_trans' g0 (grows_trans' g1 g2), ?_⟩
      rw [push_ok _ _ _ ho1]
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact (inv p hp).mono (grows_trans' g1 g2)
      · exact la
    · cases Result.ok_injective step
  · rintro ⟨a0, o, i⟩ y' inv step
    unfold certcheck_mach.csr_home_nodes_loop.body at step
    try dsimp only at step
    split at step
    · obtain ⟨⟨base, ar1⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, off⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨ar2, a⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨i1, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact inv

/-! ## The walk's premises -/

/-- **`CSR-HOME-STABLE`** from homes good since an earlier arena (`csr_home_nodes_later`; `csr_homes`
is kept by every walk `Step`, `Step.homes`): at a later arena without overflow the homes are
GC-stable. -/
theorem homesStable_of_later {ar0 ar : Arena} {st : Coh.MState}
    (hh : ∀ r a, (r, a) ∈ st.csr_homes.val → Later (fun _ => True) G ar0 a)
    (g : Grows ar0 ar) (no : ar.overflow = false) : WalkGcStep.HomesStable ar st := by
  intro r a hm
  have no0 : ar0.overflow = false := by
    cases e : ar0.overflow
    · rfl
    · rw [g.2 e] at no; cases no
  exact spTerm_stable (hh r a hm ar trivial g.1 no0)

/-- Homes good since an earlier arena are stack-address trees at a later arena without overflow
(the `homes` input of `SlotAddrNoVal.addrNoVal_of_out`). -/
theorem homesSp_of_later {ar0 ar : Arena} {st : Coh.MState}
    (hh : ∀ r a, (r, a) ∈ st.csr_homes.val → Later (fun _ => True) G ar0 a)
    (g : Grows ar0 ar) (no : ar.overflow = false) :
    ∀ r a, (r, a) ∈ st.csr_homes.val → SpTerm (wArena ar) a.val := by
  intro r a hm
  have no0 : ar0.overflow = false := by
    cases e : ar0.overflow
    · rfl
    · rw [g.2 e] at no; cases no
  exact hh r a hm ar trivial g.1 no0

/-- **The CSR-home half of `SLOT-ADDR-NOVAL`**: a home good since an earlier arena reaches no value
node at a later arena without overflow. -/
theorem homesNoVal_of_later {ar0 ar : Arena} {st : Coh.MState}
    (hh : ∀ r a, (r, a) ∈ st.csr_homes.val → Later (fun _ => True) G ar0 a)
    (g : Grows ar0 ar) (no : ar.overflow = false) :
    ∀ r a, (r, a) ∈ st.csr_homes.val →
      ∀ y w, Reaches (wArena ar) a.val y → (wArena ar)[y]? = some w → isValueNode w = false := by
  intro r a hm
  have no0 : ar0.overflow = false := by
    cases e : ar0.overflow
    · rfl
    · rw [g.2 e] at no; cases no
  exact spTerm_noVal (hh r a hm ar trivial g.1 no0)

/-! ## Along the walk -/

/-- **The homes' invariant along a path**: every CSR home is good (`Later G`) since the start
arena `ar0`, and the current arena grew from `ar0`. -/
def HomesInv (ar0 : Arena) (a : Arena × Coh.MState) : Prop :=
  (∀ r x, (r, x) ∈ a.2.csr_homes.val → Later (fun _ => True) G ar0 x) ∧ Grows ar0 a.1

/-- At the path start: `csr_homes` set by `csr_home_nodes` (`check_function_cut`). -/
theorem homesInv_start {ar ar' : Arena} {slots : Slice (Std.U32 × Std.I64)}
    {out : alloc.vec.Vec (Std.U32 × Std.U32)} {st : Coh.MState}
    (h : certcheck_mach.csr_home_nodes ar slots = ok (out, ar')) (hs : st.csr_homes = out) :
    HomesInv ar' (ar', st) := by
  obtain ⟨-, hl⟩ := csr_home_nodes_later h
  refine ⟨fun r x hm => ?_, grows_refl _⟩
  rw [hs] at hm
  exact hl (r, x) hm

/-- Kept by every `Step` (`csr_homes` unchanged, `Step.homes`; the arena grows). -/
theorem homesInv_step {ar0 : Arena} {a b : Arena × Coh.MState} (hs : BeamcProofs.CertCheck.Coh.Step a b)
    (h : HomesInv ar0 a) : HomesInv ar0 b := by
  obtain ⟨hh, g⟩ := h
  refine ⟨fun r x hm => ?_, grows_trans' g hs.1⟩
  rw [BeamcProofs.CertCheck.ApplyGcMem.Step.homes hs] at hm
  exact hh r x hm

/-- Kept across a collection (`apply_gc`, `GcOut`): to the base after loops 0 and 1 (a `Chain`),
and to the result (`gcState` keeps `csr_homes`; the arena grows, `FreshGrow`; the heap register's
read after it is a `Step`, `reg_get_holds`). -/
theorem homesInv_gc {R : Reads} {lits : certcheck_word.Lits} {ar : Arena} {st : Coh.MState}
    {roots kept : Slice opt_verify.seg.Loc} {room : Std.U32} {en : Bool}
    {saved : Slice opt_verify.seg.Loc} {ar1 ar2 arF : Arena} {st1 st2 stF : Coh.MState} {ar0 : Arena}
    (out : BeamcProofs.CertCheck.ApplyGcSpec.GcOut R lits ar st roots kept room en saved ar1 st1
      ar2 st2 arF stF)
    (h : HomesInv ar0 (ar, st)) : HomesInv ar0 (ar1, st1) ∧ HomesInv ar0 (arF, stF) := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, -, ch, -, -, -, g12, -, -, -, -, -, -, -, -, fin⟩ :=
    out
  have h1 := homesInv_step ch.1 h
  refine ⟨h1, ?_⟩
  have h2 : HomesInv ar0 (ar2, BeamcProofs.CertCheck.ApplyGcSpec.gcState st1 v carry ep er T G Z Mv Pa) :=
    ⟨fun r x hm => h1.1 r x hm, grows_trans' h1.2 ⟨g12.1, g12.2.1⟩⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact h2
  · have h4 := homesInv_step (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1 h2
    exact ⟨fun r x hm => h4.1 r x hm, h4.2⟩

/-- At a collection's arena without overflow, the homes are GC-stable (`CSR-HOME-STABLE`). -/
theorem homesStable_of_inv {ar0 : Arena} {a : Arena × Coh.MState} (h : HomesInv ar0 a)
    (no : a.1.overflow = false) : WalkGcStep.HomesStable a.1 a.2 :=
  homesStable_of_later h.1 h.2 no

/-- … and stack-address trees (the `homes` input of `SlotAddrNoVal.addrNoVal_of_out`). -/
theorem homesSp_of_inv {ar0 : Arena} {a : Arena × Coh.MState} (h : HomesInv ar0 a)
    (no : a.1.overflow = false) :
    ∀ r x, (r, x) ∈ a.2.csr_homes.val → SpTerm (wArena a.1) x.val :=
  homesSp_of_later h.1 h.2 no

end BeamcProofs.CertCheck.HomesSp
