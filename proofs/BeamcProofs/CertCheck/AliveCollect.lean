import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.EventBarrier
import BeamcProofs.CertCheck.GcMachBarrier
import BeamcProofs.CertCheck.BarrierSorted

/-!
# The alive nodes are live where an epoch opens (ALIVE-LIVE; B3)

`EpochEnv` asks that the value nodes alive in an epoch (`AliveVal`) be live. Where the target walk opens
one:

* `aliveVal_bifcmp`: `B_BIFCMP` does not collect, the new table is the old one;
* `aliveVal_gc`: after a collecting `Gc` step the alive value nodes are in `GcMachProd.GcLive`;
* `aliveVal_barrier`: after a collecting barrier they are in `GcMachBarrier.BarLive`.

`boundary_alive` keeps a `Val` leaf of the old table that is of an unboxed lane, or that a register or a
carried word of the state after holds, and adds the barrier's results (`boundaryAlive_spec`). The first
is not of the `Term` lane (`unbLane`); a register that kept its node was a root, whose word is a held one,
or held a GC-stable node, so an unboxed one (`reg_gcLive`); a carried value word was a root slot's
(`carry_gcLive`). A result is held by a register (BAR-RES-HELD, `resHeld`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.AliveCollect

open BeamcCore.CertCheck
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.GcStable (ubOf)
open BeamcProofs.CertCheck.ApplyGc (Keep RegOK FreshGrow ubS)
open BeamcProofs.CertCheck.ApplyGcSpec
open BeamcProofs.CertCheck.ApplyGcMem (RootCarry CsrCarry)
open BeamcProofs.CertCheck.WalkGcStep (Slots8 regOK_of_mem)
open BeamcProofs.CertCheck.GcMachProd (TermNode HeldW GcLive GcLiveAt gcLiveAt_of_gcLive)
open BeamcProofs.CertCheck.GcMachBarrier (BarLive)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.EventBarrier (BarParts)
open BeamcProofs.CertCheck.AddSound (prefix_getElem?)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PendPin (Pend)

/-! ## What `boundary_alive` keeps -/

/-- A register or a memory word of the state holds node `n`. -/
def HeldIn (st : MState) (n : U32) : Prop :=
  (∃ e ∈ st.regs.val, e.2 = n) ∨ ∃ e ∈ st.mem.val, e.2.2 = n

theorem unboxedVal_spec {ar : Arena} {n : U32} {ub : Slice Bool}
    (h : certcheck_mach.path_check.unboxed_val ar n ub = ok true) :
    ∃ k, ar.nodes.val[n.val]? = some (.Val k) ∧ ubOf ub k.val = true := by
  unfold certcheck_mach.path_check.unboxed_val at h
  peel_bind h as nd with hg
  have hg' := BeamcProofs.CertCheck.ArenaOk.get_ok hg
  cases nd with
  | Val u =>
    simp only at h
    peel_bind h as i with hi
    have hi' : i.val = u.val := by
      rw [← Result.ok_injective hi]; simp
    split at h
    · peel_bind h as i2 with hi2
      have hi2' : i2.val = u.val := by
        rw [← Result.ok_injective hi2]; simp
      obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ h
      refine ⟨u, hg', ?_⟩
      unfold ubOf
      rw [← hi2', List.getElem?_eq_getElem hl, ← hv]; rfl
    · simp at h
  | _ => simp at h

theorem heldRegs_spec {v : alloc.vec.Vec (U32 × U32)} {n : U32} {held out : Bool} {i : Usize}
    (h : certcheck_mach.path_check.boundary_alive_loop0_loop0 v n held i = ok out) :
    out = true → held = true ∨ ∃ e ∈ v.val, e.2 = n := by
  unfold certcheck_mach.path_check.boundary_alive_loop0_loop0 at h
  refine loop_success
    (fun (x : Bool × Usize) => certcheck_mach.path_check.boundary_alive_loop0_loop0.body v n x.1 x.2)
    (fun x => x.1 = true → held = true ∨ ∃ e ∈ v.val, e.2 = n)
    (fun y => y = true → held = true ∨ ∃ e ∈ v.val, e.2 = n) ?_ ?_ (held, i) out (fun h => .inl h) h
  · rintro ⟨b, j⟩ x' hI step
    unfold certcheck_mach.path_check.boundary_alive_loop0_loop0.body at step
    dsimp only at step hI
    split at step
    · peel_bind step as ⟨a, c⟩ with hx
      peel_bind step as b1 with hb
      peel_bind step as j1
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      show b1 = true → _
      intro ht
      split at hb
      · rename_i hc
        exact .inr ⟨(a, c), by rw [hv]; exact List.getElem_mem hl, hc⟩
      · exact hI (by rw [Result.ok_injective hb]; exact ht)
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ y hI step
    unfold certcheck_mach.path_check.boundary_alive_loop0_loop0.body at step
    dsimp only at step hI
    split at step
    · peel_bind step as ⟨_, _⟩
      peel_bind step
      peel_bind step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hI

theorem heldMem_spec {v : alloc.vec.Vec (U32 × U8 × U32)} {n : U32} {held out : Bool} {i : Usize}
    (h : certcheck_mach.path_check.boundary_alive_loop0_loop1 v n held i = ok out) :
    out = true → held = true ∨ ∃ e ∈ v.val, e.2.2 = n := by
  unfold certcheck_mach.path_check.boundary_alive_loop0_loop1 at h
  refine loop_success
    (fun (x : Bool × Usize) => certcheck_mach.path_check.boundary_alive_loop0_loop1.body v n x.1 x.2)
    (fun x => x.1 = true → held = true ∨ ∃ e ∈ v.val, e.2.2 = n)
    (fun y => y = true → held = true ∨ ∃ e ∈ v.val, e.2.2 = n) ?_ ?_ (held, i) out (fun h => .inl h) h
  · rintro ⟨b, j⟩ x' hI step
    unfold certcheck_mach.path_check.boundary_alive_loop0_loop1.body at step
    dsimp only at step hI
    split at step
    · peel_bind step as ⟨a, w, c⟩ with hx
      peel_bind step as b1 with hb
      peel_bind step as j1
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx
      show b1 = true → _
      intro ht
      split at hb
      · rename_i hc
        exact .inr ⟨(a, w, c), by rw [hv]; exact List.getElem_mem hl, hc⟩
      · exact hI (by rw [Result.ok_injective hb]; exact ht)
    · cases Result.ok_injective step
  · rintro ⟨b, j⟩ y hI step
    unfold certcheck_mach.path_check.boundary_alive_loop0_loop1.body at step
    dsimp only at step hI
    split at step
    · peel_bind step as ⟨_, _, _⟩
      peel_bind step
      peel_bind step
      cases Result.ok_injective step
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact hI

/-- Why the boundary keeps an old leaf. -/
def Kept (ar : Arena) (st : MState) (prev : Slice U32) (u : U32) : Prop :=
  u ∈ prev.val ∧ ∃ k, ar.nodes.val[u.val]? = some (.Val k) ∧ (ubS st k.val = true ∨ HeldIn st u)

/-- **`boundary_alive`**: results, and `Val` leaves of the old table that are unboxed or held. -/
theorem boundaryAlive_spec {ar : Arena} {st : MState} {prev res : Slice U32} {out : alloc.vec.Vec U32}
    (h : certcheck_mach.path_check.boundary_alive ar st prev res = ok out) :
    ∀ u ∈ out.val, Kept ar st prev u ∨ u ∈ res.val := by
  unfold certcheck_mach.path_check.boundary_alive at h
  peel_bind h as o with ho
  have h0 : ∀ u ∈ o.val, Kept ar st prev u := by
    unfold certcheck_mach.path_check.boundary_alive_loop0 at ho
    refine loop_success
      (fun (x : alloc.vec.Vec U32 × Usize) =>
        certcheck_mach.path_check.boundary_alive_loop0.body ar st prev x.1 x.2)
      (fun x => ∀ u ∈ x.1.val, Kept ar st prev u) (fun y => ∀ u ∈ y.val, Kept ar st prev u)
      ?_ ?_ (alloc.vec.Vec.new U32, 0#usize) o (fun u hu => by simp [alloc.vec.Vec.new] at hu) ho
    · rintro ⟨w, k⟩ x' hI step
      unfold certcheck_mach.path_check.boundary_alive_loop0.body at step
      dsimp only at step hI
      split at step
      · peel_bind step as n with hn
        peel_bind step as nd with hg
        peel_bind step as iv with hiv
        peel_bind step as held with h1
        peel_bind step as held1 with h2
        peel_bind step as held2 with h3
        peel_bind step as o1 with h4
        peel_bind step as k1
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        obtain ⟨hl, hv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hn
        have hg' := BeamcProofs.CertCheck.ArenaOk.get_ok hg
        show ∀ u ∈ o1.val, Kept ar st prev u
        split at h4
        · rename_i hh
          split at h4
          · rename_i hisv
            peel_bind h4 as b
            split at h4
            · rw [← Result.ok_injective h4]; exact hI
            · intro u hu
              rw [push_val h4] at hu
              rcases List.mem_append.mp hu with hu | hu
              · exact hI u hu
              · rw [List.mem_singleton] at hu
                subst hu
                subst hisv
                obtain ⟨kk, hkk⟩ : ∃ kk, nd = .Val kk := by
                  cases nd <;> first | exact ⟨_, rfl⟩ | simp at hiv
                subst hkk
                refine ⟨by rw [hv]; exact List.getElem_mem hl, kk, hg', ?_⟩
                rcases heldMem_spec h3 hh with hh | hm
                · rcases heldRegs_spec h2 hh with hh | hr
                  · subst hh
                    obtain ⟨k2, hk2, hub⟩ := unboxedVal_spec h1
                    rw [hg'] at hk2
                    cases hk2
                    exact .inl hub
                  · exact .inr (.inl hr)
                · exact .inr (.inr hm)
          · rw [← Result.ok_injective h4]; exact hI
        · rw [← Result.ok_injective h4]; exact hI
      · cases Result.ok_injective step
    · rintro ⟨w, k⟩ y hI step
      unfold certcheck_mach.path_check.boundary_alive_loop0.body at step
      dsimp only at step hI
      split at step
      · peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step
        peel_bind step
        cases Result.ok_injective step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact hI
  exact fun u hu => (BeamcProofs.CertCheck.AliveStep.boundary_alive_loop1_sub h u hu).imp_left (h0 u)

/-! ## A kept node is live after the collection -/

variable {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar1 : Arena} {st1 : MState} {E : WEnv}
  {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {roots saved : Slice opt_verify.seg.Loc} {en : Bool}

theorem wVal {ar : Arena} {i : Nat} {k : U32} (h : ar.nodes.val[i]? = some (.Val k)) :
    (wArena ar)[i]? = some (.Val k) :=
  BeamcProofs.CertCheck.SegStep.wArena_plain h (by simp [decodeLeaf])

/-- The lanes the state marks unboxed are not of the `Term` lane (UNBOXED-LANE), at a base. -/
def UnbLane (ar1 : Arena) (st1 : MState) (E : WEnv) : Prop :=
  ∀ i w, (wArena ar1)[i]? = some w → unbVal (ubS st1) w = true → ¬ TermNode (wArena ar1) E i

theorem unb_gcLive (nt : UnbLane ar1 st1 E) {i : Nat} {k : U32}
    (hn : ar1.nodes.val[i]? = some (.Val k)) (hu : ubS st1 k.val = true) (hl : E.live i) :
    GcLive R roots ar1 E ρ i :=
  ⟨(List.getElem?_eq_some_iff.mp hn).1, hl, fun ht => absurd ht (nt i _ (wVal hn) hu)⟩

/-- **A register that kept its node.** -/
theorem reg_gcLive (hc : Coh Zn R ar1 st1 E ρ φ) (nt : UnbLane ar1 st1 E) {arA : Arena}
    (pre : ar1.nodes.val <+: arA.nodes.val) (noA : arA.overflow = false) {e0 e : U32 × U32}
    (he0 : e0 ∈ st1.regs.val) (hok : RegOK ar1 arA st1.epoch.val st1 en roots saved e0 e) {k : U32}
    (hn : ar1.nodes.val[e.2.val]? = some (.Val k)) (hl : E.live e.2.val) :
    GcLive R roots ar1 E ρ e.2.val := by
  have hlt := (List.getElem?_eq_some_iff.mp hn).1
  have hnA : (wArena arA)[e.2.val]? = some (.Val k) := wVal (prefix_getElem? pre hn)
  obtain ⟨h1, ⟨h2, hk⟩ | hf⟩ := hok
  · have hR : R.reg e.1.val = ρ e.2.val := by
      rw [h1, hc.hm.regs _ _ ⟨e0, he0, rfl, rfl⟩, h2]
    rcases hk with ⟨c, hw, -⟩ | ⟨hr, -⟩ | ⟨-, c, hw, -⟩ | ⟨-, -, hs⟩
    · rw [hnA] at hw; cases hw
    · exact ⟨hlt, hl, fun _ => .inl ⟨e.1, hr, hR⟩⟩
    · rw [hnA] at hw; cases hw
    · obtain ⟨w, hw, hv, -⟩ := hs _ .refl
      rw [hnA] at hw
      cases hw
      rcases hv with hv | hv
      · simp [isValueNode] at hv
      · exact ⟨hlt, hl, fun ht => absurd ht (nt _ _ (wVal hn) hv)⟩
  · have := (hf noA).1
    omega

/-- **A carried word's value node**: a root slot's (or, at `en = false`, a `ctx` x-register slot's). -/
theorem carry_gcLiveAt (hc : Coh Zn R ar1 st1 E ρ φ) (no1 : ar1.overflow = false) (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    {e : U32 × U8 × U32} {ar2 : Arena} (no2 : ar2.overflow = false) (hcar : CarryOK R ar1 st1 en roots e ar2) {k : U32}
    (hn : ar1.nodes.val[e.2.2.val]? = some (.Val k)) (hl : E.live e.2.2.val) :
    GcLiveAt en R roots ar1 E ρ e.2.2.val := by
  refine ⟨(List.getElem?_eq_some_iff.mp hn).1, hl, fun het _ => ?_⟩
  rcases hcar with ⟨-, hm8, -, ad, hm, ⟨-, hgood⟩, -⟩ | ⟨-, -, ⟨r, -, -, hcsr⟩, -⟩ | ⟨hen, -⟩ | ⟨-, -, -, -, hfr⟩
  · have hg := hgood (slotTree ad _ hm).1 E ρ φ hc
    unfold GoodV at hg
    rw [(slotTree ad _ hm).2] at hg
    have hg' : ρ e.1.val = evalC (wArena ar1) E ρ R ad.val := hg
    exact .inr (.inl ⟨ad, e.2.1, hm, by rw [← hg']; exact hm8 (s8 ad _ hm) E ρ φ hc⟩)
  · have := hcsr no1
    rw [wVal hn] at this; cases this
  · cases hen.symm.trans het
  · exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hn).1
    have hge := (hfr no2).1
    omega

/-- **A carried word's value node** at a collecting boundary (`en = true`). -/
theorem carry_gcLive (hc : Coh Zn R ar1 st1 E ρ φ) (no1 : ar1.overflow = false) (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    {e : U32 × U8 × U32} {ar2 : Arena} (no2 : ar2.overflow = false) (hcar : CarryOK R ar1 st1 true roots e ar2) {k : U32}
    (hn : ar1.nodes.val[e.2.2.val]? = some (.Val k)) (hl : E.live e.2.2.val) :
    GcLive R roots ar1 E ρ e.2.2.val := by
  simpa using carry_gcLiveAt hc no1 s8 slotTree no2 hcar hn hl

/-! ## The heap register's read after a collection -/

theorem fresh_node {ar ar' : Arena} {id : U32} (h : ssa_sym.sym.Arena.impl.fresh ar = ok (id, ar')) :
    FreshGrow ar ar' ∧ (ar'.overflow = false → ∃ k, ar'.nodes.val[id.val]? = some (.Fresh k)) := by
  have g := BeamcProofs.CertCheck.Rebuild.fresh_grow h
  unfold ssa_sym.sym.Arena.impl.fresh at h
  peel_bind h as i
  peel_bind h as i2
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact ⟨⟨g.1, g.2.1, fun ho => by simp at ho⟩, fun ho => by simp at ho⟩
  · peel_bind h as idv
    peel_bind h as v with hv
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have vv := push_val hv
    refine ⟨⟨g.1, g.2.1, fun _ k hk nd hnd => ?_⟩, fun ho => ?_⟩
    · dsimp only at hnd
      rw [vv, List.getElem?_append_right hk] at hnd
      have hkl : k - ar.nodes.val.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hnd).1
        simp at this; omega
      rw [hkl] at hnd
      exact ⟨_, (Option.some.inj hnd).symm⟩
    · have hid := g.2.2 ho
      dsimp only at hid ⊢
      rw [vv, hid, List.getElem?_append_right (Nat.le_refl _)]
      simp

/-- **`reg_get` adds only a `Fresh` node to the register table.** -/
theorem regGet_only {ar ar' : Arena} {st st' : MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) :
    FreshGrow ar ar' ∧ st'.mem = st.mem ∧ st'.unboxed = st.unboxed ∧ (ar'.overflow = false →
      ∀ e ∈ st'.regs.val, e ∈ st.regs.val ∨ ∃ k, ar'.nodes.val[e.2.val]? = some (.Fresh k)) := by
  have ins : ∀ (i : Usize), (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') →
      FreshGrow ar ar' ∧ st'.mem = st.mem ∧ st'.unboxed = st.unboxed ∧ (ar'.overflow = false →
        ∀ e ∈ st'.regs.val, e ∈ st.regs.val ∨ ∃ k, ar'.nodes.val[e.2.val]? = some (.Fresh k)) := by
    intro i h
    peel_bind h as ⟨x1, a1⟩ with hf
    peel_bind h as v with hv
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    obtain ⟨fg, hn⟩ := fresh_node hf
    obtain ⟨-, hvv⟩ := BeamcProofs.CertCheck.RegFile.insert_pair_eq hv
    refine ⟨fg, rfl, rfl, fun ho e he => ?_⟩
    change e ∈ v.val at he
    rw [hvv] at he
    rcases List.mem_append.mp he with m | m
    · exact .inl (List.mem_of_mem_take m)
    · rcases List.mem_cons.mp m with m | m
      · subst m; exact .inr (hn ho)
      · exact .inl (List.mem_of_mem_drop m)
  have rfl' : FreshGrow ar ar := ⟨List.prefix_refl _, id, fun _ k hk nd hnd => by
    have := (List.getElem?_eq_some_iff.mp hnd).1; omega⟩
  unfold certcheck_mach.reg_get at h
  peel_bind h as i
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl, rfl⟩ := e
      exact ⟨rfl', rfl, rfl, fun _ e he => .inl he⟩
    · exact ins i h
  · exact ins i h

/-! ## `Gc` events -/

/-- **The table an accepted `Gc` event pushes**, with its equations. -/
theorem gc_table {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) {ep : U32} (hep : ep.val + 1 = st.epoch.val) :
    ∃ nw prev : alloc.vec.Vec U32, ar2 = ar ∧ st2 = st ∧
      certcheck_mach.path_check.alive_at ps ep = ok prev ∧
      certcheck_mach.path_check.gc_step_alive ar s st k prev = ok nw ∧
      ps1.alive.val = ps.alive.val ++ [(st2.epoch, nw)] ∧ ps1.bars = ps.bars := by
  unfold certcheck_mach.path_check.tgt_event at h
  try simp only at h
  peel_bind h as ep' with hep'
  peel_bind h as L
  peel_bind h as v1
  peel_bind h as l
  peel_bind h as b
  peel_bind h as v
  peel_bind h as prev with hprev
  peel_bind h as now with hnow
  peel_bind h as v3 with h3
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl, rfl, -⟩ := e
  have hs := UScalar.sub_equiv st.epoch 1#u32
  rw [hep'] at hs
  simp at hs
  obtain rfl : ep' = ep := UScalar.eq_of_val_eq (by omega)
  refine ⟨now, prev, rfl, rfl, ?_, hnow, push_val h3, rfl⟩
  rw [← hprev]; exact (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).symm

/-- **No `Fresh` node is alive after a collecting `Gc` step** (`boundary_alive`): an earlier barrier's result has no
word from there on. -/
theorem gc_fresh_dead {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) {stp : opt_verify.seg.SymStep}
    (hstp : s.steps.val[k.val]? = some stp) {sp rm : U32} {ro ke : alloc.vec.Vec opt_verify.seg.Loc}
    (hk : stp.kind = .Gc sp ro ke rm) {r e : U32} {alv : alloc.vec.Vec U32}
    (hf : ∃ f, ar2.nodes.val[r.val]? = some (.Fresh f)) (he : e.val = st2.epoch.val)
    (ha : certcheck_mach.path_check.alive_at ps1 e = ok alv) : r ∉ alv.val := by
  obtain ⟨ep, -, -, hep, -⟩ := BeamcProofs.CertCheck.AliveStep.gc_alive h
  obtain ⟨nw, prev, e1, e2, hp, hnw, hal, -⟩ := gc_table h hep
  obtain rfl := UScalar.eq_of_val_eq he
  unfold certcheck_mach.path_check.gc_step_alive at hnw
  peel_bind hnw as b with hb
  have hb0 : b = false := by
    unfold certcheck_mach.path_check.bifcmp_step at hb
    simp only [lift, bind_ok] at hb
    split at hb
    · exact (Result.ok_injective hb).symm
    obtain ⟨ss, hidx, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
    obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
    have hcv : (UScalar.cast .Usize k).val = k.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have e3 : s.steps.val[(UScalar.cast .Usize k).val]? = some stp := by rw [hcv]; exact hstp
    have est : s.steps.val[(UScalar.cast .Usize k).val] = stp := by
      rw [List.getElem?_eq_getElem hlt] at e3; exact Option.some.inj e3
    rw [est, hk] at hb
    exact (Result.ok_injective hb).symm
  rw [hb0, if_neg (by simp)] at hnw
  peel_bind hnw as s1 with hs1
  have hs0 : s1.val = [] := by
    rw [← Result.ok_injective hs1]; first | rfl | simp [Std.Array.empty]
  intro hr
  rw [BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha] at hr
  rcases boundaryAlive_spec hnw r hr with ⟨-, kk, hkk, -⟩ | hx
  · obtain ⟨f, hf⟩ := hf
    rw [e1, hkk] at hf
    cases hf
  · rw [hs0] at hx; cases hx

/-- **ALIVE-LIVE at `B_BIFCMP`**: the new epoch's alive value nodes are the old one's. -/
theorem aliveVal_bifcmp {s : opt_verify.seg.Segment} {ar ar2 : Arena} {st st2 : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2))
    (hb : certcheck_mach.path_check.bifcmp_step s k = ok true) {ep : U32}
    (hep : ep.val + 1 = st.epoch.val) :
    ∀ u, AliveVal ar2 ps1 st2.epoch u → AliveVal ar ps ep u := by
  have hr := BeamcProofs.CertCheck.ResVal.tgtEvent_barRes h
  obtain ⟨nw, prev, rfl, rfl, hp, hnw, hal, hbars⟩ := gc_table h hep
  unfold certcheck_mach.path_check.gc_step_alive at hnw
  peel_bind hnw as b with hb'
  obtain rfl := Result.ok_injective (hb.symm.trans hb')
  rw [if_pos rfl] at hnw
  obtain rfl := Result.ok_injective hnw
  rintro u ⟨⟨alv, ha, x, hx, rfl⟩, hv, np⟩
  rw [BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha] at hx
  exact ⟨⟨prev, hp, x, hx, rfl⟩, hv, fun p =>
    np (BeamcProofs.CertCheck.PendPin.Pend.of_push hr.symm (by rw [hbars]; exact fun _ hb => hb) p)⟩

/-- An old leaf that is a value node of a later arena was alive as a value node before. -/
theorem aliveVal_of_prev {ar0 ar : Arena} {ps : certcheck_mach.path_check.P} {ep : U32}
    {prev : alloc.vec.Vec U32} (ai : AliveIn ar0 ps ep) (pre : ar0.nodes.val <+: ar.nodes.val)
    (hp : certcheck_mach.path_check.alive_at ps ep = ok prev) {u : U32} (hu : u ∈ prev.val) {k : U32}
    (hn : ar.nodes.val[u.val]? = some (.Val k)) : AliveVal ar0 ps ep u.val :=
  AliveVal.back ai pre ⟨⟨prev, hp, u, hu, rfl⟩, by rw [wVal hn]; rfl, (ai prev hp u hu).2⟩

theorem old_node {a b : Arena} (g : FreshGrow a b) (no : b.overflow = false) {i : Nat} {k : U32}
    (h : b.nodes.val[i]? = some (.Val k)) : a.nodes.val[i]? = some (.Val k) := by
  by_cases hi : i < a.nodes.val.length
  · have e := prefix_getElem? g.1 (List.getElem?_eq_getElem hi)
    rw [h] at e
    rw [List.getElem?_eq_getElem hi, e]
  · obtain ⟨f, hf⟩ := g.2.2 no i (by omega) _ h
    cases hf

/-- **ALIVE-LIVE at a collecting `Gc` step**: the new epoch's alive value nodes are in `GcLive`, the
live set after the collection, at `apply_gc`'s base `(ar1, st1)`. `old` is the walk's fact in the epoch
that closes (`EpochEnv.live`), `ai` LV's `AliveIn` there. -/
theorem aliveVal_gc {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {arO ar ar2 arF arE : Arena}
    {st st2 stF stE : MState} {kept : Slice opt_verify.seg.Loc} {room : U32}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor} {k}
    (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    (h : certcheck_mach.path_check.tgt_event arF s stF ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), arE, stE, ps1, cur2))
    (hb : certcheck_mach.path_check.bifcmp_step s k = ok false) (no : arF.overflow = false)
    (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena ar1) ad.val ∧ isFlagsLeaf ((wArena ar1)[ad.val]?) = false)
    (hc : Coh Zn R ar1 st1 E ρ φ) (nt : UnbLane ar1 st1 E) {ep : U32}
    (hep : ep.val + 1 = stF.epoch.val) (pre : arO.nodes.val <+: arF.nodes.val) (ai : AliveIn arO ps ep)
    (old : ∀ u, AliveVal arO ps ep u → E.live u) :
    ∀ u, AliveVal arE ps1 stE.epoch u → GcLiveAt en R roots ar1 E ρ u := by
  obtain ⟨nw, prev, rfl, rfl, hp, hnw, hal, -⟩ := gc_table h hep
  unfold certcheck_mach.path_check.gc_step_alive at hnw
  peel_bind hnw as b with hb'
  obtain rfl := Result.ok_injective (hb.symm.trans hb')
  rw [if_neg (by simp)] at hnw
  peel_bind hnw as s1 with hs1
  have hs0 : s1.val = [] := by
    rw [← Result.ok_injective hs1]; first | rfl | simp [Std.Array.empty]
  obtain ⟨sv, carry, v, ep', er, T, G, Z, Mv, Pa, C, -, -, est2, -, -, -, -, hcar, g12, hlen, hreg, -, -, -,
    -, -, -, hF⟩ := out
  -- the state after: the collected one, its registers plus at most a new `Fresh`
  have key : FreshGrow ar2 arE ∧ stE.mem = carry ∧ stE.unboxed = st1.unboxed ∧
      ∀ e ∈ stE.regs.val, e ∈ v.val ∨ ∃ k, arE.nodes.val[e.2.val]? = some (.Fresh k) := by
    rcases hF with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
    · subst est2
      exact ⟨⟨List.prefix_refl _, id, fun _ k hk nd hnd => by
        have := (List.getElem?_eq_some_iff.mp hnd).1; omega⟩, rfl, rfl, fun e he => .inl he⟩
    · obtain ⟨fg, em, eu, er'⟩ := regGet_only hg
      subst est2
      exact ⟨fg, em, eu, er' no⟩
  obtain ⟨g2F, emem, eub, eregs⟩ := key
  have no2 : ar2.overflow = false := by
    cases ho : ar2.overflow
    · rfl
    · rw [g2F.2.1 ho] at no; cases no
  have no1 : ar1.overflow = false := by
    cases ho : ar1.overflow
    · rfl
    · rw [g12.2.1 ho] at no2; cases no2
  rintro u ⟨⟨alv, ha, x, hx, rfl⟩, -, -⟩
  rw [BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha] at hx
  rcases boundaryAlive_spec hnw x hx with ⟨hxp, kk, hkk, hh⟩ | hx
  · have hxp' : x ∈ prev.val := by simpa [BeamcProofs.Ssa.deref_val] using hxp
    have hl : E.live x.val := old _ (aliveVal_of_prev ai pre hp hxp' hkk)
    have hk1 : ar1.nodes.val[x.val]? = some (.Val kk) := old_node g12 no2 (old_node g2F no hkk)
    rcases hh with hu | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · refine gcLiveAt_of_gcLive (unb_gcLive nt hk1 ?_ hl)
      unfold ubS at hu ⊢; rw [← eub]; exact hu
    · rcases eregs e he with he | ⟨f, hf⟩
      · obtain ⟨e0, he0, hok⟩ := regOK_of_mem hlen hreg he
        exact gcLiveAt_of_gcLive (reg_gcLive hc nt g12.1 no2 he0 hok hk1 hl)
      · rw [hkk] at hf; cases hf
    · rw [emem] at he
      exact carry_gcLiveAt hc no1 s8 slotTree no2 (hcar e he) hk1 hl
  · rw [hs0] at hx; cases hx

/-! ## Collecting barriers -/

set_option maxHeartbeats 1000000 in
/-- **The table an accepted collecting barrier pushes**, over the event's parts. -/
private theorem boundary_alive_ctx_slots (ar : Arena) (st : MState)
    (cs1 cs2 : alloc.vec.Vec U32) (prev res : Slice U32) :
    certcheck_mach.path_check.boundary_alive ar { st with ctx_slots := cs1 } prev res =
    certcheck_mach.path_check.boundary_alive ar { st with ctx_slots := cs2 } prev res := by
  have hb : ∀ out i,
      certcheck_mach.path_check.boundary_alive_loop0.body ar { st with ctx_slots := cs1 } prev out i =
      certcheck_mach.path_check.boundary_alive_loop0.body ar { st with ctx_slots := cs2 } prev out i := by
    intro out i; rfl
  simp only [certcheck_mach.path_check.boundary_alive, certcheck_mach.path_check.boundary_alive_loop0, hb]

theorem barrier_table {s : opt_verify.seg.Segment} {ar ar2 arOut : Arena} {st st2 stOut : MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 cur3 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), arOut, stOut, ps1, cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) {vals : alloc.vec.Vec U32} {ar1 : Arena}
    {res terms : alloc.vec.Vec U32} (bp : BarParts ar s st ps cur step vals ar1 res terms ar2 st2 cur3) :
    ∃ nw prev : alloc.vec.Vec U32, certcheck_mach.path_check.alive_at ps st.epoch = ok prev ∧
      certcheck_mach.path_check.boundary_alive arOut stOut (alloc.vec.Vec.deref prev)
        (alloc.vec.Vec.deref res) = ok nw ∧
      ar2.nodes.val <+: arOut.nodes.val ∧
      stOut.epoch = st2.epoch ∧ stOut.unboxed = st2.unboxed ∧
      stOut.regs = st2.regs ∧ stOut.mem = st2.mem ∧
      ps1.alive.val = ps.alive.val ++ [(stOut.epoch, nw)] := by
  obtain ⟨-, -, -, ⟨st1_bp, hfb, cs_bp, rfl⟩, i0, ss0, nres0, t0, hi0, hss0, hn0, h00, hv0, h10, hbt0⟩ := bp
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i with hi
  obtain rfl := Result.ok_injective (hi.symm.trans hi0)
  peel_bind h as ss with hss
  obtain rfl := Result.ok_injective (hss.symm.trans hss0)
  peel_bind h as nres with hn
  obtain rfl := Result.ok_injective (hn.symm.trans hn0)
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps, vsd, vals'⟩ with h0
  obtain rfl := Result.ok_injective (h0.symm.trans h00)
  simp only at hv0
  subst hv0
  have k := loop0_log h0
  simp only at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1', res'⟩ with h1
  have e1 := Result.ok_injective (h1.symm.trans h10)
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  change (Std.bind _ _) = _ at h
  peel_bind h as prev with hprev
  have hpv : certcheck_mach.path_check.alive_at ps st.epoch = ok prev := by
    rw [← hprev]; exact (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).symm
  change (Std.bind _ _) = _ at h
  peel_bind h as terms' with hbt
  obtain rfl := Result.ok_injective (hbt.symm.trans hbt0)
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
  have ef := Result.ok_injective (hf.symm.trans hfb)
  simp only [Prod.mk.injEq] at ef
  obtain ⟨hb, rfl, rfl, rfl⟩ := ef
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨hne, h⟩
  · subst hb
    peel_bind h as st1' with hrec
    obtain ⟨cs', rfl⟩ := BeamcProofs.CertCheck.TgtBarrier.record_ctx_slots_eq hrec
    peel_bind h as ⟨ar4, st2', psAsp⟩ with hasp
    obtain ⟨hpreAsp, -, ⟨tsA, tgA, szA, hst2A⟩, ws, hpsAsp⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    peel_bind h as L
    peel_bind h as v13
    peel_bind h
    peel_bind h as b1 with hb1
    obtain rfl := Result.ok_injective (hb1.symm.trans hcol)
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨hne, -⟩
    · peel_bind h as l1'
      peel_bind h as now with hnow
      peel_bind h as v12 with h12
      peel_bind h as v16 with h16
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      refine ⟨now, prev, hpv, hnow, hpreAsp, by rw [hst2A], by rw [hst2A], by rw [hst2A], by rw [hst2A],
        by simpa [hpsAsp] using push_val h12⟩
    · exact absurd rfl hne
  · exact absurd hb hne

/-- **ALIVE-LIVE at a collecting barrier**: the new epoch's alive value nodes are in `BarLive`, the live
set after it, at the boundary's base `(arB, stB)`. `resHeld` is BAR-RES-HELD
(`BarrierSorted.results_has''`), `valsVal` BAR-TERMS-FRESH (`PendFreeStart.valsVal_at`); `old` and `ai` as in `aliveVal_gc`. -/
theorem aliveVal_barrier {lits : certcheck_word.Lits} {s : opt_verify.seg.Segment} {ar ar2 arOut : Arena}
    {st st1 st2 stOut : MState} {ps ps1 : certcheck_mach.path_check.P} {cur cur2 cur3 : certcheck_mach.Cursor}
    {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), arOut, stOut, ps1, cur2))
    (hcol : certcheck_mach.barrier_collects op = ok true) {vals : alloc.vec.Vec U32} {arR : Arena}
    {res terms : alloc.vec.Vec U32} (bp : BarParts ar s st ps cur step vals arR res terms ar2 st2 cur3)
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite} {c : alloc.vec.Vec (U32 × U8 × U32)}
    {arA : Arena} {stA stN : MState} {v : alloc.vec.Vec U32} {st3 : MState} {arB : Arena} {stB : MState}
    (run : FinishRun s arR st step (alloc.vec.Vec.deref res) (alloc.vec.Vec.deref terms) ar2 st1 stp ws c
      arA stA stN v st3)
    (hcs : ∃ cs, st2 = { st1 with ctx_slots := cs })
    (out : BoundaryOut R lits arR st roots saved true c true arB stB arA stA)
    (no : ar2.overflow = false) (s8 : Slots8 roots)
    (slotTree : ∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val →
      MachTree (wArena arB) ad.val ∧ isFlagsLeaf ((wArena arB)[ad.val]?) = false)
    (hc : Coh Zn R arB stB E ρ φ) (nt : UnbLane arB stB E)
    (valsVal : ∀ t ∈ vals.val, (∃ k, ar.nodes.val[t.val]? = some (.Val k)) ∨
      ∃ k, ar.nodes.val[t.val]? = some (.Fresh k))
    (resHeld : ∀ y ∈ res.val, ∃ p, BarPlace.Has (wArena arB) st2 p y.val)
    (pre : ar.nodes.val <+: ar2.nodes.val) (ai : AliveIn ar ps st.epoch)
    (old : ∀ u, AliveVal ar ps st.epoch u → E.live u) :
    ∀ u, AliveVal ar2 ps1 st2.epoch u → BarLive R roots (alloc.vec.Vec.deref res) arB st2 E ρ u := by
  obtain ⟨nw, prev, hp, hnw, hpreOut, hepO, hubO, hregsO, hmemO, hal⟩ := barrier_table h hcol bp
  obtain ⟨cs, rfl⟩ := hcs
  obtain ⟨-, -, hst2, -, wi, ⟨v1, -, est'⟩, wlen, wall, -, -, -, mr⟩ := run
  obtain ⟨vv, T, G, Z, Mv, Pa, C, hstA, -, ch, -, -, hcar0, g12, hlen, hreg, -⟩ := out
  have hcar := hcar0 rfl
  obtain ⟨Tnk, -, -, hne2⟩ := hst2
  obtain ⟨ie, ve, -, -, est2⟩ := FinishBarrier.new_epoch_eq hne2
  obtain ⟨fg2, est3, -, -, hregs⟩ := wi
  have noA : arA.overflow = false := by
    cases ho : arA.overflow
    · rfl
    · rw [fg2.2.1 ho] at no; cases no
  have noB : arB.overflow = false := by
    cases ho : arB.overflow
    · rfl
    · rw [g12.2.1 ho] at noA; cases noA
  have mem' : st1.mem.val = c.val ++ FinishBarrier.memWrites ws.val := by rw [est']; exact mr.mem
  have ub' : st1.unboxed = stB.unboxed := by rw [est', est3, est2, hstA]
  have regs' : st1.regs = st3.regs := by rw [est']
  have old_at : ∀ {i : Nat} {k : U32}, ar2.nodes.val[i]? = some (.Val k) →
      arB.nodes.val[i]? = some (.Val k) := fun h => old_node g12 noA (old_node fg2 no h)
  rintro u ⟨⟨alv, ha, x, hx, rfl⟩, hv, -⟩
  rw [← hepO] at ha
  have heq : alv = nw := BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha
  rw [heq] at hx
  rcases boundaryAlive_spec hnw x hx with ⟨hxp, kk, hkk, hh⟩ | hx
  · have hxp' : x ∈ prev.val := by simpa [BeamcProofs.Ssa.deref_val] using hxp
    have hlt2 : x.val < ar2.nodes.val.length := lt_of_lt_of_le (ai prev hp x hxp').1 pre.length_le
    have hkk2 : ar2.nodes.val[x.val]? = some (.Val kk) := by
      obtain ⟨tl, htl⟩ := hpreOut
      rw [← htl, List.getElem?_append_left hlt2] at hkk
      exact hkk
    have hl : E.live x.val := old _ (aliveVal_of_prev ai pre hp hxp' hkk2)
    have hkB := old_at hkk2
    rcases hh with hu | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · refine .inl (unb_gcLive nt hkB ?_ hl)
      unfold ubS at hu ⊢
      rw [hubO] at hu
      rw [← ub']; exact hu
    · rw [hregsO] at he
      have hr : RegHolds st3 e.1.val e.2.val := ⟨e, by rw [← regs']; exact he, rfl, rfl⟩
      rcases hregs _ _ hr with ⟨⟨e', he', h1, h2⟩, -⟩ | ⟨j, -, hj, -, ⟨hne, hy⟩ | ⟨-, hlo | ho⟩⟩
      · have hev : e' ∈ vv.val := by
          have he'' : e' ∈ stN.regs.val := he'
          rw [est2, hstA] at he''; exact he''
        obtain ⟨e0, he0, hok⟩ := regOK_of_mem hlen hreg hev
        have h2' : e'.2 = e.2 := UScalar.eq_of_val_eq h2
        have := reg_gcLive (R := R) (ρ := ρ) (φ := φ) hc nt g12.1 noA he0 hok
          (by rw [h2']; exact hkB) (by rw [h2']; exact hl)
        rw [h2'] at this
        exact .inl this
      · have hj' : j < stp.writes.val.length := by rw [← wlen]; exact hj
        have hm := (wall j hj hj').2.2 hne
        rw [← (UScalar.eq_of_val_eq hy : e.2 = ws.val[j].val)] at hm
        exact .inr ⟨_, BarPlace.Has.of_reg he, ⟨_, hm, rfl⟩, kk, wVal hkB⟩
      · have h1 := (List.getElem?_eq_some_iff.mp hkB).1
        have h2 := g12.1.length_le
        omega
      · rw [no] at ho; cases ho
    · rw [hmemO] at he
      rw [mem'] at he
      rcases List.mem_append.mp he with he | he
      · exact .inl (carry_gcLive hc noB s8 slotTree (by cases h : arA.overflow; rfl; rw [fg2.2.1 h] at no; cases no) (hcar e he) hkB hl)
      · have hm := (mr.vals e he).2.2
        obtain ⟨p, hp⟩ := resHeld e.2.2 (by simpa [BeamcProofs.Ssa.deref_val] using hm)
        exact .inr ⟨p, hp, ⟨_, hm, rfl⟩, kk, wVal hkB⟩
  · -- a result: a paired `Val`, held at a place
    have hx' : x ∈ res.val := by simpa [BeamcProofs.Ssa.deref_val] using hx
    obtain ⟨p, hp⟩ := resHeld x hx'
    -- a value node among the results is a `Val` leaf
    have pB : arR.nodes.val <+: arB.nodes.val := ch.1.1.1
    have pR : arR.nodes.val <+: ar2.nodes.val := (pB.trans g12.1).trans fg2.1
    have noR : arR.overflow = false := by
      cases ho : arR.overflow
      · rfl
      · rw [ch.1.1.2 ho] at noB; cases noB
    obtain ⟨kk, hkk⟩ : ∃ kk, ar2.nodes.val[x.val]? = some (.Val kk) := by
      obtain ⟨p0, -, fr, mem⟩ := bp.2.1
      rcases mem x hx' with hm | hnew
      · rcases valsVal _ hm with ⟨kk, hk⟩ | ⟨f, hf⟩
        · exact ⟨kk, prefix_getElem? (p0.trans pR) hk⟩
        · have hn := prefix_getElem? (p0.trans pR) hf
          rw [BeamcProofs.CertCheck.SegStep.wArena_plain hn (by simp [decodeLeaf])] at hv
          simp [ofExtracted, isValueNode] at hv
      · obtain ⟨lo, hi⟩ := hnew noR
        obtain ⟨f, hf⟩ := fr noR _ _ lo (List.getElem?_eq_getElem hi)
        have hn := prefix_getElem? pR (List.getElem?_eq_getElem hi)
        rw [hf] at hn
        rw [BeamcProofs.CertCheck.SegStep.wArena_plain hn (by simp [decodeLeaf])] at hv
        simp [ofExtracted, isValueNode] at hv
    exact .inr ⟨p, hp, ⟨_, hx, rfl⟩, kk, wVal (old_at hkk)⟩

end BeamcProofs.CertCheck.AliveCollect
