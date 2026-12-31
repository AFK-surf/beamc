import BeamcProofs.CertCheck.PendFree
import BeamcProofs.CertCheck.AliveCollect
import BeamcProofs.CertCheck.HomesSp

/-!
# A collection keeps the pending results out of the state (PEND-FREE at a `Gc` step; LV)

`cov_gcOut`: if the nodes the state names before a collection reach only `L` value nodes, so do those after:
a collected state names old nodes, new `Fresh` nodes, entry words, and the addresses of root slots and CSR
homes, which are stack addresses. With `L` the nodes that are no pending result, it gives `PendOK` at the
collection (`pendOK_gcOut`) and `PendFree` after it (`pendFree_gcOut`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PendCollect

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.LiveStep (ReachL reachL_leaf)
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.HomesSp (SpTerm SpAddrNode)
open BeamcProofs.CertCheck.ApplyGcSpec (GcOut)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)

/-- A stack address reaches no value node. -/
theorem rl_spTerm {L : Nat → Prop} {ar : Arena} {x : Nat} (h : SpTerm (wArena ar) x) : RL L ar x := by
  intro T g _ _ _ y hy hv
  obtain ⟨w, hw, hs⟩ := SpTerm.up (wArena_prefix g.1) h y hy
  rw [hw] at hv
  cases w <;> simp_all [SpAddrNode, isValueNode]

/-- An entry word reaches no value node. -/
theorem rl_csr {L : Nat → Prop} {ar : Arena} {x : Nat} {k : U8}
    (h : (wArena ar)[x]? = some (.Csr k)) : RL L ar x := by
  intro T g _ _ _
  exact reachL_leaf (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix g.1) h)
    (by simp [isValueNode]) (by simp [kidsW])

/-- `reg_get` changes the register table only. -/
theorem regGet_regs {ar ar' : Arena} {st st' : MState} {r x : U32}
    (h : certcheck_mach.reg_get ar st r = ok (x, ar', st')) : ∃ v, st' = { st with regs := v } := by
  have ins : ∀ (i : Usize), (do
        let (x, ar1) ← ssa_sym.sym.Arena.impl.fresh ar
        let v ← certcheck_word.insert_pair st.regs i (r, x)
        ok (x, ar1, { st with regs := v })) = ok (x, ar', st') → ∃ v, st' = { st with regs := v } := by
    intro i h
    peel_bind h as ⟨x1, a1⟩
    peel_bind h as v
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact ⟨v, e.2.2.symm⟩
  unfold certcheck_mach.reg_get at h
  peel_bind h as i
  try dsimp only at h
  split at h
  · obtain ⟨⟨k, v⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if k = r then _ else _) = _ at h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      exact ⟨st.regs, e.2.2.symm⟩
    · exact ins i h
  · exact ins i h

variable {R : Reads} {lits : certcheck_word.Lits} {ar : Arena} {st : MState}
  {roots kept : Slice opt_verify.seg.Loc} {room : U32} {en : Bool} {saved : Slice opt_verify.seg.Loc}
  {ar1 ar2 arF : Arena} {st1 st2 stF : MState}

set_option maxHeartbeats 1000000 in
/-- **The cover after a collection**, at the collected state and at `apply_gc`'s result. `homes`: the CSR
homes are stack addresses (`HomesSp.homesSp_of_inv`). -/
theorem cov_gcOut (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    {L : Nat → Prop} (homes : ar1.overflow = false → ∀ r a, (r, a) ∈ st1.csr_homes.val →
      SpTerm (wArena ar1) a.val) (hMv : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val)
    (c : Cov L ar1 st1) : Cov L ar2 st2 ∧ Cov L arF stF := by
  obtain ⟨sv, carry, v, ep, er, T, G, Z, Mv, Pa, C, -, -, rfl, ⟨-, hrec⟩, -, -, -, hcar, g12, hlen, hreg, hG, hT, -, -, her,
    -, fin⟩ := out
  have g2 : Grows ar1 ar2 := ⟨g12.1, g12.2.1⟩
  -- a node the collected state names, in a later arena
  have reg : ∀ e ∈ v.val, RL L ar2 e.2.val := by
    intro e he T' g no sm wf
    have no2 := ovf_of_grows g no
    obtain ⟨e0, he0, -, hok⟩ := BeamcProofs.CertCheck.WalkGcStep.regOK_of_mem hlen hreg he
    rcases hok with ⟨eq, -⟩ | hf
    · rw [eq]
      exact c _ (.inl (.inl ⟨e0, he0, rfl⟩)) T' (grows_trans g2 g) no sm wf
    · obtain ⟨-, k, hk⟩ := hf no2
      exact rl_fresh hk T' g no sm wf
  have mem : ∀ e ∈ carry.val, RL L ar2 e.1.val ∧ RL L ar2 e.2.2.val := by
    intro e he
    refine ⟨fun T' g no sm wf => ?_, fun T' g no sm wf => ?_⟩ <;>
      (have no1 := ovf_of_grows (grows_trans g2 g) no)
    · rcases hcar e he with hr | ⟨-, -, ⟨r, hr, hne, -⟩, -⟩ | hcx | ⟨-, ⟨-, hsp⟩, -⟩
      · exact rl_spTerm hr.1.2 T' (grows_trans g2 g) no sm wf
      · obtain ⟨r', hm⟩ := BeamcProofs.CertCheck.ApplyGc.csr_home_slot_mem hr hne
        exact rl_spTerm (homes no1 r' _ hm) T' (grows_trans g2 g) no sm wf
      · have rl_noVal : ∀ {x : Nat},
            BeamcProofs.CertCheck.Collect.Stable (wArena ar1) st1.epoch.val (BeamcProofs.CertCheck.ApplyGc.ubS st1) x →
            (∀ y w, BeamcProofs.CertCheck.Live.Reaches (wArena ar1) x y → (wArena ar1)[y]? = some w → isValueNode w = false) →
            RL L ar2 x := by
          intro x hst hnv T'' g'' _ _ _ y hy hv
          have pre : wArena ar1 <+: wArena T'' := wArena_prefix (grows_trans g2 g'').1
          have lift_get : ∀ {b : Nat} {w}, (wArena ar1)[b]? = some w → (wArena T'')[b]? = some w := by
            intro b w hw
            obtain ⟨hbl, hbw⟩ := List.getElem?_eq_some_iff.mp hw
            rw [List.getElem?_eq_getElem (lt_of_lt_of_le hbl pre.length_le), ← pre.getElem hbl]
            exact congrArg some hbw
          have hy1 : BeamcProofs.CertCheck.Live.Reaches (wArena ar1) x y := by
            clear hv
            induction hy with
            | refl => exact .refl
            | @tail b c _ hbc ih =>
              obtain ⟨w, hw, -, -, -, -⟩ := hst b ih
              obtain ⟨w', hw', hvn, hmem⟩ := hbc
              have heq := lift_get hw
              rw [heq] at hw'; cases Option.some.inj hw'
              exact ih.tail ⟨w, hw, hvn, hmem⟩
          obtain ⟨w, hw, -, -, -, -⟩ := hst y hy1
          rw [lift_get hw] at hv
          simp [hnv y w hy1 hw] at hv
        exact rl_noVal hcx.2.2.2.2.1 hcx.2.2.2.2.2.1 T' g no sm wf
      · exact rl_spTerm hsp T' (grows_trans g2 g) no sm wf
    · rcases hcar e he with hr | ⟨-, -, ⟨r, -, -, hn⟩, -⟩ | hcx | ⟨-, -, -, -, hfr⟩
      · obtain ⟨e', he', eq, -⟩ := hr.2.2.1 no1
        rw [← eq]
        exact c _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))) T' (grows_trans g2 g) no sm wf
      · exact rl_csr (hn no1) T' (grows_trans g2 g) no sm wf
      · obtain ⟨e', he', eq⟩ := hcx.2.2.2.1 no1
        rw [← eq]
        exact c _ (.inl (.inr (.inl ⟨e', he', .inr rfl⟩))) T' (grows_trans g2 g) no sm wf
      · obtain ⟨-, -, f, hf⟩ := hfr (ovf_of_grows g no)
        exact rl_fresh hf T' g no sm wf
  have moved_fresh : ∀ {ep' w0 x : U32}, ep'.val = st1.epoch.val + 1 → (ep', w0, x) ∈ Mv.val →
      RL L ar2 x.val := by
    intro ep' w0 x hep' hm T' g no sm wf
    have no2 := ovf_of_grows g no
    obtain ⟨-, nw, hnw, hall⟩ := hrec
    have hmnw : (ep', w0, x) ∈ nw := by
      rw [hnw] at hm
      rcases List.mem_append.mp hm with h0 | h1
      · have hle0 := hMv _ h0; dsimp only at hle0; omega
      · exact h1
    rcases hall _ hmnw with ⟨-, hne, j, hj, hj', h2B, h2v, -⟩ | ⟨-, hsq⟩
    · dsimp only at h2B h2v
      rcases (hreg j hj hj').2 with ⟨heq, -⟩ | hf
      · exact absurd (by rw [← h2B, ← heq, h2v]) hne
      · obtain ⟨-, k, hk⟩ := hf no2
        rw [← h2v]; exact rl_fresh hk T' g no sm wf
    · obtain ⟨u, -, -, hcmem⟩ := hsq.2.2.2
      exact (mem _ hcmem).2 T' g no sm wf
  have tag : ∀ e ∈ G.val, RL L ar2 e.1.val := fun e he => by
    rcases hG e he with ⟨he', -⟩ | ⟨ep', w0, sz, hep', hm, -, -⟩
    · exact (c _ (.inl (.inr (.inr (.inl ⟨e, he', rfl⟩))))).mono g2
    · exact moved_fresh hep' hm
  have trm : ∀ t ∈ T.val, RL L ar2 t.val := fun t ht => by
    rcases hT t ht with ⟨ht', -⟩ | ⟨ep', w0, tag0, sz0, hep', hm, -⟩
    · exact (c _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht', rfl⟩)))))).mono g2
    · exact moved_fresh hep' hm
  have all : ∀ (arE : Arena) (rs : alloc.vec.Vec (U32 × U32)) (h0 : U32) (rm : I64), Grows ar2 arE →
      (arE.overflow = false → ∀ e ∈ rs.val, e ∈ v.val ∨ ∃ k, arE.nodes.val[e.2.val]? = some (.Fresh k)) →
      Cov L arE { BeamcProofs.CertCheck.ApplyGcSpec.gcState st1 v carry ep er T G Z Mv Pa C with
        regs := rs, heap0 := h0, room := rm } := by
    intro arE rs h0 rm g hrs x hx T' g' no sm wf
    rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, rfl | rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, -⟩
    · rcases hrs (ovf_of_grows g' no) e he with hv | ⟨k, hk⟩
      · exact reg e hv T' (grows_trans g g') no sm wf
      · exact rl_fresh hk T' g' no sm wf
    · exact (mem e he).1 T' (grows_trans g g') no sm wf
    · exact (mem e he).2 T' (grows_trans g g') no sm wf
    · exact tag e he T' (grows_trans g g') no sm wf
    · exact reg e (by rw [← her]; exact he) T' (grows_trans g g') no sm wf
    · exact trm t ht T' (grows_trans g g') no sm wf
    · exact absurd rfl hne
  have c2 : Cov L ar2 (BeamcProofs.CertCheck.ApplyGcSpec.gcState st1 v carry ep er T G Z Mv Pa C) :=
    all ar2 v _ _ (BeamcProofs.CertCheck.AddSound.grows_refl _) (fun _ e he => .inl he)
  refine ⟨c2, ?_⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨-, -, i6, st4, hg, -, rfl⟩
  · exact c2
  · obtain ⟨fg, -, -, hrs⟩ := BeamcProofs.CertCheck.AliveCollect.regGet_only hg
    obtain ⟨rs, rfl⟩ := regGet_regs hg
    exact all arF rs _ _ ⟨fg.1, fg.2.1⟩ hrs

/-- **`PendOK` at a collection step, and `PendFree` after it**, from `PendFree` before. -/
theorem pend_gcOut (out : GcOut R lits ar st roots kept room en saved ar1 st1 ar2 st2 arF stF)
    {ps : certcheck_mach.path_check.P} (fa : BeamcProofs.CertCheck.Walk.Facts arF)
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st))
    {arH : Arena} (hom : BeamcProofs.CertCheck.HomesSp.HomesInv arH (ar, st)) (pf : PendFree ps lits (ar, st))
    (hcs : ∀ b ∈ st2.ctx_slots.val, (∃ k, ar.nodes.val[b.val]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) →
      ¬ Pend ps b.val)
    (pendVal : ∀ y, Pend ps y → (∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
      ∃ j, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j))
    (hMv : ∀ m ∈ st1.moved.val, m.1.val ≤ st1.epoch.val) :
    BeamcProofs.CertCheck.WalkGcStep.PendOK (Pend ps) lits ar1 st1 st2 ∧ PendFree ps lits (arF, stF) := by
  have hom1 := (BeamcProofs.CertCheck.HomesSp.homesInv_gc out hom).1
  have c1 : Cov (fun i => ¬ Pend ps i) ar1 st1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨-, cov⟩, -⟩ := out
    exact (cov _ (fun _ => ba) pf.1).2
  have gr : Grows ar ar1 ∧ Grows ar1 ar2 ∧ Grows ar2 arF := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ch, -, -, -, g12, -, -, -, -, -, -, -, -, fin⟩ := out
    refine ⟨ch.1.1, ⟨g12.1, g12.2.1⟩, ?_⟩
    rcases fin with ⟨rfl, -⟩ | ⟨-, -, i6, st4, hg, -, -⟩
    · exact BeamcProofs.CertCheck.AddSound.grows_refl _
    · exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).1.1
  obtain ⟨g01, g12, g2F⟩ := gr
  obtain ⟨c2, cF⟩ := cov_gcOut out (fun no => BeamcProofs.CertCheck.HomesSp.homesSp_of_inv hom1 no) hMv c1
  have fa2 : BeamcProofs.CertCheck.Walk.Facts ar2 :=
    BeamcProofs.CertCheck.Walk.facts_back' (a := (ar2, st)) (b := (arF, st)) g2F fa
  have fa1 : BeamcProofs.CertCheck.Walk.Facts ar1 :=
    BeamcProofs.CertCheck.Walk.facts_back' (a := (ar1, st)) (b := (ar2, st)) g12 fa2
  have lr : LitsRL (fun i => ¬ Pend ps i) ar1 lits := fun p hp => (pf.2.1 p hp).mono g01
  refine ⟨fun y hy => ?_, cF, fun p hp => (lr p hp).mono (grows_trans g12 g2F),
    fun q hq => (pf.2.2 q hq).mono (grows_trans g01 (grows_trans g12 g2F))⟩
  rcases pendVal y hy with ⟨k, hk⟩ | ⟨j, hj⟩
  · have hk1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? g01.1 hk
    have hv1 := BeamcProofs.CertCheck.PendFree.val_isValue hk1
    have hv2 := BeamcProofs.CertCheck.PendFree.val_isValue
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? g12.1 hk1)
    refine ⟨.inl ⟨k, hk1⟩, fun _ => ⟨fun hs => ?_, fun hs => ?_, fun b hb h => hcs b hb (h ▸ ⟨k, hk⟩) (h ▸ hy), fun p hp hr => ?_⟩⟩
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (c1 y hs) fa1.2.2.1 fa1.2.2.2.1 fa1.1 y .refl hv1 hy
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (c2 y hs) fa2.2.2.1 fa2.2.2.2.1 fa2.1 y .refl hv2 hy
    · exact BeamcProofs.CertCheck.PendFree.reachL_here (lr p hp) fa1.2.2.1 fa1.2.2.2.1 fa1.1 y hr hv1 hy
  · have hj1 := BeamcProofs.CertCheck.AddSound.prefix_getElem? g01.1 hj
    exact ⟨.inr ⟨j, hj1⟩, fun ⟨_, hk1⟩ => by rw [hj1] at hk1; cases hk1⟩

end BeamcProofs.CertCheck.PendCollect
