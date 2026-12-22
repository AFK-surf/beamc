import BeamcProofs.CertCheck.Walk

/-!
# Arena growth keeps coherence

`cohAt_sstep`: a move with fresh bookkeeping keeps `CohAt`. `cohAt_grow`: arena growth with the
state fixed keeps `CohAt` (`paired_results` and the like). `cohGrow_env`: the same with the
environment named, an extension that keeps the old value nodes and CSR words (`Extend.Ex`).
-/

namespace BeamcProofs.CertCheck.CohGrow

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk

variable {lits : certcheck_word.Lits}
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
open BeamcProofs.CertCheck.Extend (NoNewVal)

variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : Nat → Option BeamcProofs.Sim.Memory}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}

/-- **A move with fresh bookkeeping keeps `CohAt`.** -/
theorem cohAt_sstep (R : Reads) {ar ar' : Arena} {st st' : MState}
    (ss : SStep (ar, st) (ar', st')) (c : CohAt Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAt Zn R hv cm ma vn pin lits (ar', st') := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, opq, cv, lt, ll, vw, ci, ecm, ema, evn, pn⟩ := c
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  obtain ⟨ba', -⟩ := ss.2 ba no
  obtain ⟨E', ρ', φ', hc', opq', hma, hvw, ρold, hl, hkp, hci, hcm⟩ :=
    cohMove R hc ba bm rb ss wf fu opq no sm nnv
  have cv' := BeamcProofs.CertCheck.LiveWalk.cov_sstep (fun _ => ba) ss cv
  exact ⟨ba', belowM_mono ss.1 bm, regionBelow_mono ss.1 rb,
    fun p hp => lt_of_lt_of_le (lb p hp) ss.1.1.1.length_le, E', ρ', φ', hc', opq', cv'.monoL hl,
    lt.extend lb ρold, fun p hp => ((ll p hp).mono ss.1.1).monoL hl, hvw ▸ vw, hci ci, hcm.trans ecm, hma.trans ema, hkp.1.trans evn, pn.mono ss.1.1.1.length_le ρold⟩

/-- **Arena growth with the state fixed keeps `CohAt`** (`paired_results` and the like). -/
theorem cohAt_grow (R : Reads) {ar ar' : Arena} {st : MState} (c : CohAt Zn R hv cm ma vn pin lits (ar, st))
    (g : Grow (ar, st) (ar', st)) (fa : Facts ar') (nnv : NoNewVal (wArena ar) (wArena ar')) :
    CohAt Zn R hv cm ma vn pin lits (ar', st) :=
  cohAt_sstep R (sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows g) rfl) c fa nnv

/-- **The same with the environment named**: an extension of `E` that keeps the value nodes and
the CSR words `E` has on the old nodes (`Extend.Ex`). -/
theorem cohGrow_env (R : Reads) {ar ar' : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (opq : BeamcProofs.CertCheck.Extend.OpqFree E) (ia : InArena (ar, st)) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (hnv : ∀ i w, ar.nodes.val.length ≤ i → (wArena ar')[i]? = some w → isValueNode w = true →
      ∃ t v, E.valNode i = some (t, v) ∧
        BeamcProofs.Sim.LaneRepr E.view t (moveWord R ar.nodes.val.length st i) v) :
    ∃ E' ρ' φ', Coh Zn R ar' st E' ρ' φ' ∧ BeamcProofs.CertCheck.Extend.OpqFree E' ∧
      E'.memAt = E.memAt ∧ E'.view = E.view ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ (∀ i, E.live i → E'.live i) ∧
      (∀ i, i < ar.nodes.val.length → E'.valNode i = E.valNode i) ∧
      (∀ k v, E.csr k = some v → E'.csr k = some v) := by
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have ss : SStep (ar, st) (ar', st) :=
    sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st) g) rfl
  obtain ⟨h1, h2, h3, h3v, h4, h5⟩ := cohMove_ex R hc ia.1 ia.2.1 ia.2.2 ss wf fu opq no sm hnv
  refine ⟨_, _, _, h1, h2, h3, h3v, h4, h5, fun i hi => ?_, fun k v hk => ?_⟩
  · simp [BeamcProofs.CertCheck.Extend.Ex, hi]
  · simp [BeamcProofs.CertCheck.Extend.Ex, hk]

/-- **Growth whose new nodes stay dead** (the start's `paired_results`: the paired barrier results
are interned before the walk, their values defined only when the barrier finishes): with every
live node old (`hlb`), the extension keeps `E.live`, `E.valNode`, `E.csr` and `E.view`, and no new
value node needs a meaning yet. -/
theorem cohGrow_dead (R : Reads) {ar ar' : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (opq : BeamcProofs.CertCheck.Extend.OpqFree E) (ia : InArena (ar, st)) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (hlb : ∀ i, E.live i → i < ar.nodes.val.length) :
    ∃ E' ρ' φ', Coh Zn R ar' st E' ρ' φ' ∧ BeamcProofs.CertCheck.Extend.OpqFree E' ∧
      E'.memAt = E.memAt ∧
      (∀ x, x < ar.nodes.val.length → ρ' x = ρ x) ∧ E'.live = E.live ∧
      E'.valNode = E.valNode ∧ (∀ k v, E.csr k = some v → E'.csr k = some v) ∧
      E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧ E'.view = E.view ∧
      BeamcProofs.CertCheck.Extend.KeepsSyms E E' := by
  obtain ⟨wf, fu, no, sm, -⟩ := fa
  have ss : SStep (ar, st) (ar', st) :=
    sstep_same (BeamcProofs.CertCheck.Rebuild.step_of_grows (st := st) g) rfl
  obtain ⟨h1, h2, h3, h3v, h4, -⟩ := cohMove_exL R hc ia.1 ia.2.1 ia.2.2 ss wf fu opq no sm E.live
    (fun _ h => h) (fun _ h _ => h) (fun i _ hl hi => absurd (hlb i hl) (by omega))
  exact ⟨_, _, _, h1, h2, h3, h4, rfl, rfl, fun k v hk => by
    simp [BeamcProofs.CertCheck.Extend.Ex, hk], rfl, rfl, h3v, rfl, rfl, rfl,
    fun _ _ h => by simp [BeamcProofs.CertCheck.Extend.Ex, h],
    fun _ _ h => by simp [BeamcProofs.CertCheck.Extend.Ex, h],
    fun _ _ h => by simp [BeamcProofs.CertCheck.Extend.Ex, h]⟩

end BeamcProofs.CertCheck.CohGrow
