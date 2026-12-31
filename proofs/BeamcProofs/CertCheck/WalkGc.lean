import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.Collect

/-!
# A collection keeps `CohAt` (with the cover)

`cohAt_collect`: `Collect.cohCollect` with the new live set `live'`, and the cover for it: every
node the new state names is GC-stable (it reaches no value node), a live root value node, or a
`Fresh` (P1's (A) / (R) rules, 12-14).
-/

namespace BeamcProofs.CertCheck.WalkGc
variable {ub : Nat → Bool}

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.SegStep (BelowM)
variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}

/-- The unboxed value nodes `x` reaches are in `L` (GC-STABLE-UNBOXED: a GC-stable node may
reach them). -/
def UnbLive (A : WArena) (ub : Nat → Bool) (L : Nat → Prop) (x : Nat) : Prop :=
  ∀ y w, Reaches A x y → A[y]? = some w → unbVal ub w = true → L y

/-- A GC-stable old node reaches no value node but unboxed ones, in any later well-formed arena. -/
theorem rl_stable {L : Nat → Prop} {ar ar' : Arena} {ep x : Nat}
    (pre : ar.nodes.val <+: ar'.nodes.val) (h : Stable (wArena ar) ep ub x)
    (hl : UnbLive (wArena ar) ub L x) : RL L ar' x := by
  intro T g _ _ wf y hy hv
  have preW : wArena ar <+: wArena T := wArena_prefix (pre.trans g.1)
  obtain ⟨w0, hw0, -, -, -, -⟩ := h x .refl
  have hx : x < (wArena ar).length := (List.getElem?_eq_some_iff.mp hw0).1
  have hy0 := Reaches.down preW wf hx hy
  obtain ⟨w, hw, nv, -, -, -⟩ := h y hy0
  have hyl : y < (wArena ar).length := (List.getElem?_eq_some_iff.mp hw).1
  rw [BeamcProofs.CertCheck.Extend.old_at preW hyl, hw] at hv
  rcases nv with nv | nu
  · simp [nv] at hv
  · exact hl y w hy0 hw nu

/-- A value node reaches only itself. -/
theorem rl_value {L : Nat → Prop} {ar : Arena} {x : Nat} {w : WNode}
    (hw : (wArena ar)[x]? = some w) (hv : isValueNode w = true) (hl : L x) : RL L ar x := by
  intro T g _ _ _ y hy _
  have hwT : (wArena T)[x]? = some w :=
    BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix g.1) hw
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w', hw', nv, -⟩, -⟩
  · exact hl
  · rw [hwT] at hw'; cases hw'; rw [hv] at nv; cases nv

/-- **The cover after a collection.** -/
theorem cov_collect {ar ar' : Arena} {st' : MState} {live' : Nat → Prop} {ep : Nat}
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (h : ∀ x, StateNodeF st' x → (Stable (wArena ar) ep ub x ∧ UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k)) :
    Cov live' ar' st' := by
  intro x hx
  rcases h x hx with ⟨hs, hu⟩ | ⟨w, hw, (⟨hv, hl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)⟩
  · exact rl_stable pre hs hu
  · exact rl_value hw hv hl
  · intro T g _ _ _
    exact reachL_leaf (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix g.1) hw)
      (by simp [isValueNode]) (by simp [kidsW])
  · intro T g _ _ _
    exact reachL_leaf (BeamcProofs.CertCheck.AddSound.prefix_getElem? (wArena_prefix g.1) hw)
      (by simp [isValueNode]) (by simp [kidsW])

/-- **A collection keeps `CohAtP P` with pins `pin'` true of the collected valuation** (`cohAtP_collect`
with no pin; `cohAtP_collect_keepPend`) (`P` of the environment `E0` after the collection with its live set `live'`,
`FrameStable`: it reaches `collectEnv` through `Ex`; the entry CSR words may differ from `E`'s, CSR-PHYSREG-ROOT): `cohCollect`'s premises, the new state's bookkeeping, and
what each node the new state names is (stable, a live root value node, or a `Fresh`). -/
theorem cohAtP_collect_pin {P : WEnv → Prop} (hP : FrameStable P) {R R' : Reads} {ar ar' : Arena} {st st' : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {ep : Nat} (E0 : WEnv) (ag : EnvAgree (wArena ar) ep E E0) (opq : OpqFree E0)
    (fv : Nat → BitVec 64) (live' : Nat → Prop)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hub : UnbKeep (wArena ar) ub fv ρ)
    (hval : ∀ i w, (wArena ar')[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v)
    (regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar) ep ub x ∧ R'.reg r = R.reg r ∧ RegHolds st r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0))
    (flags : st'.flags = ssa_sym.sym.NONE)
    (memEnv : E0.memAt.Opens st'.epoch.val R'.mem E0.view)
    (mem : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 ∧
      R'.mem.read64 (collectVal (wArena ar') E0 ρ φ fv e.1.val) =
        collectVal (wArena ar') E0 ρ φ fv e.2.2.val)
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv) st')
    (memSpCtx : MemSpCtx Zn' ar' (collectVal (wArena ar') E0 ρ φ fv) st'.mem.val)
    (factsLen : st'.mem_facts.val ≤ st'.mem.val.length)
    (sia : InArena (ar', st'))
    (live : ∀ x, StateNodeF st' x → (Stable (wArena ar) ep ub x ∧ UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits) (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) ep fv ρ p.1.val ∧ CsrAgree (wArena ar) E E0 p.1.val)
    (litsLive : LitsRL live' ar' lits) {hv' : BeamcProofs.Sim.HeapView} (vw : E0.view.Le hv')
    (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E) (ecm : E0.cmpMem = cm)
    (ema : E0.memAt = ma) (evn : E0.valNode = vn) (hp : P { E0 with live := live' }) {pin' : Nat → Option (BitVec 64)}
    (hpin : Pinned pin' ar'.nodes.val.length (collectVal (wArena ar') E0 ρ φ fv)) :
    CohAtP P Zn' R' hv' cm ma vn pin' lits (ar', st') :=
  ⟨sia.1, sia.2.1, sia.2.2, fun p hp => lt_of_lt_of_le (lb p hp) pre.length_le, _, _, _,
    cohCollect hc pre wf fu noOvf small E0 ag opq fv live' hfv hub hval regs flags memEnv mem region memSpCtx factsLen,
    fun k a b hk => opq k a b hk, cov_collect pre live,
    litsTrue_collect pre wf hc.pv hc.fv ag hfv kept hlt, litsLive, vw,
    -- CMPMEM-COH: the collection evaluates the whole arena afresh (`collectVal` is `ρx` from `0`),
    -- so `TermCmpVal` holds of every node; `collectEnv` keeps `E0`'s comparison fields.
    (BeamcProofs.CertCheck.TermCmpCoh.cmpInv_whole wf
      (fun k wa wb hk => by rw [ag.opaqueOp]; exact opf k wa wb hk)).congr rfl rfl rfl rfl, ecm, ema, evn,
    hpin,
    hP _ _ (show FrameAgree { E0 with live := live' } (collectEnv (wArena ar') E0 ρ φ fv live') from
        ⟨⟨rfl, rfl, fun k w hk => by show some ((E0.csr k).getD 0) = some w; rw [show E0.csr k = _ from hk]; rfl,
          BeamcProofs.CertCheck.Extend.keepsSyms_Ex (wArena ar') 0 E0 ρ φ fv φ⟩, rfl, rfl, rfl,
          fun _ h => h⟩) hp⟩

/-- **A collection keeps `CohAtP P`** (`P` of the environment `E0` after the collection with its live set `live'`,
`FrameStable`: it reaches `collectEnv` through `Ex`; the entry CSR words may differ from `E`'s, CSR-PHYSREG-ROOT): `cohCollect`'s premises, the new state's
bookkeeping, and what each node the new state names is (stable, a live root value node, or a
`Fresh`). `TERMCMP-OPERAND-WORDS`: a collection keeps no pin (the composer re-pins forced words). -/
theorem cohAtP_collect {P : WEnv → Prop} (hP : FrameStable P) {R R' : Reads} {ar ar' : Arena} {st st' : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {ep : Nat} (E0 : WEnv) (ag : EnvAgree (wArena ar) ep E E0) (opq : OpqFree E0)
    (fv : Nat → BitVec 64) (live' : Nat → Prop)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hub : UnbKeep (wArena ar) ub fv ρ)
    (hval : ∀ i w, (wArena ar')[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v)
    (regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar) ep ub x ∧ R'.reg r = R.reg r ∧ RegHolds st r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0))
    (flags : st'.flags = ssa_sym.sym.NONE)
    (memEnv : E0.memAt.Opens st'.epoch.val R'.mem E0.view)
    (mem : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 ∧
      R'.mem.read64 (collectVal (wArena ar') E0 ρ φ fv e.1.val) =
        collectVal (wArena ar') E0 ρ φ fv e.2.2.val)
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv) st')
    (memSpCtx : MemSpCtx Zn' ar' (collectVal (wArena ar') E0 ρ φ fv) st'.mem.val)
    (factsLen : st'.mem_facts.val ≤ st'.mem.val.length)
    (sia : InArena (ar', st'))
    (live : ∀ x, StateNodeF st' x → (Stable (wArena ar) ep ub x ∧ UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits) (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) ep fv ρ p.1.val ∧ CsrAgree (wArena ar) E E0 p.1.val)
    (litsLive : LitsRL live' ar' lits) {hv' : BeamcProofs.Sim.HeapView} (vw : E0.view.Le hv')
    (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E) (ecm : E0.cmpMem = cm)
    (ema : E0.memAt = ma) (evn : E0.valNode = vn) (hp : P { E0 with live := live' }) :
    CohAtP P Zn' R' hv' cm ma vn (fun _ => none) lits (ar', st') :=
  cohAtP_collect_pin hP hc pre wf fu noOvf small E0 ag opq fv live' hfv hub hval regs flags memEnv mem
    region memSpCtx factsLen sia live lb hlt kept litsLive vw opf ecm ema evn hp (fun _ _ h => by cases h)

/-- **A collection keeps the pins of pending `Val` leaves** (BAR-RES-REPR, LV 12-19 17:05): a
paired `Val` result of a later barrier (`Pend`, a leaf of the arena before) keeps its word when the
collection's leaf words keep it (`pendKeep`), since `collectVal` reads a `Val` leaf's word from
`fv`. `pendKeep` is not automatic (B on #1988): a `Term`-lane `Val` the collection treats as live
(`live'`, a root) has its relocated word in `fv`; the composer can take `fv y = ρ y` only for a node
not live at the collection (then `hval` says nothing of `fv y`), or of a non-`Term` lane
(`UnbKeep`). At the walk, `WalkGcStep.GcMachAt.toK` gives it from `PendOK` (the pending results are not
named by the states nor reached by a literal; BAR-RES-NEW). -/
theorem cohAtP_collect_keepPend {P : WEnv → Prop} (hP : FrameStable P) {R R' : Reads} {ar ar' : Arena} {st st' : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {ep : Nat} (E0 : WEnv) (ag : EnvAgree (wArena ar) ep E E0) (opq : OpqFree E0)
    (fv : Nat → BitVec 64) (live' : Nat → Prop)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hub : UnbKeep (wArena ar) ub fv ρ)
    (hval : ∀ i w, (wArena ar')[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v)
    (regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar) ep ub x ∧ R'.reg r = R.reg r ∧ RegHolds st r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0))
    (flags : st'.flags = ssa_sym.sym.NONE)
    (memEnv : E0.memAt.Opens st'.epoch.val R'.mem E0.view)
    (mem : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 ∧
      R'.mem.read64 (collectVal (wArena ar') E0 ρ φ fv e.1.val) =
        collectVal (wArena ar') E0 ρ φ fv e.2.2.val)
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv) st')
    (memSpCtx : MemSpCtx Zn' ar' (collectVal (wArena ar') E0 ρ φ fv) st'.mem.val)
    (factsLen : st'.mem_facts.val ≤ st'.mem.val.length)
    (sia : InArena (ar', st'))
    (live : ∀ x, StateNodeF st' x → (Stable (wArena ar) ep ub x ∧ UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits) (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) ep fv ρ p.1.val ∧ CsrAgree (wArena ar) E E0 p.1.val)
    (litsLive : LitsRL live' ar' lits) {hv' : BeamcProofs.Sim.HeapView} (vw : E0.view.Le hv')
    (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E) (ecm : E0.cmpMem = cm)
    (ema : E0.memAt = ma) (evn : E0.valNode = vn) (hp : P { E0 with live := live' })
    {pin : Nat → Option (BitVec 64)} (Pend : Nat → Prop) [DecidablePred Pend]
    (pn : ∀ y w, Pend y → pin y = some w → y < ar.nodes.val.length ∧ ρ y = w)
    (pendVal : ∀ y, Pend y → (∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
      ∃ j, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j))
    (pendKeep : ∀ y, Pend y → fv y = ρ y) :
    CohAtP P Zn' R' hv' cm ma vn (fun x => if Pend x then pin x else none) lits (ar', st') := by
  refine cohAtP_collect_pin hP hc pre wf fu noOvf small E0 ag opq fv live' hfv hub hval regs flags
    memEnv mem region memSpCtx factsLen sia live lb hlt kept litsLive vw opf ecm ema evn hp ?_
  intro x w hx
  simp only at hx
  by_cases hpx : Pend x
  · rw [if_pos hpx] at hx
    obtain ⟨hl, hw⟩ := pn x w hpx hx
    rcases pendVal x hpx with ⟨k, hk⟩ | ⟨j, hj⟩
    · have hk' : ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk
      refine ⟨lt_of_lt_of_le hl pre.length_le, ?_⟩
      show ρx (wArena ar') 0 E0 ρ φ fv φ x = w
      rw [ρx_new wf (Nat.zero_le _), BeamcProofs.CertCheck.SegStep.wArena_plain hk' (by simp [decodeLeaf])]
      show fv x = w
      rw [pendKeep x hpx, hw]
    · have hj' : ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hj
      refine ⟨lt_of_lt_of_le hl pre.length_le, ?_⟩
      show ρx (wArena ar') 0 E0 ρ φ fv φ x = w
      rw [ρx_new wf (Nat.zero_le _), BeamcProofs.CertCheck.SegStep.wArena_plain hj' (by simp [decodeLeaf])]
      show fv x = w
      rw [pendKeep x hpx, hw]
  · rw [if_neg hpx] at hx; cases hx

/-- Like `cohAtP_collect_keepPend`, additionally preserving pins `mv` on newly-created `Fresh`
nodes (e.g. moved terms whose registers were overwritten at a collecting barrier) whose values in
`collectVal` are given directly by `fv`. -/
theorem cohAtP_collect_keepPendMv {P : WEnv → Prop} (hP : FrameStable P) {R R' : Reads} {ar ar' : Arena}
    {st st' : MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {ep : Nat} (E0 : WEnv) (ag : EnvAgree (wArena ar) ep E E0) (opq : OpqFree E0)
    (fv : Nat → BitVec 64) (live' : Nat → Prop)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hub : UnbKeep (wArena ar) ub fv ρ)
    (hval : ∀ i w, (wArena ar')[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v)
    (regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar) ep ub x ∧ R'.reg r = R.reg r ∧ RegHolds st r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0))
    (flags : st'.flags = ssa_sym.sym.NONE)
    (memEnv : E0.memAt.Opens st'.epoch.val R'.mem E0.view)
    (mem : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 ∧
      R'.mem.read64 (collectVal (wArena ar') E0 ρ φ fv e.1.val) =
        collectVal (wArena ar') E0 ρ φ fv e.2.2.val)
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv) st')
    (memSpCtx : MemSpCtx Zn' ar' (collectVal (wArena ar') E0 ρ φ fv) st'.mem.val)
    (factsLen : st'.mem_facts.val ≤ st'.mem.val.length)
    (sia : InArena (ar', st'))
    (live : ∀ x, StateNodeF st' x → (Stable (wArena ar) ep ub x ∧ UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits) (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) ep fv ρ p.1.val ∧ CsrAgree (wArena ar) E E0 p.1.val)
    (litsLive : LitsRL live' ar' lits) {hv' : BeamcProofs.Sim.HeapView} (vw : E0.view.Le hv')
    (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E) (ecm : E0.cmpMem = cm)
    (ema : E0.memAt = ma) (evn : E0.valNode = vn) (hp : P { E0 with live := live' })
    {pin : Nat → Option (BitVec 64)} (Pend : Nat → Prop) [DecidablePred Pend]
    (pn : ∀ y w, Pend y → pin y = some w → y < ar.nodes.val.length ∧ ρ y = w)
    (pendVal : ∀ y, Pend y → (∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k)) ∨
      ∃ j, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j))
    (pendKeep : ∀ y, Pend y → fv y = ρ y)
    (mv : Nat → Option (BitVec 64))
    (mvFresh : ∀ y w, mv y = some w → ∃ k, ar'.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh k))
    (mvVal : ∀ y w, ¬ Pend y → mv y = some w → fv y = w) :
    CohAtP P Zn' R' hv' cm ma vn (fun x => if Pend x then pin x else mv x) lits (ar', st') := by
  refine cohAtP_collect_pin hP hc pre wf fu noOvf small E0 ag opq fv live' hfv hub hval regs flags
    memEnv mem region memSpCtx factsLen sia live lb hlt kept litsLive vw opf ecm ema evn hp ?_
  intro x w hx
  simp only at hx
  by_cases hpx : Pend x
  · rw [if_pos hpx] at hx
    obtain ⟨hl, hw⟩ := pn x w hpx hx
    refine ⟨lt_of_lt_of_le hl pre.length_le, ?_⟩
    show ρx (wArena ar') 0 E0 ρ φ fv φ x = w
    rcases pendVal x hpx with ⟨k, hk⟩ | ⟨j, hk⟩
    · have hk' : ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk
      rw [ρx_new wf (Nat.zero_le _), BeamcProofs.CertCheck.SegStep.wArena_plain hk' (by simp [decodeLeaf])]
      show fv x = w
      rw [pendKeep x hpx, hw]
    · have hk' : ar'.nodes.val[x]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Fresh j) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hk
      rw [ρx_new wf (Nat.zero_le _), BeamcProofs.CertCheck.SegStep.wArena_plain hk' (by simp [decodeLeaf])]
      show fv x = w
      rw [pendKeep x hpx, hw]
  · rw [if_neg hpx] at hx
    obtain ⟨k, hk⟩ := mvFresh x w hx
    refine ⟨(List.getElem?_eq_some_iff.mp hk).1, ?_⟩
    show ρx (wArena ar') 0 E0 ρ φ fv φ x = w
    rw [ρx_new wf (Nat.zero_le _), BeamcProofs.CertCheck.SegStep.wArena_plain hk (by simp [decodeLeaf])]
    exact mvVal x w hpx hx

/-- `cohAtP_collect` at `True`. -/
theorem cohAt_collect {R R' : Reads} {ar ar' : Arena} {st st' : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} (hc : Coh Zn R ar st E ρ φ)
    (pre : ar.nodes.val <+: ar'.nodes.val)
    (wf : Arena.WF (wArena ar')) (fu : FreshUnique (wArena ar'))
    (noOvf : ar'.overflow = false) (small : ar'.nodes.val.length ≤ 4294967295)
    {ep : Nat} (E0 : WEnv) (ag : EnvAgree (wArena ar) ep E E0) (opq : OpqFree E0)
    (fv : Nat → BitVec 64) (live' : Nat → Prop)
    (hfv : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = false → fv i = ρ i)
    (hub : UnbKeep (wArena ar) ub fv ρ)
    (hval : ∀ i w, (wArena ar')[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E0.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E0.view t (fv i) v)
    (regs : ∀ r x, RegHolds st' r x →
      (Stable (wArena ar) ep ub x ∧ R'.reg r = R.reg r ∧ RegHolds st r x) ∨
      (R'.reg r = fv x ∧ ∃ w, (wArena ar')[x]? = some w ∧
        (isValueNode w = true ∨ ∃ k, w = .Fresh k)) ∨
      (∃ k, (wArena ar')[x]? = some (.Csr k) ∧ R'.reg r = (E0.csr k.val).getD 0))
    (flags : st'.flags = ssa_sym.sym.NONE)
    (memEnv : E0.memAt.Opens st'.epoch.val R'.mem E0.view)
    (mem : ∀ e ∈ st'.mem.val, e.2.1 = 8#u8 ∧
      R'.mem.read64 (collectVal (wArena ar') E0 ρ φ fv e.1.val) =
        collectVal (wArena ar') E0 ρ φ fv e.2.2.val)
    {Zn' : BeamcProofs.CertCheck.Region.Zones}
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar') E0 ρ φ fv live') (collectVal (wArena ar') E0 ρ φ fv) st')
    (memSpCtx : MemSpCtx Zn' ar' (collectVal (wArena ar') E0 ρ φ fv) st'.mem.val)
    (factsLen : st'.mem_facts.val ≤ st'.mem.val.length)
    (sia : InArena (ar', st'))
    (live : ∀ x, StateNodeF st' x → (Stable (wArena ar) ep ub x ∧ UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar')[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits) (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) ep fv ρ p.1.val ∧ CsrAgree (wArena ar) E E0 p.1.val)
    (litsLive : LitsRL live' ar' lits) {hv' : BeamcProofs.Sim.HeapView} (vw : E0.view.Le hv')
    (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E) (ecm : E0.cmpMem = cm)
    (ema : E0.memAt = ma) (evn : E0.valNode = vn) :
    CohAt Zn' R' hv' cm ma vn (fun _ => none) lits (ar', st') :=
  (cohAtP_collect frameStable_true hc pre wf fu noOvf small E0 ag opq fv live' hfv hub hval regs flags
    memEnv mem region memSpCtx factsLen sia live lb hlt kept litsLive vw opf ecm ema evn trivial).toCohAt

/-- **`CohAt` at the walk's start**: before any collection every node is live, so the cover and
the literals' cover hold for free; the literals are true and in the arena; the valuation's view is
below the machine's (VIEW-PIN: the path start takes `E.view := heapView s₀`, `vw` by reflexivity);
CMPMEM-COH: the start takes `E.cmpMem := cm` (`CMPMEM-PROPHECY`) and evaluates the whole arena
under it (`TermCmpCoh.cmpInv_whole`), so the nodes earlier paths left need no history. -/
theorem cohAt_start {R : Reads} {lits : certcheck_word.Lits} {ar : Arena} {st : MState}
    {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (sia : InArena (ar, st)) (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hc : Coh Zn R ar st E ρ φ) (opq : OpqFree E) (all : ∀ i, E.live i) (hlt : LitsTrue ρ lits)
    (vw : E.view.Le hv) (ci : BeamcProofs.CertCheck.TermCmpCoh.CmpInv (wArena ar) E ρ)
    (ecm : E.cmpMem = cm) (ema : E.memAt = ma) (evn : E.valNode = vn) (pn : Pinned pin ar.nodes.val.length ρ) :
    CohAt Zn R hv cm ma vn pin lits (ar, st) :=
  ⟨sia.1, sia.2.1, sia.2.2, lb, E, ρ, φ, hc, opq,
    fun _ _ _ _ _ _ _ y _ _ => all y, hlt, fun _ _ _ _ _ _ _ y _ _ => all y, vw, ci, ecm, ema, evn, pn⟩

end BeamcProofs.CertCheck.WalkGc
