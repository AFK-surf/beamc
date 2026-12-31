import BeamcProofs.CertCheck.CmpProphecyStart

/-!
# `MEMAT-PROPHECY` (LV, lead 12-17 07:02)

Like the comparison memories (`CMPMEM-PROPHECY`), the epochs' entry memories are fixed at the path
start from the run: `memAtOf R st i e` is the run's memory at the **first** point of the path whose
epoch is `e` (`none` if the path never reaches `e`). The start sets `E.memAt := memAtOf …` once; an
epoch opening (a collection, a barrier) then only **checks** `E.memAt ep' = some R'.mem` instead of
setting it, so a `Load(·, ep')` node another path left in the shared arena reads this path's memory.

**Well-definedness** (`memAtOf_open`): on a path the epoch starts at 0 (`MState::new`) and only
`new_epoch` changes it, by `+1` (`certcheck_mach.rs` `new_epoch`; callers: the collection and the
barrier), so the epoch never goes down (`SLOT-MONO`) and each epoch number opens at exactly one
point. At that point (the path start, or a point whose epoch is above its predecessor's)
`memAtOf` is that point's memory.

`cohAt_start_memAt` is `cohAt_start_prophecy` with the start environment taking a prophecy `mA`
for every epoch: it checks `mA st.epoch = some R.mem` and needs nothing of the epochs before the
start's (none at a cut start, whose epoch is 0).
-/

namespace BeamcProofs.CertCheck.MemAtProphecy

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Collect
open BeamcProofs.CertCheck.Extend
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.LiveStep
open BeamcProofs.CertCheck.CmpProphecyRun
open BeamcProofs.Sim (Memory)

/-- **The prophecy**: the run's memory at the first point (up to `i`) whose epoch is `e`. -/
noncomputable def memAtOf (R : Nat → BeamcProofs.SsaSym.W.Reads) (st : Nat → certcheck_mach.MState)
    (i : Nat) : Nat → Option Memory :=
  open Classical in
  fun e => if h : ∃ j, j ≤ i ∧ (st j).epoch.val = e then some (R (Nat.find h)).mem else none

/-- An epoch opens at `j`: the path start, or a point whose epoch is above its predecessor's. -/
def Opening (st : Nat → certcheck_mach.MState) (j : Nat) : Prop :=
  j = 0 ∨ (0 < j ∧ (st (j - 1)).epoch.val < (st j).epoch.val)

/-- **Well-definedness of `MEMAT-PROPHECY`**: at an opening, the prophecy of that epoch is the
point's memory (`SLOT-MONO` makes the epoch monotone, so no earlier point has it). -/
theorem memAtOf_open {R : Nat → BeamcProofs.SsaSym.W.Reads} {st : Nat → certcheck_mach.MState}
    {i : Nat} (mono : SlotMono st i) {j : Nat} (hj : j ≤ i) (op : Opening st j) :
    memAtOf R st i (st j).epoch.val = some (R j).mem := by
  classical
  unfold memAtOf
  have hex : ∃ j', j' ≤ i ∧ (st j').epoch.val = (st j).epoch.val := ⟨j, hj, rfl⟩
  rw [dif_pos hex]
  have spec := (Nat.find_spec hex).2
  have kle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, rfl⟩
  have eq : Nat.find hex = j := by
    rcases Nat.lt_or_ge (Nat.find hex) j with lt | ge
    · exfalso
      rcases op with h0 | ⟨jpos, up⟩
      · omega
      · have ch := slotLe_chain (k := Nat.find hex) mono (j - 1) (by omega) (by omega)
        have le : (st (Nat.find hex)).epoch.val ≤ (st (j - 1)).epoch.val := by
          unfold SlotLe slotOf at ch
          rcases ch with h | ⟨h, _⟩ <;> omega
        omega
    · omega
  rw [eq]

/-- The start's environment with a memory prophecy `mA` for every epoch. -/
def startEnvP (E : WEnv) (cm : Nat → Nat → Option Memory) (mA : BeamcProofs.SsaSym.W.Openings) : WEnv :=
  { E with cmpMem := cm, memAt := mA }

theorem envAgree_startEnvP (A : WArena) (ep : Nat) (E : WEnv) (cm : Nat → Nat → Option Memory)
    (mA : BeamcProofs.SsaSym.W.Openings) (hearly : ∀ e, e < ep → mA e = E.memAt e) :
    EnvAgree A ep E (startEnvP E cm mA) :=
  ⟨rfl, rfl, rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun _ _ h => h, rfl, rfl, fun _ _ _ _ hlt => hearly _ hlt⟩

/-- **`CohAt` at the path start with both prophecies** (`cm`, `mA`): `cohAt_start_prophecy` with
the start's epoch memory checked against the prophecy (`hmA`) instead of set. -/
theorem cohAt_start_memAt {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {ub : Nat → Bool} (hc : Coh Zn R ar st E ρ φ)
    (wf : Arena.WF (wArena ar)) (fu : FreshUnique (wArena ar))
    (noOvf : ar.overflow = false) (small : ar.nodes.val.length ≤ 4294967295)
    (opq : OpqFree E) (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E)
    (cm : Nat → Nat → Option Memory) (mA : BeamcProofs.SsaSym.W.Openings)
    (hmA : mA.Opens st.epoch.val R.mem E.view) (hearly : ∀ e, e < st.epoch.val → mA e = E.memAt e)
    (live' : Nat → Prop)
    (hval : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (ρ i) v)
    (regs : ∀ r x, RegHolds st r x →
      (Stable (wArena ar) st.epoch.val ub x ∧ RegHolds st r x) ∨
      (∃ w, (wArena ar)[x]? = some w ∧ (isValueNode w = true ∨ ∃ k, w = .Fresh k)))
    (flags : st.flags = ssa_sym.sym.NONE)
    (memSt : ∀ e ∈ st.mem.val, e.2.1 = 8#u8 ∧ StableFv (wArena ar) st.epoch.val ρ ρ e.1.val ∧
      StableFv (wArena ar) st.epoch.val ρ ρ e.2.2.val ∧ R.mem.read64 (ρ e.1.val) = ρ e.2.2.val)
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar) (startEnvP E cm mA) ρ φ ρ live')
      (collectVal (wArena ar) (startEnvP E cm mA) ρ φ ρ) st)
    (memSpCtx : MemSpCtx Zn' ar ρ st.mem.val)
    (factsLen : st.mem_facts.val ≤ st.mem.val.length) (sia : InArena (ar, st))
    (live : ∀ x, StateNodeF st x →
      (Stable (wArena ar) st.epoch.val ub x ∧ BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits)
    (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) st.epoch.val ρ ρ p.1.val)
    (litsLive : LitsRL live' ar lits) {hv : BeamcProofs.Sim.HeapView} (vw : E.view.Le hv) :
    CohAt Zn' R hv cm mA E.valNode (fun _ => none) lits (ar, st) := by
  have memEnv : (startEnvP E cm mA).memAt.Opens st.epoch.val R.mem (startEnvP E cm mA).view := hmA
  have ag := envAgree_startEnvP (wArena ar) st.epoch.val E cm mA hearly
  have ev : ∀ x, StableFv (wArena ar) st.epoch.val ρ ρ x →
      collectVal (wArena ar) (startEnvP E cm mA) ρ φ ρ x = ρ x :=
    fun x s => stableFv_eval (List.prefix_refl _) wf hc.pv hc.fv ag (fun _ _ _ _ => rfl) (fun _ => rfl) x s
      (fun _ _ _ _ => rfl)
  exact WalkGc.cohAt_collect hc (List.prefix_refl _) wf fu noOvf small
    (startEnvP E cm mA) ag opq ρ live'
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hval
    (fun r x hx => by
      rcases regs r x hx with ⟨stb, h⟩ | ⟨w, hw, hk⟩
      · exact .inl ⟨stb, rfl, h⟩
      · exact .inr (.inl ⟨hc.hm.regs r x hx, w, hw, hk⟩))
    flags memEnv (fun e he => by
      obtain ⟨w8, s1, s2, rd⟩ := memSt e he
      exact ⟨w8, by rw [ev _ s1, ev _ s2]; exact rd⟩) region
    (fun x b off0 hx hbo hbc => by
      rw [ev _ (memSt x hx).2.1]
      exact memSpCtx x b off0 hx hbo hbc)
    factsLen sia live lb hlt
    (fun p hp => ⟨kept p hp, fun _ _ _ _ => rfl⟩) litsLive
    vw opf rfl rfl rfl

/-- **`CohAtP P` at the path start, pending paired results pinned** (BAR-RES-REPR, LV 12-19 17:05):
`cohAt_start_memAt` with `pin := pw` on `Pend`, the paired `Val` results of the path's later
barriers (leaves of the arena). The start's valuation gives them their prophecy words (`pinStart`:
the start evaluates the whole arena from leaf words; the word is free only at a leaf not live at
the start, `live'` here, as `hval` constrains a live one; BAR-RES-NEW), so no
re-pin is needed at the barrier; `cohAtP_collect_keepPend` keeps the pins over collections. -/
theorem cohAtP_start_pend {P : WEnv → Prop} (hP : FrameStable P) {Zn' : BeamcProofs.CertCheck.Region.Zones}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {R : Reads} {ar : Arena} {st : MState} {E : WEnv}
    {ρ : Nat → BitVec 64} {φ : Nat → FlagState} {ub : Nat → Bool} (hc : Coh Zn R ar st E ρ φ)
    (wf : Arena.WF (wArena ar)) (fu : FreshUnique (wArena ar))
    (noOvf : ar.overflow = false) (small : ar.nodes.val.length ≤ 4294967295)
    (opq : OpqFree E) (opf : BeamcProofs.CertCheck.TermCmpCoh.TermCmpOpqFree E)
    (cm : Nat → Nat → Option Memory) (mA : BeamcProofs.SsaSym.W.Openings)
    (hmA : mA.Opens st.epoch.val R.mem E.view) (hearly : ∀ e, e < st.epoch.val → mA e = E.memAt e)
    (live' : Nat → Prop)
    (hval : ∀ i w, (wArena ar)[i]? = some w → isValueNode w = true → live' i →
      ∃ t v, E.valNode i = some (t, v) ∧ BeamcProofs.Sim.LaneRepr E.view t (ρ i) v)
    (regs : ∀ r x, RegHolds st r x →
      (Stable (wArena ar) st.epoch.val ub x ∧ RegHolds st r x) ∨
      (∃ w, (wArena ar)[x]? = some w ∧ (isValueNode w = true ∨ ∃ k, w = .Fresh k)))
    (flags : st.flags = ssa_sym.sym.NONE)
    (memSt : ∀ e ∈ st.mem.val, e.2.1 = 8#u8 ∧ StableFv (wArena ar) st.epoch.val ρ ρ e.1.val ∧
      StableFv (wArena ar) st.epoch.val ρ ρ e.2.2.val ∧ R.mem.read64 (ρ e.1.val) = ρ e.2.2.val)
    (region : BeamcProofs.CertCheck.Region.RegionFacts Zn'
      (collectEnv (wArena ar) (startEnvP E cm mA) ρ φ ρ live')
      (collectVal (wArena ar) (startEnvP E cm mA) ρ φ ρ) st)
    (memSpCtx : MemSpCtx Zn' ar ρ st.mem.val)
    (factsLen : st.mem_facts.val ≤ st.mem.val.length) (sia : InArena (ar, st))
    (live : ∀ x, StateNodeF st x →
      (Stable (wArena ar) st.epoch.val ub x ∧ BeamcProofs.CertCheck.WalkGc.UnbLive (wArena ar) ub live' x) ∨
      ∃ w, (wArena ar)[x]? = some w ∧ ((isValueNode w = true ∧ live' x) ∨ (∃ k, w = .Fresh k) ∨
        ∃ k, w = .Csr k))
    {lits : certcheck_word.Lits} (lb : ∀ p ∈ lits.v.val, p.1.val < ar.nodes.val.length)
    (hlt : LitsTrue ρ lits)
    (kept : ∀ p ∈ lits.v.val, StableFv (wArena ar) st.epoch.val ρ ρ p.1.val)
    (litsLive : LitsRL live' ar lits) {hv : BeamcProofs.Sim.HeapView} (vw : E.view.Le hv)
    (hp' : P { startEnvP E cm mA with live := live' }) (Pend : Nat → Prop) [DecidablePred Pend] (pw : Nat → Option (BitVec 64))
    (pendVal : ∀ y, Pend y → ∃ k, ar.nodes.val[y]? = some (BeamcCore.Opt.ssa_sym.sym.Node.Val k))
    (pinStart : ∀ y w, Pend y → pw y = some w → ρ y = w) :
    CohAtP P Zn' R hv cm mA E.valNode (fun x => if Pend x then pw x else none) lits (ar, st) := by
  have memEnv : (startEnvP E cm mA).memAt.Opens st.epoch.val R.mem (startEnvP E cm mA).view := hmA
  have ag := envAgree_startEnvP (wArena ar) st.epoch.val E cm mA hearly
  have ev : ∀ x, StableFv (wArena ar) st.epoch.val ρ ρ x →
      collectVal (wArena ar) (startEnvP E cm mA) ρ φ ρ x = ρ x :=
    fun x s => stableFv_eval (List.prefix_refl _) wf hc.pv hc.fv ag (fun _ _ _ _ => rfl) (fun _ => rfl) x s
      (fun _ _ _ _ => rfl)
  exact WalkGc.cohAtP_collect_keepPend hP hc (List.prefix_refl _) wf fu noOvf small
    (startEnvP E cm mA) ag opq ρ live'
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hval
    (fun r x hx => by
      rcases regs r x hx with ⟨stb, h⟩ | ⟨w, hw, hk⟩
      · exact .inl ⟨stb, rfl, h⟩
      · exact .inr (.inl ⟨hc.hm.regs r x hx, w, hw, hk⟩))
    flags memEnv (fun e he => by
      obtain ⟨w8, s1, s2, rd⟩ := memSt e he
      exact ⟨w8, by rw [ev _ s1, ev _ s2]; exact rd⟩) region
    (fun x b off0 hx hbo hbc => by
      rw [ev _ (memSt x hx).2.1]
      exact memSpCtx x b off0 hx hbo hbc)
    factsLen sia live lb hlt
    (fun p hp => ⟨kept p hp, fun _ _ _ _ => rfl⟩) litsLive
    vw opf rfl rfl rfl hp' Pend
    (fun y w hy hw => ⟨(List.getElem?_eq_some_iff.mp (pendVal y hy).choose_spec).1, pinStart y w hy hw⟩)
    (fun y hy => .inl (pendVal y hy)) (fun _ _ => rfl)

/-- At the path start (epoch 0, point 0) the prophecy `memAtOf` passes the start's check, and there
is no earlier epoch to agree on. -/
theorem memAtOf_start {R : Nat → BeamcProofs.SsaSym.W.Reads} {st : Nat → certcheck_mach.MState}
    {i : Nat} (mono : SlotMono st i) :
    memAtOf R st i (st 0).epoch.val = some (R 0).mem :=
  memAtOf_open mono (Nat.zero_le _) (.inl rfl)

end BeamcProofs.CertCheck.MemAtProphecy
