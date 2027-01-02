import BeamcProofs.CertCheck.TailLandOf
import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.RetSiteOf
import BeamcProofs.RouteB.Checker.StubBounds

/-!
# What the boundaries of a run say of the state there (`StepsOwe`; LV)

A traversal is at boundaries only (`atrav_boundary`), in no propagation code. Such a position is

* in no cold stub (`trav_noStub`, by `StubBounds.noStub_boundary`);
* among no packed resolver's ops, but at a tail call's `FrameExit` (`not_inRes`);
* and where it is at the `TailJmpInd` of a tail resolver's call, the return register holds `beamc_xret` (`xret_tail`).

Each is read off the run's own steps before the position. Premise: `uniq`, only the packed resolver's id has its row
(`WholeStep.ProgStat.uniq`).
-/

namespace BeamcProofs.RouteB.Checker.RunBounds

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.BranchHopOf (InRes CutLabels)
open BeamcProofs.RouteB.Checker.CutUnwind (UnwArch)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.StubBounds
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-! ## A traversal is at boundaries -/

/-- **A traversal's position is a boundary.** -/
theorem atrav_boundary {R : WRun P mabi} {k0 i : Nat} {x : Nat × Nat} (h : R.ATrav k0 i x) : R.B x.1 := by
  induction h with
  | start h _ hb => rw [h]; exact hb
  | hop _ hop _ _ ih =>
    rcases hop with ⟨-, rfl, -⟩ | ⟨-, -, -, hb, -⟩
    · exact ih
    · exact hb
  | call _ hr _ _ => exact hr.2.2.1

/-- A step of the run starts at a running state. -/
theorem hop_running {R : WRun P mabi} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev k') : (R.T.st k.1).outcome = .running := by
  rcases Nat.lt_or_ge k.2 (R.E k.1) with h | h
  · rcases hop with ⟨-, -, -, run, -⟩ | ⟨he, -⟩
    · exact run
    · omega
  · have he : k.2 = R.E k.1 := by
      rcases hop with ⟨h', -⟩ | ⟨he, -⟩
      · omega
      · exact he
    exact edge_running (R.T.step k.1 (EmptyWire.hop_succ hop he))

/-- **A traversal's position is in no cold stub.** -/
theorem trav_noStub (hP : ProducerOf P) {R : WRun P mabi} (hRB : R.B = B P R.T.st) (hU : R.U = Raising P R.T.st)
    (ops : ∀ m, InLen R.T.len m → InStub P R.T.st m → ∃ op, opOf P (R.T.st m) = some op ∧ StubLike op)
    {g c k0 i : Nat} {k : Nat × Nat} (trav : R.Trav g c k0 i k) (hin : InLen R.T.len k.1) :
    ¬ InStub P R.T.st k.1 := by
  have hb : B P R.T.st k.1 := by
    rw [← hRB]
    exact atrav_boundary trav.1
  have np : ¬ InProp P R.T.st k.1 := by
    have h : ¬ R.U k.1 := trav.2.2
    rw [hU] at h
    exact not_inProp_of h
  exact noStub_boundary (τ := trajOf R) hP hin (fun m hm hs => ops m (hin.le hm) hs) hb np

/-! ## Among a resolver's ops -/

/-- A resolver is at a call. -/
theorem res_call {s : MachEv.State World} (h : AtResolver P s) {op : beamc_core.mach.MachOp}
    (ho : opOf P s = some op) : (∃ f n, op = .CallFunc f n) ∨ (∃ n, op = .CallRt .ApplyMfa n) ∨
      ∃ n, op = .CallRt .ApplyFun n := by
  obtain ⟨c, hcal, hr⟩ := h.1
  have ho : P.prog.opAt s.func s.m.pc = some op := ho
  unfold MachEv.AbiTable.calleeAt at hcal
  rw [ho] at hcal
  split at hcal
  · rename_i sym n e
    cases hcal
    rcases hr with h | h | h
    · cases h
    · cases h; exact .inr (.inl ⟨n, Option.some.inj e⟩)
    · cases h; exact .inr (.inr ⟨n, Option.some.inj e⟩)
  · cases hcal
    rcases hr with h | h | h <;> cases h
  · rename_i f n e
    exact .inl ⟨f, n, Option.some.inj e⟩
  · cases hcal

/-- **No resolver is among the ops of one that returned.** -/
theorem no_nested (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat} (hin : InLen τ.len j)
    (hr : Resolved P τ.st i) (h1 : i < j) (h2 : j < i + 4) : ¬ AtResolver P (τ.st j) := by
  intro h
  obtain ⟨-, -, -, op, ho, h4⟩ := resolver_at hP hin hr h1 h2
  rcases res_call h ho with ⟨f, n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp at h4

/-- **Three ops after a tail call's resolver that returned** is its `FrameExit`. -/
theorem tail_exit (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat} (hin : InLen τ.len (j + 3))
    (hr : Resolved P τ.st j) (ht : AtTailResolver P (τ.st j)) : ∃ n, opOf P (τ.st (j + 3)) = some (.FrameExit n) := by
  obtain ⟨-, hf, hp, op, ho, -⟩ := resolver_at hP hin hr (by omega) (by omega)
  obtain ⟨q, hq, ht⟩ := ht
  obtain ⟨_, n, -, -, o3, -⟩ := tail_ops ht
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st j).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st j).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => rw [hf] at ho; simp [MachEv.Prog.opAt, hf'] at ho
  have hmf := hP.ops _ _ hops
  subst hmf
  refine ⟨n, ?_⟩
  show P.prog.opAt _ _ = _
  rw [hf, hp, hq, show q.val + (j + 3 - j) = q.val + 3 by omega]
  simpa [MachEv.Prog.opAt, hops] using o3

/-- **Two ops after a resolver whose builtin raised** the run is at an unwinding jump. -/
theorem raised_unwind (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat} (hin : InLen τ.len (j + 2))
    (hr : AtResolver P (τ.st j)) (z : (τ.st (j + 1)).m.regs P.arch.retReg = 0)
    (fold : ¬ CutUnwind.StepAt P (τ.st j).func ((τ.st j).m.pc + 2)) : UnwindJump P (τ.st (j + 2)) := by
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hr
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step j (hin.le (Nat.le_succ _)))
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, -⟩ := hrow
  rw [hP.next c hcr] at hres
  obtain ⟨hpc, hfn, -⟩ := hres
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st j).func]? = some ops := by
    cases hf : P.prog.funcs[(τ.st j).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hP.ops _ _ hops
  subst hmf
  obtain ⟨l, h1, h2⟩ : ∃ l, (P.W (τ.st j).func).mf.ops.val[q.val + 1]? =
        some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) ∧
      (P.W (τ.st j).func).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) := by
    rcases hshape with h | h
    · obtain ⟨l, _, a, b, -⟩ := resolver_ops h
      exact ⟨l, a, b⟩
    · obtain ⟨l, _, a, b, -⟩ := tail_ops h
      exact ⟨l, a, b⟩
  have at_ : ∀ m, P.prog.opAt (τ.st j).func m = (P.W (τ.st j).func).mf.ops.val[m]? := by
    intro m
    simp [MachEv.Prog.opAt, hops]
  have o1 : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc =
      some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := by
    rw [hfn, hpc, at_, hq]
    exact h1
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (j + 1) hin)
  have f2 : (τ.st (j + 2)).func = (τ.st j).func := by rw [e2]; exact hfn
  have p2 : (τ.st (j + 2)).m.pc = (τ.st j).m.pc + 2 := by
    rw [e2]
    simp [MState.adv, MState.setFlags, hpc]
  refine .inl ⟨l, ?_, ?_, ?_⟩
  · show P.prog.opAt _ _ = _
    rw [f2, p2, at_, hq]
    exact h2
  · unfold Produced
    rw [f2, p2]
    exact fold
  · rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]
    simp

/-- **No resolver is among the ops of a cold trampoline.** -/
theorem no_nested_tramp (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat} (hin : InLen τ.len j)
    (htr : TrampRaised P τ.st i) (h1 : i < j) (h2 : j < i + 6) : ¬ AtResolver P (τ.st j) := by
  intro h
  obtain ⟨-, op, ho, h4⟩ := tramp_at hP hin htr h1 h2
  rcases res_call h ho with ⟨f, n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    (rcases h4 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h', -⟩ | ⟨_, h'⟩ <;> cases h')

set_option maxHeartbeats 2000000 in
/-- Facts from `resolver_tramp_at`: `pos` is a `CallFunc` and `l_rerr` is not a cut label. -/
private theorem tramp_rerr_facts {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.resolver_tramp_at p mf pos = ok true) :
    (∃ f n, mf.ops.val[pos.val]? = some (.CallFunc f n)) ∧
      ∃ (l_rerr : U32), mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
        mach_verify.segprod.cut_of p l_rerr = ok opt_verify.seg.NONE := by
  unfold mach_verify.segprod.resolver_tramp_at at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  by_cases hge6 : i6 ≥ mf.ops.len
  · rw [if_pos hge6] at h; cases Result.ok_injective h
  rw [if_neg hge6] at h
  obtain ⟨r0, hr0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo0, hmo0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨packed, hpk, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cmp_ok, hcmp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases mo2 <;> try (dsimp only at h; cases Result.ok_injective h)
  rename_i c l_rerr
  cases c <;> try (dsimp only at h; cases Result.ok_injective h)
  obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨call_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
  cases mo4 <;> try (dsimp only at h; cases Result.ok_injective h)
  rename_i l_chk
  obtain ⟨i5b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨chk_cmp_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo6, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨chk_jcc_ok, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hp : packed = true
  swap; · rw [if_neg hp] at h; cases Result.ok_injective h
  rw [if_pos hp] at h
  by_cases hc : cmp_ok = true
  swap; · rw [if_neg hc] at h; cases Result.ok_injective h
  rw [if_pos hc] at h
  by_cases hcl : call_ok = true
  swap; · rw [if_neg hcl] at h; cases Result.ok_injective h
  rw [if_pos hcl] at h
  by_cases hcc : chk_cmp_ok = true
  swap; · rw [if_neg hcc] at h; cases Result.ok_injective h
  rw [if_pos hcc] at h
  by_cases hcj : chk_jcc_ok = true
  swap; · rw [if_neg hcj] at h; cases Result.ok_injective h
  rw [if_pos hcj] at h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases h7 : (i7 != opt_verify.seg.NONE) = true
  · rw [if_pos h7] at h; cases Result.ok_injective h
  rw [if_neg h7] at h
  have hi7_eq : i7 = opt_verify.seg.NONE := by
    by_contra hne
    have : (i7 != opt_verify.seg.NONE) = true := by simp [bne_iff_ne, hne]
    exact h7 this
  subst hi7_eq
  have hcf : ∃ f n, mf.ops.val[pos.val]? = some (.CallFunc f n) := by
    cases mo0 with
    | CallFunc f n =>
      obtain ⟨lt, hm_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo0
      exact ⟨f, n, hm_eq ▸ List.getElem?_eq_getElem lt⟩
    | _ => simp at hpk; subst hpk; cases hp
  exact ⟨hcf, l_rerr, op_at hi3 hmo2, hi7⟩

/-- **No walk boundary outside propagation code falls inside a cold trampoline** (`j < k < j + 6`). -/
theorem tramp_not_boundary (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j k : Nat} (hin : InLen τ.len k)
    (CL : ∀ g, g < P.nfun → CutLabels P g)
    (ops : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op)
    (htr : TrampRaised P τ.st j) (h1 : j < k) (h2 : k < j + 6) (hB : B P τ.st k) (np : ¬ InProp P τ.st k) :
    False := by
  have htr' := htr
  obtain ⟨-, op, ho, hdisj⟩ := tramp_at hP hin htr h1 h2
  obtain ⟨⟨⟨c, hcal, hcr⟩, q, hq, -⟩, ⟨qt, hqt, htr_ok⟩, hret0⟩ := htr
  have hqq : qt = q := UScalar.eq_of_val_eq (hqt.symm.trans hq)
  subst hqq
  obtain ⟨⟨f0, n0, hcf⟩, l_rerr, ho2, hcut_none⟩ := tramp_rerr_facts htr_ok
  have hop_j : opOf P (τ.st j) = some (.CallFunc f0 n0) := by
    unfold opOf MachEv.Prog.opAt
    cases hf' : P.prog.funcs[(τ.st j).func]? with
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
    | some ops' => rw [hP.ops _ _ hf', hq]; exact hcf
  rcases hB with ⟨⟨hlt, e, he, hpc⟩, -⟩ | ⟨i, sb, hi, hat, hbk, nobk⟩ | (⟨i, ri, hi⟩ | ⟨i, ti, hi⟩) | h |
      ⟨i, rfl, ⟨-, -, nw⟩ | ⟨op', ho', he⟩⟩
  · -- Cut: only `j + 3` is a `Label` (or `pc = 0`), and `l_rerr` is not a cut label
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step j (hin.le (by omega)))
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -, -⟩ := hrow
    rw [hP.next c hcr] at hres
    obtain ⟨hpc1, hfn1, -, -, -⟩ := hres
    obtain ⟨l_rerr', l_chk, atPos, r0, -, h1', h2', -, hlp, hno, hm, hj⟩ := tramp_ops htr_ok
    have hl_eq : l_rerr' = l_rerr := by cases Option.some.inj (h2'.symm.trans ho2); rfl
    subst hl_eq
    obtain ⟨opsj, hopsj⟩ : ∃ opsj, P.prog.funcs[(τ.st j).func]? = some opsj := by
      cases hf' : P.prog.funcs[(τ.st j).func]? with
      | some opsj => exact ⟨opsj, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
    have hmfj := hP.ops _ _ hopsj
    have atj : ∀ m, P.prog.opAt (τ.st j).func m = opsj[m]? := fun m => by simp [MachEv.Prog.opAt, hopsj]
    have o1 : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc =
        some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := by rw [hfn1, hpc1, atj, hmfj, hq]; exact h1'
    have hne_nonlab : ∀ op0, opOf P (τ.st k) = some op0 → (∀ l, op0 ≠ .Label l) → (τ.st k).m.pc ≠ 0 → False := by
      intro op0 hop0 nl hnz
      obtain ⟨l, hl⟩ := (CL _ hlt e he).1 (by omega)
      obtain ⟨ops', hops'⟩ : ∃ ops', P.prog.funcs[(τ.st k).func]? = some ops' := by
        cases hf' : P.prog.funcs[(τ.st k).func]? with
        | some ops' => exact ⟨ops', rfl⟩
        | none => unfold opOf at hop0; simp [MachEv.Prog.opAt, hf'] at hop0
      have hmf := hP.ops _ _ hops'
      have : P.prog.opAt (τ.st k).func (τ.st k).m.pc = some (.Label l) := by
        rw [hpc]; simpa [MachEv.Prog.opAt, hops', hmf] using hl
      exact nl l (Option.some.inj (hop0.symm.trans this))
    by_cases hk1 : k = j + 1
    · subst hk1; exact hne_nonlab _ o1 (fun _ h => by cases h) (by rw [hpc1]; omega)
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (j + 1) (hin.le (by omega)))
    have f2 : (τ.st (j + 2)).func = (τ.st j).func := by rw [e2]; exact hfn1
    have p2 : (τ.st (j + 2)).m.pc = (τ.st j).m.pc + 2 := by rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
    have o2 : P.prog.opAt (τ.st (j + 2)).func (τ.st (j + 2)).m.pc = some (.Jcc .Eq l_rerr') := by
      rw [f2, p2, atj, hmfj, hq]; exact ho2
    by_cases hk2 : k = j + 2
    · subst hk2; exact hne_nonlab _ o2 (fun _ h => by cases h) (by rw [p2]; omega)
    have hcond : (τ.st (j + 2)).m.condition .Eq = some true := by
      rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
      rw [hP.cret]; simpa using hret0
    obtain ⟨l', hlab_mf, hlab_eq⟩ := (hP.lp _ _ hopsj).2 l_rerr'.val atPos hlp hno
    obtain ⟨q3, hlab_q, e3⟩ := step_of_jccTaken (f2 ▸ hopsj) (by rw [p2, hmfj, hq]; exact ho2) hcond
      (τ.step (j + 2) (hin.le (by omega)))
    have hlab_at_mf : (P.W (τ.st j).func).mf.ops.val[atPos.val]? = some (.Label l_rerr') := by
      rcases hlab_eq with h | h
      · have : l' = l_rerr' := UScalar.eq_of_val_eq h; rwa [this] at hlab_mf
      · have hq_mf : (P.W (τ.st j).func).mf.ops.val[q3]? = some (.Label l_rerr') := by rwa [← hmfj]
        have hbel : l_rerr'.val < (P.W (τ.st j).func).mf.num_labels.val := (hP.below _ _ hopsj) q3 l_rerr' hq_mf
        have hlen_lp := (hP.lp _ _ hopsj).1
        omega
    have hlab : opsj[atPos.val]? = some (.Label l_rerr') := by rw [hmfj]; exact hlab_at_mf
    have hq3_eq : q3 = atPos.val := hP.uniq _ _ hopsj l_rerr' q3 atPos.val hlab_q hlab
    subst hq3_eq
    have f3 : (τ.st (j + 3)).func = (τ.st j).func := by rw [e3]; exact f2
    have p3 : (τ.st (j + 3)).m.pc = atPos.val := by rw [e3]; rfl
    have o3 : P.prog.opAt (τ.st (j + 3)).func (τ.st (j + 3)).m.pc = some (.Label l_rerr') := by
      rw [f3, p3, atj]; exact hlab
    by_cases hk3 : k = j + 3
    · subst hk3
      have hcut_l := (CL _ hlt e he).2 l_rerr' (by rw [f3] at hpc ⊢; rw [← hpc, p3]; exact hlab_at_mf)
      rw [f3] at hcut_l
      obtain ⟨cc, hcc, hne⟩ := hcut_l
      exact hne (Result.ok_injective (hcc.symm.trans hcut_none))
    have e4 := step_of_label (f3 ▸ hopsj) (by rw [p3]; exact hlab) (τ.step (j + 3) (hin.le (by omega)))
    have f4 : (τ.st (j + 4)).func = (τ.st j).func := by rw [e4]; exact f3
    have p4 : (τ.st (j + 4)).m.pc = atPos.val + 1 := by rw [e4]; simp [MState.adv, p3]
    have o4 : P.prog.opAt (τ.st (j + 4)).func (τ.st (j + 4)).m.pc = some (.MovRI r0 abi.TERM_THE_NON_VALUE) := by
      rw [f4, p4, atj, hmfj]; exact hm
    by_cases hk4 : k = j + 4
    · subst hk4; exact hne_nonlab _ o4 (fun _ h => by cases h) (by rw [p4]; omega)
    have e5 := step_of_movRI (f4 ▸ hopsj) (by rw [p4, hmfj]; exact hm) (τ.step (j + 4) (hin.le (by omega)))
    have f5 : (τ.st (j + 5)).func = (τ.st j).func := by rw [e5]; exact f4
    have p5 : (τ.st (j + 5)).m.pc = atPos.val + 2 := by rw [e5]; simp [MState.adv, MState.set, p4]
    have o5 : P.prog.opAt (τ.st (j + 5)).func (τ.st (j + 5)).m.pc = some (.Jmp l_chk) := by
      rw [f5, p5, atj, hmfj]; exact hj
    obtain rfl : k = j + 5 := by omega
    exact hne_nonlab _ o5 (fun _ h => by cases h) (by rw [p5]; omega)
  · rcases Nat.lt_or_ge i j with hij | hij
    · obtain ⟨opj, hoj, hs⟩ := ops j (hin.le (by omega)) ⟨i, sb, hij, hat, fun m a b => nobk m a (by omega)⟩
      cases Option.some.inj (hoj.symm.trans hop_j)
      exact hs.2.1 f0 n0 rfl
    rcases Nat.eq_or_lt_of_le hij with rfl | hij
    · obtain ⟨_, _, h', -⟩ := hat
      cases Option.some.inj (h'.symm.trans hop_j)
    · exact (tramp_window_info hP (hin.le (by omega)) htr' hij (by omega)).2 sb hat
  · rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact no_nested hP (hin.le (Nat.le_of_lt h1)) ri h (by omega) htr'.1
    · exact ri.2 hret0
    · exact no_nested_tramp hP (hin.le (by omega)) htr' h (by omega) ri.1
  · rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact no_nested_tramp hP (hin.le (Nat.le_of_lt h1)) ti h (by omega) htr'.1
    · omega
    · exact no_nested_tramp hP (hin.le (by omega)) htr' h (by omega) ti.1
  · exact np h
  · exact nw (.inr ⟨j, h1, h2, htr'⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | rfl
    · obtain ⟨-, op1, ho1, h5⟩ := tramp_at hP (hin.le (Nat.le_succ i)) htr' h (by omega)
      cases Option.some.inj (ho1.symm.trans ho')
      rcases h5 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;> exact he
    · cases Option.some.inj (ho'.symm.trans hop_j)
      exact he

/-- **A boundary outside propagation code is among no resolver's ops**, but at the `FrameExit` of a tail call, where a
tail resolver's call is done (`BranchRun.res`). -/
theorem not_inRes (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {k : Nat} (hin : InLen τ.len k)
    (T : ∀ g, P.prog.funcs[g]? ≠ none → TableOf P g) (CL : ∀ g, g < P.nfun → CutLabels P g)
    (uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked →
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (ops : ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op)
    (hB : B P τ.st k) (np : ¬ InProp P τ.st k) {op : beamc_core.mach.MachOp} (hop : opOf P (τ.st k) = some op)
    (nx : ∀ f, op ≠ .FrameExit f) : ¬ InRes P τ.st k := by
  rintro ⟨j, h1, h2⟩
  rcases h2 with ⟨h2, hr⟩ | ⟨h2, htr⟩
  · have code : P.prog.funcs[(τ.st j).func]? ≠ none := by
      intro h
      obtain ⟨_, this, -⟩ := hr.1
      simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, h] at this
    by_cases z : (τ.st (j + 1)).m.regs P.arch.retReg = 0
    · by_cases htr : HasResolverTramp P (τ.st j)
      · exact tramp_not_boundary hP hin CL ops ⟨hr, htr, z⟩ h1 (by omega) hB np
      · -- it raised: the position is in the code, or just past the jump into it
        rcases Nat.lt_or_ge k (j + 3) with h3 | h3
        · exact np (.inr ⟨j, h1, by omega, hr, z, htr⟩)
        · obtain rfl : k = j + 3 := by omega
          have uj := raised_unwind hP (hin.le (Nat.le_succ _)) hr z (RetSiteOf.not_stepAt_resolver (T _ code) uniq hr)
          exact np (.inl ⟨j + 2, by omega, .inl ⟨uj, fun ⟨r, e, htr'⟩ => by
            have hr' : r = j := by omega
            exact htr (hr' ▸ htr'.2.1)⟩, fun m a b => by omega⟩)
    · have rs : Resolved P τ.st j := ⟨hr, z⟩
      obtain ⟨-, hf, hp, op', ho', h4⟩ := resolver_at hP hin rs h1 h2
      cases Option.some.inj (ho'.symm.trans hop)
      have nl : ∀ l, op ≠ .Label l := by
        rintro l rfl
        simp at h4
      have tl : AtTailResolver P (τ.st j) → k < j + 3 := by
        intro ht
        by_contra h
        obtain rfl : k = j + 3 := by omega
        obtain ⟨n, h⟩ := tail_exit hP hin rs ht
        exact nx n (Option.some.inj (hop.symm.trans h))
      rcases hB with ⟨⟨hlt, e, he, hpc⟩, -⟩ | ⟨i, sb, -, -, hbk, -⟩ | (⟨i, ri, hi⟩ | ⟨i, ti, hi⟩) | h |
          ⟨i, rfl, ⟨-, -, nw⟩ | ⟨op', ho', he⟩⟩
      · -- a cut point is at a label
        obtain ⟨l, hl⟩ := (CL _ hlt e he).1 (by omega)
        obtain ⟨ops', hops'⟩ : ∃ ops', P.prog.funcs[(τ.st k).func]? = some ops' := by
          cases hf' : P.prog.funcs[(τ.st k).func]? with
          | some ops' => exact ⟨ops', rfl⟩
          | none => rw [hf] at hf'; exact (code hf').elim
        have hmf := hP.ops _ _ hops'
        subst hmf
        refine nl l (Option.some.inj (hop.symm.trans ?_))
        show P.prog.opAt _ _ = _
        rw [hpc]
        simpa [MachEv.Prog.opAt, hops'] using hl
      · exact nl _ (Option.some.inj (hop.symm.trans hbk))
      · rcases Nat.lt_trichotomy i j with h | rfl | h
        · exact no_nested hP (hin.le (Nat.le_of_lt h1)) ri h (by omega) hr
        · rcases hi with hi | ⟨hi, ht⟩
          · omega
          · have := tl ht
            omega
        · exact no_nested hP (hin.le (by omega)) rs h (by omega) ri.1
      · rcases Nat.lt_trichotomy i j with h | rfl | h
        · exact no_nested_tramp hP (hin.le (Nat.le_of_lt h1)) ti h (by omega) hr
        · exact z ti.2.2
        · exact no_nested hP (hin.le (by omega)) rs h (by omega) ti.1
      · exact np h
      · exact nw (.inl ⟨j, h1, h2, rs, tl⟩)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | rfl
        · obtain ⟨-, -, -, op1, ho1, h5⟩ := resolver_at hP (hin.le (Nat.le_succ i)) rs h (by omega)
          cases Option.some.inj (ho1.symm.trans ho')
          rcases h5 with ⟨-, _, _, rfl⟩ | ⟨-, _, rfl⟩ | ⟨-, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact he
        · rcases res_call hr ho' with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact he
  · exact tramp_not_boundary hP hin CL ops htr h1 h2 hB np

/-! ## The word a tail resolver's call jumps by -/

/-- **At the `TailJmpInd` of a tail resolver's call the return register holds the resolver's answer**: the run was at
the
resolver four steps before, it returned, and the check and the `FrameExit` keep the register. -/
theorem word_tail (hP : ProducerOf P) (A : UnwArch P.arch P.prog) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (hz : s0.m.pc = 0) {k : Nat} (hin : InLen τ.len k) (run : (τ.st k).outcome = .running)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {g : Nat} (T : TableOf P g) (hf : (τ.st k).func = g) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (ok' : CallOk (P.W g).p0 cl) (tl : TailRes (P.W g) cl) (hp : (τ.st k).m.pc = cl.pos.val + 4) :
    ∃ j, k = j + 4 ∧ (τ.st j).func = g ∧ (τ.st j).m.pc = cl.pos.val ∧ Resolved P τ.st j ∧
      (τ.st k).m.regs cl.pB.ri.cret.val = (τ.st (j + 1)).m.regs P.arch.retReg := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j
    simp [MachEv.Prog.opAt, T.code]
  have ht1 := tailRes_mfa tl
  obtain ⟨-, ho, l, n, o1, o2, o3, o4⟩ := tl
  have ht0 : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf cl.pos = ok true :=
    (tail_mfa_at_congr ok'.pb.2 _ _).symm.trans ht1
  have hcr : cl.pB.ri.cret.val = P.arch.retReg := by
    rw [ok'.pb.2.ri]
    exact hP.cret g
  obtain ⟨cal, hcal, hcr'⟩ := ResolverOp.callee_of_resOp thunk ho
    (show P.prog.opAt g cl.pos.val = some cl.op by rw [at_, cl.atOp])
  rw [← at_] at o1 o2 o3 o4
  -- back over the `FrameExit`, then to the resolver
  obtain ⟨i, rfl, f3, p3⟩ := pred_at (p := cl.pos.val + 3) h0 hz hin run hf hp
    (by simp [MachEv.AbiTable.calleeAt, o4]) (fun _ h => by rw [o4] at h; cases h) (by
      rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [o3] at h; cases h))
  obtain ⟨j, rfl, f0, p0, ne⟩ := resolver_back h0 hz (hin.le (Nat.le_succ i)) (edge_running (τ.step i hin)) f3 p3
    (by simp [MachEv.AbiTable.calleeAt, o3]) (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
  have ne' : (τ.st (j + 1)).m.regs P.arch.retReg ≠ 0 := by
    rw [hcr] at ne
    simpa using ne
  have rs : Resolved P τ.st j :=
    ⟨⟨⟨_, by rw [f0, p0]; exact hcal, hcr'⟩, cl.pos, p0, .inr (by rw [f0]; exact ht0)⟩, ne'⟩
  -- the compare and the `Jcc` keep the registers
  obtain ⟨-, f1, p1, -⟩ := resolver_at hP (hin.le (show j + 1 ≤ j + 3 + 1 by omega)) rs (Nat.lt_succ_self j) (by omega)
  have f1 : (τ.st (j + 1)).func = g := f1.trans f0
  have p1 : (τ.st (j + 1)).m.pc = cl.pos.val + 1 := by omega
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI (by rw [f1, p1]; exact o1) (τ.step (j + 1) (hin.le (by omega)))
  have f2 : (τ.st (j + 2)).func = g := by rw [e2]; exact f1
  have p2 : (τ.st (j + 2)).m.pc = cl.pos.val + 2 := by
    rw [e2]
    simp [MState.adv, MState.setFlags, p1]
  have hcond : (τ.st (j + 2)).m.condition .Eq = some false := by
    rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hcr]
    simpa using ne'
  obtain ⟨-, e3⟩ := BeamcProofs.RouteB.E2.step_jccNot (by rw [f2, p2]; exact o2) hcond
    (τ.step (j + 2) (hin.le (by omega)))
  have hx3 : (τ.st (j + 3)).m.regs P.arch.retReg = (τ.st (j + 1)).m.regs P.arch.retReg := by
    rw [e3]
    simp only [MState.adv]
    rw [e2]
    simp only [MState.adv, MState.setFlags]
  -- so does the `FrameExit`
  obtain ⟨-, -, -, keep⟩ := BeamcProofs.CertCheck.SegprodLand.mev_frameExit_pins (τ.step (j + 3) hin)
    (by rw [f3, p3]; exact o3)
  refine ⟨j, rfl, f0, p0, rs, ?_⟩
  rw [hcr]
  exact (keep _ A.retSp (A.retSaved _) A.retLr).trans hx3

/-- A tail resolver call whose target is an admitted builtin (`B_CALL_BIF`). -/
def TailBif (P : WProg World) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) : Prop :=
  ∃ (a1 : U8) (k : U64) (m fn na : U32),
    cl.pB.ri.args.val[1]? = some a1 ∧
    mach_verify.segprod.const_before (P.W g).mf cl.pos a1 = ok (some k) ∧
    BeamcProofs.RouteB.E2.MfaDecode k m fn na ∧
    ∃ sm sf dm df,
      Slice.index_usize (P.W g).atoms (UScalar.cast .Usize m) = ok sm ∧
      Slice.index_usize (P.W g).atoms (UScalar.cast .Usize fn) = ok sf ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sm = ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref sf = ok df ∧
      mach_verify.linear.table.f0_builtin dm df (UScalar.cast .Usize na) = ok true

/-- A packed resolver state whose call is either non-tail, or a tail call to an admitted builtin (`B_CALL_BIF`). -/
def XretResolver (P : WProg World) (s : MachEv.State World) : Prop :=
  ¬ AtTailResolver P s ∨
    ∃ (g : Nat) (ci : Usize) (j : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
      s.func = g ∧ ci.val < (P.X g).segs.val.length ∧ (P.W g).C ci j = some cl ∧ cl.pos.val = s.m.pc ∧
      TailBif P g cl

/-- **At the `TailJmpInd` of a packed resolver's tail builtin call the return register holds `beamc_xret`.** `xr`:
`RunStat.xret`. -/
theorem xret_tail (hP : ProducerOf P) (A : UnwArch P.arch P.prog) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (hz : s0.m.pc = 0) {k : Nat} (hin : InLen τ.len k) (run : (τ.st k).outcome = .running)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    (xr : ∀ i, InLen τ.len (i + 1) → Resolved P τ.st i → AtPacked P (τ.st i) → XretResolver P (τ.st i) →
      (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret)
    {g : Nat} (T : TableOf P g) (hf : (τ.st k).func = g) {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (ok' : CallOk (P.W g).p0 cl) (tl : TailRes (P.W g) cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (hp : (τ.st k).m.pc = cl.pos.val + 4)
    (hbif : ∃ (ci : Usize) (j : Nat), ci.val < (P.X g).segs.val.length ∧ (P.W g).C ci j = some cl ∧ TailBif P g cl) :
    (τ.st k).m.regs cl.pB.ri.cret.val = P.prog.xret := by
  obtain ⟨j, rfl, f0, p0, rs, e⟩ := word_tail hP A h0 hz hin run thunk T hf ok' tl hp
  obtain ⟨ci, j0, hs, hC, htb⟩ := hbif
  rw [e]
  refine xr j (hin.le (by omega)) rs ?_ (.inr ⟨g, ci, j0, cl, f0, hs, hC, p0.symm, htb⟩)
  have ho := tl.2.1
  rw [hop] at ho
  have hcall : P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.CallFunc f n) := by
    rw [f0, p0, ← hop]
    simp [MachEv.Prog.opAt, T.code, cl.atOp]
  refine ⟨?_, ?_⟩
  · simp [MachEv.AbiTable.calleeAt, hcall, thunk f ho.callFunc]
  · obtain ⟨a1, k, m, fn, n0, h1, h2, h3, h4⟩ := htb
    rw [f0, p0]
    exact ⟨a1, k, m, fn, n0, cl.pos, rfl, ok'.pb.2.ri ▸ h1, h2, h3, h4⟩

end BeamcProofs.RouteB.Checker.RunBounds
