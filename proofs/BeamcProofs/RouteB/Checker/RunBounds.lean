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
    (hr : AtResolver P (τ.st j)) (nh : ¬ AtHandlerResolver P (τ.st j))
    (z : (τ.st (j + 1)).m.regs P.arch.retReg = 0)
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
    rcases hshape with (h | h) | h
    · obtain ⟨l, _, a, b, -⟩ := resolver_ops h
      exact ⟨l, a, b⟩
    · obtain ⟨a, l, -, -, -, b, -, -, -⟩ := resolver_handler_call_spec h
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
  refine .inl ⟨l, ?_, ?_, ?_, ?_⟩
  · show P.prog.opAt _ _ = _
    rw [f2, p2, at_, hq]
    exact h2
  · unfold Produced
    rw [f2, p2]
    exact fold
  · rintro ⟨q', -, hq' | hq', -, -, hres'⟩
    · have eqq : q' = q := UScalar.eq_of_val_eq (by omega)
      subst eqq
      rw [f2] at hres'
      exact nh ⟨⟨c, hcal, hcr⟩, q', hq, hres'⟩
    · rw [f2] at hres'
      obtain ⟨-, -, l_chk, -, -, -, -, -, -, hlbl_chk, -, -, -, -⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hres'
      have hq4 : q.val = q'.val + 4 := by omega
      have hlbl_op : P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.Label l_chk) := by
        rw [hq, at_, hq4]; exact hlbl_chk
      unfold MachEv.AbiTable.calleeAt at hcal
      rw [hlbl_op] at hcal
      simp at hcal
  · rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]
    simp

/-- **A boundary outside propagation code is among no resolver's ops**, but at the `FrameExit` of a tail call, where a
tail resolver's call is done (`BranchRun.res`). -/
theorem not_inRes (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {k : Nat} (hin : InLen τ.len k)
    (T : ∀ g, P.prog.funcs[g]? ≠ none → TableOf P g) (CL : ∀ g, g < P.nfun → CutLabels P g)
    (uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked →
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f)
    (hB : B P τ.st k) (np : ¬ InProp P τ.st k) {op : beamc_core.mach.MachOp} (hop : opOf P (τ.st k) = some op)
    (nx : ∀ f, op ≠ .FrameExit f) : ¬ InRes P τ.st k := by
  rintro ⟨j, h1, h2, hr, nh3⟩
  have code : P.prog.funcs[(τ.st j).func]? ≠ none := by
    intro h
    obtain ⟨_, this, -⟩ := hr.1
    simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, h] at this
  by_cases z : (τ.st (j + 1)).m.regs P.arch.retReg = 0
  · -- it raised: the position is in the code, or just past the jump into it
    by_cases hh : AtHandlerResolver P (τ.st j)
    · have h3 : k ≠ j + 3 := fun e => nh3 ⟨e, hh, z, by rw [hP.cret]; exact z⟩
      obtain ⟨⟨c, hcal, hcr⟩, q, hq, hres⟩ := hh
      obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step j (hin.le (by omega)))
      obtain ⟨⟨hpc1, hfn1, -⟩, -⟩ := by
        unfold MachEv.RowSat at hrow; rwa [hP.next c hcr] at hrow
      obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st j).func]? = some ops := by
        cases hf' : P.prog.funcs[(τ.st j).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
      have hmf := hP.ops _ _ hops
      subst hmf
      obtain ⟨hcmp, l1, -, -, -, hjcc, -, -, -⟩ := resolver_handler_call_spec hres
      have at_ : ∀ m, P.prog.opAt (τ.st j).func m = (P.W (τ.st j).func).mf.ops.val[m]? := by
        intro m; simp [MachEv.Prog.opAt, hops]
      have ho1 : opOf P (τ.st (j + 1)) = some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := by
        show P.prog.opAt _ _ = _; rw [hfn1, hpc1, at_, hq]; exact hcmp
      have hfk_eq : (τ.st k).func = (τ.st j).func := by
        rcases Nat.lt_or_ge k (j + 2) with hk1 | hk2
        · rw [show k = j + 1 by omega]; exact hfn1
        · rw [show k = j + 2 by omega]
          obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (j + 1) (hin.le (by omega)))
          rw [e2]; exact hfn1
      have hopk : opOf P (τ.st k) = some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) ∨
          opOf P (τ.st k) = some (.Jcc .Eq l1) := by
        rcases Nat.lt_or_ge k (j + 2) with hk1 | hk2
        · rw [show k = j + 1 by omega]; exact .inl ho1
        · rw [show k = j + 2 by omega]
          obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (j + 1) (hin.le (by omega)))
          right; show P.prog.opAt _ _ = _
          rw [e2]; simp [MState.adv, MState.setFlags, hfn1, hpc1, at_, hq, hjcc]
      have nl : ∀ l, op ≠ .Label l := by
        rintro l rfl
        rcases hopk with h | h <;> cases Option.some.inj (hop.symm.trans h)
      have hcallj : ∃ opj, opOf P (τ.st j) = some opj ∧
          ((∃ f n, opj = .CallFunc f n) ∨ (∃ n, opj = .CallRt .ApplyMfa n) ∨ (∃ n, opj = .CallRt .ApplyFun n)) := by
        cases hopt : opOf P (τ.st j) with
        | none =>
          have hopt' : P.prog.opAt (τ.st j).func (τ.st j).m.pc = none := hopt
          simp [MachEv.AbiTable.calleeAt, hopt'] at hcal
        | some opj => exact ⟨opj, rfl, res_call hr hopt⟩
      have hchk_lab : HandlerChk P τ.st k → ∃ l, opOf P (τ.st k) = some (.Label l) := by
        rintro ⟨i0, rfl, ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩, hz0⟩
        obtain ⟨hpc6, hfn6, -⟩ := MacroWindow.handler_chk hP hin ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩ hz0
        obtain ⟨-, hres0⟩ := BeamcProofs.Sim.F0.step_call' hcal0 (τ.step i0 (hin.le (by omega)))
        obtain ⟨hres0', -, -⟩ := hres0
        rw [hP.next c0 hcr0] at hres0'
        obtain ⟨-, hfn0, -⟩ := hres0'
        obtain ⟨ops0, hops0⟩ : ∃ ops, P.prog.funcs[(τ.st i0).func]? = some ops := by
          cases hf' : P.prog.funcs[(τ.st i0).func]? with
          | some ops => exact ⟨ops, rfl⟩
          | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal0
        have hmf0 := hP.ops _ _ hops0
        obtain ⟨_, l_chk0, -, hlbl_chk0, -⟩ :=
          BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_not_cut_stub hsh0
        refine ⟨l_chk0, ?_⟩
        show P.prog.opAt (τ.st (i0 + 6)).func (τ.st (i0 + 6)).m.pc = _
        rw [hfn6.trans hfn0, hpc6, hq0]
        simp [MachEv.Prog.opAt, hops0, hmf0, hlbl_chk0]
      rcases hB with ⟨⟨hlt, e, he, hpc⟩, -⟩ | ⟨i, sb, -, -, hbk, -⟩ | ⟨i, ri, hi⟩ | h |
          ⟨i, rfl, ⟨hp', -, -, hnh⟩ | ⟨op', ho', he⟩ | ⟨_, _, l', -, -, -, -, hop', hcond⟩ | hchk⟩
      · obtain ⟨l, hl⟩ := (CL _ hlt e he).1 (by
          rcases Nat.lt_or_ge k (j + 2) with hk1 | hk2
          · have hk1' : k = j + 1 := by omega
            subst hk1'; rw [← hpc, hpc1]; omega
          · have hk2' : k = j + 2 := by omega
            subst hk2'
            obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (j + 1) (hin.le (by omega)))
            rw [← hpc, e2]; simp [MState.adv, MState.setFlags, hpc1])
        refine nl l (Option.some.inj (hop.symm.trans ?_))
        show P.prog.opAt _ _ = _
        rw [hfk_eq, at_, hpc, hfk_eq]
        rw [hfk_eq] at hl
        exact hl
      · exact nl _ (Option.some.inj (hop.symm.trans hbk))
      · rcases Nat.lt_trichotomy i j with h | rfl | h
        · exact no_nested hP (hin.le (by omega)) ri h (by omega) hr
        · exact ri.2 z
        · obtain rfl : i = j + 1 := by omega
          obtain ⟨⟨_, hc, -⟩, -⟩ := ri.1
          have ho1' : P.prog.opAt (τ.st (j + 1)).func (τ.st (j + 1)).m.pc =
              some (.CmpRI (P.W (τ.st j).func).p0.ri.cret 0#i32) := ho1
          simp [MachEv.AbiTable.calleeAt, ho1'] at hc
      · exact np h
      · rcases Nat.lt_or_ge i (j + 1) with hi1 | hi2
        · obtain rfl : i = j := by omega
          exact hnh.1 ⟨⟨⟨c, hcal, hcr⟩, q, hq, hres⟩, z⟩
        · obtain rfl : i = j + 1 := by omega
          exfalso
          obtain ⟨opj, hopj, hres_j'⟩ := hcallj
          obtain ⟨hltp, ci, hs, jj, c', hjj, hc', hpc', _⟩ := hp'
          have hfn1' : (τ.st (j + 1)).func = (τ.st j).func := hfn1
          generalize (τ.st (j + 1)).func = gf at hltp hs c' hjj hc' hpc' hfn1'
          subst hfn1'
          have hT := T _ code
          have hoj : (P.W (τ.st j).func).mf.ops.val[q.val]? = some opj := by
            rw [← hq, ← at_]; exact hopj
          have hres_j : BeamcProofs.RouteB.E2.ResOp opj := by
            rcases hres_j' with ⟨f, n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
            · have hc' : P.tbl.thunkOf f.val = some .applyMfaPacked := by
                have hopj' : P.prog.opAt (τ.st j).func (τ.st j).m.pc = some (.CallFunc f n) := hopj
                have hcal' := hcal
                unfold MachEv.AbiTable.calleeAt at hcal'
                rw [hopj'] at hcal'
                cases hth : P.tbl.thunkOf f.val with
                | none => simp [hth] at hcal'
                | some tk =>
                  simp [hth] at hcal'
                  subst hcal'
                  cases tk <;> simp [CutWhole.ResolverCallee] at hcr <;> rfl
              exact .inl ⟨f, n, uniq f hc', rfl⟩
            · exact .inr (.inl ⟨n, rfl⟩)
            · exact .inr (.inr ⟨n, rfl⟩)
          have hns := BeamcProofs.RouteB.Checker.ResolverTgt.noStep_cmp hres_j hoj (.inr hres)
            c' ((hT.inv ci hs).ok _ _ hc') (by omega)
          have ha := List.getElem?_eq_getElem hjj
          obtain ⟨c'', hc'', o, -⟩ := (hT.inv ci hs).get _ _ ha
          rw [hc'] at hc''; cases hc''
          cases o with
          | stepped hr' _ _ _ => exact hns.r _ _ hr'
          | inCall lo _ _ _ =>
            have hlt_b := (List.getElem?_eq_some_iff.mp (by assumption)).1
            have := hns.np
            omega
      · rcases Nat.lt_or_ge i (j + 1) with hi1 | hi2
        · obtain rfl : i = j := by omega
          obtain ⟨opj, h1, h2⟩ := hcallj
          cases Option.some.inj (h1.symm.trans ho')
          rcases h2 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact he
        · obtain rfl : i = j + 1 := by omega
          cases Option.some.inj (ho1.symm.trans ho')
          exact he
      · rcases Nat.lt_or_ge i (j + 1) with hi1 | hi2
        · obtain rfl : i = j := by omega
          obtain ⟨opj, h1, h2⟩ := hcallj
          cases Option.some.inj (h1.symm.trans hop')
          rcases h2 with ⟨_, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
        · obtain rfl : i = j + 1 := by omega
          cases Option.some.inj (ho1.symm.trans hop')
      · obtain ⟨l, hlab⟩ := hchk_lab hchk
        exact nl l (Option.some.inj (hop.symm.trans hlab))
    · rcases Nat.lt_or_ge k (j + 3) with h3 | h3
      · exact np (.inr ⟨j, h1, by omega, hr, hh, z⟩)
      · obtain rfl : k = j + 3 := by omega
        have uj := raised_unwind hP (hin.le (Nat.le_succ _)) hr hh z (RetSiteOf.not_stepAt_resolver (T _ code) uniq hr)
        exact np (.inl ⟨j + 2, by omega, .inl uj, fun m a b => by omega⟩)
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
    rcases hB with ⟨⟨hlt, e, he, hpc⟩, -⟩ | ⟨i, sb, -, -, hbk, -⟩ | ⟨i, ri, hi⟩ | h |
        ⟨i, rfl, ⟨-, -, nw⟩ | ⟨op', ho', he⟩ | ⟨_, _, l', -, -, -, -, hop', hcond⟩ | hchk⟩
    · -- a cut point is at a label
      obtain ⟨l, hl⟩ := (CL _ hlt e he).1 (by omega)
      obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st k).func]? = some ops := by
        cases hf' : P.prog.funcs[(τ.st k).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => rw [hf] at hf'; exact (code hf').elim
      have hmf := hP.ops _ _ hops
      subst hmf
      refine nl l (Option.some.inj (hop.symm.trans ?_))
      show P.prog.opAt _ _ = _
      rw [hpc]
      simpa [MachEv.Prog.opAt, hops] using hl
    · exact nl _ (Option.some.inj (hop.symm.trans hbk))
    · rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact no_nested hP (hin.le (Nat.le_of_lt h1)) ri h (by omega) hr
      · rcases hi with hi | ⟨hi, ht⟩
        · omega
        · have := tl ht
          omega
      · exact no_nested hP (hin.le (by omega)) rs h (by omega) ri.1
    · exact np h
    · exact nw.1 ⟨j, h1, h2, rs, tl⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | rfl
      · obtain ⟨-, -, -, op1, ho1, h5⟩ := resolver_at hP (hin.le (Nat.le_succ i)) rs h (by omega)
        cases Option.some.inj (ho1.symm.trans ho')
        rcases h5 with ⟨-, _, _, rfl⟩ | ⟨-, _, rfl⟩ | ⟨-, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact he
      · rcases res_call hr ho' with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact he
    · obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
        cases hf' : P.prog.funcs[(τ.st i).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [opOf, MachEv.Prog.opAt, hf'] at hop'
      obtain ⟨q, hlab, e⟩ := BeamcProofs.RouteB.Checker.BranchHopOf.step_jccTaken hops hop' hcond (τ.step i hin)
      have hop_lab : opOf P (τ.st (i + 1)) = some (.Label l') := by
        rw [e]
        simp only [opOf, MachEv.Prog.opAt, hops,
          Option.bind_eq_bind, Option.bind_some]
        exact hlab
      exact nl l' (Option.some.inj (hop.symm.trans hop_lab))
    · rcases hchk with ⟨i0, heq, ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩, hz0⟩
      obtain ⟨hpc6, hfn6, -⟩ := MacroWindow.handler_chk hP (by rwa [← heq]) ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩ hz0
      obtain ⟨-, hres0⟩ := BeamcProofs.Sim.F0.step_call' hcal0 (τ.step i0 (hin.le (by omega)))
      obtain ⟨hres0', -, -⟩ := hres0
      rw [hP.next c0 hcr0] at hres0'
      obtain ⟨-, hfn0, -⟩ := hres0'
      obtain ⟨ops0, hops0⟩ : ∃ ops, P.prog.funcs[(τ.st i0).func]? = some ops := by
        cases hf' : P.prog.funcs[(τ.st i0).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal0
      have hmf0 := hP.ops _ _ hops0
      obtain ⟨_, l_chk0, -, hlbl_chk0, -⟩ :=
        BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_not_cut_stub hsh0
      have hop_lab : opOf P (τ.st (i + 1)) = some (.Label l_chk0) := by
        rw [heq]
        show P.prog.opAt (τ.st (i0 + 6)).func (τ.st (i0 + 6)).m.pc = _
        rw [hfn6.trans hfn0, hpc6, hq0]
        simp [MachEv.Prog.opAt, hops0, hmf0, hlbl_chk0]
      exact nl l_chk0 (Option.some.inj (hop.symm.trans hop_lab))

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
