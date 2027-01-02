import BeamcProofs.RouteB.Checker.MacroFacts
import BeamcProofs.RouteB.Checker.MacroEmit
import BeamcProofs.RouteB.E2.ApplyMfaRun
import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.CertCheck.SegprodLinkWalk
import BeamcProofs.CertCheck.SegprodAbsorbStep

/-!
# Inside a resolver's call (MACRO-FACTS 4; LV)

After an `ApplyMfa` resolver that returned, the run is at `CmpRI cret, 0`, then at the `Jcc Eq` it
does not take, then at the `CallInd` (in a tail call the window ends before the `FrameExit`, a
boundary): `resolver_ops` / `tail_ops` read the ops off the producer's checks, `window_state` follows
the run. None is a runtime call and the machine runs at each, so no run ends there (`windowEnds_of`).
-/

namespace BeamcProofs.RouteB.Checker.MacroWindow

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)

/-- An op read by the producer at `pos + k`. -/
theorem op_at {α} {v : alloc.vec.Vec α} {pos k i : Usize} {x : α} (hi : pos + k = ok i)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[pos.val + k.val]? = some x := by
  obtain ⟨lt, rfl⟩ := vidx_ok _ _ _ h
  have e : i.val = pos.val + k.val := by
    have := UScalar.add_equiv pos k
    rw [hi] at this; simp at this; exact this.2.1
  rw [← e]; exact List.getElem?_eq_getElem lt

set_option maxHeartbeats 2000000 in
/-- The three ops after a resolver the producer took for a call (`resolver_call_at`). -/
theorem resolver_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.resolver_call_at p mf pos = ok true) :
    ∃ l n, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.CallInd p.ri.cret n) := by
  unfold mach_verify.segprod.resolver_call_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, cmp⟩, hcmp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨jcc, hjcc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨call, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc : cmp = true ∧ jcc = true ∧ call = true := by
    clear hcmp hjcc hcall hmo hmo1 hmo2 hi hi2 hi3
    revert h
    cases cmp <;> cases jcc <;> cases call <;> simp
  obtain ⟨rfl, rfl, rfl⟩ := hc
  have e1 := op_at hi2 hmo
  have e2 := op_at hi3 hmo1
  have e3 := op_at hi hmo2
  have c1 : mo = .CmpRI p.ri.cret 0#i32 ∧ p = p1 := by
    cases mo <;> first
      | (simp at hcmp; done)
      | (rename_i a imm
         by_cases ha : a = p.ri.cret
         · subst ha
           simp only [↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at hcmp
           exact ⟨by rw [hcmp.2], hcmp.1⟩
         · simp [ha] at hcmp)
  obtain ⟨c1, rfl⟩ := c1
  have c2 : ∃ l, mo1 = .Jcc .Eq l := by
    cases mo1 <;> first
      | (simp at hjcc; done)
      | (rename_i c l
         cases c <;> first
           | exact ⟨l, rfl⟩
           | (simp at hjcc; done))
  have c3 : ∃ n, mo2 = .CallInd p.ri.cret n := by
    cases mo2 <;> first
      | (simp at hcall; done)
      | (rename_i r n
         simp only [ok.injEq, decide_eq_true_eq] at hcall
         exact ⟨n, by rw [hcall]⟩)
  obtain ⟨l, rfl⟩ := c2
  obtain ⟨n, rfl⟩ := c3
  subst c1
  exact ⟨l, n, e1, e2, e3⟩

set_option maxHeartbeats 2000000 in
/-- The ops after a resolver of a handler call (`resolver_handler_call_at`). -/
theorem resolver_handler_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.resolver_handler_call_at p mf pos = ok true) :
    ∃ l n, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.CallInd p.ri.cret n) := by
  unfold mach_verify.segprod.resolver_handler_call_at at h
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p1, cmp0_ok⟩, hcmp0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨h1, hh1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p2, call_ok⟩, hcall, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l_chk, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p3, cmp1_ok⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨h2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨p4, tramp_ok⟩, htramp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨not_stub, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rerr_not_stub, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i9, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc : cmp0_ok = true ∧ call_ok = true ∧ h1 ≠ opt_verify.seg.NONE := by
    cases cmp0_ok <;> cases call_ok <;> cases cmp1_ok <;> cases tramp_ok <;> simp at h
    refine ⟨rfl, rfl, ?_⟩
    intro hne
    rw [hne] at htramp
    simp at htramp
  obtain ⟨rfl, rfl, hne⟩ := hc
  have e1 := op_at hi2 hmo
  have e2 := op_at hi3 hmo1
  have e3 := op_at hi4 hmo2
  have c1 : mo = .CmpRI p.ri.cret 0#i32 ∧ p = p1 := by
    cases mo <;> first
      | (simp at hcmp0; done)
      | (rename_i a imm
         by_cases ha : a = p.ri.cret
         · subst ha
           simp only [↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at hcmp0
           exact ⟨by rw [hcmp0.2], hcmp0.1⟩
         · simp [ha] at hcmp0)
  obtain ⟨c1, rfl⟩ := c1
  have c2 : mo1 = .Jcc .Eq h1 := by
    cases mo1 <;> first
      | (dsimp only at hh1; have := Result.ok_injective hh1; exact absurd this.symm hne; done)
      | (rename_i c l
         cases c <;> first
           | (dsimp only at hh1; have := Result.ok_injective hh1; rw [this])
           | (dsimp only at hh1; have := Result.ok_injective hh1; exact absurd this.symm hne; done))
  have c3 : ∃ n, mo2 = .CallInd p.ri.cret n := by
    cases mo2 <;> first
      | (simp at hcall; done)
      | (rename_i r n
         simp only [ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at hcall
         exact ⟨n, by rw [hcall.2]⟩)
  obtain ⟨n, rfl⟩ := c3
  subst c1 c2
  exact ⟨h1, n, e1, e2, e3⟩

set_option maxHeartbeats 2000000 in
/-- The ops after a resolver of a tail call (`tail_mfa_at`). -/
theorem tail_ops {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Usize} (h : mach_verify.segprod.tail_mfa_at p mf pos = ok true) :
    ∃ l n, mf.ops.val[pos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      mf.ops.val[pos.val + 2]? = some (.Jcc .Eq l) ∧
      mf.ops.val[pos.val + 3]? = some (.FrameExit n) ∧
      mf.ops.val[pos.val + 4]? = some (.TailJmpInd p.ri.cret) := by
  unfold mach_verify.segprod.tail_mfa_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨d, hd, h⟩ := (bind_eq_ok _ _ _).mp h
  have all : a = true ∧ b = true ∧ c = true ∧ d = true := by
    clear ha hb hc hd hmo hmo1 hmo2 hmo3 hi hi2 hi3 hi4
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> simp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := all
  have e1 := op_at hi2 hmo
  have e2 := op_at hi3 hmo1
  have e3 := op_at hi4 hmo2
  have e4 := op_at hi hmo3
  have c1 : mo = .CmpRI p.ri.cret 0#i32 := by
    cases mo <;> first
      | (simp at ha; done)
      | (rename_i r imm
         by_cases hr : r = p.ri.cret
         · subst hr
           simp only [↓reduceIte, ok.injEq, decide_eq_true_eq] at ha
           rw [ha]
         · simp [hr] at ha)
  have c2 : ∃ l, mo1 = .Jcc .Eq l := by
    cases mo1 <;> first
      | (simp at hb; done)
      | (rename_i c l
         cases c <;> first
           | exact ⟨l, rfl⟩
           | (simp at hb; done))
  have c3 : ∃ n, mo2 = .FrameExit n := by
    cases mo2 <;> first
      | (simp at hc; done)
      | exact ⟨_, rfl⟩
  have c4 : mo3 = .TailJmpInd p.ri.cret := by
    cases mo3 <;> first
      | (simp at hd; done)
      | (simp only [ok.injEq, decide_eq_true_eq] at hd; rw [hd])
  obtain ⟨l, rfl⟩ := c2
  obtain ⟨n, rfl⟩ := c3
  subst c1 c4
  exact ⟨l, n, e1, e2, e3, e4⟩

open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroFacts
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- What ties the producer's calls to the program (`cutCtxOf`'s identities): each function's ops
are the ones the producer read, `cret` is the return register, and the packed resolver resumes at
the next op. -/
structure ProducerOf (P : WProg World) : Prop where
  ops : ∀ g ops, P.prog.funcs[g]? = some ops → ops = (P.W g).mf.ops.val
  cret : ∀ g, (P.W g).p0.ri.cret.val = P.arch.retReg
  next : ∀ c, ResolverCallee c → (P.tbl.row c).resumes = .next
  tramp : ∀ g ops, P.prog.funcs[g]? = some ops →
    BeamcProofs.CertCheck.SegprodTrace.LP (P.W g).mf (P.W g).p0.label_pos ∧
    BeamcProofs.CertCheck.SegprodTrace.LabelsBelow (P.W g).mf ∧
    BeamcProofs.Sim.F0.LabelsUnique (P.W g).mf.ops.val ∧
    ∀ r, (P.W g).p0.ri.rets.val[0]? = some r → r.val = P.arch.retReg

/-- **After a resolver that returned** the run is at the ops after it, in the same function, one by one up to the third:
the `CmpRI`, the `Jcc Eq` it does not take, then the `CallInd`, or a tail call's `FrameExit`. -/
theorem resolver_at (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat} (hin : InLen τ.len j)
    (hr : Resolved P τ.st i) (hij : i < j) (hj4 : j < i + 4) :
    (τ.st j).outcome = .running ∧ (τ.st j).func = (τ.st i).func ∧ (τ.st j).m.pc = (τ.st i).m.pc + (j - i) ∧
      ∃ op, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some op ∧
        ((j = i + 1 ∧ ∃ a v, op = .CmpRI a v) ∨ (j = i + 2 ∧ ∃ l, op = .Jcc .Eq l) ∨
          (j = i + 3 ∧ ((∃ r n, op = .CallInd r n) ∨ ∃ n, op = .FrameExit n))) := by
  obtain ⟨⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩, hret⟩ := hr
  have s0' := τ.step i (hin.le (by omega))
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal s0'
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, hrun, -⟩ := hrow
  rw [hP.next c hcr] at hres
  obtain ⟨hpc, hfn, -, -, -⟩ := hres
  -- the function's ops
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨l, op3, h1, h2, h3, no3⟩ : ∃ l op3,
      ops[(τ.st i).m.pc + 1]? = some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) ∧
      ops[(τ.st i).m.pc + 2]? = some (.Jcc .Eq l) ∧ ops[(τ.st i).m.pc + 3]? = some op3 ∧
      ((∃ r n, op3 = .CallInd r n) ∨ ∃ n, op3 = .FrameExit n) := by
    rw [hmf, hq]
    rcases hshape with h | h
    · rcases h with h | h
      · obtain ⟨l, n, a, b, c⟩ := resolver_ops h
        exact ⟨l, _, a, b, c, .inl ⟨_, _, rfl⟩⟩
      · obtain ⟨l, n, a, b, c⟩ := resolver_handler_ops h
        exact ⟨l, _, a, b, c, .inl ⟨_, _, rfl⟩⟩
    · obtain ⟨l, n, a, b, c, -⟩ := tail_ops h
      exact ⟨l, _, a, b, c, .inr ⟨_, rfl⟩⟩
  have at_ : ∀ k, P.prog.opAt (τ.st i).func k = ops[k]? := by
    intro k; simp [MachEv.Prog.opAt, hops]
  -- the compare
  have o1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by rw [hfn, hpc, at_, h1]
  rcases Nat.lt_or_ge j (i + 2) with hj | hj
  · obtain rfl : j = i + 1 := by omega
    exact ⟨hrun, hfn, by rw [hpc]; omega, _, o1, .inl ⟨rfl, _, _, rfl⟩⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc]
  have r2 : (τ.st (i + 2)).outcome = .running := by rw [e2]; exact hrun
  have o2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l) := by
    rw [f2, p2, at_, h2]
  rcases Nat.lt_or_ge j (i + 3) with hj | hj
  · obtain rfl : j = i + 2 := by omega
    exact ⟨r2, f2, by rw [p2]; omega, _, o2, .inr (.inl ⟨rfl, _, rfl⟩)⟩
  have hcond : (τ.st (i + 2)).m.condition .Eq = some false := by
    rw [e2]
    simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret]
    simpa using hret
  obtain ⟨-, e3⟩ := BeamcProofs.RouteB.E2.step_jccNot o2 hcond (τ.step (i + 2) (hin.le (by omega)))
  obtain rfl : j = i + 3 := by omega
  have o3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some op3 := by
    rw [e3]
    simp only [MState.adv]
    rw [f2, p2, at_, h3]
  exact ⟨by rw [e3]; exact r2, by rw [e3]; exact f2, by rw [e3]; simp only [MState.adv]; rw [p2]; omega, _, o3,
    .inr (.inr ⟨rfl, no3⟩)⟩

/-- **A state inside a resolver's call** runs, at one of the ops after the resolver. -/
theorem window_op (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat}
    (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    (τ.st j).outcome = .running ∧ ∃ op, P.prog.opAt (τ.st j).func (τ.st j).m.pc = some op ∧
      ((∃ a v, op = .CmpRI a v) ∨ (∃ c l, op = .Jcc c l) ∨ (∃ r n, op = .CallInd r n) ∨
        ∃ n, op = .FrameExit n) := by
  obtain ⟨i, hij, hj4, hr, -⟩ := hw
  obtain ⟨h1, -, -, op, ho, h⟩ := resolver_at hP hin hr hij hj4
  refine ⟨h1, op, ho, ?_⟩
  rcases h with ⟨-, h⟩ | ⟨-, l, h⟩ | ⟨-, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨_, l, h⟩)
  · exact .inr (.inr h)

/-- **A state inside a resolver's call** runs, at an op that is no runtime call. -/
theorem window_state (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat}
    (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    (τ.st j).outcome = .running ∧ P.tbl.calleeAt P.prog (τ.st j).func (τ.st j).m.pc = none := by
  obtain ⟨hr, op, ho, h⟩ := window_op hP hin hw
  refine ⟨hr, ?_⟩
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
    simp [MachEv.AbiTable.calleeAt, ho]

/-- **MACRO-FACTS 4**: no run ends inside a resolver's call. -/
theorem windowEnds_of (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat} {output : Trace}
    {final : Final} (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    ¬ MachEv.Ends P.arch mabi P.prog P.tbl (τ.st j) output final := by
  intro he
  obtain ⟨hr, hc⟩ := window_state hP hin hw
  obtain ⟨c, hc'⟩ := MacroEmit.ends_running hr he
  rw [hc] at hc'; cases hc'

/-- A position inside a stub after `i + 1` steps, with the stub entered before `i`, was inside at
`i` too. -/
theorem inStub_prev {st : Nat → MachEv.State World} {i : Nat} (h : InStub P st (i + 1)) :
    InStub P st i ∨ ∃ sb, AtStub P (st i) sb := by
  obtain ⟨i0, sb, hlt, hat, no⟩ := h
  rcases Nat.lt_or_ge i0 i with h' | h'
  · exact .inl ⟨i0, sb, h', hat, fun m h1 h2 => no m h1 (by omega)⟩
  · obtain rfl : i0 = i := by omega
    exact .inr ⟨sb, hat⟩


theorem runEvents_congr {ev ev' : Nat → Trace} : ∀ n, (∀ k, k < n → ev k = ev' k) →
    runEvents ev n = runEvents ev' n
  | 0, _ => by rw [runEvents_zero, runEvents_zero]
  | n + 1, h => by
    rw [runEvents_succ, runEvents_succ, runEvents_congr n fun k hk => h k (by omega),
      h n (Nat.lt_succ_self n)]

/-- A run cut at `j` and continued by one step. -/
theorem extend {T : Type} {edge : T → Trace → T → Prop} {a t : T} (τ : Traj edge a) {j : Nat}
    (hin : InLen τ.len j) {tr : Trace} (e : edge (τ.st j) tr t) :
    ∃ τ' : Traj edge a, τ'.len = some (j + 1) ∧ (∀ k, k ≤ j → τ'.st k = τ.st k) ∧
      (∀ k, k < j → τ'.ev k = τ.ev k) ∧ τ'.ev j = tr := by
  refine ⟨{ st := fun k => if k ≤ j then τ.st k else t
            ev := fun k => if k < j then τ.ev k else tr
            len := some (j + 1)
            start := by simp [τ.start]
            step := fun k hk => ?_ }, rfl, fun k hk => by simp [hk], fun k hk => by simp [hk],
    by simp⟩
  have hk' : k + 1 ≤ j + 1 := hk _ rfl
  rcases Nat.lt_or_ge k j with h | h
  · simp only [show k ≤ j by omega, show k + 1 ≤ j by omega, h, if_true]
    exact τ.step k (hin.le (by omega))
  · obtain rfl : k = j := by omega
    simpa using e

/-- A step at no runtime call emits nothing. -/
theorem silent_off {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (off : P.tbl.calleeAt P.prog s.func s.m.pc = none) : tr = [] := by
  cases h with
  | rtCall _ hc => rw [off] at hc; cases hc
  | _ => rfl

set_option maxHeartbeats 800000 in
/-- What the cold trampoline of a `resolver_handler_call_at` site contains:
`l_rerr` (`Label`, `MovRI cret, imm_nv` with `imm_nv` equal to `TERM_THE_NON_VALUE`, `Jmp l_chk`)
followed by `Label l_chk` at `rpos + 4`, `CmpRI cret, imm_chk` at `rpos + 5`, and `Jcc Eq, h1` at `rpos + 6`. -/
theorem resolver_tramp_spec {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {rpos : Usize} (hrh : mach_verify.segprod.resolver_handler_call_at p mf rpos = ok true)
    (hlp : BeamcProofs.CertCheck.SegprodTrace.LP mf p.label_pos)
    (hbelow : BeamcProofs.CertCheck.SegprodTrace.LabelsBelow mf) :
    mf.ops.val[rpos.val + 1]? = some (.CmpRI p.ri.cret 0#i32) ∧
      ∃ l_rerr l_chk h1 lp_rerr d_nv imm_nv imm_chk,
        mf.ops.val[rpos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
        p.label_pos.val[l_rerr.val]? = some lp_rerr ∧
        lp_rerr ≠ mach_verify.segprod.NOPOS ∧
        p.ri.rets.val[0]? = some d_nv ∧
        mf.ops.val[lp_rerr.val + 1]? = some (.MovRI d_nv imm_nv) ∧
        imm_nv = BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE ∧
        mf.ops.val[lp_rerr.val + 2]? = some (.Jmp l_chk) ∧
        mf.ops.val[rpos.val + 4]? = some (.Label l_chk) ∧
        mf.ops.val[rpos.val + 5]? = some (.CmpRI p.ri.cret imm_chk) ∧
        IScalar.hcast .U64 (IScalar.cast .I64 imm_chk) = BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE ∧
        mf.ops.val[rpos.val + 6]? = some (.Jcc .Eq h1) := by
  obtain ⟨hcmp0_s, l_rerr, l_chk, h1, hlr_ne, hlc_ne, hh1_ne, hj1, -, hlbl, ⟨imm_chk, hcmp1_s, himm_chk⟩, hj2, -, -⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec_tramp hrh
  refine ⟨hcmp0_s, l_rerr, l_chk, h1, ?_⟩
  have htramp : ∃ (lp_rerr : Usize) (d_nv : U8) (imm_nv : U64),
      p.label_pos.val[l_rerr.val]? = some lp_rerr ∧
      lp_rerr ≠ mach_verify.segprod.NOPOS ∧
      p.ri.rets.val[0]? = some d_nv ∧
      mf.ops.val[lp_rerr.val + 1]? = some (.MovRI d_nv imm_nv) ∧
      imm_nv = BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE ∧
      mf.ops.val[lp_rerr.val + 2]? = some (.Jmp l_chk) := by
    unfold mach_verify.segprod.resolver_handler_call_at at hrh
    dsimp only at hrh
    obtain ⟨i, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    split at hrh; · cases Result.ok_injective hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨p1, cmp0_ok⟩, hcmp0, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨i3, hi3, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo1, hmo1, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨l_rerr', hl_rerr, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo2, hmo2, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨p2, call_ok⟩, hcall, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨i5, hi5, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo3, hmo3, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨l_chk', hl_chk', hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨mo4, _, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨p3, cmp1_ok⟩, hcmp1', hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨⟨_, tramp_ok⟩, htramp, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    obtain ⟨_, -, hrh⟩ := (bind_eq_ok _ _ _).mp hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    split at hrh; swap; · cases Result.ok_injective hrh
    rename_i htrampt
    have hmo1_eq : mo1 = .Jcc .Eq l_rerr := by
      have hg := op_at hi3 hmo1
      simp only [show (2#usize).val = 2 from rfl] at hg
      rw [hj1] at hg; exact Option.some.inj hg.symm
    have hlr_eq : l_rerr' = l_rerr := by subst hmo1_eq; exact (Result.ok_injective hl_rerr).symm
    have hmo3_eq : mo3 = .Label l_chk := by
      have hg := op_at hi5 hmo3
      simp only [show (4#usize).val = 4 from rfl] at hg
      rw [hlbl] at hg; exact Option.some.inj hg.symm
    have hlc_eq : l_chk' = l_chk := by subst hmo3_eq; exact (Result.ok_injective hl_chk').symm
    rw [hlr_eq, hlc_eq] at htramp
    have hp1 : p1 = p := by
      cases mo <;> simp only at hcmp0 <;> first | (cases Result.ok_injective hcmp0; rfl) | (
        obtain ⟨_, _, hcmp0⟩ := (bind_eq_ok _ _ _).mp hcmp0
        cases Result.ok_injective hcmp0; rfl)
    have hp2 : p2 = p1 := by cases mo2 <;> cases Result.ok_injective hcall <;> rfl
    have hp3 : p3 = p2 := by
      cases mo4 <;> simp only at hcmp1' <;> first | (cases Result.ok_injective hcmp1'; rfl) | (
        obtain ⟨_, _, hcmp1'⟩ := (bind_eq_ok _ _ _).mp hcmp1'
        cases Result.ok_injective hcmp1'; rfl)
    have hp3p : p3 = p := hp3.trans (hp2.trans hp1)
    rw [hp3p] at htramp
    have hteq : tramp_ok = true := by simpa using htrampt
    rw [hteq] at htramp
    split at htramp; swap; · cases Result.ok_injective htramp
    split at htramp; swap; · cases Result.ok_injective htramp
    obtain ⟨_, -, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
    obtain ⟨⟨_, b'⟩, hrb, htramp⟩ := (bind_eq_ok _ _ _).mp htramp
    have hbt : b' = true := by simpa using (Prod.mk.inj (Result.ok_injective htramp)).2
    rw [hbt] at hrb
    split at hrb; swap; · cases Result.ok_injective hrb
    obtain ⟨idx2, hidx2, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
    obtain ⟨at0, hat0, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
    have hi2v : idx2.val = l_rerr.val := by have := Result.ok_injective hidx2; subst this; simp
    have hlp0 : p.label_pos.val[l_rerr.val]? = some at0 := by
      rw [alloc.vec.Vec.index_slice_index] at hat0
      obtain ⟨hlt, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hat0
      rw [← hi2v]; change p.label_pos.slice.val[idx2.val]? = some at0
      rw [List.getElem?_eq_getElem hlt, ← e]
    split at hrb; swap; · cases Result.ok_injective hrb
    rename_i hnopos
    have hlbl_rerr : at0 ≠ mach_verify.segprod.NOPOS := by simpa [bne_iff_ne] using hnopos
    obtain ⟨i10, hi10, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
    split at hrb; swap; · cases Result.ok_injective hrb
    obtain ⟨i12, hi12, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
    obtain ⟨mo6, hmo6, hrh_m⟩ := (bind_eq_ok _ _ _).mp hrb
    obtain ⟨⟨_, mov_ok⟩, hmov, hrh_m⟩ := (bind_eq_ok _ _ _).mp hrh_m
    obtain ⟨mo7, hmo7, hrh_m⟩ := (bind_eq_ok _ _ _).mp hrh_m
    obtain ⟨jmp_ok, hjmp, hrh_m⟩ := (bind_eq_ok _ _ _).mp hrh_m
    obtain ⟨b1, hb1, hrh_m⟩ := (bind_eq_ok _ _ _).mp hrh_m
    have hb1t : b1 = true := by simpa using (Prod.mk.inj (Result.ok_injective hrh_m)).2
    rw [hb1t] at hb1
    have hmovt : mov_ok = true := by cases mov_ok <;> simp at hb1; rfl
    have hjmpt : jmp_ok = true := by cases jmp_ok <;> simp [hmovt] at hb1; rfl
    have hm6 := op_at hi12 hmo6
    have hm7 := op_at hi10 hmo7
    simp only [show (1#usize).val = 1 from rfl] at hm6
    simp only [show (2#usize).val = 2 from rfl] at hm7
    have hmo6_eq : ∃ (d_nv : U8) (imm_nv : U64), p.ri.rets.val[0]? = some d_nv ∧ mo6 = .MovRI d_nv imm_nv ∧
        imm_nv = BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE := by
      cases mo6 <;> simp only at hmov <;> first
        | (cases Result.ok_injective hmov; simp at hmovt)
        | (rename_i d imm_nv
           obtain ⟨d', hd', hmov⟩ := (bind_eq_ok _ _ _).mp hmov
           obtain ⟨b2, hb2, hmov⟩ := (bind_eq_ok _ _ _).mp hmov
           have hpr := Prod.mk.inj (Result.ok_injective hmov)
           have hbt : b2 = true := by
             cases b2 with
             | true => rfl
             | false => exfalso; exact Bool.false_ne_true (hpr.2.trans hmovt)
           have hd_at : p.ri.rets.val[0]? = some d' := by
             obtain ⟨hlt, e⟩ := vidx_ok _ _ _ hd'
             change p.ri.rets.val[(0#usize).val]? = some d'
             rw [List.getElem?_eq_getElem hlt, ← e]
           have hboth : d = d' ∧ imm_nv = BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE := by
             rw [hbt] at hb2
             exact of_decide_eq_true (by simpa [beq_iff_eq] using hb2)
           exact ⟨d', imm_nv, hd_at, by rw [hboth.1], hboth.2⟩)
    have hmo7_eq : mo7 = .Jmp l_chk := by
      cases mo7 <;> simp only at hjmp <;> first
        | (rename_i lc; have : lc = l_chk := by
             have := Result.ok_injective hjmp
             exact of_decide_eq_true (this.trans hjmpt)
           rw [this])
        | (cases Result.ok_injective hjmp; simp at hjmpt)
    obtain ⟨d_nv, imm_nv, hd_at, rfl, himm_nv⟩ := hmo6_eq
    rw [hmo7_eq] at hm7
    exact ⟨at0, d_nv, imm_nv, hlp0, hlbl_rerr, hd_at, hm6, himm_nv, hm7⟩
  obtain ⟨lp_rerr, d_nv, imm_nv, hlp0, hlbl_rerr, hd_at, hm6, himm_nv, hm7⟩ := htramp
  exact ⟨lp_rerr, d_nv, imm_nv, imm_chk, hj1, hlp0, hlbl_rerr, hd_at, hm6, himm_nv, hm7, hlbl, hcmp1_s, himm_chk, hj2⟩

theorem local_step_jccTaken {s s' : MachEv.State World} {tr : Trace} {c : beamc_core.mach.Cond} {l : U32}
    {ops : List beamc_core.mach.MachOp} (hfun : P.prog.funcs[s.func]? = some ops)
    (hop : P.prog.opAt s.func s.m.pc = some (.Jcc c l)) (hcond : s.m.condition c = some true)
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    ∃ q, ops[q]? = some (.Label l) ∧ s' = { s with m := s.m.goto q } := by
  cases e with
  | localOp _ hops h _ =>
    rw [hfun] at hops; cases hops
    simp only [MachEv.Prog.opAt, hfun, Option.bind_eq_bind, Option.bind_some] at hop
    cases h with
    | jccTaken h1 _ hl => rw [hop] at h1; cases h1; exact ⟨_, hl, rfl⟩
    | jccNot h1 h2 => rw [hop] at h1; cases h1; rw [hcond] at h2; cases h2
    | _ => simp_all
  | rtCall _ hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all [MachEv.Prog.opAt]

theorem local_step_label {s s' : MachEv.State World} {tr : Trace} {l : U32}
    {ops : List beamc_core.mach.MachOp} (hfun : P.prog.funcs[s.func]? = some ops)
    (hop : P.prog.opAt s.func s.m.pc = some (.Label l))
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    s' = { s with m := s.m.adv } := by
  cases e with
  | localOp _ hops h _ =>
    rw [hfun] at hops; cases hops
    simp only [MachEv.Prog.opAt, hfun, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all [MachEv.Prog.opAt]

theorem local_step_movRI {s s' : MachEv.State World} {tr : Trace} {d : U8} {imm : U64}
    {ops : List beamc_core.mach.MachOp} (hfun : P.prog.funcs[s.func]? = some ops)
    (hop : P.prog.opAt s.func s.m.pc = some (.MovRI d imm))
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    s' = { s with m := (s.m.set d.val imm.bv).adv } := by
  cases e with
  | localOp _ hops h _ =>
    rw [hfun] at hops; cases hops
    simp only [MachEv.Prog.opAt, hfun, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all [MachEv.Prog.opAt]

theorem local_step_jmp {s s' : MachEv.State World} {tr : Trace} {l : U32}
    {ops : List beamc_core.mach.MachOp} (hfun : P.prog.funcs[s.func]? = some ops)
    (hop : P.prog.opAt s.func s.m.pc = some (.Jmp l))
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') :
    ∃ q, ops[q]? = some (.Label l) ∧ s' = { s with m := s.m.goto q } := by
  cases e with
  | localOp _ hops h _ =>
    rw [hfun] at hops; cases hops
    simp only [MachEv.Prog.opAt, hfun, Option.bind_eq_bind, Option.bind_some] at hop
    cases h with
    | jmp h1 hl => rw [hop] at h1; cases h1; exact ⟨_, hl, rfl⟩
    | _ => simp_all
  | rtCall _ hc _ _ => simp [MachEv.AbiTable.calleeAt, hop] at hc
  | _ => simp_all [MachEv.Prog.opAt]

/-- **A raised `try/catch` `ApplyMfa` handler check**: its `CmpRI` (`i + 1`), `Jcc Eq, l_rerr` (`i + 2`),
cold trampoline `Label l_rerr; MovRI cret, TERM_THE_NON_VALUE; Jmp l_chk` (`i + 3..i + 5`),
`Label l_chk` (`i + 6`), `CmpRI cret, TERM_THE_NON_VALUE` (`i + 7`), and `Jcc Eq, h1` (`i + 8`) are running,
at no runtime call, and `i + 8` is a `HandlerJump` with `retReg = TERM_THE_NON_VALUE`. -/
theorem handler_state (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat}
    (hin : InLen τ.len j) (hij : i < j) (hj9 : j < i + 9)
    (hres : AtHandlerResolver P (τ.st i)) (z : (τ.st (i + 1)).m.regs P.arch.retReg = 0) :
    (τ.st j).outcome = .running ∧ P.tbl.calleeAt P.prog (τ.st j).func (τ.st j).m.pc = none ∧
      (j = i + 8 → HandlerJump P (τ.st (i + 8)) ∧
        (τ.st (i + 8)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue) := by
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
  obtain ⟨hres', hrun1, -⟩ := hrow
  rw [hP.next c hcr] at hres'
  obtain ⟨hpc1, hfn1, -⟩ := hres'
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨hlp, hbelow, huniq, hrets0⟩ := hP.tramp _ _ hops
  subst hmf
  obtain ⟨hcmp0, l_rerr, l_chk, h1, lp_rerr, d_nv, imm_nv, imm_chk,
    hj1, hlp_rerr, hlbl_rerr, hd_nv, hmov, himm_nv, hjmp, hlbl_chk, hcmp1, himm_chk, hj2⟩ :=
    resolver_tramp_spec hshape hlp hbelow
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  have hnv_bv : imm_nv.bv = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [himm_nv]
    unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
    decide
  have hchk_bv : imm_chk.bv.signExtend 64 = BeamcProofs.Sim.MachEv.theNonValue := by
    have h1 := BeamcProofs.CertCheck.SegprodSound.imm_cast_bv (off := imm_chk) rfl rfl
    rw [himm_chk] at h1
    rw [← h1]
    unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
    decide
  have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn1, hpc1, at_, hq]; exact hcmp0
  rcases Nat.lt_or_ge j (i + 2) with h1' | h2'
  · obtain rfl : j = i + 1 := by omega
    exact ⟨hrun1, by simp [MachEv.AbiTable.calleeAt, ho1], fun h => by omega⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
  have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hq]; exact hj1
  rcases Nat.lt_or_ge j (i + 3) with h3 | h3
  · obtain rfl : j = i + 2 := by omega
    exact ⟨by rw [e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho2], fun h => by omega⟩
  have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp
  obtain ⟨q3, hq3_lbl, e3⟩ := local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2 (τ.step (i + 2) (hin.le (by omega)))
  have hq3_eq : q3 = lp_rerr.val := by
    obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
    rcases heq with heq | hlast
    · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
    · have := hbelow q3 l_rerr hq3_lbl
      have := hlp.1
      omega
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
  have ho3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
  rcases Nat.lt_or_ge j (i + 4) with h4 | h4
  · obtain rfl : j = i + 3 := by omega
    exact ⟨by rw [e3, e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho3], fun h => by omega⟩
  have e4 := local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have ho4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc =
      some (.MovRI d_nv imm_nv) := by
    rw [f4, p4, at_]; exact hmov
  rcases Nat.lt_or_ge j (i + 5) with h5 | h5
  · obtain rfl : j = i + 4 := by omega
    exact ⟨by rw [e4, e3, e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho4], fun h => by omega⟩
  have e5 := local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
  have hret5 : (τ.st (i + 5)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e5]; simp [MState.adv, MState.set, hrets0 d_nv hd_nv, hnv_bv]
  have ho5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_]; exact hjmp
  rcases Nat.lt_or_ge j (i + 6) with h6 | h6
  · obtain rfl : j = i + 5 := by omega
    exact ⟨by rw [e5, e4, e3, e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho5], fun h => by omega⟩
  obtain ⟨q6, hq6_lbl, e6⟩ := local_step_jmp (by rw [f5]; exact hops) ho5 (τ.step (i + 5) (hin.le (by omega)))
  have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
  have f6 : (τ.st (i + 6)).func = (τ.st i).func := by rw [e6]; exact f5
  have p6 : (τ.st (i + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
  have hret6 : (τ.st (i + 6)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e6]; exact hret5
  have ho6 : P.prog.opAt (τ.st (i + 6)).func (τ.st (i + 6)).m.pc = some (.Label l_chk) := by
    rw [f6, p6, at_]; exact hlbl_chk
  rcases Nat.lt_or_ge j (i + 7) with h7 | h7
  · obtain rfl : j = i + 6 := by omega
    exact ⟨by rw [e6, e5, e4, e3, e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho6], fun h => by omega⟩
  have e7 := local_step_label (by rw [f6]; exact hops) ho6 (τ.step (i + 6) (hin.le (by omega)))
  have f7 : (τ.st (i + 7)).func = (τ.st i).func := by rw [e7]; exact f6
  have p7 : (τ.st (i + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
  have hret7 : (τ.st (i + 7)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e7]; exact hret6
  have ho7 : P.prog.opAt (τ.st (i + 7)).func (τ.st (i + 7)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) := by
    rw [f7, p7, at_]; exact hcmp1
  rcases Nat.lt_or_ge j (i + 8) with h8 | h8
  · obtain rfl : j = i + 7 := by omega
    exact ⟨by rw [e7, e6, e5, e4, e3, e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho7], fun h => by omega⟩
  obtain rfl : j = i + 8 := by omega
  obtain ⟨-, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i + 7) (hin.le (by omega)))
  have f8 : (τ.st (i + 8)).func = (τ.st i).func := by rw [e8]; exact f7
  have p8 : (τ.st (i + 8)).m.pc = q.val + 6 := by
    rw [e8]; simp [MState.adv, MState.setFlags, p7]
  have hret8 : (τ.st (i + 8)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e8]; simp [MState.adv, MState.setFlags]; exact hret7
  have ho8 : P.prog.opAt (τ.st (i + 8)).func (τ.st (i + 8)).m.pc = some (.Jcc .Eq h1) := by
    rw [f8, p8, at_]; exact hj2
  refine ⟨by rw [e8, e7, e6, e5, e4, e3, e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho8], fun _ => ?_⟩
  refine ⟨⟨q, c, h1, p8, by rw [f8, ← hq]; exact hcal, hcr, by rw [f8]; exact hshape, ho8, ?_⟩, hret8⟩
  rw [e8]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
  rw [hP.cret, hret7, hchk_bv]; simp

/-- After a raised `AtHandlerResolver` call at `i`, the 8-op cold trampoline lands at `i + 9` with every
non-return register, memory, stack, frames, proc, outcome, and function identical to `i + 1`, and
`retReg = TERM_THE_NON_VALUE` (and records `pc(i + 2) = pc(i) + 2`). -/
theorem handler_land (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i : Nat}
    (hin : InLen τ.len (i + 9))
    (hres : AtHandlerResolver P (τ.st i)) (z : (τ.st (i + 1)).m.regs P.arch.retReg = 0) :
    (τ.st (i + 9)).func = (τ.st (i + 1)).func ∧
    (τ.st (i + 9)).frames = (τ.st (i + 1)).frames ∧
    (τ.st (i + 9)).entered = (τ.st (i + 1)).entered ∧
    (τ.st (i + 9)).stackTop = (τ.st (i + 1)).stackTop ∧
    (τ.st (i + 9)).stackLo = (τ.st (i + 1)).stackLo ∧
    (τ.st (i + 9)).outcome = (τ.st (i + 1)).outcome ∧
    (τ.st (i + 9)).proc = (τ.st (i + 1)).proc ∧
    (τ.st (i + 9)).m.env = (τ.st (i + 1)).m.env ∧
    (τ.st (i + 9)).m.mem = (τ.st (i + 1)).m.mem ∧
    (τ.st (i + 9)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue ∧
    (∀ r, r ≠ P.arch.retReg → (τ.st (i + 9)).m.regs r = (τ.st (i + 1)).m.regs r) ∧
    (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
  obtain ⟨hres', -, -⟩ := hrow
  rw [hP.next c hcr] at hres'
  obtain ⟨hpc1, hfn1, -⟩ := hres'
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨hlp, hbelow, huniq, hrets0⟩ := hP.tramp _ _ hops
  subst hmf
  obtain ⟨hcmp0, l_rerr, l_chk, h1, lp_rerr, d_nv, imm_nv, imm_chk,
    hj1, hlp_rerr, hlbl_rerr, hd_nv, hmov, himm_nv, hjmp, hlbl_chk, hcmp1, himm_chk, hj2⟩ :=
    resolver_tramp_spec hshape hlp hbelow
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  have hnv_bv : imm_nv.bv = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [himm_nv]
    unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
    decide
  have hchk_bv : imm_chk.bv.signExtend 64 = BeamcProofs.Sim.MachEv.theNonValue := by
    have h1 := BeamcProofs.CertCheck.SegprodSound.imm_cast_bv (off := imm_chk) rfl rfl
    rw [himm_chk] at h1
    rw [← h1]
    unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
    decide
  have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn1, hpc1, at_, hq]; exact hcmp0
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
  have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hq]; exact hj1
  have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp
  obtain ⟨q3, hq3_lbl, e3⟩ := local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2 (τ.step (i + 2) (hin.le (by omega)))
  have hq3_eq : q3 = lp_rerr.val := by
    obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
    rcases heq with heq | hlast
    · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
    · have := hbelow q3 l_rerr hq3_lbl
      have := hlp.1
      omega
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
  have ho3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
  have e4 := local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have ho4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc =
      some (.MovRI d_nv imm_nv) := by
    rw [f4, p4, at_]; exact hmov
  have e5 := local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
  have hret5 : (τ.st (i + 5)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e5]; simp [MState.adv, MState.set, hrets0 d_nv hd_nv, hnv_bv]
  have ho5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_]; exact hjmp
  obtain ⟨q6, hq6_lbl, e6⟩ := local_step_jmp (by rw [f5]; exact hops) ho5 (τ.step (i + 5) (hin.le (by omega)))
  have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
  have f6 : (τ.st (i + 6)).func = (τ.st i).func := by rw [e6]; exact f5
  have p6 : (τ.st (i + 6)).m.pc = q.val + 4 := by rw [e6]; exact hq6_eq
  have hret6 : (τ.st (i + 6)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e6]; exact hret5
  have ho6 : P.prog.opAt (τ.st (i + 6)).func (τ.st (i + 6)).m.pc = some (.Label l_chk) := by
    rw [f6, p6, at_]; exact hlbl_chk
  have e7 := local_step_label (by rw [f6]; exact hops) ho6 (τ.step (i + 6) (hin.le (by omega)))
  have f7 : (τ.st (i + 7)).func = (τ.st i).func := by rw [e7]; exact f6
  have p7 : (τ.st (i + 7)).m.pc = q.val + 5 := by rw [e7]; simp [MState.adv, p6]
  have hret7 : (τ.st (i + 7)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e7]; exact hret6
  have ho7 : P.prog.opAt (τ.st (i + 7)).func (τ.st (i + 7)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret imm_chk) := by
    rw [f7, p7, at_]; exact hcmp1
  obtain ⟨-, e8⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho7 (τ.step (i + 7) (hin.le (by omega)))
  have f8 : (τ.st (i + 8)).func = (τ.st i).func := by rw [e8]; exact f7
  have p8 : (τ.st (i + 8)).m.pc = q.val + 6 := by
    rw [e8]; simp [MState.adv, MState.setFlags, p7]
  have hret8 : (τ.st (i + 8)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e8]; simp [MState.adv, MState.setFlags]; exact hret7
  have ho8 : P.prog.opAt (τ.st (i + 8)).func (τ.st (i + 8)).m.pc = some (.Jcc .Eq h1) := by
    rw [f8, p8, at_]; exact hj2
  have hcond8 : (τ.st (i + 8)).m.condition .Eq = some true := by
    rw [e8]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, hret7, hchk_bv]; simp
  obtain ⟨q9, hq9, e9⟩ := local_step_jccTaken (by rw [f8]; exact hops) ho8 hcond8 (τ.step (i + 8) (hin.le (by omega)))
  have same : ∀ {a b : MachEv.State World} {ma}, b = { a with m := ma } →
      b.func = a.func ∧ b.frames = a.frames ∧ b.entered = a.entered ∧
      b.stackTop = a.stackTop ∧ b.stackLo = a.stackLo ∧ b.outcome = a.outcome ∧ b.proc = a.proc := by
    intro a b ma h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have s2 := same e2; have s3 := same e3; have s4 := same e4; have s5 := same e5
  have s6 := same e6; have s7 := same e7; have s8 := same e8; have s9 := same e9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, p2⟩
  · exact s9.1.trans (s8.1.trans (s7.1.trans (s6.1.trans (s5.1.trans (s4.1.trans (s3.1.trans s2.1))))))
  · exact s9.2.1.trans (s8.2.1.trans (s7.2.1.trans (s6.2.1.trans (s5.2.1.trans (s4.2.1.trans (s3.2.1.trans s2.2.1))))))
  · exact s9.2.2.1.trans (s8.2.2.1.trans (s7.2.2.1.trans (s6.2.2.1.trans (s5.2.2.1.trans (s4.2.2.1.trans (s3.2.2.1.trans s2.2.2.1))))))
  · exact s9.2.2.2.1.trans (s8.2.2.2.1.trans (s7.2.2.2.1.trans (s6.2.2.2.1.trans (s5.2.2.2.1.trans (s4.2.2.2.1.trans (s3.2.2.2.1.trans s2.2.2.2.1))))))
  · exact s9.2.2.2.2.1.trans (s8.2.2.2.2.1.trans (s7.2.2.2.2.1.trans (s6.2.2.2.2.1.trans (s5.2.2.2.2.1.trans (s4.2.2.2.2.1.trans (s3.2.2.2.2.1.trans s2.2.2.2.2.1))))))
  · exact s9.2.2.2.2.2.1.trans (s8.2.2.2.2.2.1.trans (s7.2.2.2.2.2.1.trans (s6.2.2.2.2.2.1.trans (s5.2.2.2.2.2.1.trans (s4.2.2.2.2.2.1.trans (s3.2.2.2.2.2.1.trans s2.2.2.2.2.2.1))))))
  · exact s9.2.2.2.2.2.2.trans (s8.2.2.2.2.2.2.trans (s7.2.2.2.2.2.2.trans (s6.2.2.2.2.2.2.trans (s5.2.2.2.2.2.2.trans (s4.2.2.2.2.2.2.trans (s3.2.2.2.2.2.2.trans s2.2.2.2.2.2.2))))))
  · have h9 : (τ.st (i + 9)).m.env = (τ.st (i + 8)).m.env := by rw [e9]; rfl
    have h8 : (τ.st (i + 8)).m.env = (τ.st (i + 7)).m.env := by rw [e8]; rfl
    have h7 : (τ.st (i + 7)).m.env = (τ.st (i + 6)).m.env := by rw [e7]; rfl
    have h6 : (τ.st (i + 6)).m.env = (τ.st (i + 5)).m.env := by rw [e6]; rfl
    have h5 : (τ.st (i + 5)).m.env = (τ.st (i + 4)).m.env := by rw [e5]; rfl
    have h4 : (τ.st (i + 4)).m.env = (τ.st (i + 3)).m.env := by rw [e4]; rfl
    have h3 : (τ.st (i + 3)).m.env = (τ.st (i + 2)).m.env := by rw [e3]; rfl
    have h2 : (τ.st (i + 2)).m.env = (τ.st (i + 1)).m.env := by rw [e2]; rfl
    exact h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2))))))
  · have h9 : (τ.st (i + 9)).m.mem = (τ.st (i + 8)).m.mem := by rw [e9]; rfl
    have h8 : (τ.st (i + 8)).m.mem = (τ.st (i + 7)).m.mem := by rw [e8]; rfl
    have h7 : (τ.st (i + 7)).m.mem = (τ.st (i + 6)).m.mem := by rw [e7]; rfl
    have h6 : (τ.st (i + 6)).m.mem = (τ.st (i + 5)).m.mem := by rw [e6]; rfl
    have h5 : (τ.st (i + 5)).m.mem = (τ.st (i + 4)).m.mem := by rw [e5]; rfl
    have h4 : (τ.st (i + 4)).m.mem = (τ.st (i + 3)).m.mem := by rw [e4]; rfl
    have h3 : (τ.st (i + 3)).m.mem = (τ.st (i + 2)).m.mem := by rw [e3]; rfl
    have h2 : (τ.st (i + 2)).m.mem = (τ.st (i + 1)).m.mem := by rw [e2]; rfl
    exact h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2))))))
  · rw [e9]; exact hret8
  · intro r hr
    have h9 : (τ.st (i + 9)).m.regs r = (τ.st (i + 8)).m.regs r := by rw [e9]; rfl
    have h8 : (τ.st (i + 8)).m.regs r = (τ.st (i + 7)).m.regs r := by rw [e8]; rfl
    have h7 : (τ.st (i + 7)).m.regs r = (τ.st (i + 6)).m.regs r := by rw [e7]; rfl
    have h6 : (τ.st (i + 6)).m.regs r = (τ.st (i + 5)).m.regs r := by rw [e6]; rfl
    have h5 : (τ.st (i + 5)).m.regs r = (τ.st (i + 4)).m.regs r := by
      rw [e5]; simp only [MState.adv, MState.set, hrets0 d_nv hd_nv]; simp [hr]
    have h4 : (τ.st (i + 4)).m.regs r = (τ.st (i + 3)).m.regs r := by rw [e4]; rfl
    have h3 : (τ.st (i + 3)).m.regs r = (τ.st (i + 2)).m.regs r := by rw [e3]; rfl
    have h2 : (τ.st (i + 2)).m.regs r = (τ.st (i + 1)).m.regs r := by rw [e2]; rfl
    exact h9.trans (h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2))))))

/-- After a raised `AtHandlerResolver` call at `i`, the cold trampoline reaches `Label l_chk` at `i + 6`
with `m.pc = (τ.st i).m.pc + 4`, `retReg = TERM_THE_NON_VALUE`, and every non-return register, memory,
stack, frames, proc, outcome, env, and function identical to `i + 1`. -/
theorem handler_chk (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i : Nat}
    (hin : InLen τ.len (i + 6))
    (hres : AtHandlerResolver P (τ.st i)) (z : (τ.st (i + 1)).m.regs P.arch.retReg = 0) :
    (τ.st (i + 6)).m.pc = (τ.st i).m.pc + 4 ∧
    (τ.st (i + 6)).func = (τ.st (i + 1)).func ∧
    (τ.st (i + 6)).frames = (τ.st (i + 1)).frames ∧
    (τ.st (i + 6)).entered = (τ.st (i + 1)).entered ∧
    (τ.st (i + 6)).stackTop = (τ.st (i + 1)).stackTop ∧
    (τ.st (i + 6)).stackLo = (τ.st (i + 1)).stackLo ∧
    (τ.st (i + 6)).outcome = (τ.st (i + 1)).outcome ∧
    (τ.st (i + 6)).proc = (τ.st (i + 1)).proc ∧
    (τ.st (i + 6)).m.env = (τ.st (i + 1)).m.env ∧
    (τ.st (i + 6)).m.mem = (τ.st (i + 1)).m.mem ∧
    (τ.st (i + 6)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue ∧
    (∀ r, r ≠ P.arch.retReg → (τ.st (i + 6)).m.regs r = (τ.st (i + 1)).m.regs r) := by
  obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
  obtain ⟨hres', -, -⟩ := hrow
  rw [hP.next c hcr] at hres'
  obtain ⟨hpc1, hfn1, -⟩ := hres'
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
    cases hf' : P.prog.funcs[(τ.st i).func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
  have hmf := hP.ops _ _ hops
  obtain ⟨hlp, hbelow, huniq, hrets0⟩ := hP.tramp _ _ hops
  subst hmf
  obtain ⟨hcmp0, l_rerr, l_chk, h1, lp_rerr, d_nv, imm_nv, imm_chk,
    hj1, hlp_rerr, hlbl_rerr, hd_nv, hmov, himm_nv, hjmp, hlbl_chk, -, -, -⟩ :=
    resolver_tramp_spec hshape hlp hbelow
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  have hnv_bv : imm_nv.bv = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [himm_nv]
    unfold BeamcCore.CertCheck.abi.TERM_THE_NON_VALUE BeamcProofs.Sim.MachEv.theNonValue
    decide
  have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn1, hpc1, at_, hq]; exact hcmp0
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
  have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l_rerr) := by
    rw [f2, p2, at_, hq]; exact hj1
  have hcond2 : (τ.st (i + 2)).m.condition .Eq = some true := by
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp
  obtain ⟨q3, hq3_lbl, e3⟩ := local_step_jccTaken (by rw [f2]; exact hops) ho2 hcond2 (τ.step (i + 2) (hin.le (by omega)))
  have hq3_eq : q3 = lp_rerr.val := by
    obtain ⟨l', hl', heq⟩ := hlp.2 l_rerr.val lp_rerr hlp_rerr hlbl_rerr
    rcases heq with heq | hlast
    · exact huniq l_rerr q3 lp_rerr.val hq3_lbl (by rwa [UScalar.eq_of_val_eq heq] at hl')
    · have := hbelow q3 l_rerr hq3_lbl
      have := hlp.1
      omega
  have f3 : (τ.st (i + 3)).func = (τ.st i).func := by rw [e3]; exact f2
  have p3 : (τ.st (i + 3)).m.pc = lp_rerr.val := by rw [e3]; exact hq3_eq
  have ho3 : P.prog.opAt (τ.st (i + 3)).func (τ.st (i + 3)).m.pc = some (.Label l_rerr) := by
    rw [f3, p3, at_, ← hq3_eq]; exact hq3_lbl
  have e4 := local_step_label (by rw [f3]; exact hops) ho3 (τ.step (i + 3) (hin.le (by omega)))
  have f4 : (τ.st (i + 4)).func = (τ.st i).func := by rw [e4]; exact f3
  have p4 : (τ.st (i + 4)).m.pc = lp_rerr.val + 1 := by rw [e4]; simp [MState.adv, p3]
  have ho4 : P.prog.opAt (τ.st (i + 4)).func (τ.st (i + 4)).m.pc = some (.MovRI d_nv imm_nv) := by
    rw [f4, p4, at_]; exact hmov
  have e5 := local_step_movRI (by rw [f4]; exact hops) ho4 (τ.step (i + 4) (hin.le (by omega)))
  have f5 : (τ.st (i + 5)).func = (τ.st i).func := by rw [e5]; exact f4
  have p5 : (τ.st (i + 5)).m.pc = lp_rerr.val + 2 := by rw [e5]; simp [MState.adv, MState.set]; omega
  have hret5 : (τ.st (i + 5)).m.regs P.arch.retReg = BeamcProofs.Sim.MachEv.theNonValue := by
    rw [e5]; simp [MState.adv, MState.set, hrets0 d_nv hd_nv, hnv_bv]
  have ho5 : P.prog.opAt (τ.st (i + 5)).func (τ.st (i + 5)).m.pc = some (.Jmp l_chk) := by
    rw [f5, p5, at_]; exact hjmp
  obtain ⟨q6, hq6_lbl, e6⟩ := local_step_jmp (by rw [f5]; exact hops) ho5 (τ.step (i + 5) (hin.le (by omega)))
  have hq6_eq : q6 = q.val + 4 := huniq l_chk q6 (q.val + 4) hq6_lbl hlbl_chk
  have same : ∀ {a b : MachEv.State World} {ma}, b = { a with m := ma } →
      b.func = a.func ∧ b.frames = a.frames ∧ b.entered = a.entered ∧
      b.stackTop = a.stackTop ∧ b.stackLo = a.stackLo ∧ b.outcome = a.outcome ∧ b.proc = a.proc := by
    intro a b ma h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have s2 := same e2; have s3 := same e3; have s4 := same e4; have s5 := same e5; have s6 := same e6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e6]; simp only [MState.goto, hq6_eq, hq]
  · exact s6.1.trans (s5.1.trans (s4.1.trans (s3.1.trans s2.1)))
  · exact s6.2.1.trans (s5.2.1.trans (s4.2.1.trans (s3.2.1.trans s2.2.1)))
  · exact s6.2.2.1.trans (s5.2.2.1.trans (s4.2.2.1.trans (s3.2.2.1.trans s2.2.2.1)))
  · exact s6.2.2.2.1.trans (s5.2.2.2.1.trans (s4.2.2.2.1.trans (s3.2.2.2.1.trans s2.2.2.2.1)))
  · exact s6.2.2.2.2.1.trans (s5.2.2.2.2.1.trans (s4.2.2.2.2.1.trans (s3.2.2.2.2.1.trans s2.2.2.2.2.1)))
  · exact s6.2.2.2.2.2.1.trans (s5.2.2.2.2.2.1.trans (s4.2.2.2.2.2.1.trans (s3.2.2.2.2.2.1.trans s2.2.2.2.2.2.1)))
  · exact s6.2.2.2.2.2.2.trans (s5.2.2.2.2.2.2.trans (s4.2.2.2.2.2.2.trans (s3.2.2.2.2.2.2.trans s2.2.2.2.2.2.2)))
  · have h6 : (τ.st (i + 6)).m.env = (τ.st (i + 5)).m.env := by rw [e6]; rfl
    have h5 : (τ.st (i + 5)).m.env = (τ.st (i + 4)).m.env := by rw [e5]; rfl
    have h4 : (τ.st (i + 4)).m.env = (τ.st (i + 3)).m.env := by rw [e4]; rfl
    have h3 : (τ.st (i + 3)).m.env = (τ.st (i + 2)).m.env := by rw [e3]; rfl
    have h2 : (τ.st (i + 2)).m.env = (τ.st (i + 1)).m.env := by rw [e2]; rfl
    exact h6.trans (h5.trans (h4.trans (h3.trans h2)))
  · have h6 : (τ.st (i + 6)).m.mem = (τ.st (i + 5)).m.mem := by rw [e6]; rfl
    have h5 : (τ.st (i + 5)).m.mem = (τ.st (i + 4)).m.mem := by rw [e5]; rfl
    have h4 : (τ.st (i + 4)).m.mem = (τ.st (i + 3)).m.mem := by rw [e4]; rfl
    have h3 : (τ.st (i + 3)).m.mem = (τ.st (i + 2)).m.mem := by rw [e3]; rfl
    have h2 : (τ.st (i + 2)).m.mem = (τ.st (i + 1)).m.mem := by rw [e2]; rfl
    exact h6.trans (h5.trans (h4.trans (h3.trans h2)))
  · rw [e6]; exact hret5
  · intro r hr
    have h6 : (τ.st (i + 6)).m.regs r = (τ.st (i + 5)).m.regs r := by rw [e6]; rfl
    have h5 : (τ.st (i + 5)).m.regs r = (τ.st (i + 4)).m.regs r := by
      rw [e5]; simp only [MState.adv, MState.set, hrets0 d_nv hd_nv]; simp [hr]
    have h4 : (τ.st (i + 4)).m.regs r = (τ.st (i + 3)).m.regs r := by rw [e4]; rfl
    have h3 : (τ.st (i + 3)).m.regs r = (τ.st (i + 2)).m.regs r := by rw [e3]; rfl
    have h2 : (τ.st (i + 2)).m.regs r = (τ.st (i + 1)).m.regs r := by rw [e2]; rfl
    exact h6.trans (h5.trans (h4.trans (h3.trans h2)))

/-- **MACRO-FACTS 5** (`Settles`): from inside a resolver's call some run reaches its end, silently.
`can`: a running state at no runtime call steps (the guard's `CanStep`, CUT-P-GUARD). -/
theorem settles_of {σ0 : State World} (hP : ProducerOf P)
    {F : ∀ τ : Traj (edgeW P mabi) s0, Followed P mabi σ0 τ} (hF : ∀ τ, FollowedAt (F τ))
    (can : ∀ (τ : Traj (edgeW P mabi) s0) j, InLen τ.len j →
      MachEv.CanStep P.arch mabi P.prog P.tbl (τ.st j)) : Settles F := by
  have go : ∀ d (τ : Traj (edgeW P mabi) s0) (i j : Nat), i < j → j + d = i + 4 →
      InLen τ.len j → Resolved P τ.st i →
      ∃ (τ' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ'.len k' ∧ AfterWindow P τ'.st k' ∧
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ'.ev k') =
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ.ev j) := by
    intro d
    induction d with
    | zero =>
      intro τ i j _ hj hin hr
      obtain rfl : j = i + 4 := by omega
      exact ⟨τ, i + 4, hin, ⟨i, hr, .inl rfl⟩, rfl⟩
    | succ d ih =>
      intro τ i j hij hj hin hr
      by_cases ht : j = i + 3 ∧ AtTailResolver P (τ.st i)
      · exact ⟨τ, j, hin, ⟨i, hr, .inr ht⟩, rfl⟩
      obtain ⟨run, off⟩ := window_state hP hin ⟨i, hij, by omega, hr, fun h => by
        by_contra hge
        exact ht ⟨by omega, h⟩⟩
      obtain ⟨tr, t, e⟩ := can τ j hin run off P.runtime
      have quiet := silent_off e off
      subst quiet
      obtain ⟨τ1, hlen, hst, hev, hj1⟩ := extend τ hin e
      have hr1 : Resolved P τ1.st i := by
        refine ⟨?_, ?_⟩
        · rw [hst i (by omega)]; exact hr.1
        · rw [hst (i + 1) (by omega)]; exact hr.2
      obtain ⟨τ2, k', h1, h2, h3⟩ := ih τ1 i (j + 1) (by omega) (by omega)
        (by rw [hlen]; intro n hn; cases hn; exact Nat.le_refl _) hr1
      refine ⟨τ2, k', h1, h2, h3.trans ?_⟩
      rw [runEvents_succ, hj1, List.append_nil, runEvents_congr j hev]
  intro τ j hin hw
  rcases hw with hw | hh
  · obtain ⟨i, hij, hj4, hr, -⟩ := hw
    obtain ⟨τ', k', h1, h2, h3⟩ := go (i + 4 - j) τ i j hij (by omega) hin hr
    exact ⟨τ', k', h1, by rw [(hF τ').bounds]; exact .inr (.inr (.inl h2)), h3⟩
  · obtain ⟨i, hij, hj9, hres, z⟩ := hh
    have goH : ∀ d (τ' : Traj (edgeW P mabi) s0) (j' : Nat), i < j' → j' + d = i + 9 →
        InLen τ'.len j' → AtHandlerResolver P (τ'.st i) →
        (τ'.st (i + 1)).m.regs P.arch.retReg = 0 →
        ∃ (τ'' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ''.len k' ∧ (F τ'').B k' ∧
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ''.ev k') =
            BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ'.ev j') := by
      intro d
      induction d with
      | zero =>
        intro τ' j' hij' hj' hin' hres' z'
        obtain rfl : j' = i + 9 := by omega
        have hhj := (handler_state hP (hin'.le (by omega)) (by omega : i < i + 8) (by omega) hres' z').2.2 rfl
        exact ⟨τ', i + 9, hin', by rw [(hF τ').bounds]; exact b_of_handler hhj.1, rfl⟩
      | succ d ih =>
        intro τ' j' hij' hj' hin' hres' z'
        obtain ⟨run, off, _⟩ := handler_state hP hin' hij' (by omega) hres' z'
        obtain ⟨tr, t, e⟩ := can τ' j' hin' run off P.runtime
        have quiet := silent_off e off
        subst quiet
        obtain ⟨τ1, hlen1, hst1, hev1, hj1⟩ := extend τ' hin' e
        have hres1 : AtHandlerResolver P (τ1.st i) := by rw [hst1 i (by omega)]; exact hres'
        have z1 : (τ1.st (i + 1)).m.regs P.arch.retReg = 0 := by rw [hst1 (i + 1) (by omega)]; exact z'
        obtain ⟨τ2, k', h1, h2, h3⟩ := ih τ1 (j' + 1) (by omega) (by omega)
          (by rw [hlen1]; intro n hn; cases hn; exact Nat.le_refl _) hres1 z1
        refine ⟨τ2, k', h1, h2, h3.trans ?_⟩
        rw [runEvents_succ, hj1, List.append_nil, runEvents_congr j' hev1]
    exact goH (i + 9 - j) τ j hij (by omega) hin hres z

/-- **What a walk boundary comes to**: over the ops the producer absorbs, the run comes to
a producer call, to the end of its activation, to an unwinding jump, or goes on in propagation
code. -/
def ComesTo (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop :=
  ∃ i, k ≤ i ∧ (Produced P (st i) ∨ AtEnd P (st i) ∨ UnwindJump P (st i) ∨ InProp P st (i + 1))

/-- **MACRO-FACTS 2**: a step that emits an external event ends at a boundary, or is a resolver's
that returned. `stubQuiet`: a cold stub's runtime call is a yield, an allocation or a stack growth
(`stub_at`, G7); `called`: any other runtime call the run comes to is a producer call (the walk's
position). -/
theorem emit_of {thunkOf : Nat → Option MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) (hP : ProducerOf P)
    {τ : Traj (edgeW P mabi) s0}
    (stubQuiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (called : ∀ i c, InLen τ.len (i + 1) → ¬ InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → ¬ MacroEmit.QuietCallee c →
      Produced P (τ.st i))
    {i : Nat} (hin : InLen τ.len (i + 1))
    (ne : BeamcProofs.Opt.FullPassSound.eraseInternalEvents (τ.ev i) ≠ []) :
    B P τ.st (i + 1) ∨ Resolved P τ.st i ∨
      (AtHandlerResolver P (τ.st i) ∧ (τ.st (i + 1)).m.regs P.arch.retReg = 0) := by
  have key : ∀ (s s' : MachEv.State World) (tr : Trace),
      MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s' →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr ≠ [] →
      ∃ c, P.tbl.calleeAt P.prog s.func s.m.pc = some c ∧ ¬ MacroEmit.QuietCallee c := by
    rw [htbl]
    exact fun _ _ _ h hne => MacroEmit.emit_callee h hne
  obtain ⟨c, hc, loud⟩ := key _ _ _ (τ.step i hin) ne
  have hi : InLen τ.len i := hin.le (Nat.le_succ i)
  have out : ¬ InStub P τ.st i := fun h => loud (stubQuiet i c hi h hc)
  have out' : ¬ InStub P τ.st (i + 1) := by
    intro h
    rcases inStub_prev h with h | ⟨sb, cc, l, hop, -⟩
    · exact out h
    · simp only [opOf] at hop
      simp [MachEv.AbiTable.calleeAt, hop] at hc
  by_cases hw : InWindow P τ.st (i + 1)
  · obtain ⟨i0, h1, h2, hr, h3⟩ := hw
    rcases Nat.lt_or_ge i0 i with h | h
    · have := (window_state hP hi ⟨i0, h, by omega, hr, fun ht => by have := h3 ht; omega⟩).2
      rw [hc] at this; cases this
    · obtain rfl : i0 = i := by omega
      exact .inr (.inl hr)
  · by_cases hnh : AtHandlerResolver P (τ.st i) ∧ (τ.st (i + 1)).m.regs P.arch.retReg = 0
    · exact .inr (.inr hnh)
    · exact .inl (b_of_produced (called i c hin out hc loud) out' hw hnh (by
        rintro ⟨i0, h1, h2, hr, hz⟩
        rcases Nat.lt_or_ge i0 i with hlt | hge
        · have := (handler_state hP hi hlt (by omega) hr hz).2.1
          rw [hc] at this; cases this
        · obtain rfl : i0 = i := by omega
          exact hnh ⟨hr, hz⟩))

/-- **From a boundary to a later one**: past the call it comes to, or where that call's stub comes
back (`back`), or where a resolver's call is done. -/
theorem next_boundary {st : Nat → MachEv.State World}
    (back : ∀ i sb, AtStub P (st i) sb → ∃ j, i < j ∧ AtBack P (st j) sb)
    (hnd : ∀ i, AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      HandlerJump P (st (i + 8)))
    {k : Nat} (h : ComesTo P st k) : ∃ k', k < k' ∧ B P st k' := by
  obtain ⟨i, hk, hp | he | hu | hi⟩ := h
  · by_cases hs : InStub P st (i + 1)
    · obtain ⟨i0, sb, hlt, hat, no⟩ := hs
      classical
      have ex : ∃ j, i0 < j ∧ AtBack P (st j) sb := back i0 sb hat
      have hj := Nat.find_spec ex
      have hmin : ∀ m, m < Nat.find ex → ¬ (i0 < m ∧ AtBack P (st m) sb) :=
        fun m hm => Nat.find_min ex hm
      have hgt : i + 1 < Nat.find ex := by
        by_contra hle
        exact no _ hj.1 (by omega) hj.2
      exact ⟨Nat.find ex, by omega, .inr (.inl ⟨i0, sb, hj.1, hat, hj.2,
        fun m h1 h2 h3 => hmin m h2 ⟨h1, h3⟩⟩)⟩
    · by_cases hw : InWindow P st (i + 1)
      · obtain ⟨i0, h1, h2, hr, -⟩ := hw
        exact ⟨i0 + 4, by omega, .inr (.inr (.inl ⟨i0, hr, .inl rfl⟩))⟩
      · by_cases hnh : AtHandlerResolver P (st i) ∧ (st (i + 1)).m.regs P.arch.retReg = 0
        · exact ⟨i + 9, by omega, b_of_handler (hnd i hnh.1 hnh.2)⟩
        · by_cases hinh : InHandler P st (i + 1)
          · obtain ⟨i0, h1, h2, hr, hz⟩ := hinh
            exact ⟨i0 + 9, by omega, b_of_handler (hnd i0 hr hz)⟩
          · exact ⟨i + 1, by omega, b_of_produced hp hs hw hnh hinh⟩
  · exact ⟨i + 1, by omega, b_of_end he⟩
  · exact ⟨i + 1, by omega, b_of_unwind hu⟩
  · exact ⟨i + 1, by omega, .inr (.inr (.inr (.inl hi)))⟩

/-- The last boundary at or before a position. -/
theorem last_boundary {st : Nat → MachEv.State World} (h0 : B P st 0) :
    ∀ j, ∃ k, k ≤ j ∧ B P st k ∧ ∀ m, k < m → m ≤ j → ¬ B P st m := by
  intro j
  induction j with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun m h1 h2 => by omega⟩
  | succ j ih =>
    by_cases h : B P st (j + 1)
    · exact ⟨j + 1, Nat.le_refl _, h, fun m h1 h2 => by omega⟩
    · obtain ⟨k, hk, hb, no⟩ := ih
      refine ⟨k, by omega, hb, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge j m with h' | h'
      · obtain rfl : m = j + 1 := by omega
        exact h
      · exact no m h1 h'

/-- **MACRO-FACTS 1**: a run has a boundary after every position, given one after every boundary. -/
theorem later_all {st : Nat → MachEv.State World} (h0 : B P st 0)
    (next : ∀ k, B P st k → ∃ k', k < k' ∧ B P st k') : ∀ j, ∃ k', j < k' ∧ B P st k' := by
  intro j
  obtain ⟨k, -, hb, no⟩ := last_boundary h0 j
  obtain ⟨k', h1, h2⟩ := next k hb
  exact ⟨k', by
    by_contra hc
    exact no k' h1 (by omega) h2, h2⟩

end BeamcProofs.RouteB.Checker.MacroWindow
