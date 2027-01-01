import BeamcProofs.RouteB.Checker.MacroFacts
import BeamcProofs.RouteB.Checker.MacroEmit
import BeamcProofs.RouteB.E2.ApplyMfaRun
import BeamcProofs.Sim.F0.FinishMach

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
  obtain ⟨⟨p4, tramp_ok⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨not_stub, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have hc : cmp0_ok = true ∧ call_ok = true ∧ h1 ≠ opt_verify.seg.NONE := by
    cases cmp0_ok <;> cases call_ok <;> cases cmp1_ok <;> cases tramp_ok <;> simp at h
    by_cases hne : h1 = opt_verify.seg.NONE
    · subst hne; simp at h
    · exact ⟨rfl, rfl, hne⟩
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
    · exact .inl (b_of_produced (called i c hin out hc loud) out' hw hnh)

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

/-- **A raised `try/catch` `ApplyMfa` handler check**: its `CmpRI` (`i + 1`) and `Jcc Eq` (`i + 2`) are running,
at no runtime call, and the `Jcc Eq` is a `HandlerJump`. -/
theorem handler_state (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {i j : Nat}
    (hin : InLen τ.len j) (hij : i < j) (hj3 : j < i + 3)
    (hres : AtHandlerResolver P (τ.st i)) (z : (τ.st (i + 1)).m.regs P.arch.retReg = 0) :
    (τ.st j).outcome = .running ∧ P.tbl.calleeAt P.prog (τ.st j).func (τ.st j).m.pc = none ∧
      (j = i + 2 → HandlerJump P (τ.st (i + 2))) := by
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
  subst hmf
  obtain ⟨hcmp, l1, -, -, -, hjcc, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hshape
  have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
    intro m; simp [MachEv.Prog.opAt, hops]
  have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
      some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
    rw [hfn1, hpc1, at_, hq]; exact hcmp
  rcases Nat.lt_or_ge j (i + 2) with h1 | h2
  · obtain rfl : j = i + 1 := by omega
    exact ⟨hrun1, by simp [MachEv.AbiTable.calleeAt, ho1], fun h => by omega⟩
  · obtain rfl : j = i + 2 := by omega
    obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1 (τ.step (i + 1) hin)
    have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn1
    have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
      rw [e2]; simp [MState.adv, MState.setFlags, hpc1]
    have ho2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l1) := by
      rw [f2, p2, at_, hq]; exact hjcc
    refine ⟨by rw [e2]; exact hrun1, by simp [MachEv.AbiTable.calleeAt, ho2], fun _ => ?_⟩
    refine ⟨l1, ho2, ⟨q, c, by rw [p2, hq], by rw [f2, ← hq]; exact hcal, hcr, by rw [f2]; exact hshape⟩, ?_⟩
    rw [e2]; simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
    rw [hP.cret, z]; simp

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
  · obtain ⟨i, hij, hj3, hres, z⟩ := hh
    obtain ⟨⟨c, hcal, hcr⟩, q, hq, hshape⟩ := hres
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal (τ.step i (hin.le (by omega)))
    obtain ⟨hres, hrun1, -⟩ := hrow
    rw [hP.next c hcr] at hres
    obtain ⟨hpc1, hfn1, -⟩ := hres
    obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[(τ.st i).func]? = some ops := by
      cases hf' : P.prog.funcs[(τ.st i).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal
    have hmf := hP.ops _ _ hops
    subst hmf
    obtain ⟨hcmp, l1, -, -, -, hjcc, -, -, -⟩ := BeamcProofs.CertCheck.SegprodTrace.resolver_handler_call_spec hshape
    have at_ : ∀ m, P.prog.opAt (τ.st i).func m = (P.W (τ.st i).func).mf.ops.val[m]? := by
      intro m; simp [MachEv.Prog.opAt, hops]
    have ho1 : P.prog.opAt (τ.st (i + 1)).func (τ.st (i + 1)).m.pc =
        some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
      rw [hfn1, hpc1, at_, hq]; exact hcmp
    have finish : ∀ (τ' : Traj (edgeW P mabi) s0), InLen τ'.len (i + 2) →
        (∀ m, m ≤ i + 1 → τ'.st m = τ.st m) →
        (∀ m, m < j → τ'.ev m = τ.ev m) →
        (j = i + 1 → τ'.ev (i + 1) = []) →
        ∃ (τ'' : Traj (edgeW P mabi) s0) (k' : Nat), InLen τ''.len k' ∧ (F τ'').B k' ∧
          BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ''.ev k') =
            BeamcProofs.Opt.FullPassSound.eraseInternalEvents (runEvents τ.ev j) := by
      intro τ' hin' hst' hev' hev1
      have ho1' : P.prog.opAt (τ'.st (i + 1)).func (τ'.st (i + 1)).m.pc =
          some (.CmpRI (P.W (τ.st i).func).p0.ri.cret 0#i32) := by
        rw [hst' (i + 1) (by omega)]; exact ho1
      obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1' (τ'.step (i + 1) hin')
      have f2 : (τ'.st (i + 2)).func = (τ.st i).func := by rw [e2, hst' (i + 1) (by omega)]; exact hfn1
      have p2 : (τ'.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
        rw [e2, hst' (i + 1) (by omega)]; simp [MState.adv, MState.setFlags, hpc1]
      have ho2 : P.prog.opAt (τ'.st (i + 2)).func (τ'.st (i + 2)).m.pc = some (.Jcc .Eq l1) := by
        rw [f2, p2, at_, hq]; exact hjcc
      have hhj : HandlerJump P (τ'.st (i + 2)) := by
        refine ⟨l1, ho2, ⟨q, c, by rw [p2, hq], by rw [f2, ← hq]; exact hcal, hcr, by rw [f2]; exact hshape⟩, ?_⟩
        rw [e2, hst' (i + 1) (by omega)]
        simp only [MState.condition, MState.setFlags, MState.adv, cmpCond]
        rw [hP.cret, z]; simp
      have hrun2 : (τ'.st (i + 2)).outcome = .running := by
        rw [e2, hst' (i + 1) (by omega)]; exact hrun1
      have hoff2 : P.tbl.calleeAt P.prog (τ'.st (i + 2)).func (τ'.st (i + 2)).m.pc = none := by
        simp [MachEv.AbiTable.calleeAt, ho2]
      obtain ⟨tr2, t2, e_jcc⟩ := can τ' (i + 2) hin' hrun2 hoff2 P.runtime
      have q2 := silent_off e_jcc hoff2
      subst q2
      obtain ⟨τ'', hlen'', hst'', hev'', hj2⟩ := extend τ' hin' e_jcc
      have hhj'' : HandlerJump P (τ''.st (i + 2)) := by
        have := hst'' (i + 2) (by omega)
        rwa [this]
      refine ⟨τ'', i + 3, by rw [hlen'']; intro n hn; cases hn; exact Nat.le_refl _,
        by rw [(hF τ'').bounds]; exact b_of_handler hhj'', ?_⟩
      rw [runEvents_succ, hj2, List.append_nil, runEvents_congr (i + 2) hev'']
      rcases Nat.lt_or_ge j (i + 2) with hj1 | hj2'
      · obtain rfl : j = i + 1 := by omega
        rw [runEvents_succ, hev1 rfl, List.append_nil, runEvents_congr (i + 1) hev']
      · obtain rfl : j = i + 2 := by omega
        rw [runEvents_congr (i + 2) hev']
    rcases Nat.lt_or_ge j (i + 2) with hj1 | hj2'
    · obtain rfl : j = i + 1 := by omega
      have hoff1 : P.tbl.calleeAt P.prog (τ.st (i + 1)).func (τ.st (i + 1)).m.pc = none := by
        simp [MachEv.AbiTable.calleeAt, ho1]
      obtain ⟨tr1, t1, e_cmp⟩ := can τ (i + 1) hin hrun1 hoff1 P.runtime
      have q1 := silent_off e_cmp hoff1
      subst q1
      obtain ⟨τ1, hlen1, hst1, hev1, hj1'⟩ := extend τ hin e_cmp
      exact finish τ1 (by rw [hlen1]; intro n hn; cases hn; exact Nat.le_refl _) hst1 hev1 (fun _ => hj1')
    · obtain rfl : j = i + 2 := by omega
      exact finish τ hin (fun _ _ => rfl) (fun _ _ => rfl) (fun h => by omega)

/-- **What a walk boundary comes to**: over the ops the producer absorbs, the run comes to
a producer call, to the end of its activation, to an unwinding jump, or goes on in propagation
code. -/
def ComesTo (P : WProg World) (st : Nat → MachEv.State World) (k : Nat) : Prop :=
  ∃ i, k ≤ i ∧ (Produced P (st i) ∨ AtEnd P (st i) ∨ UnwindJump P (st i) ∨ InProp P st (i + 1))

/-- **From a boundary to a later one**: past the call it comes to, or where that call's stub comes
back (`back`), or where a resolver's call is done. -/
theorem next_boundary {st : Nat → MachEv.State World}
    (back : ∀ i sb, AtStub P (st i) sb → ∃ j, i < j ∧ AtBack P (st j) sb)
    (hnd : ∀ i, AtHandlerResolver P (st i) → (st (i + 1)).m.regs P.arch.retReg = 0 →
      HandlerJump P (st (i + 2)))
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
        · exact ⟨i + 3, by omega, b_of_handler (hnd i hnh.1 hnh.2)⟩
        · exact ⟨i + 1, by omega, b_of_produced hp hs hw hnh⟩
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
