import BeamcProofs.RouteB.Checker.MacroFacts
import BeamcProofs.RouteB.Checker.MacroEmit
import BeamcProofs.RouteB.E2.ApplyMfaRun
import BeamcProofs.Sim.F0.FinishMach

/-!
# Inside a resolver's call (MACRO-FACTS 4; LV)

After an `ApplyMfa` resolver that returned, the run is at `CmpRI cret, 0`, then at the `Jcc Eq` it
does not take, then at the `CallInd` (or, in a tail call, the `FrameExit`): `resolver_ops` /
`tail_ops` read the ops off the producer's checks, `window_state` follows the run. None is a
runtime call and the machine runs at each, so no run ends there (`windowEnds_of`).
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
  next : (P.tbl.row (.thunk .applyMfaPacked)).resumes = .next

/-- **A state inside a resolver's call** runs, at an op that is no runtime call. -/
theorem window_state (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} {j : Nat}
    (hin : InLen τ.len j) (hw : InWindow P τ.st j) :
    (τ.st j).outcome = .running ∧ P.tbl.calleeAt P.prog (τ.st j).func (τ.st j).m.pc = none := by
  obtain ⟨i, hij, hj4, ⟨hcal, q, hq, hshape⟩, hret⟩ := hw
  have s0' := τ.step i (hin.le (by omega))
  obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hcal s0'
  unfold MachEv.RowSat at hrow
  obtain ⟨hres, hrun, -⟩ := hrow
  rw [hP.next] at hres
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
    · obtain ⟨l, n, a, b, c⟩ := resolver_ops h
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
    exact ⟨hrun, by simp [MachEv.AbiTable.calleeAt, o1]⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI o1 (τ.step (i + 1) (hin.le (by omega)))
  have f2 : (τ.st (i + 2)).func = (τ.st i).func := by rw [e2]; exact hfn
  have p2 : (τ.st (i + 2)).m.pc = (τ.st i).m.pc + 2 := by
    rw [e2]; simp [MState.adv, MState.setFlags, hpc]
  have r2 : (τ.st (i + 2)).outcome = .running := by rw [e2]; exact hrun
  have o2 : P.prog.opAt (τ.st (i + 2)).func (τ.st (i + 2)).m.pc = some (.Jcc .Eq l) := by
    rw [f2, p2, at_, h2]
  rcases Nat.lt_or_ge j (i + 3) with hj | hj
  · obtain rfl : j = i + 2 := by omega
    exact ⟨r2, by simp [MachEv.AbiTable.calleeAt, o2]⟩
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
  refine ⟨by rw [e3]; exact r2, ?_⟩
  rcases no3 with ⟨r, n, rfl⟩ | ⟨n, rfl⟩ <;> simp [MachEv.AbiTable.calleeAt, o3]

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
    B P τ.st (i + 1) ∨ Resolved P τ.st i := by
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
  · obtain ⟨i0, h1, h2, hr⟩ := hw
    rcases Nat.lt_or_ge i0 i with h | h
    · have := (window_state hP hi ⟨i0, h, by omega, hr⟩).2
      rw [hc] at this; cases this
    · obtain rfl : i0 = i := by omega
      exact .inr hr
  · exact .inl (b_of_produced (called i c hin out hc loud) out' hw)

end BeamcProofs.RouteB.Checker.MacroWindow
