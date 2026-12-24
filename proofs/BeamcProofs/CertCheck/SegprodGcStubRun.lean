import BeamcProofs.CertCheck.SegprodGcStubTrack
import BeamcProofs.Sim.F0.FinishMach

/-!
# A run of the machine through a cold stub (MACRO-FACTS 1 and 2; G7)

`SegprodGcStubTrack.stub_comes_back` is about a trajectory of register states that takes the machine's
own step at every op but the stub's runtime call (`Local`) and resumes after the call (`Resumes`).
Here both come from a run of `MachEvStep` at the concrete ABI table: at a stub's op the function does
not change (`stub_step`: its ops are local ones, a yield, an allocation or a stack growth, whose rows
resume at the next op), and the op at each state follows from the ops before it (`stub_run`).

From a `Jcc` to a cold stub, on both sides of the branch:

* `stub_inside`: every state before the run is at the stub's `back` label is in the same function, at
  one of the stub's ops: no branch, and a runtime call there is a yield, an allocation or a stack
  growth (LV's `stubQuiet`);
* `stub_back`: a run that goes on for ever is at `Label back` after finitely many steps (LV's `back`).

Premises: the producer's label positions are the program's (`LabelsAgree`, `NoLabelNone`), and the
branch not taken goes on at `back` (`GoesOnAt`, what an accepted `jcc` gives: `jcc_stub_gc`).
-/

namespace BeamcProofs.CertCheck.SegprodGcStubRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.CertCheck.SegprodGcStub
open BeamcProofs.CertCheck.SegprodGcStubMach
open BeamcProofs.CertCheck.SegprodGcStubTrack

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W} {thunkOf : Nat → Option ThunkKind}
  {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
  {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}

/-- The runtime calls of a cold stub. -/
def StubCallee (c : Callee) : Prop := c = .rt .Yield ∨ c = .rt .GcAlloc ∨ c = .grow

/-- A run: `J` steps of the machine at the concrete ABI table. -/
def Steps (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : AbiTable W) (runtime : Runtime W) (st : Nat → State W) (J : Nat) : Prop :=
  ∀ i, i < J → ∃ tr, MachEvStep arch abi prog tbl runtime (st i) tr (st (i + 1))

theorem opAt_of {s : State W} {ops : List beamc_core.mach.MachOp} {f : Nat}
    (hops : prog.funcs[f]? = some ops) (hf : s.func = f) :
    prog.opAt s.func s.m.pc = ops[s.m.pc]? := by
  simp [Prog.opAt, hf, hops]

/-- A runtime call at a stub's op is one of the stub's. -/
theorem callee_of_stubOp {tbl : AbiTable W} {s : State W} {op : beamc_core.mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (h : StubOp p op) {c : Callee}
    (hc : tbl.calleeAt prog s.func s.m.pc = some c) : StubCallee c := by
  unfold AbiTable.calleeAt at hc
  rw [hop] at hc
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | h
  · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hc
  · rcases h with ⟨sym, rfl, h | h, -⟩ | ⟨⟨_, rfl⟩, -⟩
    · subst h; cases hc; exact .inl rfl
    · subst h; cases hc; exact .inr (.inl rfl)
    · cases hc; exact .inr (.inr rfl)
  · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;> cases hc

/-- **One step at a stub's op** stays in the function: the machine's own step, or the runtime call,
which resumes at the next op. -/
theorem stub_step {s s' : State W} {tr : Trace} {ops : List beamc_core.mach.MachOp} {f : Nat}
    {op : beamc_core.mach.MachOp} (hops : prog.funcs[f]? = some ops) (hf : s.func = f)
    (hop : ops[s.m.pc]? = some op) (h : StubOp p op)
    (e : MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime s tr s') :
    s'.func = f ∧ (¬ CallOp op → MachStep ops s.m s'.m) ∧ (CallOp op → s'.m.pc = s.m.pc + 1) := by
  have hat : prog.opAt s.func s.m.pc = some op := (opAt_of hops hf).trans hop
  by_cases hcall : CallOp op
  · obtain ⟨c, hc⟩ : ∃ c, (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func
        s.m.pc = some c := by
      unfold AbiTable.calleeAt
      rw [hat]
      rcases hcall with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨-, hrow⟩ := BeamcProofs.Sim.F0.step_call' hc e
    have hres : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).resumes = .next := by
      rcases callee_of_stubOp hat h hc with rfl | rfl | rfl <;> rfl
    unfold RowSat at hrow
    obtain ⟨hr, -⟩ := hrow
    rw [hres] at hr
    exact ⟨hr.2.1.trans hf, fun n => absurd hcall n, fun _ => hr.1⟩
  · have hc : (abiTable (W := W) arch thunkOf unpack exportOf).calleeAt prog s.func s.m.pc = none ∧
        (∀ x n, op ≠ .CallFunc x n) ∧ (∀ x n, op ≠ .CallInd x n) ∧ op ≠ .Ret ∧
        (∀ x, op ≠ .TailJmpFunc x) ∧ (∀ x, op ≠ .TailJmpInd x) ∧ (∀ x, op ≠ .FrameEnter x) ∧
        (∀ x, op ≠ .FrameExit x) ∧ op ≠ .Trap := by
      unfold AbiTable.calleeAt
      rw [hat]
      rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | h
      · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp
      · refine absurd ?_ hcall
        rcases h with ⟨sym, rfl, -⟩ | ⟨⟨_, rfl⟩, -⟩
        · exact .inl ⟨_, _, rfl⟩
        · exact .inr ⟨_, rfl⟩
      · rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl⟩ <;> simp
    obtain ⟨hc, n1, n2, n3, n4, n5, n6, n7, n8⟩ := hc
    refine ⟨?_, fun _ => ?_, fun h => absurd h hcall⟩
    all_goals
      cases e with
      | localOp _ hops' hm _ =>
        rw [hf, hops] at hops'
        cases hops'
        first | exact hf | exact hm
      | rtCall _ hc' => rw [hc] at hc'; cases hc'
      | callFunc _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n1 _ _)
      | callInd _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n2 _ _)
      | callXret _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n2 _ _)
      | ret _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) n3
      | retTop _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) n3
      | tailFunc _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n4 _)
      | tailInd _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n5 _)
      | xret _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n5 _)
      | xretTop _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n5 _)
      | jumpTable _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n5 _)
      | frameNop _ ho =>
        rw [hat] at ho
        rcases ho with ho | ho
        · exact absurd (Option.some.inj ho) (n6 _)
        · exact absurd (Option.some.inj ho) (n7 _)
      | frameEnter _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n6 _)
      | frameExit _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) (n7 _)
      | trap _ ho => rw [hat] at ho; exact absurd (Option.some.inj ho) n8

/-- **The run from a stub's label**: for `N` steps (the stub's length) it is in the function, at the
stub's ops; then it is at the label the stub jumps back to. -/
theorem stub_run (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) :
    ∃ N, ∀ (st : Nat → State W) (J : Nat), (st 0).func = f →
      mf.ops.val[(st 0).m.pc]? = some (.Label l) →
      Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st J →
      (∀ j, j ≤ J → j ≤ N → (st j).func = f) ∧
      (∀ j, j ≤ J → j < N → ∃ op, mf.ops.val[(st j).m.pc]? = some op ∧ StubOp p op) ∧
      (N ≤ J → mf.ops.val[(st N).m.pc]? = some (.Label stub.back)) := by
  obtain ⟨N, HN⟩ := stub_comes_back hla hnone hst
  refine ⟨N, fun st J hf0 h0 hs => ?_⟩
  -- the lock step so far
  have go : ∀ i, i ≤ J → i ≤ N → (∀ j, j ≤ i → (st j).func = f) ∧
      Local mf.ops.val (fun k => (st k).m) i ∧ Resumes mf.ops.val (fun k => (st k).m) i := by
    intro i
    induction i with
    | zero =>
      intro _ _
      refine ⟨fun j hj => ?_, fun k hk => absurd hk (Nat.not_lt_zero k),
        fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl : j = 0 := by omega
      exact hf0
    | succ i ih =>
      intro hiJ hiN
      obtain ⟨hf, hl, hr⟩ := ih (by omega) (by omega)
      obtain ⟨op, hop, hso⟩ := (HN (fun k => (st k).m) i h0 hl hr).1 i (Nat.le_refl i) (by omega)
      obtain ⟨tr, e⟩ := hs i (by omega)
      obtain ⟨g1, g2, g3⟩ := stub_step hops (hf i (Nat.le_refl i)) hop hso e
      refine ⟨fun j hj => ?_, fun k hk op' hop' hc => ?_, fun k hk op' hop' hc => ?_⟩
      · rcases Nat.lt_or_ge j (i + 1) with h | h
        · exact hf j (by omega)
        · obtain rfl : j = i + 1 := by omega
          exact g1
      · rcases Nat.lt_or_ge k i with h | h
        · exact hl k h op' hop' hc
        · obtain rfl : k = i := by omega
          obtain rfl : op = op' := Option.some.inj (hop.symm.trans hop')
          exact g2 hc
      · rcases Nat.lt_or_ge k i with h | h
        · exact hr k h op' hop' hc
        · obtain rfl : k = i := by omega
          obtain rfl : op = op' := Option.some.inj (hop.symm.trans hop')
          exact g3 hc
  obtain ⟨hf, hl, hr⟩ := go (min J N) (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  obtain ⟨h1, h2⟩ := HN (fun k => (st k).m) (min J N) h0 hl hr
  exact ⟨fun j a b => hf j (by omega), fun j a b => h1 j (by omega) b, fun a => h2 (by omega)⟩

/-- The branch to a stub: the machine is at the stub's label, or at the next op. -/
theorem jcc_step {s s' : State W} {tr : Trace} {tbl : AbiTable W}
    {ops : List beamc_core.mach.MachOp} {f : Nat}
    {c : beamc_core.mach.Cond} {l : Std.U32} (hops : prog.funcs[f]? = some ops) (hf : s.func = f)
    (hop : ops[s.m.pc]? = some (.Jcc c l))
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    s'.func = f ∧ (ops[s'.m.pc]? = some (.Label l) ∨ s'.m.pc = s.m.pc + 1) := by
  have hat : prog.opAt s.func s.m.pc = some (.Jcc c l) := (opAt_of hops hf).trans hop
  cases e with
  | localOp _ hops' h _ =>
    rw [hf, hops] at hops'
    cases hops'
    refine ⟨hf, ?_⟩
    cases h <;> simp_all [MState.goto, MState.adv, LabelAt]
  | rtCall _ hc => simp [AbiTable.calleeAt, hat] at hc
  | _ => simp_all

/-- The jump a branch not taken may go on with. -/
theorem jmp_step {s s' : State W} {tr : Trace} {tbl : AbiTable W}
    {ops : List beamc_core.mach.MachOp} {f : Nat}
    {l : Std.U32} (hops : prog.funcs[f]? = some ops) (hf : s.func = f)
    (hop : ops[s.m.pc]? = some (.Jmp l))
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    s'.func = f ∧ ops[s'.m.pc]? = some (.Label l) := by
  have hat : prog.opAt s.func s.m.pc = some (.Jmp l) := (opAt_of hops hf).trans hop
  cases e with
  | localOp _ hops' h _ =>
    rw [hf, hops] at hops'
    cases hops'
    refine ⟨hf, ?_⟩
    cases h <;> simp_all [MState.goto, MState.adv, LabelAt]
  | rtCall _ hc => simp [AbiTable.calleeAt, hat] at hc
  | _ => simp_all

/-- **From a branch to a cold stub back to `back`**, taken or not: there is a first arrival at
`Label back`, at most `N` steps on (`N` the same for every run), and up to it the run is in the
function at the stub's ops. -/
theorem stub_around (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) :
    ∃ N, ∀ (st : Nat → State W) (J : Nat) (c : beamc_core.mach.Cond), (st 0).func = f →
      mf.ops.val[(st 0).m.pc]? = some (.Jcc c l) → GoesOnAt mf.ops.val (st 0).m.pc stub.back →
      Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st J →
      ∃ n, 0 < n ∧ n ≤ N ∧ (∀ j, j ≤ J → j ≤ n → (st j).func = f) ∧
        (∀ j, 0 < j → j ≤ J → j < n → ∃ op, mf.ops.val[(st j).m.pc]? = some op ∧ StubOp p op) ∧
        (n ≤ J → mf.ops.val[(st n).m.pc]? = some (.Label stub.back)) := by
  obtain ⟨N, HN⟩ := stub_run (arch := arch) (abi := abi) (runtime := runtime) (W := W)
    (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf) hla hnone hst hops
  refine ⟨N + 2, fun st J c hf0 h0 hgo hs => ?_⟩
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · refine ⟨1, Nat.one_pos, by omega, fun j a _ => ?_, fun j a b => by omega, fun h => by omega⟩
    obtain rfl : j = 0 := by omega
    exact hf0
  obtain ⟨tr, e⟩ := hs 0 hJ
  obtain ⟨hf1, h1 | h1⟩ := jcc_step hops hf0 h0 e
  · obtain ⟨a1, a2, a3⟩ := HN (fun k => st (k + 1)) (J - 1) hf1 h1
      (fun i hi => hs (i + 1) (by omega))
    refine ⟨N + 1, by omega, by omega, fun j hj hjn => ?_, fun j h hj hjn => ?_, fun h => a3 (by omega)⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hp
      · exact hf0
      · have := a1 (j - 1) (by omega) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
    · have := a2 (j - 1) (by omega) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
  · rcases hgo with hb | hb
    · refine ⟨1, Nat.one_pos, by omega, fun j hj hjn => ?_, fun j h hj hjn => by omega, fun _ => ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hp
        · exact hf0
        · obtain rfl : j = 1 := by omega
          exact hf1
      · rw [show (st 1).m.pc = (st 0).m.pc + 1 from h1]; exact hb
    · have h1' : mf.ops.val[(st 1).m.pc]? = some (.Jmp stub.back) := by
        rw [show (st 1).m.pc = (st 0).m.pc + 1 from h1]; exact hb
      have h2 : 2 ≤ J → (st 2).func = f ∧ mf.ops.val[(st 2).m.pc]? = some (.Label stub.back) := by
        intro hJ2
        obtain ⟨tr2, e2⟩ := hs 1 (by omega)
        exact jmp_step hops hf1 h1' e2
      refine ⟨2, by omega, by omega, fun j hj hjn => ?_, fun j h hj hjn => ?_, fun h => (h2 h).2⟩
      · rcases Nat.lt_or_ge j 1 with h | h
        · obtain rfl : j = 0 := by omega
          exact hf0
        · rcases Nat.lt_or_ge j 2 with h' | h'
          · obtain rfl : j = 1 := by omega
            exact hf1
          · obtain rfl : j = 2 := by omega
            exact (h2 hj).1
      · obtain rfl : j = 1 := by omega
        exact ⟨_, h1', .inr (.inr (.inr (.inr ⟨_, rfl⟩)))⟩

/-- **Between the branch and `back`** (`stubQuiet`): a state the run comes to before `Label back` is
in the function, at one of the stub's ops; so it is at no `Jcc` (`StubOp.not_jcc`), and a runtime call
there is a yield, an allocation or a stack growth (`callee_of_stubOp`). -/
theorem stub_inside (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) {st : Nat → State W} {J : Nat}
    {c : beamc_core.mach.Cond} (hf0 : (st 0).func = f)
    (h0 : mf.ops.val[(st 0).m.pc]? = some (.Jcc c l))
    (hgo : GoesOnAt mf.ops.val (st 0).m.pc stub.back)
    (hs : Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st J)
    (hJ : 0 < J)
    (out : ∀ m, 0 < m → m ≤ J → prog.opAt (st m).func (st m).m.pc ≠ some (.Label stub.back)) :
    (st J).func = f ∧ ∃ op, prog.opAt (st J).func (st J).m.pc = some op ∧ StubOp p op := by
  obtain ⟨N, HN⟩ := stub_around (arch := arch) (abi := abi) (runtime := runtime) (W := W)
    (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf) hla hnone hst hops
  obtain ⟨n, hn, -, hf, hso, hb⟩ := HN st J c hf0 h0 hgo hs
  have hlt : J < n := by
    by_contra hge
    exact out n hn (by omega)
      ((opAt_of hops (hf n (by omega) (Nat.le_refl n))).trans (hb (by omega)))
  have hfJ := hf J (Nat.le_refl J) (by omega)
  obtain ⟨op, hop, hsop⟩ := hso J hJ (Nat.le_refl J) hlt
  exact ⟨hfJ, op, (opAt_of hops hfJ).trans hop, hsop⟩

/-- **A run that goes on comes back** (`back`). -/
theorem stub_back (hla : LabelsAgree p mf.ops.val) (hnone : NoLabelNone mf.ops.val)
    {l : Std.U32} {stub : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at p mf l = ok (some stub)) {f : Nat}
    (hops : prog.funcs[f]? = some mf.ops.val) {st : Nat → State W}
    {c : beamc_core.mach.Cond} (hf0 : (st 0).func = f)
    (h0 : mf.ops.val[(st 0).m.pc]? = some (.Jcc c l))
    (hgo : GoesOnAt mf.ops.val (st 0).m.pc stub.back)
    (hs : ∀ J, Steps arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime st J) :
    ∃ n, 0 < n ∧ prog.opAt (st n).func (st n).m.pc = some (.Label stub.back) := by
  obtain ⟨N, HN⟩ := stub_around (arch := arch) (abi := abi) (runtime := runtime) (W := W)
    (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf) hla hnone hst hops
  obtain ⟨n, hn, hle, hf, -, hb⟩ := HN st N c hf0 h0 hgo (hs N)
  exact ⟨n, hn, (opAt_of hops (hf n hle (Nat.le_refl n))).trans (hb hle)⟩

end BeamcProofs.CertCheck.SegprodGcStubRun
