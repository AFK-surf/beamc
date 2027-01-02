import BeamcProofs.RouteB.E2.T14MakeFun
import BeamcProofs.RouteB.Checker.WholeStep

/-!
# Where a plain step lands (`ExitFacts.next`; WHOLE-STEP, UNW-BOUNDARY, LV)

At a plain step of a listed path that goes on, the macro step from `k` ends in the same function, in no cold stub, in no
resolver's call and outside `Raising` (`next_run`).

* `Dull`: the ops such a macro step passes: no call of a function, no end of an activation, and of the runtime calls
  only `Yield`, `GcAlloc`, `BifCmp` and the stack growth, whose rows have no failure value (`quiet_exc`);
* `dull_step`: at such an op the machine stays in the function and goes to the next op or to a label;
* `nofail_dull`: so it lands at no call's check that fails: the op before a check is a call that has a failure value;
* `land`: from a position outside `Raising`, over such ops and no unwinding jump, the run stays outside `Raising`;
* `next_run`: the step's cases, as `PlainStay.kept_next`'s: a silent op, a tail resolver's `FrameExit`, a branch, a
  runtime call, and a cold stub.
-/

namespace BeamcProofs.RouteB.Checker.PlainLand

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.CallMove
open BeamcProofs.CertCheck.CutChecked (EmptyPos RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodLand (not_edgeStep)
open BeamcProofs.CertCheck.SegprodSound (call_exc_value_spec)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.Checker.AbsorbedOf
open BeamcProofs.RouteB.Checker.AheadStay
open BeamcProofs.RouteB.Checker.BranchHopOf
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptySel (label_end)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroPred
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.PlainStay
open BeamcProofs.RouteB.Checker.ResolverTgt (index_of)
open BeamcProofs.RouteB.Checker.RowStep
open BeamcProofs.RouteB.Checker.RunPos (OnGoto)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

private def reads0 : Reads := ⟨fun _ => 0, fun _ => 0, none, none, none⟩

/-! ## The runtime calls with no failure value -/

/-- The runtime calls a plain step makes by `CallRt`. -/
def QuietSym (s : beamc_core.mach.RtSym) : Prop :=
  s = .Yield ∨ s = .GcAlloc ∨ s = .BifCmp

/-- Their rows of `RT_ENTRIES` have no failure value. -/
theorem quiet_row {nt : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (h : mach_verify.linear.table.rt_row nt = ok (some r))
    (hn : nt = .Yield ∨ nt = .GcAlloc ∨ nt = .BifCmp) : r.result = .Own ∧ r.fail_sentinel = none := by
  obtain ⟨a, ha, hmem, hkey⟩ := BeamcProofs.RouteB.E2.rt_row_sound h
  unfold mach_verify.linear.table.RT_ENTRIES at ha
  simp [BeamcProofs.RouteB.E2.ctx_exc, BeamcProofs.RouteB.E2.ctx_stack_limit, BeamcProofs.RouteB.E2.ctx_saved_sp,
    lift] at ha
  subst ha
  simp [Std.Array.make] at hmem
  rcases hn with rfl | rfl | rfl <;>
    rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> simp_all

theorem quiet_exc {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize}
    {s : beamc_core.mach.RtSym} {k : U64} (hs : QuietSym s) :
    mach_verify.segprod.rt_exc_value p mf q s k ≠ ok true := by
  intro h
  unfold mach_verify.segprod.rt_exc_value at h
  obtain ⟨nt, hnt, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn : nt = .Yield ∨ nt = .GcAlloc ∨ nt = .BifCmp := by
    unfold abi_names.native_thunk.NativeThunk.from_rt at hnt
    rcases hs with rfl | rfl | rfl
    · exact .inl (Result.ok_injective hnt).symm
    · exact .inr (.inl (Result.ok_injective hnt).symm)
    · exact .inr (.inr (Result.ok_injective hnt).symm)
  cases o with
  | none => simp at h
  | some r =>
    obtain ⟨e1, e2⟩ := quiet_row ho hn
    simp [e1, e2, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, read_discriminant] at h

/-! ## The ops -/

/-- **An op a plain step passes.** -/
def Dull (op : beamc_core.mach.MachOp) : Prop :=
  (∀ f n, op ≠ .CallFunc f n) ∧ (∀ r n, op ≠ .CallInd r n) ∧ ¬ EndOp op ∧ ∀ s n, op = .CallRt s n → QuietSym s

theorem dull_stay {op : beamc_core.mach.MachOp} (h : StayOp op) : Dull op := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨nofun, nofun, id, fun _ _ e => by cases e; exact .inl rfl⟩
  · exact ⟨nofun, nofun, id, fun _ _ e => by cases e; exact .inr (.inl rfl)⟩
  · exact ⟨nofun, nofun, id, nofun⟩
  · exact ⟨nofun, nofun, id, fun _ _ e => by cases e; exact .inr (.inr rfl)⟩

theorem dull_stub {op : beamc_core.mach.MachOp} (h : BeamcProofs.RouteB.Checker.StubBounds.StubLike op) : Dull op :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, fun s n e => (h.2.2.2.2.2 s n e).elim .inl fun h => .inr (.inl h)⟩

/-- A call whose check may fail is no such op. -/
theorem call_exc_dull {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize}
    {op : beamc_core.mach.MachOp} (hat : mf.ops.val[q.val]? = some op) (d : Dull op) {k : U64} :
    mach_verify.segprod.call_exc_value p mf q k ≠ ok true := by
  intro h
  obtain ⟨op', ho, alt⟩ := call_exc_value_spec h
  obtain rfl : op' = op := Option.some.inj (ho.symm.trans hat)
  rcases alt with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨s, n, rfl, -⟩
  · exact d.1 _ _ rfl
  · exact d.2.1 _ _ rfl
  · rcases d.2.2.2 _ _ rfl with e | e | e <;> cases e
  · have hs := d.2.2.2 _ _ rfl
    unfold mach_verify.segprod.call_exc_value at h
    rw [index_of hat] at h
    simp only [bind_ok] at h
    rcases id hs with rfl | rfl | rfl <;> exact quiet_exc (p := p) (mf := mf) (q := q) (k := k) hs h

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- What the machine calls at such an op. -/
theorem dull_callee {s : MachEv.State World} {op : beamc_core.mach.MachOp} (hop : opOf P s = some op) (d : Dull op)
    {c : MachEv.Callee} (h : P.tbl.calleeAt P.prog s.func s.m.pc = some c) :
    (∃ y, QuietSym y ∧ c = .rt y) ∨ c = .grow := by
  have hop : P.prog.opAt s.func s.m.pc = some op := hop
  rcases callee_op hop h with ⟨y, n, e⟩ | ⟨n, e⟩ | ⟨f, n, e⟩ <;> subst e
  · refine .inl ⟨y, d.2.2.2 _ _ rfl, ?_⟩
    simp only [MachEv.AbiTable.calleeAt, hop] at h
    exact (Option.some.inj h).symm
  · simp only [MachEv.AbiTable.calleeAt, hop] at h
    exact .inr (Option.some.inj h).symm
  · exact absurd rfl (d.1 _ _)

/-- Such an op calls no resolver. -/
theorem dull_notRes {s : MachEv.State World} {op : beamc_core.mach.MachOp} (hop : opOf P s = some op) (d : Dull op) :
    ¬ ∃ c, P.tbl.calleeAt P.prog s.func s.m.pc = some c ∧ CutWhole.ResolverCallee c := by
  rintro ⟨c, h, hr⟩
  rcases dull_callee hop d h with ⟨y, q, rfl⟩ | rfl
  · rcases hr with e | e | e
    · cases e
    · cases e
      rcases q with q | q | q <;> cases q
    · cases e
      rcases q with q | q | q <;> cases q
  · rcases hr with e | e | e <;> cases e

section Table
variable {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
include htbl

/-- Its row resumes at the next op, and is no builtin's. -/
theorem dull_table {c : MachEv.Callee} (h : (∃ y, QuietSym y ∧ c = .rt y) ∨ c = .grow) :
    (P.tbl.row c).resumes = .next ∧ (P.tbl.row c).sem ≠ .bifDirect := by
  rw [htbl]
  rcases h with ⟨_, rfl | rfl | rfl, rfl⟩ | rfl <;> exact ⟨rfl, fun e => by cases e⟩

/-- **At such an op the machine stays in the function**, and goes to the next op or to a label. -/
theorem dull_step {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') {op : beamc_core.mach.MachOp}
    (hop : opOf P s = some op) (d : Dull op) :
    s'.func = s.func ∧ (s'.outcome = .running →
      s'.m.pc = s.m.pc + 1 ∨ ∃ l, P.prog.opAt s'.func s'.m.pc = some (.Label l)) := by
  have hop' : P.prog.opAt s.func s.m.pc = some op := hop
  cases h with
  | localOp _ hf st _ =>
    refine ⟨rfl, fun _ => ?_⟩
    cases st with
    | jmp _ hl => exact .inr ⟨_, label_land hf hl⟩
    | jccTaken _ _ hl => exact .inr ⟨_, label_land hf hl⟩
    | jccNot => exact .inl rfl
    | _ =>
      refine .inl ?_
      simp only [MState.adv, MState.alu_pc, MState.shift_pc, MState.floatNeg_pc, MState.fcmp,
        MState.setFlags, MState.set, MState.mulOvf, MState.load64, MState.store64, MState.divRem]
  | rtCall _ hcal _ hrow =>
    have hn := (dull_table htbl (dull_callee hop d hcal)).1
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    simp only [hn] at hres
    exact ⟨hres.2.1, fun _ => .inl hres.1⟩
  | callFunc _ h1 => exact absurd (Option.some.inj (hop'.symm.trans h1)) (d.1 _ _)
  | callInd _ h1 => exact absurd (Option.some.inj (hop'.symm.trans h1)) (d.2.1 _ _)
  | callXret _ h1 => exact absurd (Option.some.inj (hop'.symm.trans h1)) (d.2.1 _ _)
  | ret _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | retTop _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | tailFunc _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | tailInd _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | xret _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | xretTop _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | jumpTable _ h1 => cases Option.some.inj (hop'.symm.trans h1); exact absurd trivial d.2.2.1
  | frameNop _ _ _ => exact ⟨rfl, fun _ => .inl rfl⟩
  | frameEnter _ _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, fun _ => .inl hpc⟩
  | frameExit _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact ⟨rfl, fun _ => .inl hpc⟩
  | trap => exact ⟨rfl, fun h => by simp at h⟩

/-- **It lands at no check that fails.** -/
theorem nofail_dull (hP : ProducerOf P) {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') {op : beamc_core.mach.MachOp}
    (hop : opOf P s = some op) (d : Dull op) : ¬ AtFail P s' := by
  rintro ⟨run, q, l, imm, K, hpc, ho, -⟩
  obtain ⟨hf, hp⟩ := dull_step htbl h hop d
  have ho : P.prog.opAt s'.func s'.m.pc = some (.CmpRI (P.W s'.func).p0.ri.cret imm) := ho
  rcases hp run with hp | ⟨l', hl⟩
  swap
  · cases ho.symm.trans hl
  have code : P.prog.funcs[s'.func]? = some (P.W s'.func).mf.ops.val := by
    cases hfs : P.prog.funcs[s'.func]? with
    | none => simp [MachEv.Prog.opAt, hfs] at ho
    | some ops => rw [hP.ops _ _ hfs]
  obtain ⟨_, k, -, -, exc⟩ := K.cmp
  have hx := exc { (P.W s'.func).p0 with last_callind := q } rfl fun _ _ _ => rfl
  have hat : (P.W s'.func).mf.ops.val[q.val]? = some op := by
    have h1 : P.prog.opAt s.func s.m.pc = some op := hop
    rw [← hf, show s.m.pc = q.val by omega] at h1
    simpa [MachEv.Prog.opAt, code] using h1
  exact call_exc_dull hat d hx

/-- **It enters no propagation code**, where it is no unwinding jump. -/
theorem np_dull {st : Nat → MachEv.State World} {i : Nat} (np : ¬ InProp P st i) {op : beamc_core.mach.MachOp}
    (hop : opOf P (st i) = some op) (d : Dull op) (nu : ¬ UnwindJump P (st i)) : ¬ InProp P st (i + 1) := by
  rintro (⟨m, hm, hj, ch⟩ | ⟨m, hm, h2, hr, z⟩)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
    · exact np (.inl ⟨m, h, hj, fun q h1 h2 => ch q h1 (by omega)⟩)
    · rcases hj with h | ⟨c, hc, -, hs, -⟩
      · exact nu h
      · rcases hs with hs | ⟨y, n, hy, hya⟩
        · exact (dull_table htbl (dull_callee hop d hc)).2 hs
        · rw [hop] at hy
          cases hy
          rcases d.2.2.2 y n rfl with rfl | rfl | rfl <;> rcases hya with h | h | h | h <;> cases h
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
    · exact np (.inr ⟨m, h, by omega, hr, z⟩)
    · exact dull_notRes hop d hr.1

/-- **Over such ops and no unwinding jump the run stays in the function and outside `Raising`.** -/
theorem land (hP : ProducerOf P) {R : WRun P mabi} {k n : Nat} (hle : k ≤ n) (hin : InLen R.T.len n)
    (nr : ¬ Raising P R.T.st k)
    (H : ∀ m, k ≤ m → m < n → ∃ op, opOf P (R.T.st m) = some op ∧ Dull op ∧ ¬ UnwindJump P (R.T.st m)) :
    (R.T.st n).func = (R.T.st k).func ∧ ¬ Raising P R.T.st n := by
  induction n, hle using Nat.le_induction with
  | base => exact ⟨rfl, nr⟩
  | succ n hkn ih =>
    obtain ⟨hf, hr⟩ := ih (hin.le (Nat.le_succ n)) fun m a b => H m a (by omega)
    obtain ⟨op, ho, d, nu⟩ := H n hkn (Nat.lt_succ_self n)
    have h : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st n) (R.T.ev n) (R.T.st (n + 1)) := R.T.step n hin
    refine ⟨(dull_step htbl h ho d).1.trans hf, ?_⟩
    rintro (hq | hq | ⟨m, hm, hq⟩)
    · exact np_dull htbl (not_inProp_of hr) ho d nu hq
    · exact nofail_dull htbl hP h ho d hq
    · obtain rfl : n = m := by omega
      rcases hq with hq | ⟨sp, hq⟩
      · exact hr (.inr (.inl hq))
      · cases ho.symm.trans hq
        rcases d.2.2.2 _ _ rfl with e | e | e <;> cases e

end Table

/-! ## The ops the producer goes over -/

/-- **Outside a resolver's ops the ops a macro step passes before its call are such ops**, and no unwinding jumps. -/
theorem passed_dull {R : WRun P mabi} (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
    (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
    {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf) {g : Nat} (T : TableOf P g) {k i : Nat}
    (hin : InLen R.T.len i) (hf : (R.T.st k).func = g) (out : k < i → ¬ InRes P R.T.st k)
    (pass : ∀ m, k ≤ m → m < i → Passed P R.T.st m) : ∀ m, k ≤ m → m < i →
      ∃ op, opOf P (R.T.st m) = some op ∧ Dull op ∧ ¬ UnwindJump P (R.T.st m) := by
  have one : ∀ m, m < i → (R.T.st m).func = g → ¬ InRes P R.T.st m → Passed P R.T.st m →
      ∃ op, opOf P (R.T.st m) = some op ∧ Dull op := by
    intro m hm hfm nres hp
    subst hfm
    obtain ⟨code, ca, q, hpc, hr, -, ok'⟩ := hp.goto
    refine ⟨ca.op, call_opAt ca code hpc, ?_⟩
    rcases goto_op ca hr with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨r, n, h⟩ | ⟨_, _, h⟩
    · rw [h]; exact ⟨nofun, nofun, id, nofun⟩
    · rw [h]; exact ⟨nofun, nofun, id, nofun⟩
    · rw [h]; exact ⟨nofun, nofun, id, nofun⟩
    · exact absurd (inRes_of (τ := trajOf R) h0 hz thunk T (hin.le hm) rfl hpc hr ok' (.inl ⟨r, n, h⟩)) nres
    · rw [h]; exact ⟨nofun, nofun, id, nofun⟩
  have all : ∀ m, k ≤ m → m < i → (R.T.st m).func = g ∧ ¬ InRes P R.T.st m := by
    intro m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun h => ⟨hf, out h⟩
    | succ m hkm ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hp := pass m hkm (by omega)
      obtain ⟨op, ho, d⟩ := one m (by omega) h1 h2 hp
      have h : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st m) (R.T.ev m) (R.T.st (m + 1)) :=
        R.T.step m (hin.le (by omega))
      exact ⟨(dull_step htbl h ho d).1.trans h1, not_inRes_succ h2 hp.call⟩
  intro m a b
  obtain ⟨h1, h2⟩ := all m a b
  have hp := pass m a b
  obtain ⟨op, ho, d⟩ := one m b h1 h2 hp
  exact ⟨op, ho, d, hp.nu⟩

/-! ## The macro steps -/

section Run
variable {R : WRun P mabi} (hRB : R.B = B P R.T.st) (h0 : (R.T.st 0).frames = []) (hz : (R.T.st 0).m.pc = 0)
  (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f → P.tbl.thunkOf f.val = some .applyMfaPacked)
  {thunkOf : Nat → Option MachEv.ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} (htbl : P.tbl = MachEv.abiTable P.arch thunkOf unpack exportOf)
  (hP : ProducerOf P) {g : Nat} (T : TableOf P g) (hg : g < P.nfun) (CL : CutLabels P g) {k k' : Nat × Nat}
  {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k') (he : k.2 = R.E k.1) (run : BranchRun P R.T.st k.1)
  (nr : ¬ Raising P R.T.st k.1) (hf : (R.T.st k.1).func = g)
include hRB h0 hz thunk htbl hP T hg CL hop he run nr hf

/-- **At a call the producer pushed a step for**, which is no `Jmp`: over the ops before it, and past it. -/
theorem land_op {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j = some c) {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) (dl : Dull c.op)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ l, c.op ≠ .Jmp l)
    (nst : ∀ cond l, c.op = .Jcc cond l → mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none)
    (out : ¬ InRes P R.T.st k.1) : (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 := by
  have hopc : P.prog.opAt g c.pos.val = some c.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact c.atOp
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB nB
  obtain ⟨i, hki, hik, hsi, out', pass⟩ := to_call_out (τ := trajOf R) h0 hz thunk T CL hlt hin hB run hf a nl out
  have hsi : R.T.st i = movePc (R.T.st k) c.pos.val := hsi
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have hpi : (R.T.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hopi : opOf P (R.T.st i) = some c.op := by
    unfold opOf
    rw [hfi, hpi]
    exact hopc
  have hj := (T.inv ci hs).lt hc
  have hB1 : B P R.T.st (i + 1) := by
    refine b_after hg hs hj hc run hki hfi hpi nl out' pass ?_ ?_
    · rintro sb ⟨cd, l, h, hsb⟩
      rw [hfi, nst cd l (Option.some.inj (hopi.symm.trans h))] at hsb
      cases Result.ok_injective hsb
    · rintro ⟨h, -⟩
      exact dull_notRes hopi dl h
  obtain rfl : k' = i + 1 := by
    rcases Nat.lt_or_ge (i + 1) k' with h | h
    · exact absurd hB1 (nB _ (by show k < i + 1; omega) h)
    · have : i < k' := hik
      omega
  obtain ⟨h1, h2⟩ := land htbl hP (R := R) (Nat.le_of_lt hlt) hin nr fun m x y => by
    rcases Nat.lt_or_ge m i with h | h
    · exact passed_dull h0 hz thunk htbl T (hin.le (Nat.le_succ i)) hf (fun _ => out) pass m x h
    · obtain rfl : m = i := by omega
      refine ⟨c.op, hopi, dl, ?_⟩
      rintro (⟨l, -, np, -⟩ | ⟨l, _, _, h, -⟩)
      · refine np ?_
        unfold Produced
        rw [hfi]
        exact ⟨hg, ci, hs, _, c, hj, hc, hpi.symm, nl⟩
      · exact nj l (Option.some.inj (hopi.symm.trans h))
  exact ⟨h1.trans hf, h2⟩

omit hRB h0 hz thunk T hg CL run in
/-- **Over one op.** -/
theorem land_one (hk : k'.1 = k.1 + 1) {op : beamc_core.mach.MachOp} (hopk : opOf P (R.T.st k.1) = some op)
    (dl : Dull op) (nj : ∀ l, op ≠ .Jmp l) (nc : ∀ cond l, op ≠ .Jcc cond l) :
    (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 := by
  have hin : InLen R.T.len (k.1 + 1) := hop_succ hop he
  rw [hk]
  obtain ⟨h1, h2⟩ := land htbl hP (R := R) (Nat.le_succ k.1) hin nr fun m x y => by
    obtain rfl : m = k.1 := by omega
    refine ⟨op, hopk, dl, ?_⟩
    rintro (⟨l, h, -⟩ | ⟨l, _, _, h, -⟩)
    · exact nc _ l (Option.some.inj (hopk.symm.trans h))
    · exact nj l (Option.some.inj (hopk.symm.trans h))
  exact ⟨h1.trans hf, h2⟩

/-- **At a silent step**, a return's `FrameExit` too (as `AheadStay.kept_silent`). -/
theorem land_silent (F : WalkPos.FnFacts P g) (E0 : EntryLabel P g) {ci : Usize}
    (hs : ci.val < (P.X g).segs.val.length) {j : Nat} {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (hc : (P.W g).C ci j = some c) {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) (dl : Dull c.op)
    (nl : ∀ l, c.op ≠ .Label l) (nj : ∀ l, c.op ≠ .Jmp l) (nc : ∀ cond l, c.op ≠ .Jcc cond l)
    (off : P.tbl.calleeAt P.prog g c.pos.val = none) :
    (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 := by
  have far := land_op hRB h0 hz thunk htbl hP T hg CL hop he run nr hf hs hc a dl nl nj
    fun cond l h => absurd h (nc cond l)
  by_cases hx : ∃ f, c.op = .FrameExit f
  swap
  · exact far (run.out hf T.code a fun f h => hx ⟨f, h⟩)
  obtain ⟨f, hx⟩ := hx
  have a' := a
  generalize hy : c.entry = y at a'
  generalize hz' : ((R.T.st k.1).m.pc, d) = z at a'
  cases a' with
  | goto c' hx' hr _ _ _ _ =>
    subst hx'
    refine far (run.res c'.op ?_ (goto_notExit c' hr))
    have e : (R.T.st k.1).m.pc = c'.pos.val := congrArg Prod.fst hz'
    unfold opOf MachEv.Prog.opAt
    rw [hf, T.code, e]
    exact c'.atOp
  | refl =>
    have hpc : (R.T.st k.1).m.pc = c.pos.val := by
      rw [← hy] at hz'
      exact congrArg Prod.fst hz'
    have hopk : opOf P (R.T.st k.1) = some c.op := by
      unfold opOf MachEv.Prog.opAt
      rw [hf, T.code, hpc]
      exact c.atOp
    refine land_one htbl hP hop he nr hf ?_ hopk dl nj nc
    -- the `FrameExit` is the macro step's one op
    have ha : AbsorbLJ (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, c.sp) c.entry := by
      rw [hpc]
      exact .refl _
    obtain ⟨k, e⟩ := k
    obtain ⟨k', e'⟩ := k'
    rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, hlen, -⟩
    · exact absurd he (Nat.ne_of_lt h)
    have hlt : k < k' := hlt
    have hin : InLen R.T.len k' := fun n h => by
      have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
      omega
    rw [hRB] at hB nB
    obtain ⟨n, -, no, b1, -, pass⟩ := SilentRun.silent_run_at (τ := trajOf R) h0 hz thunk T hP F E0 hg hlt hin hB run
      hf hs hc ha nl nc off
    have hn : n = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact h
      · exfalso
        obtain ⟨code, ca, q, hp, hr, -⟩ := (pass k (Nat.le_refl k) (by omega)).goto
        have h1 : opOf P (R.T.st k) = some ca.op := call_opAt ca code hp
        exact goto_notExit ca hr f (Option.some.inj (h1.symm.trans (hopk.trans (by rw [hx]))))
    subst hn
    show k' = k + 1
    rcases Nat.lt_or_ge (k + 1) k' with h | h
    · exact absurd b1 (nB _ (by show k < k + 1; omega) h)
    · omega

/-- **At a cold stub's `Jcc`** (as `AheadStay.kept_stub`). `stub`: a position inside a stub is at one of its ops. -/
theorem land_stub (stub : ∀ m, InLen R.T.len m → InStub P R.T.st m → ∃ op, opOf P (R.T.st m) = some op ∧
      BeamcProofs.RouteB.Checker.StubBounds.StubLike op) {ci : Usize} (hs : ci.val < (P.X g).segs.val.length) {j : Nat}
    {c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} (hc : (P.W g).C ci j = some c) {cond : beamc_core.mach.Cond}
    {l : U32} (hj : c.op = .Jcc cond l) {sb : mach_verify.segprod.Stub}
    (hst : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb)) {d : I64}
    (a : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) c.entry) :
    (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 := by
  have nx : ∀ f, c.op ≠ .FrameExit f := fun f h => by rw [hj] at h; cases h
  have nl : ∀ l, c.op ≠ .Label l := fun l h => by rw [hj] at h; cases h
  have out := run.out hf T.code a nx
  have hopc : P.prog.opAt g c.pos.val = some (.Jcc cond l) := by
    unfold MachEv.Prog.opAt
    rw [T.code, ← hj]
    exact c.atOp
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, hB, nB, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k < k' := hlt
  have hin : InLen R.T.len k' := fun n h => by
    have := hlen (k' - 1) (by show k' - 1 < k'; omega) n h
    omega
  rw [hRB] at hB nB
  obtain ⟨i, hki, hik, hsi, -, pass⟩ := to_call_out (τ := trajOf R) h0 hz thunk T CL hlt hin hB run hf a nl out
  have hsi : R.T.st i = movePc (R.T.st k) c.pos.val := hsi
  have hki : k ≤ i := hki
  have hik : i < k' := hik
  have hfi : (R.T.st i).func = g := by rw [hsi]; exact hf
  have hpi : (R.T.st i).m.pc = c.pos.val := by rw [hsi]; rfl
  have hopi : opOf P (R.T.st i) = some (.Jcc cond l) := by
    unfold opOf
    rw [hfi, hpi]
    exact hopc
  have hat : AtStub P (R.T.st i) sb := ⟨cond, l, hopi, by rw [hfi]; exact hst⟩
  -- the stub's label is a boundary, so the run is inside the stub up to `k'`
  have inside : ∀ m, i < m → m < k' → ¬ AtBack P (R.T.st m) sb := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro h1 h2 hb
      exact nB m (by show k < m; omega) h2 (.inr (.inl ⟨i, sb, h1, hat, hb, fun m' a b => ih m' b a (by omega)⟩))
  have ops : ∀ m, i ≤ m → m < k' → ∃ op, opOf P (R.T.st m) = some op ∧ Dull op ∧
      (i < m → ∀ c l, op ≠ .Jcc c l) := by
    intro m x y
    rcases Nat.lt_or_eq_of_le x with h | rfl
    · obtain ⟨op, ho, hs⟩ := stub m (hin.le (Nat.le_of_lt y)) ⟨i, sb, h, hat, fun m' a b => inside m' a (by omega)⟩
      exact ⟨op, ho, dull_stub hs, fun _ => hs.1⟩
    · exact ⟨_, hopi, ⟨nofun, nofun, id, nofun⟩, fun h => absurd h (Nat.lt_irrefl _)⟩
  obtain ⟨h1, h2⟩ := land htbl hP (R := R) (Nat.le_of_lt hlt) hin nr fun m x y => by
    rcases Nat.lt_or_ge m i with h | h
    · exact passed_dull h0 hz thunk htbl T (hin.le (Nat.le_of_lt hik)) hf (fun _ => out) pass m x h
    obtain ⟨op, ho, dl, nc⟩ := ops m h y
    refine ⟨op, ho, dl, ?_⟩
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rintro (⟨l', h1, -⟩ | ⟨l', p, sf, h1, hp, h3⟩)
      · exact nc h _ l' (Option.some.inj (ho.symm.trans h1))
      · -- the step before was at the `CallRt Raise`
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨op', ho', dl', -⟩ := ops m (by omega) (by omega)
        have st1 : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st m) (R.T.ev m) (R.T.st (m + 1)) :=
          R.T.step m (hin.le (Nat.le_of_lt y))
        have st2 : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st (m + 1)) (R.T.ev (m + 1))
          (R.T.st (m + 1 + 1)) := R.T.step (m + 1) (hin.le y)
        obtain ⟨e1, e2⟩ := dull_step htbl st1 ho' dl'
        rcases e2 (edge_running st2) with e2 | ⟨l2, e2⟩
        · have h4 : P.prog.opAt (R.T.st m).func (R.T.st m).m.pc = some op' := ho'
          rw [e1, show p = (R.T.st m).m.pc by omega, h4] at h3
          cases h3
          rcases dl'.2.2.2 _ _ rfl with h | h | h <;> cases h
        · have h4 : P.prog.opAt (R.T.st (m + 1)).func (R.T.st (m + 1)).m.pc = some (.Jmp l') := h1
          cases h4.symm.trans e2
    · rintro (⟨l', -, np, -⟩ | ⟨l', _, _, h1, -⟩)
      · refine np ?_
        unfold Produced
        rw [hfi]
        exact ⟨hg, ci, hs, _, c, (T.inv ci hs).lt hc, hc, hpi.symm, nl⟩
      · cases hopi.symm.trans h1
  exact ⟨h1.trans hf, h2⟩

end Run

/-! ## The plain step -/

/-- **A boundary outside propagation code is in no resolver's call.** -/
theorem noWindow_boundary {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) {R : WRun P mabi} {k : Nat}
    (hin : InLen R.T.len k) (hB : B P R.T.st k) (np : ¬ InProp P R.T.st k) : ¬ InWindow P R.T.st k := by
  rintro ⟨i, h1, h2, rs, tl⟩
  obtain ⟨-, hf, hp, op, ho, h4⟩ := resolver_at (τ := trajOf R) S.prod hin rs h1 h2
  by_cases hx : ∃ f, op = .FrameExit f
  swap
  · refine RunBounds.not_inRes (τ := trajOf R) S.prod hin (fun g hg => ?_)
      (fun g hg => cutLabels_of (S.facts g hg) (S.fn g hg).entry) S.uniq hB np ho (fun f h => hx ⟨f, h⟩)
      ⟨i, h1, h2, rs.1, fun ⟨_, _, z, _⟩ => rs.2 z⟩
    obtain ⟨ops, hops⟩ := Option.ne_none_iff_exists'.mp hg
    exact (S.fn g (S.all g ops hops)).table
  obtain ⟨f, rfl⟩ := hx
  have hk : k = i + 3 := by
    rcases h4 with ⟨-, _, _, h⟩ | ⟨-, _, h⟩ | ⟨h, -⟩
    · cases h
    · cases h
    · exact h
  obtain ⟨-, q, hq, hr | ht⟩ := rs.1
  · -- the third op of a call is the `CallInd`
    obtain ⟨_, n, -, -, h3⟩ : ∃ l n,
        (P.W (R.T.st i).func).mf.ops.val[q.val + 1]? = some (.CmpRI (P.W (R.T.st i).func).p0.ri.cret 0#i32) ∧
        (P.W (R.T.st i).func).mf.ops.val[q.val + 2]? = some (.Jcc .Eq l) ∧
        (P.W (R.T.st i).func).mf.ops.val[q.val + 3]? = some (.CallInd (P.W (R.T.st i).func).p0.ri.cret n) := by
      rcases hr with hr | hr
      · exact resolver_ops hr
      · exact MacroWindow.resolver_handler_ops hr
    have ho : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.FrameExit f) := ho
    have hf : (R.T.st k).func = (R.T.st i).func := hf
    have hp : (R.T.st k).m.pc = (R.T.st i).m.pc + (k - i) := hp
    rw [hf, show (R.T.st k).m.pc = q.val + 3 by omega] at ho
    cases hfs : P.prog.funcs[(R.T.st i).func]? with
    | none => simp [MachEv.Prog.opAt, hfs] at ho
    | some ops =>
      rw [S.prod.ops _ _ hfs] at hfs
      simp [MachEv.Prog.opAt, hfs, h3] at ho
  · have := tl ⟨q, hq, ht⟩
    omega

theorem noHandler_boundary {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) {R : WRun P mabi}
    (r : RunStat R) {k g : Nat} (hin : InLen R.T.len k) (hB : B P R.T.st k) (np : ¬ InProp P R.T.st k)
    (hg : g < P.nfun) (hfg : (R.T.st k).func = g) : ¬ InHandler P R.T.st k := by
  rintro ⟨q, hq1, hq9, hresq, hz⟩
  have res_call_h : ∀ {s : MachEv.State World} {op : beamc_core.mach.MachOp},
      AtHandlerResolver P s → opOf P s = some op →
      (∃ f n, op = .CallFunc f n) ∨ (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n := by
    rintro s op ⟨⟨c, hcal, hr⟩, -⟩ ho
    have ho' : P.prog.opAt s.func s.m.pc = some op := ho
    unfold MachEv.AbiTable.calleeAt at hcal
    rw [ho'] at hcal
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
  obtain ⟨l_rerr, l_chk, h1l, d_nv, imm_nv, imm_chk, hrns, hrc, hcc, hops_q⟩ :=
    WholeStep.handler_ops_at S.prod (τ := trajOf R) hin hq1 (by omega : k < q + 9) hresq hz
  have hops_q' : ∀ m, q < m → m ≤ k →
      (R.T.st m).func = (R.T.st q).func ∧
      ((m = q + 1 ∧ opOf P (R.T.st m) = some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) ∧ (R.T.st m).m.pc ≠ 0) ∨
       (m = q + 2 ∧ opOf P (R.T.st m) = some (.Jcc .Eq l_rerr) ∧ (R.T.st m).m.pc ≠ 0) ∨
       (m = q + 3 ∧ opOf P (R.T.st m) = some (.Label l_rerr)) ∨
       (m = q + 4 ∧ opOf P (R.T.st m) = some (.MovRI d_nv imm_nv) ∧ (R.T.st m).m.pc ≠ 0) ∨
       (m = q + 5 ∧ opOf P (R.T.st m) = some (.Jmp l_chk) ∧ (R.T.st m).m.pc ≠ 0) ∨
       (m = q + 6 ∧ opOf P (R.T.st m) = some (.Label l_chk)) ∨
       (m = q + 7 ∧ opOf P (R.T.st m) = some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret imm_chk) ∧ (R.T.st m).m.pc ≠ 0) ∨
       (m = q + 8 ∧ opOf P (R.T.st m) = some (.Jcc .Eq h1l) ∧ (R.T.st m).m.pc ≠ 0)) := hops_q
  obtain ⟨hf_kq, ho_k⟩ := hops_q' k hq1 (Nat.le_refl _)
  have hfq : (R.T.st q).func = g := hf_kq.symm.trans hfg
  change mach_verify.segprod.stub_at (P.W (R.T.st q).func).p0 (P.W (R.T.st q).func).mf l_rerr = ok none at hrns
  change mach_verify.segprod.cut_of (P.W (R.T.st q).func).p0 l_rerr = ok opt_verify.seg.NONE at hrc
  change mach_verify.segprod.cut_of (P.W (R.T.st q).func).p0 l_chk = ok opt_verify.seg.NONE at hcc
  rw [hfq] at hrns hrc hcc
  rcases hB with ⟨⟨hlt, e, he, hpc'⟩, -⟩ | ⟨i_s, sb, hi_s, hat_s, hbk_s, hno_s⟩ | ⟨i_w, hres_w, hi_w⟩ | h |
      ⟨i_m, hk_eq, ⟨-, -, -, -, nhj⟩ | ⟨op', ho', he⟩ | ⟨q', c', l', hpq', -, -, hrh', hop', -⟩ | hchk⟩
  · have he' : e < (P.X g).cert.cut.cuts.val.length := by rwa [← hfg]
    have hpc'' : (R.T.st k).m.pc = cutPc (P.X g) e := by rwa [← hfg]
    have at_ : ∀ m, P.prog.opAt g m = (P.W g).mf.ops.val[m]? := by
      intro m; simp [MachEv.Prog.opAt, (S.fn g hg).table.code]
    have cut_lbl_ne0 : ∀ {op_k : beamc_core.mach.MachOp}, opOf P (R.T.st k) = some op_k →
        (R.T.st k).m.pc ≠ 0 → ∃ l', op_k = .Label l' := by
      intro op_k hok hne0
      have hok' : (P.W g).mf.ops.val[cutPc (P.X g) e]? = some op_k := by
        change P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some op_k at hok
        rw [hfg, hpc'', at_] at hok; exact hok
      have hcl := cutLabels_of (S.facts g hg) (S.fn g hg).entry e he'
      obtain ⟨l', hl'⟩ := hcl.1 (by rwa [← hpc''])
      rw [hl'] at hok'
      exact ⟨l', (Option.some.inj hok').symm⟩
    have cut_lbl_eq : ∀ {l' : U32}, opOf P (R.T.st k) = some (.Label l') →
        ∃ cc, mach_verify.segprod.cut_of (P.W g).p0 l' = ok cc ∧ cc ≠ opt_verify.seg.NONE := by
      intro l' hok
      have hok' : (P.W g).mf.ops.val[cutPc (P.X g) e]? = some (.Label l') := by
        change P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.Label l') at hok
        rw [hfg, hpc'', at_] at hok; exact hok
      exact (cutLabels_of (S.facts g hg) (S.fn g hg).entry e he').2 l' hok'
    rcases ho_k with ⟨_, ho, hne0⟩ | ⟨_, ho, hne0⟩ | ⟨_, ho⟩ | ⟨_, ho, hne0⟩ | ⟨_, ho, hne0⟩ | ⟨_, ho⟩ |
        ⟨_, ho, hne0⟩ | ⟨_, ho, hne0⟩
    · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
    · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
    · obtain ⟨cc, hcc_l, hne_l⟩ := cut_lbl_eq ho
      rw [hrc] at hcc_l; exact hne_l (Result.ok_injective hcc_l).symm
    · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
    · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
    · obtain ⟨cc, hcc_l, hne_l⟩ := cut_lbl_eq ho
      rw [hcc] at hcc_l; exact hne_l (Result.ok_injective hcc_l).symm
    · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
    · obtain ⟨_, h⟩ := cut_lbl_ne0 ho hne0; cases h
  · rcases Nat.lt_or_ge i_s q with hlt_s | hge_s
    · have hst_q : InStub P R.T.st q := ⟨i_s, sb, hlt_s, hat_s, fun m a b => hno_s m a (by omega)⟩
      obtain ⟨op_q, ho_q, hsl⟩ := r.stub q (fun n hn => by have := hin n hn; omega) hst_q
      rcases res_call_h hresq ho_q with ⟨f, n, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h
      · simp [BeamcProofs.RouteB.Checker.StubBounds.StubLike] at hsl
        exact hsl.1 f n rfl rfl
      · simp [BeamcProofs.RouteB.Checker.StubBounds.StubLike] at hsl
      · simp [BeamcProofs.RouteB.Checker.StubBounds.StubLike] at hsl
    · rcases Nat.eq_or_lt_of_le hge_s with rfl | hgt_s
      · obtain ⟨_, _, ho_s, -⟩ := hat_s
        rcases res_call_h hresq ho_s with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · obtain ⟨hf_s, ho_s⟩ := hops_q' i_s hgt_s (by omega)
        obtain ⟨_, _, ho_at, hst_at⟩ := hat_s
        rcases ho_s with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
            ⟨_, ho, _⟩ | ⟨_, ho, _⟩
        · rw [ho] at ho_at; cases ho_at
        · rw [ho] at ho_at
          have := (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj ho_at)).2
          subst this; rw [hf_s, hfq, hrns] at hst_at; cases Result.ok_injective hst_at
        · rw [ho] at ho_at; cases ho_at
        · rw [ho] at ho_at; cases ho_at
        · rw [ho] at ho_at; cases ho_at
        · rw [ho] at ho_at; cases ho_at
        · rw [ho] at ho_at; cases ho_at
        · omega
  · rcases Nat.lt_or_ge i_w q with hlt_w | hge_w
    · have hq_le : q ≤ i_w + 3 := by rcases hi_w with h | ⟨h, _⟩ <;> omega
      obtain ⟨_, _, -, op_w, ho_w, h4_w⟩ :=
        MacroWindow.resolver_at S.prod (τ := trajOf R) (j := q)
          (fun n hn => by have := hin n hn; omega) hres_w hlt_w (by omega)
      have ho_w' : opOf P (R.T.st q) = some op_w := ho_w
      rcases res_call_h hresq ho_w' with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;>
        (rcases h4_w with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, ⟨_, _, h⟩ | ⟨_, h⟩⟩ <;> cases h)
    · rcases Nat.eq_or_lt_of_le hge_w with rfl | hgt_w
      · exact hres_w.2 hz
      · have hne_w := (MacroWindow.handler_state S.prod (τ := trajOf R) (j := i_w)
          (fun n hn => by have := hin n hn; omega) hgt_w
          (by rcases hi_w with h | ⟨h, _⟩ <;> omega) hresq hz).2.1
        obtain ⟨c_w, hcal_w, -⟩ := hres_w.1.1
        change P.tbl.calleeAt P.prog (R.T.st i_w).func (R.T.st i_w).m.pc = none at hne_w
        rw [hne_w] at hcal_w; cases hcal_w
  · exact np h
  · exact nhj ⟨q, hq1, hq9, hresq, hz⟩
  · rcases Nat.eq_or_lt_of_le (show q ≤ i_m by omega) with rfl | hgt_m
    · rcases res_call_h hresq ho' with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> cases he
    · obtain ⟨_, ho_m⟩ := hops_q' i_m hgt_m (by omega)
      rcases ho_m with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
          ⟨_, ho, _⟩ | ⟨_, ho, _⟩ <;>
        (rw [ho] at ho'; cases Option.some.inj ho'; cases he)
  · rcases Nat.eq_or_lt_of_le (show q ≤ i_m by omega) with rfl | hgt_m
    · rcases res_call_h hresq hop' with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · obtain ⟨hf_m, ho_m⟩ := hops_q' i_m hgt_m (by omega)
      rcases ho_m with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
          ⟨_, ho, _⟩ | ⟨_, ho, _⟩
      · rw [ho] at hop'; cases hop'
      · rw [ho] at hop'
        have := (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj hop')).2
        subst this
        have hfn_m : P.prog.funcs[(R.T.st i_m).func]? = some (P.W (R.T.st i_m).func).mf.ops.val := by
          rw [hf_m, hfq]; exact (S.fn g hg).table.code
        have hj_m : (P.W (R.T.st i_m).func).mf.ops.val[q'.val + 6]? = some (.Jcc .Eq l_rerr) := by
          have : P.prog.opAt (R.T.st i_m).func (R.T.st i_m).m.pc = some (.Jcc .Eq l_rerr) := ho
          rw [hpq'] at this
          simp only [MachEv.Prog.opAt, hfn_m, Option.bind_eq_bind, Option.bind_some] at this
          exact this
        obtain ⟨cc, hcc_r, hne_r⟩ := WholeStep.h1_cut_of_handler hrh' hj_m
        rw [hf_m, hfq, hrc] at hcc_r
        exact hne_r (Result.ok_injective hcc_r).symm
      · rw [ho] at hop'; cases hop'
      · rw [ho] at hop'; cases hop'
      · rw [ho] at hop'; cases hop'
      · rw [ho] at hop'; cases hop'
      · rw [ho] at hop'; cases hop'
      · omega
  · rcases hchk with ⟨i0, heq, ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩, hz0⟩
    obtain ⟨hpc6, hfn6, -⟩ := MacroWindow.handler_chk S.prod (τ := trajOf R)
      (by rw [← heq]; exact hin) ⟨⟨c0, hcal0, hcr0⟩, q0, hq0, hsh0⟩ hz0
    dsimp only [trajOf] at hpc6 hfn6
    obtain ⟨-, hres0⟩ := BeamcProofs.Sim.F0.step_call' hcal0 (R.T.step i0 (hin.le (by omega)))
    obtain ⟨hres0', -, -⟩ := hres0
    rw [S.prod.next c0 hcr0] at hres0'
    obtain ⟨-, hfn0, -⟩ := hres0'
    obtain ⟨ops0, hops0⟩ : ∃ ops, P.prog.funcs[(R.T.st i0).func]? = some ops := by
      cases hf' : P.prog.funcs[(R.T.st i0).func]? with
      | some ops => exact ⟨ops, rfl⟩
      | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcal0
    have hmf0 := S.prod.ops _ _ hops0
    obtain ⟨hlp0, hbelow0, -, -⟩ := S.prod.tramp _ _ hops0
    obtain ⟨_, -, l_chk0, -, -, -, -, imm_chk0, -, -, -, -, -, -, -, hlbl_chk0, hcmp_chk0, -, -⟩ :=
      MacroWindow.resolver_tramp_spec hsh0 hlp0 hbelow0
    have hfn_i0 : (R.T.st i0).func = g := (hfn6.trans hfn0).symm.trans (by rw [← heq]; exact hfg)
    have hop_k : opOf P (R.T.st k) = some (.Label l_chk0) := by
      rw [heq]
      show P.prog.opAt (R.T.st (i0 + 6)).func (R.T.st (i0 + 6)).m.pc = _
      rw [hfn6.trans hfn0, hpc6, hq0]
      simp [MachEv.Prog.opAt, hops0, hmf0, hlbl_chk0]
    rcases ho_k with ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho⟩ |
        ⟨_, ho, _⟩ | ⟨_, ho, _⟩
    · rw [ho] at hop_k; cases hop_k
    · rw [ho] at hop_k; cases hop_k
    · obtain ⟨⟨cq, hcalq, hcrq⟩, qq, hqq, hshq⟩ := hresq
      obtain ⟨opsq, hopsq⟩ : ∃ ops, P.prog.funcs[(R.T.st q).func]? = some ops := by
        cases hf' : P.prog.funcs[(R.T.st q).func]? with
        | some ops => exact ⟨ops, rfl⟩
        | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf'] at hcalq
      have hmfq := S.prod.ops _ _ hopsq
      obtain ⟨hlpq, hbelowq, huniq_q, -⟩ := S.prod.tramp _ _ hopsq
      obtain ⟨_, l_rerr', -, -, lp_rerr', d_nv', imm_nv', -, hj1', hlp_rerr', hlbl_rerr', -, hmov', -, -, -, -, -, -⟩ :=
        MacroWindow.resolver_tramp_spec hshq hlpq hbelowq
      have hl_eq : l_rerr = l_rerr' := by
        have := (hops_q' (q + 2) (by omega) (by omega)).2
        rcases this with ⟨he, _, _⟩ | ⟨_, ho2, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
        all_goals (try omega)
        have hfn2 : (R.T.st (q + 2)).func = g := (hops_q' (q + 2) (by omega) (by omega)).1.trans hfq
        obtain ⟨-, hresq'⟩ := BeamcProofs.Sim.F0.step_call' hcalq (R.T.step q (hin.le (by omega)))
        obtain ⟨hresq'', -, -⟩ := hresq'
        rw [S.prod.next cq hcrq] at hresq''
        have hpc1_q : (R.T.st (q + 1)).m.pc = qq.val + 1 := by
          simpa [hqq, MState.goto] using hresq''.1
        have ho1_q : P.prog.opAt (R.T.st (q + 1)).func (R.T.st (q + 1)).m.pc =
            some (.CmpRI (P.W (R.T.st q).func).p0.ri.cret 0#i32) := by
          have h1' := (hops_q' (q + 1) (by omega) (by omega)).2
          rcases h1' with ⟨_, h1', _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩ | ⟨he, _⟩ | ⟨he, _, _⟩ | ⟨he, _, _⟩
          · exact h1'
          all_goals omega
        obtain ⟨-, e2_q⟩ := BeamcProofs.RouteB.E2.step_cmpRI ho1_q (R.T.step (q + 1) (hin.le (by omega)))
        have hpc2_q : (R.T.st (q + 2)).m.pc = qq.val + 2 := by
          rw [e2_q]; simp [MState.adv, MState.setFlags, hpc1_q]
        have ho2' : (P.W (R.T.st q).func).mf.ops.val[qq.val + 2]? = some (.Jcc .Eq l_rerr) := by
          have : P.prog.opAt (R.T.st (q + 2)).func (R.T.st (q + 2)).m.pc = some (.Jcc .Eq l_rerr) := ho2
          rw [hfn2, hpc2_q, ← hfq] at this
          simpa [MachEv.Prog.opAt, hopsq, hmfq] using this
        exact (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj (ho2'.symm.trans hj1'))).2
      have hpc_k_eq : (R.T.st k).m.pc = lp_rerr'.val := by
        have ho_r : (P.W (R.T.st q).func).mf.ops.val[(R.T.st k).m.pc]? = some (.Label l_rerr') := by
          have : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.Label l_rerr) := ho
          rw [hfg, ← hfq, hl_eq] at this
          simpa [MachEv.Prog.opAt, hopsq, hmfq] using this
        obtain ⟨l', hl', heq'⟩ := hlpq.2 l_rerr'.val lp_rerr' hlp_rerr' hlbl_rerr'
        rcases heq' with heq' | hlast
        · exact huniq_q l_rerr' _ lp_rerr'.val ho_r (by rwa [UScalar.eq_of_val_eq heq'] at hl')
        · have := hbelowq (R.T.st k).m.pc l_rerr' ho_r; have := hlpq.1; omega
      have hpc_k_eq0 : (R.T.st k).m.pc = q0.val + 4 := by
        rw [heq, hpc6, hq0]
      have hnext_mov : (P.W g).mf.ops.val[(R.T.st k).m.pc + 1]? = some (.MovRI d_nv' imm_nv') := by
        rw [hpc_k_eq, ← hfq]; exact hmov'
      have hnext_cmp : (P.W g).mf.ops.val[(R.T.st k).m.pc + 1]? =
          some (.CmpRI (P.W g).p0.ri.cret imm_chk0) := by
        rw [hpc_k_eq0, ← hfn_i0]; exact hcmp_chk0
      rw [hnext_mov] at hnext_cmp; cases hnext_cmp
    · rw [ho] at hop_k; cases hop_k
    · rw [ho] at hop_k; cases hop_k
    · omega
    · omega
    · omega

/-- **`ExitFacts.next`**: a plain step of a listed path that goes on lands in the function, in no stub, in no resolver's
call and outside `Raising`. -/
theorem next_run {row : MachEv.AbiRow} {sigs : Sigs} (S : ProgStat P mabi row sigs) {R : WRun P mabi} (r : RunStat R)
    {g c k0 i : Nat} {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hg : g < P.nfun) (trav : R.Trav g c k0 i k)
    (hop : R.T.hop R.B R.E k ev k') {eC : Nat → BitVec 64} {pin : EntryPin} {π : Nat → Nat} {σs : State World}
    (ep : EmptyPos (P.X g) (P.W g) R.Cut c π i k)
    (hI : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) c π i σs
      (R.T.st k.1)) {p : CPath} (hp : p ∈ P.paths g) (hx : Extends p c π i) (hk : P.kind g p i = .plain)
    (hl : i + 1 < p.shape.len) (he : k.2 = R.E k.1) :
    ¬ InStub P R.T.st k'.1 ∧ (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 ∧ ¬ InWindow P R.T.st k'.1 ∧
      ¬ InHandler P R.T.st k'.1 := by
  have F := S.facts g hg
  have G := S.fn g hg
  have T := G.table
  have CL := cutLabels_of F G.entry
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  have run := r.branch S hg trav hop hI ⟨p, hp, hx⟩
  have nr : ¬ Raising P R.T.st k.1 := by
    rw [← r.U]
    exact trav.2.2
  suffices core : (R.T.st k'.1).func = g ∧ ¬ Raising P R.T.st k'.1 by
    have np := not_inProp_of core.2
    have hin : InLen R.T.len k'.1 := (WTrace.hop_in hop).2
    have hB : B P R.T.st k'.1 := by
      rcases id hop with ⟨h, -⟩ | ⟨-, -, -, hB, -⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [← r.B]
        exact hB
    exact ⟨StubBounds.noStub_boundary (τ := trajOf R) S.prod hin (fun m hm => r.stub m (hin.le hm)) hB np, core.1,
      core.2, noWindow_boundary S hin hB np, noHandler_boundary S r hin hB np hg core.1⟩
  have hsrc := LeftEnd.src_plain F S.trace G.segs hp hl hk
  obtain ⟨pi, ci, ar0, w0, tr, hr⟩ := runAt_of F hp hx hl
  obtain ⟨hpc, hs, y, psT, lits, hT, hy, fa, vu, w⟩ := walk_step hr
  have I := T.inv ci hs
  have hb := (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
    (fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)) y psT lits hT fa vu hy).1
  have tpc : TgtPc (P.X g) (P.W g) pin ci (R.T.st k.1) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := id hb
    exact h
  have hf : (R.T.st k.1).func = g := tpc.1.trans (S.shared g hg).2.2.2.2.2
  obtain ⟨-, _, cl, d, -, -, hc, pos, -⟩ := id tpc
  obtain ⟨stp, hstp⟩ : ∃ stp, (P.X g).segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp :=
    ⟨_, List.getElem?_eq_getElem (I.lt hc)⟩
  have hopc : P.prog.opAt g cl.pos.val = some cl.op := by
    unfold MachEv.Prog.opAt
    rw [T.code]
    exact cl.atOp
  rcases w with ⟨y', hi, hy', fa'⟩ | ⟨ar, st, cur, ev', ps', ar2, st2, cur2, hi, hte, fa2⟩
  · -- a silent step
    have hk := silent_kind hi hy' hstp
    have fl : TailRes (P.W g) cl → y.2.2.1.step.val = cl.pB.steps.val.length + 1 := by
      intro t
      obtain ⟨-, -, -, a, ha, h⟩ := tail_steps I hc (tailCall_of_tailRes t)
      rw [hstp] at ha
      cases ha
      rcases h with ⟨-, _, _, _, _, -, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · rw [h] at hk
        simp at hk
      · exact h
      · rw [h] at hk
        simp at hk
    rcases pos with ⟨ha, nt, -⟩ | h | h
    · have ntail : ¬ TailRes (P.W g) cl := fun t => by
        have h1 := fl t
        have h2 := nt t
        omega
      have nl : ∀ l, cl.op ≠ .Label l := fun l h => by
        rw [label_end I hstp h hc] at hk
        simp at hk
      have sil : SilOp cl.op := SilentOp.silent_op r.B r.Cut r.E r.frames r.pc S.thunk F T G.entry hop ep hI
        (fun j hj => push_same j hj) (fun _ => run) he pi ci ar0 w0 tr hr hpc hs y psT lits y' cl hT hi hy' hc ntail
      obtain ⟨nj, nc, ni, ne, -, nrt, ngs⟩ := sil.shape
      have off : P.tbl.calleeAt P.prog g cl.pos.val = none := by
        cases h : P.tbl.calleeAt P.prog g cl.pos.val with
        | none => rfl
        | some cal =>
          rcases callee_op hopc h with ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e⟩
          · exact absurd e (nrt _ _)
          · exact absurd e (ngs _)
          · exact absurd e (nc _ _)
      have njmp : ∀ l, cl.op ≠ .Jmp l := fun l h => by
        rw [h] at sil
        exact absurd (sil nofun nofun) (by simp [BeamcProofs.CertCheck.SegprodLand.AdvOp])
      exact land_silent r.B r.frames r.pc S.thunk htbl S.prod T hg CL hop he run nr hf F G.entry hs hc ha
        ⟨nc, ni, ne, fun s n e => absurd e (nrt s n)⟩ nl njmp nj off
    · -- a tail resolver's `Float`: the call's `FrameExit`
      obtain ⟨-, h1⟩ := id h
      have hfl := fl h.1
      have bnd : B P R.T.st (k.1 + 1) :=
        tail_of (τ := trajOf R) S.prod r.frames r.pc (hop_succ hop he) S.thunk T.code hf (I.ok _ _ hc) h
      obtain ⟨⟨-, -, _, n, -, -, o3, -⟩, -⟩ := id h
      have hpk : (R.T.st k.1).m.pc = cl.pos.val + 3 := by
        rcases h1 with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · omega
      have hopk : opOf P (R.T.st k.1) = some (.FrameExit n) := by
        unfold opOf MachEv.Prog.opAt
        rw [hf, T.code, hpk]
        exact o3
      refine land_one htbl S.prod hop he nr hf ?_ hopk ⟨nofun, nofun, id, nofun⟩ nofun nofun
      rcases id hop with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, -⟩
      · exact absurd he (Nat.ne_of_lt h)
      · rw [r.B] at nB
        rcases Nat.lt_or_ge (k.1 + 1) k'.1 with h | h
        · exact absurd bnd (nB _ (Nat.lt_succ_self _) h)
        · omega
    · rcases h.1 with hE | hCl
      · exact absurd hE (not_edgeStep I hi hy' hc)
      · obtain ⟨ch, hstep⟩ : ∃ ch, tr[i]? = some (y.2.2.1.step.val, ch) := by
          rcases EmptyMoved.step_of_trace hT hr.2.2.1 hy with h' | h'
          · exact h'
          · have := I.lt hc; have := I.cap; omega
        have hp' : InvPath (P.X g) c π i pi ci ar0 w0 tr :=
          ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega, fun j hj => (hr.2.2.2.2 j (by omega)).trans (push_same j hj)⟩
        obtain ⟨k0', e0'⟩ := k
        by_cases he0 : e0' = 0 ∨ R.Cut (k0', e0')
        · rcases (ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).1 he0 with h' | h' | ⟨-, hcut⟩ | ⟨-, hcut⟩ | h'
          · subst h'
            obtain ⟨ch0, hch0⟩ := EmptyMoved.armRun_head hr.2.2.1.2.2
            have := congrArg Prod.fst (Option.some.inj (hch0.symm.trans hstep))
            obtain ⟨-, -, hj, -⟩ := hCl; omega
          · obtain ⟨-, -, hj, -⟩ := hCl; omega
          · rw [r.Cut] at hcut; have h1 : e0' + 1 = arr P R.T.st k0' := hcut.2
            have hle : arr P R.T.st k0' ≤ E P R.T.st R.T.len k0' := by unfold E; exact Nat.le_add_right _ _
            have : e0' = E P R.T.st R.T.len k0' := by rw [← r.E]; exact he
            omega
          · rw [r.Cut] at hcut; have h1 : e0' + 2 = arr P R.T.st k0' := hcut.2
            have hle : arr P R.T.st k0' ≤ E P R.T.st R.T.len k0' := by unfold E; exact Nat.le_add_right _ _
            have : e0' = E P R.T.st R.T.len k0' := by rw [← r.E]; exact he
            omega
          · obtain ⟨-, ⟨cond, l, hop'⟩, -⟩ := hCl; exact (h'.2.1.ne_jcc cond l hop').elim
        · push Not at he0
          exact absurd hCl ((ep pi ci ar0 w0 tr hp' _ ch cl hstep hc).2.2.1 he0.1 he0.2).2.2
  -- an event
  have nbar := noBarrier_of_stay F.paths hp hx hsrc hr hpc hs hT hi hte
  rcases event_cases hte (BeamcProofs.CertCheck.SlotRun.event_nobad hi hte) (event_nofail reads0 hs tpc hi hte) with
    ⟨_, _, _, _, h⟩ | ⟨j, rfl⟩ | ⟨a, cc, t, rfl⟩
  · exact absurd h (nbar _ _ _ _)
  · obtain ⟨stp', hstp', hk⟩ := gc_event_kind hi
    obtain rfl : stp' = stp := Option.some.inj (hstp'.symm.trans hstp)
    obtain ⟨a, ha, hn⟩ := BeamcProofs.CertCheck.OpenTgt.event_next hi hte (.inr ⟨j, rfl⟩)
    obtain rfl : a = stp' := Option.some.inj (ha.symm.trans hstp)
    obtain ⟨a', S'⟩ := stepTo_of (W := P.W g) (ci := ci) hi hte (.inr ⟨j, rfl⟩)
      (by rw [hn]; exact gc_lt hr hs hT hy hstp hk I.cap) hc
    obtain rfl : a' = a := Option.some.inj (S'.at_.symm.trans hstp)
    rcases quiet_op S' I (T.noErr ci hs) hk with q | ⟨cond, l, hj⟩
    · obtain ⟨cal, hcal, qc, -⟩ := stay_callee q hopc
      have nres : ¬ CutWhole.ResolverCallee cal := by
        rintro (rfl | rfl | rfl) <;> rcases qc with h | h | h | h | h | h <;> cases h
      obtain ⟨nl, nx⟩ := callee_plain hopc hcal
      obtain ⟨d', ha'⟩ := absorb_of_callee S.thunk tpc hc hopc hcal nres
      refine land_op r.B r.frames r.pc S.thunk htbl S.prod T hg CL hop he run nr hf hs hc ha' (dull_stay q) nl ?_ ?_
        (run.out hf T.code ha' nx)
      · intro l h
        rcases q with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases h.symm.trans e
      · intro cond l h
        rcases q with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases h.symm.trans e
    · obtain ⟨sb, hst, -⟩ := EventTgt.jcc_event S' I (G.fwd ci hs) hj
      have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok (some sb) :=
        (stub_at_congr (I.ok _ _ hc).pb.2 l).symm.trans hst
      have ha' : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) cl.entry := by
        rcases pos with ⟨h, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨⟨hr', -, b1, hb1, hk1⟩ | ⟨hr', -, -, b1, -, hb1, hk1, -⟩, -⟩
        · exact h
        · exact (h.ne_jcc _ _ hj).elim
        · exfalso
          rcases kind_cases S' I with ⟨_, _, h1, -⟩ | ⟨b, -, hb, h2⟩
          · cases hr'.symm.trans h1
          · rw [hb1] at hb
            cases hb
            rw [hk1] at h2
            rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h2 <;> cases h2
        · exfalso
          rcases kind_cases S' I with ⟨_, _, h1, -⟩ | ⟨b, -, hb, h2⟩
          · cases hr'.symm.trans h1
          · rw [hb1] at hb
            cases hb
            rw [hk1] at h2
            rcases hk with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> rw [h] at h2 <;> cases h2
      exact land_stub r.B r.frames r.pc S.thunk htbl S.prod T hg CL hop he run nr hf r.stub hs hc hj hst0 ha'
  · obtain ⟨cd, th, el, hk⟩ : ∃ cd th el, stp.kind = .Branch cd th el := by
      obtain ⟨ay, sy, cy, ey, ry⟩ := y
      simp only at hy
      subst hy
      obtain ⟨stp', cd, th, el, _, _, _, h1, h2, -⟩ := iter_branch_event hi
      obtain rfl : stp' = stp := Option.some.inj (h1.symm.trans hstp)
      exact ⟨cd, th, el, h2⟩
    obtain ⟨c0, hc0, o, -⟩ := I.get _ _ hstp
    rw [hc] at hc0
    cases hc0
    obtain ⟨cond, l, b, t0, e0, hj, lo, hb1, bk⟩ := branch_call o hk
    obtain ⟨hst, -⟩ := branch_then cl hj lo hb1 bk (fun err hne h => hne (T.noErr ci hs _ cl err hc h))
    have hst0 : mach_verify.segprod.stub_at (P.W g).p0 (P.W g).mf l = ok none :=
      (stub_at_congr (I.ok _ _ hc).pb.2 l).symm.trans hst
    have ha : Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0 ((R.T.st k.1).m.pc, d) cl.entry := by
      rcases pos with ⟨h, -⟩ | ⟨⟨-, h, -⟩, -⟩ | ⟨hE, -⟩
      · exact h
      · exact (h.ne_jcc _ _ hj).elim
      · rcases hE with ⟨-, -, b1, hb2, hk1⟩ | ⟨-, -, -, b1, -, hb2, hk1, -⟩ <;>
          (rw [hb1] at hb2; cases hb2; rw [bk] at hk1; cases hk1)
    refine land_op r.B r.frames r.pc S.thunk htbl S.prod T hg CL hop he run nr hf hs hc ha
      (by rw [hj]; exact ⟨nofun, nofun, id, nofun⟩) (fun l h => by rw [hj] at h; cases h)
      (fun l h => by rw [hj] at h; cases h) (fun cond' l' h => ?_)
      (run.out hf T.code ha fun f h => by rw [hj] at h; cases h)
    cases hj.symm.trans h
    exact hst0

end BeamcProofs.RouteB.Checker.PlainLand
