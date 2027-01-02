import BeamcProofs.CertCheck.TailLandOf
import BeamcProofs.RouteB.Checker.CutUnwind
import BeamcProofs.RouteB.Checker.EmptyWire
import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.RouteB.Checker.XretMach

/-!
# A waiting source's machine on its way out (TAIL-MFA)

While the source waits at its last row (`WCut.left`) the machine leaves the function: after a tail resolver's check by
the `FrameExit` and the `TailJmpInd` after it (`AtTailExit`). `TailW` says what the resolver's answer must be for the
source's step, and the `FrameExit` keeps it.

* `exit_ops`, `exit_step`: the two ops, and what the `FrameExit` keeps;
* `step_jump`: the `TailJmpInd`: it enters the function whose x-entry the register holds (`JumpInto`), returns through
  `beamc_xret`, or, in the outermost function, ends the run;
* `cutAt_xentered`: a function entered by a tail jump to its x-entry starts at a cut point, with no empty step before;
* `tailW_next`: a step of the exit that comes to no cut keeps `TailW`.
-/

namespace BeamcProofs.RouteB.Checker.EnterStay

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodLand (mev_frameExit_pins)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.EmptySteps
open BeamcProofs.RouteB.Checker.EmptyWire (trajOf)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow (ProducerOf resolver_at tail_ops)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-! ## The two ops -/

/-- **The ops of a tail resolver's exit.** -/
theorem exit_ops (hP : ProducerOf P) {s : MachEv.State World} (h : AtTailExit P s) :
    ∃ (q : Usize) (n : U32) (r : U8),
      mach_verify.segprod.tail_mfa_at (P.W s.func).p0 (P.W s.func).mf q = ok true ∧
      (∃ c, P.tbl.calleeAt P.prog s.func q.val = some c ∧ ResolverCallee c) ∧
      P.prog.opAt s.func (q.val + 3) = some (.FrameExit n) ∧ P.prog.opAt s.func (q.val + 4) = some (.TailJmpInd r) ∧
      r.val = P.arch.retReg ∧ (s.m.pc = q.val + 3 ∨ s.m.pc = q.val + 4) := by
  obtain ⟨q, ht, ⟨c, hc, hr⟩, hpc⟩ := h
  obtain ⟨ops, hops⟩ : ∃ ops, P.prog.funcs[s.func]? = some ops := by
    cases hf : P.prog.funcs[s.func]? with
    | some ops => exact ⟨ops, rfl⟩
    | none => simp [MachEv.AbiTable.calleeAt, MachEv.Prog.opAt, hf] at hc
  have hmf := hP.ops _ _ hops
  obtain ⟨_, n, -, -, o3, o4⟩ := tail_ops ht
  rw [← hmf] at o3 o4
  refine ⟨q, n, (P.W s.func).p0.ri.cret, ht, ⟨c, hc, hr⟩, ?_, ?_, hP.cret s.func, hpc⟩
  · simpa [MachEv.Prog.opAt, hops] using o3
  · simpa [MachEv.Prog.opAt, hops] using o4

/-- A `FrameExit` changes registers and flags only. -/
theorem exit_mem {s s' : MachEv.State World} {tr : Trace}
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') {n : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.FrameExit n)) : s'.m.mem = s.m.mem ∧ s'.proc = s.proc ∧
      s'.frames = s.frames := by
  cases e
  case localOp ops m' _ hf ms _ =>
    have h := PProp.ops_of_opAt hf hop
    cases ms <;> simp_all
  case rtCall c _ hc _ _ =>
    rw [PProp.calleeAt_none hop (by simp) (by simp) (by simp)] at hc
    cases hc
  case frameNop => exact ⟨rfl, rfl, rfl⟩
  case frameExit frame' m' _ _ _ post => exact ⟨post.2.2.2.2.1, rfl, rfl⟩
  all_goals refute_op hop

/-- **The `FrameExit` of a tail resolver's exit** comes to its `TailJmpInd`, with the answer, the memory and the heap
register as they were. -/
theorem exit_step (A : CutUnwind.UnwArch P.arch P.prog) {s s' : MachEv.State World} {tr : Trace}
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') {n : U32}
    (hop : P.prog.opAt s.func s.m.pc = some (.FrameExit n)) :
    s'.func = s.func ∧ s'.m.pc = s.m.pc + 1 ∧ s'.m.regs P.arch.retReg = s.m.regs P.arch.retReg ∧
      MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog s ∧
      ∀ j, MachEv.xWord mabi s' j = MachEv.xWord mabi s j := by
  obtain ⟨hf, hpc, -, keep⟩ := mev_frameExit_pins e hop
  obtain ⟨hm, hp, -⟩ := exit_mem e hop
  refine ⟨hf, hpc, keep _ A.retSp (A.retSaved _) A.retLr,
    MachEv.heapView_congr hm hp (keep _ A.heapSp (A.heapSaved _) A.heapLr), fun j => ?_⟩
  unfold MachEv.xWord MachEv.xExtraWord MachEv.ctxWord
  rw [hm, hp]

/-- **What a tail jump to the x-entry of `f` leaves** (`MachEvStep.tailInd`). -/
structure JumpInto (P : WProg World) (mabi : MachEv.Abi) (s s' : MachEv.State World) (r : U8) (f : Nat) : Prop where
  entry : P.prog.funcAt (s.m.regs r.val) = some f
  lt : f < P.prog.funcs.length
  post : ∃ m₁, MachEv.TailPost P.arch s.m (P.prog.consts f) m₁ ∧
    MachEv.XEntryPost P.arch mabi s.proc.ctxAddr (MachEv.ctxWord mabi s .xExtra) (fun i => MachEv.xWord mabi s i)
      (P.prog.nparams f) m₁ s'.m
  state : s' = { s with m := s'.m, func := f, entered := false }

theorem JumpInto.pc {s s' : MachEv.State World} {r : U8} {f : Nat} (h : JumpInto P mabi s s' r f) :
    s'.func = f ∧ s'.m.pc = 0 ∧ s'.frames = s.frames := by
  obtain ⟨m₁, h1, h2⟩ := h.post
  have e := h.state
  exact ⟨by rw [e], h2.2.2.2.1.trans h1.2.2.1, by rw [e]⟩

/-- **A `TailJmpInd` that is no jump table's**: silent; it enters the function whose x-entry the register holds, pops
the frame through `beamc_xret`, or ends the run. -/
theorem step_jump {s s' : MachEv.State World} {tr : Trace} {r : U8}
    (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : P.prog.opAt s.func s.m.pc = some (.TailJmpInd r)) (nd : P.prog.denseAt s.func s.m.pc = none) :
    tr = [] ∧ ((∃ f, JumpInto P mabi s s' r f) ∨
      (s.m.regs r.val = P.prog.xret ∧ (s'.frames.length < s.frames.length ∨ s'.outcome ≠ .running))) := by
  cases e
  case localOp ops m' _ hf ms _ =>
    have h := PProp.ops_of_opAt hf hop
    cases ms <;> simp_all
  case rtCall c _ hc _ _ =>
    rw [PProp.calleeAt_none hop (by simp) (by simp) (by simp)] at hc
    cases hc
  case tailInd r' f m₁ m' _ h hf hl h1 h2 =>
    cases Option.some.inj (hop.symm.trans h)
    exact ⟨rfl, .inl ⟨f, hf, hl, ⟨m₁, h1, h2⟩, rfl⟩⟩
  case xret r' fr rest m' _ h hx hfr _ _ _ =>
    cases Option.some.inj (hop.symm.trans h)
    refine ⟨rfl, .inr ⟨hx, .inl ?_⟩⟩
    show rest.length < s.frames.length
    rw [hfr]
    exact Nat.lt_succ_self _
  case xretTop r' _ h hx _ _ =>
    cases Option.some.inj (hop.symm.trans h)
    exact ⟨rfl, .inr ⟨hx, .inr nofun⟩⟩
  case jumpTable r' ts l k ops m' _ _ hd _ _ _ _ _ =>
    rw [nd] at hd
    cases hd
  all_goals refute_op hop

/-- **From a tail resolver's exit the machine comes to its `TailJmpInd`**, so its macro step ends in no `Ret`. -/
theorem exit_noRet {R : WRun P mabi} (hRB : R.B = B P R.T.st) (hP : ProducerOf P)
    (A : CutUnwind.UnwArch P.arch P.prog) {k : Nat × Nat} {j : Nat} {ev : List (semM P mabi).Ev}
    (hop : R.T.hop R.B R.E k ev (j + 1, 0)) (he : k.2 = R.E k.1) (hx : AtTailExit P (R.T.st k.1))
    (ret : P.prog.opAt (R.T.st j).func (R.T.st j).m.pc = some .Ret) : False := by
  obtain ⟨k, e⟩ := k
  rcases hop with ⟨h, -⟩ | ⟨-, -, hlt, -, nB, hlen, -⟩
  · exact absurd he (Nat.ne_of_lt h)
  have hlt : k < j + 1 := hlt
  have hlen : ∀ m, m < j + 1 → InLen R.T.len (m + 1) := fun m h => hlen m h
  rw [hRB] at nB
  obtain ⟨q, n, r, -, -, o3, o4, -, hpc⟩ := exit_ops hP hx
  have last : ∀ i, k ≤ i → i < j + 1 → P.prog.opAt (R.T.st i).func (R.T.st i).m.pc ≠ some (.TailJmpInd r) := by
    intro i h1 h2 h
    rcases Nat.lt_or_ge (i + 1) (j + 1) with h3 | h3
    · exact nB _ (by show k < i + 1; omega) h3 (b_of_end ⟨_, h, trivial⟩)
    · obtain rfl : i = j := by omega
      cases h.symm.trans ret
  have o3 : (R.T.st k).m.pc = q.val + 3 → P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.FrameExit n) :=
    fun h => by rw [h]; exact o3
  rcases hpc with hpc | hpc
  swap
  · exact last k (Nat.le_refl k) hlt (by rw [show (R.T.st k).m.pc = q.val + 4 from hpc]; exact o4)
  obtain ⟨f1, p1, -⟩ := exit_step A (R.T.step k (hlen k hlt)) (o3 hpc)
  rcases Nat.lt_or_ge k j with h | h
  · refine last (k + 1) (Nat.le_succ k) (by omega) ?_
    rw [f1, p1, show (R.T.st k).m.pc = q.val + 3 from hpc]
    exact o4
  · obtain rfl : k = j := by omega
    cases (o3 hpc).symm.trans ret

/-- The op after a `FrameExit` is no jump table's dispatch. -/
theorem noDense {f q : Nat} {n : U32} (h : P.prog.opAt f (q + 3) = some (.FrameExit n)) :
    P.prog.denseAt f (q + 4) = none := by
  simp only [MachEv.Prog.denseAt, h]

/-! ## A function entered by its x-entry -/

/-- **A function entered by a tail jump to its x-entry starts at a cut point with no empty step before it**
(`EmptyCall.cutAt_entered` at a `TailJmpInd`). `i`: the jump, outside a cold stub. -/
theorem cutAt_xentered (hP : ProducerOf P) {s0 : MachEv.State World} {τ : Traj (edgeW P mabi) s0} {i : Nat}
    (hin : InLen τ.len i) {r : U8} (hop : P.prog.opAt (τ.st i).func (τ.st i).m.pc = some (.TailJmpInd r))
    (nst : ¬ InStub P τ.st i) (fr : (τ.st i).frames.length ≤ (τ.st (i + 1)).frames.length)
    (hat : AtCut P (τ.st (i + 1))) : CutAt P τ.st (i + 1, 0) := by
  have nj : ∀ sb, ¬ AtStub P (τ.st i) sb := by
    rintro sb ⟨cd, l, h, -⟩
    cases h.symm.trans hop
  have hns : ¬ InStub P τ.st (i + 1) := by
    rintro ⟨i0, sb, h, ha, nob⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h0 | rfl
    · exact nst ⟨i0, sb, h0, ha, fun m a b => nob m a (by omega)⟩
    · exact nj sb ha
  have hnb : ¬ StubBack P τ.st (i + 1) := by
    rintro ⟨i0, sb, h, ha, -, nob⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h0 | rfl
    · exact nst ⟨i0, sb, h0, ha, fun m a b => nob m a (by omega)⟩
    · exact nj sb ha
  have hw : ¬ AfterWindow P τ.st (i + 1) := by
    rintro ⟨i0, rs, h⟩
    have h0 : i0 < i ∧ i < i0 + 4 := by omega
    obtain ⟨-, -, -, op, ho, hk⟩ := resolver_at hP hin rs h0.1 h0.2
    cases Option.some.inj (ho.symm.trans hop)
    rcases hk with ⟨-, _, _, h⟩ | ⟨-, _, h⟩ | ⟨-, ⟨_, _, h⟩ | ⟨_, h⟩⟩ <;> cases h
  refine ⟨⟨hat, hns⟩, ?_⟩
  show 0 = arr P τ.st (i + 1)
  unfold arr
  rw [if_neg, if_neg]
  · rintro ⟨-, -, h | h | ⟨i', h, -, -, -, hf, -⟩ | ⟨i', h, -, hl⟩ | ⟨i', h, hj, -⟩⟩
    · exact hnb h
    · exact hw h.1
    · obtain rfl : i' = i := by omega
      exact hf r hop
    · obtain rfl : i' = i := by omega
      omega
    · obtain rfl : i' = i := by omega
      obtain ⟨_, _, l', -, -, -, -, hh, -⟩ := hj
      unfold opOf at hh
      rw [hop] at hh
      cases hh
  · rintro ⟨-, -, i', h, ⟨⟨_, _, ho, -⟩, -⟩, -⟩
    obtain rfl : i' = i := by omega
    unfold opOf at ho
    rw [hop] at ho
    cases ho

/-! ## The exit keeps what the source's step needs -/

/-- `TailW` over a `FrameExit`, from a tail resolver's exit to its `TailJmpInd`. -/
theorem tailW_exit {σs : State World} {s s' : MachEv.State World} (hf : s'.func = s.func)
    (ret : s'.m.regs P.arch.retReg = s.m.regs P.arch.retReg)
    (view : MachEv.heapView P.arch P.prog s' = MachEv.heapView P.arch P.prog s)
    (xw : ∀ j, MachEv.xWord mabi s' j = MachEv.xWord mabi s j) (atE : AtTailExit P s') (w : TailW P mabi σs s) :
    TailW P mabi σs s' := by
  refine ⟨fun evs m pc vs h => ?_, fun h => ?_⟩
  · obtain ⟨-, f, hl, he, hm, hpc, hlen, repr⟩ := w.1 evs m pc vs h
    refine ⟨atE, f, hl, by rw [ret]; exact he, hm, hpc, hlen, fun j h1 h3 => ?_⟩
    rw [view, xw]
    exact repr j h1 h3
  · have h' : AtApply (P.X s.func) σs ∨ AtStaticTail P σs s := by
      simpa only [AtStaticTail, hf] using h
    exact ⟨atE, (w.2 h').2.imp_right fun e => ret.trans e⟩

variable {R : WRun P mabi}

/-- **A step of the exit that comes to no cut keeps `TailW`**: it is the `FrameExit`. The `TailJmpInd` ends the
activation: it enters a function, at a cut (`ent`), or the frames are fewer, or the run is over. -/
theorem tailW_next (hRB : R.B = B P R.T.st) (hC : R.Cut = CutAt P R.T.st) (hP : ProducerOf P)
    (A : CutUnwind.UnwArch P.arch P.prog) (all : ∀ g ops, P.prog.funcs[g]? = some ops → g < P.nfun)
    (ent : ∀ f, f < P.nfun → P.entry f < (P.X f).cert.cut.cuts.val.length ∧ cutPc (P.X f) (P.entry f) = 0)
    {k k' : Nat × Nat} {ev : List (semM P mabi).Ev} (hop : R.T.hop R.B R.E k ev k')
    (nst : k.2 = R.E k.1 → ¬ InStub P R.T.st k.1) (hf : (R.T.st k'.1).func = (R.T.st k.1).func)
    (nc : ¬ R.Cut k') (fr : (R.T.st k'.1).frames.length = (R.T.st k.1).frames.length)
    (run : (R.T.st k'.1).outcome = .running) {σs : State World} (w : TailW P mabi σs (R.T.st k.1)) :
    TailW P mabi σs (R.T.st k'.1) := by
  obtain ⟨k, e⟩ := k
  obtain ⟨k', e'⟩ := k'
  rcases hop with ⟨-, h, -⟩ | ⟨he, h2, hlt, -, nB, hlen, -⟩
  · cases h
    exact w
  obtain rfl : e' = 0 := h2
  have nst := nst he
  have hlt : k < k' := hlt
  have hlen : ∀ m, m < k' → InLen R.T.len (m + 1) := fun m h => hlen m h
  rw [hRB] at nB
  by_cases hx : AtTailExit P (R.T.st k)
  swap
  · refine ⟨fun evs m pc vs h => absurd (w.1 evs m pc vs h).1 hx, fun h => ?_⟩
    have h' : AtApply (P.X (R.T.st k).func) σs ∨ AtStaticTail P σs (R.T.st k) := by
      simpa only [AtStaticTail, hf] using h
    exact absurd (w.2 h').1 hx
  obtain ⟨q, n, r, ht, hcal, o3, o4, hr, hpc⟩ := exit_ops hP hx
  -- the jump is no step of the path
  have jump : ∀ i, k ≤ i → i < k' → (R.T.st i).func = (R.T.st k).func → (R.T.st i).m.pc = q.val + 4 →
      (R.T.st i).frames.length = (R.T.st k).frames.length → ¬ InStub P R.T.st i → False := by
    intro i h1 h2 hfi hpi hfr hsi
    have opi : P.prog.opAt (R.T.st i).func (R.T.st i).m.pc = some (.TailJmpInd r) := by rw [hfi, hpi]; exact o4
    have hB : B P R.T.st (i + 1) := b_of_end ⟨_, opi, trivial⟩
    obtain rfl : k' = i + 1 := by
      rcases Nat.lt_or_ge (i + 1) k' with h | h
      · exact absurd hB (nB _ (by show k < i + 1; omega) h)
      · omega
    obtain ⟨-, ⟨f, J⟩ | ⟨-, h | h⟩⟩ := step_jump (R.T.step i (hlen i (Nat.lt_succ_self i))) opi
      (by rw [hfi, hpi]; exact noDense o3)
    · obtain ⟨j1, j2, j3⟩ := J.pc
      have hfn : f < P.nfun := all f _ (List.getElem?_eq_getElem J.lt)
      refine nc ?_
      rw [hC]
      refine cutAt_xentered (τ := trajOf R) hP ((hlen i (Nat.lt_succ_self i)).le (Nat.le_succ i)) opi hsi
        (Nat.le_of_eq (congrArg List.length j3).symm) ⟨?_, P.entry f, ?_⟩
      · show (R.T.st (i + 1)).func < _
        rw [j1]
        exact hfn
      · show _ ∧ (R.T.st (i + 1)).m.pc = _
        rw [show ((trajOf R).st (i + 1)).func = f from j1, j2]
        exact ⟨(ent f hfn).1, (ent f hfn).2.symm⟩
    · have : (R.T.st (i + 1)).frames.length = (R.T.st k).frames.length := fr
      omega
    · exact h run
  rcases hpc with hpc | hpc
  swap
  · exact (jump k (Nat.le_refl k) hlt rfl hpc rfl nst).elim
  have opk : P.prog.opAt (R.T.st k).func (R.T.st k).m.pc = some (.FrameExit n) := by rw [hpc]; exact o3
  have hs := R.T.step k (hlen k hlt)
  obtain ⟨f1, p1, r1, v1, x1⟩ := exit_step A hs opk
  have p1 : (R.T.st (k + 1)).m.pc = q.val + 4 := by omega
  rcases Nat.lt_or_ge (k + 1) k' with h | h
  · refine (jump (k + 1) (Nat.le_succ k) h f1 p1 ?_ ?_).elim
    · exact congrArg List.length (exit_mem hs opk).2.2
    · rintro ⟨i0, sb, h0, ha, nob⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h0) with h0 | rfl
      · exact nst ⟨i0, sb, h0, ha, fun m a b => nob m a (by omega)⟩
      · obtain ⟨cd, l, h, -⟩ := ha
        cases h.symm.trans opk
  · obtain rfl : k' = k + 1 := by omega
    exact tailW_exit f1 r1 v1 x1 ⟨q, by rw [f1]; exact ht, by rw [f1]; exact hcal, .inr p1⟩ w

end BeamcProofs.RouteB.Checker.EnterStay
