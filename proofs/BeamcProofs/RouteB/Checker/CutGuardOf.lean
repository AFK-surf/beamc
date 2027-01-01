import BeamcProofs.RouteB.Checker.MachSim
import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Sim.F0.NarrowLC
import BeamcProofs.RouteB.Checker.FrameChain

section

/-!
# The guard a CUT run can meet (K2, CUT-P-GUARD)

`MachEv.Guard` at every related state reachable from any `s0` is not what the cut route can ask. Three
things are wrong with it:

* it is weaker than what the first hop reads (`GuardLC`: `LandingVal`, `ChainHere`, `PreHere`,
  `InMem` besides);
* it does not know that `s0` is a boot state, without which `InMem` does not follow
  (`reach_inMem` starts from `Init`);
* it is too strong in one clause: `Guard`'s `NoIndirect` says a running state is at no `CallInd`
  (the narrow build), and the cut checker accepts one, the T8 call's `CallInd cret`
  (E2-APPLYMFA-RESTATE). `NoIndirect` is false there.

The guard here is the first hop's own, V1b's `GuardHopLC` (`Sim/MachEvFrameChain.lean`): `GuardLC` with
`NoIndirect` cut down to `NoDense`, the clause that rules out a dense jump table.
-/

namespace BeamcProofs.RouteB.Checker.CutGuard

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker

variable {World : Type}

/-- At a `CallInd` the narrow guard fails, so it has no proof for a function with a
T8 call. -/
theorem not_guard_of_callInd {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
    {s : MachEv.State World} {r : Aeneas.Std.U8} {n : Aeneas.Std.U32} (run : s.outcome = .running)
    (hop : prog.opAt s.func s.m.pc = some (.CallInd r n)) : ¬ MachEv.Guard arch abi prog tbl s :=
  fun h => (h.2.2.2.2 run).1 r n hop

variable {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
  {rows : Nat → Option (Nat × List FLoc)} {runtime : Runtime World}

/-- **The guard along the runs from a boot state** (V5's form (d), with LV and G7, 12-22): every
machine state reachable from `s0` meets `GuardHopLC`. No relation is named: the facts come run by
run, and G7's `machSimAtBoot_of_runs` takes any guard predicate. It is to be proved for a boot state
whose source run is safe (`SafeFrom`); an unsafe source does not give it (V5). -/
def GuardRuns (arch : Arch) (abi : MachEv.Abi) (prog : Prog) (tbl : AbiTable World)
    (rows : Nat → Option (Nat × List FLoc)) (runtime : Runtime World) (s0 : MachEv.State World) :
    Prop :=
  ∀ t, ReachFromM arch abi prog tbl runtime s0 t → GuardHopLC arch abi prog tbl rows t

/-- **`InMem` along the runs from a boot state**, when every state on them writes only words that
may be written (`StepWritesKeep`, given that state's separations). -/
theorem inMem_of_runs {s0 : MachEv.State World}
    (w : ∀ u, ReachFromM arch abi prog tbl runtime s0 u → OffSeparated abi prog u →
      BinsSeparated abi u → XExtraSep abi prog u → StepWritesKeep arch abi prog u)
    {f : Nat} (init : MachEv.Init arch abi prog f s0) {t : MachEv.State World}
    (reach : ReachFromM arch abi prog tbl runtime s0 t) : InMem abi prog t := by
  obtain ⟨k, tr, seg⟩ := reach
  exact Sim.F0.Narrow.reach_inMem init seg fun u k' tr' path => w u ⟨k', tr', path⟩

end BeamcProofs.RouteB.Checker.CutGuard

end

section

/-!
# `GuardRuns` from facts at the machine's own op (K2, CUT-P-GUARD; x86-64)

Four parts of `GuardHopLC` look past `Label`s (`StoreKept`, `RetKept`, `ChainHere`, `PreHere`). A
`Label` step is a `MachEv` step that changes only the pc, so the state past the `Label`s is reachable
too (`reach_past_labels`): facts stated at the op a reachable state is at are enough, and the states
stopped at a `Label` between two walk boundaries need nothing of their own.

* `OpFacts`: what is owed of each reachable state, at its own op (the named premises);
* `stopped_pred`: a stopped state is a running one with its outcome set, so nothing is owed of it but
  its result (`landing`);
* `guardRuns_of_opFacts`: they give `GuardRuns`, with the object's static facts (`FrameFacts`,
  `RowsOf`).

`InMem` is not among them: it follows from `writes` along the run (`inMem_of_runs`).
-/

namespace BeamcProofs.RouteB.Checker.CutGuardOf

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutGuard
open BeamcProofs.RouteB.Checker.FrameChain
open BeamcProofs.RouteB.Checker.FrameRoots

variable {World : Type} {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
  {rows : Nat → Option (Nat × List FLoc)} {runtime : Runtime World}

/-- The state past the `Label`s at the pc. -/
def pastLabels (ops : List beamc_core.mach.MachOp) (s : MachEv.State World) : MachEv.State World :=
  { s with m := { s.m with pc := nextNonLabel ops s.m.pc } }

/-- **The state past the `Label`s is reachable.** -/
theorem reach_past_labels {s0 : MachEv.State World} {ops : List beamc_core.mach.MachOp} :
    ∀ (n : Nat) {s : MachEv.State World}, ops.length - s.m.pc = n →
      ReachFromM arch abi prog tbl runtime s0 s → prog.funcs[s.func]? = some ops →
      s.outcome = .running → ReachFromM arch abi prog tbl runtime s0 (pastLabels ops s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn reach hops running
    by_cases lbl : ∃ l, ops[s.m.pc]? = some (.Label l)
    · obtain ⟨l, hl⟩ := lbl
      have lt : s.m.pc < ops.length := (List.getElem?_eq_some_iff.mp hl).1
      let s1 : MachEv.State World := { s with m := s.m.adv }
      have step : MachEvStep arch abi prog tbl runtime s [] s1 :=
        .localOp running hops (.label hl) (HeapLimitKept.of_mem rfl)
      obtain ⟨k, tr, seg⟩ := reach
      have reach1 : ReachFromM arch abi prog tbl runtime s0 s1 :=
        ⟨k + 1, tr ++ [], seg.append (by simpa using RelSeg.cons step (RelSeg.nil s1))⟩
      have h := ih (ops.length - s1.m.pc) (by simp only [s1, MState.adv]; omega) rfl reach1 hops running
      have e : pastLabels ops s1 = pastLabels ops s := by
        unfold pastLabels
        simp only [s1, MState.adv]
        rw [nextNonLabel_label hl]
      rwa [e] at h
    · have e : nextNonLabel ops s.m.pc = s.m.pc := by
        unfold nextNonLabel
        split
        · rename_i lt
          split
          · rename_i l hl
            exact absurd ⟨l, by rw [List.getElem?_eq_getElem lt, hl]⟩ lbl
          · rfl
        · rfl
      have e2 : pastLabels ops s = s := by unfold pastLabels; rw [e]
      rw [e2]; exact reach

/-- `RowSem.pre` reads no pc (`RowSem.pre_adv`, for any pc). -/
theorem pre_pc (sem : RowSem) (s : MachEv.State World) (pc : Nat) :
    sem.pre arch abi prog { s with m := { s.m with pc := pc } } ↔ sem.pre arch abi prog s := by
  cases sem <;> (try cases ‹MfaSrc›) <;> try exact Iff.rfl
  simp only [RowSem.pre, MachEv.bsCreateBinXArgs_setPc]
  exact Iff.rfl

/-- **The stack bounds never move along a run.** -/
theorem stack_bounds {a t : MachEv.State World} {k : Nat} {tr : Trace}
    (seg : RelSeg (MachEvStep arch abi prog tbl runtime) a k tr t) :
    t.stackLo = a.stackLo ∧ t.stackTop = a.stackTop := by
  induction seg with
  | nil => exact ⟨rfl, rfl⟩
  | cons step _ ih =>
    have h : ∀ {x y : MachEv.State World} {e : Trace},
        MachEvStep arch abi prog tbl runtime x e y →
        y.stackLo = x.stackLo ∧ y.stackTop = x.stackTop := by
      intro x y e st
      cases st with
      | rtCall _ _ _ sat =>
        unfold RowSat at sat
        exact ⟨sat.2.2.2.1, sat.2.2.1⟩
      | _ => exact ⟨rfl, rfl⟩
    exact ⟨ih.1.trans (h step).1, ih.2.trans (h step).2⟩

/-- A memory that changes only writable bytes keeps the heap-limit word. -/
theorem limit_of_keepsOff {s : MachEv.State World} {mem : Memory} (k : KeepsOff abi prog s mem) :
    mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)) =
      s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)) :=
  read64_congr fun i hi => by
    by_contra hne
    exact (k _ hne).2.1 ⟨i, hi, rfl⟩

/-- Every edge starts at a running state. -/
theorem running_of_step {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') : s.outcome = .running := by
  cases h <;> assumption

/-- An edge into a stopped state changes only the outcome (a top-level return, a `Trap`; a runtime
row leaves the machine running, `RowSat`). -/
theorem stop_step {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s') (stop : s'.outcome ≠ .running) :
    s' = { s with outcome := s'.outcome } := by
  cases h with
  | rtCall _ _ _ sat =>
    unfold RowSat at sat
    exact absurd sat.2.1 stop
  | retTop => rfl
  | xretTop => rfl
  | trap => rfl
  | _ => exact absurd (by assumption) stop

/-- **A reachable stopped state is a reachable running state with its outcome set.** -/
theorem stopped_pred {s0 : MachEv.State World} :
    ∀ {a : MachEv.State World} {k : Nat} {tr : Trace} {t : MachEv.State World},
      RelSeg (MachEvStep arch abi prog tbl runtime) a k tr t →
      ReachFromM arch abi prog tbl runtime s0 a → a.outcome = .running → t.outcome ≠ .running →
      ∃ u, ReachFromM arch abi prog tbl runtime s0 u ∧ u.outcome = .running ∧
        t = { u with outcome := t.outcome } := by
  intro a k tr t seg
  induction seg with
  | nil => exact fun _ run stop => absurd run stop
  | @cons a b c n first rest step path ih =>
    intro reach run stop
    by_cases hb : b.outcome = .running
    · obtain ⟨k0, tr0, seg0⟩ := reach
      exact ih ⟨k0 + 1, tr0 ++ first,
        seg0.append (by simpa using RelSeg.cons step (RelSeg.nil b))⟩ hb stop
    · cases path with
      | nil => exact ⟨a, reach, run, stop_step step hb⟩
      | cons step2 _ => exact absurd (running_of_step step2) hb

/-- **What is owed of a reachable state `s`, at its own op** (x86-64): the named premises of
CUT-P-GUARD. -/
structure OpFacts (abi : MachEv.Abi) (prog : Prog) (tbl : AbiTable World)
    (s : MachEv.State World) : Prop where
  site : ∀ c, tbl.calleeAt prog s.func s.m.pc = some c →
    CallSiteOk Arch.x86 abi prog (tbl.row c) c s
  step : CanStep Arch.x86 abi prog tbl s
  landing : LandingVal Arch.x86 abi prog s
  /-- The stack limit above the guard, which THUNK-RETURN asks at a call. -/
  limit : LimitOk abi s
  pre : s.outcome = .running → ∀ c, tbl.calleeAt prog s.func s.m.pc = some c →
    (tbl.row c).sem.pre Arch.x86 abi prog s
  writes : s.outcome = .running → OffSeparated abi prog s → BinsSeparated abi s → XExtraSep abi prog s →
    StepWritesKeep Arch.x86 abi prog s
  /-- An indirect tail jump follows a `FrameExit` (the T8 tail call's shape, `segprod.rs`
  `tail_mfa_at`: the producer has no other step for a `TailJmpInd`). -/
  tail : s.outcome = .running → ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) →
    ∃ k n, s.m.pc = k + 1 ∧ prog.opAt s.func k = some (.FrameExit n)
  /-- The pending frames chain from the entry slot `a` of the current activation, which is in its
  body at a collecting call and back at `a` where it returns. -/
  frames : s.outcome = .running → ∃ a : Nat,
    FrameChain Arch.x86 prog s.stackTop.toNat s.m.mem a s.frames ∧
    (∀ c, tbl.calleeAt prog s.func s.m.pc = some c → (tbl.row c).collects = true →
      WalkedCallAt prog s.func s.m.pc ∧
        (s.m.regs Arch.x86.spReg).toNat + prog.frameSize s.func = a) ∧
    ((prog.opAt s.func s.m.pc = some .Ret ∨
        ∃ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) ∧ s.m.regs r.val = prog.xret) →
      (s.m.regs Arch.x86.spReg).toNat = a)

/-- **`NoDense`**: a dense table's dispatch follows its dispatch `Label`, so a `TailJmpInd` after a
`FrameExit` dispatches none. -/
theorem noDense_of_afterExit {s : MachEv.State World}
    (h : s.outcome = .running → ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) →
      ∃ k n, s.m.pc = k + 1 ∧ prog.opAt s.func k = some (.FrameExit n)) : NoDense prog s := by
  intro run r hop
  obtain ⟨k, n, e, hk⟩ := h run r hop
  rw [e]
  simp only [Prog.denseAt, hk]

/-- **`GuardRuns` from the facts at each reachable state's op.** -/
theorem guardRuns_of_opFacts (ff : FrameFacts prog) (ro : RowsOf prog rows)
    {f : Nat} {s0 : MachEv.State World}
    (init : MachEv.Init Arch.x86 abi prog f s0)
    (facts : ∀ t, ReachFromM Arch.x86 abi prog tbl runtime s0 t → OpFacts abi prog tbl t) :
    GuardRuns Arch.x86 abi prog tbl rows runtime s0 := by
  have mem : ∀ {t}, ReachFromM Arch.x86 abi prog tbl runtime s0 t → InMem abi prog t :=
    fun reach => inMem_of_runs (fun u hu os bs xs => by
      by_cases run : u.outcome = .running
      · exact (facts u hu).writes run os bs xs
      · obtain ⟨k, tr, seg⟩ := hu
        obtain ⟨v, rv, hv, e⟩ := stopped_pred seg ⟨0, [], .nil s0⟩ init.2.2.2.1 run
        rw [e] at os bs xs ⊢
        have w := (facts v rv).writes hv os bs xs
        exact ⟨w.1, w.2.1, w.2.2.1, fun f hx => absurd hx.1 run⟩) init reach
  have past : ∀ {t}, ReachFromM Arch.x86 abi prog tbl runtime s0 t → ∀ {ops},
      prog.funcs[t.func]? = some ops → t.outcome = .running →
      ReachFromM Arch.x86 abi prog tbl runtime s0 (pastLabels ops t) := by
    intro t reach ops hops run
    exact reach_past_labels _ rfl reach hops run
  have opAt : ∀ {t : MachEv.State World} {ops : List beamc_core.mach.MachOp} {o},
      prog.funcs[t.func]? = some ops → ops[nextNonLabel ops t.m.pc]? = some o →
      prog.opAt (pastLabels ops t).func (pastLabels ops t).m.pc = some o := by
    intro t ops o hops ho
    simp [Prog.opAt, pastLabels, hops, ho]
  have store : ∀ {t}, ReachFromM Arch.x86 abi prog tbl runtime s0 t → t.outcome = .running →
      StoreKept abi prog t := by
    intro t reach run
    intro ops hops
    have ru := past reach hops run
    obtain ⟨⟨-, os⟩, ⟨-, bs⟩, xs⟩ := mem ru
    have w := ((facts _ ru).writes run os bs xs).1
    refine ⟨fun r b off ho => ?_, fun rem ho => ?_⟩
    · exact limit_of_keepsOff (s := pastLabels ops t)
        (keepsOff_write64 keepsOff_refl (w.1 r b off (opAt hops ho)))
    · show (if t.m.divCfg.save then
          (t.m.mem.write64 (t.m.regs 4 - 8) (t.m.regs 0)).write64 (t.m.regs 4 - 8 - 8)
            (t.m.regs 2) else t.m.mem).read64 _ = _
      split
      · rename_i hs
        obtain ⟨k1, k2⟩ := w.2 rem (opAt hops ho) hs
        exact limit_of_keepsOff (s := pastLabels ops t)
          (keepsOff_write64 (keepsOff_write64 keepsOff_refl k1) k2)
      · rfl
  have back : ∀ {t}, ReachFromM Arch.x86 abi prog tbl runtime s0 t → t.outcome = .running →
      RetKept Arch.x86 prog t := by
    intro t reach run
    intro ops hops nil ret
    obtain ⟨a, chain, -, bk⟩ := (facts _ (past reach hops run)).frames run
    have sp : (t.m.regs Arch.x86.spReg).toNat = a := by
      refine bk ?_
      rcases ret with ho | ⟨r, ho, hr, -⟩
      · exact .inl (opAt hops ho)
      · exact .inr ⟨r, opAt hops ho, hr⟩
    have chain' : FrameChain Arch.x86 prog t.stackTop.toNat t.m.mem a t.frames := chain
    rw [nil] at chain'
    have h := chain'.2
    rw [← sp, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  intro t reach
  have F := facts t reach
  refine ⟨⟨⟨F.site, ?_, ?_, F.step, noDense_of_afterExit F.tail⟩, F.landing⟩, ?_, ?_, mem reach, F.limit⟩
  · -- `StoreKept`
    by_cases run : t.outcome = .running
    · exact store reach run
    · obtain ⟨k, tr, seg⟩ := reach
      obtain ⟨u, ru, hu, e⟩ := stopped_pred seg ⟨0, [], .nil s0⟩ init.2.2.2.1 run
      have h := store (t := u) ru hu
      rw [e]
      exact h
  · -- `RetKept`
    by_cases run : t.outcome = .running
    · exact back reach run
    · obtain ⟨k, tr, seg⟩ := reach
      obtain ⟨u, ru, hu, e⟩ := stopped_pred seg ⟨0, [], .nil s0⟩ init.2.2.2.1 run
      have h := back (t := u) ru hu
      rw [e]
      exact h
  · -- `ChainHere`
    intro run ops hops c hc hcol
    obtain ⟨a, chain, body, -⟩ := (facts _ (past reach hops run)).frames run
    exact chainHere_of_frameChain ff ro (s := t) (a := a) (fun ops' hops' c' hc' hcol' => by
      cases hops.symm.trans hops'
      exact body c' hc' hcol') chain run ops hops c hc hcol
  · -- `PreHere`
    intro run ops hops c hc
    exact (pre_pc _ t _).mp ((facts _ (past reach hops run)).pre run c hc)

end BeamcProofs.RouteB.Checker.CutGuardOf

end
