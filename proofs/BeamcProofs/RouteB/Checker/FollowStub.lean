import BeamcProofs.RouteB.Checker.FollowRun
import BeamcProofs.RouteB.Checker.HeapRun
import BeamcProofs.RouteB.Checker.MacroRun

/-!
# The cold stubs of a followed run (MACRO-FACTS, T6; LV)

`FollowRun.follow_of` asks where the cold stubs' ops are (`StubOps`), what the steps write and what the resolvers gave
(`SoFar`), and each of these is read off where the run is (`WalkPos.pos_followed`), of a followed run. The length cuts
the knot: the run up to position `n` is followed from what is known of it, and what the step from `n` does is asked
there (`soFar_run`).

* `follow_all`: every run from a boot state is followed, at `MacroBounds`' boundaries (`followedAt_all`);
* `falls_all`: at a branch to a cold stub the branch not taken goes on where the stub jumps back to (`MacroStub.FallsAt`);
* `macroFacts_all`: MACRO-FACTS of every such run.

Premises, of the program and of every run from the boot state (`RunsOwe`): `start`, `steps` (`FollowRun`); of the next
step of a run followed up to it (`FollowedTo`), `writes` and `moves`, where it writes and how it moves the heap register
(`memHere_run`: the memory of every state), and `xret`, what a packed resolver that returned gave; `inside`, `quiet` and
`back`, the run of a cold stub (T6: `MacroStub.inside_op`, `stubQuiet_at`, `back_at`; G7).
-/

namespace BeamcProofs.RouteB.Checker.FollowStub

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.StubBounds
open BeamcProofs.RouteB.Checker.WalkPos (BoundaryOwes running_of_step pos_followed)
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen RelSeg exists_traj)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- **The run up to position `n`.** -/
def upto (τ : Traj (edgeW P mabi) s0) (n : Nat) (hn : InLen τ.len n) : Traj (edgeW P mabi) s0 where
  st := τ.st
  ev := τ.ev
  len := some n
  start := τ.start
  step := fun k h => τ.step k (hn.le (h n rfl))

theorem inLen_upto (n : Nat) : InLen (some n) n := fun _ e => by
  cases e
  exact Nat.le_refl n

/-- **At a position inside a cold stub the run is at one of the stub's ops** (`RunStat.stub`). -/
def StubOps (τ : Traj (edgeW P mabi) s0) : Prop :=
  ∀ m, InLen τ.len m → InStub P τ.st m → ∃ op, opOf P (τ.st m) = some op ∧ StubLike op

/-- **What the steps of the run `τ` before position `n` owe of the memory and the heap register.** Of one run and the
positions before `n` only, so that an induction along the run may follow it to `n` and prove this of the next step:
`memAll_run` and `limit_run` ask no more. -/
structure MemRun (τ : Traj (edgeW P mabi) s0) (n : Nat) : Prop where
  writes : ∀ j, j < n → MachEv.OffSeparated mabi P.prog (τ.st j) → MachEv.BinsSeparated mabi (τ.st j) →
    MachEv.XExtraSep mabi P.prog (τ.st j) → MachEv.StepWritesKeep P.arch mabi P.prog (τ.st j)
  moves : ∀ j, j < n → (∀ k, k ≤ j → HeapRun.HeapHere P.arch mabi (τ.st k)) →
    (¬ ∃ c, MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row c) (τ.st j) (τ.ev j) (τ.st (j + 1))) →
    HeapRun.HeapMoves P.arch mabi (τ.st j) (τ.st (j + 1))

theorem MemRun.le {τ : Traj (edgeW P mabi) s0} {m n : Nat} (M : MemRun τ n) (h : m ≤ n) : MemRun τ m :=
  ⟨fun j hj => M.writes j (Nat.lt_of_lt_of_le hj h), fun j hj => M.moves j (Nat.lt_of_lt_of_le hj h)⟩

/-- **What the steps of every run from the boot state do to the memory and the heap register**: proved, `memOwe_all`. -/
structure MemOwe (P : WProg World) (mabi : MachEv.Abi) (s0 : MachEv.State World) : Prop where
  /-- A step from a reachable running state whose regions are apart writes only what may be written. -/
  writes : ∀ u k tr, RelSeg (edgeW P mabi) s0 k tr u → u.outcome = .running → MachEv.OffSeparated mabi P.prog u →
    MachEv.BinsSeparated mabi u → MachEv.XExtraSep mabi P.prog u → MachEv.StepWritesKeep P.arch mabi P.prog u
  /-- HEAP-BUMP-8: a run's last step, unless a runtime row, keeps the heap register or moves it to an aligned word of
  the young generation, given `HeapHere` at every state before it. -/
  moves : ∀ (τ : Traj (edgeW P mabi) s0) n, τ.len = some (n + 1) →
    (∀ k, k ≤ n → HeapRun.HeapHere P.arch mabi (τ.st k)) →
    (¬ ∃ c, MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row c) (τ.st n) (τ.ev n) (τ.st (n + 1))) →
    HeapRun.HeapMoves P.arch mabi (τ.st n) (τ.st (n + 1))

theorem MemOwe.run (M : MemOwe P mabi s0) (τ : Traj (edgeW P mabi) s0) {n : Nat} (hn : InLen τ.len n) :
    MemRun τ n where
  writes := fun j hj os bs xs => by
    have hin : InLen τ.len (j + 1) := hn.le hj
    obtain ⟨tr, p⟩ := HeapRun.path_traj τ j (hin.le (Nat.le_succ j))
    exact M.writes _ _ _ p (running_of_step hin) os bs xs
  moves := fun j hj => M.moves (upto τ (j + 1) (hn.le hj)) j rfl

/-- **The run `τ` is followed up to position `n`** by either a strict (`FollowStub.Followed`) or CUT
(`FollowCut.FollowedCut`) whole-program instance, exposing only what `StoreRun`, `HeapMovesRun`,
`ResolverKey`, `StubRun` and `GuardPreRun` read: `b0` (`B` at 0), `pos` (`RunPos.Pos` up to `n`),
and `boundary` (at every running boundary `k ≤ n`, either a walk position with `Held` plus `moved`
and `notEdge`, or a propagation op). -/
structure FollowedTo (σ0 : State World) (τ : Traj (edgeW P mabi) s0) (n : Nat) : Prop where
  b0 : B P τ.st 0
  pos : ∀ j, j ≤ n → RunPos.Pos P τ.st j
  boundary : ∀ k, k ≤ n → InLen τ.len k → (τ.st k).outcome = .running → B P τ.st k →
    (∃ (cm : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
       (ma : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
       (pw : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets)
       (BF : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (U : Nat → Prop)
       (σs : State World) (g : Nat) (pin : BeamcProofs.CertCheck.CutWalk.EntryPin)
       (ci : Aeneas.Std.Usize) (y : BeamcProofs.RouteB.Checker.Walk.WState),
      (∀ j, ¬ U j → ¬ InProp P τ.st j) ∧
      BeamcProofs.RouteB.Checker.WalkPos.OnWalkAt (runOn P mabi τ cm ma pw BF Cut E U)
        g pin ci y (k, E k) σs ∧
      BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs (τ.st k) ∧
      (∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l) ∧
      (∀ c d, (P.W g).C ci y.2.2.1.step.val = some c →
        ¬ BeamcProofs.CertCheck.CutWalk.EdgeAt (P.W g) c (τ.st k) d y)) ∨
    (RunPos.OnProp P (τ.st k) ∧ (InLen τ.len (k + 1) → B P τ.st (k + 1)))

/-- **What is known of the run `τ` at its positions**: what its steps write, how they move the heap register, what its
resolvers gave, the ops of the cold stubs it is in, and that the run up to each position it steps from is followed. With
it `τ` is followed (`followSo`); `soFar_run` proves it one step at a time, so nothing of it is a premise. -/
structure SoFar (σ0 : State World) (τ : Traj (edgeW P mabi) s0) : Prop where
  mem : ∀ n, InLen τ.len n → MemRun τ n
  /-- `ResolverOk.xret`. -/
  xret : ∀ i, InLen τ.len (i + 1) → Resolved P τ.st i → AtPacked P (τ.st i) →
    (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret
  stub : StubOps τ
  before : ∀ n (hn : InLen τ.len (n + 1)), FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n

theorem SoFar.le {σ0 : State World} {τ : Traj (edgeW P mabi) s0} {m n : Nat} {hn : InLen τ.len n}
    (H : SoFar σ0 (upto τ n hn)) (h : m ≤ n) :
    SoFar σ0 (upto τ m (hn.le h)) where
  mem := fun k hk =>
    have M := H.mem k ((inLen_upto n).le ((hk m rfl).trans h))
    ⟨M.writes, M.moves⟩
  xret := fun i hi => H.xret i ((inLen_upto n).le ((hi m rfl).trans h))
  stub := fun k hk => H.stub k ((inLen_upto n).le ((hk m rfl).trans h))
  before := fun k hk => H.before k ((inLen_upto n).le ((hk m rfl).trans h))

/-- What is known of a run is known of the run up to any of its positions. -/
theorem SoFar.cut {σ0 : State World} {τ : Traj (edgeW P mabi) s0} (H : SoFar σ0 τ) {m : Nat} (hm : InLen τ.len m) :
    SoFar σ0 (upto τ m hm) where
  mem := fun k hk =>
    have M := H.mem k (hm.le (hk m rfl))
    ⟨M.writes, M.moves⟩
  xret := fun i hi => H.xret i (hm.le (hi m rfl))
  stub := fun k hk => H.stub k (hm.le (hk m rfl))
  before := fun k hk => H.before k (hm.le (hk m rfl))

/-- **What every run from the boot state owes** (named premises). `writes`, `moves` and `xret` are asked of the next
step only, of a run that is followed up to it. -/
structure RunsOwe (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (σ0 : State World)
    (s0 : MachEv.State World) : Prop where
  /-- The preamble's reads (START-NODES); of the program, not of a run. -/
  start : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c
  /-- Soundness of `src_must_facts` for every cut-entry source state. -/
  smSound : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.CutWalk.SmSound (P.X g) c
  steps : ∀ τ : Traj (edgeW P mabi) s0, SoFar σ0 τ → StepsOwe (selfRun τ) row
  /-- A step from the running state a run is at, whose regions are apart, writes only what may be written. -/
  writes : ∀ (τ : Traj (edgeW P mabi) s0) n (hn : InLen τ.len n), (τ.st n).outcome = .running →
    SoFar σ0 (upto τ n hn) → FollowedTo σ0 (upto τ n hn) n → MachEv.OffSeparated mabi P.prog (τ.st n) →
    MachEv.BinsSeparated mabi (τ.st n) → MachEv.XExtraSep mabi P.prog (τ.st n) →
    MachEv.StepWritesKeep P.arch mabi P.prog (τ.st n)
  /-- HEAP-BUMP-8: the next step, unless a runtime row, keeps the heap register or moves it to an aligned word of the
  young generation, given `HeapHere` at every state before it. -/
  moves : ∀ (τ : Traj (edgeW P mabi) s0) n (hn : InLen τ.len (n + 1)), SoFar σ0 (upto τ n (hn.le (Nat.le_succ n))) →
    FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n →
    (∀ k, k ≤ n → HeapRun.HeapHere P.arch mabi (τ.st k)) →
    (¬ ∃ c, MachEv.RowSat P.arch mabi P.prog P.runtime P.tbl.signals (P.tbl.row c) (τ.st n) (τ.ev n) (τ.st (n + 1))) →
    HeapRun.HeapMoves P.arch mabi (τ.st n) (τ.st (n + 1))
  /-- `ResolverOk.xret`, at the next step. -/
  xret : ∀ (τ : Traj (edgeW P mabi) s0) n (hn : InLen τ.len (n + 1)), SoFar σ0 (upto τ n (hn.le (Nat.le_succ n))) →
    FollowedTo σ0 (upto τ n (hn.le (Nat.le_succ n))) n → Resolved P τ.st n → AtPacked P (τ.st n) →
    (τ.st (n + 1)).m.regs P.arch.retReg = P.prog.xret
  /-- T6: a position inside the stub of the branch at `i`, which is in no stub, is at one of the stub's ops. -/
  inside : ∀ (τ : Traj (edgeW P mabi) s0) i j sb, InLen τ.len j → InStubAt P τ.st i j sb → ¬ InStub P τ.st i →
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back →
    ∃ op, opOf P (τ.st j) = some op ∧ StubLike op

/-- A stub's branch is in no stub. -/
theorem branch_out {τ : Traj (edgeW P mabi) s0} {i : Nat} (hin : InLen τ.len i) (so : StubOps τ)
    {sb : mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) : ¬ InStub P τ.st i := by
  intro h
  obtain ⟨op, ho, hs⟩ := so i hin h
  obtain ⟨cc, l, hop, -⟩ := hat
  exact hs.1 cc l (Option.some.inj (ho.symm.trans hop))

section Runs
variable (R0 : Reads) {row : MachEv.AbiRow} {sigs : Sigs}
  (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs) (ulens : ∀ L ∈ P.ulens, 0 < L)
  (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
  (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) {σ0 : State World} (b : Boot P mabi cert s0 σ0)
  (O : RunsOwe P mabi row σ0 s0)

include S b in
/-- Between boundaries every absorbed op goes where the producer goes on. -/
theorem abs_run (τ : Traj (edgeW P mabi) s0) : ∀ g, g < P.nfun → ∀ i, InLen τ.len (i + 1) →
    ¬ MacroBounds.B P τ.st (i + 1) → AbsorbedAt P τ.st g i := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  intro g hg i hi nb
  exact AbsorbedOf.absorbed_inside S0.prod init.2.2.1 init.2.1 (n := 0)
    ⟨S0.thunk, S0.xret, fun i h => absurd h (Nat.not_lt_zero i)⟩ (S0.fn g hg).table hi nb

include b in
/-- **The memory facts of every state of a run**: from the boot, by the writes of the steps before it. -/
theorem memAll_run {τ : Traj (edgeW P mabi) s0} (m : Nat) (hin : InLen τ.len m) (M : MemRun τ m) :
    HeapRun.HeapHere P.arch mabi (τ.st m) ∧
      (MachEv.OffInMem P.prog (τ.st m) ∧ MachEv.OffSeparated mabi P.prog (τ.st m)) ∧
      (MachEv.BinsInMem (τ.st m) ∧ MachEv.BinsSeparated mabi (τ.st m)) ∧ MachEv.XExtraSep mabi P.prog (τ.st m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      obtain ⟨_, _, _, _, init, -⟩ := b.boot
      have i := init
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, om, os, bm, bsp, hx⟩ := i
      rw [τ.start]
      exact ⟨HeapRun.heapHere_init init b.al8, ⟨om, os⟩, ⟨bm, bsp⟩, hx⟩
    | succ n =>
      have before := fun k (hk : k ≤ n) =>
        ih k (Nat.lt_succ_of_le hk) (hin.le (Nat.le_succ_of_le hk)) (M.le (Nat.le_succ_of_le hk))
      obtain ⟨h1, h2, h3, h4⟩ := before n (Nat.le_refl n)
      have w := M.writes n (Nat.lt_succ_self n) h2.2 h3.2 h4
      have st := τ.step n hin
      exact ⟨HeapRun.heapHere_step st w (M.moves n (Nat.lt_succ_self n) fun k hk => (before k hk).1) h1,
        MachEv.machEvStep_off st w h2 h4, MachEv.machEvStep_bins st w h3 h4, MachEv.machEvStep_xsep st w h3.2 h4⟩

include b in
/-- **The memory of every state of a run** (`RunStat.mem`). -/
theorem memHere_run {τ : Traj (edgeW P mabi) s0} (m : Nat) (hin : InLen τ.len m) (M : MemRun τ m) :
    MemHere P.arch mabi P.prog (τ.st m) := by
  have h := memAll_run b m hin M
  exact ⟨h.1.sep, h.2.1.2, h.2.1.1, h.1.al8⟩

include b in
/-- **A step at no runtime call keeps the heap limit** (V2's `HopRun.lim`): what it writes leaves that word alone. -/
theorem limit_run {τ : Traj (edgeW P mabi) s0} (m : Nat) (hin : InLen τ.len (m + 1)) (M : MemRun τ (m + 1))
    (hc : P.tbl.calleeAt P.prog (τ.st m).func (τ.st m).m.pc = none) :
    MachEv.ctxWord mabi (τ.st (m + 1)) .heapLimit = MachEv.ctxWord mabi (τ.st m) .heapLimit := by
  obtain ⟨-, h2, h3, h4⟩ := memAll_run b m (hin.le (Nat.le_succ m)) (M.le (Nat.le_succ m))
  have w := M.writes m (Nat.lt_succ_self m) h2.2 h3.2 h4
  rcases MachEv.machEvStep_frame_at (τ.step m hin) w with ⟨c, e, -⟩ | ⟨proc, -, -, keep⟩
  · rw [hc] at e; cases e
  · exact MachEv.heapLimit_keep proc keep

include S b O in
theorem runOwes_of (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) : RunOwes row τ where
  start := O.start
  smSound := O.smSound
  steps := O.steps τ H
  abs := abs_run S b τ
  stub := H.stub
  mem := fun m hin => memHere_run b m hin (H.mem m hin)
  xret := H.xret

/-- The run followed, what is known of it given. -/
noncomputable def followSo (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) : Followed P mabi σ0 τ :=
  follow_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ H)

/-- **What a followed run owes at its boundaries** (`BoundaryOwes`), what is known of it given. -/
theorem owesSo (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n) :
    BoundaryOwes (followSo R0 S ulens hne hX hcert b O τ H) n := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  exact EmptyMoved.boundaryOwes_empty S0.prod _ rfl rfl rfl rfl init.2.2.1 init.2.1 hin
    ⟨S0.thunk, S0.xret, fun i hi hr hk => H.xret i (hin.le hi) hr hk⟩ S0.facts (fun g hg => (S0.fn g hg).table)
    fun k hk hb np _ => noStub_boundary S0.prod (hin.le hk) (fun m hm hs => H.stub m (hin.le (hm.trans hk)) hs) hb np

include R0 S ulens hne hX hcert b O in
/-- **Where the run is**, what is known of it given, at every position up to a running one. -/
theorem posSo (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) : ∀ j, j ≤ n → RunPos.Pos P τ.st j := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  exact pos_followed (followSo R0 S ulens hne hX hcert b O τ H)
    (followedAt_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ H)) S0.facts (len_of S0.trace)
    (lastNoCall_of S0.trace) (fun _ _ _ _ h => by rw [S0.unw] at h; exact h) hin run
    (owesSo R0 S ulens hne hX hcert b O τ H hin)

include R0 S ulens hne hX hcert b O in
/-- At a branch to a cold stub, what is known of the run up to it given. -/
theorem fallsSo (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {i : Nat} (hin : InLen τ.len i)
    (run : (τ.st i).outcome = .running) {sb : mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) :
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  exact falls_of_pos S0.prod (fun g hg => (S0.fn g hg).table) (fun g ops h => S0.lp g (S0.all g ops h))
    (fun g ops h => S0.below g (S0.all g ops h)) hin
    (posSo R0 S ulens hne hX hcert b O τ H hin run i (Nat.le_refl i)) (branch_out hin H.stub hat) hat

include R0 S ulens hne hX hcert b O in
/-- A run of which it is known what its steps did is followed up to each running position. -/
theorem followedTo_of (τ : Traj (edgeW P mabi) s0) (H : SoFar σ0 τ) {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) : FollowedTo σ0 τ n := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  let F := followSo R0 S ulens hne hX hcert b O τ H
  have hF : MacroFacts.FollowedAt F :=
    followedAt_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ H)
  have owes : BoundaryOwes F n := owesSo R0 S ulens hne hX hcert b O τ H hin
  have pos := posSo R0 S ulens hne hX hcert b O τ H hin run
  refine ⟨WalkPos.b_zero hF, pos, fun k hkn hk runk hb => ?_⟩
  obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ :=
    F.boundaries.settled k (show F.B k by rw [hF.bounds]; exact hb) hk
  obtain ⟨x', σ', hx'⟩ :=
    WalkPos.rel_full F.obl.obl runk hk (F.E k) 0 (Nat.zero_add _) hx
  have key : ∀ {c : Nat} {π : Nat → Nat} {i : Nat},
      (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).Inv c π i σ' (k, F.E k) →
      (∃ p ∈ (wholeChecked (withProph P F.cm F.ma F.pw) mabi
        (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) F.Stack).paths, Extends p c π i) →
      (∃ (cm : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
         (ma : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
         (pw : Nat → Nat → Aeneas.Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets)
         (BF : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (U : Nat → Prop)
         (σs : State World) (g : Nat) (pin : BeamcProofs.CertCheck.CutWalk.EntryPin)
         (ci : Aeneas.Std.Usize) (y : BeamcProofs.RouteB.Checker.Walk.WState),
        (∀ j, ¬ U j → ¬ InProp P τ.st j) ∧
        BeamcProofs.RouteB.Checker.WalkPos.OnWalkAt (runOn P mabi τ cm ma pw BF Cut E U)
          g pin ci y (k, E k) σs ∧
        BeamcProofs.CertCheck.CaughtPos.Held P.arch mabi P.prog P.code σs (τ.st k) ∧
        (∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l) ∧
        (∀ c d, (P.W g).C ci y.2.2.1.step.val = some c →
          ¬ BeamcProofs.CertCheck.CutWalk.EdgeAt (P.W g) c (τ.st k) d y)) ∨
      (RunPos.OnProp P (τ.st k) ∧ (InLen τ.len (k + 1) → B P τ.st (k + 1))) := by
    intro c π i hI hex
    rcases WalkPos.onWalk_or_prop_stack
        (P := withProph P F.cm F.ma F.pw)
        (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (Stack := F.Stack)
        (fun g hg => (S0.facts g hg).withProph _ _ _)
        (len_of S0.trace) (lastNoCall_of S0.trace) hI hex with
      ⟨⟨g, pin, ci, y, hw⟩, ks, st | ⟨pr, st, -⟩⟩ | ⟨L, j, σ1, hj, hu, hp⟩
    · exact .inl ⟨F.cm, F.ma, F.pw, F.B, F.Cut, F.E, F.U, σ', g, pin, ci, y,
        fun j hu => not_inProp_of (by rwa [hF.prop] at hu), hw, hF.held ks σ' _ st,
        owes.moved k hkn hb g pin ci y hw.on, owes.notEdge k hkn hb g pin ci y hw.on⟩
    · have hd := hF.held ks _ _ st
      exact .inl ⟨F.cm, F.ma, F.pw, F.B, F.Cut, F.E, F.U, σ', g, pin, ci, y,
        fun j hu => not_inProp_of (by rwa [hF.prop] at hu), hw, ⟨⟨hd.link.1, hd.link.2⟩, hd.pos⟩,
        owes.moved k hkn hb g pin ci y hw.on, owes.notEdge k hkn hb g pin ci y hw.on⟩
    · refine .inr ⟨?_, fun hlt => by
        have h1 : F.B (k + 1) := (hp.2 0 (by omega) fun m e => hlt m e).1
        rw [hF.bounds] at h1
        exact h1⟩
      have hu' : CutUnwind.unwW P mabi L j σ1 (τ.st k) := by
        change P.unw L j σ1 (τ.st k) at hu; rw [S0.unw] at hu; exact hu
      obtain ⟨_, ops, pcs, hj, -, -, hf, hcode, hp, -⟩ := hu'
      exact ⟨ops, pcs, _, hj, hf, hcode, hp⟩
  cases x' with
  | exit =>
    have h : WExit (withProph P F.cm F.ma F.pw) mabi (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
        σ' (k, F.E k) := hx'
    exact absurd runk h.1
  | atCut c =>
    obtain ⟨hI, hex⟩ := F.obl.obl.start c σ' _ hx'
    exact key (hI _) hex
  | inPath c π i => exact key hx'.1 hx'.2

include R0 S ulens hne hX hcert b O in
/-- **What is known of a run up to each position**, one step at a time: the run up to `n` is followed, and each premise
is asked of the step from there. At a position inside a cold stub the stub's branch is on the run before it. -/
theorem soFar_run (τ : Traj (edgeW P mabi) s0) : ∀ n (hin : InLen τ.len n), SoFar σ0 (upto τ n hin) := by
  intro n
  induction n with
  | zero =>
    intro hin
    refine ⟨fun m hm => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun i hi => ?_, fun m hm hs => ?_,
      fun k hk => absurd (hk 0 rfl) (Nat.not_succ_le_zero k)⟩
    · exact absurd (Nat.lt_of_lt_of_le hj (hm 0 rfl)) (Nat.not_lt_zero j)
    · exact absurd (Nat.lt_of_lt_of_le hj (hm 0 rfl)) (Nat.not_lt_zero j)
    · exact absurd (hi 0 rfl) (Nat.not_succ_le_zero i)
    · obtain ⟨i, sb, h⟩ := hs
      have hlt : i < m := h.1
      exact absurd (Nat.lt_of_lt_of_le hlt (hm 0 rfl)) (Nat.not_lt_zero i)
  | succ n ih =>
    intro hin
    have hn : InLen τ.len n := hin.le (Nat.le_succ n)
    have H : SoFar σ0 (upto τ n hn) := ih hn
    have run : (τ.st n).outcome = .running := running_of_step (τ := τ) hin
    have F : FollowedTo σ0 (upto τ n hn) n :=
      followedTo_of R0 S ulens hne hX hcert b O (upto τ n hn) H (inLen_upto n) run
    have M := H.mem n (inLen_upto n)
    refine ⟨fun m hm => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun i hi hr hpk => ?_, fun m hm hs => ?_,
      fun k hk => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_le hj (hm (n + 1) rfl)) with h | h
      · exact M.writes j h
      · subst h
        exact O.writes τ j hn run H F
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_le hj (hm (n + 1) rfl)) with h | h
      · exact M.moves j h
      · subst h
        exact O.moves τ j hin H F
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (hi (n + 1) rfl) with h | h
      · exact H.xret i ((inLen_upto n).le h) hr hpk
      · subst h
        exact O.xret τ i hin H F hr hpk
    · rcases Nat.le_or_eq_of_le_succ (hm (n + 1) rfl) with h | h
      · exact H.stub m ((inLen_upto n).le h) hs
      · subst h
        obtain ⟨i, sb, h⟩ := hs
        have hle : i ≤ n := Nat.le_of_lt_succ h.1
        have Hi : SoFar σ0 (upto τ i (hn.le hle)) := H.le hle
        have runi : (τ.st i).outcome = .running := running_of_step (τ := τ) (hin.le h.1)
        have falls := fallsSo R0 S ulens hne hX hcert b O (upto τ i (hn.le hle)) Hi (inLen_upto i) runi (sb := sb) h.2.1
        exact O.inside τ i (n + 1) sb hin h
          (branch_out (τ := upto τ i (hn.le hle)) (inLen_upto i) Hi.stub h.2.1) falls
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (hk (n + 1) rfl) with h | h
      · exact H.before k ((inLen_upto n).le h)
      · subst h
        exact F

/-! ## Every run -/

include R0 S ulens hne hX hcert b O in
/-- **What is known of every run from a boot state.** -/
theorem soFar_all (τ : Traj (edgeW P mabi) s0) : SoFar σ0 τ where
  mem := fun n hin =>
    have M := (soFar_run R0 S ulens hne hX hcert b O τ n hin).mem n (inLen_upto n)
    ⟨M.writes, M.moves⟩
  xret := fun i hi => (soFar_run R0 S ulens hne hX hcert b O τ (i + 1) hi).xret i (inLen_upto (i + 1))
  stub := fun m hm => (soFar_run R0 S ulens hne hX hcert b O τ m hm).stub m (inLen_upto m)
  before := fun n hn => (soFar_run R0 S ulens hne hX hcert b O τ (n + 1) hn).before n (inLen_upto (n + 1))

include R0 S ulens hne hX hcert b O in
/-- **`MemOwe` of every run from a boot state**, for what reads it of a reachable state (`HeapAheadRun`). -/
theorem memOwe_all : MemOwe P mabi s0 where
  writes := fun u k tr seg run os bs xs => by
    obtain ⟨τ, hl, rfl, -⟩ := exists_traj seg
    have hin : InLen τ.len k := fun m e => by rw [hl] at e; cases e; exact Nat.le_refl _
    have H := soFar_run R0 S ulens hne hX hcert b O τ k hin
    exact O.writes τ k hin run H
      (followedTo_of R0 S ulens hne hX hcert b O (upto τ k hin) H (inLen_upto k) run) os bs xs
  moves := fun τ n hl => by
    have hin : InLen τ.len (n + 1) := fun m e => by rw [hl] at e; cases e; exact Nat.le_refl _
    exact ((soFar_all R0 S ulens hne hX hcert b O τ).mem (n + 1) hin).moves n (Nat.lt_succ_self n)

/-- **Every run from a boot state is followed** by the whole-program instance on it. -/
noncomputable def follow_all (τ : Traj (edgeW P mabi) s0) : Followed P mabi σ0 τ :=
  followSo R0 S ulens hne hX hcert b O τ (soFar_all R0 S ulens hne hX hcert b O τ)

theorem followedAt_all (τ : Traj (edgeW P mabi) s0) :
    MacroFacts.FollowedAt (follow_all R0 S ulens hne hX hcert b O τ) :=
  followedAt_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ (soFar_all R0 S ulens hne hX hcert b O τ))

theorem owes_all (τ : Traj (edgeW P mabi) s0) {n : Nat} (hin : InLen τ.len n) :
    BoundaryOwes (follow_all R0 S ulens hne hX hcert b O τ) n :=
  owesSo R0 S ulens hne hX hcert b O τ (soFar_all R0 S ulens hne hX hcert b O τ) hin

include R0 S ulens hne hX hcert b O in
/-- **At a branch to a cold stub** of any run the branch not taken goes on where the stub jumps back to
(`MacroStub.FallsAt`). -/
theorem falls_all (τ : Traj (edgeW P mabi) s0) {i : Nat} (hin : InLen τ.len (i + 1)) {sb : mach_verify.segprod.Stub}
    (hat : AtStub P (τ.st i) sb) : GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back :=
  fallsSo R0 S ulens hne hX hcert b O τ (soFar_all R0 S ulens hne hX hcert b O τ) (hin.le (Nat.le_succ i))
    (running_of_step hin) hat

/-- **MACRO-FACTS of every run from a boot state.** `quiet`, `back`: T6. -/
theorem macroFacts_all (τ : Traj (edgeW P mabi) s0)
    (quiet : ∀ i c, InLen τ.len i → InStub P τ.st i →
      P.tbl.calleeAt P.prog (τ.st i).func (τ.st i).m.pc = some c → MacroEmit.QuietCallee c)
    (back : τ.len = none → ∀ i sb, AtStub P (τ.st i) sb → ∃ j, i < j ∧ AtBack P (τ.st j) sb) :
    MacroFacts.MacroFacts (follow_all R0 S ulens hne hX hcert b O τ) := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  exact MacroRun.macroFacts_followed htbl S0.prod (followedAt_all R0 S ulens hne hX hcert b O τ) S0.facts
    (len_of S0.trace) (lastNoCall_of S0.trace) (fun _ _ _ _ h => by rw [S0.unw] at h; exact h)
    (fun n hin _ => owes_all R0 S ulens hne hX hcert b O τ hin) quiet back

end Runs

end BeamcProofs.RouteB.Checker.FollowStub
