import BeamcProofs.RouteB.Checker.FollowRun
import BeamcProofs.RouteB.Checker.HeapRun
import BeamcProofs.RouteB.Checker.MacroRun

/-!
# The cold stubs of a followed run (MACRO-FACTS, T6; LV)

`FollowRun.follow_of` asks where the cold stubs' ops are (`StubOps`), and what the cold stubs do is read off where the
run is (`WalkPos.pos_followed`), of a followed run. The knot is cut by the length: whether position `m` inside a stub is
at one of the stub's ops is asked of the run up to `m - 1`, which holds the stub's branch, and that run is followed with
the stub ops below `m` (`stubOps_run`).

* `follow_all`: every run from a boot state is followed, at `MacroBounds`' boundaries (`followedAt_all`);
* `falls_all`: at a branch to a cold stub the branch not taken goes on where the stub jumps back to (`MacroStub.FallsAt`);
* `macroFacts_all`: MACRO-FACTS of every such run.

Premises, of the program and of every run from the boot state (`RunsOwe`): `start`, `steps` (`FollowRun`); `MemOwe`'s `writes` and
`moves`, where a step writes and how it moves the heap register (`memHere_run`: the memory of every state); `xret`, what
a packed resolver that returned gave; `inside`, `quiet` and `back`, the run of a cold stub (T6: `MacroStub.inside_op`,
`stubQuiet_at`, `back_at`; G7).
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
open BeamcProofs.Top (Traj InLen RelSeg)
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

/-- **What the steps of every run from the boot state owe of the memory and the heap register** (named premises). -/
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

/-- **What every run from the boot state owes** (named premises). -/
structure RunsOwe (P : WProg World) (mabi : MachEv.Abi) (row : MachEv.AbiRow) (s0 : MachEv.State World)
    : Prop extends MemOwe P mabi s0 where
  /-- The preamble's reads (START-NODES); of the program, not of a run. -/
  start : ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c
  steps : ∀ τ : Traj (edgeW P mabi) s0, StubOps τ → StepsOwe (selfRun τ) row
  /-- `ResolverOk.xret`. -/
  xret : ∀ (τ : Traj (edgeW P mabi) s0) i, InLen τ.len (i + 1) → Resolved P τ.st i →
    (τ.st (i + 1)).m.regs P.arch.retReg = P.prog.xret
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
  (O : RunsOwe P mabi row s0)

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
theorem runOwes_of (τ : Traj (edgeW P mabi) s0) (so : StubOps τ) : RunOwes row τ where
  start := O.start
  steps := O.steps τ so
  abs := abs_run S b τ
  stub := so
  mem := fun m hin => memHere_run b m hin (O.toMemOwe.run τ hin)

/-- The run followed, its stub ops given. -/
noncomputable def followSo (τ : Traj (edgeW P mabi) s0) (so : StubOps τ) : Followed P mabi σ0 τ :=
  follow_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ so)

/-- **What a followed run owes at its boundaries** (`BoundaryOwes`), its stub ops given. -/
theorem owesSo (τ : Traj (edgeW P mabi) s0) (so : StubOps τ) {n : Nat} (hin : InLen τ.len n) :
    BoundaryOwes (followSo R0 S ulens hne hX hcert b O τ so) n := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  obtain ⟨_, _, _, _, init, -⟩ := b.boot
  exact EmptyMoved.boundaryOwes_empty S0.prod _ rfl rfl rfl rfl init.2.2.1 init.2.1 hin
    ⟨S0.thunk, S0.xret, fun i hi hr => O.xret τ i (hin.le hi) hr⟩ S0.facts (fun g hg => (S0.fn g hg).table)
    fun k hk hb np _ => noStub_boundary S0.prod (hin.le hk) (fun m hm hs => so m (hin.le (hm.trans hk)) hs) hb np

include R0 S ulens hne hX hcert b O in
/-- **Where the run is**, its stub ops given, at every position up to a running one. -/
theorem posSo (τ : Traj (edgeW P mabi) s0) (so : StubOps τ) {n : Nat} (hin : InLen τ.len n)
    (run : (τ.st n).outcome = .running) : ∀ j, j ≤ n → RunPos.Pos P τ.st j := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  exact pos_followed (followSo R0 S ulens hne hX hcert b O τ so)
    (followedAt_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ so)) S0.facts (len_of S0.trace)
    (lastNoCall_of S0.trace) (fun _ _ _ _ h => by rw [S0.unw] at h; exact h) hin run
    (owesSo R0 S ulens hne hX hcert b O τ so hin)

include R0 S ulens hne hX hcert b O in
/-- At a branch to a cold stub, the stub ops given up to it. -/
theorem fallsSo (τ : Traj (edgeW P mabi) s0) (so : StubOps τ) {i : Nat} (hin : InLen τ.len i)
    (run : (τ.st i).outcome = .running) {sb : mach_verify.segprod.Stub} (hat : AtStub P (τ.st i) sb) :
    GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  exact falls_of_pos S0.prod (fun g hg => (S0.fn g hg).table) (fun g ops h => S0.lp g (S0.all g ops h))
    (fun g ops h => S0.below g (S0.all g ops h)) hin
    (posSo R0 S ulens hne hX hcert b O τ so hin run i (Nat.le_refl i)) (branch_out hin so hat) hat

include R0 S ulens hne hX hcert b O in
/-- **The stub ops of every run**: at position `m` the run up to `m - 1` is followed, and the stub's branch is on it. -/
theorem stubOps_run (τ : Traj (edgeW P mabi) s0) : StubOps τ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rintro hin ⟨i, sb, h⟩
    have hlt : i < m := h.1
    have hi : InLen τ.len i := hin.le (Nat.le_of_lt hlt)
    have so : StubOps (upto τ i hi) := fun m' hm' hs' =>
      ih m' (Nat.lt_of_le_of_lt (hm' i rfl) hlt) (hi.le (hm' i rfl)) hs'
    have run : (τ.st i).outcome = .running := running_of_step (τ := τ) (hin.le hlt)
    have falls := fallsSo R0 S ulens hne hX hcert b O (upto τ i hi) so (inLen_upto i)
      run (sb := sb) h.2.1
    exact O.inside τ i m sb hin h (branch_out (τ := upto τ i hi) (inLen_upto i) so h.2.1) falls

/-! ## Every run -/

/-- **Every run from a boot state is followed** by the whole-program instance on it. -/
noncomputable def follow_all (τ : Traj (edgeW P mabi) s0) : Followed P mabi σ0 τ :=
  followSo R0 S ulens hne hX hcert b O τ (stubOps_run R0 S ulens hne hX hcert b O τ)

theorem followedAt_all (τ : Traj (edgeW P mabi) s0) :
    MacroFacts.FollowedAt (follow_all R0 S ulens hne hX hcert b O τ) :=
  followedAt_of R0 S ulens hne hX hcert b τ (runOwes_of S b O τ (stubOps_run R0 S ulens hne hX hcert b O τ))

theorem owes_all (τ : Traj (edgeW P mabi) s0) {n : Nat} (hin : InLen τ.len n) :
    BoundaryOwes (follow_all R0 S ulens hne hX hcert b O τ) n :=
  owesSo R0 S ulens hne hX hcert b O τ (stubOps_run R0 S ulens hne hX hcert b O τ) hin

include R0 S ulens hne hX hcert b O in
/-- **At a branch to a cold stub** of any run the branch not taken goes on where the stub jumps back to
(`MacroStub.FallsAt`). -/
theorem falls_all (τ : Traj (edgeW P mabi) s0) {i : Nat} (hin : InLen τ.len (i + 1)) {sb : mach_verify.segprod.Stub}
    (hat : AtStub P (τ.st i) sb) : GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back :=
  fallsSo R0 S ulens hne hX hcert b O τ (stubOps_run R0 S ulens hne hX hcert b O τ) (hin.le (Nat.le_succ i))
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
