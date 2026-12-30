import BeamcProofs.CertCheck.SegprodGcStubKeeps
import BeamcProofs.CertCheck.StartReadsOf
import BeamcProofs.RouteB.Checker.ResolverKey
import BeamcProofs.RouteB.Checker.StoreRun
import BeamcProofs.RouteB.Checker.StubInside
import BeamcProofs.RouteB.Checker.StubStays

/-!
# The steps inside a cold stub of a followed run (`StubStore`, `StubMoves`, MACRO-FACTS, T6; LV)

What `RunsOwe.writes` and `RunsOwe.moves` still ask of the ops of a cold stub:

* `stubStore_of`: a stub's saves go through SP (`StubOp`), so a stub has no other `Store`;
* `stubMoves_of`: a stub's local step keeps the heap register (`SegprodGcStubKeeps.stub_keeps_heap`).

Both are asked of a run followed up to the position. There the stub's branch is in no stub, and the branch not taken goes
on at the stub's `back` (`branch_known`): from where the run is at the branch, and not from `FollowStub.falls_all`, which
takes `RunsOwe`.

* `runsOwe_of`: `RunsOwe` from these two, `StoreRun.writes_owed`, `HeapMovesRun.moves_owed`, `ResolverKey.xret_owed` and
  G7's `StubInside.inside_owed`; `start` (START-NODES' `StartReads`) is `startReads_prog`, of contracts that do not
  name the value `NONE` (`locs_named`). Left as a premise: `steps` (`FollowRun.StepsOwe`);
* `macroFacts_run`: MACRO-FACTS of every run from the boot state, over `RunsOwe` alone: `quiet` and `back` from G7's
  `StubInside.quiet_run` and `back_run`.
-/

namespace BeamcProofs.RouteB.Checker.StubRun

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat StubMoves moves_owed)
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroStub
open BeamcProofs.RouteB.Checker.ResolverKey (Keys xret_owed)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StoreRun (StubStore writes_owed)
open BeamcProofs.RouteB.Checker.StubBounds (falls_of_pos)
open BeamcProofs.RouteB.Checker.StubInside (stubsOf_prog inside_owed quiet_run back_run)
open BeamcProofs.RouteB.Checker.StubStays (RegsAre)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : State World}
  {row : MachEv.AbiRow} {sigs : Sigs}

/-- **The branch to the cold stub a followed run is in** is in no stub, and not taken goes on at the stub's `back`. -/
theorem branch_known (S : ProgStat P mabi row sigs) {τ : Traj (edgeW P mabi) s0} {n i j : Nat}
    {sb : mach_verify.segprod.Stub} (hin : InLen τ.len n) (hj : j ≤ n) (so : SoFar σ0 τ) (H : FollowedTo σ0 τ n)
    (h : InStubAt P τ.st i j sb) : ¬ InStub P τ.st i ∧ FallsAt P τ.st i := by
  have hi : i ≤ n := (Nat.le_of_lt h.1).trans hj
  have out := branch_out (hin.le hi) so.stub h.2.1
  obtain ⟨_, _, _, pos⟩ := H
  exact ⟨out, fun _ hat _ => falls_of_pos S.prod (fun g hg => (S.fn g hg).table)
    (fun g ops h => S.lp g (S.all g ops h)) (fun g ops h => S.below g (S.all g ops h)) (hin.le hi) (pos i hi) out hat⟩

/-- **A cold stub's `Store` goes through SP.** -/
theorem stubStore_of {dep : Nat → Nat → Bool} (S : ProgStat P abiReal row sigs) (x86 : P.arch = MachEv.Arch.x86) :
    StubStore P dep σ0 s0 := by
  intro τ n j hin hj so H hs _ r b off hop hb
  obtain ⟨i, sb, h⟩ := hs
  obtain ⟨out, falls⟩ := branch_known S hin hj so H h
  obtain ⟨_, _, _, htbl⟩ := S.tbl
  obtain ⟨op, ho, hso⟩ := inside_op htbl S.prod.ops (stubsOf_prog S) (hin.le hj) h out falls
  obtain ⟨_, _, hop0, -⟩ := h.2.1
  have sp := (S.fn _ (S.all _ _ (ops_at S.prod.ops hop0).1)).ri.1
  rw [x86] at sp
  have eop : op = .Store r b off := Option.some.inj (ho.symm.trans hop)
  rw [eop] at hso
  have e : b = (P.W (τ.st i).func).p0.ri.sp := by
    rcases hso with ⟨_, h⟩ | ⟨_, _, h⟩ | h
    · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
      · cases h
      · injection h
      · cases h
      · cases h
    · rcases h with ⟨_, h, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
    · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ <;> cases h
  exact absurd ((congrArg UScalar.val e).trans sp) hb

/-- **A local step inside a cold stub keeps the heap register.** `regs`: the producer's registers are the machine's
(`StubStays.regsAre_x86`). -/
theorem stubMoves_of (S : ProgStat P mabi row sigs) (regs : ∀ g, g < P.nfun → RegsAre P.arch (P.W g).p0) :
    StubMoves P mabi σ0 s0 := by
  intro τ n hin so H hs ops m' hopsN step
  obtain ⟨i, sb, h⟩ := hs
  obtain ⟨out, falls⟩ := branch_known S hin (Nat.le_refl n) so H h
  obtain ⟨thunkOf, unpack, exportOf, htbl⟩ := S.tbl
  have hS := stubsOf_prog S
  obtain ⟨hij, hat, no⟩ := h
  obtain ⟨cc, l, hop, hst⟩ := id hat
  obtain ⟨hops, hget⟩ := ops_at S.prod.ops hop
  have hla := BeamcProofs.CertCheck.SegprodGcSiteDispatch.labelsAgree_of (hS.lp _ _ hops) (hS.below _ _ hops)
    (hS.unique _ _ hops)
  have hno := BeamcProofs.CertCheck.SegprodGcSiteDispatch.noLabelNone_of (hS.below _ _ hops)
  have hs : BeamcProofs.CertCheck.SegprodGcStubRun.Steps P.arch mabi P.prog
      (MachEv.abiTable P.arch thunkOf unpack exportOf) P.runtime (fun k => τ.st (i + k)) (n - i) := by
    intro k hk
    have h := τ.step (i + k) (hin.le (by omega))
    rw [← htbl]
    exact ⟨_, h⟩
  have outs : ∀ m, 0 < m → m ≤ n - i →
      P.prog.opAt (τ.st (i + m)).func (τ.st (i + m)).m.pc ≠ some (.Label sb.back) :=
    fun m h1 h2 => no (i + m) (by omega) (by omega)
  have e1 : i + (n - i) = n := by omega
  -- the run is in the branch's function
  have fn : (τ.st n).func = (τ.st i).func := by
    have k := (BeamcProofs.CertCheck.SegprodGcStubRun.stub_inside hla hno hst hops (st := fun k => τ.st (i + k))
      (J := n - i) rfl hget (falls sb hat out) hs (by omega) outs).1
    simpa only [e1] using k
  have eops : ops = (P.W (τ.st i).func).mf.ops.val := by
    rw [fn] at hopsN
    exact S.prod.ops _ _ hopsN
  subst eops
  have R := regs _ (S.all _ _ hops)
  have key := BeamcProofs.CertCheck.SegprodGcStubKeeps.stub_keeps_heap hla hno R.heap (fun d hd => (R.args d hd).2)
    hst hops (st := fun k => τ.st (i + k)) (J := n - i) rfl hget (falls sb hat out) hs (by omega) outs (m' := m')
    (by simpa only [e1] using step)
  simp only [e1] at key
  exact .inl key

/-- **The preamble's reads** (`RunsOwe.start`) of a program's functions. -/
theorem startReads_prog (S : ProgStat P mabi row sigs)
    (named : ∀ g, g < P.nfun → ∀ c (hc : c < (P.X g).cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named ((P.X g).cert.contracts.val[c]).mach_locs.val v →
        v ≠ ssa_sym.sym.NONE.val) :
    ∀ g, g < P.nfun → ∀ c : Nat, BeamcProofs.CertCheck.PendFreeStart.StartReads (P.X g) c := fun g hg c =>
  have E := (S.fn g hg).edge
  BeamcProofs.CertCheck.StartReadsOf.startReads_of (E.mean c) (E.facts c) (E.typed c) (named g hg c)

/-- **What every run from the boot state owes**, at the real ABI on x86-64. -/
theorem runsOwe_of {cert : MachRel.Cert} {dep : Nat → Nat → Bool} {fl : Nat → Nat → beamc_core.mach.Cond → Bool}
    (real : mabi = abiReal) (b : Boot P mabi cert s0 σ0) (S : ProgStat P mabi row sigs)
    (G : ∀ g, g < P.nfun → MoveStat P g) (cs : CodeStatic P.prog P.tbl dep fl) (x86 : P.arch = MachEv.Arch.x86)
    (frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (regs : ∀ g, g < P.nfun → RegsAre P.arch (P.W g).p0)
    (named : ∀ g, g < P.nfun → ∀ c (hc : c < (P.X g).cert.contracts.val.length), ∀ v,
      BeamcProofs.CertCheck.StartCoh.Named ((P.X g).cert.contracts.val[c]).mach_locs.val v →
        v ≠ ssa_sym.sym.NONE.val)
    (steps : ∀ τ : Traj (edgeW P mabi) s0, SoFar σ0 τ → StepsOwe (selfRun τ) row)
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys P unpack exportOf)
    (rf : ∀ g, g < P.nfun → BeamcProofs.SsaSym.Ext.RawFlow (P.X g).f) :
    RunsOwe P mabi row σ0 s0 where
  start := startReads_prog S named
  smSound := fun g hg c =>
    have E := (S.fn g hg).edge
    BeamcProofs.CertCheck.CutWalk.smSound_of_rows E.rows (rf g hg) E.mean E.facts E.typed (named g hg)
  steps := steps
  writes := fun τ n hn run so H os bs xs =>
    writes_owed real b S G cs x86 frame (by subst real; exact stubStore_of S x86) K τ n hn run so H os bs xs
  moves := fun τ n hn so H here nr => moves_owed b S G x86 real cs.run (stubMoves_of S regs) τ n hn so H here nr
  xret := by
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    exact xret_owed K S.prod init (fun g hg => (S.fn g hg).table) fun g hg => (S.fn g hg).args
  inside := inside_owed S

/-- **MACRO-FACTS of every run from the boot state**, its cold stubs included. -/
theorem macroFacts_run (R0 : Reads) (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (b : Boot P mabi cert s0 σ0)
    (O : RunsOwe P mabi row σ0 s0) (τ : Traj (edgeW P mabi) s0) :
    MacroFacts.MacroFacts (follow_all R0 S ulens hne hX hcert b O τ) := by
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  have falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back :=
    fun _ _ hin hat => falls_all R0 S ulens hne hX hcert b O τ hin hat
  exact macroFacts_all R0 S ulens hne hX hcert b O τ (quiet_run S0 τ falls) (back_run S0 τ falls)

end BeamcProofs.RouteB.Checker.StubRun
