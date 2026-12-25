import BeamcProofs.RouteB.Checker.CutDead
import BeamcProofs.RouteB.Checker.StubRun
import BeamcProofs.Top.ComposeCut
import BeamcProofs.Top.CutHeapRow
import BeamcProofs.Top.CutNoTrap
import BeamcProofs.Top.MachSimOfRuns

/-!
# The selection hop of a CUT build (CUT-SELHOP; P1)

`selHopX86_cut` is `composeCut_of`'s `hselhop`: from a CUT run, `MachSimAtBootOf` at every finished encoding. The parts:

* `runFacts_followed`: `RunFacts` of the followed whole program at a boot state. Every run is followed
  (`FollowStub.follow_all`), with its macro steps (`StubRun.macroFacts_run`) and its resettling
  (`MacroWindow.settles_of`); the guard is a premise at the reachable states, and no reachable state is dead
  (`CutDead.not_dead`, with `CutNoTrap.noTrap_reach`);
* `machSimAtBootOf_of_followed`: the program is the instance's (`FollowedProg`), so `machSimAtBoot_of_runs` applies;
* the followed program at a run is `CutHeapRow.followed_of_run`, the guard `CutHeapRow.guardRunsX86_cut`.

`composeCut_of_open`: `Stmt.composeCut` with one premise left, what is open of the followed program (`OpenX86`: the
`just` field of `CutFollowedProg.ProgOpen`). It is asked of every CUT run and is not proved here.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.CutSelHop

open BeamcCore.CertCheck
open BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.CertCheck.SegprodGcStub (GoesOnAt)
open BeamcProofs.CertCheck.SegprodGcStubTrack (StubOp)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutCompose (low)
open BeamcProofs.RouteB.Checker.CutDead (LiveGuard)
open BeamcProofs.RouteB.Checker.CutGuard (GuardRuns)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.FollowRun (Boot)
open BeamcProofs.RouteB.Checker.FollowStub
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroStub
open BeamcProofs.RouteB.Checker.NoTrapRun (NoTrap)
open BeamcProofs.RouteB.Checker.StubInside (stubsOf_prog)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0
open BeamcProofs.Top BeamcProofs.Top.General BeamcProofs.Top.ComposeX86
open BeamcProofs.Top.CutCtxOf (certCut)
open BeamcProofs.Top.CutHeapAhead (FollowedProg)
open BeamcProofs.Top.CutHeapRow

variable {World : Type}

/-- **The first hop's guard rules out a dead state** (`LiveGuard`). -/
theorem liveGuard_of {arch : Arch} {abi : MachEv.Abi} {prog : Prog} {tbl : AbiTable World}
    {rows : Nat → Option (Nat × List FLoc)} {s : MachEv.State World} (g : GuardHopLC arch abi prog tbl rows s) :
    LiveGuard arch abi prog tbl s :=
  ⟨g.1.1.1, g.1.1.2.2.2.1, g.1.2, g.2.2.1⟩

/-- No op of a cold stub is a `Trap`. -/
theorem stubOp_not_trap {p : mach_verify.segprod.Prod} {op : beamc_core.mach.MachOp} (h : StubOp p op) :
    op ≠ .Trap := by
  rintro rfl
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h
  · rcases h with ⟨_, h, -⟩ | ⟨⟨_, h⟩, -⟩ <;> cases h
  · rcases h with ⟨_, h⟩ | ⟨_, _, h, -⟩ | ⟨_, h⟩ <;> cases h

section Runs
variable {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} {σ0 : FullMachine.State World}
  {row : MachEv.AbiRow} {sigs : Sigs}

/-- **A position inside a cold stub is at no `Trap`** (`CutNoTrap.noTrap_reach`'s `stub`). -/
theorem noTrap_stub (S0 : ProgStat P mabi row sigs) (τ : Traj (edgeW P mabi) s0)
    (falls : ∀ i sb, InLen τ.len (i + 1) → AtStub P (τ.st i) sb →
      GoesOnAt (P.W (τ.st i).func).mf.ops.val (τ.st i).m.pc sb.back) {j : Nat} (hin : InLen τ.len j)
    (h : InStub P τ.st j) : NoTrap P (τ.st j) := by
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  obtain ⟨i, sb, h⟩ := h
  have F : ∀ k, k < j → FallsAt P τ.st k := fun k hk sb' hat' _ => falls k sb' (hin.le (Nat.succ_le_of_lt hk)) hat'
  have hij : i < j := h.1
  have out := branch_outside htbl S0.prod.ops (stubsOf_prog S0) i (hin.le (Nat.le_of_lt hij))
    (fun k hk => F k (Nat.lt_trans hk hij)) sb h.2.1
  obtain ⟨op, ho, hso⟩ := inside_op htbl S0.prod.ops (stubsOf_prog S0) hin h out (F i hij)
  intro ht
  exact stubOp_not_trap hso (Option.some.inj (ho.symm.trans ht))

/-- **`RunFacts` of the followed whole program at a boot state**, from the guard at the reachable states. -/
theorem runFacts_followed (S : ∀ cm ma pw, ProgStat (withProph P cm ma pw) mabi row sigs)
    (ulens : ∀ L ∈ P.ulens, 0 < L) (hne : ∃ L, L ∈ P.ulens) {cert : MachRel.Cert} (hX : BootX P mabi cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < P.nfun) (b : Boot P mabi cert s0 σ0)
    (O : RunsOwe P mabi row σ0 s0) (ap : RecvTotal.RetApart P.arch) {guard : MachEv.State World → Prop}
    (guarded : ∀ {n tr t}, RelSeg (edgeW P mabi) s0 n tr t → guard t)
    (live : ∀ {t}, guard t → LiveGuard P.arch mabi P.prog P.tbl t) :
    RunFacts (edgeW P mabi) (MachEv.Ends P.arch mabi P.prog P.tbl) (low P.runtime P.code) guard
      (MidStop P.arch mabi P.prog P.tbl) s0 σ0 := by
  let R0 : Reads := Reads.ofState s0.m
  have S0 : ProgStat P mabi row sigs := S P.cm P.ma P.pw
  have at' := followedAt_all R0 S ulens hne hX hcert b O
  have M := StubRun.macroFacts_run R0 S ulens hne hX hcert b O
  have can : ∀ (τ : Traj (edgeW P mabi) s0) j, InLen τ.len j → CanStep P.arch mabi P.prog P.tbl (τ.st j) :=
    fun τ j hin => by
      obtain ⟨tr, p⟩ := HeapRun.path_traj τ j hin
      exact (live (guarded p)).canStep
  have noTrap := CutNoTrap.noTrap_reach (follow_all R0 S ulens hne hX hcert b O) at' S0.prod S0.facts
    (len_of S0.trace) (lastNoCall_of S0.trace) (fun _ _ _ _ h => by rw [S0.unw] at h; exact h)
    (fun τ n hin _ => owes_all R0 S ulens hne hX hcert b O τ hin)
    (fun τ n hin _ j hj h => noTrap_stub S0 τ
      (fun i sb hi hat => falls_all R0 S ulens hne hX hcert b O τ hi hat) (hin.le hj) h)
  have run0 : s0.outcome ≠ .fault := by
    obtain ⟨_, _, _, _, init, -⟩ := b.boot
    rw [init.2.2.2.1]
    exact nofun
  refine runFacts_whole (follow_all R0 S ulens hne hX hcert b O) (fun τ => MacroFacts.macroSteps_of (M τ))
    (MacroFacts.resettles_of M (MacroWindow.settles_of S0.prod at' can)) guarded fun path noStep noEnd noStop => ?_
  exfalso
  obtain ⟨_, _, _, htbl⟩ := S0.tbl
  have nd := CutDead.not_dead (runtime := P.runtime) (abi := mabi) (prog := P.prog) ap run0
    (fun k tr t p => by
      rw [← htbl] at p ⊢
      exact live (guarded p))
    (fun k tr t p => by
      rw [← htbl] at p
      exact noTrap k tr t p)
    (by rw [← htbl]; exact path)
  rw [← htbl] at nd
  exact nd.elim noStep fun h => h.elim noEnd noStop

end Runs

/-- **The selection hop at the boot split points** of an instance the followed program is about, from the guard along
the runs. `wired` is what `machBoot_wiring_cut` gives of a call. -/
theorem machSimAtBootOf_of_followed {i : MachEvInst} {runtime : Runtime World} {lowered : FullSsa.Program}
    {cert : MachRel.Cert} {Pr Pr' : Process World → Prop} {P : WProg World} {row : MachEv.AbiRow} {sigs : Sigs}
    (F : FollowedProg i runtime lowered cert Pr P row sigs) (ap : RecvTotal.RetApart i.arch) {st : Stages}
    {rows : Nat → Option (Nat × List FLoc)} (pr : ∀ process, Pr' process → Pr process)
    (wired : ∀ call (process : Process World) s0, MachBoot i st call process s0 → ∀ point,
      call.entry lowered = some point →
      ∃ f fc, Init i.arch i.abi i.prog f s0 ∧ cert.funcs s0.func = some fc ∧
        BootOk i.arch i.abi i.prog runtime s0 fc process call.args ∧ point = ⟨fc.modAtom, fc.base⟩)
    (guard : ∀ call (process : Process World) s0, MachBoot i st call process s0 → Pr' process → ∀ point,
      call.entry lowered = some point →
      SafeFrom (FullSsa.step runtime lowered) (State.initial point process call.args) →
      GuardRuns i.arch i.abi i.prog (i.tbl World) rows runtime s0) :
    MachSimAtBootOf i (GuardHopLC i.arch i.abi i.prog (i.tbl World) rows) st runtime lowered Pr' := by
  refine machSimAtBoot_of_runs fun call process s0 mb pr' point entered _ safe => ?_
  have w := wired call process s0 mb point entered
  have G := guard call process s0 mb pr' point entered safe
  have ret : (P.X s0.func).f.ret_types.val = [.Term] := by
    obtain ⟨_, fc, -, hfc, -⟩ := w
    exact F.ret _ (F.funcs _ fc hfc)
  have b : Boot P i.abi cert s0 (State.initial point process call.args) :=
    CutFollowBoot.boot_of_machBoot F.arch F.prog mb (by rw [F.runtime]; exact w)
      (by rw [F.runtime, F.code]; exact safe) ret
  have h := runFacts_followed (guard := GuardHopLC P.arch i.abi P.prog P.tbl rows) F.stat F.ulens F.ulensNe F.bootX
    F.funcs b (F.owes _ _ b (pr process pr')) (by rw [F.arch]; exact ap)
    (fun {n tr t} p => by
      rw [edgeW, F.arch, F.prog, F.tbl, F.runtime] at p
      rw [F.arch, F.prog, F.tbl]
      exact G t ⟨n, tr, p⟩) liveGuard_of
  rw [edgeW, F.arch, F.prog, F.tbl, F.runtime, F.code] at h
  exact h

/-- **CUT-SELHOP at a CUT run** (`composeCut_of`'s `hselhop`), from what is open of the followed program. -/
theorem selHopX86_cut {prod : Production} {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness}
    {st : Stages} {img obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea} {lowered : FullSsa.Program}
    (run : CertifiedRunCut prod raw .LinuxX86_64 wit st img)
    (built : programExt (lowOf st) (linkExternal model.link) (some st.funIndex) = some lowered)
    (env : LoadsImageX86 model funs bootRet literals) (law : FetchCommuteAtBoot model)
    (opens : OpenX86 obj model st wit bootRet literals) :
    SelHopX86 obj model st bootRet literals lowered fun process =>
      ∃ call native, model.boot obj call process native := by
  intro final out w sites steps rets enc
  have B := bootFacts_of_run run
  intro call process s0 mb
  obtain ⟨g, hg, -⟩ := mb.init
  obtain ⟨P, row, sigs, F, -⟩ := followed_of_run run env opens final out w sites steps rets enc lowered built
    (Nat.zero_lt_of_lt (machFuncOfExport_lt hg))
  exact machSimAtBootOf_of_followed F RecvTotal.retApart_x86
    (fun process ⟨call, native, b⟩ => law call process native b)
    (fun call process s0 mb point entered => CutMachBoot.machBoot_wiring_cut built B.ids B.sameLen B.selId
      B.lowExports B.machExports B.exportArity B.ne B.terms call process s0 mb point entered)
    (fun call process s0 mb pr point entered safe => guardRunsX86_cut run env law opens final out w sites steps rets
      enc call process s0 lowered point pr built entered safe mb) call process s0 mb

/-- **`Stmt.composeCut`** with one premise left: what is open of the followed program, at every CUT run. -/
theorem composeCut_of_open
    (opens : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8)) (wit : witness.ProgramWitness)
      (st : Stages) (img obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
      CertifiedRunCut prod raw .LinuxX86_64 wit st img → LoadsImageX86 model funs bootRet literals →
      DriverAgrees obj img → model.Coherent → FetchCommuteAtBoot model →
      OpenX86 obj model st wit bootRet literals) : Stmt.composeCut :=
  composeCut_of
    (fun W prod raw wit st img obj model funs bootRet literals run env agrees coherent law =>
      guardRunsX86_cut run env law
        (opens W prod raw wit st img obj model funs bootRet literals run env agrees coherent law))
    (fun W prod raw wit st img obj model funs bootRet literals run env agrees coherent law =>
      heapAheadX86_cut run env law
        (opens W prod raw wit st img obj model funs bootRet literals run env agrees coherent law))
    (fun W prod raw wit st img obj model funs bootRet literals run parts env agrees coherent law =>
      selHopX86_cut run parts.lowLinks env law
        (opens W prod raw wit st img obj model funs bootRet literals run env agrees coherent law))

end BeamcProofs.Top.CutSelHop
