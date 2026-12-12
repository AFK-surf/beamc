import BeamcProofs.Top.NativeDispatchA64
import BeamcProofs.Top.NativeOpFacts

/-!
# The first hop of any program on AArch64 (`a64FirstHopNative`)

As `x86FirstHopNative`: the running plans (`runningPlan_ofA64`: labels merged into the next op's
block, every other op by `a64Other`), the restart block facts (`a64Restart`), and the ranked
simulation of the blocks (`a64FirstHop`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg RankedSimulationRel)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {runtime : Runtime W} {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- A plan of the block after a silent `MachEv` edge is one of the block before it. -/
theorem plan_prefixA64 {t : EventState A64St W} {ms ms' : State W}
    (edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] ms')
    (next : ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms' u) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨n, u, lane, exit⟩ := next
  exact ⟨n, u, lane, BeamcProofs.Top.BlockExit.prefix (RelSeg.cons edge (.nil _)) rfl exit⟩

/-- **The running plans from the non-label ops' plans** (AArch64, `runningPlan_of`): a `Label`
emits nothing and is merged into the next op's block. -/
theorem runningPlan_ofA64 {inv : State W → Prop}
    (closed : ∀ {a tr b}, inv a → MachEvStep Arch.a64 mabi prog tbl runtime a tr b → inv b)
    (guardNext : ∀ {a tr b}, inv a → MachEvStep Arch.a64 mabi prog tbl runtime a tr b →
      Guard Arch.a64 mabi prog tbl b)
    (labelAddr : ∀ f pc l, prog.opAt f pc = some (.Label l) →
      opAddrOf prog f (pc + 1) = opAddrOf prog f pc)
    (labelDep : ∀ f pc l, prog.opAt f pc = some (.Label l) → dep f (pc + 1) = dep f pc)
    (labelStart : ∀ f pc l, prog.opAt f pc = some (.Label l) → start f pc = true →
      start f (pc + 1) = true)
    (other : ∀ {t : EventState A64St W} {ms : State W}, ms.outcome = .running →
      ms.proc.pendingExit = none → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → start ms.func ms.m.pc = true →
      t.world = ms.proc.world → inv ms → Guard Arch.a64 mabi prog tbl ms →
      (∀ l, prog.opAt ms.func ms.m.pc ≠ some (.Label l)) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u) :
    RunningPlanA64 code relocs abi runtime reds costs mabi prog tbl ret dep start inv := by
  intro t ms running pending rel top facts starts hw hinv guard
  suffices main : ∀ N (ms : State W), ((prog.funcs[ms.func]?).map List.length).getD 0 ≤ ms.m.pc + N →
      ms.outcome = .running → ms.proc.pendingExit = none →
      A64Rel mabi prog ms t.cpu → TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms →
      start ms.func ms.m.pc = true → t.world = ms.proc.world → inv ms →
      Guard Arch.a64 mabi prog tbl ms →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u from
    main _ ms (Nat.le_add_left _ _) running pending rel top facts starts hw hinv guard
  intro N
  induction N with
  | zero =>
    intro ms bound running pending rel top facts starts hw hinv guard
    refine other running pending rel top facts starts hw hinv guard fun l hl => ?_
    obtain ⟨ops, hf, -, lt⟩ := Prog.opAt_lt hl
    rw [hf] at bound
    simp only [Option.map_some, Option.getD_some] at bound
    omega
  | succ N ih =>
    intro ms bound running pending rel top facts starts hw hinv guard
    by_cases isLabel : ∃ l, prog.opAt ms.func ms.m.pc = some (.Label l)
    · obtain ⟨l, hl⟩ := isLabel
      obtain ⟨ops, hf, hop, -⟩ := Prog.opAt_lt hl
      have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] { ms with m := ms.m.adv } :=
        MachEvStep.localOp running hf (MachStep.label hop) (.of_mem rfl)
      have rel' : A64Rel mabi prog { ms with m := ms.m.adv } t.cpu :=
        rel.keep ⟨by rw [rel.match_.1]; exact (labelAddr _ _ _ hl).symm, rel.match_.2⟩
          (fun _ _ => rfl) rfl
      have top' : TopRetA64 mabi dep prog { ms with m := ms.m.adv } :=
        top.keepSp rfl (labelDep _ _ _ hl)
      have guard' : Guard Arch.a64 mabi prog tbl { ms with m := ms.m.adv } :=
        guardNext hinv edge
      exact plan_prefixA64 edge (ih { ms with m := ms.m.adv }
        (by simp only [MState.adv]; omega) running pending rel' top'
        (facts.keep rfl rfl (labelDep _ _ _ hl)) (labelStart _ _ _ hl starts)
        hw (closed hinv edge) guard')
    · exact other running pending rel top facts starts hw hinv guard fun l hl => isLabel ⟨l, hl⟩

/-- The first hop's invariant on AArch64: every `MachEv` path from the state ends guarded. -/
abbrev A64Ahead (mabi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) : State W → Prop :=
  GuardAhead (MachEvStep Arch.a64 mabi prog tbl runtime) (Guard Arch.a64 mabi prog tbl)

/-- **The block start after a restart** (AArch64, `RowSat`'s restart branch): op 0, no frames,
frame down, SP with `Init`'s stack inequalities (16-aligned, `raPush = 0`). -/
theorem a64Restart (D : FrameDepth prog dep) : ∀ (ms : State W) c tr s',
    RowSat Arch.a64 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
    (tbl.row c).resumes = .restart → TopRetA64 mabi dep prog s' ∧ (s'.m.regs 31).toNat % 16 = 0 := by
  intro ms c tr s' h hR
  have hres := h.1
  simp only [hR] at hres
  obtain ⟨hpc, hfr, -, -, -, -, hi, al, lim1, lim2⟩ := hres
  have h0 : dep s'.func s'.m.pc = false := by rw [hpc]; exact D.entry _
  have hi' : (s'.m.regs 31).toNat + 0 ≤ s'.stackTop.toNat := hi
  have al' : ((s'.m.regs 31).toNat + 0) % 16 = 0 := al
  have lim2' : (ctxWord mabi s' .stackLimit).toNat ≤ (s'.m.regs 31).toNat := lim2
  refine ⟨⟨s'.m.regs 31, (by omega), (by omega), (by rw [hfr]; trivial),
    (fun h => by rw [h0] at h; cases h), (by rw [h0, hfr]; rfl)⟩, by omega⟩

/-- **The running plans of any program** (AArch64). -/
theorem a64RunningPlan {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedA64 prog)
    (F : A64OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (growPlan : ∀ (t : EventState A64St W) (ms : State W) fr, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → Guard Arch.a64 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (leaSym : ∀ (t : EventState A64St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → Guard Arch.a64 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u) :
    RunningPlanA64 code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true)
      (A64Ahead mabi prog tbl runtime) :=
  runningPlan_ofA64 (fun ha e => GuardAhead.step ha e)
    (fun ha e => ha _ _ _ (RelSeg.cons e (.nil _)))
    (fun f pc l h => by
      obtain ⟨ops, fn, hop⟩ := opAt_split h
      exact (F.layout f ops fn).label pc l hop |>.2.2)
    (fun f pc l h => D.next f pc _ h (by unfold DepthKeeping; simp))
    (fun _ _ _ _ _ => rfl)
    (fun running pending rel top facts _ hw hinv guard nl =>
      a64Other quiet pcOf D P (fun _ _ => rfl) F hthunk noExit (a64Restart D) growPlan leaSym
        running pending hw rel top facts hinv guard nl)

/-- **The first hop of any program on AArch64**: the ranked simulation of the blocks. -/
noncomputable def a64FirstHopNative {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedA64 prog)
    (F : A64OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (growPlan : ∀ (t : EventState A64St W) (ms : State W) fr, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → Guard Arch.a64 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (leaSym : ∀ (t : EventState A64St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → A64Rel mabi prog ms t.cpu →
      TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → Guard Arch.a64 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingA64 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.a64 mabi prog tbl ms →
      OffInMemA64 prog ms ∧ LandingValA64 mabi prog ms)
    (noSite : costs ret = none) :
    RankedSimulationRel (A64Edge code relocs abi runtime reds costs) (EventFinal abi)
      (MachEvStep Arch.a64 mabi prog tbl runtime)
      (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Guard Arch.a64 mabi prog tbl) :=
  a64FirstHop (start := fun _ _ => true) (A64Ahead mabi prog tbl runtime)
    (fun ha e => GuardAhead.step ha e)
    (a64RunningPlan quiet pcOf D P F hthunk noExit growPlan leaSym) quiet land landOk pcOf
    noSite F.trapNoSite

end BeamcProofs.Top
