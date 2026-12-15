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
    (noExit : ∀ w pid msgs e w', tbl.signals runtime w pid msgs e w' → e = none)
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
    (noExit : ∀ w pid msgs e w', tbl.signals runtime w pid msgs e w' → e = none)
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

/-- **The boot is related** (AArch64, as `x86FirstHopNative_boot`): a native state at function
`f`'s x-entry is related to a `MachEv` state at op 0 of `f` whose block starts after the x-entry
stub (its argument loads and `b`): the stub is quiet steps in front of that block's lane. -/
theorem a64FirstHopNative_boot
    {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedA64 prog)
    (F : A64OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym)
    (noExit : ∀ w pid msgs e w', tbl.signals runtime w pid msgs e w' → e = none)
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
    (noSite : costs ret = none)
    {native : EventState A64St W} {s0 : State W} {a : BitVec 64} {m0 : MState}
    {xW : Nat → BitVec 64}
    (entry : prog.funcAt a = some s0.func) (atEntry : native.cpu.pc = a.toNat)
    (pre : RegsRel m0 native.cpu) (r28 : m0.regs 28 = s0.proc.ctxAddr)
    (xw : ∀ i < prog.nparams s0.func,
      m0.mem.read64 (s0.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xW i)
    (block : ∀ y : A64St, y.pc = opAddrOf prog s0.func 0 →
      RegsRel (MachEv.xentryState Arch.a64 xW (prog.nparams s0.func) m0) y →
      A64Block code relocs costs mabi prog ret dep (fun _ _ => true) ⟨y, native.world⟩ s0 [])
    (ahead : A64Ahead mabi prog tbl runtime s0) :
    (a64FirstHopNative quiet pcOf D P F hthunk noExit growPlan leaSym land landOk
      noSite).related native s0 [] := by
  obtain ⟨cpu, world⟩ := native
  simp only at atEntry pre block
  obtain ⟨y, ypc, yrel, hlane⟩ := xentry_laneA64 (reds := reds) (abi := abi) quiet pcOf
    (x₁ := cpu) (by rw [atEntry]; exact F.funcEntry _ _ entry) pre r28 xw
  have blk := block y ypc yrel
  let cov := a64Cover (start := fun _ _ => true) (A64Ahead mabi prog tbl runtime)
    (fun ha e => GuardAhead.step ha e)
    (a64RunningPlan quiet pcOf D P F hthunk noExit growPlan leaSym) quiet land landOk pcOf noSite
    F.trapNoSite
  rcases hlane with rfl | ⟨k, u, qrun, qu, last⟩
  · exact ⟨⟨cpu, world⟩, ⟨blk, ahead⟩, fun g => cov.plan ⟨blk, ahead⟩ g⟩
  · refine ⟨⟨y, world⟩, ⟨blk, ahead⟩, fun g => ?_⟩
    obtain ⟨n, v, lane, exit⟩ := cov.plan ⟨blk, ahead⟩ g
    exact ⟨k + 1 + n, v, lane_append_quiet_gen qu last lane qrun, exit⟩

/-- **The boot state's block facts** (AArch64, `MachEv.Init` at op 0, frame down): the boot SP
is SP (above the stack guard, inside the stack), the constants loaded, SP 16-aligned. -/
theorem a64Init_top {mabi : Abi} {s0 : State W} {g : Nat} (init : Init Arch.a64 mabi prog g s0)
    (D : FrameDepth prog dep) : TopRetA64 mabi dep prog s0 ∧ TopFactsA64 dep prog s0 := by
  obtain ⟨hf, hpc, hfr, -, -, -, henv, -, -, -, -, hi, al, lim1, lim2, -⟩ := init
  have h0 : dep s0.func s0.m.pc = false := by rw [hf, hpc]; exact D.entry g
  have hi' : (s0.m.regs 31).toNat + 0 ≤ s0.stackTop.toNat := hi
  have al' : ((s0.m.regs 31).toNat + 0) % 16 = 0 := al
  have lim2' : (ctxWord mabi s0 .stackLimit).toNat ≤ (s0.m.regs 31).toNat := lim2
  have top : TopRetA64 mabi dep prog s0 :=
    ⟨s0.m.regs 31, (by omega), (by omega), (by rw [hfr]; trivial),
      (fun h => by rw [h0] at h; cases h), (by rw [h0, hfr]; rfl)⟩
  have ent : dep s0.func s0.m.pc = true → s0.entered = true := fun h => by rw [h0] at h; cases h
  have env : s0.m.env = prog.consts s0.func := by rw [henv, hf]
  exact ⟨top, env, ent, by omega⟩

/-- **Local progress** (AArch64, the conclusion's progress clause). -/
theorem a64FirstHopNative_live
    {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String}
    (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedA64 prog)
    (F : A64OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName)
    (hthunk : ThunkReturnA64 code relocs abi runtime reds costs mabi prog tbl sym)
    (noExit : ∀ w pid msgs e w', tbl.signals runtime w pid msgs e w' → e = none)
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
    (noSite : costs ret = none)
    {t : EventState A64St W} {m : State W} {owed : Trace}
    (related : (a64FirstHopNative quiet pcOf D P F hthunk noExit growPlan leaSym land landOk
      noSite).related t m owed)
    (guarded : Guard Arch.a64 mabi prog tbl m)
    (noFault : ∀ k tr m', RelSeg (MachEvStep Arch.a64 mabi prog tbl runtime) m k tr m' →
      m'.outcome ≠ .fault) :
    (∃ out v, A64Edge code relocs abi runtime reds costs t out v) ∨
      (∃ out final, EventFinal abi t out final) ∨ abi.failStopAt t.cpu := by
  rcases (a64Cover (start := fun _ _ => true) (A64Ahead mabi prog tbl runtime)
    (fun ha e => GuardAhead.step ha e)
    (a64RunningPlan quiet pcOf D P F hthunk noExit growPlan leaSym) quiet land landOk pcOf noSite
    F.trapNoSite).live related guarded with h | ⟨k, pre, m', path, stuck⟩
  · exact h
  · exact absurd stuck (noFault k pre m' path)

end BeamcProofs.Top
