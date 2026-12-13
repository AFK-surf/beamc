import BeamcProofs.Top.NativeOpFacts
import BeamcProofs.Sim.MachEvFrameChain
import BeamcProofs.Refine.Compose

/-!
# The first hop of any program on x86-64 (`nativeMachEv`)

`x86FirstHop` with the running plans of `runningPlan_of` and the dispatch `x86Other`: every op
starts a block (`start` is everywhere true: the narrow build's steps are one op each), labels are
merged into the next op's block, and the invariant is `GuardAhead`: every `MachEv` path from the
state ends at guarded states (`guardAhead_of_machSim`, from the second hop).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

/-- The first hop's invariant: every `MachEv` path from the state ends guarded. -/
abbrev X86Ahead (mabi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) : State W → Prop :=
  GuardAhead (MachEvStep Arch.x86 mabi prog tbl runtime) (Guard Arch.x86 mabi prog tbl)

/-- **Reachable from a boot state** of `prog`: some `Init` state reaches it by `MachEvStep`. The
landing reads its facts off this (`landOk`: the off-heap words and binaries in memory, V2's
`reach_mem`; the returned value representable, G4-try), not off `Guard`. -/
def ReachX86 (mabi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) (ms : State W) :
    Prop :=
  ∃ f s0 n tr, Init Arch.x86 mabi prog f s0 ∧
    RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) s0 n tr ms

theorem ReachX86.step {ms ms' : State W} {tr : Trace} (h : ReachX86 mabi prog tbl runtime ms)
    (e : MachEvStep Arch.x86 mabi prog tbl runtime ms tr ms') : ReachX86 mabi prog tbl runtime ms' := by
  obtain ⟨f, s0, n, tr0, init, seg⟩ := h
  exact ⟨f, s0, _, _, init, seg.append (.cons e (.nil _))⟩

theorem ReachX86.init {f : Nat} {s0 : State W} (init : Init Arch.x86 mabi prog f s0) :
    ReachX86 mabi prog tbl runtime s0 :=
  ⟨f, s0, 0, [], init, .nil _⟩

/-- The first hop's block invariant: every path ends guarded (`X86Ahead`) and the state is
reachable from a boot state (`ReachX86`). -/
abbrev X86Inv (mabi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) (ms : State W) :
    Prop :=
  X86Ahead mabi prog tbl runtime ms ∧ ReachX86 mabi prog tbl runtime ms

theorem X86Inv.step {ms ms' : State W} {tr : Trace} (h : X86Inv mabi prog tbl runtime ms)
    (e : MachEvStep Arch.x86 mabi prog tbl runtime ms tr ms') : X86Inv mabi prog tbl runtime ms' :=
  ⟨GuardAhead.step h.1 e, h.2.step e⟩

/-- **The running plans of any program** (`runningPlan_of` with the dispatch). -/
theorem x86RunningPlan {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (chain : ∀ ms, ReachX86 mabi prog tbl runtime ms → ∀ c, tbl.calleeAt prog ms.func ms.m.pc = some c →
      ∃ entrySp, FrameChain Arch.x86 prog entrySp ms ∧ CurLink Arch.x86 prog entrySp ms)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u) :
    RunningPlan code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true)
      (X86Inv mabi prog tbl runtime) :=
  runningPlan_of (fun ha e => X86Inv.step ha e)
    (fun ha e => ha.1 _ _ _ (RelSeg.cons e (.nil _)))
    (fun f pc l h => by
      obtain ⟨ops, fn, hop⟩ := opAt_split h
      exact (F.layout f ops fn).label pc l hop)
    (fun f pc l h => D.next f pc _ h (by unfold DepthKeeping; simp))
    (fun _ _ _ _ _ => rfl)
    (fun running pending rel top facts _ hw hinv guard nl =>
      x86Other quiet pcOf D P (fun _ _ => rfl) F hthunk (fun ms h c hc => chain ms h.2 c hc) noExit
        restart leaSym running
        pending hw rel top facts hinv guard nl)

/-- **The block start after a restart** (`RowSat`'s restart branch, `R-RT-RESTART-SP`): op 0, no
frames, frame down, SP with `Init`'s stack inequalities. -/
theorem x86Restart (D : FrameDepth prog dep) : ∀ (ms : State W) c tr s',
    RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
    (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0 := by
  intro ms c tr s' h hR
  have hres := h.1
  simp only [hR] at hres
  obtain ⟨hpc, hfr, -, -, -, -, hi, al, lim1, lim2⟩ := hres
  have h0 : dep s'.func s'.m.pc = false := by rw [hpc]; exact D.entry _
  have hi' : (s'.m.regs 4).toNat + 8 ≤ s'.stackTop.toNat := hi
  have al' : ((s'.m.regs 4).toNat + 8) % 16 = 0 := al
  have lim2' : (ctxWord mabi s' .stackLimit).toNat ≤ (s'.m.regs 4).toNat := lim2
  have top : TopRet mabi dep prog s' :=
    TopRet.mk0 hfr (s'.m.regs 4) (by omega) hi' (fun h => by rw [h0] at h; cases h)
      (by rw [h0]; rfl)
  exact ⟨top, by omega⟩

/-- **The first hop of any program on x86-64**: the ranked simulation of the blocks, from ENC-IN's
op facts (`X86OpFacts`, `x86OpFacts_of_encIn`), the linear check's `FrameDepth` / `PinnedSafe`,
THUNK-RETURN, and the named lanes (E4 grow call, ISA-DATA-RELOC `LeaSym`). -/
noncomputable def x86FirstHopNative {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (chain : ∀ ms, ReachX86 mabi prog tbl runtime ms → ∀ c, tbl.calleeAt prog ms.func ms.m.pc = some c →
      ∃ entrySp, FrameChain Arch.x86 prog entrySp ms ∧ CurLink Arch.x86 prog entrySp ms)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, ReachX86 mabi prog tbl runtime ms →
      OffInMemX86 prog ms ∧ MachEv.BinsInMem ms)
    (noSite : costs ret = none) :
    RankedSimulationRel (X86Edge code relocs abi runtime reds costs) (EventFinal abi)
      (MachEvStep Arch.x86 mabi prog tbl runtime) (EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (GuardL Arch.x86 mabi prog tbl) :=
  x86FirstHop (start := fun _ _ => true) (X86Inv mabi prog tbl runtime)
    (fun ha e => X86Inv.step ha e)
    (x86RunningPlan quiet pcOf D P F hthunk chain noExit (x86Restart D) leaSym)
    quiet land (fun hi => landOk hi.2) pcOf noSite F.trapNoSite

/-- A quiet run, then one more quiet step, in front of a lane. -/
theorem lane_append_quiet {n : Nat} {u y : X86St} {v : EventState X86St W} {w : W}
    (qu : QuietPoint (x86LTSR code relocs) abi reds costs u)
    (last : (x86LTSR code relocs).step u none y)
    (lane : Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n ⟨y, w⟩ v) :
    ∀ {k : Nat} {x : X86St}, QuietN (x86LTSR code relocs) abi reds costs k x u →
      Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) (k + 1 + n) ⟨x, w⟩ v
  | _, _, .zero _ => by
    have := Lane.quietCons (runtime := runtime) qu last lane
    rwa [show 0 + 1 + n = n + 1 by omega]
  | _, _, .succ (n := k') here st rest => by
    have := Lane.quietCons (runtime := runtime) here st (lane_append_quiet qu last lane rest)
    rwa [show k' + 1 + 1 + n = k' + 1 + n + 1 by omega]

/-- **The boot is related** (the conclusion's boot clause): a native state at function `f`'s
x-entry (`funcAt a = some f`, where the runtime starts an export) is related to a `MachEv` state
at op 0 of `f` whose block starts after the x-entry stub (its argument loads and `jmp rel32`;
nothing owed, `GuardAhead`): the stub is quiet steps in front of that block's lane. -/
theorem x86FirstHopNative_boot {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (chain : ∀ ms, ReachX86 mabi prog tbl runtime ms → ∀ c, tbl.calleeAt prog ms.func ms.m.pc = some c →
      ∃ entrySp, FrameChain Arch.x86 prog entrySp ms ∧ CurLink Arch.x86 prog entrySp ms)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, ReachX86 mabi prog tbl runtime ms →
      OffInMemX86 prog ms ∧ MachEv.BinsInMem ms)
    (noSite : costs ret = none)
    {native : EventState X86St W} {s0 : State W} {a : BitVec 64} {m0 : MState}
    {xW : Nat → BitVec 64}
    (entry : prog.funcAt a = some s0.func) (atEntry : native.cpu.pc = a.toNat)
    (pre : RegsRelX86 m0 native.cpu) (r15 : m0.regs 15 = s0.proc.ctxAddr)
    (xw : ∀ i < prog.nparams s0.func,
      m0.mem.read64 (s0.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xW i)
    (block : ∀ y : X86St, y.pc = opAddrOf prog s0.func 0 →
      RegsRelX86 (MachEv.xentryState Arch.x86 xW (prog.nparams s0.func) m0) y →
      X86Block code relocs costs mabi prog ret dep (fun _ _ => true) ⟨y, native.world⟩ s0 [])
    (ahead : X86Ahead mabi prog tbl runtime s0) (reach : ReachX86 mabi prog tbl runtime s0) :
    (x86FirstHopNative quiet pcOf D P F hthunk chain noExit leaSym land landOk
      noSite).related native s0 [] := by
  obtain ⟨cpu, world⟩ := native
  simp only at atEntry pre block
  obtain ⟨y, ypc, yrel, hlane⟩ := xentry_lane (reds := reds) (abi := abi) quiet pcOf
    (x₁ := cpu) (by rw [atEntry]; exact F.funcEntry _ _ entry) pre r15 xw
  have blk := block y ypc yrel
  let cov := x86Cover (start := fun _ _ => true) (X86Inv mabi prog tbl runtime)
    (fun ha e => X86Inv.step ha e)
    (x86RunningPlan quiet pcOf D P F hthunk chain noExit (x86Restart D) leaSym)
    quiet land (fun hi => landOk hi.2) pcOf noSite F.trapNoSite
  rcases hlane with rfl | ⟨k, u, qrun, qu, last⟩
  · exact ⟨⟨cpu, world⟩, ⟨blk, ahead, reach⟩, fun g => cov.plan ⟨blk, ahead, reach⟩ g⟩
  · refine ⟨⟨y, world⟩, ⟨blk, ahead, reach⟩, fun g => ?_⟩
    obtain ⟨n, v, lane, exit⟩ := cov.plan ⟨blk, ahead, reach⟩ g
    exact ⟨k + 1 + n, v, lane_append_quiet qu last lane qrun, exit⟩

/-- **The boot state's block facts** (`MachEv.Init` at op 0, frame down): the boot SP is SP
(above the stack guard: `stackLo + stackGuard ≤ stackLimit ≤ SP`; the return address below the
top), the constants loaded, SP word aligned (`SP + 8` is 16-aligned). -/
theorem x86Init_top {mabi : Abi} {s0 : State W} {g : Nat} (init : Init Arch.x86 mabi prog g s0)
    (D : FrameDepth prog dep) : TopRet mabi dep prog s0 ∧ TopFacts dep prog s0 := by
  obtain ⟨hf, hpc, hfr, -, -, -, henv, -, -, -, -, hi, al, lim1, lim2, -⟩ := init
  have h0 : dep s0.func s0.m.pc = false := by rw [hf, hpc]; exact D.entry g
  have hi' : (s0.m.regs 4).toNat + 8 ≤ s0.stackTop.toNat := hi
  have al' : ((s0.m.regs 4).toNat + 8) % 16 = 0 := al
  have lim2' : (ctxWord mabi s0 .stackLimit).toNat ≤ (s0.m.regs 4).toNat := lim2
  have top : TopRet mabi dep prog s0 :=
    TopRet.mk0 hfr (s0.m.regs 4) (by omega) hi' (fun h => by rw [h0] at h; cases h)
      (by rw [h0]; rfl)
  have ent : dep s0.func s0.m.pc = true → s0.entered = true := fun h => by rw [h0] at h; cases h
  have env : s0.m.env = prog.consts s0.func := by rw [henv, hf]
  exact ⟨top, env, ent, by omega⟩

/-- **Local progress** (the conclusion's progress clause): a native state related to a guarded
`MachEv` state from which no path reaches a fault steps, ends, or is at a fail-stop. -/
theorem x86FirstHopNative_live {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (chain : ∀ ms, ReachX86 mabi prog tbl runtime ms → ∀ c, tbl.calleeAt prog ms.func ms.m.pc = some c →
      ∃ entrySp, FrameChain Arch.x86 prog entrySp ms ∧ CurLink Arch.x86 prog entrySp ms)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, ReachX86 mabi prog tbl runtime ms →
      OffInMemX86 prog ms ∧ MachEv.BinsInMem ms)
    (noSite : costs ret = none)
    {t : EventState X86St W} {m : State W} {owed : Trace}
    (related : (x86FirstHopNative quiet pcOf D P F hthunk chain noExit leaSym land landOk
      noSite).related t m owed)
    (guarded : GuardL Arch.x86 mabi prog tbl m)
    (noFault : ∀ k tr m', RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) m k tr m' →
      m'.outcome ≠ .fault) :
    (∃ out v, X86Edge code relocs abi runtime reds costs t out v) ∨
      (∃ out final, EventFinal abi t out final) ∨ abi.failStopAt t.cpu := by
  rcases (x86Cover (start := fun _ _ => true) (X86Inv mabi prog tbl runtime)
      (fun ha e => X86Inv.step ha e)
      (x86RunningPlan quiet pcOf D P F hthunk chain noExit (x86Restart D) leaSym)
      quiet land (fun hi => landOk hi.2) pcOf noSite F.trapNoSite).live related guarded with h | ⟨k, pre, m', path, stuck⟩
  · exact h
  · exact absurd stuck (noFault k pre m' path)

end BeamcProofs.Top
