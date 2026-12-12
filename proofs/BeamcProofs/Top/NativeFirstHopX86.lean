import BeamcProofs.Top.NativeOpFacts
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

/-- **The running plans of any program** (`runningPlan_of` with the dispatch). -/
theorem x86RunningPlan {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (restart : ∀ (ms : State W) c tr s', RowSat Arch.x86 mabi prog runtime tbl.signals (tbl.row c) ms tr s' →
      (tbl.row c).resumes = .restart → TopRet mabi dep prog s' ∧ (s'.m.regs 4).toNat % 8 = 0)
    (growLane : ∀ (ms : State W) (x : X86St) fr, prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      IsaMachEvRelX86 mabi prog ms x → ∃ n u off, QuietN (x86LTSR code relocs) abi reds costs n x u ∧
        RelocAtX86 relocs off (sym .grow) ∧ u.pc = externPc off ∧ X86RtEnter prog [10] ms u)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u) :
    RunningPlan code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true)
      (X86Ahead mabi prog tbl runtime) :=
  runningPlan_of (fun ha e => GuardAhead.step ha e)
    (fun ha e => ha _ _ _ (RelSeg.cons e (.nil _)))
    (fun f pc l h => by
      obtain ⟨ops, fn, hop⟩ := opAt_split h
      exact (F.layout f ops fn).label pc l hop)
    (fun f pc l h => D.next f pc _ h (by unfold DepthKeeping; simp))
    (fun _ _ _ _ _ => rfl)
    (fun running pending rel top facts _ hw hinv guard nl =>
      x86Other quiet pcOf D P (fun _ _ => rfl) F hthunk noExit restart growLane leaSym running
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
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (growLane : ∀ (ms : State W) (x : X86St) fr, prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      IsaMachEvRelX86 mabi prog ms x → ∃ n u off, QuietN (x86LTSR code relocs) abi reds costs n x u ∧
        RelocAtX86 relocs off (sym .grow) ∧ u.pc = externPc off ∧ X86RtEnter prog [10] ms u)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms)
    (noSite : costs ret = none) :
    RankedSimulationRel (X86Edge code relocs abi runtime reds costs) (EventFinal abi)
      (MachEvStep Arch.x86 mabi prog tbl runtime) (EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (Guard Arch.x86 mabi prog tbl) :=
  x86FirstHop (start := fun _ _ => true) (X86Ahead mabi prog tbl runtime)
    (fun ha e => GuardAhead.step ha e)
    (x86RunningPlan quiet pcOf D P F hthunk noExit (x86Restart D) growLane leaSym) quiet land landOk pcOf
    noSite F.trapNoSite

/-- **The boot is related** (the conclusion's boot clause): a native state at function `f`'s
x-entry (`funcAt a = some f`, where the runtime starts an export) is related to a `MachEv` state
at op 0 of `f` whose block starts after the x-entry's `jmp rel32` (nothing owed, `GuardAhead`):
the jump is one quiet step in front of that block's lane. -/
theorem x86FirstHopNative_boot {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86 prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs abi runtime reds costs mabi prog tbl sym x86Scratch)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (growLane : ∀ (ms : State W) (x : X86St) fr, prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      IsaMachEvRelX86 mabi prog ms x → ∃ n u off, QuietN (x86LTSR code relocs) abi reds costs n x u ∧
        RelocAtX86 relocs off (sym .grow) ∧ u.pc = externPc off ∧ X86RtEnter prog [10] ms u)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms)
    (noSite : costs ret = none)
    {native : EventState X86St W} {s0 : State W} {a : BitVec 64}
    (entry : prog.funcAt a = some s0.func) (atEntry : native.cpu.pc = a.toNat)
    (block : X86Block code mabi prog ret dep (fun _ _ => true)
      ⟨{ native.cpu with pc := opAddrOf prog s0.func 0 }, native.world⟩ s0 [])
    (ahead : X86Ahead mabi prog tbl runtime s0) :
    (x86FirstHopNative quiet pcOf D P F hthunk noExit growLane leaSym land landOk
      noSite).related native s0 [] := by
  obtain ⟨de, hb, ht, zone⟩ := F.funcEntry _ _ entry
  have notNan : ∀ {s : X86St} {i : Inst}, i.pfx = 0 → ¬ X86NanSelf s i := by
    rintro s i hp ⟨d', r', heq, -⟩
    rw [heq] at hp; simp at hp
  obtain ⟨-, notExtern, noReloc⟩ := zone.2 a.toNat (Nat.le_refl _) (Nat.lt_succ_self _)
  have hb' : X86BytesAt code native.cpu.pc (jmp32Bytes de) := by rw [atEntry]; exact hb
  have step : (x86LTSR code relocs).step native.cpu none
      { native.cpu with pc := opAddrOf prog s0.func 0 } := by
    refine x86LTSR_step_of (s := native.cpu) (by rw [atEntry]; exact notExtern)
      (by rw [atEntry]; exact noReloc) (x86_step hb' (decode_jmp32 de) ?_)
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert (show x86Target native.cpu.pc 5 de = some (opAddrOf prog s0.func 0) by
      rw [atEntry]; exact ht) using 2
    exact le32val_le32 de
  have qp := quietPoint_of (relocs := relocs) (reds := reds) quiet pcOf zone
    (by rw [atEntry]) (by rw [atEntry]; omega) hb' (decode_jmp32 de) (notNan rfl)
  refine ⟨⟨{ native.cpu with pc := opAddrOf prog s0.func 0 }, native.world⟩, ⟨block, ahead⟩,
    fun g => ?_⟩
  obtain ⟨n, u, lane, exit⟩ := (x86Cover (start := fun _ _ => true) (X86Ahead mabi prog tbl runtime)
    (fun ha e => GuardAhead.step ha e)
    (x86RunningPlan quiet pcOf D P F hthunk noExit (x86Restart D) growLane leaSym) quiet land landOk pcOf
    noSite F.trapNoSite).plan ⟨block, ahead⟩ g
  exact ⟨n + 1, u, Lane.quietCons qp step lane, exit⟩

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
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (growLane : ∀ (ms : State W) (x : X86St) fr, prog.opAt ms.func ms.m.pc = some (.GrowStack fr) →
      IsaMachEvRelX86 mabi prog ms x → ∃ n u off, QuietN (x86LTSR code relocs) abi reds costs n x u ∧
        RelocAtX86 relocs off (sym .grow) ∧ u.pc = externPc off ∧ X86RtEnter prog [10] ms u)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.x86 mabi prog tbl ms →
      OffInMemX86 prog ms ∧ LandingValX86 mabi prog ms)
    (noSite : costs ret = none)
    {t : EventState X86St W} {m : State W} {owed : Trace}
    (related : (x86FirstHopNative quiet pcOf D P F hthunk noExit growLane leaSym land landOk
      noSite).related t m owed)
    (guarded : Guard Arch.x86 mabi prog tbl m)
    (noFault : ∀ k tr m', RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) m k tr m' →
      m'.outcome ≠ .fault) :
    (∃ out v, X86Edge code relocs abi runtime reds costs t out v) ∨
      (∃ out final, EventFinal abi t out final) ∨ abi.failStopAt t.cpu := by
  rcases (x86Cover (start := fun _ _ => true) (X86Ahead mabi prog tbl runtime)
      (fun ha e => GuardAhead.step ha e)
      (x86RunningPlan quiet pcOf D P F hthunk noExit (x86Restart D) growLane leaSym) quiet land landOk pcOf
      noSite F.trapNoSite).live related guarded with h | ⟨k, pre, m', path, stuck⟩
  · exact h
  · exact absurd stuck (noFault k pre m' path)

end BeamcProofs.Top
