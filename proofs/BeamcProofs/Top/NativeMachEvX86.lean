import BeamcProofs.Top.NativeMachEv
import BeamcProofs.Top.NativeBootX86
import BeamcProofs.Top.NativePrefixX86
import BeamcProofs.Sim.MachToIsa.X86RelatedStarts

/-!
# `Stmt.nativeMachEv` on x86-64 from the engine's inputs (owner K2)

`nativeMachEvConcl_x86_of` assembles the x86-64 conclusion `NativeMachEvConclAt` of one run, under the
first hop's own guard `GuardHopLC` (the headline and a CUT run both take it from here), from an
instance `i` of the run and the inputs of the first-hop engine (`Top/NativeFirstHopX86.lean`), the
boot clause from G1 (`Top/NativeBootX86.lean`):

* the engine's premises on `i.prog` (`X86OpFacts` from ENC-IN-X86 and E4, THUNK-RETURN, the
  frame and pinned-register facts, `ReturnLandingX86`, `CodeQuietX86`, ...);
* `exports`: an export of the object enters the x-entry of the selected function
  `machFuncOfExport` names, with the export's arity as its parameter count (E3-In / `InstanceOf`);
* `ahead`: every `MachBoot` state is guarded on every path (compose (A), V2's `machSim` through
  `guardAhead_of_machSim`).

The boot clause is one case of `StartX86`, a start at any function: the conclusion also has every such start, for a
process that starts at a local fun (`BOOT-CLOSURE`).

What is left for `Stmt.nativeMachEv` is to discharge these from the fixed premises: the instance
(`opAddr := encAddr`) and the named inputs, each with its owner in #1354's table.
-/

namespace BeamcProofs.Top.General

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- **`MachBootAt` at the x86-64 boot state**: the machine state a process starts in at function `g`. -/
theorem x86BootState_machBootAt {World : Type} {literals : ConstArea} {iprog : Prog}
    {ithunk : Nat → Option ThunkKind} {iunpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {iexport : Nat → Nat → Nat → Option (BitVec 64)}
    {process : Process World} {args : List FullVal} {x : X86St}
    {proc : Proc World} {lo top : BitVec 64} {g : Nat}
    (core : BootEnteredCore Arch.x86 Sim.F0.AbiWitness.abiReal literals (x.r Arch.x86.ctxReg)
      (x.r Arch.x86.heapReg) (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + Sim.F0.AbiWitness.abiReal.stackGuard + 16 ≤
      (ctxWord Sim.F0.AbiWitness.abiReal (bootView (x.r Arch.x86.heapReg) x.mem proc lo top)
        .stackLimit).toNat)
    (landing : iprog.entryRet = x.mem.read64 (x.r Arch.x86.spReg))
    (lits : iprog.literals = literals)
    (hpar : iprog.nparams g = args.length) (hfit : args.length ≤ 256)
    (hpid : proc.pid = process.pid) (hmbox : proc.mbox = MailboxW.ofWords process.mailbox proc.mbox.words) :
    MachBootAt ⟨Arch.x86, Sim.F0.AbiWitness.abiReal, iprog, ithunk, iunpack, iexport⟩ g args process
      (x86BootState Sim.F0.AbiWitness.abiReal iprog g x proc lo top) where
  init := x86BootState_init core limit16 landing lits (by rw [hpar]; exact hfit)
  argsRepr := x86BootState_argWord core limit16 landing lits hpar.symm (by rw [hpar]; exact hfit)
  world := core.world
  mailbox := x86BootState_mailbox core limit16 landing lits (by rw [hpar]; exact hfit)
  pid := hpid
  mbox := hmbox
  heapAlign := by
    show ((x86BootState Sim.F0.AbiWitness.abiReal iprog g x proc lo top).m.regs Arch.x86.heapReg).toNat % 8 = 0
    rw [x86BootState_reg Sim.F0.AbiWitness.abiReal iprog g x proc lo top (by decide) (by decide) (by decide)]
    exact core.hpAlign

/-- **A native start at function `g`** of instance `i`: a G1 state (`BootEnteredX86`) at `g`'s x-entry that returns to
the boot trampoline, with as many arguments as `g` has parameters, and what every machine state of that start owes the
engine along its runs. A booted export is one (`nativeMachEvConcl_x86_of`), a process started at a local fun another. -/
structure StartX86 {World : Type} (i : MachEvInst) (runtime : Runtime World) (literals : ConstArea)
    (bootRet : BitVec 64) (g : Nat) (args : List FullVal) (process : Process World)
    (native : EventState X86St World) : Prop where
  entered : BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process native.cpu
  ret : x86BootRet native.cpu = bootRet
  world : native.world = process.world
  /-- The state is at the x-entry of `g`. -/
  at' : ∃ e, native.cpu.pc = e ∧ i.prog.funcAt (BitVec.ofNat 64 e) = some g ∧ (BitVec.ofNat 64 e).toNat = e
  nparams : i.prog.nparams g = args.length
  fits : args.length ≤ 256
  ahead : ∀ s0, MachBootAt i g args process s0 → X86Ahead i.abi i.prog (i.tbl World) runtime s0
  heapAhead : ∀ s0, MachBootAt i g args process s0 → X86HeapAhead i.abi i.prog (i.tbl World) runtime s0

/-- **The x86-64 conclusion from the engine's inputs**, on the machine over `code` / `relocs` (the
validated image's text), with the pad transfer's invariant (`PrefixX86.Good`) at the length of
`qtext`, the text `CodeQuiet` is stated over (the object's): every related state stands at an
instruction of `code`, an external branch, a reduction site whose two instructions are in `code`,
or past `qtext` (`x86_related_starts`). -/
theorem nativeMachEvConcl_x86_of {World : Type} {obj : Image} {code : List Std.U8} {relocs : List Reloc}
    {model : NativeModel (X86StOf code relocs) World} {st : Stages} {img : Image}
    {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea} {i : MachEvInst}
    {dep : Nat → Nat → Bool} {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (inst : InstanceOf .LinuxX86_64 st img i) (landingRet : i.prog.entryRet = bootRet)
    (lits : i.prog.literals = literals)
    (progOf : ProgOfImage Arch.x86 obj literals bootRet i.prog (i.tbl World))
    (litSees : LitSees st i.prog)
    (boots : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length)
    -- the engine's inputs on the instance
    {qtext : List Std.U8} (hq : CodeQuietX86 qtext model.abi) (hcode : code.length ≤ qtext.length)
    (D : FrameDepth i.prog dep) (P : PinnedSafe pinnedX86Cut i.prog)
    (F : X86OpFacts code relocs obj.redsSites i.abi i.prog bootRet.toNat mask
      (i.tbl World).thunkOf sym envOk symName xsym)
    (hthunk : ThunkReturnX86 code relocs dataAddr model.abi model.runtime (x86RedsBackend code)
      obj.redsSites i.abi i.prog (i.tbl World) sym x86Scratch (objRows Arch.x86 obj))
    (leaSym : ∀ (t : EventState X86St World) (ms : MachEv.State World) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 i.abi i.prog ms t.cpu →
      TopRet i.abi dep i.prog ms → TopFacts dep i.prog ms → Guard Arch.x86 i.abi i.prog (i.tbl World) ms →
      HeapRegOk i.abi i.prog ms → i.prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs dataAddr model.abi model.runtime (x86RedsBackend code)
          obj.redsSites) (EventFinal model.abi) n t u ∧
        X86Exit code relocs dataAddr model.abi model.runtime (x86RedsBackend code) obj.redsSites
          i.abi i.prog (i.tbl World) bootRet.toNat dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code model.abi i.abi i.prog bootRet.toNat)
    (noSite : obj.redsSites bootRet.toNat = none)
    -- the exports and the boot
    (exports : ∀ m f a e, obj.entries m f a = some e → ∃ g,
      machFuncOfExport st.mach m f a = some g ∧ i.prog.funcAt (BitVec.ofNat 64 e) = some g ∧
      (BitVec.ofNat 64 e).toNat = e ∧ i.prog.nparams g = a ∧ a ≤ 256)
    (limit16 : ∀ {x : X86St} {args process proc} {lo top : BitVec 64},
      BootEnteredCore Arch.x86 Sim.F0.AbiWitness.abiReal literals (x.r Arch.x86.ctxReg)
        (x.r Arch.x86.heapReg) (x.r Arch.x86.spReg) x.mem args process proc lo top →
      lo.toNat + Sim.F0.AbiWitness.abiReal.stackGuard + 16 ≤
        (ctxWord Sim.F0.AbiWitness.abiReal (bootView (W := World) (x.r Arch.x86.heapReg) x.mem proc
          lo top) .stackLimit).toNat)
    (ahead : ∀ call process s0 (lowered : FullSsa.Program) point,
      (∃ native, model.boot obj call process native) →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot i st call process s0 →
      X86Ahead i.abi i.prog (i.tbl World) model.runtime s0)
    (heapAhead : ∀ call process s0 (lowered : FullSsa.Program) point,
      (∃ native, model.boot obj call process native) →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot i st call process s0 →
      X86HeapAhead i.abi i.prog (i.tbl World) model.runtime s0) :
    PrefixX86.NativeMachEvConclX86In code relocs dataAddr qtext.length model .LinuxX86_64
      st img obj bootRet literals i
      (fun i => GuardHopLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj))
      (StartX86 i model.runtime literals bootRet) := by
  have quiet : CodeQuietX86 code model.abi := fun s hs => hq s (Nat.lt_of_lt_of_le hs hcode)
  have harch : i.arch = Arch.x86 := inst.arch
  have habi : i.abi = Sim.F0.AbiWitness.abiReal := inst.abi
  obtain ⟨iarch, iabi, iprog, ithunk, iunpack, iexport⟩ := i
  simp only at harch habi
  subst harch habi
  let outer := x86FirstHopNative (code := code) (relocs := relocs) (abi := model.abi)
    (runtime := model.runtime) (reds := x86RedsBackend code) (costs := obj.redsSites)
    (ret := bootRet.toNat) quiet (fun _ => rfl) rfl D P F hthunk leaSym land noSite
  -- every start
  have starts : ∀ g args process native,
      StartX86 ⟨Arch.x86, Sim.F0.AbiWitness.abiReal, iprog, ithunk, iunpack, iexport⟩ model.runtime literals bootRet g
        args process native →
      ∃ s0, outer.related native s0 [] ∧
        MachBootAt ⟨Arch.x86, Sim.F0.AbiWitness.abiReal, iprog, ithunk, iunpack, iexport⟩ g args process s0 := by
    intro g args process native start
    obtain ⟨g1, hret, world, ⟨e, hpc, hfa, hnat⟩, hpar, hfit, hahead, hheap⟩ := start
    obtain ⟨proc, lo, top, hpid, hmbox, core⟩ := g1.asProcess
    have hland : iprog.entryRet = native.cpu.mem.read64 (native.cpu.r Arch.x86.spReg) := by
      rw [landingRet, ← hret]; rfl
    have mb := x86BootState_machBootAt (ithunk := ithunk) (iunpack := iunpack) (iexport := iexport) core (limit16 core)
      hland lits hpar hfit hpid hmbox
    exact ⟨x86BootState Sim.F0.AbiWitness.abiReal iprog g native.cpu proc lo top,
      x86FirstHopNative_bootEntered quiet (fun _ => rfl) rfl D P F hthunk leaSym land
        noSite rfl core (limit16 core) hland lits hfa (by rw [hpc, hnat]) (by rw [hpar]; exact hfit)
        world (hahead _ mb) (hheap _ mb), mb⟩
  refine ⟨inst, landingRet, lits, progOf, litSees, outer, ?_, starts, ?_, ?_, ?_⟩
  · -- boot: a start at the function the export names
    intro call process native booted lowered point hlow hentry hsafe
    have isBooted : ∃ native, model.boot obj call process native := ⟨native, booted⟩
    obtain ⟨entry, found, g1⟩ := boots.boot_isa booted
    have hret := boots.boot_ret booted
    obtain ⟨⟨b, beq⟩, _⟩ := boots
    rw [beq] at booted
    obtain ⟨entry', found', entered, world⟩ := booted
    have hpc : native.cpu.pc = entry' := b.entered_pc entered
    rw [found] at found'; cases found'
    obtain ⟨g, hmf, hfa, hnat, hpar, hfit⟩ := exports _ _ _ _ found
    obtain ⟨s0, related, mb⟩ := starts g call.args process native
      ⟨g1, hret, world, ⟨entry, hpc, hfa, hnat⟩, hpar, hfit,
        fun s0 mb => ahead call process s0 lowered point isBooted hlow hentry hsafe (mb.machBoot hmf),
        fun s0 mb => heapAhead call process s0 lowered point isBooted hlow hentry hsafe (mb.machBoot hmf)⟩
    exact ⟨s0, related, mb.machBoot hmf⟩
  · -- local progress
    intro t m owed rel guarded noFault _
    rcases x86FirstHopNative_live quiet (fun _ => rfl) rfl D P F hthunk leaSym land noSite
      rel guarded noFault with ⟨out, v, e⟩ | h | h
    · exact Or.inl ⟨out, v, e⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · -- the pad transfer's invariant
    intro t m owed rel guarded
    exact PrefixX86.good_of_related_starts hcode
      (x86_related_starts (x86Cover (start := fun _ _ => true) (X86Inv _ iprog _ model.runtime)
        (fun ha e => X86Inv.step ha e)
        (x86RunningPlan quiet (fun _ => rfl) rfl D P F hthunk (x86Restart D) leaSym)
        quiet land (fun c => ⟨c.2.2.1.1.1, c.2.2.1.2.1.1⟩) (fun _ => rfl) noSite F.trapNoSite) (fun _ => rfl) hq
        rel guarded)
  · -- the worlds agree
    intro t m owed rel
    exact x86FirstHopNative_world quiet (fun _ => rfl) rfl D P F hthunk leaSym land noSite rel
end BeamcProofs.Top.General
