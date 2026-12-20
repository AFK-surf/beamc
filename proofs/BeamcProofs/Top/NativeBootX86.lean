import BeamcProofs.Top.NativeFirstHopX86
import BeamcProofs.Sim.MachToIsa.BootEntered

/-!
# The x86-64 boot of `nativeMachEv` (owner K2)

G1 (`BootEnteredX86`, META-LOAD) is what `beamrt_call_xentry` hands the x-entry. This file reads
the `MachEv` boot state off it:

* `x86PreMState x env`: the machine state at the x-entry, the native registers and memory with no
  flags; `RegsRelX86 (x86PreMState x env) x` (`x86PreMState_rel`).
* `x86BootState`: the state at op 0, the x-entry's post-state (`xentryState`: the parameters
  loaded from `ctx.x_regs`) with G1's ghost process and stack bounds.
* `x86BootState_init`: that state is `Init` of the entered function, given the program's landing
  (`entryRet` is the word at `[rsp]`), its constants and its constant area.
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered

variable {W : Type}

/-- The machine state at the x-entry: the native registers and memory, no flags. -/
def x86PreMState (x : X86St) (env : MachConsts) : MState :=
  { pc := 0, regs := x.r, flags := none, mem := x.mem, mulOverflow := none, xflags := none,
    env := env }

theorem x86PreMState_rel (x : X86St) (env : MachConsts) : RegsRelX86 (x86PreMState x env) x :=
  { tracked := fun _ _ => rfl
    cmp := fun _ _ h => by simp [x86PreMState] at h
    mem := rfl
    overflow := fun _ h => by simp [x86PreMState] at h
    xflags := fun _ h => by simp [x86PreMState] at h }

/-- The x registers the x-entry loads: `ctx.x_regs[i]` in the native memory. -/
def x86BootXW (abi : Abi) (x : X86St) (i : Nat) : BitVec 64 :=
  x.mem.read64 (x.r Arch.x86.ctxReg + BitVec.ofNat 64 (abi.ctxOff (.xReg i)))

/-- The `MachEv` state at op 0 of `g` after the x-entry, with G1's ghost process and bounds. -/
def x86BootState (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : State W where
  m := xentryState Arch.x86 (x86BootXW abi x) (prog.nparams g) (x86PreMState x (prog.consts g))
  func := g
  frames := []
  outcome := .running
  stackTop := stackTop
  stackLo := stackLo
  entered := false
  proc := proc

/-- The x-entry writes only argument registers; `rsp`, `r13`, `r15` are not among them. -/
theorem x86BootState_reg (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (lo top : BitVec 64) {r : Nat} (hr : r ∉ Arch.x86.cArgs) :
    (x86BootState abi prog g x proc lo top).m.regs r = x.r r := by
  simp only [x86BootState, xentryState, x86PreMState]
  rw [if_neg (fun h => hr (List.mem_of_mem_take h))]

/-- The boot state reads the `ctx` words of G1's view. -/
theorem x86BootState_ctxWord (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (lo top : BitVec 64) (f : CtxField) :
    ctxWord abi (x86BootState abi prog g x proc lo top) f =
      ctxWord abi (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) f := rfl

/-- **The boot state's off-heap binaries** are G1's (`binsMem` / `binsSep`): the boot state keeps
G1's memory, `proc` and stack bounds, and reads the `ctx` words of its view. -/
theorem x86BootState_bins {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem} {x : X86St}
    {args : List FullVal} {process : Process W} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top) :
    BinsInMem (x86BootState abi prog g x proc lo top) ∧
      BinsSeparated abi (x86BootState abi prog g x proc lo top) :=
  ⟨core.binsMem, core.binsSep⟩

/-- **The boot state is `Init`.** -/
theorem x86BootState_init {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem}
    {args : List FullVal} {process : Process W} {x : X86St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + abi.stackGuard + 16 ≤
      (ctxWord abi (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) .stackLimit).toNat)
    (landing : prog.entryRet = x.mem.read64 (x.r Arch.x86.spReg))
    (lits : prog.literals = literals)
    (bins : BinsInMem (x86BootState abi prog g x proc lo top) ∧
      BinsSeparated abi (x86BootState abi prog g x proc lo top)) :
    Init Arch.x86 abi prog g (x86BootState abi prog g x proc lo top) := by
  have sp : (x86BootState abi prog g x proc lo top).m.regs Arch.x86.spReg = x.r Arch.x86.spReg :=
    x86BootState_reg abi prog g x proc lo top (by decide)
  have ctx : (x86BootState abi prog g x proc lo top).m.regs Arch.x86.ctxReg =
      x.r Arch.x86.ctxReg := x86BootState_reg abi prog g x proc lo top (by decide)
  have heap : (x86BootState abi prog g x proc lo top).m.regs Arch.x86.heapReg =
      x.r Arch.x86.heapReg := x86BootState_reg abi prog g x proc lo top (by decide)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, core.noExit, core.lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (x86BootState abi prog g x proc lo top).m.mem.read64
      ((x86BootState abi prog g x proc lo top).m.regs Arch.x86.spReg) = _
    rw [sp, landing]; rfl
  · rw [ctx]; exact core.ctx
  · rw [sp]; exact core.spLo
  · rw [sp]; exact core.spHi
  · rw [sp]; exact core.align
  · rw [x86BootState_ctxWord]; exact limit16
  · rw [x86BootState_ctxWord, sp]; exact core.limitHi
  · have hs := core.sep
    unfold Separated at hs ⊢
    rw [heap]
    exact hs
  · intro a v hv
    rw [lits] at hv
    cases ho : proc.off a with
    | some w =>
      simp only [x86BootState, ho, Option.orElse_some] at hv
      cases hv; exact core.offMem a _ ho
    | none =>
      simp only [x86BootState, ho, Option.orElse_none] at hv
      exact core.literalsMem a v hv
  · refine ⟨fun a ha => ?_, bins.1, bins.2, core.xsep prog lits⟩
    rw [lits] at ha ⊢
    exact core.offSep a ha

/-- The heap view of the boot state is G1's (`bootHeap` on the constant area). -/
theorem x86BootState_heapView {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem} {x : X86St}
    {proc : Proc W} {lo top : BitVec 64} (lits : prog.literals = literals) :
    heapView Arch.x86 prog (x86BootState abi prog g x proc lo top) =
      bootHeap Arch.x86 literals (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) := by
  have heap : (x86BootState abi prog g x proc lo top).m.regs Arch.x86.heapReg =
      x.r Arch.x86.heapReg := x86BootState_reg abi prog g x proc lo top (by decide)
  unfold heapView bootHeap
  rw [heap, lits]
  rfl

/-- **The arguments at the boot state** (`MachBoot.argsRepr`): argument `j` is in `cArgs[j]`,
loaded by the x-entry from `ctx.x_regs[j]`, where G1 put its representation. -/
theorem x86BootState_args {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem}
    {args : List FullVal} {process : Process W} {x : X86St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (lits : prog.literals = literals) (arity : args.length = prog.nparams g)
    (fits : prog.nparams g ≤ Arch.x86.cArgs.length) (xregs : Arch.x86.cArgs.length ≤ abi.xRegs) :
    ∀ (j r : Nat) (v : FullVal), Arch.x86.cArgs[j]? = some r → args[j]? = some v →
      LaneRepr (heapView Arch.x86 prog (x86BootState abi prog g x proc lo top)) .Term
        ((x86BootState abi prog g x proc lo top).m.regs r) v := by
  intro j r v hr hv
  have hj : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
  have post := xentryPost_exists (xeA := 0) Arch.x86 abi 0 (by decide) (x86BootXW abi x) fits (by omega)
    (x86PreMState x (prog.consts g))
  have hreg : (x86BootState abi prog g x proc lo top).m.regs r = x86BootXW abi x j :=
    post.2.1 j r (by omega) hr
  have hlt : j < Arch.x86.cArgs.length := (List.getElem?_eq_some_iff.mp hr).1
  have rep := List.forall₂_iff_get.mp core.args
  have hr2 := rep.2 j (by simp; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at hr2
  have hvj : args[j] = v := (List.getElem?_eq_some_iff.mp hv).2
  rw [hvj] at hr2
  show FullRepr _ _ v
  rw [x86BootState_heapView lits, hreg]
  have hx : x86BootXW abi x j = xWord abi (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) j := by
    unfold xWord x86BootXW ctxWord
    rw [if_pos (by omega), core.ctx]
    rfl
  rw [hx]; exact hr2

/-- The mailbox at the boot state (`MachBoot.mailbox`). -/
theorem x86BootState_mailbox {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem}
    {args : List FullVal} {process : Process W} {x : X86St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (lits : prog.literals = literals) :
    ArgsRepr (heapView Arch.x86 prog (x86BootState abi prog g x proc lo top))
      (x86BootState abi prog g x proc lo top).proc.mailbox
      (process.mailbox.messages.map (·.value)) := by
  rw [x86BootState_heapView lits]; exact core.mailbox

variable {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

/-- **The boot clause on x86-64**: a native state G1 enters at the x-entry of `g` is related to
the boot state of `g`. -/
theorem x86FirstHopNative_bootEntered {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (hreds : reds = x86RedsBackend code)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86Cut prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    {rows : Nat → Option (Nat × List FLoc)}
    (hthunk : ThunkReturnX86 code relocs dataAddr abi runtime reds costs mabi prog tbl sym x86Scratch rows)
    (noExit : ∀ w msgs e w', tbl.signals w msgs e w' → e = none)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      HeapRegOk mabi prog ms → prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (noSite : costs ret = none)
    {native : EventState X86St W} {g : Nat} {a : BitVec 64} {literals : Mem}
    {args : List FullVal} {process : Process W} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 mabi literals (native.cpu.r Arch.x86.ctxReg)
      (native.cpu.r Arch.x86.heapReg) (native.cpu.r Arch.x86.spReg) native.cpu.mem args process
      proc lo top)
    (limit16 : lo.toNat + mabi.stackGuard + 16 ≤
      (ctxWord mabi (bootView (native.cpu.r Arch.x86.heapReg) native.cpu.mem proc lo top)
        .stackLimit).toNat)
    (landing : prog.entryRet = native.cpu.mem.read64 (native.cpu.r Arch.x86.spReg))
    (lits : prog.literals = literals)
    (entry : prog.funcAt a = some g) (atEntry : native.cpu.pc = a.toNat)
    (world : native.world = process.world)
    (bins : BinsInMem (x86BootState mabi prog g native.cpu proc lo top) ∧
      BinsSeparated mabi (x86BootState mabi prog g native.cpu proc lo top))
    (ahead : X86Ahead mabi prog tbl runtime (x86BootState mabi prog g native.cpu proc lo top))
    (heapAhead : X86HeapAhead mabi prog tbl runtime (x86BootState mabi prog g native.cpu proc lo top)) :
    (x86FirstHopNative quiet pcOf hreds D P F hthunk noExit leaSym land
      noSite).related native (x86BootState mabi prog g native.cpu proc lo top) [] := by
  have init := x86BootState_init (prog := prog) (g := g) core limit16 landing lits bins
  obtain ⟨top0, facts⟩ := x86Init_top init D
  have sep := init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine x86FirstHopNative_boot quiet pcOf hreds D P F hthunk noExit leaSym land noSite
    (s0 := x86BootState mabi prog g native.cpu proc lo top) (m0 := x86PreMState native.cpu (prog.consts g))
    (xW := x86BootXW mabi native.cpu) entry atEntry (x86PreMState_rel _ _) core.ctx
    (fun i _ => by simp only [x86PreMState, x86BootXW, x86BootState]; rw [core.ctx]) ?_ ahead heapAhead
  intro y ypc yrel
  refine ⟨rfl, Or.inl ⟨rfl, core.noExit, ⟨⟨ypc, yrel⟩, init.2.2.2.2.2.2.2.1, ?_, ?_, sep⟩, top0,
    facts, rfl, ?_⟩⟩
  · exact init.2.2.2.2.2.2.2.2.2.2.1
  · exact Nat.le_trans (Nat.le_add_right _ _) init.2.2.2.2.2.2.2.2.2.2.2.1
  · show native.world = proc.world
    rw [world, core.world]

end BeamcProofs.Top
