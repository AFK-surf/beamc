import BeamcProofs.Top.NativeFirstHopA64
import BeamcProofs.Top.NativeBootX86
import BeamcProofs.Sim.MachToIsa.BootEntered

/-!
# The AArch64 boot of `nativeMachEv` (owner K2)

The AArch64 twin of `Top/NativeBootX86.lean`: the state at the x-entry (`a64PreMState`, the
native `x0`–`x30` and SP as register 31), the boot state after it (`a64BootState`), `Init`, the
boot clause and `MachBoot`'s arguments and mailbox.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered

variable {W : Type}

/-- The machine state at the x-entry: the native registers (SP as register 31) and memory, no
flags. -/
def a64PreMState (x : A64St) (env : MachConsts) : MState :=
  { pc := 0, regs := a64Regs x, flags := none, mem := x.mem, mulOverflow := none, xflags := none,
    env := env }

theorem a64PreMState_rel (x : A64St) {env : MachConsts}
    (flagless : env.logicFlags = false ∧ env.shiftFlags = false) :
    RegsRel (a64PreMState x env) x :=
  { tracked := fun r hr => by
      have : r ≠ 31 := by rcases hr with ⟨h, _, _⟩ | ⟨h, _⟩ <;> omega
      simp [a64PreMState, a64Regs, this]
    cmp := fun _ _ h => by simp [a64PreMState] at h
    sp := by simp [a64PreMState, a64Regs]
    mem := rfl
    overflow := fun _ h => by simp [a64PreMState] at h
    xflags := fun _ h => by simp [a64PreMState] at h
    x17 := by simp [a64PreMState, a64Regs]
    flagless := flagless }

/-- The x registers the x-entry loads: `ctx.x_regs[i]` in the native memory. -/
def a64BootXW (abi : Abi) (x : A64St) (i : Nat) : BitVec 64 :=
  x.mem.read64 (a64Regs x Arch.a64.ctxReg + BitVec.ofNat 64 (abi.ctxOff (.xReg i)))

/-- The `MachEv` state at op 0 of `g` after the x-entry, with G1's ghost process and bounds. -/
def a64BootState (abi : Abi) (prog : Prog) (g : Nat) (x : A64St) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : State W where
  m := xentryState Arch.a64 (a64BootXW abi x) (prog.nparams g) (a64PreMState x (prog.consts g))
  func := g
  frames := []
  outcome := .running
  stackTop := stackTop
  stackLo := stackLo
  entered := false
  proc := proc

/-- The x-entry writes only argument registers; `SP, `x26`, `x28` are not among them. -/
theorem a64BootState_reg (abi : Abi) (prog : Prog) (g : Nat) (x : A64St) (proc : Proc W)
    (lo top : BitVec 64) {r : Nat} (hr : r ∉ Arch.a64.cArgs) :
    (a64BootState abi prog g x proc lo top).m.regs r = a64Regs x r := by
  simp only [a64BootState, xentryState, a64PreMState]
  rw [if_neg (fun h => hr (List.mem_of_mem_take h))]

/-- The link register `x30` is not an argument register. -/
theorem a64BootState_lr {abi : Abi} {prog : Prog} {g : Nat} {x : A64St} {proc : Proc W}
    {lo top : BitVec 64} : (a64BootState abi prog g x proc lo top).m.regs 30 = x.x 30 := by
  rw [a64BootState_reg abi prog g x proc lo top (by decide)]; rfl

/-- The boot state reads the `ctx` words of G1's view. -/
theorem a64BootState_ctxWord (abi : Abi) (prog : Prog) (g : Nat) (x : A64St) (proc : Proc W)
    (lo top : BitVec 64) (f : CtxField) :
    ctxWord abi (a64BootState abi prog g x proc lo top) f =
      ctxWord abi (bootView (a64Regs x Arch.a64.heapReg) x.mem proc lo top) f := rfl

/-- **The boot state is `Init`.** -/
theorem a64BootState_init {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem}
    {args : List FullVal} {process : Process W} {x : A64St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.a64 abi literals (a64Regs x Arch.a64.ctxReg) (a64Regs x Arch.a64.heapReg)
      (a64Regs x Arch.a64.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + abi.stackGuard + 16 ≤
      (ctxWord abi (bootView (a64Regs x Arch.a64.heapReg) x.mem proc lo top) .stackLimit).toNat)
    (landing : prog.entryRet = x.x 30)
    (lits : prog.literals = literals)
    (bins : BinsInMem (a64BootState abi prog g x proc lo top) ∧
      BinsSeparated abi (a64BootState abi prog g x proc lo top)) :
    Init Arch.a64 abi prog g (a64BootState abi prog g x proc lo top) := by
  have sp : (a64BootState abi prog g x proc lo top).m.regs Arch.a64.spReg = a64Regs x Arch.a64.spReg :=
    a64BootState_reg abi prog g x proc lo top (by decide)
  have ctx : (a64BootState abi prog g x proc lo top).m.regs Arch.a64.ctxReg =
      a64Regs x Arch.a64.ctxReg := a64BootState_reg abi prog g x proc lo top (by decide)
  have heap : (a64BootState abi prog g x proc lo top).m.regs Arch.a64.heapReg =
      a64Regs x Arch.a64.heapReg := a64BootState_reg abi prog g x proc lo top (by decide)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, core.noExit, core.lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (a64BootState abi prog g x proc lo top).m.regs 30 = _
    rw [a64BootState_lr, landing]
  · rw [ctx]; exact core.ctx
  · rw [sp]; exact core.spLo
  · rw [sp]; exact core.spHi
  · rw [sp]; exact core.align
  · rw [a64BootState_ctxWord]; exact limit16
  · rw [a64BootState_ctxWord, sp]; exact core.limitHi
  · have hs := core.sep
    unfold Separated at hs ⊢
    rw [heap]
    exact hs
  · intro a v hv
    rw [lits] at hv
    cases ho : proc.off a with
    | some w =>
      simp only [a64BootState, ho, Option.orElse_some] at hv
      cases hv; exact core.offMem a _ ho
    | none =>
      simp only [a64BootState, ho, Option.orElse_none] at hv
      exact core.literalsMem a v hv
  · refine ⟨fun a ha => ?_, bins.1, bins.2, core.xsep prog lits⟩
    rw [lits] at ha ⊢
    exact core.offSep a ha

/-- The heap view of the boot state is G1's (`bootHeap` on the constant area). -/
theorem a64BootState_heapView {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem} {x : A64St}
    {proc : Proc W} {lo top : BitVec 64} (lits : prog.literals = literals) :
    heapView Arch.a64 prog (a64BootState abi prog g x proc lo top) =
      bootHeap Arch.a64 literals (bootView (a64Regs x Arch.a64.heapReg) x.mem proc lo top) := by
  have heap : (a64BootState abi prog g x proc lo top).m.regs Arch.a64.heapReg =
      a64Regs x Arch.a64.heapReg := a64BootState_reg abi prog g x proc lo top (by decide)
  unfold heapView bootHeap
  rw [heap, lits]
  rfl

/-- **The arguments at the boot state** (`MachBoot.argsRepr`): argument `j` is in `cArgs[j]`,
loaded by the x-entry from `ctx.x_regs[j]`, where G1 put its representation. -/
theorem a64BootState_args {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem}
    {args : List FullVal} {process : Process W} {x : A64St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.a64 abi literals (a64Regs x Arch.a64.ctxReg) (a64Regs x Arch.a64.heapReg)
      (a64Regs x Arch.a64.spReg) x.mem args process proc lo top)
    (lits : prog.literals = literals) (arity : args.length = prog.nparams g)
    (fits : prog.nparams g ≤ Arch.a64.cArgs.length) (xregs : Arch.a64.cArgs.length ≤ abi.xRegs) :
    ∀ (j r : Nat) (v : FullVal), Arch.a64.cArgs[j]? = some r → args[j]? = some v →
      LaneRepr (heapView Arch.a64 prog (a64BootState abi prog g x proc lo top)) .Term
        ((a64BootState abi prog g x proc lo top).m.regs r) v := by
  intro j r v hr hv
  have hj : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
  have post := xentryPost_exists (xeA := 0) Arch.a64 abi 0 (by decide) (a64BootXW abi x) fits (by omega)
    (a64PreMState x (prog.consts g))
  have hreg : (a64BootState abi prog g x proc lo top).m.regs r = a64BootXW abi x j :=
    post.2.1 j r (by omega) hr
  have hlt : j < Arch.a64.cArgs.length := (List.getElem?_eq_some_iff.mp hr).1
  have rep := List.forall₂_iff_get.mp core.args
  have hr2 := rep.2 j (by simp; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at hr2
  have hvj : args[j] = v := (List.getElem?_eq_some_iff.mp hv).2
  rw [hvj] at hr2
  show FullRepr _ _ v
  rw [a64BootState_heapView lits, hreg]
  have hx : a64BootXW abi x j = xWord abi (bootView (a64Regs x Arch.a64.heapReg) x.mem proc lo top) j := by
    unfold xWord a64BootXW ctxWord
    rw [if_pos (by omega), core.ctx]
    rfl
  rw [hx]; exact hr2

/-- The mailbox at the boot state (`MachBoot.mailbox`). -/
theorem a64BootState_mailbox {abi : Abi} {prog : Prog} {g : Nat} {literals : Mem}
    {args : List FullVal} {process : Process W} {x : A64St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.a64 abi literals (a64Regs x Arch.a64.ctxReg) (a64Regs x Arch.a64.heapReg)
      (a64Regs x Arch.a64.spReg) x.mem args process proc lo top)
    (lits : prog.literals = literals) :
    ArgsRepr (heapView Arch.a64 prog (a64BootState abi prog g x proc lo top))
      (a64BootState abi prog g x proc lo top).proc.mailbox
      (process.mailbox.messages.map (·.value)) := by
  rw [a64BootState_heapView lits]; exact core.mailbox

variable {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {runtime : Runtime W} {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

/-- **The boot clause on AArch64**: a native state G1 enters at the x-entry of `g` is related to
the boot state of `g`. -/
theorem a64FirstHopNative_bootEntered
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
    {native : EventState A64St W} {g : Nat} {a : BitVec 64} {literals : Mem}
    {args : List FullVal} {process : Process W} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.a64 mabi literals (a64Regs native.cpu Arch.a64.ctxReg)
      (a64Regs native.cpu Arch.a64.heapReg) (a64Regs native.cpu Arch.a64.spReg) native.cpu.mem
      args process proc lo top)
    (limit16 : lo.toNat + mabi.stackGuard + 16 ≤
      (ctxWord mabi (bootView (a64Regs native.cpu Arch.a64.heapReg) native.cpu.mem proc lo top)
        .stackLimit).toNat)
    (landing : prog.entryRet = native.cpu.x 30)
    (lits : prog.literals = literals)
    (flagless : (prog.consts g).logicFlags = false ∧ (prog.consts g).shiftFlags = false)
    (entry : prog.funcAt a = some g) (atEntry : native.cpu.pc = a.toNat)
    (world : native.world = process.world)
    (bins : BinsInMem (a64BootState mabi prog g native.cpu proc lo top) ∧
      BinsSeparated mabi (a64BootState mabi prog g native.cpu proc lo top))
    (ahead : A64Ahead mabi prog tbl runtime (a64BootState mabi prog g native.cpu proc lo top)) :
    (a64FirstHopNative quiet pcOf D P F hthunk noExit growPlan leaSym land landOk
      noSite).related native (a64BootState mabi prog g native.cpu proc lo top) [] := by
  have init := a64BootState_init (prog := prog) (g := g) core limit16 landing lits bins
  obtain ⟨top0, facts⟩ := a64Init_top init D
  have sep := init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine a64FirstHopNative_boot quiet pcOf D P F hthunk noExit growPlan leaSym land landOk noSite
    (s0 := a64BootState mabi prog g native.cpu proc lo top)
    (m0 := a64PreMState native.cpu (prog.consts g)) (xW := a64BootXW mabi native.cpu) entry
    atEntry (a64PreMState_rel _ flagless) core.ctx
    (fun i _ => by simp only [a64PreMState, a64BootXW, a64BootState]; rw [core.ctx]) ?_ ahead
  intro y ypc yrel
  refine ⟨rfl, Or.inl ⟨rfl, core.noExit, ⟨⟨ypc, yrel⟩, init.2.2.2.2.2.2.2.1, ?_, ?_, sep⟩, top0,
    facts, rfl, ?_⟩⟩
  · exact init.2.2.2.2.2.2.2.2.2.2.1
  · exact Nat.le_trans (Nat.le_add_right _ _) init.2.2.2.2.2.2.2.2.2.2.2.1
  · show native.world = proc.world
    rw [world, core.world]

end BeamcProofs.Top
