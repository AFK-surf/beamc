import BeamcProofs.Top.NativeFirstHopX86
import BeamcProofs.Sim.MachToIsa.BootEntered
import BeamcProofs.Sim.MachEvXShiftReal

/-!
# The x86-64 boot of `nativeMachEv` (owner K2)

G1 (`BootEnteredX86`, META-LOAD) is what `beamrt_call_xentry` hands the x-entry. This file reads
the `MachEv` boot state off it:

* `x86PreMState x env`: the machine state at the x-entry, the native registers and memory with no
  flags; `RegsRelX86 (x86PreMState x env) x` (`x86PreMState_rel`).
* `x86LoadState`: the state after the stub's loads into `cArgs` (`xentryState`), memory as G1 left
  it; `x86LoadState_init`: it is `Init` of the entered function, given the program's landing
  (`entryRet` is the word at `[rsp]`), its constants and its constant area.
* `x86BootState`: the state at op 0, the whole x-entry stub's post-state (`xentryOutX86`: the loads,
  then the shift loop moving parameters `6 ≤ i < nparams` down to x register `i - 6`, C3 #2015)
  with G1's ghost process and stack bounds. `x86BootState_post`: it is the stub's `XEntryPost`
  (`xentryPost_of_shift`) for every `nparams ≤ 256` on the real layout (`abiReal`).
* `x86BootState_init`: the boot state is `Init`: the shift writes only x register words
  (`ctx.x_regs`, the overflow buffer below `stackLo`), which `Separated` / `XExtraSep` keep apart
  from every word `Init` reads (`off_keep`, `bins_keep`, `xsep_keep`, `x86BootState_read`).
* `x86BootState_argWord`: argument `j` where the entered function takes it (`argWord`): `cArgs[j]`
  below six, else the shifted word at x register `j - 6`.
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

/-- The x registers the x-entry reads (`xWord`): x register `i` at `xAddr` (`ctx.x_regs[i]` below
`xRegs`, else the overflow buffer at the `ctx.x_extra` pointer), in the native memory. -/
def x86BootXW (abi : Abi) (x : X86St) (i : Nat) : BitVec 64 :=
  x.mem.read64 (xAddr abi (x.r Arch.x86.ctxReg)
    (x.mem.read64 (x.r Arch.x86.ctxReg + BitVec.ofNat 64 (abi.ctxOff .xExtra))) i)

/-- The `MachEv` state after the x-entry's loads into `cArgs` (`xentryState`), before its shift
loop, with G1's ghost process and bounds: G1's memory. -/
def x86LoadState (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : State W where
  m := xentryState Arch.x86 (x86BootXW abi x) (prog.nparams g) (x86PreMState x (prog.consts g))
  func := g
  frames := []
  outcome := .running
  stackTop := stackTop
  stackLo := stackLo
  entered := false
  proc := proc

/-- **The `MachEv` state at op 0 of `g` after the whole x-entry stub** (`xentryOutX86`: the loads,
then the shift loop over parameters `6 ≤ i < nparams`), with G1's ghost process and bounds. With at
most six parameters it is `x86LoadState` (`xentryOutX86_le`). -/
def x86BootState (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (stackLo stackTop : BitVec 64) : State W :=
  { x86LoadState abi prog g x proc stackLo stackTop with
    m := xentryOutX86 (x86BootXW abi x) (prog.nparams g) (x86PreMState x (prog.consts g)) }

/-- The x-entry's loads write only argument registers; `rsp`, `r13`, `r15` are not among them. -/
theorem x86LoadState_reg (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (lo top : BitVec 64) {r : Nat} (hr : r ∉ Arch.x86.cArgs) :
    (x86LoadState abi prog g x proc lo top).m.regs r = x.r r := by
  simp only [x86LoadState, xentryState, x86PreMState]
  rw [if_neg (fun h => hr (List.mem_of_mem_take h))]

/-- The whole x-entry writes only argument registers and its scratch `r10` / `r11`; `rsp`, `r13`,
`r15` are not among them. -/
theorem x86BootState_reg (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (lo top : BitVec 64) {r : Nat} (hr : r ∉ Arch.x86.cArgs) (h10 : r ≠ 10) (h11 : r ≠ 11) :
    (x86BootState abi prog g x proc lo top).m.regs r = x.r r := by
  show (xentryOutX86 (x86BootXW abi x) (prog.nparams g) (x86PreMState x (prog.consts g))).regs r = _
  rw [xentryOutX86_regs hr h10 h11]
  rfl

/-- The load state reads the `ctx` words of G1's view. -/
theorem x86LoadState_ctxWord (abi : Abi) (prog : Prog) (g : Nat) (x : X86St) (proc : Proc W)
    (lo top : BitVec 64) (f : CtxField) :
    ctxWord abi (x86LoadState abi prog g x proc lo top) f =
      ctxWord abi (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) f := rfl

/-- **The load state's off-heap binaries** are G1's (`binsMem` / `binsSep`): the load state keeps
G1's memory, `proc` and stack bounds, and reads the `ctx` words of its view. -/
theorem x86LoadState_bins {abi : Abi} {prog : Prog} {g : Nat} {literals : ConstArea} {x : X86St}
    {args : List FullVal} {process : Process W} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top) :
    BinsInMem (x86LoadState abi prog g x proc lo top) ∧
      BinsSeparated abi (x86LoadState abi prog g x proc lo top) :=
  ⟨core.binsMem, core.binsSep⟩

/-- **The load state is `Init`.** -/
theorem x86LoadState_init {abi : Abi} {prog : Prog} {g : Nat} {literals : ConstArea}
    {args : List FullVal} {process : Process W} {x : X86St} {proc : Proc W} {lo top : BitVec 64}
    (core : BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + abi.stackGuard + 16 ≤
      (ctxWord abi (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) .stackLimit).toNat)
    (landing : prog.entryRet = x.mem.read64 (x.r Arch.x86.spReg))
    (lits : prog.literals = literals)
    (bins : BinsInMem (x86LoadState abi prog g x proc lo top) ∧
      BinsSeparated abi (x86LoadState abi prog g x proc lo top)) :
    Init Arch.x86 abi prog g (x86LoadState abi prog g x proc lo top) := by
  have sp : (x86LoadState abi prog g x proc lo top).m.regs Arch.x86.spReg = x.r Arch.x86.spReg :=
    x86LoadState_reg abi prog g x proc lo top (by decide)
  have ctx : (x86LoadState abi prog g x proc lo top).m.regs Arch.x86.ctxReg =
      x.r Arch.x86.ctxReg := x86LoadState_reg abi prog g x proc lo top (by decide)
  have heap : (x86LoadState abi prog g x proc lo top).m.regs Arch.x86.heapReg =
      x.r Arch.x86.heapReg := x86LoadState_reg abi prog g x proc lo top (by decide)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, core.noExit, core.lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (x86LoadState abi prog g x proc lo top).m.mem.read64
      ((x86LoadState abi prog g x proc lo top).m.regs Arch.x86.spReg) = _
    rw [sp, landing]; rfl
  · rw [ctx]; exact core.ctx
  · rw [sp]; exact core.spLo
  · rw [sp]; exact core.spHi
  · rw [sp]; exact core.align
  · rw [x86LoadState_ctxWord]; exact limit16
  · rw [x86LoadState_ctxWord, sp]; exact core.limitHi
  · have hs := core.sep
    unfold Separated at hs ⊢
    rw [heap]
    exact hs
  · intro a v hv
    rw [lits] at hv
    cases ho : proc.off a with
    | some w =>
      simp only [x86LoadState, ho, Option.orElse_some] at hv
      cases hv; exact core.offMem a _ ho
    | none =>
      simp only [x86LoadState, ho, Option.orElse_none] at hv
      exact core.literalsMem a v hv
  · refine ⟨fun a ha => ?_, bins.1, bins.2, core.xsep prog lits⟩
    rw [lits] at ha ⊢
    exact core.offSep a ha

/-- The heap view of the load state is G1's (`bootHeap` on the constant area). -/
theorem x86LoadState_heapView {abi : Abi} {prog : Prog} {g : Nat} {literals : ConstArea} {x : X86St}
    {proc : Proc W} {lo top : BitVec 64} (lits : prog.literals = literals) :
    heapView Arch.x86 prog (x86LoadState abi prog g x proc lo top) =
      bootHeap Arch.x86 literals (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) := by
  have heap : (x86LoadState abi prog g x proc lo top).m.regs Arch.x86.heapReg =
      x.r Arch.x86.heapReg := x86LoadState_reg abi prog g x proc lo top (by decide)
  unfold heapView bootHeap
  rw [heap, lits]
  rfl

section shift

open BeamcProofs.Sim.F0 (Apart8 read64_write64_apart)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)

variable {prog : Prog} {g : Nat} {literals : ConstArea} {args : List FullVal} {process : Process W}
  {x : X86St} {proc : Proc W} {lo top : BitVec 64}

/-- **The boot state is the stub's `XEntryPost`** over G1's memory, given the load state's
separation (`Init`'s `Separated` / `XExtraSep`). -/
theorem x86BootState_post
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (sep : Separated Arch.x86 abiReal (x86LoadState abiReal prog g x proc lo top))
    (xs : XExtraSep abiReal prog (x86LoadState abiReal prog g x proc lo top))
    (hn : prog.nparams g ≤ 256) :
    XEntryPost Arch.x86 abiReal proc.ctxAddr
      (ctxWord abiReal (x86LoadState abiReal prog g x proc lo top) .xExtra)
      (x86BootXW abiReal x) (prog.nparams g) (x86PreMState x (prog.consts g))
      (x86BootState abiReal prog g x proc lo top).m := by
  refine xentryOutX86_post (s := x86LoadState abiReal prog g x proc lo top) sep xs.placed hn
    (x86PreMState x (prog.consts g)) core.ctx rfl (fun i _ => ?_)
  show x.mem.read64 (xAddr abiReal proc.ctxAddr
      (x.mem.read64 (proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .xExtra))) i) =
    x.mem.read64 (xAddr abiReal (x.r Arch.x86.ctxReg)
      (x.mem.read64 (x.r Arch.x86.ctxReg + BitVec.ofNat 64 (abiReal.ctxOff .xExtra))) i)
  rw [core.ctx]

/-- **A word apart from every x register the shift writes reads as in G1's memory.** -/
theorem x86BootState_read
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (sep : Separated Arch.x86 abiReal (x86LoadState abiReal prog g x proc lo top))
    (xs : XExtraSep abiReal prog (x86LoadState abiReal prog g x proc lo top))
    (hn : prog.nparams g ≤ 256) {a : BitVec 64}
    (ha : ∀ j, 6 + j < prog.nparams g → Apart8 a (xAddr abiReal proc.ctxAddr
      (ctxWord abiReal (x86LoadState abiReal prog g x proc lo top) .xExtra) j)) :
    (x86BootState abiReal prog g x proc lo top).m.mem.read64 a = x.mem.read64 a := by
  rw [(x86BootState_post core sep xs hn).2.2.2.2.1, xentryMem_eq_shiftMem]
  exact shiftMem_read _ _ _ _ a _ (fun j hj => ha j (by
    have : Arch.x86.cArgs.length = 6 := rfl
    omega))

/-- A real `ctx` word other than the x registers keeps its word through the shift. -/
theorem x86BootState_ctxWord
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (sep : Separated Arch.x86 abiReal (x86LoadState abiReal prog g x proc lo top))
    (xs : XExtraSep abiReal prog (x86LoadState abiReal prog g x proc lo top))
    (hn : prog.nparams g ≤ 256) {f : CtxField} (hf : CtxReal abiReal f)
    (hsmall : abiReal.ctxOff f + 8 ≤ 2 ^ 31)
    (hne : ∀ i < 16, abiReal.ctxOff f + 8 ≤ 104 + 8 * i ∨ 104 + 8 * i + 8 ≤ abiReal.ctxOff f) :
    ctxWord abiReal (x86BootState abiReal prog g x proc lo top) f =
      ctxWord abiReal (x86LoadState abiReal prog g x proc lo top) f :=
  x86BootState_read core sep xs hn fun j hj =>
    apart8_of_num (ctx_xAddr_num sep xs.placed hf hsmall (by omega) (hne j))
      (sep.2.2.1 f hf).1 (xAddr_nw sep xs.placed (by omega))

/-- **The shift writes only words that may be written** (`KeepsOff`): `ctx` x registers
(`wordKeeps_ctx`) and overflow buffer words (`wordKeeps_xbuf`). -/
theorem x86BootState_keeps
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (sep : Separated Arch.x86 abiReal (x86LoadState abiReal prog g x proc lo top))
    (os : OffSeparated abiReal prog (x86LoadState abiReal prog g x proc lo top))
    (bsep : BinsSeparated abiReal (x86LoadState abiReal prog g x proc lo top))
    (xs : XExtraSep abiReal prog (x86LoadState abiReal prog g x proc lo top))
    (hn : prog.nparams g ≤ 256) :
    KeepsOff abiReal prog (x86LoadState abiReal prog g x proc lo top)
      (x86BootState abiReal prog g x proc lo top).m.mem := by
  rw [(x86BootState_post core sep xs hn).2.2.2.2.1]
  refine keepsOff_xentryMem (s := x86LoadState abiReal prog g x proc lo top) keepsOff_refl ?_
  intro j hj
  have h6 : Arch.x86.cArgs.length = 6 := rfl
  by_cases h : j < 16
  · rw [xAddr_lt h]
    have hf : CtxReal abiReal (.xReg j) := show j < abiReal.xRegs from h
    have hl : abiReal.ctxOff .heapLimit = 8 := rfl
    have hx : abiReal.ctxOff .xExtra = 232 := rfl
    have hsl : abiReal.ctxOff .stackLimit = 16 := rfl
    exact wordKeeps_ctx sep.ctxApart os bsep hf
      (ctx_apart_num (by rw [real_xReg]; omega) (by rw [hl]; omega) (by rw [real_xReg, hl]; omega)
        (sep.2.2.1 _ hf).1 (sep.2.2.1 .heapLimit trivial).1)
      (ctx_apart_num (by rw [real_xReg]; omega) (by rw [hx]; omega) (by rw [real_xReg, hx]; omega)
        (sep.2.2.1 _ hf).1 (sep.2.2.1 .xExtra trivial).1)
      (ctx_apart_num (by rw [real_xReg]; omega) (by rw [hsl]; omega) (by rw [real_xReg, hsl]; omega)
        (sep.2.2.1 _ hf).1 (sep.2.2.1 .stackLimit trivial).1)
  · rw [xAddr_ge (by omega)]
    have pin := xs.1
    have cap : xExtraCap abiReal = 240 := rfl
    have hst := (x86LoadState abiReal prog g x proc lo top).stackLo.isLt
    have e := buf_toNat (xe := ctxWord abiReal (x86LoadState abiReal prog g x proc lo top) .xExtra)
      (k := j - 16) (by omega)
    exact wordKeeps_xbuf sep.ctxApart os xs (by rw [e]; omega) (by rw [e]; omega)

/-- **The heap view of the boot state is the load state's**: the young words lie apart from every
x register (`young_xAddr_num`). -/
theorem x86BootState_heapView
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (sep : Separated Arch.x86 abiReal (x86LoadState abiReal prog g x proc lo top))
    (xs : XExtraSep abiReal prog (x86LoadState abiReal prog g x proc lo top))
    (stk : lo.toNat ≤ top.toNat) (hn : prog.nparams g ≤ 256) :
    heapView Arch.x86 prog (x86BootState abiReal prog g x proc lo top) =
      heapView Arch.x86 prog (x86LoadState abiReal prog g x proc lo top) := by
  have hreg : (x86BootState abiReal prog g x proc lo top).m.regs Arch.x86.heapReg =
      (x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.heapReg := by
    rw [x86BootState_reg abiReal prog g x proc lo top (by decide) (by decide) (by decide),
      x86LoadState_reg abiReal prog g x proc lo top (by decide)]
  have hproc : (x86BootState abiReal prog g x proc lo top).proc =
      (x86LoadState abiReal prog g x proc lo top).proc := rfl
  have hlim := sep.1
  have hlt := ((x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.heapReg).isLt
  unfold heapView
  rw [hreg, hproc]
  congr 1
  funext a
  by_cases h : (x86LoadState abiReal prog g x proc lo top).proc.youngLo.toNat ≤ a ∧
      a + 8 ≤ ((x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.heapReg).toNat
  · rw [if_pos h, if_pos h]
    have e : (BitVec.ofNat 64 a).toNat = a := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold Memory.words
    rw [x86BootState_read core sep xs hn (a := BitVec.ofNat 64 a) fun j hj => apart8_of_num (by
        rw [e]; exact young_xAddr_num sep xs stk h.1 (by omega) (by omega))
      (by rw [e]; omega) (xAddr_nw sep xs.placed (by omega))]
    rfl
  · rw [if_neg h, if_neg h]

/-- **The boot state is `Init`.** -/
theorem x86BootState_init
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + abiReal.stackGuard + 16 ≤
      (ctxWord abiReal (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) .stackLimit).toNat)
    (landing : prog.entryRet = x.mem.read64 (x.r Arch.x86.spReg))
    (lits : prog.literals = literals) (hn : prog.nparams g ≤ 256) :
    Init Arch.x86 abiReal prog g (x86BootState abiReal prog g x proc lo top) := by
  have init₀ := x86LoadState_init (prog := prog) (g := g) core limit16 landing lits
    (x86LoadState_bins core)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, spLo, spHi, -, -, -, sep, offIn, offSep, binsIn, binsSep,
    xs⟩ := init₀
  have post := x86BootState_post core sep xs hn
  have keep := x86BootState_keeps core sep offSep binsSep xs hn
  have sp : (x86BootState abiReal prog g x proc lo top).m.regs Arch.x86.spReg = x.r Arch.x86.spReg :=
    x86BootState_reg abiReal prog g x proc lo top (by decide) (by decide) (by decide)
  have ctx : (x86BootState abiReal prog g x proc lo top).m.regs Arch.x86.ctxReg =
      x.r Arch.x86.ctxReg :=
    x86BootState_reg abiReal prog g x proc lo top (by decide) (by decide) (by decide)
  have heap : (x86BootState abiReal prog g x proc lo top).m.regs Arch.x86.heapReg =
      x.r Arch.x86.heapReg :=
    x86BootState_reg abiReal prog g x proc lo top (by decide) (by decide) (by decide)
  have sp₀ : (x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.spReg =
      x.r Arch.x86.spReg := x86LoadState_reg abiReal prog g x proc lo top (by decide)
  have heap₀ : (x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.heapReg =
      x.r Arch.x86.heapReg := x86LoadState_reg abiReal prog g x proc lo top (by decide)
  rw [sp₀] at spLo spHi
  have spHi' : (x.r Arch.x86.spReg).toNat + 8 ≤
      (x86LoadState abiReal prog g x proc lo top).stackTop.toNat := spHi
  have stTop := (x86LoadState abiReal prog g x proc lo top).stackTop.isLt
  have hLimit := x86BootState_ctxWord core sep xs hn (f := .stackLimit) trivial (by decide)
    (fun i _ => Or.inl (show 16 + 8 ≤ 104 + 8 * i by omega))
  have hHeapLimit := x86BootState_ctxWord core sep xs hn (f := .heapLimit) trivial (by decide)
    (fun i _ => Or.inl (show 8 + 8 ≤ 104 + 8 * i by omega))
  have offs := off_keep (s := x86LoadState abiReal prog g x proc lo top)
    (s' := x86BootState abiReal prog g x proc lo top) rfl rfl rfl keep ⟨offIn, offSep⟩
  have bins := bins_keep (s := x86LoadState abiReal prog g x proc lo top)
    (s' := x86BootState abiReal prog g x proc lo top) rfl rfl rfl
    (fun p hp => ⟨(keep p hp).2.1, (keep p hp).2.2.1⟩) ⟨binsIn, binsSep⟩
  refine ⟨rfl, post.2.2.2.1, rfl, rfl, rfl, ?_, post.2.2.2.2.2.1, ?_, core.noExit, core.lo, ?_, ?_,
    ?_, ?_, ?_, ?_, offs.1, offs.2, bins.1, bins.2,
    xsep_keep (s := x86LoadState abiReal prog g x proc lo top)
      (s' := x86BootState abiReal prog g x proc lo top) rfl rfl rfl keep binsSep xs⟩
  · show (x86BootState abiReal prog g x proc lo top).m.mem.read64
      ((x86BootState abiReal prog g x proc lo top).m.regs Arch.x86.spReg) = _
    rw [sp, x86BootState_read core sep xs hn (a := x.r Arch.x86.spReg) fun j hj => apart8_of_num
        (stack_xAddr_num sep xs.placed spLo spHi' (by omega)) (by omega)
        (xAddr_nw sep xs.placed (by omega)), landing]
  · rw [ctx]; exact core.ctx
  · rw [sp]; exact core.spLo
  · rw [sp]; exact core.spHi
  · rw [sp]; exact core.align
  · rw [hLimit, x86LoadState_ctxWord]; exact limit16
  · rw [hLimit, x86LoadState_ctxWord, sp]; exact core.limitHi
  · have hs := sep
    unfold Separated at hs ⊢
    rw [heap, hHeapLimit]
    rw [heap₀] at hs
    exact hs

/-- The boot state's x register words are G1's (`xWord` on `bootView`). -/
theorem x86BootXW_eq
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top) (i : Nat) :
    x86BootXW abiReal x i =
      xWord abiReal (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) i := by
  rw [xWord_xAddr]
  show x.mem.read64 (xAddr abiReal (x.r Arch.x86.ctxReg)
      (x.mem.read64 (x.r Arch.x86.ctxReg + BitVec.ofNat 64 (abiReal.ctxOff .xExtra))) i) =
    x.mem.read64 (xAddr abiReal proc.ctxAddr
      (x.mem.read64 (proc.ctxAddr + BitVec.ofNat 64 (abiReal.ctxOff .xExtra))) i)
  rw [core.ctx]

/-- **The arguments at the boot state** (`MachBoot.argsRepr`): argument `j` where the entered
function takes it (`argWord`): `cArgs[j]` (the stub's loads), else x register `j - 6`, where the
shift stored G1's x register `j` (`XEntryPost`'s memory, `shiftMem_hit`). -/
theorem x86BootState_argWord
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + abiReal.stackGuard + 16 ≤
      (ctxWord abiReal (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) .stackLimit).toNat)
    (landing : prog.entryRet = x.mem.read64 (x.r Arch.x86.spReg))
    (lits : prog.literals = literals) (arity : args.length = prog.nparams g)
    (hn : prog.nparams g ≤ 256) :
    ∀ (j : Nat) (v : FullVal), args[j]? = some v →
      LaneRepr (heapView Arch.x86 prog (x86BootState abiReal prog g x proc lo top)) .Term
        (argWord Arch.x86 abiReal (x86BootState abiReal prog g x proc lo top) j) v := by
  intro j v hv
  have init₀ := x86LoadState_init (prog := prog) (g := g) core limit16 landing lits
    (x86LoadState_bins core)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, spLo, spHi, -, -, -, sep, -, -, -, -, xs⟩ := init₀
  have post := x86BootState_post core sep xs hn
  have hj : j < args.length := (List.getElem?_eq_some_iff.mp hv).1
  have hlo : lo.toNat ≤ top.toNat := by
    have e : (x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.spReg = x.r Arch.x86.spReg :=
      x86LoadState_reg abiReal prog g x proc lo top (by decide)
    rw [e] at spLo spHi
    exact Nat.le_trans spLo (Nat.le_trans (Nat.le_add_right _ _) spHi)
  have hw : argWord Arch.x86 abiReal (x86BootState abiReal prog g x proc lo top) j =
      x86BootXW abiReal x j := by
    cases hr : Arch.x86.cArgs[j]? with
    | some r =>
      rw [argWord_reg hr]
      exact post.2.1 j r (by omega) hr
    | none =>
      have h6 : 6 ≤ j := by
        have := List.getElem?_eq_none_iff.mp hr
        simpa [Arch.x86] using this
      simp only [argWord, hr]
      have hx : ctxWord abiReal (x86BootState abiReal prog g x proc lo top) .xExtra =
          ctxWord abiReal (x86LoadState abiReal prog g x proc lo top) .xExtra :=
        x86BootState_ctxWord core sep xs hn (f := .xExtra) trivial (by decide)
          (fun i hi => Or.inr (show 104 + 8 * i + 8 ≤ 232 by omega))
      rw [xWord_xAddr, hx, post.2.2.2.2.1, xentryMem_eq_shiftMem]
      have h6' : Arch.x86.cArgs.length = 6 := rfl
      have := shiftMem_hit (xAddr abiReal proc.ctxAddr
          (ctxWord abiReal (x86LoadState abiReal prog g x proc lo top) .xExtra))
        (x86BootXW abiReal x) Arch.x86.cArgs.length x.mem (prog.nparams g - Arch.x86.cArgs.length)
        (fun i hi i' hi' hne => apart8_of_num (xAddr_num sep xs.placed (by omega) (by omega) hne)
          (xAddr_nw sep xs.placed (by omega)) (xAddr_nw sep xs.placed (by omega)))
        (j - 6) (by omega)
      rw [show Arch.x86.cArgs.length + (j - 6) = j by rw [h6']; omega] at this
      exact this
  rw [hw, x86BootState_heapView core sep xs hlo hn, x86LoadState_heapView lits, x86BootXW_eq core]
  have rep := List.forall₂_iff_get.mp core.args
  have hr2 := rep.2 j (by simp; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at hr2
  have hvj : args[j] = v := (List.getElem?_eq_some_iff.mp hv).2
  rw [hvj] at hr2
  exact hr2

/-- The mailbox at the boot state (`MachBoot.mailbox`). -/
theorem x86BootState_mailbox
    (core : BootEnteredCore Arch.x86 abiReal literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
      (x.r Arch.x86.spReg) x.mem args process proc lo top)
    (limit16 : lo.toNat + abiReal.stackGuard + 16 ≤
      (ctxWord abiReal (bootView (x.r Arch.x86.heapReg) x.mem proc lo top) .stackLimit).toNat)
    (landing : prog.entryRet = x.mem.read64 (x.r Arch.x86.spReg))
    (lits : prog.literals = literals) (hn : prog.nparams g ≤ 256) :
    ArgsRepr (heapView Arch.x86 prog (x86BootState abiReal prog g x proc lo top))
      (x86BootState abiReal prog g x proc lo top).proc.mailbox
      (process.mailbox.messages.map (·.value)) := by
  have init₀ := x86LoadState_init (prog := prog) (g := g) core limit16 landing lits
    (x86LoadState_bins core)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, spLo, spHi, -, -, -, sep, -, -, -, -, xs⟩ := init₀
  have hlo : lo.toNat ≤ top.toNat := by
    have e : (x86LoadState abiReal prog g x proc lo top).m.regs Arch.x86.spReg = x.r Arch.x86.spReg :=
      x86LoadState_reg abiReal prog g x proc lo top (by decide)
    rw [e] at spLo spHi
    exact Nat.le_trans spLo (Nat.le_trans (Nat.le_add_right _ _) spHi)
  rw [x86BootState_heapView core sep xs hlo hn, x86LoadState_heapView lits]
  exact core.mailbox

end shift

variable {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}

/-- **The boot clause on x86-64**: a native state G1 enters at the x-entry of `g` is related to
the boot state of `g`, the whole x-entry stub's post-state, for every `nparams g ≤ 256` (the
stub's shift moves parameters past six into the x registers, `x86BootState_init`). -/
theorem x86FirstHopNative_bootEntered {mask : Nat → Nat} {sym : Callee → String}
    {envOk : Nat → MachConsts → Prop} {symName : mach.SymRef → String} {xsym : mach.SymRef → Nat}
    (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (hreds : reds = x86RedsBackend code)
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86Cut prog)
    (F : X86OpFacts code relocs costs mabi prog ret mask tbl.thunkOf sym envOk symName xsym)
    {rows : Nat → Option (Nat × List FLoc)}
    (hthunk : ThunkReturnX86 code relocs dataAddr abi runtime reds costs mabi prog tbl sym x86Scratch rows)
    (leaSym : ∀ (t : EventState X86St W) (ms : State W) d sym, ms.outcome = .running →
      ms.proc.pendingExit = none → t.world = ms.proc.world → IsaMachEvRelX86 mabi prog ms t.cpu →
      TopRet mabi dep prog ms → TopFacts dep prog ms → Guard Arch.x86 mabi prog tbl ms →
      HeapRegOk mabi prog ms → prog.opAt ms.func ms.m.pc = some (.LeaSym d sym) →
      ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
        X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep (fun _ _ => true) ms u)
    (land : ReturnLandingX86 code abi mabi prog ret)
    (noSite : costs ret = none)
    (real : mabi = Sim.F0.AbiWitness.abiReal)
    {native : EventState X86St W} {g : Nat} {a : BitVec 64} {literals : ConstArea}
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
    (hn : prog.nparams g ≤ 256)
    (world : native.world = process.world)
    (ahead : X86Ahead mabi prog tbl runtime (x86BootState mabi prog g native.cpu proc lo top))
    (heapAhead : X86HeapAhead mabi prog tbl runtime (x86BootState mabi prog g native.cpu proc lo top)) :
    (x86FirstHopNative quiet pcOf hreds D P F hthunk leaSym land
      noSite).related native (x86BootState mabi prog g native.cpu proc lo top) [] := by
  subst real
  have init := x86BootState_init (prog := prog) (g := g) core limit16 landing lits hn
  obtain ⟨top0, facts⟩ := x86Init_top init D
  have sep := init.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine x86FirstHopNative_boot quiet pcOf hreds D P F hthunk leaSym land noSite
    (s0 := x86BootState Sim.F0.AbiWitness.abiReal prog g native.cpu proc lo top) (m0 := x86PreMState native.cpu (prog.consts g))
    (xW := x86BootXW Sim.F0.AbiWitness.abiReal native.cpu) entry atEntry (x86PreMState_rel _ _) core.ctx
    (fun i hi => ?_) ?_ ahead heapAhead
  · have hi16 : i < 16 := by omega
    show native.cpu.mem.read64 (proc.ctxAddr + _) = native.cpu.mem.read64 (xAddr Sim.F0.AbiWitness.abiReal (native.cpu.r Arch.x86.ctxReg) _ i)
    rw [xAddr_lt hi16, core.ctx]
  intro y ypc yrel
  refine ⟨rfl, Or.inl ⟨rfl, core.noExit, ⟨⟨by rw [init.2.1]; exact ypc, yrel⟩, init.2.2.2.2.2.2.2.1, ?_, ?_, sep⟩, top0,
    facts, rfl, ?_⟩⟩
  · exact init.2.2.2.2.2.2.2.2.2.2.1
  · exact Nat.le_trans (Nat.le_add_right _ _) init.2.2.2.2.2.2.2.2.2.2.2.1
  · show native.world = proc.world
    rw [world, core.world]

end BeamcProofs.Top
