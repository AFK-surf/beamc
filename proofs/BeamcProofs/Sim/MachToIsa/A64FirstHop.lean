/-
**The first hop on AArch64**: the native edges of an image's code on `a64LTSR`, as a ranked
simulation into `MachEv` (`RankedSimulationRel`, `BlockCover.sim`), the counterpart of
`X86FirstHop.lean`.

The blocks: a native state `t` and a `MachEv` state `ms`, nothing owed, are a block start when
* `ms` runs and `A64Rel` relates it to `t` (`pendingExit` empty);
* `ms` has returned `w` from the entry function and `t` stands at the return landing `ret` with
  `w` in `x0` and the same memory;
* `ms` faulted and `t` stands at a `brk #0`.

Differences from x86-64: a call does not push (`bl` sets `x30`, `raPush = 0`), so an activation's
entry SP is the caller's SP at the call; the narrow build defers no move (`A64Match`, no pending
move); the return address is not a field of the relation (the `ret` / `xret` edges carry it).
-/
import BeamcProofs.Sim.MachToIsa.NativeLane
import BeamcProofs.Sim.MachToIsa.RetTrapMachEv
import BeamcProofs.Sim.MachToIsa.A64Reds
import BeamcProofs.Sim.MachToIsa.MachEvLocal
import BeamcProofs.Sim.MachToIsa.ExternReloc
import BeamcProofs.Sim.MachToIsa.IsaMachEvRel
import BeamcProofs.Refine.EndsUpTo

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit BlockCover RelSeg RankedSimulationRel)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- **META-RT, code section** on AArch64 (`CodeQuietX86`'s counterpart). -/
def CodeQuietA64 (code : List Std.U8) (abi : EventABI A64St W) : Prop :=
  ∀ s : A64St, s.pc < code.length →
    abi.bifAt s = none ∧ (∀ words t, ¬ abi.gcAt s words t) ∧
    (∀ event world next t, ¬ abi.otherEvent s event world next t) ∧
    (∀ exception, ¬ abi.exitAt s exception) ∧ (∀ value, ¬ abi.returnAt s value) ∧
    ¬ abi.failStopAt s

def OffInMemA64 (prog : Prog) (s : State W) : Prop :=
  ∀ a x, ((s.proc.off a).orElse fun _ => prog.literals a) = some x →
    Memory.words s.m.mem a = some x

def LandingValA64 (mabi : MachEv.Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ w, s.outcome = .returned w → s.proc.pendingExit = none →
    (w ≠ theNonValue → ∃ v, FullRepr (heapView Arch.a64 prog s) w v) ∧
    (w = theNonValue → ctxWord mabi s .excClass ≠ 0 → ∃ e, ExcOf Arch.a64 mabi prog s e)

def GhostSubA64 (prog : Prog) (ms : State W) (s : A64St) : Prop :=
  ∀ a x, (heapView Arch.a64 prog ms).stable a = some x → Memory.words s.mem a = some x

theorem ghostSubA64_of {prog : Prog} {ms : State W} {s : A64St} (off : OffInMemA64 prog ms)
    (mem : s.mem = ms.m.mem) : GhostSubA64 prog ms s := by
  intro a x h
  rw [mem]
  unfold heapView at h
  simp only at h
  split at h
  · exact h
  · exact off a x h

/-- **META-RT / META-LOAD, return landing** on AArch64 (`ReturnLandingX86`'s counterpart, the
result in `x0`). -/
structure ReturnLandingA64 (code : List Std.U8) (abi : EventABI A64St W) (mabi : MachEv.Abi)
    (prog : Prog) (ret : Nat) : Prop where
  outside : code.length ≤ ret
  notThunk : ∀ off, ret ≠ externPc off
  noBif : ∀ s : A64St, s.pc = ret → abi.bifAt s = none
  noGc : ∀ s : A64St, s.pc = ret → ∀ words t, ¬ abi.gcAt s words t
  noOther : ∀ s : A64St, s.pc = ret → ∀ event world next t, ¬ abi.otherEvent s event world next t
  done : ∀ s : A64St, s.pc = ret → (∃ value, abi.returnAt s value) ∨ (∃ e, abi.exitAt s e)
  nonValue : ∀ (s : A64St) value, abi.returnAt s value → s.x 0 ≠ theNonValue
  repr : ∀ (ms : State W) (s : A64St) value, abi.returnAt s value → GhostSubA64 prog ms s →
    ∀ value', FullRepr (heapView Arch.a64 prog ms) (s.x 0) value' → value' = value
  exitSound : ∀ (ms : State W) (s : A64St) e, abi.exitAt s e → GhostSubA64 prog ms s →
    ms.outcome = .returned (s.x 0) → ms.proc.pendingExit = none →
    s.x 0 = theNonValue ∧
      ((ctxWord mabi ms .excClass ≠ 0 ∧ ∀ e', ExcOf Arch.a64 mabi prog ms e' → e'.strip = e.strip) ∨
        (ctxWord mabi ms .excClass = 0 ∧ e = exitOf normalReason))

/-- No `a64LTSR` step from outside the text. -/
theorem a64LTSR_no_step_outside {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    {e : Option Obs} (outside : code.length ≤ s.pc) : ¬ (a64LTSR code relocs).step s e s' := by
  have none32 : fetch32 code s.pc = none := by
    unfold fetch32
    rw [List.getElem?_eq_none (by omega)]
  rintro ⟨-, ⟨⟨-, w, hw, -⟩, -⟩ | ⟨-, -, -, w, i, hw, -⟩⟩ <;> rw [none32] at hw <;> cases hw

/-- No `a64LTSR` step at a `brk #0`. -/
theorem a64LTSR_no_step_brk {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    {e : Option Obs} (hc : CodeAt code s.pc [encode.aarch64.BRK0.bv]) :
    ¬ (a64LTSR code relocs).step s e s' := by
  rintro ⟨-, ⟨⟨-, w, hw, hb⟩, -⟩ | ⟨-, -, hstep⟩⟩
  · rw [codeAt_head hc] at hw
    cases hw
    exact absurd hb (by simp [encode.aarch64.BRK0])
  · exact a64_trap_stuck hc none s' hstep

/-- **The first-hop relation on AArch64, narrow build**: matched at the function's op addresses
(no deferred move), `ctx` / stack bounds / `Separated`. -/
structure A64Rel (abi : Abi) (prog : Prog) (ms : State W) (x : A64St) : Prop where
  match_ : A64Match (opAddrOf prog ms.func) ms.m x
  ctx : ms.m.regs Arch.a64.ctxReg = ms.proc.ctxAddr
  stackLo : ms.stackLo.toNat ≤ (ms.m.regs Arch.a64.spReg).toNat
  stackTop : (ms.m.regs Arch.a64.spReg).toNat ≤ ms.stackTop.toNat
  sep : Separated Arch.a64 abi ms

/-- The relation after a step that may move SP inside the stack. -/
theorem A64Rel.moveSp {mabi : Abi} {prog : Prog} {ms : State W} {x x' : A64St}
    {m' : MState} (rel : A64Rel mabi prog ms x)
    (matched : A64Match (opAddrOf prog ms.func) m' x')
    (keep : ∀ r, r = 26 ∨ r = 28 → m'.regs r = ms.m.regs r)
    (lo : ms.stackLo.toNat ≤ (m'.regs 31).toNat) (hi : (m'.regs 31).toNat ≤ ms.stackTop.toNat)
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    A64Rel mabi prog { ms with m := m' } x' := by
  have heap : m'.regs 26 = ms.m.regs 26 := keep 26 (Or.inl rfl)
  have ctx : m'.regs 28 = ms.m.regs 28 := keep 28 (Or.inr rfl)
  obtain ⟨_, hctx, -, -, sepOld⟩ := rel
  refine ⟨matched, ?_, lo, hi, ?_⟩
  · show m'.regs 28 = _; rw [ctx]; exact hctx
  · have hw : ctxWord mabi { ms with m := m' } .heapLimit = ctxWord mabi ms .heapLimit := heapLimit
    unfold Separated at sepOld ⊢
    rw [hw]
    refine ⟨?_, sepOld.2.1, sepOld.2.2⟩
    show (m'.regs 26).toNat ≤ (ctxWord mabi ms .heapLimit).toNat
    rw [heap]; exact sepOld.1

/-- The relation after a step that keeps SP, the heap and `ctx` registers and the heap limit. -/
theorem A64Rel.keep {mabi : Abi} {prog : Prog} {ms : State W} {x x' : A64St}
    {m' : MState} (rel : A64Rel mabi prog ms x)
    (matched : A64Match (opAddrOf prog ms.func) m' x')
    (keep : ∀ r, r = 31 ∨ r = 26 ∨ r = 28 → m'.regs r = ms.m.regs r)
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    A64Rel mabi prog { ms with m := m' } x' := by
  have sp : m'.regs 31 = ms.m.regs 31 := keep 31 (Or.inl rfl)
  exact rel.moveSp matched (fun r h => keep r (Or.inr h)) (by rw [sp]; exact rel.stackLo)
    (by rw [sp]; exact rel.stackTop) heapLimit

/-- The entry SP of the current activation (AArch64). -/
def actSpA64 (bootSp : BitVec 64) : List MachFrame → BitVec 64
  | [] => bootSp
  | fr :: _ => fr.sp

/-- **The caller chain on AArch64**: a call does not push, so each ghost frame's entry SP is its
caller's SP at the call (the caller's activation entry SP less its frame: calls run with the frame
up), 16-aligned and inside the stack. -/
def FrameChainA64 (dep : Nat → Nat → Bool) (prog : Prog) (top bootSp : BitVec 64) :
    List MachFrame → Prop
  | [] => True
  | fr :: rest => fr.sp.toNat + prog.frameSize fr.func = (actSpA64 bootSp rest).toNat ∧
      dep fr.func fr.retOp = true ∧ fr.sp.toNat ≤ top.toNat ∧ fr.sp.toNat % 16 = 0 ∧
      FrameChainA64 dep prog top bootSp rest

theorem actSpA64_le {dep : Nat → Nat → Bool} {prog : Prog} {top b : BitVec 64}
    (hi : b.toNat ≤ top.toNat) : ∀ frames, FrameChainA64 dep prog top b frames →
      (actSpA64 b frames).toNat ≤ top.toNat
  | [], _ => hi
  | _ :: _, ⟨_, _, h, _⟩ => h

/-- **The activation's SP shape on AArch64** (`TopRet`'s counterpart): the boot SP above the stack
guard and inside the stack, the caller chain, the frame's room where it is up, and SP the
activation's entry SP less the frame where the depth table says it is up. -/
def TopRetA64 (mabi : Abi) (dep : Nat → Nat → Bool) (prog : Prog) (ms : State W) : Prop :=
  ∃ bootSp : BitVec 64,
    ms.stackLo.toNat + mabi.stackGuard ≤ bootSp.toNat ∧ bootSp.toNat ≤ ms.stackTop.toNat ∧
    FrameChainA64 dep prog ms.stackTop bootSp ms.frames ∧
    (dep ms.func ms.m.pc = true →
      ms.stackLo.toNat + prog.frameSize ms.func ≤ (actSpA64 bootSp ms.frames).toNat) ∧
    ms.m.regs 31 =
      (if dep ms.func ms.m.pc then actSpA64 bootSp ms.frames - BitVec.ofNat 64 (prog.frameSize ms.func)
        else actSpA64 bootSp ms.frames)

theorem TopRetA64.keepSp {mabi : Abi} {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W}
    {m' : MState} (top : TopRetA64 mabi dep prog ms) (sp : m'.regs 31 = ms.m.regs 31)
    (depth : dep ms.func m'.pc = dep ms.func ms.m.pc) :
    TopRetA64 mabi dep prog { ms with m := m' } := by
  obtain ⟨b, lo, hi, ch, room, hsp⟩ := top
  exact ⟨b, lo, hi, ch, fun h => room (by rw [← depth]; exact h),
    by show m'.regs 31 = if dep ms.func m'.pc then _ else _; rw [sp, depth]; exact hsp⟩

/-- The block-start facts on AArch64: constants loaded, the frame entered where it is up, SP
16-aligned (`Init`, AAPCS64). -/
def TopFactsA64 (dep : Nat → Nat → Bool) (prog : Prog) (ms : State W) : Prop :=
  ms.m.env = prog.consts ms.func ∧ (dep ms.func ms.m.pc = true → ms.entered = true) ∧
    (ms.m.regs 31).toNat % 16 = 0

theorem TopFactsA64.keep {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W} {m' : MState}
    (facts : TopFactsA64 dep prog ms) (env : m'.env = ms.m.env) (sp : m'.regs 31 = ms.m.regs 31)
    (depth : dep ms.func m'.pc = dep ms.func ms.m.pc) :
    TopFactsA64 dep prog { ms with m := m' } := by
  obtain ⟨henv, hent, hal⟩ := facts
  refine ⟨?_, fun h => hent (by rw [← depth]; exact h), ?_⟩
  · show m'.env = _; rw [env]; exact henv
  · show (m'.regs 31).toNat % 16 = 0; rw [sp]; exact hal

/-- `a64LTSR` is deterministic at a state that is no external branch and not the NaN case. -/
theorem a64LTSR_det_of {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    (ne : ¬ A64ExternAt code relocs s.pc) (nn : ¬ A64NanSelfAt code s) :
    ∀ e₁ e₂ u₁ u₂, (a64LTSR code relocs).step s e₁ u₁ → (a64LTSR code relocs).step s e₂ u₂ →
      u₁ = u₂ := by
  rintro e₁ e₂ u₁ u₂ ⟨-, ⟨ext, -⟩ | ⟨-, -, h₁⟩⟩ ⟨-, ⟨ext', -⟩ | ⟨-, -, h₂⟩⟩
  · exact absurd ext ne
  · exact absurd ext ne
  · exact absurd ext' ne
  · exact a64_step_det h₁ h₂ nn

/-- The words `[lo, hi)` where the instruction edge is the only native edge (AArch64). -/
def A64PlainZone (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (lo hi : Nat) : Prop :=
  hi ≤ code.length ∧ ∀ p, lo ≤ p → p < hi →
    costs p = none ∧ ¬ A64ExternAt code relocs p ∧ NoRelocIn relocs p 4

/-- A forced quiet step in front of a lane (any machine). -/
theorem lane_quietCons_gen {World : Type} {I : LTS} {abi : EventABI I.St World}
    {runtime : Runtime World} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {n : Nat} {s s' : I.St} {u : EventState I.St World} {world : World}
    (here : QuietPoint I abi reds costs s) (first : I.step s none s')
    (rest : Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨s', world⟩ u) :
    Lane (EventEdge I abi runtime reds costs) (EventFinal abi) (n + 1) ⟨s, world⟩ u := by
  refine .succ (fun _ _ => here.not_final) (fun _ _ stepped => (here.edge stepped).1) ?_
    ⟨[], ⟨s', world⟩, .instruction here.noSite first⟩
  intro out v stepped
  obtain ⟨_, sameWorld, step⟩ := here.edge stepped
  have same : v.cpu = s' := here.det _ _ _ _ step first
  obtain ⟨cpu, w⟩ := v
  simp only at sameWorld same
  subst sameWorld same
  exact rest

/-- A quiet run, then one more quiet step, in front of a lane (any machine). -/
theorem lane_append_quiet_gen {World : Type} {I : LTS} {abi : EventABI I.St World}
    {runtime : Runtime World} {reds : RedsBackend I.St} {costs : Nat → Option Nat}
    {n : Nat} {u y : I.St} {v : EventState I.St World} {w : World}
    (qu : QuietPoint I abi reds costs u) (last : I.step u none y)
    (lane : Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨y, w⟩ v) :
    ∀ {k : Nat} {x : I.St}, QuietN I abi reds costs k x u →
      Lane (EventEdge I abi runtime reds costs) (EventFinal abi) (k + 1 + n) ⟨x, w⟩ v
  | _, _, .zero _ => by
    have := lane_quietCons_gen (runtime := runtime) qu last lane
    rwa [show 0 + 1 + n = n + 1 by omega]
  | _, _, .succ (n := k') here st rest => by
    have := lane_quietCons_gen (runtime := runtime) here st (lane_append_quiet_gen qu last lane rest)
    rwa [show k' + 1 + 1 + n = k' + 1 + n + 1 by omega]

section Blocks

variable (code : List Std.U8) (relocs : List Reloc) (abi : EventABI A64St W)
  (runtime : Runtime W) (reds : RedsBackend A64St) (costs : Nat → Option Nat) (mabi : Abi)
  (prog : Prog) (tbl : AbiTable W) (ret : Nat) (dep : Nat → Nat → Bool)
  (start : Nat → Nat → Bool)

/-- The native edges of the code on the relocation-aware AArch64 machine. -/
abbrev A64Edge := EventEdge (a64LTSR code relocs) abi runtime reds costs

/-- The block starts of the AArch64 first hop. The last kind is a running state ahead of its
block start: words in a plain zone that run within themselves to a related state (the reloads after
a runtime call's `bl`, which the runtime returns to: THUNK-RETURN-A64). -/
def A64Block (t : EventState A64St W) (ms : State W) (owed : Trace) : Prop :=
  owed = [] ∧
  ((ms.outcome = .running ∧ ms.proc.pendingExit = none ∧
      A64Rel mabi prog ms t.cpu ∧ TopRetA64 mabi dep prog ms ∧ TopFactsA64 dep prog ms ∧
      start ms.func ms.m.pc = true ∧ t.world = ms.proc.world) ∨
   (∃ w, ms.outcome = .returned w ∧ ms.proc.pendingExit = none ∧ t.cpu.pc = ret ∧
      t.cpu.x 0 = w ∧ t.cpu.mem = ms.m.mem) ∨
   (ms.outcome = .fault ∧ CodeAt code t.cpu.pc [encode.aarch64.BRK0.bv]) ∨
   (ms.outcome = .running ∧ ms.proc.pendingExit = none ∧ TopRetA64 mabi dep prog ms ∧
      TopFactsA64 dep prog ms ∧ start ms.func ms.m.pc = true ∧ t.world = ms.proc.world ∧
      A64PlainZone code relocs costs t.cpu.pc (opAddrOf prog ms.func ms.m.pc) ∧
      ∃ y, RunWithin (a64LTS code) A64St.pc t.cpu.pc (opAddrOf prog ms.func ms.m.pc) t.cpu y ∧
        A64Rel mabi prog ms y))

abbrev A64Exit (ms : State W) (u : EventState A64St W) : Prop :=
  BlockExit (A64Edge code relocs abi runtime reds costs) (EventFinal abi)
    (fun u => abi.failStopAt u.cpu)
    (MachEvStep Arch.a64 mabi prog tbl runtime)
    (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
    (fun ms => ms.outcome = .fault) (A64Block code relocs costs mabi prog ret dep start) ms [] u

variable {code relocs abi runtime reds costs mabi prog tbl ret dep start}

/-- **The return landing is a terminal block** (AArch64). -/
theorem returned_exitA64 (land : ReturnLandingA64 code abi mabi prog ret)
    (pcOf : ∀ s, reds.pc s = s.pc)
    (noSite : costs ret = none) {t : EventState A64St W} {ms : State W} {w : BitVec 64}
    (off : OffInMemA64 prog ms) (lval : LandingValA64 mabi prog ms)
    (returned : ms.outcome = .returned w) (pending : ms.proc.pendingExit = none)
    (atRet : t.cpu.pc = ret) (rx : t.cpu.x 0 = w) (mem : t.cpu.mem = ms.m.mem) :
    A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms t := by
  obtain ⟨cpu, world⟩ := t
  simp only at atRet rx mem
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl (.inr (.inl ?_))⟩
  · exfalso
    have stepped : EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨cpu, world⟩ out v :=
      stepped
    cases stepped with
    | instruction _ step => exact a64LTSR_no_step_outside (by rw [atRet]; exact land.outside) step
    | reduction site _ => rw [pcOf, atRet, noSite] at site; cases site
    | «bif» at_ _ _ _ => rw [land.noBif _ atRet] at at_; cases at_
    | gc at_ => exact land.noGc _ atRet _ _ at_
    | observable _ at_ => exact land.noOther _ atRet _ _ _ _ at_
  · cases ended with
    | @exited e at_ =>
      obtain ⟨nv, uncaught | normal⟩ :=
        land.exitSound ms cpu e at_ (ghostSubA64_of off mem) (by rw [rx]; exact returned) pending
      · obtain ⟨e', exc'⟩ := (lval w returned pending).2 (by rw [← rx, nv]) uncaught.1
        have he := uncaught.2 e' exc'
        exact ⟨0, [], ms, [.evExit e], .nil ms,
          ⟨[.evExit e'], .exited e',
            MachEv.Ends.uncaught (by rw [returned, ← rx, nv]) pending uncaught.1 exc',
            by simp only [List.map_cons, List.map_nil, Event.strip, he],
            by simp only [Final.strip, he]⟩, rfl⟩
      · obtain ⟨zero, rfl⟩ := normal
        exact ⟨0, [], ms, _, .nil ms,
          BeamcProofs.Top.EndsUpTo.exact
            (MachEv.Ends.nonValueNormal (by rw [returned, ← rx, nv]) pending zero), rfl⟩
    | @returned value at_ =>
      have nv : w ≠ theNonValue := by rw [← rx]; exact land.nonValue cpu value at_
      obtain ⟨v', r'⟩ := (lval w returned pending).1 nv
      obtain rfl := land.repr ms cpu value at_ (ghostSubA64_of off mem) v' (by rw [rx]; exact r')
      exact ⟨0, [], ms, [.evReturn v'], .nil ms,
        BeamcProofs.Top.EndsUpTo.exact (MachEv.Ends.returned returned pending r'), rfl⟩
  · rcases land.done cpu atRet with ⟨value, returns⟩ | ⟨e, exits⟩
    · exact ⟨_, _, EventFinal.returned (s := ⟨cpu, world⟩) returns⟩
    · exact ⟨_, _, EventFinal.exited (s := ⟨cpu, world⟩) exits⟩

theorem CodeAt.lt_length {code : List Std.U8} {pc : Nat} {w : BitVec 32} {ws : List (BitVec 32)}
    (h : CodeAt code pc (w :: ws)) : pc < code.length := by
  obtain ⟨pre, post, rfl, hpre⟩ := h
  simp [le32]; omega

/-- **A `brk #0` after a `Trap` is a terminal block** (AArch64). -/
theorem fault_exitA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none)
    {t : EventState A64St W} {ms : State W} (faulted : ms.outcome = .fault)
    (brk : CodeAt code t.cpu.pc [encode.aarch64.BRK0.bv]) :
    A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms t := by
  obtain ⟨cpu, world⟩ := t
  simp only at brk
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet cpu brk.lt_length
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inr ⟨0, [], ms, .nil ms, faulted⟩⟩
  · exfalso
    have stepped : EventEdge (a64LTSR code relocs) abi runtime reds costs ⟨cpu, world⟩ out v :=
      stepped
    cases stepped with
    | instruction _ step => exact a64LTSR_no_step_brk brk step
    | reduction site _ => rw [pcOf, trapNoSite _ brk] at site; cases site
    | «bif» at_ _ _ _ => rw [noBif] at at_; cases at_
    | gc at_ => exact noGc _ _ at_
    | observable _ at_ => exact noOther _ _ _ _ at_
  · exfalso
    cases ended with
    | exited at_ => exact noExit _ at_
    | returned at_ => exact noReturn _ at_

/-- **A run inside a plain zone is quiet** (AArch64). -/
theorem quiet_of_runWithinA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {lo hi : Nat} (zone : A64PlainZone code relocs costs lo hi) {x y : (a64LTS code).St}
    (run : RunWithin (a64LTS code) A64St.pc lo hi x y) :
    x = y ∨ ∃ n u, QuietN (a64LTSR code relocs) abi reds costs n x u ∧
      QuietPoint (a64LTSR code relocs) abi reds costs u ∧ (a64LTSR code relocs).step u none y := by
  induction run with
  | refl s => exact Or.inl rfl
  | @step s s1 s' hlo hhi hstep hdet _ ih =>
    obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 _ hlo hhi
    obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s (by
      have := zone.1; exact Nat.lt_of_lt_of_le hhi this)
    have stepR : (a64LTSR code relocs).step s none s1 := a64LTSR_step_of notExtern noReloc hstep
    have back : ∀ e u, (a64LTSR code relocs).step s e u → u = s1 := by
      rintro e u ⟨rfl, ⟨ext, -⟩ | ⟨-, -, hx⟩⟩
      · exact absurd ext notExtern
      · exact hdet none u hx
    have here : QuietPoint (a64LTSR code relocs) abi reds costs s :=
      ⟨by rw [pcOf s]; exact noSite, noBif, noGc, noOther, noExit, noReturn,
        fun _ _ _ _ h₁ h₂ => by rw [back _ _ h₁, back _ _ h₂]⟩
    rcases ih with rfl | ⟨n, u, qrun, qu, last⟩
    · exact Or.inr ⟨0, s, QuietN.zero (I := a64LTSR code relocs) (abi := abi) (reds := reds)
        (costs := costs) s, here, stepR⟩
    · exact Or.inr ⟨n + 1, u, .succ here stepR qrun, qu, last⟩

/-- **A local op** on AArch64 (narrow: no deferred move): its words run inside the op's bytes to
the op's result; the run is the block (lane, then the exit), or the op has no bytes and the native
state is already the next block start. -/
theorem local_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ops : List mach.MachOp} {own : Nat → Prop} {x : A64St} {ms : State W} {m' : MState}
    {world : W} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : world = ms.proc.world) (rel : A64Rel mabi prog ms x)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : A64LocalLayout ops code (opAddrOf prog ms.func) (fun _ => none) own)
    (owned : own ms.m.pc)
    (mstep : MachStep ops ms.m m') (top' : TopRetA64 mabi dep prog { ms with m := m' })
    (facts' : TopFactsA64 dep prog { ms with m := m' }) (start' : start ms.func m'.pc = true)
    (zone : A64PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (keep : ∀ r, r = 31 ∨ r = 26 ∨ r = 28 → m'.regs r = ms.m.regs r)
    (heapLimit : HeapLimitKept mabi ms m') :
    (∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
        A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u) ∨
      A64Match (opAddrOf prog ms.func) m' x := by
  have matched0 : A64FusedMatch (opAddrOf prog ms.func) (fun _ => none) ms.m x :=
    (a64_fused_match_boundary rfl).mpr rel.match_
  obtain ⟨y, run, matched, edge⟩ := a64_local_machEv (arch := Arch.a64) (abi := mabi)
    (tbl := tbl) (runtime := runtime) running fn layout owned matched0 mstep heapLimit
  have matched' : A64Match (opAddrOf prog ms.func) m' y := (a64_fused_match_boundary rfl).mp matched
  have block : A64Block code relocs costs mabi prog ret dep start ⟨y, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel.keep matched' keep heapLimit, top', facts', start', hw⟩⟩
  rcases quiet_of_runWithinA64 quiet pcOf zone run with rfl | ⟨n, u, qrun, here, last⟩
  · exact Or.inr matched'
  · exact Or.inl ⟨n, ⟨u, world⟩, exit_of_quiet (runtime := runtime)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block⟩

variable (code relocs abi runtime reds costs mabi prog tbl ret dep start) in
/-- What the running blocks must supply on AArch64. -/
def RunningPlanA64 (inv : State W → Prop) : Prop :=
  ∀ {t : EventState A64St W} {ms : State W}, ms.outcome = .running →
    ms.proc.pendingExit = none → A64Rel mabi prog ms t.cpu →
    TopRetA64 mabi dep prog ms → TopFactsA64 dep prog ms → start ms.func ms.m.pc = true →
    t.world = ms.proc.world → inv ms → Guard Arch.a64 mabi prog tbl ms →
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u

/-- **The blocks of the AArch64 first hop cover the code.** -/
def a64Cover (inv : State W → Prop)
    (closed : ∀ {a tr b}, inv a → MachEvStep Arch.a64 mabi prog tbl runtime a tr b → inv b)
    (running : RunningPlanA64 code relocs abi runtime reds costs mabi prog tbl ret dep start inv)
    (quiet : CodeQuietA64 code abi) (land : ReturnLandingA64 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.a64 mabi prog tbl ms →
      OffInMemA64 prog ms ∧ LandingValA64 mabi prog ms)
    (pcOf : ∀ s, reds.pc s = s.pc) (noSite : costs ret = none)
    (trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none) :
    BlockCover (A64Edge code relocs abi runtime reds costs) (EventFinal abi)
      (fun u => abi.failStopAt u.cpu) (MachEvStep Arch.a64 mabi prog tbl runtime)
      (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (fun ms => ms.outcome = .fault) (Guard Arch.a64 mabi prog tbl) where
  Block t ms owed := A64Block code relocs costs mabi prog ret dep start t ms owed ∧ inv ms
  plan := by
    rintro t ms owed ⟨⟨rfl, runs | ⟨w, returned, pending, atRet, rx, mem⟩ | ⟨faulted, brk⟩ |
      ⟨outcome, pending, top, facts, starts, hw, zone, y, run, related⟩⟩, hinv⟩ guarded
    · obtain ⟨outcome, pending, related, top, facts, starts, hw⟩ := runs
      obtain ⟨n, u, lane, exit⟩ := running outcome pending related top facts starts hw hinv guarded
      exact ⟨n, u, lane, exit.withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv⟩
    · exact ⟨0, t, .zero t,
        (returned_exitA64 land pcOf noSite (landOk guarded).1 (landOk guarded).2 returned pending
          atRet rx mem).withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv⟩
    · exact ⟨0, t, .zero t, (fault_exitA64 quiet pcOf trapNoSite faulted brk).withInv (inv := inv)
        (fun _ _ _ ha e => closed ha e) hinv⟩
    · obtain ⟨x, world⟩ := t
      obtain ⟨n, u, lane, exit⟩ := running (t := ⟨y, world⟩) outcome pending related top facts starts
        hw hinv guarded
      have exit' := exit.withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv
      rcases quiet_of_runWithinA64 quiet pcOf zone run with h | ⟨k, u', qrun, qu, last⟩
      · simp only at h; subst h
        exact ⟨n, u, lane, exit'⟩
      · exact ⟨k + 1 + n, u, lane_append_quiet_gen qu last lane qrun, exit'⟩
  realize := by
    rintro t ms owed ⟨⟨rfl, -⟩, -⟩ _ nonempty
    exact absurd rfl nonempty

/-- **The first hop on AArch64**: the ranked simulation of the blocks. -/
noncomputable def a64FirstHop (inv : State W → Prop)
    (closed : ∀ {a tr b}, inv a → MachEvStep Arch.a64 mabi prog tbl runtime a tr b → inv b)
    (running : RunningPlanA64 code relocs abi runtime reds costs mabi prog tbl ret dep start inv)
    (quiet : CodeQuietA64 code abi) (land : ReturnLandingA64 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, Guard Arch.a64 mabi prog tbl ms →
      OffInMemA64 prog ms ∧ LandingValA64 mabi prog ms)
    (pcOf : ∀ s, reds.pc s = s.pc) (noSite : costs ret = none)
    (trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none) :
    RankedSimulationRel (A64Edge code relocs abi runtime reds costs) (EventFinal abi)
      (MachEvStep Arch.a64 mabi prog tbl runtime)
      (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Guard Arch.a64 mabi prog tbl) :=
  (a64Cover inv closed running quiet land landOk pcOf noSite trapNoSite).sim

end Blocks

end BeamcProofs.Sim
