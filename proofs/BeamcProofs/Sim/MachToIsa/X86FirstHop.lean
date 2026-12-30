/-
**The first hop on x86-64 (B4)**: the native edges of an image's code on `x86LTSR`, as a ranked
simulation into `MachEv` (`RankedSimulationRel`, `BlockCover.sim`).

The blocks: a native state `t` and a `MachEv` state `ms`, nothing owed, are a block start when
* `ms` runs and `IsaMachEvRelX86` relates it to `t` (`pendingExit` empty);
* `ms` has returned `w` from the entry function and `t` stands at the return landing `ret` with
  `w` in `rax` and the same memory;
* `ms` faulted and `t` stands at a `ud2`.

The two terminal blocks are proved here from the runtime model's premises (`CodeQuietX86`,
`ReturnLandingX86`, V5's wording; their home is `Top/Pipeline.lean`). A running block's lane and
exit (`RunningPlan`) come from the op at `ms`'s pc: the local ops (`MachEvLocal`), the reduction
group, Front B's frame / ret / trap edges and the runtime-call edges.
-/
import BeamcProofs.Sim.MachEvLanding
import BeamcProofs.Sim.MachToIsa.NativeLane
import BeamcProofs.Sim.MachToIsa.F0EdgesX86
import BeamcProofs.Sim.MachToIsa.X86Reds
import BeamcProofs.Sim.MachToIsa.MachEvLocal
import BeamcProofs.Refine.EndsUpTo
import BeamcProofs.Sim.MachToIsa.ExternRelocPrefix

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit BlockCover RelSeg RankedSimulationRel)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {W : Type}

/-- **META-RT, code section** (B4 local form of V5's `NativeModel.CodeQuiet`): inside the text the
runtime model declares no event, no exit or return, and no fail-stop: a `ud2` (after `Trap`) is a
stuck native state, excluded not by the conclusion's fail-stop clause but by the first hop's local
progress antecedent `NoFaultAhead` (lead ruling 12-11 08:56, option (ii)). -/
def CodeQuietX86 (code : List Std.U8) (abi : EventABI X86St W) : Prop :=
  ∀ s : X86St, s.pc < code.length →
    abi.bifAt s = none ∧ (∀ words t, ¬ abi.gcAt s words t) ∧
    (∀ event world next t, ¬ abi.otherEvent s event world next t) ∧
    (∀ exception, ¬ abi.exitAt s exception) ∧ (∀ value, ¬ abi.returnAt s value) ∧
    ¬ abi.failStopAt s ∧ ∀ world e, ¬ abi.envEndAt s world e

/-- **`MachEv` heap outside the young generation is in machine memory** (WIP local form of the
`MachEv.Guard` conjunct `OffInMem`, lead ruling 12-11 10:53 (A); owner V2): the runtime keeps the
old generation, `HeapFrag`, message fragments and the constant area in process memory. -/
def OffInMemX86 (prog : Prog) (s : State W) : Prop :=
  ∀ a x, ((s.proc.off a).orElse fun _ => prog.literals a) = some x →
    Memory.words s.m.mem a = some x

/-- **A returned `MachEv` state's result is representable in its own view** (WIP local form of the
`MachEv.Guard` conjunct `LandingVal`; owner V2, second hop). -/
abbrev LandingValX86 (mabi : MachEv.Abi) (prog : Prog) (s : State W) : Prop :=
  LandingVal Arch.x86 mabi prog s

/-- **The ghost view is a sub-view of the native memory** (B4 local form of V5's `GhostSub`, Q2 r3):
every stable word the `MachEv` state's view reads is the native memory's word. -/
def GhostSubX86 (prog : Prog) (ms : State W) (s : X86St) : Prop :=
  ∀ a x, (heapView Arch.x86 prog ms).stable a = some x → Memory.words s.mem a = some x

theorem ghostSub_of {prog : Prog} {ms : State W} {s : X86St} (off : OffInMemX86 prog ms)
    (mem : s.mem = ms.m.mem) : GhostSubX86 prog ms s := by
  intro a x h
  rw [mem]
  unfold heapView at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact h
    · exact off a x h

/-- **META-RT / META-LOAD, return landing** (B4 local form of V5's `NativeModel.ReturnLanding`,
r3 after B3's vacuity counterexample, lead ruling 12-11 10:53): the landing `ret` lies outside the
text and every thunk address; there the model's only events are the return and the exit. At the
landing the runtime returns or exits (`done`, `scheduler.rs` `exit_reason_at_exit`). Soundness is
stated in uniqueness form against every `MachEv` state whose view is a sub-view of the native memory
(`GhostSubX86`), so that a faithful runtime (decoding `rax` from its memory) satisfies it: a value
`rax` represents in such a view is the returned one (`repr`); an exit of such a state that returned
`rax` with no pending exit is `THE_NON_VALUE`'s: the recorded exception (class word not `0`, unique
among the exceptions `ctx` records in the view) or `exit(normal)` (`exitSound`). -/
structure ReturnLandingX86 (code : List Std.U8) (abi : EventABI X86St W) (mabi : MachEv.Abi)
    (prog : Prog) (ret : Nat) : Prop where
  outside : code.length ≤ ret
  notThunk : ∀ off, ret ≠ externPc off
  noBif : ∀ s : X86St, s.pc = ret → abi.bifAt s = none
  noGc : ∀ s : X86St, s.pc = ret → ∀ words t, ¬ abi.gcAt s words t
  noOther : ∀ s : X86St, s.pc = ret → ∀ event world next t, ¬ abi.otherEvent s event world next t
  /-- Used by the landing's progress: at the landing the runtime returns some value, exits, or ends
  the process with an exit signal it has fetched (`SCOPE-LANDING-PENDING`). -/
  done : ∀ (s : X86St) (world : W), s.pc = ret → (∃ value, abi.returnAt s value) ∨ (∃ e, abi.exitAt s e) ∨
    abi.envEndAt s world .killed
  /-- Used by `finished`: the runtime never returns `THE_NON_VALUE` (it is no term). -/
  nonValue : ∀ (s : X86St) value, abi.returnAt s value → s.r 0 ≠ theNonValue
  /-- Used by `finished`: a value `rax` represents in a sub-view is the returned one. -/
  repr : ∀ (ms : State W) (s : X86St) value, abi.returnAt s value → GhostSubX86 prog ms s →
    MachEv.BinsInMem ms → s.mem = ms.m.mem → s.r 15 = ms.proc.ctxAddr → ms.outcome = .returned (s.r 0) →
    ∀ value', FullRepr (heapView Arch.x86 prog ms) (s.r 0) value' → value' = value
  /-- Used by `finished`: an exit at the landing of a sub-view state that returned `rax` with no
  pending exit is `THE_NON_VALUE`'s: the recorded exception (class word not `0`) or
  `exit(normal)`. -/
  exitSound : ∀ (ms : State W) (s : X86St) e, abi.exitAt s e → GhostSubX86 prog ms s →
    MachEv.BinsInMem ms → s.mem = ms.m.mem → s.r 15 = ms.proc.ctxAddr →
    ms.outcome = .returned (s.r 0) → ms.proc.pendingExit = none →
    s.r 0 = theNonValue ∧
      ((ctxWord mabi ms .excClass ≠ 0 ∧ ∀ e', ExcOf Arch.x86 mabi prog ms e' → e'.strip = e.strip) ∨
        (ctxWord mabi ms .excClass = 0 ∧ e = exitOf normalReason))

/-- No `x86LTSR` step from outside the text (and outside the thunk addresses' extern sites). -/
theorem x86LTSR_no_step_outside {code : List Std.U8} {relocs : List Reloc} {s s' : X86St}
    {e : Option Obs} (outside : code.length ≤ s.pc) : ¬ (x86LTSR code relocs dataAddr).step s e s' := by
  rintro ⟨-, ⟨⟨-, fits, -⟩, -⟩ | ⟨-, bs, i, at_, decoded, -, -⟩ | ⟨r, a, hl, -⟩⟩
  · omega
  rotate_left
  · obtain ⟨-, -, -, -, hlen, -⟩ := dataLea_decodes hl; omega
  · obtain ⟨pre, post, rfl, hpre⟩ := at_
    cases bs with
    | nil => simp [decodeX86] at decoded
    | cons b rest => simp at outside; omega

/-- No `x86LTSR` step at a `ud2`. -/
theorem x86LTSR_no_step_ud2 {code : List Std.U8} {relocs : List Reloc} {s s' : X86St}
    {e : Option Obs} (hb : X86BytesAt code s.pc [15#u8, 11#u8]) :
    ¬ (x86LTSR code relocs dataAddr).step s e s' := by
  rintro ⟨-, ⟨⟨-, -, h0⟩, -⟩ | ⟨-, bs, i, hb', hd, -, hx⟩ | ⟨r, a, hl, -⟩⟩
  · obtain ⟨pre, post, rfl, hpre⟩ := hb
    have : (pre ++ [15#u8, 11#u8] ++ post)[s.pc]? = some 15#u8 := by rw [← hpre]; simp
    rcases h0 with h0 | h0 <;> rw [this] at h0 <;> cases h0
  rotate_left
  · obtain ⟨-, -, -, -, -, b, hb0, hhi⟩ := dataLea_decodes hl
    obtain ⟨pre, post, rfl, hpre⟩ := hb
    have : (pre ++ [15#u8, 11#u8] ++ post)[s.pc]? = some 15#u8 := by rw [← hpre]; simp
    rw [this, Option.some.injEq] at hb0; subst hb0; revert hhi; decide
  · exact x86_trap_stuck code s hb none s' ⟨rfl, bs, i, hb', hd, hx⟩

theorem X86BytesAt.lt_length {code : List Std.U8} {pc : Nat} {b : Std.U8} {bs : List Std.U8}
    (at_ : X86BytesAt code pc (b :: bs)) : pc < code.length := by
  obtain ⟨pre, post, rfl, hpre⟩ := at_
  simp; omega

/-- The relation after a step of the entry activation that may move SP inside the stack. -/
theorem IsaMachEvRelX86.moveSp {mabi : Abi} {prog : Prog} {ms : State W} {x x' : X86St}
    {m' : MState} (rel : IsaMachEvRelX86 mabi prog ms x)
    (matched : X86Match (opAddrOf prog ms.func) m' x')
    (keep : ∀ r, r = 13 ∨ r = 15 → m'.regs r = ms.m.regs r)
    (lo : ms.stackLo.toNat ≤ (m'.regs 4).toNat) (hi : (m'.regs 4).toNat ≤ ms.stackTop.toNat)
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    IsaMachEvRelX86 mabi prog { ms with m := m' } x' := by
  have heap : m'.regs 13 = ms.m.regs 13 := keep 13 (Or.inl rfl)
  have ctx : m'.regs 15 = ms.m.regs 15 := keep 15 (Or.inr rfl)
  obtain ⟨_, hctx, -, -, sepOld⟩ := rel
  refine ⟨matched, ?_, lo, hi, ?_⟩
  · show m'.regs 15 = _; rw [ctx]; exact hctx
  · have hw : ctxWord mabi { ms with m := m' } .heapLimit = ctxWord mabi ms .heapLimit := heapLimit
    unfold Separated at sepOld ⊢
    rw [hw]
    refine ⟨?_, sepOld.2.1, sepOld.2.2.1, ?_, sepOld.2.2.2.2.1, fun a ha hlim => ?_⟩
    · show (m'.regs 13).toNat ≤ (ctxWord mabi ms .heapLimit).toNat
      rw [heap]; exact sepOld.1
    · show _ ≤ (m'.regs 13).toNat
      rw [heap]; exact sepOld.2.2.2.1
    · show ms.proc.ctxAddrs a = false
      exact sepOld.2.2.2.2.2 a ha hlim

/-- **The heap register after a local step** (`CUT-HEAP-BUMP`): kept, or advanced monotonically
at or below the `ctx` heap limit (what `Separated` asks of it). A strict program keeps it (`PINNED-SAFE`); a CUT program may bump it after an inline
allocation, within the room the heap check gave (`certcheck_mach::heap_bump_ok`), which keeps it
inside the young generation and preserves `ctxAddrs`-clean unallocated `[heapReg, heapLimit)`. -/
def HeapStep (mabi : Abi) (ms : State W) (m' : MState) : Prop :=
  m'.regs 13 = ms.m.regs 13 ∨
    (ms.proc.youngLo.toNat ≤ (m'.regs 13).toNat ∧
      (m'.regs 13).toNat ≤ (ctxWord mabi ms .heapLimit).toNat)

/-- `HeapStep` at every local step from `ms`. -/
def HeapRegOk (mabi : Abi) (prog : Prog) (ms : State W) : Prop :=
  ∀ ops m', prog.funcs[ms.func]? = some ops → MachStep ops ms.m m' → HeapStep mabi ms m'

/-- `moveSp` with the heap register bounded instead of kept (`HeapStep`). -/
theorem IsaMachEvRelX86.moveSpH {mabi : Abi} {prog : Prog} {ms : State W} {x x' : X86St}
    {m' : MState} (rel : IsaMachEvRelX86 mabi prog ms x)
    (matched : X86Match (opAddrOf prog ms.func) m' x')
    (ctx : m'.regs 15 = ms.m.regs 15) (heap : HeapStep mabi ms m')
    (lo : ms.stackLo.toNat ≤ (m'.regs 4).toNat) (hi : (m'.regs 4).toNat ≤ ms.stackTop.toNat)
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    IsaMachEvRelX86 mabi prog { ms with m := m' } x' := by
  obtain ⟨_, hctx, -, -, sepOld⟩ := rel
  refine ⟨matched, ?_, lo, hi, ?_⟩
  · show m'.regs 15 = _; rw [ctx]; exact hctx
  · have hw : ctxWord mabi { ms with m := m' } .heapLimit = ctxWord mabi ms .heapLimit := heapLimit
    unfold Separated at sepOld ⊢
    rw [hw]
    refine ⟨?_, sepOld.2.1, sepOld.2.2.1, ?_, sepOld.2.2.2.2.1, fun a ha hlim => ?_⟩
    · show (m'.regs 13).toNat ≤ (ctxWord mabi ms .heapLimit).toNat
      rcases heap with h | h
      · rw [h]; exact sepOld.1
      · exact h.2
    · show ms.proc.youngLo.toNat ≤ (m'.regs 13).toNat
      rcases heap with h | h
      · rw [h]; exact sepOld.2.2.2.1
      · exact h.1
    · show ms.proc.ctxAddrs a = false
      exact sepOld.2.2.2.2.2 a ha hlim

/-- `keep` with the heap register bounded instead of kept (`HeapStep`). -/
theorem IsaMachEvRelX86.keepH {mabi : Abi} {prog : Prog} {ms : State W} {x x' : X86St}
    {m' : MState} (rel : IsaMachEvRelX86 mabi prog ms x)
    (matched : X86Match (opAddrOf prog ms.func) m' x')
    (keep : ∀ r, r = 4 ∨ r = 15 → m'.regs r = ms.m.regs r) (heap : HeapStep mabi ms m')
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    IsaMachEvRelX86 mabi prog { ms with m := m' } x' := by
  have sp : m'.regs 4 = ms.m.regs 4 := keep 4 (Or.inl rfl)
  exact rel.moveSpH matched (keep 15 (Or.inr rfl)) heap (by rw [sp]; exact rel.stackLo)
    (by rw [sp]; exact rel.stackTop) heapLimit

/-- **The relation after a step that keeps the frame**: a new Mach state `m'` matched at the
same function's op addresses, SP / heap / `ctx` registers and the `ctx` heap limit unchanged, no
ghost frame. -/
theorem IsaMachEvRelX86.keep {mabi : Abi} {prog : Prog} {ms : State W} {x x' : X86St}
    {m' : MState} (rel : IsaMachEvRelX86 mabi prog ms x)
    (matched : X86Match (opAddrOf prog ms.func) m' x')
    (keep : ∀ r, r = 4 ∨ r = 13 ∨ r = 15 → m'.regs r = ms.m.regs r)
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    IsaMachEvRelX86 mabi prog { ms with m := m' } x' := by
  have sp : m'.regs 4 = ms.m.regs 4 := keep 4 (Or.inl rfl)
  exact rel.moveSp matched (fun r h => keep r (Or.inr h)) (by rw [sp]; exact rel.stackLo)
    (by rw [sp]; exact rel.stackTop) heapLimit

/-- The entry SP of the current activation: the boot SP at the top level, else the one the
innermost ghost frame recorded at the call (the callee's SP after the return address push). -/
def actSp (bootSp : BitVec 64) : List MachFrame → BitVec 64
  | [] => bootSp
  | fr :: _ => fr.sp

/-- **The caller chain**: each ghost frame's entry SP is 8 below its caller's SP at the call (the
caller's activation entry SP less its frame: calls run with the frame up), word aligned and inside
the stack. A return restores the caller's `TopRet` from it. -/
def FrameChain (dep : Nat → Nat → Bool) (prog : Prog) (top bootSp : BitVec 64) :
    List MachFrame → Prop
  | [] => True
  | fr :: rest => fr.sp.toNat + 8 + prog.frameSize fr.func = (actSp bootSp rest).toNat ∧
      dep fr.func fr.retOp = true ∧ fr.sp.toNat + 8 ≤ top.toNat ∧ fr.sp.toNat % 8 = 0 ∧
      FrameChain dep prog top bootSp rest

/-- The current activation's entry SP is inside the stack. -/
theorem actSp_le {dep : Nat → Nat → Bool} {prog : Prog} {top b : BitVec 64}
    (hi : b.toNat + 8 ≤ top.toNat) : ∀ frames, FrameChain dep prog top b frames →
      (actSp b frames).toNat + 8 ≤ top.toNat
  | [], _ => hi
  | _ :: _, ⟨_, _, h, _⟩ => h

/-- **The boot SP of the entry activation** (`frames = []`): `bootSp`, inside the stack and at least
the stack guard above its bottom; SP is `bootSp`, or `bootSp` minus the function's frame where the
static depth table `dep` says the frame is up (between `FrameEnter` and `FrameExit`). `MachEv.Init`
gives it at op 0 (with `dep f 0 = false`). The word at `bootSp` (the boot return address) is not
kept here: a local store may reach it for all the first hop knows; the top-level returns read it from
`Guard`'s `RetKept` (lead ruling 12-12 08:53). -/
def TopRet (mabi : Abi) (dep : Nat → Nat → Bool) (prog : Prog) (ms : State W) : Prop :=
  ∃ bootSp : BitVec 64,
    ms.stackLo.toNat + mabi.stackGuard ≤ bootSp.toNat ∧ bootSp.toNat + 8 ≤ ms.stackTop.toNat ∧
    FrameChain dep prog ms.stackTop bootSp ms.frames ∧
    (dep ms.func ms.m.pc = true →
      ms.stackLo.toNat + prog.frameSize ms.func ≤ (actSp bootSp ms.frames).toNat) ∧
    ms.m.regs 4 =
      (if dep ms.func ms.m.pc then actSp bootSp ms.frames - BitVec.ofNat 64 (prog.frameSize ms.func)
        else actSp bootSp ms.frames)

/-- `TopRet` of the entry activation (`frames = []`), in the boot SP. -/
theorem TopRet.flat {mabi : Abi} {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W}
    (top : TopRet mabi dep prog ms) (frames : ms.frames = []) :
    ∃ bootSp : BitVec 64,
      ms.stackLo.toNat + mabi.stackGuard ≤ bootSp.toNat ∧ bootSp.toNat + 8 ≤ ms.stackTop.toNat ∧
      (dep ms.func ms.m.pc = true → ms.stackLo.toNat + prog.frameSize ms.func ≤ bootSp.toNat) ∧
      ms.m.regs 4 =
        (if dep ms.func ms.m.pc then bootSp - BitVec.ofNat 64 (prog.frameSize ms.func) else bootSp) := by
  obtain ⟨b, lo, hi, -, room, hsp⟩ := top
  rw [frames] at hsp room
  exact ⟨b, lo, hi, room, hsp⟩

theorem TopRet.mk0 {mabi : Abi} {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W}
    (frames : ms.frames = []) (bootSp : BitVec 64)
    (lo : ms.stackLo.toNat + mabi.stackGuard ≤ bootSp.toNat)
    (hi : bootSp.toNat + 8 ≤ ms.stackTop.toNat)
    (room : dep ms.func ms.m.pc = true → ms.stackLo.toNat + prog.frameSize ms.func ≤ bootSp.toNat)
    (hsp : ms.m.regs 4 =
      (if dep ms.func ms.m.pc then bootSp - BitVec.ofNat 64 (prog.frameSize ms.func) else bootSp)) :
    TopRet mabi dep prog ms :=
  ⟨bootSp, lo, hi, by rw [frames]; trivial, by rw [frames]; exact room, by rw [frames]; exact hsp⟩

/-- `TopRet` after a step that keeps SP, the memory and the depth. -/
theorem TopRet.keep {mabi : Abi} {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W} {m' : MState}
    (top : TopRet mabi dep prog ms) (sp : m'.regs 4 = ms.m.regs 4) (mem : m'.mem = ms.m.mem)
    (depth : dep ms.func m'.pc = dep ms.func ms.m.pc) :
    TopRet mabi dep prog { ms with m := m' } := by
  obtain ⟨b, lo, hi, ch, room, hsp⟩ := top
  exact ⟨b, lo, hi, ch, fun h => room (by rw [← depth]; exact h),
    by show m'.regs 4 = if dep ms.func m'.pc then _ else _; rw [sp, depth]; exact hsp⟩

/-- `TopRet` after a step that keeps SP and the depth and leaves the boot return slot alone
(`slot`: the word at the boot SP the depth table and SP determine). A store into the frame below
it is such a step. -/
theorem TopRet.slot {mabi : Abi} {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W} {m' : MState}
    (top : TopRet mabi dep prog ms) (sp : m'.regs 4 = ms.m.regs 4)
    (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (slot : ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      m'.mem.read64 b = ms.m.mem.read64 b) :
    TopRet mabi dep prog { ms with m := m' } := by
  obtain ⟨b, lo, hi, ch, room, hsp⟩ := top
  exact ⟨b, lo, hi, ch, fun h => room (by rw [← depth]; exact h),
    by show m'.regs 4 = if dep ms.func m'.pc then _ else _; rw [sp, depth]; exact hsp⟩

/-- **The block-start facts of the entry activation** the runtime-call sites read: the function's
constants are loaded, the frame is entered where the depth table says it is up, and SP is word
aligned. -/
def TopFacts (dep : Nat → Nat → Bool) (prog : Prog) (ms : State W) : Prop :=
  ms.m.env = prog.consts ms.func ∧ (dep ms.func ms.m.pc = true → ms.entered = true) ∧
    (ms.m.regs 4).toNat % 8 = 0

/-- `TopFacts` after a step that keeps the constants, SP and the depth. -/
theorem TopFacts.keep {dep : Nat → Nat → Bool} {prog : Prog} {ms : State W} {m' : MState}
    (facts : TopFacts dep prog ms) (env : m'.env = ms.m.env) (sp : m'.regs 4 = ms.m.regs 4)
    (depth : dep ms.func m'.pc = dep ms.func ms.m.pc) :
    TopFacts dep prog { ms with m := m' } := by
  obtain ⟨henv, hent, hal⟩ := facts
  refine ⟨?_, fun h => hent (by rw [← depth]; exact h), ?_⟩
  · show m'.env = _; rw [env]; exact henv
  · show (m'.regs 4).toNat % 8 = 0; rw [sp]; exact hal

/-- No relocation covers an instruction decoded at `p` that ends by `hi`. An instruction decoded
from a byte inside an op may run past the op into the next op's relocated field (a mid-op byte
`E8` reads five bytes); the first hop never executes such an instruction, since its runs execute
the op's own instructions (`code.take hi`), so the zone only speaks of decodes that end by `hi`. -/
def X86NoRelocBelow (code : List Std.U8) (relocs : List Reloc) (p hi : Nat) : Prop :=
  ∀ bs i, X86BytesAt code p bs → decodeX86 (bs.map (·.bv)) = some i → p + bs.length ≤ hi →
    NoRelocIn relocs p bs.length

/-- **The zone facts a run uses**: no site, no external branch that ends by `hi`, no relocated
instruction that ends by `hi` (a local op's own run, `quiet_of_runWithin`). -/
def X86PlainBody (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (lo hi : Nat) : Prop :=
  hi ≤ code.length ∧ ∀ p, lo ≤ p → p < hi →
    costs p = none ∧ (p + 5 ≤ hi → ¬ X86ExternAt code relocs p) ∧ X86NoRelocBelow code relocs p hi

/-- The pcs `[lo, hi)` of the text where the instruction edge is the only native edge: no
reduction site, no external branch that ends by `hi`, no relocated instruction that ends by `hi`
(`X86NoRelocBelow`); at `lo`, the op's first instruction, no external branch and no relocated
instruction at all (a one-point zone `[a, a + 1)` speaks of the instruction at `a`). -/
def X86PlainZone (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (lo hi : Nat) : Prop :=
  hi ≤ code.length ∧ (¬ X86ExternAt code relocs lo ∧ X86NoRelocAt code relocs lo) ∧
    ∀ p, lo ≤ p → p < hi →
      costs p = none ∧ (p + 5 ≤ hi → ¬ X86ExternAt code relocs p) ∧ X86NoRelocBelow code relocs p hi

section Blocks

variable (code : List Std.U8) (relocs : List Reloc) (dataAddr : String → Option (BitVec 64))
  (abi : EventABI X86St W)
  (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
  (prog : Prog) (tbl : AbiTable W) (ret : Nat) (dep : Nat → Nat → Bool)
  (start : Nat → Nat → Bool)

/-- The native edges of the code on the relocation-aware machine. -/
abbrev X86Edge := EventEdge (x86LTSR code relocs dataAddr) abi runtime reds costs

/-- The block starts of the first hop (nothing is ever owed: every native event is matched by the
`MachEv` edge that emits it). A running block starts only at an op `start` marks: the first op of
a group the encoder emits as one site (a reduction check, a call group, a cold stub) is a start,
the ops inside it are not, since no native state stands for them. -/
def X86Block (t : EventState X86St W) (ms : State W) (owed : Trace) : Prop :=
  owed = [] ∧
  ((ms.outcome = .running ∧ ms.proc.pendingExit = none ∧
      IsaMachEvRelX86 mabi prog ms t.cpu ∧ TopRet mabi dep prog ms ∧ TopFacts dep prog ms ∧
      start ms.func ms.m.pc = true ∧ t.world = ms.proc.world) ∨
   (∃ w, ms.outcome = .returned w ∧ ms.proc.pendingExit = none ∧ t.cpu.pc = ret ∧
      t.cpu.r 0 = w ∧ t.cpu.mem = ms.m.mem ∧ t.cpu.r 15 = ms.proc.ctxAddr ∧
      t.world = ms.proc.world) ∨
   (ms.outcome = .fault ∧ X86BytesAt code t.cpu.pc [15#u8, 11#u8] ∧ t.world = ms.proc.world) ∨
   (ms.outcome = .running ∧ ms.proc.pendingExit = none ∧ TopRet mabi dep prog ms ∧
      TopFacts dep prog ms ∧ start ms.func ms.m.pc = true ∧ t.world = ms.proc.world ∧
      ∃ hi y, X86PlainZone code relocs costs t.cpu.pc hi ∧
        RunWithin (x86LTS (code.take hi)) X86St.pc t.cpu.pc hi t.cpu y ∧ IsaMachEvRelX86 mabi prog ms y))

/-- The exits where the middle state silently reaches a `fault`: the middle state is a `fault`
and the native state, not a reduction site, stands at an instruction decoded wholly inside `code` (the `ud2` after a
`Trap`), so a longer buffer `code ++ pad` runs the same there (Front B's pad transfer). -/
def X86Stuck (u : EventState X86St W) (ms : State W) : Prop :=
  ms.outcome = .fault ∧ costs u.cpu.pc = none ∧
    ∃ bs i, X86BytesAt code u.cpu.pc bs ∧ decodeX86 (bs.map (·.bv)) = some i

/-- Where a native run of the first hop may stop with no edge and no end: an instance fail-stop
(`failStopAt`) or an end of the process the environment causes (`envEndAt`, ENV-END: a kill by a
fetched exit inside a runtime call, THUNK-RETURN's per-row exit clause). The same disjunction as
`NativeRefines.progress`'s last two. -/
def x86Halt (abi : EventABI X86St W) (u : EventState X86St W) : Prop :=
  abi.failStopAt u.cpu ∨ ∃ e, abi.envEndAt u.cpu u.world e

/-- The exit of a block of the first hop; its stops are the model's (`x86Halt`). -/
abbrev X86Exit (ms : State W) (u : EventState X86St W) : Prop :=
  BlockExit (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi)
    (x86Halt abi)
    (MachEvStep Arch.x86 mabi prog tbl runtime) (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (X86Stuck code costs) (X86Block code relocs costs mabi prog ret dep start) ms [] u

variable {code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start}

/-- **The return landing is a terminal block**: no native edge leaves it; its end is the entry
function's return, with the value `rax` represents. -/
theorem returned_exit (land : ReturnLandingX86 code abi mabi prog ret) (pcOf : ∀ s, reds.pc s = s.pc)
    (noSite : costs ret = none) {t : EventState X86St W} {ms : State W} {w : BitVec 64}
    (off : OffInMemX86 prog ms) (lval : LandingValX86 mabi prog ms) (bins : MachEv.BinsInMem ms)
    (returned : ms.outcome = .returned w) (pending : ms.proc.pendingExit = none)
    (atRet : t.cpu.pc = ret) (rax : t.cpu.r 0 = w) (mem : t.cpu.mem = ms.m.mem)
    (ctx : t.cpu.r 15 = ms.proc.ctxAddr) :
    X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms t := by
  obtain ⟨cpu, world⟩ := t
  simp only at atRet rax mem ctx
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl (.inr ?_)⟩
  · exfalso
    have stepped : EventEdge (x86LTSR code relocs dataAddr) abi runtime reds costs ⟨cpu, world⟩ out v :=
      stepped
    cases stepped with
    | instruction _ step => exact x86LTSR_no_step_outside (by rw [atRet]; exact land.outside) step
    | reduction site _ => rw [pcOf, atRet, noSite] at site; cases site
    | «bif» at_ _ _ => rw [land.noBif _ atRet] at at_; cases at_
    | gc at_ => exact land.noGc _ atRet _ _ at_
    | observable _ at_ => exact land.noOther _ atRet _ _ _ _ at_
  · cases ended with
    | @exited e at_ =>
      obtain ⟨nv, uncaught | normal⟩ :=
        land.exitSound ms cpu e at_ (ghostSub_of off mem) bins mem ctx (by rw [rax]; exact returned) pending
      · obtain ⟨e', exc'⟩ := (lval w returned pending).2 (by rw [← rax, nv]) uncaught.1
        have he := uncaught.2 e' exc'
        exact ⟨0, [], ms, [.evExit e], .nil ms,
          ⟨[.evExit e'], .exited e',
            MachEv.Ends.uncaught (by rw [returned, ← rax, nv]) pending uncaught.1 exc',
            by simp only [List.map_cons, List.map_nil, Event.strip, he],
            by simp only [Final.strip, he]⟩, rfl⟩
      · obtain ⟨zero, rfl⟩ := normal
        exact ⟨0, [], ms, _, .nil ms,
          BeamcProofs.Top.EndsUpTo.exact (MachEv.Ends.nonValueNormal (by rw [returned, ← rax, nv]) pending zero), rfl⟩
    | @returned value at_ =>
      have nv : w ≠ theNonValue := by rw [← rax]; exact land.nonValue cpu value at_
      obtain ⟨v', r'⟩ := (lval w returned pending).1 nv
      obtain rfl := land.repr ms cpu value at_ (ghostSub_of off mem) bins mem ctx (by rw [rax]; exact returned) v' (by rw [rax]; exact r')
      exact ⟨0, [], ms, [.evReturn v'], .nil ms, BeamcProofs.Top.EndsUpTo.exact (MachEv.Ends.returned returned pending r'), rfl⟩
  · by_cases killed : abi.envEndAt cpu world .killed
    · exact .inr (.inr ⟨_, killed⟩)
    · rcases land.done cpu world atRet with ⟨value, returns⟩ | ⟨e, exits⟩ | dead
      · exact .inl ⟨_, _, EventFinal.returned (s := ⟨cpu, world⟩) returns killed⟩
      · exact .inl ⟨_, _, EventFinal.exited (s := ⟨cpu, world⟩) exits killed⟩
      · exact absurd dead killed

/-- **A `ud2` after a `Trap` is a terminal block**: no native edge leaves it and it does not end;
its middle state is a `fault` (the exit's `stuck` disjunct, excluded by `NoFaultAhead`). -/
theorem fault_exit (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none)
    {t : EventState X86St W} {ms : State W} (faulted : ms.outcome = .fault)
    (ud2 : X86BytesAt code t.cpu.pc [15#u8, 11#u8]) :
    X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms t := by
  obtain ⟨cpu, world⟩ := t
  simp only at ud2
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet cpu ud2.lt_length
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_,
    .inr ⟨0, [], ms, .nil ms, faulted, trapNoSite _ ud2, [15#u8, 11#u8], ud2Inst, ud2, ud2_decode⟩⟩
  · exfalso
    have stepped : EventEdge (x86LTSR code relocs dataAddr) abi runtime reds costs ⟨cpu, world⟩ out v :=
      stepped
    cases stepped with
    | instruction _ step => exact x86LTSR_no_step_ud2 ud2 step
    | reduction site _ => rw [pcOf, trapNoSite _ ud2] at site; cases site
    | «bif» at_ _ _ => rw [noBif] at at_; cases at_
    | gc at_ => exact noGc _ _ at_
    | observable _ at_ => exact noOther _ _ _ _ at_
  · exfalso
    cases ended with
    | exited at_ => exact noExit _ at_
    | returned at_ => exact noReturn _ at_

/-- A state stands at a decoded instruction that is not the NaN case: `x86LTSR` steps from it
deterministically. -/
theorem x86LTSR_det_at {s : X86St} {bs : List Std.U8} {i : Inst}
    (at_ : X86BytesAt code s.pc bs) (decoded : decodeX86 (bs.map (·.bv)) = some i)
    (notNan : ¬ X86NanSelf s i) :
    ∀ e₁ e₂ u₁ u₂, (x86LTSR code relocs dataAddr).step s e₁ u₁ → (x86LTSR code relocs dataAddr).step s e₂ u₂ →
      u₁ = u₂ := by
  intro e₁ e₂ u₁ u₂ h₁ h₂
  refine x86LTSR_step_det h₁ h₂ ?_
  rintro ⟨bs', i', at', decoded', nan⟩
  obtain ⟨rfl, rfl⟩ := x86_decode_boundary at_ decoded at' decoded'
  exact notNan nan

/-- **A block of one native instruction**: a quiet point `x` whose single step reaches a block
start `y` of `ms'`, `k ≥ 1` quiet middle steps after `ms`. -/
theorem single_exit (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x y : X86St} {ms ms' : State W} {k : Nat} {world : W} (inText : x.pc < code.length)
    (noSite : costs x.pc = none)
    (det : ∀ e₁ e₂ u₁ u₂, (x86LTSR code relocs dataAddr).step x e₁ u₁ →
      (x86LTSR code relocs dataAddr).step x e₂ u₂ → u₁ = u₂)
    (step : (x86LTSR code relocs dataAddr).step x none y) (pos : 0 < k)
    (path : RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms k [] ms')
    (block : X86Block code relocs costs mabi prog ret dep start ⟨y, world⟩ ms' []) :
    X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms ⟨x, world⟩ := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x inText
  have here : QuietPoint (x86LTSR code relocs dataAddr) abi reds costs x :=
    ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn, det⟩
  exact (exit_of_quiet (I := x86LTSR code relocs dataAddr) (abi := abi) (reds := reds) (costs := costs)
    (runtime := runtime) (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code relocs costs mabi prog ret dep start) (.zero x) here step pos path rfl world block).2

/-- **`Ret` of the entry function** (`frames = []`): one `ret` to the return landing, the
`retTop` edge, and the landing block with `rax` returned. -/
theorem retTop_exit (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (hop : prog.opAt ms.func ms.m.pc = some .Ret) (frames : ms.frames = [])
    (landing : prog.entryRet.toNat = ret)
    (hra : ms.m.mem.read64 (ms.m.regs Arch.x86.spReg) = prog.entryRet)
    (hb : X86BytesAt code t.cpu.pc retBytes) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none) :
    X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms t := by
  obtain ⟨x, world⟩ := t
  simp only at rel hw hb notExtern noReloc noSite
  have decoded : decodeX86 (retBytes.map (·.bv)) = some ⟨0, false, [0xC3], 0, none, []⟩ := by
    decide
  have step : (x86LTSR code relocs dataAddr).step x none x.ret :=
    x86LTSR_step_of notExtern noReloc (x86_step hb decoded ExecX86.ret)
  have det := x86LTSR_det_at (dataAddr := dataAddr) (relocs := relocs) hb decoded (by
    rintro ⟨d, r, heq, -⟩
    simp only [Inst.mk.injEq] at heq
    exact absurd heq.1 (by decide))
  have regs := rel.match_.2
  have sp : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  have rax : x.r 0 = ms.m.regs 0 := regs.tracked 0 (Or.inl (by decide))
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms []
      { ms with outcome := .returned (ms.m.regs Arch.x86.retReg) } :=
    MachEvStep.retTop running hop frames hra
  refine single_exit quiet pcOf (by unfold retBytes at hb; exact hb.lt_length) noSite det step (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) ⟨rfl, Or.inr (Or.inl ⟨ms.m.regs Arch.x86.retReg, rfl, pending,
      ?_, ?_, ?_, ?_, hw⟩)⟩
  · show (x.mem.read64 (x.r 4)).toNat = ret
    rw [regs.mem, sp, ← landing]
    exact congrArg BitVec.toNat hra
  · show (x.ret.r 0) = ms.m.regs 0
    simp [X86St.ret, X86St.write, rax]
  · show x.ret.mem = ms.m.mem
    simp [X86St.ret, X86St.write, regs.mem]
  · show x.ret.r 15 = ms.proc.ctxAddr
    have r15 : x.r 15 = ms.m.regs 15 := regs.tracked 15 (Or.inl (by decide))
    simp [X86St.ret, X86St.write, r15]; exact rel.ctx

/-- A run of the prefix `code.take n` is a run of `code`. -/
theorem RunWithin.of_take {code : List Std.U8} {n lo hi : Nat} {x y : (x86LTS (code.take n)).St}
    (run : RunWithin (x86LTS (code.take n)) X86St.pc lo hi x y) :
    RunWithin (x86LTS code) X86St.pc lo hi x y := by
  induction run with
  | refl s => exact RunWithin.refl (L := x86LTS code) s
  | @step s s1 s' hlo hhi hstep hdet _ ih =>
    obtain ⟨-, bs, i, hbT, hd, hx⟩ := hstep
    have hb := hbT.of_take
    refine .step hlo hhi ⟨rfl, bs, i, hb, hd, hx⟩ (fun e u h => ?_) ih
    obtain ⟨rfl, bs', i', hb', hd', hx'⟩ := h
    obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb hd hb' hd'
    exact hdet none u ⟨rfl, bs, i, hbT, hd, hx'⟩

/-- An external branch at `p` decodes only as its five bytes. -/
theorem extern_decode_length {code : List Std.U8} {relocs : List Reloc} {p : Nat}
    {bs : List Std.U8} {i : Inst} (ext : X86ExternAt code relocs p) (hb : X86BytesAt code p bs)
    (hd : decodeX86 (bs.map (·.bv)) = some i) : bs.length = 5 := by
  obtain ⟨-, -, hc⟩ := ext
  cases bs with
  | nil => simp [decodeX86] at hd
  | cons b rest =>
    have hh := hb.head
    have hb' : b.bv = 0xE8#8 ∨ b.bv = 0xE9#8 := by
      rcases hc with hc | hc <;> rw [hh] at hc <;> cases hc
      · exact Or.inl rfl
      · exact Or.inr rfl
    have := decode_e8e9_length (rest := rest.map (·.bv)) hb' (by simpa using hd)
    simp at this; simp [this]

theorem X86PlainZone.body {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {lo hi : Nat} (zone : X86PlainZone code relocs costs lo hi) : X86PlainBody code relocs costs lo hi :=
  ⟨zone.1, zone.2.2⟩

/-- **A decoded instruction inside a plain zone that ends by `hi`** has no site, no external
branch and no relocation (`x86LTSR` runs it as `x86LTS` does). -/
theorem X86PlainBody.at {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {lo hi p : Nat} (zone : X86PlainBody code relocs costs lo hi) (hlo : lo ≤ p) (hhi : p < hi)
    {bs : List Std.U8} {i : Inst} (hb : X86BytesAt code p bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hend : p + bs.length ≤ hi) :
    costs p = none ∧ ¬ X86ExternAt code relocs p ∧ X86NoRelocAt code relocs p := by
  obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 p hlo hhi
  refine ⟨noSite, fun ext => ?_, fun bs' i' hb' hd' => ?_⟩
  · have h5 := extern_decode_length ext hb hd
    exact notExtern (by omega) ext
  · obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb hd hb' hd'
    exact noReloc bs i hb hd hend

theorem X86PlainZone.at {code : List Std.U8} {relocs : List Reloc} {costs : Nat → Option Nat}
    {lo hi p : Nat} (zone : X86PlainZone code relocs costs lo hi) (hlo : lo ≤ p) (hhi : p < hi)
    {bs : List Std.U8} {i : Inst} (hb : X86BytesAt code p bs) (hd : decodeX86 (bs.map (·.bv)) = some i)
    (hend : p + bs.length ≤ hi) :
    costs p = none ∧ ¬ X86ExternAt code relocs p ∧ X86NoRelocAt code relocs p :=
  zone.body.at hlo hhi hb hd hend

/-- **A run inside a plain zone is quiet**: either it is empty, or its states but the last are
quiet points of `x86LTSR` and its last step is one of them. The run executes the zone's own
instructions (`x86LTS (code.take hi)`: each ends by `hi`), so the zone's site, extern and
relocation facts (`X86PlainZone`, about decodes that end by `hi`) apply to each; `CodeQuietX86`
gives no event; prefix-free decoding makes each step the only `x86LTSR` step. -/
theorem quiet_of_runWithin (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {lo hi : Nat} (zone : X86PlainBody code relocs costs lo hi) {x y : (x86LTS (code.take hi)).St}
    (run : RunWithin (x86LTS (code.take hi)) X86St.pc lo hi x y) :
    x = y ∨ ∃ n u, QuietN (x86LTSR code relocs dataAddr) abi reds costs n x u ∧
      QuietPoint (x86LTSR code relocs dataAddr) abi reds costs u ∧ (x86LTSR code relocs dataAddr).step u none y := by
  induction run with
  | refl s => exact Or.inl rfl
  | @step s s1 s' hlo hhi hstep hdet _ ih =>
    obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 _ hlo hhi
    obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s (by
      have := zone.1; exact Nat.lt_of_lt_of_le hhi this)
    obtain ⟨-, bs, i, hbT, hd, hx⟩ := hstep
    have hb : X86BytesAt code s.pc bs := hbT.of_take
    have hend : s.pc + bs.length ≤ hi := by
      have := hbT.end_le; simp only [List.length_take] at this; omega
    have notExt : ¬ X86ExternAt code relocs s.pc := fun ext => by
      have h5 := extern_decode_length ext hb hd
      exact notExtern (by omega) ext
    have noRelocAt : X86NoRelocAt code relocs s.pc := fun bs' i' hb' hd' => by
      obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb hd hb' hd'
      exact noReloc bs i hb hd hend
    have stepR : (x86LTSR code relocs dataAddr).step s none s1 :=
      x86LTSR_step_of notExt noRelocAt ⟨rfl, bs, i, hb, hd, hx⟩
    have back : ∀ e u, (x86LTSR code relocs dataAddr).step s e u → u = s1 := by
      rintro e u ⟨rfl, ⟨ext, -⟩ | ⟨-, bs', i', hb', hd', -, hx'⟩ | ⟨r, a, hl, -⟩⟩
      · exact absurd ext notExt
      · obtain ⟨rfl, rfl⟩ := x86_decode_boundary hb hd hb' hd'
        exact hdet none u ⟨rfl, bs, i, hbT, hd, hx'⟩
      · exact absurd (noRelocAt bs i hb hd) (reloc_of_dataLea hl bs i hb hd)
    have here : QuietPoint (x86LTSR code relocs dataAddr) abi reds costs s :=
      ⟨by rw [pcOf s]; exact noSite, noBif, noGc, noOther, noExit, noReturn,
        fun _ _ _ _ h₁ h₂ => by rw [back _ _ h₁, back _ _ h₂]⟩
    rcases ih with rfl | ⟨n, u, qrun, qu, last⟩
    · exact Or.inr ⟨0, s, QuietN.zero (I := x86LTSR code relocs dataAddr) (abi := abi) (reds := reds)
        (costs := costs) s, here, stepR⟩
    · exact Or.inr ⟨n + 1, u, .succ here stepR qrun, qu, last⟩

/-- **A local op** (B2c's `x86_local_machEv` on B3's `X86LocalLayout`, at an op the layout owns):
its instructions run inside the op's bytes to the op's result. If it has bytes, the run is the
block (lane, then the exit at its last instruction, one `localOp` edge); if it has none (a label),
the native state is already a block start of the op's result. -/
theorem local_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ops : List mach.MachOp} {own : Nat → Prop} {x : X86St} {ms : State W} {m' : MState}
    {world : W} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : world = ms.proc.world) (rel : IsaMachEvRelX86 mabi prog ms x)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : X86LocalLayout ops code (opAddrOf prog ms.func) own) (owned : own ms.m.pc)
    (mstep : MachStep ops ms.m m') (top' : TopRet mabi dep prog { ms with m := m' })
    (facts' : TopFacts dep prog { ms with m := m' }) (start' : start ms.func m'.pc = true)
    (zone : X86PlainBody code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (keep : ∀ r, r = 4 ∨ r = 15 → m'.regs r = ms.m.regs r) (heap : HeapStep mabi ms m')
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    (∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
        X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u) ∨
      X86Match (opAddrOf prog ms.func) m' x := by
  obtain ⟨y, run, matched, edge⟩ := x86_local_machEv (arch := Arch.x86) (abi := mabi)
    (tbl := tbl) (runtime := runtime) running fn layout owned rel.match_ mstep heapLimit
  have block : X86Block code relocs costs mabi prog ret dep start ⟨y, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel.keepH matched keep heap heapLimit, top', facts', start', hw⟩⟩
  rcases quiet_of_runWithin quiet pcOf zone run with rfl | ⟨n, u, qrun, here, last⟩
  · exact Or.inr matched
  · exact Or.inl ⟨n, ⟨u, world⟩, exit_of_quiet (runtime := runtime)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl)) (Block := X86Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block⟩

/-- **Merging a silent middle step into the next block**: a plan (lane and exit) from `t` for
`ms'` is one for `ms` when a silent `MachEv` edge leads from `ms` to `ms'` (an op with no bytes). -/
theorem plan_prefix {t : EventState X86St W} {ms ms' : State W}
    (edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] ms')
    (next : ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms' u) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨n, u, lane, exit⟩ := next
  exact ⟨n, u, lane, BeamcProofs.Top.BlockExit.prefix (RelSeg.cons edge (.nil _)) rfl exit⟩

/-- **A reduction group is one native edge** (the reduction check at a site): the check's two
ISA steps from `x` are the group's two runs `x → x₁ → x₂` (determinism), matched by the group's
`k ≥ 1` quiet middle steps; the yield the check may emit is a runtime event, erased. -/
theorem reds_exit (quiet : CodeQuietX86 code abi)
    {x x₁ x₂ : X86St} {ms ms' : State W} {k c : Nat} {world : W}
    {taken : Bool} (inText : x.pc < code.length) (site : costs x.pc = some c)
    (check : X86Reduction code x c taken x₂) (step₁ : (x86LTS code).step x none x₁) (step₂ : (x86LTS code).step x₁ none x₂)
    (det₀ : ∀ e u, (x86LTS code).step x e u → u = x₁)
    (det₁ : ∀ e u, (x86LTS code).step x₁ e u → u = x₂) (pos : 0 < k)
    (path : RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms k [] ms')
    (block : X86Block code relocs costs mabi prog ret dep start ⟨x₂, world⟩ ms' []) :
    X86Exit code relocs dataAddr abi runtime (x86RedsBackend code) costs mabi prog tbl ret dep start ms
      ⟨x, world⟩ := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x inText
  have red : EventEdge (x86LTSR code relocs dataAddr) abi runtime (x86RedsBackend code) costs ⟨x, world⟩
      (yieldTrace taken) ⟨x₂, world⟩ := EventEdge.reduction site check
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl (.inl ⟨_, _, red⟩)⟩
  · have stepped : EventEdge (x86LTSR code relocs dataAddr) abi runtime (x86RedsBackend code) costs
        ⟨x, world⟩ out v := stepped
    clear red check
    cases stepped with
    | instruction noCost _ =>
      change costs x.pc = Option.none at noCost
      rw [site] at noCost; cases noCost
    | @reduction _ t _ cost taken' site' check' =>
      have hc : cost = c := by
        change costs x.pc = some cost at site'
        rw [site] at site'; exact (Option.some.inj site').symm
      subst hc
      obtain ⟨mid, h₁, h₂⟩ := x86_reduction_steps check'
      have e₁ : mid = x₁ := det₀ none mid h₁
      subst e₁
      have e₂ : t = x₂ := det₁ none t h₂
      subst e₂
      refine ⟨k, [], ms', [], pos, path, block, ?_⟩
      cases taken' <;> rfl
    | «bif» at_ _ _ => rw [noBif] at at_; cases at_
    | gc at_ => exact absurd at_ (noGc _ _)
    | observable _ at_ => exact absurd at_ (noOther _ _ _ _)
  · exfalso
    cases ended with
    | exited at_ => exact noExit _ at_
    | returned at_ => exact noReturn _ at_

/-- **The first step of a run that leaves the range at once**: a run that moves, from a state
whose step lands outside `[lo, hi)`, is that step, and that step is the only one. -/
theorem RunWithin.first {L : LTS} {pcOf : L.St → Nat} {lo hi : Nat} {x y s1 : L.St}
    (run : RunWithin L pcOf lo hi x y) (ne : y ≠ x) (step : L.step x none s1)
    (out : ¬ (lo ≤ pcOf s1 ∧ pcOf s1 < hi)) :
    y = s1 ∧ ∀ e u, L.step x e u → u = s1 := by
  cases run with
  | refl => exact absurd rfl ne
  | step _ _ _ hdet rest =>
    have e := hdet none s1 step
    subst e
    refine ⟨?_, hdet⟩
    cases rest with
    | refl => rfl
    | step hlo hhi _ _ _ => exact absurd ⟨hlo, hhi⟩ out

/-- A decoded instruction has bytes. -/
theorem decodeX86_ne_nil {bs : List Std.U8} {i : Inst} (h : decodeX86 (bs.map (·.bv)) = some i) :
    bs ≠ [] := by
  rintro rfl; simp [decodeX86] at h

/-- **A reduction group is a block** (`sub r14, c` then `jle`, two local ops the layout owns):
from a related state at the debit, the check's two native steps are the two ops' runs, so its
result is the block start of the ops' result, and the group's exit is `reds_exit`. The branch
target must not lie inside the `jle`'s own bytes (`away`). -/
theorem reds_plan (quiet : CodeQuietX86 code abi)
    {ops : List mach.MachOp} {own : Nat → Prop} {x t : X86St} {ms : State W} {world : W}
    {imm l c taken} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms x)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : X86LocalLayout ops code (opAddrOf prog ms.func) own)
    (own₁ : own ms.m.pc) (own₂ : own (ms.m.pc + 1))
    (hop₁ : ops[ms.m.pc]? = some (.AluRI .Sub 14#u8 imm))
    (hop₂ : ops[ms.m.pc + 1]? = some (.Jcc .Le l))
    (label : ∃ k, LabelAt ops l k)
    (away : ∀ k, LabelAt ops l k → ¬ (opAddrOf prog ms.func (ms.m.pc + 1) ≤ opAddrOf prog ms.func k ∧
      opAddrOf prog ms.func k < opAddrOf prog ms.func (ms.m.pc + 1 + 1)))
    (inText : x.pc < code.length) (site : costs x.pc = some c)
    (check : X86Reduction code x c taken t) (top : TopRet mabi dep prog ms)
    (depth : ∀ p, (p = ms.m.pc + 1 + 1 ∨ ∃ k, LabelAt ops l k ∧ p = k) →
      dep ms.func p = dep ms.func ms.m.pc)
    (startAt : ∀ p, (p = ms.m.pc + 1 + 1 ∨ ∃ k, LabelAt ops l k ∧ p = k) → start ms.func p = true)
    (facts : TopFacts dep prog ms) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime (x86RedsBackend code) costs) (EventFinal abi) n
        ⟨x, world⟩ u ∧
      X86Exit code relocs dataAddr abi runtime (x86RedsBackend code) costs mabi prog tbl ret dep start ms u := by
  obtain ⟨mid, first, second, hfirst, ⟨i₁, hdec₁⟩, hmid, hsecond, ⟨i₂, hdec₂⟩, st₁, st₂, hpc⟩ :=
    x86_reduction_pcs check
  have gpr : IsGpr (14#u8) := by unfold IsGpr; decide
  -- the debit
  have mstep₁ := MachStep.aluRI (ops := ops) (m := ms.m) hop₁ gpr
  obtain ⟨y₁, run₁, match₁, edge₁⟩ := x86_local_machEv (arch := Arch.x86) (abi := mabi)
    (tbl := tbl) (runtime := runtime) running fn layout own₁ rel.match_ mstep₁ (.of_mem rfl)
  obtain ⟨bs₁, hb₁, hnext₁, -, hdebit⟩ :=
    layout.straight _ _ own₁ hop₁ (localStraight_of_step hop₁ trivial mstep₁)
  have hx : x.pc = opAddrOf prog ms.func ms.m.pc := rel.match_.1
  obtain ⟨e₀, -⟩ := x86_decode_boundary (show X86BytesAt code x.pc bs₁ by rw [hx]; exact hb₁) (hdebit _ rfl) hfirst hdec₁
  subst e₀
  have ne₁ : bs₁ ≠ [] := decodeX86_ne_nil hdec₁
  have len₁ : 0 < bs₁.length := List.length_pos_iff.mpr ne₁
  have y₁pc : y₁.pc = opAddrOf prog ms.func (ms.m.pc + 1) := by
    rw [match₁.1]; simp [MState.adv]
  have endEq : localEnd (opAddrOf prog ms.func) ms.m.pc = opAddrOf prog ms.func (ms.m.pc + 1) := by
    unfold localEnd; omega
  obtain ⟨e₁, det₀⟩ := RunWithin.first (RunWithin.of_take run₁) (by intro h; rw [h] at y₁pc; omega) st₁
    (by rw [endEq]; show ¬ (_ ≤ mid.pc ∧ mid.pc < _); omega)
  rw [e₁] at match₁ y₁pc
  -- the branch
  let ms₁ : State W := { ms with m := (ms.m.alu .Sub (14#u8).val (ms.m.regs (14#u8).val)
    (imm.bv.signExtend 64)).adv }
  have pc₁ : ms₁.m.pc = ms.m.pc + 1 := by simp [ms₁, MState.adv]
  have cond : ∃ b, ms₁.m.condition .Le = some b := by
    simp [ms₁, MState.alu, MState.adv, MState.setFlags, MState.set, MState.condition, aluFlags,
      cmpCond]
  obtain ⟨b, hb⟩ := cond
  obtain ⟨k, hk⟩ := label
  have hop₂' : ops[ms₁.m.pc]? = some (.Jcc .Le l) := by rw [pc₁]; exact hop₂
  obtain ⟨m₂, mstep₂, m₂eq⟩ : ∃ m₂, MachStep ops ms₁.m m₂ ∧
      (m₂ = ms₁.m.goto k ∨ m₂ = ms₁.m.adv) := by
    cases b
    · exact ⟨_, MachStep.jccNot hop₂' hb, Or.inr rfl⟩
    · exact ⟨_, MachStep.jccTaken hop₂' hb hk, Or.inl rfl⟩
  have m₂pc : m₂.pc = k ∨ m₂.pc = ms.m.pc + 1 + 1 := by
    rcases m₂eq with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp [MState.adv, pc₁])
  have rel₁ : IsaMachEvRelX86 mabi prog ms₁ mid :=
    rel.keep match₁ (by
      rintro r (rfl | rfl | rfl) <;> simp [MState.alu, MState.adv, MState.setFlags, MState.set])
      (by simp [MState.alu, MState.adv, MState.setFlags, MState.set])
  obtain ⟨y₂, run₂, match₂, edge₂⟩ := x86_local_machEv (s := ms₁) (arch := Arch.x86) (abi := mabi)
    (tbl := tbl) (runtime := runtime) running fn layout (pc₁ ▸ own₂) rel₁.match_ mstep₂
    (.of_mem (by rcases m₂eq with rfl | rfl <;> rfl))
  obtain ⟨bs₂, disp, hb₂, hdec, hnext₂, htarget⟩ := layout.jcc _ _ _ (pc₁ ▸ own₂) hop₂'
  rw [pc₁] at hb₂ hnext₂ htarget
  have hmidpc : mid.pc = opAddrOf prog ms.func (ms.m.pc + 1) := y₁pc
  have dec₂ : ∃ i, decodeX86 (bs₂.map (·.bv)) = some i := by
    cases hdec with
    | rel32 h => exact ⟨_, h⟩
    | rel8 h => exact ⟨_, h⟩
  obtain ⟨i₂', hdec₂'⟩ := dec₂
  obtain ⟨e₂, -⟩ := x86_decode_boundary (show X86BytesAt code mid.pc bs₂ by rw [hmidpc]; exact hb₂) hdec₂' hsecond hdec₂
  subst e₂
  have ne₂ : 0 < bs₂.length := List.length_pos_iff.mpr (decodeX86_ne_nil hdec₂')
  have endEq₂ : localEnd (opAddrOf prog ms.func) ms₁.m.pc =
      opAddrOf prog ms.func (ms.m.pc + 1 + 1) := by
    rw [pc₁]; unfold localEnd; omega
  have tOut : ¬ (opAddrOf prog ms.func ms₁.m.pc ≤ t.pc ∧ t.pc < localEnd (opAddrOf prog ms.func) ms₁.m.pc) := by
    rw [endEq₂, pc₁]
    rcases hpc with h | ⟨d0, d1, d2, d3, hd, ht⟩ | ⟨d0, hd, ht⟩
    · omega
    · have hdisp : disp = le32val d0 d1 d2 d3 := by
        cases hdec with
        | rel32 h => rw [hd] at h; simp [x86BranchOpcode, condX86] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
        | rel8 h => rw [hd] at h; simp at h
      have := htarget k hk
      rw [← hmidpc, hdisp, ht] at this
      rw [Option.some.inj this]
      exact away k hk
    · have hdisp : disp = d0.signExtend 32 := by
        cases hdec with
        | rel32 h => rw [hd] at h; simp at h
        | rel8 h => rw [hd] at h; simp [x86Branch8Opcode, condX86] at h; obtain rfl := h; rfl
      have := htarget k hk
      rw [← hmidpc, hdisp, ht] at this
      rw [Option.some.inj this]
      exact away k hk
  have y₂ne : y₂ ≠ mid := by
    intro h
    have e : opAddrOf prog ms.func m₂.pc = opAddrOf prog ms.func (ms.m.pc + 1) := by
      rw [← match₂.1, h, hmidpc]
    rcases m₂pc with h' | h'
    · rw [h'] at e
      exact away k hk ⟨by omega, by rw [e]; omega⟩
    · rw [h'] at e; omega
  obtain ⟨e₃, det₁⟩ := RunWithin.first (RunWithin.of_take run₂) y₂ne st₂ tOut
  rw [e₃] at match₂
  have rel₂ : IsaMachEvRelX86 mabi prog { ms₁ with m := m₂ } t :=
    rel₁.keep match₂ (fun _ _ => by rcases m₂eq with rfl | rfl <;> rfl)
      (by rcases m₂eq with rfl | rfl <;> rfl)
  have block : X86Block code relocs costs mabi prog ret dep start ⟨t, world⟩ { ms₁ with m := m₂ } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel₂, top.keep
      (by rcases m₂eq with rfl | rfl <;>
        simp [ms₁, MState.goto, MState.adv, MState.alu, MState.setFlags, MState.set])
      (by rcases m₂eq with rfl | rfl <;>
        simp [ms₁, MState.goto, MState.adv, MState.alu, MState.setFlags, MState.set])
      (depth _ (by rcases m₂pc with h | h; exact Or.inr ⟨k, hk, h⟩; exact Or.inl h)),
      facts.keep (by rcases m₂eq with rfl | rfl <;>
          simp [ms₁, MState.goto, MState.adv, MState.alu_env, MState.setFlags, MState.set])
        (by rcases m₂eq with rfl | rfl <;>
          simp [ms₁, MState.goto, MState.adv, MState.alu, MState.setFlags, MState.set])
        (depth _ (by rcases m₂pc with h | h; exact Or.inr ⟨k, hk, h⟩; exact Or.inl h)),
      startAt _ (by rcases m₂pc with h | h; exact Or.inr ⟨k, hk, h⟩; exact Or.inl h), hw⟩⟩
  have path : RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms 2 [] { ms₁ with m := m₂ } :=
    RelSeg.cons edge₁ (RelSeg.cons edge₂ (.nil _))
  exact ⟨0, ⟨x, world⟩, .zero _,
    reds_exit quiet inText site check st₁ st₂ det₀ det₁ (by omega) path block⟩

variable (code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start) in
/-- What the running blocks must supply: from a running, related, guarded `MachEv` state, a lane
and an exit. -/
def RunningPlan (inv C : State W → Prop) : Prop :=
  ∀ ⦃t : EventState X86St W⦄ ⦃ms : State W⦄, ms.outcome = .running →
    ms.proc.pendingExit = none → IsaMachEvRelX86 mabi prog ms t.cpu →
    TopRet mabi dep prog ms → TopFacts dep prog ms → start ms.func ms.m.pc = true →
    t.world = ms.proc.world → inv ms → GuardHop Arch.x86 mabi prog tbl ms → C ms →
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u

theorem RunningPlan.mono {inv inv' C : State W → Prop} (h : ∀ {ms}, inv' ms → inv ms)
    (p : RunningPlan code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start inv C) :
    RunningPlan code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start inv' C :=
  fun _ _ running pending rel top facts starts hw hinv guarded ch =>
    p running pending rel top facts starts hw (h hinv) guarded ch

/-- **The blocks of the first hop cover the code**, given the running blocks' plans. The block
starts also keep `inv`, an invariant of the `MachEv` states closed under `MachEvStep` (for F0: the
facts the plans read off the program, such as a `TailJmpInd` target being an entry or
`beamc_xret`). -/
def x86Cover (inv : State W → Prop)
    (closed : ∀ {a tr b}, inv a → MachEvStep Arch.x86 mabi prog tbl runtime a tr b → inv b)
    {C : State W → Prop}
    (running : RunningPlan code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start inv C)
    (quiet : CodeQuietX86 code abi) (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, C ms → OffInMemX86 prog ms ∧ MachEv.BinsInMem ms)
    (pcOf : ∀ s, reds.pc s = s.pc) (noSite : costs ret = none)
    (trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none) :
    BlockCover (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi)
      (x86Halt abi) (MachEvStep Arch.x86 mabi prog tbl runtime) (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (X86Stuck code costs) (fun ms => GuardHopL Arch.x86 mabi prog tbl ms ∧ C ms) where
  Block t ms owed := X86Block code relocs costs mabi prog ret dep start t ms owed ∧ inv ms
  plan := by
    rintro t ms owed ⟨⟨rfl, runs | ⟨w, returned, pending, atRet, rax, mem, ctx, -⟩ | ⟨faulted, ud2, -⟩ |
      ⟨outcome, pending, top, facts, starts, hw, hi, y, zone, run, related⟩⟩, hinv⟩ guarded
    · obtain ⟨outcome, pending, related, top, facts, starts, hw⟩ := runs
      obtain ⟨n, u, lane, exit⟩ := running outcome pending related top facts starts hw hinv guarded.1.1 guarded.2
      exact ⟨n, u, lane, exit.withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv⟩
    · exact ⟨0, t, .zero t,
        (returned_exit land pcOf noSite (landOk guarded.2).1 guarded.1.2 (landOk guarded.2).2 returned pending atRet rax mem ctx).withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv⟩
    · exact ⟨0, t, .zero t, (fault_exit quiet pcOf trapNoSite faulted ud2).withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv⟩
    · obtain ⟨x, world⟩ := t
      obtain ⟨n, u, lane, exit⟩ := running (t := ⟨y, world⟩) outcome pending related top facts starts
        hw hinv guarded.1.1 guarded.2
      have exit' := exit.withInv (inv := inv) (fun _ _ _ ha e => closed ha e) hinv
      rcases quiet_of_runWithin quiet pcOf zone.body run with h | ⟨k, u', qrun, qu, last⟩
      · simp only at h; subst h
        exact ⟨n, u, lane, exit'⟩
      · exact ⟨k + 1 + n, u, lane_append_quiet_gen qu last lane qrun, exit'⟩
  realize := by
    rintro t ms owed ⟨⟨rfl, -⟩, -⟩ _ nonempty
    exact absurd rfl nonempty
  Keeps t ms := t.world = ms.proc.world
  keepsStart := by
    rintro t ms owed ⟨⟨-, ⟨-, -, -, -, -, -, hw⟩ | ⟨-, -, -, -, -, -, -, hw⟩ | ⟨-, -, hw⟩ |
      ⟨-, -, -, -, -, hw, -⟩⟩, -⟩ <;> exact hw
  keepsQuiet := fun hw stepped => (EventEdge.world_of_silent stepped).trans hw

/-- **The first hop on x86-64**: the ranked simulation of the blocks. -/
noncomputable def x86FirstHop (inv : State W → Prop)
    (closed : ∀ {a tr b}, inv a → MachEvStep Arch.x86 mabi prog tbl runtime a tr b → inv b)
    {C : State W → Prop}
    (running : RunningPlan code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start inv C)
    (quiet : CodeQuietX86 code abi) (land : ReturnLandingX86 code abi mabi prog ret)
    (landOk : ∀ {ms : State W}, C ms → OffInMemX86 prog ms ∧ MachEv.BinsInMem ms)
    (pcOf : ∀ s, reds.pc s = s.pc) (noSite : costs ret = none)
    (trapNoSite : ∀ p, X86BytesAt code p [15#u8, 11#u8] → costs p = none) :
    RankedSimulationRel (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi)
      (MachEvStep Arch.x86 mabi prog tbl runtime) (BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (fun ms => GuardHopL Arch.x86 mabi prog tbl ms ∧ C ms) :=
  (x86Cover inv closed running quiet land landOk
    pcOf noSite trapNoSite).sim

end Blocks

end BeamcProofs.Sim
