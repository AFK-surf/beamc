import BeamcProofs.Sim.MachToIsa.X86SitePlan
import BeamcProofs.Sim.F0.FinishMach
import BeamcProofs.Top.NativeFrameDepth
import BeamcProofs.Sim.MachToIsa.X86FrameIn
import BeamcProofs.Top.NativeXEntryX86
import BeamcProofs.Sim.MachEvXShiftReal
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

/-!
# The running blocks of any program on x86-64 (`nativeMachEv`, milestone 1)

The generic first hop (`x86FirstHop`) takes a `RunningPlan`: from every running block start, a
lane and an exit. F0 gave it by evaluation over its tables; here it comes from facts about any
program of the narrow certified build:

* the local layout of each function (`X86LocalLayout`, ENC-IN), with no relocation and no
  reductions site on a local op's bytes (`LocalPlain`, ENC-IN);
* the frame depth table (`FrameDepth`) and the pinned registers (`PinnedSafe`), from the linear
  check (owner V2);
* `Guard` at the block start: `StoreKept` gives the heap-limit word kept by a store.

Every op but a `Label` starts a block (the narrow build's steps are one op each, #1323's plain
encoding with `count = 1`); a `Label` is merged into the next op's block (`runningPlan_of`).

This file: the local ops (`localOp_plan`, `localStraight_plan`).
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

theorem _root_.BeamcProofs.Sim.Far.symm {a b : BitVec 64} (h : Far a b) : Far b a := by
  unfold Far at *
  bv_omega

/-- `TopRet` after a step that keeps SP and the depth (the memory may change: `TopRet` keeps the
boot SP only). -/
theorem _root_.BeamcProofs.Sim.TopRet.keepSp {ms : State W} {m' : MState} (top : TopRet mabi dep prog ms)
    (sp : m'.regs 4 = ms.m.regs 4) (depth : dep ms.func m'.pc = dep ms.func ms.m.pc) :
    TopRet mabi dep prog { ms with m := m' } := by
  obtain ⟨b, lo, hi, ch, room, hsp⟩ := top
  exact ⟨b, lo, hi, ch, fun h => room (by rw [← depth]; exact h),
    by show m'.regs 4 = if dep ms.func m'.pc then _ else _; rw [sp, depth]; exact hsp⟩

/-- **A local step keeps the heap-limit word**: a `Store` / `DivRem` by `Guard`'s `StoreKept`
(the op at the pc is the next non-label op), any other by `MachStep.mem_eq_of_not_write`. -/
theorem heapLimit_of_guard {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops) (hop : ops[ms.m.pc]? = some op)
    (nl : ∀ l, op ≠ .Label l) (mstep : MachStep ops ms.m m') :
    m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) := by
  have kept := guard.2.1 ops fn
  rw [nextNonLabel_of_not_label hop nl] at kept
  by_cases isStore : ∃ r b off, op = .Store r b off
  · obtain ⟨r, b, off, rfl⟩ := isStore
    rw [BeamcProofs.Sim.F0.machStep_store_eq mstep hop]
    exact kept.1 r b off hop
  · by_cases isDiv : ∃ rem, op = .DivRem rem
    · obtain ⟨rem, rfl⟩ := isDiv
      rw [BeamcProofs.Sim.F0.machStep_divRem_eq mstep hop]
      exact kept.2 rem hop
    · rw [MachStep.mem_eq_of_not_write mstep
        (fun r b off h => isStore ⟨r, b, off, Option.some.inj (hop.symm.trans h)⟩)
        (fun rem h => isDiv ⟨rem, Option.some.inj (hop.symm.trans h)⟩)]

/-- **The x-entry stub of function `f` at `a`** (`encode_xentry`, `x86_64.rs:1484-1517`): the
argument loads `mov cArgs[i], [r15 + off i]` of the first `min (nparams f) 6` `ctx` x registers,
the shift loop's blocks (`sb`, ops `shiftOps x86ShiftCfg`: parameters `6 ≤ i < nparams f` moved
down to x register `i - 6` through `r10` / `r11`; none with at most six parameters), then
`jmp rel32` to op 0, all plain. -/
def XEntryStub (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat) (mabi : Abi)
    (prog : Prog) (a f : Nat) : Prop :=
  min (prog.nparams f) 6 ≤ mabi.xRegs ∧
  ∃ (regOf : Nat → Std.U8) (off : Nat → Std.I32) (bss : Nat → List Std.U8)
    (sb : List (List Std.U8 × mach.MachOp)) (de : BitVec 32),
    (∀ i < min (prog.nparams f) 6, (regOf i).val = Arch.x86.cArgs.getD i 0 ∧
      (off i).bv.signExtend 64 = BitVec.ofNat 64 (mabi.ctxOff (.xReg i)) ∧ 0 < (bss i).length ∧
      decodeX86 ((bss i).map (·.bv)) =
        some ⟨0, true, [0x8B], (regOf i).bv.setWidth 4, some (.mem ((15#u8).bv.setWidth 4) (off i).bv), []⟩) ∧
    (∀ e ∈ sb, BlockInX86 e.1 (effOp e.2)) ∧
    sb.map (·.2) = MachEv.shiftOps MachEv.x86ShiftCfg 15#u8 10#u8 11#u8 (prog.nparams f - 6) ∧
    X86BytesAt code a
      ((List.range (min (prog.nparams f) 6)).flatMap bss ++ sb.flatMap (·.1) ++ jmp32Bytes de) ∧
    x86Target (a + ((List.range (min (prog.nparams f) 6)).flatMap bss).length +
      (sb.flatMap (·.1)).length) 5 de = some (opAddrOf prog f 0) ∧
    X86PlainZone code relocs costs a (a + ((List.range (min (prog.nparams f) 6)).flatMap bss).length +
      (sb.flatMap (·.1)).length + 5)

theorem x86_cArgs_lt16 (i : Nat) : Arch.x86.cArgs.getD i 0 < 16 := by
  simp only [Arch.x86]
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp

/-- **`beamc_xret` is no x-entry stub**: its first instruction loads `rax`, an x-entry stub's first
loads `cArgs[0] = rdi`, and a stub with no parameter starts with a `jmp`, not a load. -/
theorem xentryStub_not_xret {a f : Nat} (stub : XEntryStub code relocs costs mabi prog a f)
    (hx : X86BytesAt code a xretLoadBytes) : False := by
  obtain ⟨-, regOf, off, bss, sb, de, hst, -, hops, bytes, -, -⟩ := stub
  have dload : X86.decodeX86 (xretLoadBytes.map (·.bv)) =
      some ⟨0, true, [0x8B], 0, some (.mem 15 104#32), []⟩ := by decide
  rcases Nat.eq_zero_or_pos (prog.nparams f) with h0 | h0
  · have hsb : sb = [] := by
      have : sb.map (·.2) = [] := by rw [hops, h0]; simp [MachEv.shiftOps]
      simpa using this
    have hj : X86BytesAt code a (jmp32Bytes de) := by
      have : (List.range (min (prog.nparams f) 6)).flatMap bss = [] := by rw [h0]; simp
      simpa [this, hsb] using bytes
    obtain ⟨-, he⟩ := x86_decode_boundary hx dload hj (decode_jmp32 de)
    simp at he
  · have hk : 0 < min (prog.nparams f) 6 := by omega
    obtain ⟨hr, -, -, hd⟩ := hst 0 hk
    have hb0 : X86BytesAt code a (bss 0) := by
      obtain ⟨m, hm⟩ : ∃ m, min (prog.nparams f) 6 = m + 1 := ⟨min (prog.nparams f) 6 - 1, by omega⟩
      obtain ⟨pre, post, he, hp⟩ := bytes
      refine ⟨pre, (List.range m).flatMap (fun k => bss (k + 1)) ++ sb.flatMap (·.1) ++
        jmp32Bytes de ++ post, ?_, hp⟩
      rw [he, hm, List.range_succ_eq_map]
      simp [List.flatMap_cons, List.flatMap_map, List.append_assoc]
    obtain ⟨-, he⟩ := x86_decode_boundary hx dload hb0 hd
    have h7 : (regOf 0).bv.toNat = 7 := by
      show (regOf 0).val = 7
      rw [hr]; simp [Arch.x86]
    have hreg := congrArg X86.Inst.reg he
    change (0 : BitVec 4) = (regOf 0).bv.setWidth 4 at hreg
    have hv : (regOf 0).bv.setWidth 4 = 7#4 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, h7]
    rw [hv] at hreg
    exact absurd hreg (by decide)

open BeamcProofs.Sim.MachEv in
/-- The loads of the first `min n 6` parameters are `xentryState` of all `n` (it loads `cArgs`
only). -/
theorem xentryState_min (xWords : Nat → BitVec 64) (n : Nat) (m : MState) :
    xentryState Arch.x86 xWords (min n 6) m = xentryState Arch.x86 xWords n m := by
  by_cases hn : n ≤ 6
  · rw [Nat.min_eq_left hn]
  · rw [Nat.min_eq_right (by omega),
      xentryState_of_ge Arch.x86 xWords (n := n) (by simp [Arch.x86]; omega) m]
    rfl

open BeamcProofs.Sim.MachEv in
/-- **The x-entry stub runs within its bytes** (x86-64): from `x₁` at the stub of `f`, related to
`m₁` (`r15` the `ctx` base, whose first x-register words are `xWords`), to op 0 of `f` related to
the stub's post-state `xentryOutX86` (loads, then the shift loop), inside a plain zone. -/
theorem xentry_within {x₁ : X86St} {m₁ : MState} {f : Nat} {ctx : BitVec 64}
    {xWords : Nat → BitVec 64}
    (stub : XEntryStub code relocs costs mabi prog x₁.pc f) (regs : RegsRelX86 m₁ x₁)
    (r15 : m₁.regs 15 = ctx)
    (xw : ∀ i < min (prog.nparams f) 6,
      m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xWords i) :
    ∃ y hi, y.pc = opAddrOf prog f 0 ∧
      RegsRelX86 (xentryOutX86 xWords (prog.nparams f) m₁) y ∧
      X86PlainZone code relocs costs x₁.pc hi ∧ RunWithin (x86LTS (code.take hi)) X86St.pc x₁.pc hi x₁ y := by
  obtain ⟨-, regOf, off, bss, sb, de, hst, hsb, hops, bytes, tgt, zone⟩ := stub
  let stubL := (List.range (min (prog.nparams f) 6)).map (fun i => (bss i, regOf i, off i))
  have hfm : stubL.flatMap (·.1) = (List.range (min (prog.nparams f) 6)).flatMap bss := by
    simp [stubL, List.flatMap_map]
  have hs : ∀ e ∈ stubL, e.2.1.val < 16 ∧ 0 < e.1.length ∧ decodeX86 (e.1.map (·.bv)) = some
      ⟨0, true, [0x8B], e.2.1.bv.setWidth 4, some (.mem ((15#u8).bv.setWidth 4) e.2.2.bv), []⟩ := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hi' := List.mem_range.mp hi
    obtain ⟨hr, -, hl, hd⟩ := hst i hi'
    exact ⟨by rw [hr]; exact x86_cArgs_lt16 i, hl, hd⟩
  obtain ⟨y, run, hpc, hrel⟩ := xentry_run_shift
    (code := code.take (x₁.pc + (stubL.flatMap (·.1)).length + (sb.flatMap (·.1)).length + 5))
    stubL sb x86ShiftCfg (prog.nparams f - 6) de (opAddrOf prog f 0) x₁ m₁ hs hsb hops
    ⟨rfl, rfl, rfl⟩
    (X86BytesAt.take (by rw [hfm]; exact bytes) (by simp [jmp32Bytes_length]; omega))
    (by rw [hfm]; exact tgt) regs
  have hfold : stubL.foldl (fun m e => effOp (.Load e.2.1 15#u8 e.2.2) m) m₁ =
      xentryState Arch.x86 xWords (prog.nparams f) m₁ := by
    simp only [stubL, List.foldl_map]
    exact (loads_xentryState regOf off xWords _ (Nat.min_le_right _ _) (fun i hi => (hst i hi).1) m₁
      (fun i hi => by rw [r15, (hst i hi).2.1]; exact xw i hi)).trans (xentryState_min xWords _ m₁)
  rw [hfold] at hrel
  rw [hfm] at run
  exact ⟨y, _, hpc, hrel, zone, run⟩

open BeamcProofs.Sim.MachEv in
/-- **Through the x-entry stub**: from `x₁` at the stub of `f`, related to `m₁` (`r15` the `ctx`
base, whose first x-register words are `xWords`), the stub runs within its bytes to op 0 of `f`,
related to its post-state `xentryOutX86` (`xentryState` with at most six parameters,
`xentryOutX86_le`); the run is quiet, or empty. -/
theorem xentry_lane (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x₁ : X86St} {m₁ : MState} {f : Nat} {ctx : BitVec 64} {xWords : Nat → BitVec 64}
    (stub : XEntryStub code relocs costs mabi prog x₁.pc f) (regs : RegsRelX86 m₁ x₁)
    (r15 : m₁.regs 15 = ctx)
    (xw : ∀ i < min (prog.nparams f) 6,
      m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xWords i) :
    ∃ y, y.pc = opAddrOf prog f 0 ∧
      RegsRelX86 (xentryOutX86 xWords (prog.nparams f) m₁) y ∧
      (x₁ = y ∨ ∃ k u, QuietN (x86LTSR code relocs dataAddr) abi reds costs k x₁ u ∧
        QuietPoint (x86LTSR code relocs dataAddr) abi reds costs u ∧ (x86LTSR code relocs dataAddr).step u none y) := by
  obtain ⟨y, hi, hpc, hrel, zone, run⟩ := xentry_within stub regs r15 xw
  exact ⟨y, hpc, hrel, quiet_of_runWithin quiet pcOf zone.body run⟩

/-- **A local op starts a block whose exit is its successor's block** (any `MachStep`: straight
ops, `Jmp`, `Jcc`), given the successor's depth and that its address moves. -/
theorem localOp_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    {own : Nat → Prop} (layout : X86LocalLayout ops code (opAddrOf prog ms.func) own)
    (owned : own ms.m.pc)
    (P : PinnedSafe pinnedX86Cut prog) (hb : HeapRegOk mabi prog ms) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : X86PlainBody code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  have keepAll : ∀ r ∈ pinnedX86Cut, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 4 ∨ r = 15 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl) <;> exact keepAll _ (by simp [pinnedX86Cut])
  have heap : HeapStep mabi ms m' := hb ops m' fn mstep
  have top' : TopRet mabi dep prog { ms with m := m' } := top.keepSp (keep 4 (.inl rfl)) depth
  have facts' : TopFacts dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 4 (.inl rfl)) depth
  exact owned_plan (tbl := tbl) quiet pcOf running pending hw rel fn layout owned mstep top'
    facts' (allStart _ _) zone keep heap (heapLimit_of_guard guard fn hop nl mstep) moves

/-- **A local straight op starts a block whose exit is the next op's block**, for any program:
the layout gives the bytes, `LocalPlain` the zone, `PinnedSafe` the pinned registers,
`FrameDepth` the depth, `Guard` the heap-limit word. -/
theorem localStraight_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (guard : Guard Arch.x86 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : X86LocalLayout ops code (opAddrOf prog ms.func) (fun _ => True))
    (D : FrameDepth prog dep) (P : PinnedSafe pinnedX86Cut prog) (hb : HeapRegOk mabi prog ms)
    (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (keeping : DepthKeeping op) (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (next : m'.pc = ms.m.pc + 1)
    (zone : X86PlainBody code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func (ms.m.pc + 1) ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  have hopAt : prog.opAt ms.func ms.m.pc = some op := by
    simp only [Prog.opAt, fn, Option.bind_eq_bind, Option.bind_some]; exact hop
  exact localOp_plan quiet pcOf running pending hw rel top facts guard fn layout trivial P hb allStart hop nl
    mstep (by rw [next]; exact D.next ms.func ms.m.pc op hopAt keeping) zone (by rw [next]; exact moves)

/-- **`FrameEnter frame` (nonzero, with its saved CSRs)** starts a block whose exit is the next
op's block: the pushes and `sub rsp` run within their bytes (`x86_frameEnter_machEvIn`), the frame
goes up where the depth table says so. `hl`: the pushes leave the `ctx` heap-limit word alone
(the stack is apart from `ctx`, `Separated`). -/
theorem frameEnterGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {frame : Std.U32} {mask : Nat}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter frame)) (hf0 : frame.val ≠ 0)
    (hf : frame.val < 2 ^ 31) (hsaved : prog.saved Arch.x86 ms.func = savedCsrs Arch.x86.csrs mask)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame.val)
    (hsize : prog.frameSize ms.func = frame.val) (room : ms.stackLo.toNat + frame.val ≤ (ms.m.regs 4).toNat)
    (flat : dep ms.func ms.m.pc = false) (up : dep ms.func (ms.m.pc + 1) = true)
    (startNext : start ms.func (ms.m.pc + 1) = true) (h8 : frame.val % 8 = 0)
    (hb : X86BytesAt code t.cpu.pc (frameEnterBytes frame.val mask))
    (pos : 0 < (frameEnterBytes frame.val mask).length)
    (zone : X86PlainZone code relocs costs t.cpu.pc
      (t.cpu.pc + (frameEnterBytes frame.val mask).length))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) =
      t.cpu.pc + (frameEnterBytes frame.val mask).length)
    (hl : ∀ m', FrameEnterPost Arch.x86 (prog.saved Arch.x86 ms.func) frame.val ms.m m' →
      m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
        ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit))) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  obtain ⟨b0, lo, hi, ch, -, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  have hbT := actSp_le hi ms.frames ch
  generalize he : actSp b0 ms.frames = b at hsp hbT
  obtain ⟨y, m', run, pcy, post, regsRel⟩ :=
    x86_frameEnter_machEvIn (code.take (x.pc + (frameEnterBytes frame.val mask).length)) x ms.m
      frame.val mask hf0 hf hN (X86BytesAt.take hb (Nat.le_refl _)) rel.match_.2
  have post' : FrameEnterPost Arch.x86 (prog.saved Arch.x86 ms.func) frame.val ms.m m' := by
    rw [hsaved]; exact post
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m', entered := true } :=
    MachEvStep.frameEnter running hop hf0 room post'
  have sp' : m'.regs 4 = b - BitVec.ofNat 64 frame.val := by
    have := post'.1; simp only [Arch.x86] at this; rw [this, hsp]
  have hpc' : m'.pc = ms.m.pc + 1 := post'.2.2.2.2.2.1
  have hf2 : frame.val < 2147483648 := hf
  have hv : (BitVec.ofNat 64 frame.val).toNat = frame.val :=
    Nat.mod_eq_of_lt (Nat.lt_trans hf2 (by norm_num))
  have hle : frame.val ≤ b.toNat := by rw [hsp] at room; omega
  have hsub : (b - BitVec.ofNat 64 frame.val).toNat = b.toNat - frame.val := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hle), hv]
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m', entered := true } y :=
    IsaMachEvRelX86.moveSp (ms := { ms with entered := true })
      { match_ := rel.match_, ctx := rel.ctx, stackLo := rel.stackLo, stackTop := rel.stackTop,
        sep := rel.sep }
      ⟨by show y.pc = opAddrOf prog ms.func m'.pc; rw [hpc', next, pcy, rel.match_.1], regsRel⟩
      (fun r hr => post'.2.1 r (by rcases hr with rfl | rfl <;> simp [Arch.x86]))
      (by dsimp only; rw [sp', hsub]; rw [hsp] at room; omega)
      (by dsimp only; rw [sp', hsub]; omega)
      (hl m' post')
  have top' : TopRet mabi dep prog { ms with m := m', entered := true } :=
    ⟨b0, lo, hi, ch, fun _ => by
      show ms.stackLo.toNat + prog.frameSize ms.func ≤ (actSp b0 ms.frames).toNat
      rw [he, hsize]; rw [hsp] at room; omega, by
      show m'.regs 4 = if dep ms.func m'.pc then actSp b0 ms.frames -
        BitVec.ofNat 64 (prog.frameSize ms.func) else actSp b0 ms.frames
      rw [hpc', up, hsize, he]; exact sp'⟩
  have facts' : TopFacts dep prog { ms with m := m', entered := true } := by
    obtain ⟨henv, -, hal⟩ := facts
    refine ⟨by show m'.env = _; rw [post'.2.2.2.2.2.2.1]; exact henv, fun _ => rfl, ?_⟩
    show (m'.regs 4).toNat % 8 = 0
    rw [sp']
    rw [hsp] at hal
    rw [hsub]
    omega
  have block : X86Block code relocs costs mabi prog ret dep start ⟨y, world⟩ { ms with m := m', entered := true } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', by rw [hpc']; exact startNext, hw⟩⟩
  rcases quiet_of_runWithin quiet pcOf zone.body run with h | ⟨n, u, qrun, here, last⟩
  · subst h; omega
  · refine ⟨n, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := x86Halt abi) (stuck := X86Stuck code costs)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (Block := X86Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block

theorem mem_savedCsrs {r : Nat} : ∀ {csrs : List Nat} {mask : Nat}, r ∈ savedCsrs csrs mask → r ∈ csrs
  | [], _, h => by simp [savedCsrs] at h
  | c :: cs, mask, h => by
    simp only [savedCsrs, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h; simp [h]
      · simp at h
    · exact List.mem_cons_of_mem _ (mem_savedCsrs h)

/-- **`FrameExit frame` (nonzero, restoring its saved CSRs)** starts a block whose exit is the next
op's block: the `add rsp` and pops run within their bytes (`x86_frameExit_machEvIn`), the frame
goes down where the depth table says so. Memory is untouched; `rsp`/`r13`/`r15` are not CSRs. -/
theorem frameExitGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {frame : Std.U32} {mask : Nat}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (facts : TopFacts dep prog ms)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameExit frame)) (hf0 : frame.val ≠ 0)
    (hf : frame.val < 2 ^ 31) (hsaved : prog.saved Arch.x86 ms.func = savedCsrs Arch.x86.csrs mask)
    (hN : 8 * (savedCsrs Arch.x86.csrs mask).length ≤ frame.val)
    (hsize : prog.frameSize ms.func = frame.val)
    (upHere : dep ms.func ms.m.pc = true) (down : dep ms.func (ms.m.pc + 1) = false)
    (startNext : start ms.func (ms.m.pc + 1) = true) (h8 : frame.val % 8 = 0)
    (hb : X86BytesAt code t.cpu.pc (frameExitBytes frame.val mask))
    (pos : 0 < (frameExitBytes frame.val mask).length)
    (zone : X86PlainZone code relocs costs t.cpu.pc
      (t.cpu.pc + (frameExitBytes frame.val mask).length))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) =
      t.cpu.pc + (frameExitBytes frame.val mask).length) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  obtain ⟨b0, lo, hi, ch, roomT, hsp⟩ := top
  have roomE := roomT upHere
  rw [upHere, hsize] at hsp
  rw [hsize] at roomE
  simp only [↓reduceIte] at hsp
  have hbT := actSp_le hi ms.frames ch
  generalize he : actSp b0 ms.frames = b at hsp hbT roomE
  obtain ⟨y, m', run, pcy, post, regsRel⟩ :=
    x86_frameExit_machEvIn (code.take (x.pc + (frameExitBytes frame.val mask).length)) x ms.m
      frame.val mask hf0 hf hN (X86BytesAt.take hb (Nat.le_refl _)) rel.match_.2
  have post' : FrameExitPost Arch.x86 (prog.saved Arch.x86 ms.func) frame.val ms.m m' := by
    rw [hsaved]; exact post
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m' } :=
    MachEvStep.frameExit running hop hf0 post'
  have sp' : m'.regs 4 = b := by
    have := post'.1; simp only [Arch.x86] at this; rw [this, hsp]; simp
  have hpc' : m'.pc = ms.m.pc + 1 := post'.2.2.2.2.2.1
  have notCsr : ∀ r, r = 13 ∨ r = 15 → r ∉ prog.saved Arch.x86 ms.func := by
    intro r hr h
    rw [hsaved] at h
    have := mem_savedCsrs h
    rcases hr with rfl | rfl <;> simp [Arch.x86] at this
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m' } y :=
    IsaMachEvRelX86.moveSp rel
      ⟨by show y.pc = opAddrOf prog ms.func m'.pc; rw [hpc', next, pcy, rel.match_.1], regsRel⟩
      (fun r hr => post'.2.2.2.1 r (by rcases hr with rfl | rfl <;> simp [Arch.x86]) (notCsr r hr)
        (fun lr slot h => by simp [Arch.x86] at h))
      (by rw [sp']; omega) (by rw [sp']; omega)
      (by rw [post'.2.2.2.2.1])
  have top' : TopRet mabi dep prog { ms with m := m' } :=
    ⟨b0, lo, hi, ch, fun h => absurd h (by
      show ¬ dep ms.func m'.pc = true; rw [hpc', down]; decide), by
      show m'.regs 4 = if dep ms.func m'.pc then actSp b0 ms.frames -
        BitVec.ofNat 64 (prog.frameSize ms.func) else actSp b0 ms.frames
      rw [hpc', down, he]; exact sp'⟩
  have facts' : TopFacts dep prog { ms with m := m' } := by
    obtain ⟨henv, -, hal⟩ := facts
    refine ⟨by show m'.env = _; rw [post'.2.2.2.2.2.2.1]; exact henv, fun h => ?_, ?_⟩
    · simp only at h; rw [hpc', down] at h; cases h
    · show (m'.regs 4).toNat % 8 = 0
      rw [sp']
      rw [hsp] at hal
      have hf2 : frame.val < 2147483648 := hf
      have hv : (BitVec.ofNat 64 frame.val).toNat = frame.val :=
        Nat.mod_eq_of_lt (Nat.lt_trans hf2 (by norm_num))
      rw [BitVec.toNat_sub, hv] at hal
      have := b.isLt
      omega
  have block : X86Block code relocs costs mabi prog ret dep start ⟨y, world⟩ { ms with m := m' } [] :=
    ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', by rw [hpc']; exact startNext, hw⟩⟩
  rcases quiet_of_runWithin quiet pcOf zone.body run with h | ⟨n, u, qrun, here, last⟩
  · subst h; omega
  · refine ⟨n, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := x86Halt abi) (stuck := X86Stuck code costs)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
      (Block := X86Block code relocs costs mabi prog ret dep start)
      qrun here last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block

/-- The Mach state after a `ret` to op `pc` of a caller with constants `env` (x86-64: no register
is clobbered, SP rises by the return address). -/
def retMState (m : MState) (pc : Nat) (env : MachConsts) : MState :=
  { m with regs := Function.update m.regs 4 (m.regs 4 + 8), pc := pc, env := env, flags := none, mulOverflow := none, xflags := none }

/-- **`Ret` to a caller** (`frames = fr :: rest`): one `ret` pops the return address the `ret` edge
names (`raOf = retAddr fr.func fr.retOp`, from `Guard`'s `CanStep`) and lands at the caller's next
op, a running block of the caller with its frame up (`FrameChain`). -/
theorem retNested_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {fr : MachFrame} {rest : List MachFrame}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hop : prog.opAt ms.func ms.m.pc = some .Ret) (hfr : ms.frames = fr :: rest)
    (hsp : ms.m.regs Arch.x86.spReg = fr.sp)
    (hra : raOf Arch.x86 ms.m = prog.retAddr fr.func fr.retOp)
    (hb : X86BytesAt code t.cpu.pc retBytes) (notExtern : ¬ X86ExternAt code relocs t.cpu.pc)
    (noReloc : X86NoRelocAt code relocs t.cpu.pc) (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hb notExtern noReloc noSite
  obtain ⟨b0, lo, hi, ch, -, -⟩ := top
  rw [hfr] at ch
  obtain ⟨chEq, chDep, chTop, chAl, chRest⟩ := ch
  have sp4 : ms.m.regs 4 = fr.sp := hsp
  have ra' : ms.m.mem.read64 (ms.m.regs 4) = prog.retAddr fr.func fr.retOp := by
    simpa [raOf, Arch.x86] using hra
  have decoded : decodeX86 (retBytes.map (·.bv)) = some ⟨0, false, [0xC3], 0, none, []⟩ := by
    decide
  have step : (x86LTSR code relocs dataAddr).step x none x.ret :=
    x86LTSR_step_of notExtern noReloc (x86_step hb decoded ExecX86.ret)
  have det := x86LTSR_det_at (dataAddr := dataAddr) (relocs := relocs) hb decoded (by
    rintro ⟨d, r, heq, -⟩
    simp only [Inst.mk.injEq] at heq
    exact absurd heq.1 (by decide))
  have regs := rel.match_.2
  have x4 : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  let m' : MState := retMState ms.m fr.retOp (prog.consts fr.func)
  have post : RetPost Arch.x86 ms.m (prog.consts fr.func) fr.retOp m' := by
    refine ⟨by simp [m', retMState, Arch.x86], fun r _ hr => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [m', retMState, Function.update_of_ne (show r ≠ 4 from hr)]
  let ms2 : State W := { ms with m := m', func := fr.func, frames := rest, entered := true }
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] ms2 :=
    MachEvStep.ret running hop hfr hsp hra post
  have spNat : (fr.sp + 8).toNat = fr.sp.toNat + 8 := by
    rw [BitVec.toNat_add]
    have := ms.stackTop.isLt
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have regs2 : RegsRelX86 m' x.ret := by
    refine ⟨fun q hq => ?_, fun a b h => by simp [m', retMState] at h, ?_, fun ov h => by simp [m', retMState] at h,
      fun src h => by simp [m', retMState] at h⟩
    · simp only [X86St.ret, X86St.write, m', retMState]
      by_cases h : q = 4
      · subst h; simp [x4]
      · simp [Function.update_of_ne h, regs.tracked q hq]
    · simp only [X86St.ret, X86St.write, m', retMState]; exact regs.mem
  have sp2 : m'.regs 4 = fr.sp + 8 := by simp [m', retMState, sp4]
  have rel2 : IsaMachEvRelX86 mabi prog ms2 x.ret := by
    refine ⟨⟨?_, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show (x.mem.read64 (x.r 4)).toNat = opAddrOf prog fr.func fr.retOp
      rw [regs.mem, x4, ra']; rfl
    · show m'.regs 15 = ms.proc.ctxAddr
      simp only [m', retMState]; rw [Function.update_of_ne (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 4).toNat
      rw [sp2, spNat]; have := rel.stackLo; simp only [Arch.x86] at this; rw [sp4] at this; omega
    · show (m'.regs 4).toNat ≤ ms.stackTop.toNat
      rw [sp2, spNat]; omega
    · have h := rel.sep
      unfold Separated ctxWord at h ⊢
      simpa [ms2, m', retMState, Arch.x86] using h
  have hfs : prog.frameSize fr.func ≤ (actSp b0 rest).toNat := by omega
  have hv : (BitVec.ofNat 64 (prog.frameSize fr.func)).toNat = prog.frameSize fr.func :=
    Nat.mod_eq_of_lt (by have := (actSp b0 rest).isLt; omega)
  have top2 : TopRet mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, chRest, fun _ => ?_, ?_⟩
    · show ms.stackLo.toNat + prog.frameSize fr.func ≤ (actSp b0 rest).toNat
      have := rel.stackLo; simp only [Arch.x86] at this; rw [sp4] at this; omega
    · show m'.regs 4 = if dep fr.func fr.retOp then actSp b0 rest -
        BitVec.ofNat 64 (prog.frameSize fr.func) else actSp b0 rest
      rw [chDep, if_pos rfl, sp2]
      apply BitVec.eq_of_toNat_eq
      rw [spNat, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hfs), hv]
      omega
  have facts2 : TopFacts dep prog ms2 := by
    refine ⟨rfl, fun _ => rfl, ?_⟩
    show (m'.regs 4).toNat % 8 = 0
    rw [sp2, spNat]; omega
  exact ⟨0, ⟨x, world⟩, .zero _, single_exit quiet pcOf (by unfold retBytes at hb; exact hb.lt_length)
    noSite det step (k := 1) (by omega) (RelSeg.cons edge (.nil _))
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩⟩

/-- **`TailJmpInd r` to `beamc_xret` under a caller** (`xret`): `jmp r64` to the stub, its
`mov rax, [r15 + X_REGS]` and its `ret` to the caller's next op (as `retNested_plan`, `rax`
loaded with `x_regs[0]`). -/
theorem xretNested_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {fr : MachFrame} {rest : List MachFrame}
    {r : Std.U8} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r)) (hr16 : r.val < 16)
    (hx : ms.m.regs r.val = prog.xret) (hfr : ms.frames = fr :: rest)
    (hsp : ms.m.regs Arch.x86.spReg = fr.sp)
    (hra : raOf Arch.x86 ms.m = prog.retAddr fr.func fr.retOp)
    (hb : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (xload : X86BytesAt code prog.xret.toNat xretLoadBytes)
    (xret : X86BytesAt code (prog.xret.toNat + 4) retBytes)
    (xzone : X86PlainZone code relocs costs prog.xret.toNat (prog.xret.toNat + 5))
    (xoff : mabi.ctxOff (.xReg 0) = 104) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hb zone
  obtain ⟨b0, lo, hi, ch, -, -⟩ := top
  rw [hfr] at ch
  obtain ⟨chEq, chDep, chTop, chAl, chRest⟩ := ch
  have sp4 : ms.m.regs 4 = fr.sp := hsp
  have ra' : ms.m.mem.read64 (ms.m.regs 4) = prog.retAddr fr.func fr.retOp := by
    simpa [raOf, Arch.x86] using hra
  have regs := rel.match_.2
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  have x4 : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  have ctx : x.r 15 = ms.proc.ctxAddr := by
    rw [regs.tracked 15 (Or.inl (by decide))]; exact rel.ctx
  obtain ⟨notExtern, noReloc⟩ := zone.2.1
  let x₁ : X86St := { x with pc := (x.r (r.bv.setWidth 4).toNat).toNat }
  have pc₁ : x₁.pc = prog.xret.toNat := by show (x.r _).toNat = _; rw [hv, hx]
  have step₀ : (x86LTSR code relocs dataAddr).step x none x₁ :=
    x86LTSR_step_of notExtern noReloc (x86_step hb hd ExecX86.jmpReg)
  have qp₀ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hb hd (by
      rintro ⟨d, r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  have dload : decodeX86 (xretLoadBytes.map (·.bv)) =
      some ⟨0, true, [0x8B], 0, some (.mem 15 104#32), []⟩ := by decide
  let x₂ : X86St := (x₁.write 0 (x₁.mem.read64 (x₁.addr 15 104#32))).adv xretLoadBytes.length
  have xload₁ : X86BytesAt code x₁.pc xretLoadBytes := by rw [pc₁]; exact xload
  obtain ⟨-, notExtern₁, noReloc₁⟩ := xzone.at (by omega) (by omega) xload₁ dload
    (by rw [pc₁]; simp only [xretLoadBytes, List.length_cons, List.length_nil]; omega)
  have step₁ : (x86LTSR code relocs dataAddr).step x₁ none x₂ :=
    x86LTSR_step_of notExtern₁ noReloc₁ (x86_step xload₁ dload ExecX86.load64)
  have qp₁ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf xzone (by omega)
    (by omega) xload₁ dload (by
      rintro ⟨d, r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  have pc₂ : x₂.pc = prog.xret.toNat + 4 := by show x₁.pc + 4 = _; rw [pc₁]
  have dret : decodeX86 (retBytes.map (·.bv)) = some ⟨0, false, [0xC3], 0, none, []⟩ := by decide
  have xret₂ : X86BytesAt code x₂.pc retBytes := by rw [pc₂]; exact xret
  obtain ⟨-, notExtern₂, noReloc₂⟩ := xzone.at (by omega) (by omega) xret₂ dret
    (by rw [pc₂]; simp only [retBytes, List.length_cons, List.length_nil]; omega)
  have step₂ : (x86LTSR code relocs dataAddr).step x₂ none x₂.ret :=
    x86LTSR_step_of notExtern₂ noReloc₂ (x86_step xret₂ dret ExecX86.ret)
  have qp₂ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf xzone (by omega)
    (by omega) xret₂ dret (by
      rintro ⟨d, r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  have rax₂ : x₂.r 0 = ctxWord mabi ms (.xReg 0) := by
    have : x₂.r 0 = x.mem.read64 (x.r 15 + (104#32).signExtend 64) := by
      simp [x₂, x₁, X86St.adv, X86St.write, X86St.addr]
    rw [this, ctx, regs.mem, ctxWord, xoff]; rfl
  have sp₂ : x₂.r 4 = ms.m.regs 4 := by simp [x₂, x₁, X86St.adv, X86St.write, x4]
  have mem₂ : x₂.mem = ms.m.mem := regs.mem
  let m0 : MState := ms.m.set Arch.x86.retReg (ctxWord mabi ms (.xReg 0))
  let m' : MState := retMState m0 fr.retOp (prog.consts fr.func)
  have post : RetPost Arch.x86 m0 (prog.consts fr.func) fr.retOp m' := by
    refine ⟨by simp [m', m0, retMState, MState.set, Arch.x86], fun q _ hq => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [m', retMState, Function.update_of_ne (show q ≠ 4 from hq)]
  let ms2 : State W := { ms with m := m', func := fr.func, frames := rest, entered := true }
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] ms2 :=
    MachEvStep.xret running hop hx hfr hsp hra post
  have spNat : (fr.sp + 8).toNat = fr.sp.toNat + 8 := by
    rw [BitVec.toNat_add]
    have := ms.stackTop.isLt
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have m'regs : ∀ q, m'.regs q = if q = 4 then ms.m.regs 4 + 8 else
      if q = 0 then ctxWord mabi ms (.xReg 0) else ms.m.regs q := by
    intro q
    simp only [m', m0, retMState, MState.set, Arch.x86]
    by_cases h4 : q = 4
    · subst h4; simp
    · by_cases h0 : q = 0
      · subst h0; simp
      · simp [Function.update_of_ne h4, Function.update_of_ne h0, h4, h0]
  have regs2 : RegsRelX86 m' x₂.ret := by
    refine ⟨fun q hq => ?_, fun a b h => by simp [m', retMState] at h, ?_,
      fun ov h => by simp [m', retMState] at h, fun src h => by simp [m', retMState] at h⟩
    · rw [m'regs]
      simp only [X86St.ret, X86St.write]
      by_cases h4 : q = 4
      · subst h4; simp [sp₂]
      · by_cases h0 : q = 0
        · subst h0; simp [rax₂]
        · rw [Function.update_of_ne (show q ≠ (4 : BitVec 4).toNat by simpa using h4), if_neg h4, if_neg h0]
          simp only [x₂, x₁, X86St.adv, X86St.write]
          rw [Function.update_of_ne (show q ≠ (0 : BitVec 4).toNat by simpa using h0)]; exact regs.tracked q hq
    · simp only [X86St.ret, X86St.write, m', retMState, m0, MState.set]; exact mem₂
  have sp2 : m'.regs 4 = fr.sp + 8 := by rw [m'regs, if_pos rfl, sp4]
  have rel2 : IsaMachEvRelX86 mabi prog ms2 x₂.ret := by
    refine ⟨⟨?_, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show (x₂.mem.read64 (x₂.r 4)).toNat = opAddrOf prog fr.func fr.retOp
      rw [mem₂, sp₂, ra']; rfl
    · show m'.regs 15 = ms.proc.ctxAddr
      rw [m'regs, if_neg (by decide), if_neg (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 4).toNat
      rw [sp2, spNat]; have := rel.stackLo; simp only [Arch.x86] at this; rw [sp4] at this; omega
    · show (m'.regs 4).toNat ≤ ms.stackTop.toNat
      rw [sp2, spNat]; omega
    · have h := rel.sep
      have hwc : ctxWord mabi ms2 .heapLimit = ctxWord mabi ms .heapLimit := by
        simp only [ctxWord, ms2, m', m0, retMState, MState.set]
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
      · show (m'.regs 13).toNat ≤ _
        rw [m'regs, if_neg (by decide), if_neg (by decide)]; exact h.1
      · show _ ≤ (m'.regs 13).toNat
        rw [m'regs, if_neg (by decide), if_neg (by decide)]; exact h.2.2.2.1
  have hfs : prog.frameSize fr.func ≤ (actSp b0 rest).toNat := by omega
  have hv' : (BitVec.ofNat 64 (prog.frameSize fr.func)).toNat = prog.frameSize fr.func :=
    Nat.mod_eq_of_lt (by have := (actSp b0 rest).isLt; omega)
  have top2 : TopRet mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, chRest, fun _ => ?_, ?_⟩
    · show ms.stackLo.toNat + prog.frameSize fr.func ≤ (actSp b0 rest).toNat
      have := rel.stackLo; simp only [Arch.x86] at this; rw [sp4] at this; omega
    · show m'.regs 4 = if dep fr.func fr.retOp then actSp b0 rest -
        BitVec.ofNat 64 (prog.frameSize fr.func) else actSp b0 rest
      rw [chDep, if_pos rfl, sp2]
      apply BitVec.eq_of_toNat_eq
      rw [spNat, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv']; exact hfs), hv']
      omega
  have facts2 : TopFacts dep prog ms2 := by
    refine ⟨rfl, fun _ => rfl, ?_⟩
    show (m'.regs 4).toNat % 8 = 0
    rw [sp2, spNat]; omega
  refine ⟨2, ⟨x₂, world⟩, ?_⟩
  exact exit_of_quiet (runtime := runtime)
    (halt := x86Halt abi) (stuck := X86Stuck code costs)
    (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code relocs costs mabi prog ret dep start)
    (.succ qp₀ step₀ (.succ qp₁ step₁ (.zero _))) qp₂ step₂ (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) rfl world
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩

/-- **`TailJmpFunc g` to a function** (not a thunk): one `jmp rel32` to op 0 of `g`, the frame down
(`FrameDepth.tailFunc`); the callee runs in the same activation (same frames, same entry SP). -/
theorem tailFuncGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {g : Std.U32} {de : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpFunc g)) (thunk : tbl.thunkOf g.val = none)
    (inb : g.val < prog.funcs.length)
    (flat : dep ms.func ms.m.pc = false) (flat0 : dep g.val 0 = false)
    (hs : X86BytesAt code t.cpu.pc (jmp32Bytes de))
    (target : x86Target t.cpu.pc 5 de = some (opAddrOf prog g.val 0))
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1)) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b0, lo, hi, ch, -, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hs target zone
  have regs := rel.match_.2
  obtain ⟨notExtern, noReloc⟩ := zone.2.1
  let x₂ : X86St := { x with pc := opAddrOf prog g.val 0 }
  have step₀ : (x86LTSR code relocs dataAddr).step x none x₂ := by
    refine x86LTSR_step_of notExtern noReloc (x86_step hs (decode_jmp32 de) ?_)
    rw [jmp32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.jmp
    convert target using 2
    exact le32val_le32 de
  have qp₀ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hs (decode_jmp32 de) (by
      rintro ⟨d', r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  let m' := x86TailState ms.m (prog.consts g.val)
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms []
      { ms with m := m', func := g.val, entered := false } :=
    MachEvStep.tailFunc running hop thunk inb (x86TailState_post ms.m (prog.consts g.val))
  have rel' : IsaMachEvRelX86 mabi prog { ms with m := m', func := g.val, entered := false } x₂ :=
    { match_ := ⟨rfl, x86TailState_rel (s := x) regs _ _⟩
      ctx := rel.ctx, stackLo := rel.stackLo, stackTop := rel.stackTop, sep := rel.sep }
  have top' : TopRet mabi dep prog { ms with m := m', func := g.val, entered := false } :=
    ⟨b0, lo, hi, ch, fun h => absurd h (by show ¬ dep g.val 0 = true; rw [flat0]; decide), by
      show ms.m.regs 4 = if dep g.val 0 then actSp b0 ms.frames -
        BitVec.ofNat 64 (prog.frameSize g.val) else actSp b0 ms.frames
      rw [flat0]; exact hsp⟩
  have facts' : TopFacts dep prog { ms with m := m', func := g.val, entered := false } := by
    refine ⟨rfl, fun h => ?_, facts.2.2⟩
    change dep g.val 0 = true at h
    rw [flat0] at h; cases h
  refine ⟨0, ⟨x, world⟩, ?_⟩
  exact exit_of_quiet (runtime := runtime)
    (halt := x86Halt abi) (stuck := X86Stuck code costs)
    (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code relocs costs mabi prog ret dep start)
    (.zero _) qp₀ step₀ (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world
    ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', allStart _ _, hw⟩⟩

/-- The Mach state after a call: the return address `ra` pushed below SP, op 0 with constants
`env` (x86-64: no register clobbered). -/
def callMState (m : MState) (ra : BitVec 64) (env : MachConsts) : MState :=
  { m with regs := Function.update m.regs 4 (m.regs 4 - 8), mem := m.mem.write64 (m.regs 4 - 8) ra, pc := 0, env := env, flags := none, mulOverflow := none, xflags := none }

/-- **`CallFunc g` to a function** (not a thunk): one `call rel32` pushes the address of the next op
and enters `g` at op 0 with its frame down; the caller's activation becomes a ghost frame whose
entry SP is the callee's (`FrameChain`: 8 below the caller's body SP, calls run with the frame up). -/
theorem callFuncGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {g : Std.U32} {n : Std.U32} {d : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hop : prog.opAt ms.func ms.m.pc = some (.CallFunc g n)) (thunk : tbl.thunkOf g.val = none)
    (inb : g.val < prog.funcs.length)
    (room : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (up : dep ms.func ms.m.pc = true) (upNext : dep ms.func (ms.m.pc + 1) = true)
    (entry0 : dep g.val 0 = false)
    (hs : X86BytesAt code t.cpu.pc (call32Bytes d))
    (target : x86Target t.cpu.pc 5 d = some (opAddrOf prog g.val 0))
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 5) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b0, lo, hi, ch, roomT, hsp⟩ := top
  have roomE := roomT up
  rw [up] at hsp
  simp only [↓reduceIte] at hsp
  generalize he : actSp b0 ms.frames = e at hsp roomE
  obtain ⟨x, world⟩ := t
  simp only at rel hs target zone next
  have regs := rel.match_.2
  have x4 : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  obtain ⟨notExtern, noReloc⟩ := zone.2.1
  let x' : X86St := x.call 5 (opAddrOf prog g.val 0)
  have step₀ : (x86LTSR code relocs dataAddr).step x none x' := by
    refine x86LTSR_step_of notExtern noReloc (x86_step hs (decode_call32 d) ?_)
    rw [call32Bytes_length]
    simp only [le32, List.map_cons, List.map_nil]
    apply ExecX86.call
    convert target using 2
    exact le32val_le32 d
  have qp₀ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hs (decode_call32 d) (by
      rintro ⟨d', r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + 5) := by
    rw [← next]; simp [opAddrOf]
  let m' := callMState ms.m (prog.retAddr ms.func (ms.m.pc + 1)) (prog.consts g.val)
  have post : CallPost Arch.x86 (prog.retAddr ms.func (ms.m.pc + 1)) ms.m (prog.consts g.val) m' := by
    refine ⟨by simp [m', callMState, Arch.x86], by simp [m', callMState, Arch.x86], fun r _ h4 _ => ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    simp [m', callMState, Function.update_of_ne (show r ≠ 4 from h4)]
  have room' : ms.stackLo.toNat + Arch.x86.raPush ≤ (ms.m.regs Arch.x86.spReg).toNat := room
  have edge := MachEvStep.callFunc (arch := Arch.x86) (abi := mabi) (tbl := tbl) (runtime := runtime)
    running hop thunk inb room' post
  have sp8 : (ms.m.regs 4 - 8).toNat = (ms.m.regs 4).toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]; rfl
  have sp' : m'.regs 4 = ms.m.regs 4 - 8 := by simp [m', callMState]
  have regs2 : RegsRelX86 m' x' := by
    refine ⟨fun q hq => ?_, fun a b h => by simp [m', callMState] at h, ?_,
      fun ov h => by simp [m', callMState] at h, fun src h => by simp [m', callMState] at h⟩
    · simp only [x', X86St.call, X86St.write, m', callMState]
      by_cases h : q = 4
      · subst h; simp [x4]
      · simp [Function.update_of_ne h, regs.tracked q hq]
    · simp only [x', X86St.call, X86St.write, m', callMState]; rw [regs.mem, x4, ra]
  have stTop := rel.stackTop
  change (ms.m.regs 4).toNat ≤ ms.stackTop.toNat at stTop
  have hfar : Far (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) (ms.m.regs 4 - 8) :=
    Far.symm (apart_ctx rel.sep trivial (by rw [sp8]; omega) (by rw [sp8]; omega))
  have hl : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) := by
    simp only [m', callMState]; exact read64_write64_far _ _ _ _ hfar
  let ms2 : State W := { ms with m := m', func := g.val, entered := false, frames := ⟨ms.func, ms.m.pc + 1, m'.regs Arch.x86.spReg⟩ :: ms.frames }
  have rel2 : IsaMachEvRelX86 mabi prog ms2 x' := by
    refine ⟨⟨rfl, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show m'.regs 15 = ms.proc.ctxAddr
      simp only [m', callMState]; rw [Function.update_of_ne (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 4).toNat
      rw [sp', sp8]; omega
    · show (m'.regs 4).toNat ≤ ms.stackTop.toNat
      rw [sp', sp8]; omega
    · have h := rel.sep
      have hwc : ctxWord mabi ms2 .heapLimit = ctxWord mabi ms .heapLimit := hl
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
      · show (m'.regs 13).toNat ≤ _
        simp only [m', callMState]; rw [Function.update_of_ne (by decide)]; exact h.1
      · show _ ≤ (m'.regs 13).toNat
        simp only [m', callMState]; rw [Function.update_of_ne (by decide)]; exact h.2.2.2.1
  have hv : (BitVec.ofNat 64 (prog.frameSize ms.func)).toNat = prog.frameSize ms.func :=
    Nat.mod_eq_of_lt (by have := e.isLt; omega)
  have spNat : (ms.m.regs 4).toNat = e.toNat - prog.frameSize ms.func := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; omega), hv]
  have al := facts.2.2
  have top2 : TopRet mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, ⟨?_, upNext, ?_, ?_, ch⟩, fun h => absurd h (by
      show ¬ dep g.val 0 = true; rw [entry0]; decide), ?_⟩
    · show (m'.regs Arch.x86.spReg).toNat + 8 + prog.frameSize ms.func = (actSp b0 ms.frames).toNat
      show (m'.regs 4).toNat + 8 + _ = _
      rw [sp', sp8, he]; omega
    · show (m'.regs 4).toNat + 8 ≤ ms.stackTop.toNat
      rw [sp', sp8]; omega
    · show (m'.regs 4).toNat % 8 = 0
      rw [sp', sp8]; omega
    · show m'.regs 4 = if dep g.val 0 then _ else m'.regs Arch.x86.spReg
      rw [entry0]; rfl
  have facts2 : TopFacts dep prog ms2 := by
    refine ⟨rfl, fun h => absurd h (by show ¬ dep g.val 0 = true; rw [entry0]; decide), ?_⟩
    show (m'.regs 4).toNat % 8 = 0
    rw [sp', sp8]; omega
  refine ⟨0, ⟨x, world⟩, ?_⟩
  exact exit_of_quiet (runtime := runtime)
    (halt := x86Halt abi) (stuck := X86Stuck code costs)
    (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code relocs costs mabi prog ret dep start)
    (.zero _) qp₀ step₀ (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩

/-- **`CallInd r` to a function** (`funcAt` of the register): `call r64` to the function value's
x-entry, whose `jmp rel32` enters op 0; otherwise as `callFuncGen_plan`. -/
theorem callIndGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {n : Std.U32} {f : Nat} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hop : prog.opAt ms.func ms.m.pc = some (.CallInd r n)) (hr16 : r.val < 16)
    (hfun : prog.funcAt (ms.m.regs r.val) = some f) (inb : f < prog.funcs.length)
    (room : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (up : dep ms.func ms.m.pc = true) (upNext : dep ms.func (ms.m.pc + 1) = true)
    (entry0 : dep f 0 = false)
    (hs : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + bs.length)
    (stub : XEntryStub code relocs costs mabi prog (ms.m.regs r.val).toNat f)
    (real : mabi = Sim.F0.AbiWitness.abiReal) (xs : XExtraSep mabi prog ms)
    (hn : prog.nparams f ≤ mabi.xMax) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  subst real
  obtain ⟨b0, lo, hi, ch, roomT, hsp⟩ := top
  have roomE := roomT up
  rw [up] at hsp
  simp only [↓reduceIte] at hsp
  generalize he : actSp b0 ms.frames = e at hsp roomE
  obtain ⟨x, world⟩ := t
  simp only at rel hs zone next
  have regs := rel.match_.2
  have x4 : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  obtain ⟨notExtern, noReloc⟩ := zone.2.1
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  let x₁ : X86St := x.call bs.length (x.r (r.bv.setWidth 4).toNat).toNat
  have pc₁ : x₁.pc = (ms.m.regs r.val).toNat := by show (x.r _).toNat = _; rw [hv]
  have step₀ : (x86LTSR code relocs dataAddr).step x none x₁ :=
    x86LTSR_step_of notExtern noReloc (x86_step hs hd (ExecX86.callReg (s := x)))
  have qp₀ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hs hd (by
      rintro ⟨d', r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + bs.length) := by
    rw [← next]; simp [opAddrOf]
  let m₁ := callMState ms.m (prog.retAddr ms.func (ms.m.pc + 1)) (prog.consts f)
  have post : CallPost Arch.x86 (prog.retAddr ms.func (ms.m.pc + 1)) ms.m (prog.consts f) m₁ := by
    refine ⟨by simp [m₁, callMState, Arch.x86], by simp [m₁, callMState, Arch.x86], fun r _ h4 _ => ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    simp [m₁, callMState, Function.update_of_ne (show r ≠ 4 from h4)]
  -- the x-entry's whole stub (`xentryOutX86`): loads, then the shift past six parameters into the
  -- x registers (`XExtraSep` places the buffer apart from the stack and every `ctx` word)
  have sp8 : (ms.m.regs 4 - 8).toNat = (ms.m.regs 4).toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]; rfl
  have stTop := rel.stackTop
  change (ms.m.regs 4).toNat ≤ ms.stackTop.toNat at stTop
  have topLt := ms.stackTop.isLt
  have pl := xs.placed
  have hn256 : prog.nparams f ≤ 256 := hn
  let xW : Nat → BitVec 64 := fun i => MachEv.xWord Sim.F0.AbiWitness.abiReal ms i
  have apartRA : ∀ i < 256, Sim.F0.Apart8
      (MachEv.xAddr Sim.F0.AbiWitness.abiReal ms.proc.ctxAddr
        (ctxWord Sim.F0.AbiWitness.abiReal ms .xExtra) i) (ms.m.regs 4 - 8) := fun i hi =>
    MachEv.apart8_of_num
      (MachEv.stack_xAddr_num rel.sep pl (a := (ms.m.regs 4 - 8).toNat) (by rw [sp8]; omega)
        (by rw [sp8]; omega) hi).symm
      (MachEv.xAddr_nw rel.sep pl hi) (by rw [sp8]; omega)
  have r15 : m₁.regs 15 = ms.proc.ctxAddr := by
    simp only [m₁, callMState]; rw [Function.update_of_ne (by decide)]; exact rel.ctx
  have hP : m₁.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 232) =
      ctxWord Sim.F0.AbiWitness.abiReal ms .xExtra := by
    have hfarX : Far (ms.proc.ctxAddr + BitVec.ofNat 64 (Sim.F0.AbiWitness.abiReal.ctxOff .xExtra))
        (ms.m.regs 4 - 8) :=
      Far.symm (apart_ctx rel.sep trivial (by rw [sp8]; omega) (by rw [sp8]; omega))
    simp only [m₁, callMState]; exact read64_write64_far _ _ _ _ hfarX
  have hW : ∀ i < prog.nparams f, m₁.mem.read64 (MachEv.xAddr Sim.F0.AbiWitness.abiReal
      ms.proc.ctxAddr (ctxWord Sim.F0.AbiWitness.abiReal ms .xExtra) i) = xW i := by
    intro i hi
    simp only [m₁, callMState, xW]
    rw [Sim.F0.read64_write64_apart _ _ _ _ (apartRA i (by omega)), MachEv.xWord_xAddr]
  let m' := MachEv.xentryOutX86 xW (prog.nparams f) m₁
  have xpost : MachEv.XEntryPost Arch.x86 Sim.F0.AbiWitness.abiReal ms.proc.ctxAddr
      (ctxWord Sim.F0.AbiWitness.abiReal ms .xExtra) xW (prog.nparams f) m₁ m' :=
    MachEv.xentryOutX86_post rel.sep pl hn256 m₁ r15 hP hW
  have room' : ms.stackLo.toNat + Arch.x86.raPush ≤ (ms.m.regs Arch.x86.spReg).toNat := room
  have edge := MachEvStep.callInd (arch := Arch.x86) (abi := Sim.F0.AbiWitness.abiReal) (tbl := tbl)
    (runtime := runtime) running hop hfun inb room' post xpost
  have keepM : ∀ q, q ∉ Arch.x86.cArgs → q ≠ 10 → q ≠ 11 → m'.regs q = m₁.regs q :=
    fun q hq h10 h11 => MachEv.xentryOutX86_regs hq h10 h11
  have sp' : m'.regs 4 = ms.m.regs 4 - 8 := by
    rw [keepM 4 (by simp [Arch.x86]) (by decide) (by decide)]; simp [m₁, callMState]
  have regs1 : RegsRelX86 m₁ x₁ := by
    refine ⟨fun q hq => ?_, fun a b h => by simp [m₁, callMState] at h, ?_,
      fun ov h => by simp [m₁, callMState] at h, fun src h => by simp [m₁, callMState] at h⟩
    · simp only [x₁, X86St.call, X86St.write, m₁, callMState]
      by_cases h : q = 4
      · subst h; simp [x4]
      · simp [Function.update_of_ne h, regs.tracked q hq]
    · simp only [x₁, X86St.call, X86St.write, m₁, callMState]; rw [regs.mem, x4, ra]
  have hfar : Far (ms.proc.ctxAddr + BitVec.ofNat 64 (Sim.F0.AbiWitness.abiReal.ctxOff .heapLimit))
      (ms.m.regs 4 - 8) :=
    Far.symm (apart_ctx rel.sep trivial (by rw [sp8]; omega) (by rw [sp8]; omega))
  have h6 : Arch.x86.cArgs.length = 6 := rfl
  have hl : m'.mem.read64 (ms.proc.ctxAddr +
      BitVec.ofNat 64 (Sim.F0.AbiWitness.abiReal.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr +
        BitVec.ofNat 64 (Sim.F0.AbiWitness.abiReal.ctxOff .heapLimit)) := by
    rw [xpost.2.2.2.2.1, MachEv.xentryMem_eq_shiftMem]
    refine (MachEv.shiftMem_read _ _ _ _ _ _ fun j hj => ?_).trans ?_
    · exact MachEv.apart8_of_num
        (MachEv.ctx_xAddr_num rel.sep pl (f := .heapLimit) trivial (by decide) (by omega)
          (fun _ => Or.inl (show 8 + 8 ≤ 104 + 8 * j by omega)))
        (rel.sep.2.2.1 .heapLimit trivial).1 (MachEv.xAddr_nw rel.sep pl (by omega))
    · simp only [m₁, callMState]; exact read64_write64_far _ _ _ _ hfar
  have xw : ∀ i < min (prog.nparams f) 6, m₁.mem.read64 (ms.proc.ctxAddr +
      BitVec.ofNat 64 (Sim.F0.AbiWitness.abiReal.ctxOff (.xReg i))) = xW i := by
    intro i hi
    have hi16 : i < Sim.F0.AbiWitness.abiReal.xRegs := show i < 16 by omega
    have hfar' : Far (ms.proc.ctxAddr + BitVec.ofNat 64 (Sim.F0.AbiWitness.abiReal.ctxOff (.xReg i)))
        (ms.m.regs 4 - 8) :=
      Far.symm (apart_ctx rel.sep hi16 (by rw [sp8]; omega) (by rw [sp8]; omega))
    simp only [m₁, callMState, xW]
    rw [MachEv.xWord_lt hi16]
    exact read64_write64_far _ _ _ _ hfar'
  obtain ⟨y, ypc, regs2, hlane⟩ := xentry_lane (dataAddr := dataAddr) (reds := reds) (abi := abi) quiet pcOf
    (x₁ := x₁) (by rw [pc₁]; exact stub) regs1 r15 xw
  have pc0 : m'.pc = 0 := xpost.2.2.2.1
  have env0 : m'.env = prog.consts f := xpost.2.2.2.2.2.1
  let ms2 : State W := { ms with m := m', func := f, entered := false, frames := ⟨ms.func, ms.m.pc + 1, m'.regs Arch.x86.spReg⟩ :: ms.frames }
  have rel2 : IsaMachEvRelX86 Sim.F0.AbiWitness.abiReal prog ms2 y := by
    refine ⟨⟨by show y.pc = opAddrOf prog f m'.pc; rw [pc0]; exact ypc, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show m'.regs 15 = ms.proc.ctxAddr
      rw [keepM 15 (by simp [Arch.x86]) (by decide) (by decide)]
      simp only [m₁, callMState]; rw [Function.update_of_ne (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 4).toNat
      rw [sp', sp8]; omega
    · show (m'.regs 4).toNat ≤ ms.stackTop.toNat
      rw [sp', sp8]; omega
    · have h := rel.sep
      have hwc : ctxWord Sim.F0.AbiWitness.abiReal ms2 .heapLimit = ctxWord Sim.F0.AbiWitness.abiReal ms .heapLimit := hl
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, fun a ha hlim => ?_⟩
      · show (m'.regs 13).toNat ≤ _
        rw [keepM 13 (by simp [Arch.x86]) (by decide) (by decide)]
        simp only [m₁, callMState]; rw [Function.update_of_ne (by decide)]; exact h.1
      · show _ ≤ (m'.regs 13).toNat
        rw [keepM 13 (by simp [Arch.x86]) (by decide) (by decide)]
        simp only [m₁, callMState]; rw [Function.update_of_ne (by decide)]; exact h.2.2.2.1
      · show ms.proc.ctxAddrs a = false
        exact h.2.2.2.2.2 a ha hlim
  have hv : (BitVec.ofNat 64 (prog.frameSize ms.func)).toNat = prog.frameSize ms.func :=
    Nat.mod_eq_of_lt (by have := e.isLt; omega)
  have spNat : (ms.m.regs 4).toNat = e.toNat - prog.frameSize ms.func := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; omega), hv]
  have al := facts.2.2
  have top2 : TopRet Sim.F0.AbiWitness.abiReal dep prog ms2 := by
    refine ⟨b0, lo, hi, ⟨?_, upNext, ?_, ?_, ch⟩, fun h => absurd h (by
      show ¬ dep f m'.pc = true; rw [pc0, entry0]; decide), ?_⟩
    · show (m'.regs Arch.x86.spReg).toNat + 8 + prog.frameSize ms.func = (actSp b0 ms.frames).toNat
      show (m'.regs 4).toNat + 8 + _ = _
      rw [sp', sp8, he]; omega
    · show (m'.regs 4).toNat + 8 ≤ ms.stackTop.toNat
      rw [sp', sp8]; omega
    · show (m'.regs 4).toNat % 8 = 0
      rw [sp', sp8]; omega
    · show m'.regs 4 = if dep f m'.pc then _ else m'.regs Arch.x86.spReg
      rw [pc0, entry0]; rfl
  have facts2 : TopFacts dep prog ms2 := by
    refine ⟨env0, fun h => absurd h (by show ¬ dep f m'.pc = true; rw [pc0, entry0]; decide), ?_⟩
    show (m'.regs 4).toNat % 8 = 0
    rw [sp', sp8]; omega
  rcases hlane with rfl | ⟨k, u, qrun, qu, last⟩
  · refine ⟨0, ⟨x, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := x86Halt abi) (stuck := X86Stuck code costs)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 Sim.F0.AbiWitness.abiReal prog tbl))
      (Block := X86Block code relocs costs Sim.F0.AbiWitness.abiReal prog ret dep start)
      (.zero _) qp₀ step₀ (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world
      ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩
  · refine ⟨k + 1, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := x86Halt abi) (stuck := X86Stuck code costs)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 Sim.F0.AbiWitness.abiReal prog tbl))
      (Block := X86Block code relocs costs Sim.F0.AbiWitness.abiReal prog ret dep start)
      (.succ qp₀ step₀ qrun) qu last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world
      ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩

/-- **`CallInd r` to `beamc_xret`** (`callXret`, E2-APPLYMFA-RESTATE): `call r64` pushes the address
of the next op and lands on the stub, whose `mov rax, [r15 + 104]; ret` loads `x_regs[0]` and returns
to the next op: the same activation, SP and frames as before, `rax` the x register. -/
theorem callXretGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {n : Std.U32} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms) (allStart : ∀ f k, start f k = true)
    (hop : prog.opAt ms.func ms.m.pc = some (.CallInd r n)) (hr16 : r.val < 16)
    (hx : ms.m.regs r.val = prog.xret) (hnone : prog.funcAt prog.xret = none)
    (room : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc)
    (hs : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 2, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + bs.length)
    (xload : X86BytesAt code prog.xret.toNat xretLoadBytes)
    (xret : X86BytesAt code (prog.xret.toNat + 4) retBytes)
    (xzone : X86PlainZone code relocs costs prog.xret.toNat (prog.xret.toNat + 5))
    (xoff : mabi.ctxOff (.xReg 0) = 104) (x0 : 0 < mabi.xRegs) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hs zone next
  have regs := rel.match_.2
  have x4 : x.r 4 = ms.m.regs 4 := regs.tracked 4 (Or.inl (by decide))
  have ctx : x.r 15 = ms.proc.ctxAddr := by
    rw [regs.tracked 15 (Or.inl (by decide))]; exact rel.ctx
  obtain ⟨notExtern, noReloc⟩ := zone.2.1
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  -- `call r64`
  let x₁ : X86St := x.call bs.length (x.r (r.bv.setWidth 4).toNat).toNat
  have pc₁ : x₁.pc = prog.xret.toNat := by show (x.r _).toNat = _; rw [hv, hx]
  have step₀ : (x86LTSR code relocs dataAddr).step x none x₁ :=
    x86LTSR_step_of notExtern noReloc (x86_step hs hd (ExecX86.callReg (s := x)))
  have qp₀ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hs hd (by
      rintro ⟨d', r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  -- `mov rax, [r15 + 104]`
  have dload : decodeX86 (xretLoadBytes.map (·.bv)) =
      some ⟨0, true, [0x8B], 0, some (.mem 15 104#32), []⟩ := by decide
  let x₂ : X86St := (x₁.write 0 (x₁.mem.read64 (x₁.addr 15 104#32))).adv xretLoadBytes.length
  have xload₁ : X86BytesAt code x₁.pc xretLoadBytes := by rw [pc₁]; exact xload
  obtain ⟨-, notExtern₁, noReloc₁⟩ := xzone.at (by omega) (by omega) xload₁ dload
    (by rw [pc₁]; simp only [xretLoadBytes, List.length_cons, List.length_nil]; omega)
  have step₁ : (x86LTSR code relocs dataAddr).step x₁ none x₂ :=
    x86LTSR_step_of notExtern₁ noReloc₁ (x86_step xload₁ dload ExecX86.load64)
  have qp₁ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf xzone (by omega)
    (by omega) xload₁ dload (by
      rintro ⟨d, r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  -- `ret`
  have pc₂ : x₂.pc = prog.xret.toNat + 4 := by show x₁.pc + 4 = _; rw [pc₁]
  have dret : decodeX86 (retBytes.map (·.bv)) = some ⟨0, false, [0xC3], 0, none, []⟩ := by decide
  have xret₂ : X86BytesAt code x₂.pc retBytes := by rw [pc₂]; exact xret
  obtain ⟨-, notExtern₂, noReloc₂⟩ := xzone.at (by omega) (by omega) xret₂ dret
    (by rw [pc₂]; simp only [retBytes, List.length_cons, List.length_nil]; omega)
  have step₂ : (x86LTSR code relocs dataAddr).step x₂ none x₂.ret :=
    x86LTSR_step_of notExtern₂ noReloc₂ (x86_step xret₂ dret ExecX86.ret)
  have qp₂ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf xzone (by omega)
    (by omega) xret₂ dret (by
      rintro ⟨d, r', heq, -⟩; simp only [Inst.mk.injEq] at heq; exact absurd heq.1 (by decide))
  -- the machine side
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + bs.length) := by
    rw [← next]; simp [opAddrOf]
  let m₁ := callMState ms.m (prog.retAddr ms.func (ms.m.pc + 1)) (prog.consts ms.func)
  have post : CallPost Arch.x86 (prog.retAddr ms.func (ms.m.pc + 1)) ms.m (prog.consts ms.func) m₁ := by
    refine ⟨by simp [m₁, callMState, Arch.x86], by simp [m₁, callMState, Arch.x86], fun r _ h4 _ => ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    simp [m₁, callMState, Function.update_of_ne (show r ≠ 4 from h4)]
  let m0 : MState := m₁.set Arch.x86.retReg (ctxWord mabi ms (.xReg 0))
  let m' : MState := retMState m0 (ms.m.pc + 1) (prog.consts ms.func)
  have rpost : RetPost Arch.x86 m0 (prog.consts ms.func) (ms.m.pc + 1) m' := by
    refine ⟨by simp [m', m0, retMState, MState.set, Arch.x86], fun q _ hq => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [m', retMState, Function.update_of_ne (show q ≠ 4 from hq)]
  have room' : ms.stackLo.toNat + Arch.x86.raPush ≤ (ms.m.regs Arch.x86.spReg).toNat := room
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := m' } :=
    MachEvStep.callXret running hop hx hnone room' post rpost
  have sp8 : (ms.m.regs 4 - 8).toNat = (ms.m.regs 4).toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 8 ≤ _; omega)]; rfl
  have stTop := rel.stackTop
  change (ms.m.regs 4).toNat ≤ ms.stackTop.toNat at stTop
  have hfar : Far (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff (.xReg 0))) (ms.m.regs 4 - 8) :=
    Far.symm (apart_ctx rel.sep (show 0 < mabi.xRegs from x0) (by rw [sp8]; omega)
      (by rw [sp8]; omega))
  have rax₂ : x₂.r 0 = ctxWord mabi ms (.xReg 0) := by
    have e1 : x₂.r 0 = x₁.mem.read64 (x.r 15 + (104#32).signExtend 64) := by
      simp [x₂, x₁, X86St.adv, X86St.write, X86St.addr, X86St.call]
    rw [e1]
    simp only [x₁, X86St.call, X86St.write]
    rw [ctx, x4, regs.mem]
    have e2 : (104#32 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (mabi.ctxOff (.xReg 0)) := by
      rw [xoff]; rfl
    rw [e2, read64_write64_far _ _ _ _ hfar]; rfl
  have sp₂ : x₂.r 4 = ms.m.regs 4 - 8 := by simp [x₂, x₁, X86St.adv, X86St.write, X86St.call, x4]
  have mem₂ : x₂.mem = m₁.mem := by
    simp only [x₂, x₁, X86St.adv, X86St.write, X86St.call, m₁, callMState]
    rw [regs.mem, x4, ra]
  have m'regs : ∀ q, m'.regs q = if q = 4 then ms.m.regs 4 else
      if q = 0 then ctxWord mabi ms (.xReg 0) else ms.m.regs q := by
    intro q
    simp only [m', m0, m₁, retMState, callMState, MState.set, Arch.x86]
    by_cases h4 : q = 4
    · subst h4; simp
    · by_cases h0 : q = 0
      · subst h0; simp
      · simp [h4, h0]
  have retPc : (x₂.mem.read64 (x₂.r 4)).toNat = opAddrOf prog ms.func (ms.m.pc + 1) := by
    rw [mem₂, sp₂]
    simp only [m₁, callMState]
    rw [Memory.read64_write64_same]; rfl
  let ms2 : State W := { ms with m := m' }
  have regs2 : RegsRelX86 m' x₂.ret := by
    refine ⟨fun q hq => ?_, fun a b h => by simp [m', retMState] at h, ?_,
      fun ov h => by simp [m', retMState] at h, fun src h => by simp [m', retMState] at h⟩
    · rw [m'regs]
      simp only [X86St.ret, X86St.write]
      by_cases h4 : q = 4
      · subst h4; simp [sp₂]
      · by_cases h0 : q = 0
        · subst h0; simp [rax₂]
        · rw [Function.update_of_ne (show q ≠ (4 : BitVec 4).toNat by simpa using h4), if_neg h4, if_neg h0]
          simp only [x₂, x₁, X86St.adv, X86St.write, X86St.call]
          rw [Function.update_of_ne (show q ≠ (0 : BitVec 4).toNat by simpa using h0),
            Function.update_of_ne (show q ≠ (4 : BitVec 4).toNat by simpa using h4)]
          exact regs.tracked q hq
    · simp only [X86St.ret, X86St.write, m', retMState, m0, MState.set]; exact mem₂
  have rel2 : IsaMachEvRelX86 mabi prog ms2 x₂.ret := by
    refine ⟨⟨?_, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show (x₂.mem.read64 (x₂.r 4)).toNat = opAddrOf prog ms.func (ms.m.pc + 1)
      exact retPc
    · show m'.regs 15 = ms.proc.ctxAddr
      rw [m'regs, if_neg (by decide), if_neg (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 4).toNat
      rw [m'regs, if_pos rfl]; have := rel.stackLo; exact this
    · show (m'.regs 4).toNat ≤ ms.stackTop.toNat
      rw [m'regs, if_pos rfl]; exact stTop
    · have h := rel.sep
      have hwc : ctxWord mabi ms2 .heapLimit = ctxWord mabi ms .heapLimit := by
        have hfar' : Far (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) (ms.m.regs 4 - 8) :=
          Far.symm (apart_ctx rel.sep trivial (by rw [sp8]; omega) (by rw [sp8]; omega))
        simp only [ctxWord, ms2, m', m0, retMState, MState.set, m₁, callMState]
        exact read64_write64_far _ _ _ _ hfar'
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2⟩
      show (m'.regs 13).toNat ≤ _
      rw [m'regs, if_neg (by decide), if_neg (by decide)]; exact h.1
  have sp' : m'.regs 4 = ms.m.regs 4 := by rw [m'regs, if_pos rfl]
  have top2 : TopRet mabi dep prog ms2 := by
    obtain ⟨b, lo, hi, ch, roomT, hsp⟩ := top
    exact ⟨b, lo, hi, ch, fun h => roomT (by rw [← depth]; exact h),
      by show m'.regs 4 = if dep ms.func (ms.m.pc + 1) then _ else _; rw [sp', depth]; exact hsp⟩
  have facts2 : TopFacts dep prog ms2 := by
    obtain ⟨henv, hent, hal⟩ := facts
    refine ⟨rfl, fun h => hent (by rw [← depth]; exact h), ?_⟩
    show (m'.regs 4).toNat % 8 = 0; rw [sp']; exact hal
  refine ⟨2, ⟨x₂, world⟩, ?_⟩
  exact exit_of_quiet (runtime := runtime)
    (halt := x86Halt abi) (stuck := X86Stuck code costs)
    (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 mabi prog tbl))
    (Block := X86Block code relocs costs mabi prog ret dep start)
    (.succ qp₀ step₀ (.succ qp₁ step₁ (.zero _))) qp₂ step₂ (k := 1) (by omega)
    (RelSeg.cons edge (.nil _)) rfl world
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩

/-- **`TailJmpInd r` to a function** at any call depth (`tailInd_plan` without `frames = []`). -/
theorem tailIndGen_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {r : Std.U8} {f : Nat} {bs : List Std.U8}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms) (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))
    (hr16 : r.val < 16) (hfun : prog.funcAt (ms.m.regs r.val) = some f)
    (hlt : f < prog.funcs.length)
    (stub : XEntryStub code relocs costs mabi prog (ms.m.regs r.val).toNat f)
    (real : mabi = Sim.F0.AbiWitness.abiReal) (xs : XExtraSep mabi prog ms)
    (hn : prog.nparams f ≤ mabi.xMax)
    (flat : dep ms.func ms.m.pc = false) (flat0 : dep f 0 = false) (start0 : start f 0 = true)
    (facts : TopFacts dep prog ms) (hb : X86BytesAt code t.cpu.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some ⟨0, false, [0xFF], 4, some (.reg (r.bv.setWidth 4)), []⟩)
    (zone : X86PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 1)) :
    ∃ k u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) k t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  subst real
  obtain ⟨b0, lo, hi, ch, -, hsp⟩ := top
  rw [flat] at hsp
  simp only [Bool.false_eq_true, ↓reduceIte] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hb zone
  have regs := rel.match_.2
  have hv : x.r (r.bv.setWidth 4).toNat = ms.m.regs r.val := by
    rw [x86_reg4 r hr16]; exact regs.regs r.val hr16
  have notNan : ∀ {s : X86St} {i : Inst}, i.pfx = 0 → ¬ X86NanSelf s i := by
    rintro s i hp ⟨d', r', heq, -⟩
    rw [heq] at hp; simp at hp
  -- `jmp r64` to the x-entry
  obtain ⟨notExtern, noReloc⟩ := zone.2.1
  let x₁ : X86St := { x with pc := (x.r (r.bv.setWidth 4).toNat).toNat }
  have pc₁ : x₁.pc = (ms.m.regs r.val).toNat := by show (x.r _).toNat = _; rw [hv]
  have step₀ : (x86LTSR code relocs dataAddr).step x none x₁ :=
    x86LTSR_step_of notExtern noReloc (x86_step hb hd (ExecX86.jmpReg (s := x)))
  have qp₀ := quietPoint_of (dataAddr := dataAddr) (relocs := relocs) (reds := reds) quiet pcOf zone (Nat.le_refl _)
    (Nat.lt_succ_self _) hb hd (notNan rfl)
  let m₁ := x86TailState ms.m (prog.consts f)
  -- the x-entry's whole stub (`xentryOutX86`), its shift into the x registers past six parameters
  have pl := xs.placed
  have hn256 : prog.nparams f ≤ 256 := hn
  have h6 : Arch.x86.cArgs.length = 6 := rfl
  let xW : Nat → BitVec 64 := fun i => MachEv.xWord Sim.F0.AbiWitness.abiReal ms i
  have r15 : m₁.regs 15 = ms.proc.ctxAddr := rel.ctx
  let m' := MachEv.xentryOutX86 xW (prog.nparams f) m₁
  have xpost : MachEv.XEntryPost Arch.x86 Sim.F0.AbiWitness.abiReal ms.proc.ctxAddr (ctxWord Sim.F0.AbiWitness.abiReal ms .xExtra) xW
      (prog.nparams f) m₁ m' :=
    MachEv.xentryOutX86_post rel.sep pl hn256 m₁ r15 rfl
      (fun i _ => (MachEv.xWord_xAddr Sim.F0.AbiWitness.abiReal ms i).symm)
  have keepM : ∀ q, q ∉ Arch.x86.cArgs → q ≠ 10 → q ≠ 11 → m'.regs q = ms.m.regs q :=
    fun q hq h10 h11 => MachEv.xentryOutX86_regs hq h10 h11
  have edge : MachEvStep Arch.x86 Sim.F0.AbiWitness.abiReal prog tbl runtime ms []
      { ms with m := m', func := f, entered := false } :=
    MachEvStep.tailInd running hop hfun hlt (x86TailState_post ms.m (prog.consts f)) xpost
  have regs1 : RegsRelX86 m₁ x₁ := x86TailState_rel (s := x) regs _ _
  have hl : ctxWord Sim.F0.AbiWitness.abiReal { ms with m := m', func := f, entered := false } .heapLimit =
      ctxWord Sim.F0.AbiWitness.abiReal ms .heapLimit := by
    show m'.mem.read64 _ = ms.m.mem.read64 _
    rw [xpost.2.2.2.2.1, MachEv.xentryMem_eq_shiftMem]
    refine (MachEv.shiftMem_read _ _ _ _ _ _ fun j hj => ?_).trans rfl
    exact MachEv.apart8_of_num
      (MachEv.ctx_xAddr_num rel.sep pl (f := .heapLimit) trivial (by decide) (by omega)
        (fun _ => Or.inl (show 8 + 8 ≤ 104 + 8 * j by omega)))
      (rel.sep.2.2.1 .heapLimit trivial).1 (MachEv.xAddr_nw rel.sep pl (by omega))
  obtain ⟨y, ypc, regs2, hlane⟩ := xentry_lane (dataAddr := dataAddr) (reds := reds) (abi := abi) quiet pcOf
    (x₁ := x₁) (by rw [pc₁]; exact stub) regs1 r15
    (fun i hi => (MachEv.xWord_lt (show i < Sim.F0.AbiWitness.abiReal.xRegs from show i < 16 by omega)).symm)
  have pc0 : m'.pc = 0 := xpost.2.2.2.1
  have env0 : m'.env = prog.consts f := xpost.2.2.2.2.2.1
  have start0' : start f m'.pc = true := by rw [pc0]; exact start0
  have rel' : IsaMachEvRelX86 Sim.F0.AbiWitness.abiReal prog { ms with m := m', func := f, entered := false } y := by
    refine ⟨⟨by show y.pc = opAddrOf prog f m'.pc; rw [pc0]; exact ypc, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show m'.regs 15 = _; rw [keepM 15 (by simp [Arch.x86]) (by decide) (by decide)]; exact rel.ctx
    · show _ ≤ (m'.regs 4).toNat; rw [keepM 4 (by simp [Arch.x86]) (by decide) (by decide)]; exact rel.stackLo
    · show (m'.regs 4).toNat ≤ _; rw [keepM 4 (by simp [Arch.x86]) (by decide) (by decide)]; exact rel.stackTop
    · have h := rel.sep
      unfold Separated at h ⊢
      rw [hl]
      refine ⟨?_, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, fun a ha hlim => ?_⟩
      · show (m'.regs 13).toNat ≤ _
        rw [keepM 13 (by simp [Arch.x86]) (by decide) (by decide)]; exact h.1
      · show _ ≤ (m'.regs 13).toNat
        rw [keepM 13 (by simp [Arch.x86]) (by decide) (by decide)]; exact h.2.2.2.1
      · show ms.proc.ctxAddrs a = false
        exact h.2.2.2.2.2 a ha hlim
  have top' : TopRet Sim.F0.AbiWitness.abiReal dep prog { ms with m := m', func := f, entered := false } :=
    ⟨b0, lo, hi, ch, fun h => absurd h (by show ¬ dep f m'.pc = true; rw [pc0, flat0]; decide), by
      show m'.regs 4 = if dep f m'.pc then actSp b0 ms.frames -
        BitVec.ofNat 64 (prog.frameSize f) else actSp b0 ms.frames
      rw [pc0, flat0, keepM 4 (by simp [Arch.x86]) (by decide) (by decide)]; exact hsp⟩
  have facts' : TopFacts dep prog { ms with m := m', func := f, entered := false } := by
    refine ⟨env0, fun h => ?_, ?_⟩
    · change dep f m'.pc = true at h
      rw [pc0, flat0] at h; cases h
    · show (m'.regs 4).toNat % 8 = 0
      rw [keepM 4 (by simp [Arch.x86]) (by decide) (by decide)]; exact facts.2.2
  rcases hlane with rfl | ⟨k, u, qrun, qu, last⟩
  · refine ⟨0, ⟨x, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := x86Halt abi) (stuck := X86Stuck code costs)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 Sim.F0.AbiWitness.abiReal prog tbl))
      (Block := X86Block code relocs costs Sim.F0.AbiWitness.abiReal prog ret dep start)
      (.zero _) qp₀ step₀ (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world
      ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', start0', hw⟩⟩
  · refine ⟨k + 1, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := x86Halt abi) (stuck := X86Stuck code costs)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.x86 Sim.F0.AbiWitness.abiReal prog tbl))
      (Block := X86Block code relocs costs Sim.F0.AbiWitness.abiReal prog ret dep start)
      (.succ qp₀ step₀ qrun) qu last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world
      ⟨rfl, Or.inl ⟨running, pending, rel', top', facts', start0', hw⟩⟩


end BeamcProofs.Top
