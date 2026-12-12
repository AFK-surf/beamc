import BeamcProofs.Sim.MachToIsa.A64FirstHop
import BeamcProofs.Top.NativeRunPlanX86
import BeamcProofs.Sim.MachToIsa.A64CallEv

/-!
# The running blocks of any program on AArch64 (`nativeMachEv`)

The AArch64 counterparts of `NativeRunPlanX86.lean`: the local ops (`localOp_planA64`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {runtime : Runtime W} {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **A local step keeps the heap-limit word** (AArch64). -/
theorem heapLimit_of_guardA64 {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (guard : Guard Arch.a64 mabi prog tbl ms)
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

/-- **A local op starts a block whose exit is its successor's block** (AArch64, any `MachStep`),
given the successor's depth and that its address moves. -/
theorem localOp_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {ops : List mach.MachOp} {op : mach.MachOp}
    {m' : MState} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu)
    (top : TopRetA64 mabi dep prog ms) (facts : TopFactsA64 dep prog ms)
    (guard : Guard Arch.a64 mabi prog tbl ms)
    (fn : prog.funcs[ms.func]? = some ops)
    {own : Nat → Prop} (layout : A64LocalLayout ops code (opAddrOf prog ms.func) (fun _ => none) own)
    (owned : own ms.m.pc)
    (P : PinnedSafe pinnedA64 prog) (allStart : ∀ f k, start f k = true)
    (hop : ops[ms.m.pc]? = some op) (nl : ∀ l, op ≠ .Label l)
    (mstep : MachStep ops ms.m m') (depth : dep ms.func m'.pc = dep ms.func ms.m.pc)
    (zone : A64PlainZone code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  have keepAll : ∀ r ∈ pinnedA64, m'.regs r = ms.m.regs r := P ms.func ops ms.m m' fn mstep
  have keep : ∀ r, r = 31 ∨ r = 26 ∨ r = 28 → m'.regs r = ms.m.regs r := by
    rintro r (rfl | rfl | rfl) <;> exact keepAll _ (by simp [pinnedA64])
  have top' : TopRetA64 mabi dep prog { ms with m := m' } := top.keepSp (keep 31 (.inl rfl)) depth
  have facts' : TopFactsA64 dep prog { ms with m := m' } :=
    facts.keep mstep.env_eq (keep 31 (.inl rfl)) depth
  rcases local_planA64 (tbl := tbl) (runtime := runtime) (ret := ret) (world := world) quiet pcOf
      running pending hw rel fn layout owned mstep top' facts' (allStart _ _) zone keep
      (heapLimit_of_guardA64 guard fn hop nl mstep) with
    h | ⟨⟨-, runs | ⟨w, returned, -⟩ | ⟨faulted, -⟩⟩, -⟩
  · exact h
  · exact absurd (runs.2.2.1.match_.1.symm.trans rel.match_.1) moves
  · simp only at returned; rw [running] at returned; cases returned
  · simp only at faulted; rw [running] at faulted; cases faulted

/-- **A block of one native instruction** (AArch64). -/
theorem single_exitA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x y : A64St} {ms ms' : State W} {k : Nat} {world : W} (inText : x.pc < code.length)
    (noSite : costs x.pc = none)
    (det : ∀ e₁ e₂ u₁ u₂, (a64LTSR code relocs).step x e₁ u₁ →
      (a64LTSR code relocs).step x e₂ u₂ → u₁ = u₂)
    (step : (a64LTSR code relocs).step x none y) (pos : 0 < k)
    (path : RelSeg (MachEvStep Arch.a64 mabi prog tbl runtime) ms k [] ms')
    (block : A64Block code mabi prog ret dep start ⟨y, world⟩ ms' []) :
    A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms ⟨x, world⟩ := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x inText
  have here : QuietPoint (a64LTSR code relocs) abi reds costs x :=
    ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn, det⟩
  exact (exit_of_quiet (I := a64LTSR code relocs) (abi := abi) (reds := reds) (costs := costs)
    (runtime := runtime)
    (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
    (Block := A64Block code mabi prog ret dep start) (.zero x) here step pos path rfl world block).2

/-- **`Trap`** (AArch64): the `MachEv` edge to `.fault`, the `brk #0` block. -/
theorem trap_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    (trapNoSite : ∀ p, CodeAt code p [encode.aarch64.BRK0.bv] → costs p = none)
    {t : EventState A64St W} {ms : State W} (running : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Trap)
    (brk : CodeAt code t.cpu.pc [encode.aarch64.BRK0.bv]) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u :=
  ⟨0, t, .zero t, BlockExit.prefix
    (RelSeg.cons (MachEvStep.trap (arch := Arch.a64) (abi := mabi) (tbl := tbl)
      (runtime := runtime) running hop) (.nil _)) rfl
    (fault_exitA64 (ms := { ms with outcome := .fault }) quiet pcOf trapNoSite rfl brk)⟩

/-- **`Ret` of the entry activation** (AArch64): `ret` to `x30`, the boot landing. -/
theorem retTop_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} (running : ms.outcome = .running)
    (pending : ms.proc.pendingExit = none) (rel : A64Rel mabi prog ms t.cpu)
    (ra : raOf Arch.a64 ms.m = prog.entryRet) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (frames : ms.frames = []) (landing : prog.entryRet.toNat = ret)
    (hc : CodeAt code t.cpu.pc [encode.aarch64.RET.bv])
    (notExtern : ¬ A64ExternAt code relocs t.cpu.pc) (noReloc : NoRelocIn relocs t.cpu.pc 4)
    (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc notExtern noReloc noSite
  have regs := rel.match_.2
  have h30 : x.x 30 = ms.m.regs 30 := regs.tracked 30 lr_tracked
  have h0 : x.x 0 = ms.m.regs 0 := regs.tracked 0 (.inl ⟨by decide, by decide, by decide⟩)
  let x' : A64St := { x with pc := (x.x 30).toNat }
  have step : (a64LTSR code relocs).step x none x' :=
    a64LTSR_step_of notExtern noReloc (a64_step (codeAt_head hc) ret_spec ExecA64.ret)
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w, i, hf, hd, d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [ret_spec] at hd; cases hd)
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms []
      { ms with outcome := .returned (ms.m.regs Arch.a64.retReg) } :=
    MachEvStep.retTop running hop frames ra
  refine ⟨0, ⟨x, world⟩, .zero _, single_exitA64 quiet pcOf hc.lt_length noSite det step
    (k := 1) (by omega) (RelSeg.cons edge (.nil _)) ⟨rfl, Or.inr (Or.inl
      ⟨ms.m.regs Arch.a64.retReg, rfl, pending, ?_, h0, regs.mem⟩)⟩⟩
  show (x.x 30).toNat = ret
  rw [h30, ← landing]
  exact congrArg BitVec.toNat ra

/-- **`Ret` under a caller** (AArch64): `ret` to `x30`, the return address the `ret` edge names,
landing at the caller's next op with SP unchanged (the call did not push): the caller's block with
its frame up (`FrameChainA64`). `flagless`: the caller's constants use AArch64's flag behaviour. -/
theorem retNested_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {fr : MachFrame} {rest : List MachFrame}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts fr.func).logicFlags = false ∧ (prog.consts fr.func).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some .Ret) (hfr : ms.frames = fr :: rest)
    (hsp : ms.m.regs Arch.a64.spReg = fr.sp)
    (hra : raOf Arch.a64 ms.m = prog.retAddr fr.func fr.retOp)
    (hc : CodeAt code t.cpu.pc [encode.aarch64.RET.bv])
    (notExtern : ¬ A64ExternAt code relocs t.cpu.pc) (noReloc : NoRelocIn relocs t.cpu.pc 4)
    (noSite : costs t.cpu.pc = none) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hc notExtern noReloc noSite
  obtain ⟨b0, lo, hi, ch, -, -⟩ := top
  rw [hfr] at ch
  obtain ⟨chEq, chDep, chTop, chAl, chRest⟩ := ch
  have sp31 : ms.m.regs 31 = fr.sp := hsp
  have regs := rel.match_.2
  have h30 : x.x 30 = ms.m.regs 30 := regs.tracked 30 lr_tracked
  have ra30 : ms.m.regs 30 = prog.retAddr fr.func fr.retOp := by simpa [raOf, Arch.a64] using hra
  let x' : A64St := { x with pc := (x.x 30).toNat }
  have step : (a64LTSR code relocs).step x none x' :=
    a64LTSR_step_of notExtern noReloc (a64_step (codeAt_head hc) ret_spec ExecA64.ret)
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w, i, hf, hd, d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [ret_spec] at hd; cases hd)
  let m' : MState := a64RetM ms.m (prog.consts fr.func) fr.retOp
  let ms2 : State W := { ms with m := m', func := fr.func, frames := rest, entered := true }
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] ms2 :=
    MachEvStep.ret running hop hfr hsp hra (a64RetM_post ms.m _ fr.retOp)
  have regs2 : RegsRel m' x' := a64RetM_rel fr.retOp _ regs flagless
  have sp2 : m'.regs 31 = fr.sp := sp31
  have rel2 : A64Rel mabi prog ms2 x' := by
    refine ⟨⟨?_, regs2⟩, rel.ctx, ?_, ?_, ?_⟩
    · show (x.x 30).toNat = opAddrOf prog fr.func fr.retOp
      rw [h30, ra30]; rfl
    · show ms.stackLo.toNat ≤ (m'.regs 31).toNat
      rw [sp2, ← sp31]; exact rel.stackLo
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp2]; exact chTop
    · exact rel.sep
  have hfs : prog.frameSize fr.func ≤ (actSpA64 b0 rest).toNat := by omega
  have hv : (BitVec.ofNat 64 (prog.frameSize fr.func)).toNat = prog.frameSize fr.func :=
    Nat.mod_eq_of_lt (by have := (actSpA64 b0 rest).isLt; omega)
  have top2 : TopRetA64 mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, chRest, fun _ => ?_, ?_⟩
    · show ms.stackLo.toNat + prog.frameSize fr.func ≤ (actSpA64 b0 rest).toNat
      have := rel.stackLo; simp only [Arch.a64] at this; rw [sp31] at this; omega
    · show m'.regs 31 = if dep fr.func fr.retOp then actSpA64 b0 rest -
        BitVec.ofNat 64 (prog.frameSize fr.func) else actSpA64 b0 rest
      rw [chDep, if_pos rfl, sp2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; exact hfs), hv]
      omega
  have facts2 : TopFactsA64 dep prog ms2 := by
    refine ⟨rfl, fun _ => rfl, ?_⟩
    show (m'.regs 31).toNat % 16 = 0
    rw [sp2]; exact chAl
  exact ⟨0, ⟨x, world⟩, .zero _, single_exitA64 quiet pcOf hc.lt_length noSite det step
    (k := 1) (by omega) (RelSeg.cons edge (.nil _))
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩⟩

/-- The state after a `bl` / `blr` to `t`: LR := the next address. -/
def a64Linked (x : A64St) (t : Nat) : A64St :=
  { x with pc := t, x := Function.update x.x 30 (BitVec.ofNat 64 (x.pc + 4)) }

/-- The `MachEv` state after a call edge into function `g`. -/
def calledState (ms : State W) (m' : MState) (g : Nat) : State W :=
  { ms with m := m', func := g, entered := false, frames := ⟨ms.func, ms.m.pc + 1, m'.regs 31⟩ :: ms.frames }

/-- **`CallFunc g` to a function** (AArch64, direct `bl`): one `bl` to op 0 of `g` (`x30` := the
next op's address, SP unchanged), the caller's activation a ghost frame at the current SP. -/
theorem callFunc_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {g : Std.U32} {n : Std.U32} {w : BitVec 32}
    {imm26 : BitVec 26}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts g.val).logicFlags = false ∧ (prog.consts g.val).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some (.CallFunc g n)) (thunk : tbl.thunkOf g.val = none)
    (inb : g.val < prog.funcs.length)
    (room : ms.stackLo.toNat + 0 ≤ (ms.m.regs 31).toNat)
    (up : dep ms.func ms.m.pc = true) (upNext : dep ms.func (ms.m.pc + 1) = true)
    (entry0 : dep g.val 0 = false)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.branch true imm26))
    (target : brTarget t.cpu.pc imm26.toInt = some (opAddrOf prog g.val 0))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 4) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b0, lo, hi, ch, roomT, hsp⟩ := top
  have roomE := roomT up
  rw [up] at hsp
  simp only [↓reduceIte] at hsp
  generalize he : actSpA64 b0 ms.frames = e at hsp roomE
  obtain ⟨x, world⟩ := t
  simp only at rel hc target zone next
  have regs := rel.match_.2
  obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (by omega)
  let x' : A64St := a64Linked x (opAddrOf prog g.val 0)
  have step0 : (a64LTS code).step x none x' := by
    have h := a64_step (codeAt_head hc) hd (ExecA64.branchLink target)
    convert h using 2
    simp only [x', a64Linked, A64St.wz, if_neg (show (30 : Reg) ≠ 31 by decide)]
    all_goals rfl
  have step : (a64LTSR code relocs).step x none x' := a64LTSR_step_of notExtern noReloc step0
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w', i, hf, hd', d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [hd] at hd'; cases hd')
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + 4) := by
    rw [← next]; simp [opAddrOf]
  let m' := a64CallM ms.m (prog.consts g.val) (prog.retAddr ms.func (ms.m.pc + 1))
  have room' : ms.stackLo.toNat + Arch.a64.raPush ≤ (ms.m.regs Arch.a64.spReg).toNat := room
  have edge := MachEvStep.callFunc (arch := Arch.a64) (abi := mabi) (tbl := tbl)
    (runtime := runtime) running hop thunk inb room' (a64CallM_post ms.m _ _)
  have regs2 : RegsRel m' x' := by
    have := a64CallM_rel (env := prog.consts g.val) (ra := BitVec.ofNat 64 (x.pc + 4))
      (opAddrOf prog g.val 0) regs flagless
    simp only [m', x', a64Linked, ra]; exact this
  have sp' : m'.regs 31 = ms.m.regs 31 := by simp [m', a64CallM, Function.update]
  have stTop := rel.stackTop
  change (ms.m.regs 31).toNat ≤ ms.stackTop.toNat at stTop
  let ms2 : State W := calledState ms m' g.val
  have rel2 : A64Rel mabi prog ms2 x' := by
    refine ⟨⟨rfl, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show m'.regs 28 = ms.proc.ctxAddr
      simp only [m', a64CallM]; rw [Function.update_of_ne (by decide)]; exact rel.ctx
    · show ms.stackLo.toNat ≤ (m'.regs 31).toNat
      rw [sp']; exact rel.stackLo
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp']; exact stTop
    · have h := rel.sep
      unfold Separated ctxWord at h ⊢
      simpa [ms2, calledState, m', a64CallM, Function.update, Arch.a64] using h
  have hv : (BitVec.ofNat 64 (prog.frameSize ms.func)).toNat = prog.frameSize ms.func :=
    Nat.mod_eq_of_lt (by have := e.isLt; omega)
  have spNat : (ms.m.regs 31).toNat = e.toNat - prog.frameSize ms.func := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv]; omega), hv]
  have al := facts.2.2
  have top2 : TopRetA64 mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, ⟨?_, upNext, ?_, ?_, ch⟩, fun h => absurd h (by
      show ¬ dep g.val 0 = true; rw [entry0]; decide), ?_⟩
    · show (m'.regs 31).toNat + prog.frameSize ms.func = (actSpA64 b0 ms.frames).toNat
      rw [sp', he]; omega
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp']; exact stTop
    · show (m'.regs 31).toNat % 16 = 0
      rw [sp']; exact al
    · show m'.regs 31 = if dep g.val 0 then _ else _
      rw [entry0]; rfl
  have facts2 : TopFactsA64 dep prog ms2 := by
    refine ⟨rfl, fun h => absurd h (by show ¬ dep g.val 0 = true; rw [entry0]; decide), ?_⟩
    show (m'.regs 31).toNat % 16 = 0
    rw [sp']; exact al
  exact ⟨0, ⟨x, world⟩, .zero _, single_exitA64 quiet pcOf hc.lt_length noSite det step
    (k := 1) (by omega) (RelSeg.cons edge (.nil _))
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩⟩

/-- **`TailJmpFunc g` to a function** (AArch64, direct `b`): op 0 of `g`, frame down, SP and the
ghost frames unchanged. -/
theorem tailFunc_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {g : Std.U32} {w : BitVec 32} {imm26 : BitVec 26}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts g.val).logicFlags = false ∧ (prog.consts g.val).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpFunc g)) (thunk : tbl.thunkOf g.val = none)
    (inb : g.val < prog.funcs.length)
    (down : dep ms.func ms.m.pc = false) (entry0 : dep g.val 0 = false)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.branch false imm26))
    (target : brTarget t.cpu.pc imm26.toInt = some (opAddrOf prog g.val 0))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4)) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b0, lo, hi, ch, -, hsp⟩ := top
  rw [down] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hc target zone
  have regs := rel.match_.2
  obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (by omega)
  let x' : A64St := { x with pc := opAddrOf prog g.val 0 }
  have step : (a64LTSR code relocs).step x none x' :=
    a64LTSR_step_of notExtern noReloc (a64_step (codeAt_head hc) hd (ExecA64.branch target))
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w', i, hf, hd', d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [hd] at hd'; cases hd')
  let m' := a64TailM ms.m (prog.consts g.val)
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms []
      { ms with m := m', func := g.val, entered := false } :=
    MachEvStep.tailFunc running hop thunk inb (a64TailM_post ms.m _)
  have rel2 : A64Rel mabi prog { ms with m := m', func := g.val, entered := false } x' :=
    ⟨⟨rfl, a64TailM_rel _ regs flagless⟩, rel.ctx, rel.stackLo, rel.stackTop, rel.sep⟩
  have top2 : TopRetA64 mabi dep prog { ms with m := m', func := g.val, entered := false } := by
    refine ⟨b0, lo, hi, ch, fun h => absurd h (by
      show ¬ dep g.val 0 = true; rw [entry0]; decide), ?_⟩
    show ms.m.regs 31 = if dep g.val 0 then _ else _
    rw [entry0]; exact hsp
  have facts2 : TopFactsA64 dep prog { ms with m := m', func := g.val, entered := false } :=
    ⟨rfl, fun h => absurd h (by show ¬ dep g.val 0 = true; rw [entry0]; decide), facts.2.2⟩
  exact ⟨0, ⟨x, world⟩, .zero _, single_exitA64 quiet pcOf hc.lt_length noSite det step
    (k := 1) (by omega) (RelSeg.cons edge (.nil _))
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩⟩

end BeamcProofs.Top
