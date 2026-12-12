/-
**Runtime thunks in the first hop on x86-64 (B4)**: the native model at a thunk entry, and the
`CallRt Yield` block.

* `ThunkClassX86` / `ThunkReturnX86` (B4 local form of `NativeModel.ThunkReturn`, wording by V5,
  lead's ruling 12-11 05:10): outside the text `CodeQuietX86` says nothing, so at the entry of a
  runtime thunk (`externPc` of a relocation to the class's symbol) the model's edges are the
  runtime contract's returns and it never returns from the instance there; ending there is the
  runtime terminating the process (`EventFinal.exited`). One structure for every class: a class
  names its symbol, how a compiled call enters it (compiler side) and what a return satisfies
  (runtime side: `X86RtThunk` / `RtCollectSem` of `RT-COLLECT-CONTRACT`, nothing restated).
* `yieldClass`: `beamrt_yield_thunk`, entered by `call stub; stub: mov rdi, r15; jmp thunk` at a
  `MovRR rdi, r15` + `CallRt Yield` pair.
* `YieldKillEnd` (OPEN, scoreboard, not TCB): the process terminated at the yield thunk ends the
  `MachEv` run. `MachEv.Ends` has no such end yet (`MachEv.lean:865-867`, Front C's
  `exitedDuring`); it closes with that constructor.
* `ApplyPlanX86` (OPEN for the 20:00 cut, scoreboard, not TCB): the block of a `CallFunc` to a
  native thunk (F0: `ApplyMfaPacked`). Closed at 22:00 by an `applyClass` instance of
  `ThunkReturnX86` and Front B's apply bridge, as `yield_plan` closes the yield block.
* `yield_plan`: the yield block: the call and the stub's two instructions are the lane, the thunk
  entry the exit; each return is `x86_yield_machEv`'s two edges, each termination `YieldKillEnd`.
-/
import BeamcProofs.Sim.MachToIsa.X86RunPlan
import BeamcProofs.Sim.MachToIsa.X86YieldMachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- A class of runtime thunk: its symbol, how compiled code enters it (`enter ms1 t`: the `MachEv`
state of the call op and the native state at the thunk entry) and what a return to compiled code
satisfies (`returns ms1 t out t'`: the native edge's output and the state it returns in). -/
structure ThunkClassX86 (W : Type) where
  sym : String
  enter : State W → X86St → Prop
  returns : State W → X86St → Trace → X86St → Prop

variable (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
  (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) in
/-- **The native model at a thunk entry** (B4 local form of `NativeModel.ThunkReturn`): every
edge from an entered thunk is a return its class allows, and the model never returns from the
instance there (so an end there is `EventFinal.exited`: the runtime terminated the process).
**RT-THUNK-TERMINATES** is its last clause: the call terminates, i.e. an edge leaves the entry (the
thunk returns to compiled code), the process ends there, or the instance fail-stops there. -/
def ThunkReturnX86 (cls : ThunkClassX86 W) : Prop :=
  ∀ off, RelocAtX86 relocs off cls.sym → ∀ (t : X86St) (world : W) (ms1 : State W),
    t.pc = externPc off → cls.enter ms1 t →
    (∀ out v, X86Edge code relocs abi runtime reds costs ⟨t, world⟩ out v →
      cls.returns ms1 t out v.cpu) ∧
    (∀ value, ¬ abi.returnAt t value) ∧
    ((∃ out v, X86Edge code relocs abi runtime reds costs ⟨t, world⟩ out v) ∨
      (∃ out final, EventFinal abi ⟨t, world⟩ out final) ∨ abi.failStopAt t)

/-- The yield row. -/
abbrev yieldRow : AbiRow := osBodyRow true true [] (fun _ => 0) .yield

/-- **The yield thunk class**: entered from the call op `ms1` of a `CallRt Yield` by `call`
(RSP − 8, the return address stored there, the other registers as `ms1`); a return is
`RT-COLLECT-CONTRACT` (I) and (II) for the yield row, with runtime events only. -/
def yieldClass (mabi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W) :
    ThunkClassX86 W where
  sym := "beamrt_yield_thunk"
  enter ms1 t := ms1.outcome = .running ∧
    tbl.calleeAt prog ms1.func ms1.m.pc = some (.rt .Yield) ∧
    (∀ r, r < 16 → r ≠ 4 → t.r r = ms1.m.regs r) ∧ t.r 4 = ms1.m.regs 4 - 8
  returns ms1 t out t' := eraseRuntimeEvents out = [] ∧
    X86RtThunk (rtKept Arch.x86 mabi prog yieldRow ms1)
      (RtWritable Arch.x86 mabi prog yieldRow ms1) t t' ∧
    ∃ proc' tr, RtCollectSem Arch.x86 mabi prog runtime tbl.signals yieldRow ms1 tr
      { ms1 with m := x86GrowM ms1.m t', proc := proc' }

variable (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
  (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
  (prog : Prog) (tbl : AbiTable W) in
/-- **OPEN (`YieldKillEnd`, scoreboard, not TCB)**: the runtime terminating the process at the
yield thunk entered from the call op `ms1` ends the `MachEv` run there with the same exit. Closed by
Front C's `MachEv.Ends` constructor for exits during a runtime call. -/
def YieldKillEnd : Prop :=
  ∀ (ms1 : State W) (t : X86St) (e : Exception), (yieldClass mabi prog runtime tbl).enter ms1 t →
    abi.exitAt t e →
    ∃ k before m' last, RelSeg (MachEvStep Arch.x86 mabi prog tbl runtime) ms1 k before m' ∧
      MachEv.Ends Arch.x86 mabi prog tbl m' last (.exited e) ∧
      eraseRuntimeEvents (before ++ last) = eraseRuntimeEvents [.evExit e]

/-- **The return half of `x86_yield_machEv`** for any thunk entry `t` the call and stub reach (the
registers and memory `f0_x86_yield_site` gives): a return satisfying `RT-COLLECT-CONTRACT` lands
after the call and is the `rtCall` edge, the states related. Front B's proof, with the entry state
as a parameter (B4 needs the entry it builds step by step). -/
theorem x86_yield_return {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (ms : State W) (s : X86St) {t : X86St}
    {ops : List mach.MachOp} {sym}
    (hrun : ms.outcome = .running) (hfn : prog.funcs[ms.func]? = some ops)
    (hcall : ops[ms.m.pc + 1]? = some (.CallRt .Yield sym))
    (hr : RegsRelX86 ms.m s)
    (tr_ : t.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 7 (s.r 15))
    (tmem : t.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)))
    (hpc : s.pc + 5 < 2 ^ 64)
    (henv : ms.m.env = prog.consts ms.func) (hsep : Separated Arch.x86 abi ms)
    (hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (htop : (ms.m.regs 4).toNat ≤ ms.stackTop.toNat)
    (halign : (ms.m.regs 4).toNat % 8 = 0) (hctx : ms.m.regs 15 = ms.proc.ctxAddr)
    (hentered : ms.entered = true ∨ prog.frameSize ms.func = 0)
    (hmap : (prog.stackRoots ms.func (ms.m.pc + 2)).isSome ∧
      ∀ fr ∈ ms.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.x86 abi prog
        { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv } (ms.m.pc + 1 + 1) 0 →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal abi g ∧ p = ctxAt abi ms g)
    (hdisj : ∀ f g, CtxReal abi f → CtxReal abi g → f ≠ g →
      (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
        (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat) :
    let ms1 : State W := { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv }
    let row := osBodyRow true true [] (fun _ => 0) .yield
    let tbl := abiTable (W := W) Arch.x86 thunkOf unpack exportOf
      ∀ t' (proc' : Proc W) tr,
        X86RtThunk (rtKept Arch.x86 abi prog row ms1) (RtWritable Arch.x86 abi prog row ms1) t t' →
        RtCollectSem Arch.x86 abi prog runtime tbl.signals row ms1 tr
          { ms1 with m := x86GrowM ms1.m t', proc := proc' } →
        t'.pc = s.pc + 5 ∧
        MachEvStep Arch.x86 abi prog tbl runtime ms1 tr
          { ms1 with m := x86GrowM ms1.m t', proc := proc' } ∧
        RegsRelX86 (x86GrowM ms1.m t') t' := by
  intro ms1 row tbl
  have hreg : ∀ r, r < 16 → s.r r = ms.m.regs r := fun r h => hr.regs r h
  have h4 : s.r 4 = ms.m.regs 4 := hreg 4 (by decide)
  intro t' proc' tr c sem
  -- The Mach state at the call op: registers as `ms`, `rdi` := `r15`.
  have m1regs : ∀ r, ms1.m.regs r = Function.update ms.m.regs 7 (ms.m.regs 15) r := fun _ => rfl
  have m1sp : ms1.m.regs 4 = ms.m.regs 4 := by rw [m1regs]; rfl
  have m1mem : ms1.m.mem = ms.m.mem := rfl
  have hsp8 : 8 ≤ (ms.m.regs 4).toNat := by omega
  -- The thunk entry against `ms1`.
  have tR : ∀ r, r < 16 → r ≠ 4 → t.r r = ms1.m.regs r := by
    intro r hr16 hr4
    rw [tr_, m1regs]
    by_cases h7 : r = 7
    · subst h7; simp [Function.update, hreg 15 (by decide)]
    · simp [Function.update, h7, hr4, hreg r hr16]
  have tSP : t.r 4 = ms.m.regs 4 - 8 := by
    rw [tr_]; simp [Function.update, h4]
  have hkept : ∀ r ∈ rtKept Arch.x86 abi prog row ms1, r < 16 ∧ r ≠ 4 := by
    intro r hr'
    simp only [rtKept, Arch.x86, List.mem_cons, List.mem_filter] at hr'
    rcases hr' with rfl | ⟨hr', -⟩
    · decide
    · simp at hr'; omega
  refine ⟨?_, ?_, x86GrowM_rel ms1.m t'⟩
  · rw [c.ret, tmem, tSP, ← h4, Memory.read64_write64_same, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hpc
  · refine MachEvStep.rtCall (c := .rt .Yield) hrun ?_ ?_ ?_
    · show (match prog.opAt ms.func (ms.m.pc + 1) with
        | some (.CallRt sym _) => some (Callee.rt sym)
        | some (.GrowStack _) => some .grow
        | some (.CallFunc g _) => (thunkOf g.val).map .thunk
        | _ => none) = _
      simp [Prog.opAt, hfn, hcall]
    · simp only [CallSiteOk, Arch.x86, osBodyRow]
      refine ⟨by rw [m1sp]; exact Nat.le_trans (Nat.le_add_right _ 8) hlo, by rw [m1sp]; exact htop, by rw [m1sp]; exact halign, ?_,
        hentered, fun _ => hmap⟩
      rw [m1regs]; simp [Function.update, hctx]
      rfl
    · have hrow : tbl.row (.rt .Yield) = row := rfl
      rw [hrow]
      refine x86_collect_rowSat row rfl rfl rfl ms1 t' proc' tr hrun henv hsep
        (by rw [m1sp]; exact hlo) (by rw [m1sp]; exact htop) hroots hdisj ?_ ?_ ?_ sem
      · rw [c.sp, tSP, m1sp]; exact sub_add_cancel _ _
      · intro r hr'
        obtain ⟨h16, h4'⟩ := hkept r hr'
        rw [c.keep r hr', tR r h16 h4']
      · intro a ha
        by_cases hta : t'.mem a = t.mem a
        · left
          rw [hta, tmem, m1mem, ← hr.mem] at ha
          simp only [InWord, Arch.x86, m1sp]
          by_contra hk
          apply ha
          refine write64_byte_outside _ _ _ _ (fun k hk8 hka => hk ?_)
          have e := slot_toNat (s.r 4) k hk8 (by rw [h4]; exact hsp8)
          rw [hka, e, h4]
          have hsl : (ms.m.regs 4 - 8).toNat = (ms.m.regs 4).toNat - 8 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using hsp8)]; rfl
          change ms.stackLo.toNat ≤ (ms.m.regs 4).toNat - 8 + k ∧ (ms.m.regs 4).toNat - 8 + k < (ms.m.regs 4).toNat; omega
        · exact c.mem a hta


/-- An external `jmp rel32` (relocated field) is one `x86LTSR` step to `externPc` of the field. -/
theorem x86R_externJmp_step {code : List Std.U8} {relocs : List Reloc} {s : X86St} {d : BitVec 32}
    {S : String} (hb : X86BytesAt code s.pc (jmp32Bytes d)) (hr : RelocAtX86 relocs (s.pc + 1) S) :
    (x86LTSR code relocs).step s none { s with pc := externPc (s.pc + 1) } := by
  obtain ⟨pre, post, rfl, hpre⟩ := hb
  have h0 : (pre ++ jmp32Bytes d ++ post)[s.pc]? = some 233#u8 := by
    rw [← hpre]; simp [jmp32Bytes]
  have hlen : s.pc + 5 ≤ (pre ++ jmp32Bytes d ++ post).length := by
    simp [jmp32Bytes, le32]; omega
  exact ⟨rfl, Or.inl ⟨⟨⟨S, hr⟩, hlen, Or.inr h0⟩, X86ExternStep.jmp h0⟩⟩

variable {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- A state in the text at a decoded instruction with no prefix and no site is a quiet point. -/
theorem quietPoint_pfx0 (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {s : X86St} {bs : List Std.U8} {i : Inst} (hin : s.pc < code.length)
    (hc : costs s.pc = none) (hb : X86BytesAt code s.pc bs)
    (hd : decodeX86 (bs.map (·.bv)) = some i) (hp : i.pfx = 0) :
    QuietPoint (x86LTSR code relocs) abi reds costs s := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet s hin
  exact ⟨by rw [pcOf]; exact hc, noBif, noGc, noOther, noExit, noReturn,
    x86LTSR_det_at hb hd (by rintro ⟨d, r, rfl, -⟩; exact absurd hp (by simp))⟩

/-- **The yield tail** (`MovRR rdi, r15` + `CallRt Yield` at `ms`), for any lane `x →ⁿ x₃` that
reaches the thunk entry `x₃`: `x₃` holds `s`'s registers with `rsp − 8` and `rdi := r15`, and `s`'s
memory with the return address `s.pc + 5` pushed, where `s` is related to `ms` (the native state at
the call, after whatever the lane did before it). Each native edge from the entry is a return
`ThunkReturnX86` allows: `x86_yield_return`'s `rtCall` after the `MovRR`, landing on the block start
of the op after the call; an end there is `YieldKillEnd`. `yield_plan` (lane: `call`,
`mov rdi, r15`, `jmp`) and `coldYield_plan` (frame copies in the stub first) are its instances. -/
theorem yield_tail
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
    {ms : State W} {ops : List mach.MachOp} {sym : Std.U32} {s x x₃ : X86St} {n off : Nat}
    {world : W}
    (run : QuietN (x86LTSR code relocs) abi reds costs n x x₃)
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (regs : RegsRelX86 ms.m s) (sep : Separated Arch.x86 mabi ms)
    (ctx₀ : ms.m.regs 15 = ms.proc.ctxAddr) (stackLo : ms.stackLo.toNat ≤ (ms.m.regs 4).toNat)
    (stackTop : (ms.m.regs 4).toNat ≤ ms.stackTop.toNat)
    (top : TopRet mabi dep prog ms)
    (hfn : prog.funcs[ms.func]? = some ops) (hi : ops[ms.m.pc]? = some (.MovRR 7#u8 15#u8))
    (hcall : ops[ms.m.pc + 1]? = some (.CallRt .Yield sym))
    (hrel : RelocAtX86 relocs off "beamrt_yield_thunk") (atThunk : x₃.pc = externPc off)
    (tr_ : x₃.r = Function.update (Function.update s.r 4 (s.r 4 - 8)) 7 (s.r 15))
    (tmem : x₃.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)))
    (hpc : s.pc + 5 < 2 ^ 64)
    (thunk : ThunkReturnX86 code relocs abi runtime reds costs (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (henv : ms.m.env = prog.consts ms.func) (hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (halign : (ms.m.regs 4).toNat % 8 = 0)
    (hentered : ms.entered = true ∨ prog.frameSize ms.func = 0)
    (hmap : (prog.stackRoots ms.func (ms.m.pc + 2)).isSome ∧
      ∀ fr ∈ ms.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.x86 mabi prog
        { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv } (ms.m.pc + 1 + 1) 0 →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal mabi g ∧ p = ctxAt mabi ms g)
    (hdisj : ∀ f g, CtxReal mabi f → CtxReal mabi g → f ≠ g →
      (ctxAt mabi ms f).toNat + 8 ≤ (ctxAt mabi ms g).toNat ∨
        (ctxAt mabi ms g).toNat + 8 ≤ (ctxAt mabi ms f).toNat)
    (next : opAddrOf prog ms.func (ms.m.pc + 2) = s.pc + 5)
    (depth : dep ms.func (ms.m.pc + 2) = dep ms.func ms.m.pc)
    (startNext : start ms.func (ms.m.pc + 2) = true) (facts : TopFacts dep prog ms)
    (bootSafe : ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      ∀ a, InWord b a → ¬ InWord (ms.m.regs 4 - 8) a ∧
        ¬ RtWritable Arch.x86 mabi prog yieldRow
          { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv } a) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  subst htbl
  have hreg : ∀ r, r < 16 → s.r r = ms.m.regs r := fun r h => regs.regs r h
  refine ⟨n, ⟨x₃, world⟩, lane_of_quiet (runtime := runtime) run world, ?_⟩
  -- The thunk entry.
  let ms₁ : State W := { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv }
  have hgpr7 : IsGpr 7#u8 := by unfold IsGpr; decide
  have hgpr15 : IsGpr 15#u8 := by unfold IsGpr; decide
  have edge₁ : MachEvStep Arch.x86 mabi prog (abiTable Arch.x86 thunkOf unpack exportOf) runtime
      ms [] ms₁ := MachEvStep.localOp running hfn (MachStep.movRR hi hgpr7 hgpr15) (.of_mem rfl)
  have enter : (yieldClass mabi prog runtime (abiTable Arch.x86 thunkOf unpack exportOf)).enter
      ms₁ x₃ := by
    refine ⟨running, ?_, fun r h16 h4 => ?_, ?_⟩
    · show (match prog.opAt ms.func (ms.m.pc + 1) with
        | some (.CallRt sym _) => some (Callee.rt sym)
        | some (.GrowStack _) => some .grow
        | some (.CallFunc g _) => (thunkOf g.val).map .thunk
        | _ => none) = _
      simp [Prog.opAt, hfn, hcall]
    · rw [tr_]
      show _ = Function.update ms.m.regs 7 (ms.m.regs 15) r
      by_cases h7 : r = 7
      · subst h7; simp [Function.update, hreg 15 (by decide)]
      · simp [Function.update, h7, h4, hreg r h16]
    · rw [tr_]
      show _ = Function.update ms.m.regs 7 (ms.m.regs 15) 4 - 8
      simp [Function.update, hreg 4 (by decide)]
  obtain ⟨returns, noReturn, live⟩ := thunk _ hrel x₃ world ms₁ atThunk enter
  refine ⟨fun {out v} stepped => ?_, fun {out final} ended => ?_, .inl live⟩
  · obtain ⟨erased, rt, proc', tr, sem⟩ := returns out v stepped
    obtain ⟨pc', edge₂, regs'⟩ := x86_yield_return (abi := mabi) (runtime := runtime)
      (thunkOf := thunkOf) (unpack := unpack) (exportOf := exportOf) ms s running hfn hcall regs
      tr_ tmem hpc henv sep hlo stackTop halign ctx₀ hentered hmap hroots hdisj
      v.cpu proc' tr rt sem
    let ms₂ : State W := { ms₁ with m := x86GrowM ms₁.m v.cpu, proc := proc' }
    have h4₃ : x₃.r 4 = s.r 4 - 8 := by rw [tr_]; simp [Function.update]
    have sp₂ : v.cpu.r 4 = ms.m.regs 4 := by
      rw [rt.sp, h4₃, sub_add_cancel, hreg 4 (by decide)]
    have hk : (15 : Nat) ∈ rtKept Arch.x86 mabi prog yieldRow ms₁ := List.mem_cons_self ..
    have ctx₂ : v.cpu.r 15 = ms.proc.ctxAddr := by
      rw [rt.keep 15 hk, tr_]; simp [Function.update]; rw [hreg 15 (by decide)]; exact ctx₀
    obtain ⟨w₁, hrow, hsig⟩ := sem.sem
    have htr : tr = [.evYield] := hrow.1
    simp only [yieldRow, osBodyRow, ↓reduceIte] at hsig
    obtain ⟨msgs, exit, hs', -, -, hpe⟩ := hsig
    have hs'' : msgs = [] ∧ exit = none ∧ proc'.world = w₁ := hs'
    have pending₂ : ms₂.proc.pendingExit = none := by
      show proc'.pendingExit = none
      rw [hpe, hs''.2.1, show ms₁.proc.pendingExit = none from pending]; rfl
    have sep₁ : Separated Arch.x86 mabi ms₁ := sep
    have rel₂ : IsaMachEvRelX86 mabi prog ms₂ v.cpu :=
      { match_ := ⟨by
          show v.cpu.pc = opAddrOf prog ms.func (ms.m.pc + 1 + 1)
          rw [pc', ← next], regs'⟩
        ctx := by
          show v.cpu.r 15 = proc'.ctxAddr
          rw [sem.ctxAddr]; exact ctx₂
        stackLo := by
          show ms.stackLo.toNat ≤ (v.cpu.r 4).toNat
          rw [sp₂]; exact stackLo
        stackTop := by
          show (v.cpu.r 4).toNat ≤ ms.stackTop.toNat
          rw [sp₂]; exact stackTop
        sep := sem.sep sep₁
        ret := fun fr member => by simp [ms₂, ms₁, frames] at member }
    have top₂ : TopRet mabi dep prog ms₂ := by
      obtain ⟨b, hb', lo, hi, hsp⟩ := top
      refine ⟨b, ?_, lo, hi, ?_⟩
      · show v.cpu.mem.read64 b = _
        have hp : b.toNat + 8 ≤ 2 ^ 64 := by have := ms.stackTop.isLt; omega
        have h8 : 8 ≤ (ms.m.regs 4).toNat := by omega
        have hsl : (ms.m.regs 4 - 8).toNat = (ms.m.regs 4).toNat - 8 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h8)]; rfl
        rw [read64_keep (m := s.mem) hp ?_, regs.mem]
        · exact hb'
        intro a lo' hi'
        obtain ⟨notPush, notW⟩ := bootSafe b hsp a ⟨lo', hi'⟩
        have keep₃ : x₃.mem a = s.mem a := by
          rw [tmem]
          refine write64_byte_outside _ _ _ _ (fun k hk8 hka => notPush ?_)
          have e := slot_toNat (s.r 4) k hk8 (by rw [hreg 4 (by decide)]; exact h8)
          unfold InWord
          rw [hka, e, hreg 4 (by decide), hsl]
          omega
        by_contra hne
        exact notW (rt.mem a (by rw [keep₃]; exact hne))
      · show v.cpu.r 4 = if dep ms.func (ms.m.pc + 1 + 1) then _ else _
        rw [sp₂, show ms.m.pc + 1 + 1 = ms.m.pc + 2 from rfl, depth]; exact hsp
    have facts₂ : TopFacts dep prog ms₂ := by
      obtain ⟨henv', hent, hal⟩ := facts
      refine ⟨henv', fun h => hent ?_, ?_⟩
      · have h' : dep ms.func (ms.m.pc + 1 + 1) = true := h
        rw [show ms.m.pc + 1 + 1 = ms.m.pc + 2 from rfl, depth] at h'; exact h'
      · show (v.cpu.r 4).toNat % 8 = 0
        rw [sp₂]; exact hal
    refine ⟨2, [] ++ (tr ++ []), ms₂, [], by omega, RelSeg.cons edge₁ (RelSeg.cons edge₂ (.nil _)),
      ⟨rfl, Or.inl ⟨running, pending₂, frames, rel₂, top₂, facts₂, startNext⟩⟩, ?_⟩
    simp only [List.nil_append, List.append_nil]
    rw [erased, htr]; rfl
  · cases ended with
    | exited h =>
      obtain ⟨k, before, m', last, path, ends, same⟩ := kill ms₁ x₃ _ enter h
      refine ⟨k + 1, [] ++ before, m', last, RelSeg.cons edge₁ path, BeamcProofs.Top.EndsUpTo.exact ends, ?_⟩
      simpa using same
    | returned h => exact absurd h (noReturn _)

/-- **The yield block** (`MovRR rdi, r15` + `CallRt Yield`, the production site): the `call`, the
stub's `mov rdi, r15` and its `jmp` to the thunk are the lane; the thunk entry is the exit. Each
native edge there is a return `ThunkReturnX86` allows: `x86_yield_return`'s `rtCall` after the
`MovRR`, landing on the block start of the op after the call. An end there is the runtime
terminating the process (`YieldKillEnd`). The boot return slot is neither the call's push slot nor
writable by the thunk (`bootSafe`), so `TopRet` holds after. -/
theorem yield_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (htbl : tbl = abiTable (W := W) Arch.x86 thunkOf unpack exportOf)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {sym : Std.U32}
    {d d2 : BitVec 32} {stub : Nat}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (frames : ms.frames = []) (rel : IsaMachEvRelX86 mabi prog ms t.cpu)
    (top : TopRet mabi dep prog ms)
    (hfn : prog.funcs[ms.func]? = some ops) (hi : ops[ms.m.pc]? = some (.MovRR 7#u8 15#u8))
    (hcall : ops[ms.m.pc + 1]? = some (.CallRt .Yield sym))
    (hs : X86BytesAt code t.cpu.pc (call32Bytes d)) (ht : x86Target t.cpu.pc 5 d = some stub)
    (hl : NoRelocIn relocs t.cpu.pc 5) (hl2 : NoRelocIn relocs stub 3)
    (hstub : X86BytesAt code stub (F0SiteWitness.movRdiR15Bytes ++ jmp32Bytes d2))
    (hrel : RelocAtX86 relocs (stub + 3 + 1) "beamrt_yield_thunk") (hpc : t.cpu.pc + 5 < 2 ^ 64)
    (siteCost : costs t.cpu.pc = none) (stubCost : costs stub = none)
    (jmpCost : costs (stub + 3) = none)
    (thunk : ThunkReturnX86 code relocs abi runtime reds costs (yieldClass mabi prog runtime tbl))
    (kill : YieldKillEnd abi runtime mabi prog tbl)
    (henv : ms.m.env = prog.consts ms.func) (hlo : ms.stackLo.toNat + 8 ≤ (ms.m.regs 4).toNat)
    (halign : (ms.m.regs 4).toNat % 8 = 0)
    (hentered : ms.entered = true ∨ prog.frameSize ms.func = 0)
    (hmap : (prog.stackRoots ms.func (ms.m.pc + 2)).isSome ∧
      ∀ fr ∈ ms.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.x86 mabi prog
        { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv } (ms.m.pc + 1 + 1) 0 →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal mabi g ∧ p = ctxAt mabi ms g)
    (hdisj : ∀ f g, CtxReal mabi f → CtxReal mabi g → f ≠ g →
      (ctxAt mabi ms f).toNat + 8 ≤ (ctxAt mabi ms g).toNat ∨
        (ctxAt mabi ms g).toNat + 8 ≤ (ctxAt mabi ms f).toNat)
    (next : opAddrOf prog ms.func (ms.m.pc + 2) = t.cpu.pc + 5)
    (depth : dep ms.func (ms.m.pc + 2) = dep ms.func ms.m.pc)
    (startNext : start ms.func (ms.m.pc + 2) = true) (facts : TopFacts dep prog ms)
    (bootSafe : ∀ b : BitVec 64, ms.m.regs 4 =
      (if dep ms.func ms.m.pc then b - BitVec.ofNat 64 (prog.frameSize ms.func) else b) →
      ∀ a, InWord b a → ¬ InWord (ms.m.regs 4 - 8) a ∧
        ¬ RtWritable Arch.x86 mabi prog yieldRow
          { ms with m := (ms.m.set 7 (ms.m.regs 15)).adv } a) :
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  subst htbl
  obtain ⟨x, world⟩ := t
  simp only at rel hs ht hl hpc siteCost next
  have regs := rel.match_.2
  have hreg : ∀ r, r < 16 → x.r r = ms.m.regs r := fun r h => regs.regs r h
  -- The lane: `call stub`, `mov rdi, r15`, `jmp thunk`.
  let x₁ : X86St := x.call 5 stub
  let x₂ : X86St := (x₁.write 7 (x₁.r 15)).adv 3
  let x₃ : X86St := { x₂ with pc := externPc (x₂.pc + 1) }
  have pc₂ : x₂.pc = stub + 3 := rfl
  have step₀ : (x86LTSR code relocs).step x none x₁ :=
    ⟨rfl, Or.inr ⟨not_x86ExternAt_of_noReloc hl (by decide), call32Bytes d, _, hs, decode_call32 d,
      by rw [call32Bytes_length]; exact hl, x86_call32_exec x d stub ht⟩⟩
  have hb₁ : X86BytesAt code x₁.pc F0SiteWitness.movRdiR15Bytes := bytesAt_left hstub
  have step₁ : (x86LTSR code relocs).step x₁ none x₂ :=
    ⟨rfl, Or.inr ⟨not_x86ExternAt_of_noReloc hl2 (by decide), _, _, hb₁,
      F0SiteWitness.decode_movRdiR15, hl2, ExecX86.movRR (n := 3)⟩⟩
  have hb₂ : X86BytesAt code x₂.pc (jmp32Bytes d2) := by
    have := bytesAt_right hstub; simpa [pc₂, F0SiteWitness.movRdiR15Bytes] using this
  have step₂ : (x86LTSR code relocs).step x₂ none x₃ := x86R_externJmp_step hb₂ hrel
  have in₀ : x.pc < code.length := by
    have h := hs; simp only [call32Bytes, List.singleton_append] at h; exact h.lt_length
  have in₁ : x₁.pc < code.length := by
    have h := hb₁; simp only [F0SiteWitness.movRdiR15Bytes] at h; exact h.lt_length
  have in₂ : x₂.pc < code.length := by
    have h := hb₂; simp only [jmp32Bytes, List.singleton_append] at h; exact h.lt_length
  have qp₀ := quietPoint_pfx0 (relocs := relocs) (reds := reds) quiet pcOf in₀ siteCost hs
    (decode_call32 d) rfl
  have qp₁ := quietPoint_pfx0 (relocs := relocs) (reds := reds) quiet pcOf in₁ stubCost hb₁
    F0SiteWitness.decode_movRdiR15 rfl
  have qp₂ := quietPoint_pfx0 (relocs := relocs) (reds := reds) quiet pcOf in₂ jmpCost hb₂
    (decode_jmp32 d2) rfl
  have run : QuietN (x86LTSR code relocs) abi reds costs 3 x x₃ :=
    .succ qp₀ step₀ (.succ qp₁ step₁ (.succ qp₂ step₂ (.zero _)))
  have tr_ : x₃.r = Function.update (Function.update x.r 4 (x.r 4 - 8)) 7 (x.r 15) := by
    funext k; simp [x₃, x₂, x₁, X86St.adv, X86St.write, X86St.call, Function.update]
  have tmem : x₃.mem = x.mem.write64 (x.r 4 - 8) (BitVec.ofNat 64 (x.pc + 5)) := by
    simp [x₃, x₂, x₁, X86St.adv, X86St.write, X86St.call]
  exact yield_tail (htbl := rfl) run running pending frames regs rel.sep rel.ctx rel.stackLo
    rel.stackTop top hfn hi hcall hrel rfl tr_ tmem hpc thunk kill henv hlo halign hentered hmap
    hroots hdisj next depth startNext facts bootSafe

variable (code : List Std.U8) (relocs : List Reloc) (abi : EventABI X86St W)
  (runtime : Runtime W) (reds : RedsBackend X86St) (costs : Nat → Option Nat) (mabi : Abi)
  (prog : Prog) (tbl : AbiTable W) (ret : Nat) (dep : Nat → Nat → Bool)
  (start : Nat → Nat → Bool) in
/-- **OPEN (`ApplyPlanX86`, scoreboard, not TCB)**: a running block at the start of a call group
to a native thunk (`MovRI d v; CallFunc g sp`, one site of the encoder: F0 loads the packed MFA
into `r6` and calls `ApplyMfaPacked`) has a plan (its lane and exit). Closed by `applyClass`
(`ThunkReturnX86`) and Front B's apply bridge, the same way `yield_plan` gives the yield block. -/
def ApplyPlanX86 : Prop :=
  ∀ (t : EventState X86St W) (ms : State W) (d : Std.U8) (v : Std.U64) (g sp : Std.U32)
    (k : ThunkKind),
    ms.outcome = .running → ms.proc.pendingExit = none → ms.frames = [] →
    IsaMachEvRelX86 mabi prog ms t.cpu → TopRet mabi dep prog ms → TopFacts dep prog ms → start ms.func ms.m.pc = true →
    Guard Arch.x86 mabi prog tbl ms →
    prog.opAt ms.func ms.m.pc = some (.MovRI d v) →
    prog.opAt ms.func (ms.m.pc + 1) = some (.CallFunc g sp) → tbl.thunkOf g.val = some k →
    ∃ n u, Lane (X86Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u

end BeamcProofs.Sim
