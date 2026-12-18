import BeamcProofs.Top.NativeFrameA64
import BeamcProofs.Sim.MachEvXShiftOps

/-!
# The x-entry stub on AArch64 (MACHEV-XENTRY-ARGS)

`encode_xentry` (`aarch64.rs:1768`) loads the first `nparams f` arguments from `ctx.x_regs` into
`A64_ARGS` (`ldr x_i, [x28, #off]`) and branches to op 0 (`b`); the strict linear check rejects
`ParamsBeyondArgRegs`, so `nparams f ≤ 8` and the stub never touches `x_extra`. The loads run
within the stub to `xentryState` (`a64_xloads`), then the `b` reaches op 0 (`xentry_laneA64`).
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std
open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

theorem a64_cArgs_nodup : Arch.a64.cArgs.Nodup := by decide

theorem a64_cArgs_lt8 (i : Nat) (hi : i < 8) : Arch.a64.cArgs.getD i 0 = i := by
  simp only [Arch.a64]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega

/-- The registers after loading `cArgs[n]` from `x_regs[n]` (AArch64). -/
theorem xentryRegs_succA64 (xWords : Nat → BitVec 64) (m : MState) {n : Nat} (hn : n < 8) :
    Function.update (xentryState Arch.a64 xWords n m).regs (Arch.a64.cArgs.getD n 0) (xWords n) =
      (xentryState Arch.a64 xWords (n + 1) m).regs := by
  have nd : Arch.a64.cArgs.Nodup := a64_cArgs_nodup
  have hlen : n < Arch.a64.cArgs.length := by simp [Arch.a64]; omega
  have htake : Arch.a64.cArgs.take (n + 1) = Arch.a64.cArgs.take n ++ [Arch.a64.cArgs.getD n 0] := by
    rw [List.take_succ, List.getElem?_eq_getElem hlen]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  have notIn : Arch.a64.cArgs.getD n 0 ∉ Arch.a64.cArgs.take n := by
    have h := nd.sublist (List.take_sublist (n + 1) _)
    rw [htake, List.nodup_append] at h
    intro hm; exact h.2.2 _ hm _ (List.mem_singleton_self _) rfl
  funext r
  simp only [xentryState]
  by_cases hr : r = Arch.a64.cArgs.getD n 0
  · subst hr
    rw [Function.update_self, if_pos (by rw [htake]; simp), htake,
      List.idxOf_append_of_notMem notIn]
    simp [Nat.min_eq_left hlen.le]
  · rw [Function.update_of_ne hr, htake]
    by_cases hm : r ∈ Arch.a64.cArgs.take n
    · rw [if_pos hm, if_pos (List.mem_append_left _ hm), List.idxOf_append_of_mem hm]
    · rw [if_neg hm, if_neg (by rw [List.mem_append, List.mem_singleton]; rintro (h | h); exact hm h; exact hr h)]

theorem xentryState_x28 (xWords : Nat → BitVec 64) (m : MState) (n : Nat) :
    (xentryState Arch.a64 xWords n m).regs 28 = m.regs 28 := by
  simp only [xentryState]
  rw [if_neg]
  intro h
  have := List.mem_of_mem_take h
  simp [Arch.a64] at this

/-- The x-entry load words: word `i` is `ldr cArgs[i], [x28, #8·imm i]`, `8·imm i` the `ctx`
offset of `x_regs[i]`. -/
def XLoadWords (mabi : Abi) (n : Nat) (wOf : Nat → BitVec 32) : Prop :=
  ∃ imm : Nat → BitVec 12, ∀ i < n,
    decodeA64 (wOf i) = some (.ldStImm true false (BitVec.ofNat 5 (Arch.a64.cArgs.getD i 0)) 28 (imm i)) ∧
    (imm i).setWidth 64 * 8 = BitVec.ofNat 64 (mabi.ctxOff (.xReg i))

/-- **The x-entry loads run within their words** to `xentryState`. -/
theorem a64_xloads {code : List Std.U8} {mabi : Abi} {a n : Nat} {wOf : Nat → BitVec 32}
    (hw : XLoadWords mabi n wOf) (hn : n ≤ 8)
    (hc : CodeAt code a ((List.range n).map wOf)) {m₁ : MState} {ctx : BitVec 64}
    {xWords : Nat → BitVec 64} (r28 : m₁.regs 28 = ctx)
    (xw : ∀ i < n, m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xWords i) :
    ∀ d k (s : A64St), n - k = d → k ≤ n → s.pc = a + 4 * k →
      RegsRel (xentryState Arch.a64 xWords k m₁) s →
      ∃ s', RunWithin (a64LTS code) A64St.pc a (a + 4 * n) s s' ∧ s'.pc = a + 4 * n ∧
        RegsRel (xentryState Arch.a64 xWords n m₁) s' := by
  obtain ⟨imm, hdec⟩ := hw
  intro d
  induction d with
  | zero =>
    intro k s hd hk hpc hr
    obtain rfl : k = n := by omega
    exact ⟨s, RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) s, hpc, hr⟩
  | succ d ih =>
    intro k s hd hk hpc hr
    have hlt : k < n := by omega
    obtain ⟨hdk, himm⟩ := hdec k hlt
    have hget : ((List.range n).map wOf)[k]? = some (wOf k) := by simp [hlt]
    have hf : fetch32 code s.pc = some (wOf k) := by rw [hpc]; exact codeAt_get hc hget
    have hc8 := a64_cArgs_lt8 k (by omega)
    let v := xWords k
    let s1 : A64St := { s with x := Function.update s.x k v, pc := s.pc + 4 }
    have h5 : BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0) ≠ 31 := by
      rw [hc8]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have h5n : (BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0)).toNat = k := by
      rw [hc8]; simp; omega
    have h28 : s.rsp 28 = ctx := by
      simp only [A64St.rsp, show (28 : Reg) ≠ 31 by decide, ite_false]
      rw [show (28 : Reg).toNat = 28 from rfl, hr.tracked 28 (.inl ⟨by decide, by decide, by decide⟩),
        xentryState_x28, r28]
    have hmem : s.mem = m₁.mem := hr.mem
    have hex : ExecA64 s (.ldStImm true false (BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0)) 28 (imm k)) s1 := by
      have e := ExecA64.ldStImm (s := s) (load := true) (rt := BitVec.ofNat 5 (Arch.a64.cArgs.getD k 0))
        (rn := 28) (off := imm k)
      convert e using 1
      simp only [A64St.transfer64, A64St.wz, A64St.adv, h5, ite_true, ite_false, h5n, h28, himm,
        hmem, xw k hlt, s1, v]
    have step : (a64LTS code).step s none s1 := a64_step hf hdk hex
    have rel1 : RegsRel (xentryState Arch.a64 xWords (k + 1) m₁) s1 := by
      have h := rel_write_keep hr (d := k) (.inl ⟨by omega, by omega, by omega⟩) v
      have e : (xentryState Arch.a64 xWords k m₁).set k v = xentryState Arch.a64 xWords (k + 1) m₁ := by
        have := xentryRegs_succA64 xWords m₁ (n := k) (by omega)
        rw [hc8] at this
        simp only [MState.set, v]
        rw [this]; rfl
      rw [← e]; exact h
    obtain ⟨s', run, pc', rel'⟩ := ih (k + 1) s1 (by omega) (by omega) (by simp [s1, hpc]; ring) rel1
    refine ⟨s', .step (by rw [hpc]; omega) (by rw [hpc]; omega) step ?_ run, pc', rel'⟩
    rintro e u ⟨-, w', i', hf', hd', hex'⟩
    rw [hf] at hf'; cases hf'
    rw [hdk] at hd'; cases hd'
    exact a64_exec_det hex' hex (by rintro ⟨_, _, h, _⟩; cases h)

/-- **The x-entry stub of `f` at `a`** (AArch64): `nparams f ≤ 8` (and `≤ mabi.xRegs`), its load
words, then `b` to op 0 of `f`, in a plain zone. -/
def XEntryStubA64 (code : List Std.U8) (relocs : List Reloc) (costs : Nat → Option Nat)
    (mabi : Abi) (prog : Prog) (a f : Nat) : Prop :=
  prog.nparams f ≤ 8 ∧ prog.nparams f ≤ mabi.xRegs ∧
  ∃ (wOf : Nat → BitVec 32) (wb : BitVec 32) (d : BitVec 26),
    XLoadWords mabi (prog.nparams f) wOf ∧
    CodeAt code a ((List.range (prog.nparams f)).map wOf ++ [wb]) ∧
    decodeA64 wb = some (.branch false d) ∧
    brTarget (a + 4 * prog.nparams f) d.toInt = some (opAddrOf prog f 0) ∧
    A64PlainZone code relocs costs a (a + 4 * prog.nparams f + 4)

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI A64St W}
  {reds : RedsBackend A64St} {costs : Nat → Option Nat} {mabi : Abi} {prog : Prog}

/-- **Through the x-entry stub** (AArch64): from `x₁` at the stub of `f`, related to `m₁` (`x28`
the `ctx` base, whose x-register words are `xWords`), the stub runs within its words to op 0 of
`f`, related to `xentryState`; the run is quiet, or empty. -/
theorem xentry_withinA64 {x₁ : A64St} {m₁ : MState} {f : Nat} {ctx : BitVec 64}
    {xWords : Nat → BitVec 64}
    (stub : XEntryStubA64 code relocs costs mabi prog x₁.pc f) (regs : RegsRel m₁ x₁)
    (r28 : m₁.regs 28 = ctx)
    (xw : ∀ i < prog.nparams f, m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) =
      xWords i) :
    ∃ y hi, y.pc = opAddrOf prog f 0 ∧
      RegsRel (xentryState Arch.a64 xWords (prog.nparams f) m₁) y ∧
      A64PlainZone code relocs costs x₁.pc hi ∧ RunWithin (a64LTS code) A64St.pc x₁.pc hi x₁ y := by
  obtain ⟨hn8, -, wOf, wb, d, hw, hc, hdb, tgt, zone⟩ := stub
  obtain ⟨hcL, hcB⟩ := codeAt_append hc
  simp only [List.length_map, List.length_range] at hcB
  have r0 : RegsRel (xentryState Arch.a64 xWords 0 m₁) x₁ := by
    have : xentryState Arch.a64 xWords 0 m₁ = m₁ := by
      simp only [xentryState, List.take_zero, List.not_mem_nil, if_false]
    rw [this]; exact regs
  obtain ⟨s, run1, pc1, rel1⟩ := a64_xloads hw hn8 hcL r28 xw _ 0 x₁ rfl (by omega) (by simp) r0
  let y : A64St := { s with pc := opAddrOf prog f 0 }
  have hfb : fetch32 code s.pc = some wb := by rw [pc1]; exact codeAt_head hcB
  have hexb : ExecA64 s (.branch false d) y := ExecA64.branch (by rw [pc1]; exact tgt)
  have stepb : (a64LTS code).step s none y := a64_step hfb hdb hexb
  have run2 : RunWithin (a64LTS code) A64St.pc x₁.pc (x₁.pc + 4 * prog.nparams f + 4) s y := by
    refine .step (by rw [pc1]; omega) (by rw [pc1]; omega) stepb ?_
      (RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) y)
    rintro e u ⟨-, w', i', hf', hd', hex'⟩
    rw [hfb] at hf'; cases hf'
    rw [hdb] at hd'; cases hd'
    exact a64_exec_det hex' hexb (by rintro ⟨_, _, h, _⟩; cases h)
  have run := (run1.mono (Nat.le_refl _) (by omega)).trans run2
  exact ⟨y, _, rfl, rel1, zone, run⟩

/-- **Through the x-entry stub** (AArch64): from `x₁` at the stub of `f`, related to `m₁` (`x28`
the `ctx` base, whose x-register words are `xWords`), the stub runs within its words to op 0 of
`f`, related to `xentryState`; the run is quiet, or empty. -/
theorem xentry_laneA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x₁ : A64St} {m₁ : MState} {f : Nat} {ctx : BitVec 64} {xWords : Nat → BitVec 64}
    (stub : XEntryStubA64 code relocs costs mabi prog x₁.pc f) (regs : RegsRel m₁ x₁)
    (r28 : m₁.regs 28 = ctx)
    (xw : ∀ i < prog.nparams f, m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) =
      xWords i) :
    ∃ y, y.pc = opAddrOf prog f 0 ∧
      RegsRel (xentryState Arch.a64 xWords (prog.nparams f) m₁) y ∧
      (x₁ = y ∨ ∃ k u, QuietN (a64LTSR code relocs) abi reds costs k x₁ u ∧
        QuietPoint (a64LTSR code relocs) abi reds costs u ∧ (a64LTSR code relocs).step u none y) := by
  obtain ⟨y, hi, hpc, hrel, zone, run⟩ := xentry_withinA64 stub regs r28 xw
  exact ⟨y, hpc, hrel, quiet_of_runWithinA64 quiet pcOf zone run⟩

variable {runtime : Runtime W} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

theorem xentryState_keep {xWords : Nat → BitVec 64} {n : Nat} {m : MState} {q : Nat}
    (hq : q ∉ Arch.a64.cArgs) : (xentryState Arch.a64 xWords n m).regs q = m.regs q := by
  simp only [xentryState]; rw [if_neg (fun h => hq (List.mem_of_mem_take h))]

/-- The block exit after a one-word indirect branch into an x-entry stub (AArch64): the branch
step, then the stub's quiet lane, to the callee's block. -/
theorem xentry_exitA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {x x₁ y : A64St} {w : BitVec 32} {ms ms2 : State W} {world : W}
    (hc : CodeAt code x.pc [w]) (noSite : costs x.pc = none)
    (det : ∀ e₁ e₂ u₁ u₂, (a64LTSR code relocs).step x e₁ u₁ →
      (a64LTSR code relocs).step x e₂ u₂ → u₁ = u₂)
    (step₀ : (a64LTSR code relocs).step x none x₁)
    (hlane : x₁ = y ∨ ∃ k u, QuietN (a64LTSR code relocs) abi reds costs k x₁ u ∧
        QuietPoint (a64LTSR code relocs) abi reds costs u ∧ (a64LTSR code relocs).step u none y)
    (edge : MachEvStep Arch.a64 mabi prog tbl runtime ms [] ms2)
    (block : A64Block code relocs costs mabi prog ret dep start ⟨y, world⟩ ms2 []) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x hc.lt_length
  have qp₀ : QuietPoint (a64LTSR code relocs) abi reds costs x :=
    ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn, det⟩
  rcases hlane with rfl | ⟨k, u, qrun, qu, last⟩
  · refine ⟨0, ⟨x, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      (.zero _) qp₀ step₀ (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block
  · refine ⟨k + 1, ⟨u, world⟩, ?_⟩
    exact exit_of_quiet (runtime := runtime)
      (halt := fun u => abi.failStopAt u.cpu) (stuck := fun _ ms => ms.outcome = .fault)
      (midEnds := BeamcProofs.Top.EndsUpTo (MachEv.Ends Arch.a64 mabi prog tbl))
      (Block := A64Block code relocs costs mabi prog ret dep start)
      (.succ qp₀ step₀ qrun) qu last (k := 1) (by omega) (RelSeg.cons edge (.nil _)) rfl world block

/-- **`CallInd r` to a function** (AArch64, `blr`): `x30` := the next address, then the callee's
x-entry stub (`XEntryPost`) to its op 0; the caller's activation a ghost frame at the current SP. -/
theorem callIndGen_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {r : Std.U8} {n : Std.U32} {f : Nat} {w : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts f).logicFlags = false ∧ (prog.consts f).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some (.CallInd r n)) (hrA : A64Reg r.val)
    (hfun : prog.funcAt (ms.m.regs r.val) = some f) (inb : f < prog.funcs.length)
    (room : ms.stackLo.toNat + 0 ≤ (ms.m.regs 31).toNat)
    (up : dep ms.func ms.m.pc = true) (upNext : dep ms.func (ms.m.pc + 1) = true)
    (entry0 : dep f 0 = false)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.blr (r.bv.setWidth 5)))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4))
    (next : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 4)
    (stub : XEntryStubA64 code relocs costs mabi prog (ms.m.regs r.val).toNat f) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b0, lo, hi, ch, roomT, hsp⟩ := top
  have roomE := roomT up
  rw [up] at hsp
  simp only [↓reduceIte] at hsp
  generalize he : actSpA64 b0 ms.frames = e at hsp roomE
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone next
  have regs := rel.match_.2
  obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (by omega)
  have hv : x.rz (r.bv.setWidth 5) = ms.m.regs r.val := rel_reg regs hrA
  let x₁ : A64St := a64Linked x (ms.m.regs r.val).toNat
  have step0 : (a64LTS code).step x none x₁ := by
    have h := a64_step (codeAt_head hc) hd (ExecA64.blr (s := x) (rn := r.bv.setWidth 5))
    rw [hv] at h
    convert h using 2
    simp only [x₁, a64Linked, A64St.wz, if_neg (show (30 : Reg) ≠ 31 by decide)]
    all_goals rfl
  have step₀ : (a64LTSR code relocs).step x none x₁ := a64LTSR_step_of notExtern noReloc step0
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w', i, hf, hd', d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [hd] at hd'; cases hd')
  have ra : prog.retAddr ms.func (ms.m.pc + 1) = BitVec.ofNat 64 (x.pc + 4) := by
    rw [← next]; simp [opAddrOf]
  let m₁ := a64CallM ms.m (prog.consts f) (prog.retAddr ms.func (ms.m.pc + 1))
  let xW : Nat → BitVec 64 := fun i => xWord mabi ms i
  let m' := xentryState Arch.a64 xW (prog.nparams f) m₁
  have xpost : XEntryPost Arch.a64 mabi ms.proc.ctxAddr (ctxWord mabi ms .xExtra) xW
      (prog.nparams f) m₁ m' :=
    xentryPost_exists Arch.a64 mabi ms.proc.ctxAddr a64_cArgs_nodup xW
      (by simp [Arch.a64]; exact stub.1) stub.2.1 m₁
  have room' : ms.stackLo.toNat + Arch.a64.raPush ≤ (ms.m.regs Arch.a64.spReg).toNat := room
  have edge := MachEvStep.callInd (arch := Arch.a64) (abi := mabi) (tbl := tbl)
    (runtime := runtime) running hop hfun inb room' (a64CallM_post ms.m _ _) xpost
  have regs1 : RegsRel m₁ x₁ := by
    have := a64CallM_rel (env := prog.consts f) (ra := BitVec.ofNat 64 (x.pc + 4))
      (ms.m.regs r.val).toNat regs flagless
    simp only [m₁, x₁, a64Linked, ra]; exact this
  have r28 : m₁.regs 28 = ms.proc.ctxAddr := by
    simp only [m₁, a64CallM]; rw [Function.update_of_ne (by decide)]; exact rel.ctx
  obtain ⟨y, ypc, regs2, hlane⟩ := xentry_laneA64 (reds := reds) (abi := abi) (relocs := relocs)
    quiet pcOf (x₁ := x₁) stub regs1 r28 (xWords := xW)
    (fun i hi => by simp only [xW]; rw [xWord_lt (by have := stub.2.1; omega)]; rfl)
  have sp' : m'.regs 31 = ms.m.regs 31 := by
    rw [xentryState_keep (by simp [Arch.a64])]
    simp [m₁, a64CallM, Function.update]
  have stTop := rel.stackTop
  change (ms.m.regs 31).toNat ≤ ms.stackTop.toNat at stTop
  let ms2 : State W := calledState ms m' f
  have rel2 : A64Rel mabi prog ms2 y := by
    refine ⟨⟨ypc, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show m'.regs 28 = ms.proc.ctxAddr
      rw [xentryState_keep (by simp [Arch.a64])]; exact r28
    · show ms.stackLo.toNat ≤ (m'.regs 31).toNat
      rw [sp']; exact rel.stackLo
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp']; exact stTop
    · have h := rel.sep
      have hwc : ctxWord mabi ms2 .heapLimit = ctxWord mabi ms .heapLimit := rfl
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2.1, ?_⟩
      · show (m'.regs 26).toNat ≤ _
        rw [xentryState_keep (by simp [Arch.a64])]
        simp only [m₁, a64CallM]; rw [Function.update_of_ne (by decide)]; exact h.1
      · show _ ≤ (m'.regs 26).toNat
        rw [xentryState_keep (by simp [Arch.a64])]
        simp only [m₁, a64CallM]; rw [Function.update_of_ne (by decide)]; exact h.2.2.2
  have hv' : (BitVec.ofNat 64 (prog.frameSize ms.func)).toNat = prog.frameSize ms.func :=
    Nat.mod_eq_of_lt (by have := e.isLt; omega)
  have spNat : (ms.m.regs 31).toNat = e.toNat - prog.frameSize ms.func := by
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hv']; omega), hv']
  have al := facts.2.2
  have top2 : TopRetA64 mabi dep prog ms2 := by
    refine ⟨b0, lo, hi, ⟨?_, upNext, ?_, ?_, ch⟩, fun h => absurd h (by
      show ¬ dep f 0 = true; rw [entry0]; decide), ?_⟩
    · show (m'.regs 31).toNat + prog.frameSize ms.func = (actSpA64 b0 ms.frames).toNat
      rw [sp', he]; omega
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp']; exact stTop
    · show (m'.regs 31).toNat % 16 = 0
      rw [sp']; exact al
    · show m'.regs 31 = if dep f 0 then _ else _
      rw [entry0]; rfl
  have facts2 : TopFactsA64 dep prog ms2 := by
    refine ⟨rfl, fun h => absurd h (by show ¬ dep f 0 = true; rw [entry0]; decide), ?_⟩
    show (m'.regs 31).toNat % 16 = 0
    rw [sp']; exact al
  exact xentry_exitA64 quiet pcOf hc noSite det step₀ hlane edge
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩

/-- **`TailJmpInd r` to a function** (AArch64, `br`): the callee's x-entry stub (`XEntryPost`)
to its op 0, frame down, SP and the ghost frames unchanged. -/
theorem tailIndGen_planA64 (quiet : CodeQuietA64 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState A64St W} {ms : State W} {r : Std.U8} {f : Nat} {w : BitVec 32}
    (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : t.world = ms.proc.world)
    (rel : A64Rel mabi prog ms t.cpu) (top : TopRetA64 mabi dep prog ms)
    (facts : TopFactsA64 dep prog ms) (allStart : ∀ f k, start f k = true)
    (flagless : (prog.consts f).logicFlags = false ∧ (prog.consts f).shiftFlags = false)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r)) (hrA : A64Reg r.val)
    (hfun : prog.funcAt (ms.m.regs r.val) = some f) (inb : f < prog.funcs.length)
    (down : dep ms.func ms.m.pc = false) (entry0 : dep f 0 = false)
    (hc : CodeAt code t.cpu.pc [w]) (hd : decodeA64 w = some (.br (r.bv.setWidth 5)))
    (zone : A64PlainZone code relocs costs t.cpu.pc (t.cpu.pc + 4))
    (stub : XEntryStubA64 code relocs costs mabi prog (ms.m.regs r.val).toNat f) :
    ∃ n u, Lane (A64Edge code relocs abi runtime reds costs) (EventFinal abi) n t u ∧
      A64Exit code relocs abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨b0, lo, hi, ch, -, hsp⟩ := top
  rw [down] at hsp
  obtain ⟨x, world⟩ := t
  simp only at rel hc zone
  have regs := rel.match_.2
  obtain ⟨noSite, notExtern, noReloc⟩ := zone.2 x.pc (Nat.le_refl _) (by omega)
  have hv : x.rz (r.bv.setWidth 5) = ms.m.regs r.val := rel_reg regs hrA
  let x₁ : A64St := { x with pc := (ms.m.regs r.val).toNat }
  have step0 : (a64LTS code).step x none x₁ := by
    have h := a64_step (codeAt_head hc) hd (ExecA64.br (s := x) (rn := r.bv.setWidth 5))
    rw [hv] at h; exact h
  have step₀ : (a64LTSR code relocs).step x none x₁ := a64LTSR_step_of notExtern noReloc step0
  have det := a64LTSR_det_of (relocs := relocs) notExtern (by
    rintro ⟨w', i, hf, hd', d, a, rfl, -⟩
    rw [codeAt_head hc] at hf; cases hf
    rw [hd] at hd'; cases hd')
  let m₁ := a64TailM ms.m (prog.consts f)
  let xW : Nat → BitVec 64 := fun i => xWord mabi ms i
  let m' := xentryState Arch.a64 xW (prog.nparams f) m₁
  have xpost : XEntryPost Arch.a64 mabi ms.proc.ctxAddr (ctxWord mabi ms .xExtra) xW
      (prog.nparams f) m₁ m' :=
    xentryPost_exists Arch.a64 mabi ms.proc.ctxAddr a64_cArgs_nodup xW
      (by simp [Arch.a64]; exact stub.1) stub.2.1 m₁
  have edge : MachEvStep Arch.a64 mabi prog tbl runtime ms []
      { ms with m := m', func := f, entered := false } :=
    MachEvStep.tailInd running hop hfun inb (a64TailM_post ms.m _) xpost
  have regs1 : RegsRel m₁ x₁ := a64TailM_rel _ regs flagless
  have r28 : m₁.regs 28 = ms.proc.ctxAddr := rel.ctx
  obtain ⟨y, ypc, regs2, hlane⟩ := xentry_laneA64 (reds := reds) (abi := abi) (relocs := relocs)
    quiet pcOf (x₁ := x₁) stub regs1 r28 (xWords := xW)
    (fun i hi => by simp only [xW]; rw [xWord_lt (by have := stub.2.1; omega)]; rfl)
  have sp' : m'.regs 31 = ms.m.regs 31 := by
    rw [xentryState_keep (by simp [Arch.a64])]; rfl
  have rel2 : A64Rel mabi prog { ms with m := m', func := f, entered := false } y := by
    refine ⟨⟨ypc, regs2⟩, ?_, ?_, ?_, ?_⟩
    · show m'.regs 28 = ms.proc.ctxAddr
      rw [xentryState_keep (by simp [Arch.a64])]; exact r28
    · show ms.stackLo.toNat ≤ (m'.regs 31).toNat
      rw [sp']; exact rel.stackLo
    · show (m'.regs 31).toNat ≤ ms.stackTop.toNat
      rw [sp']; exact rel.stackTop
    · have h := rel.sep
      have hwc : ctxWord mabi { ms with m := m', func := f, entered := false } .heapLimit =
          ctxWord mabi ms .heapLimit := rfl
      unfold Separated at h ⊢
      rw [hwc]
      refine ⟨?_, h.2.1, h.2.2.1, ?_⟩
      · show (m'.regs 26).toNat ≤ _
        rw [xentryState_keep (by simp [Arch.a64])]; exact h.1
      · show _ ≤ (m'.regs 26).toNat
        rw [xentryState_keep (by simp [Arch.a64])]; exact h.2.2.2
  have top2 : TopRetA64 mabi dep prog { ms with m := m', func := f, entered := false } := by
    refine ⟨b0, lo, hi, ch, fun h => absurd h (by
      show ¬ dep f 0 = true; rw [entry0]; decide), ?_⟩
    show m'.regs 31 = if dep f 0 then _ else _
    rw [entry0, sp']; exact hsp
  have facts2 : TopFactsA64 dep prog { ms with m := m', func := f, entered := false } := by
    refine ⟨rfl, fun h => absurd h (by show ¬ dep f 0 = true; rw [entry0]; decide), ?_⟩
    show (m'.regs 31).toNat % 16 = 0
    rw [sp']; exact facts.2.2
  exact xentry_exitA64 quiet pcOf hc noSite det step₀ hlane edge
    ⟨rfl, Or.inl ⟨running, pending, rel2, top2, facts2, allStart _ _, hw⟩⟩

/-- **Blocks laid end to end run within their words** (AArch64): each block's words implement its
effect (`BlockInA64`, always enabled). -/
theorem a64_blocks_run {code : List Std.U8} :
    ∀ (blocks : List (List (BitVec 32) × (MState → MState))) (p : Nat) (s : A64St) (m : MState),
      (∀ b ∈ blocks, BlockInA64 b.1 b.2) →
      CodeAt code p (blocks.flatMap (·.1)) → s.pc = p → RegsRel m s →
      ∃ s', RunWithin (a64LTS code) A64St.pc p (p + 4 * (blocks.flatMap (·.1)).length) s s' ∧
        s'.pc = p + 4 * (blocks.flatMap (·.1)).length ∧
        RegsRel (blocks.foldl (fun m b => b.2 m) m) s'
  | [], p, s, m, _, _, hp, rel => ⟨s, by simpa [hp] using RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) (lo := s.pc) (hi := s.pc) s, by simp [hp], rel⟩
  | b :: rest, p, s, m, hb, hc, hp, rel => by
    simp only [List.flatMap_cons] at hc
    obtain ⟨hc1, hc2⟩ := codeAt_append hc
    obtain ⟨s1, run1, pc1, rel1⟩ := hb b (List.mem_cons_self ..) code p s m hc1 hp rel trivial
    obtain ⟨s2, run2, pc2, rel2⟩ :=
      a64_blocks_run rest (p + 4 * b.1.length) s1 (b.2 m) (fun b' h => hb b' (List.mem_cons_of_mem _ h))
        hc2 pc1 rel1
    refine ⟨s2, ?_, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.length_append]
      have := (run1.mono (Nat.le_refl _) (show p + 4 * b.1.length ≤ p + 4 * (b.1.length + (rest.flatMap (·.1)).length) by omega)).trans
        (run2.mono (show p ≤ p + 4 * b.1.length by omega) (by omega))
      simpa [Nat.mul_add, Nat.add_assoc] using this
    · simp only [List.flatMap_cons, List.length_append]; rw [pc2]; ring
    · simpa [List.foldl_cons] using rel2

/-- **The x-entry stub's run past the argument registers** (AArch64, `8 ≤ n`): the eight loads,
then the shift loop's blocks (`sblocks`, each a `BlockInA64` of its op, the ops `shiftOps` with
`x28` / `x17` / `x15`), then `b` to `target`; the state relates `shiftRun` of `xentryState`. -/
theorem xentry_withinA64_shift {x₁ : A64St} {m₁ : MState} {ctx : BitVec 64}
    {xWords : Nat → BitVec 64} {wOf : Nat → BitVec 32} {wb : BitVec 32} {d : BitVec 26}
    {target : Nat} (sblocks : List (List (BitVec 32) × mach.MachOp)) (c : MachEv.ShiftCfg) (k : Nat)
    (hw : XLoadWords mabi 8 wOf)
    (hsb : ∀ e ∈ sblocks, BlockInA64 e.1 (effOp e.2))
    (hops : sblocks.map (·.2) = MachEv.shiftOps c 28#u8 17#u8 15#u8 k)
    (hc0 : c.b = 28 ∧ c.s0 = 17 ∧ c.s1 = 15)
    (hc : CodeAt code x₁.pc ((List.range 8).map wOf ++ sblocks.flatMap (·.1) ++ [wb]))
    (hdb : decodeA64 wb = some (.branch false d))
    (tgt : brTarget (x₁.pc + 4 * 8 + 4 * (sblocks.flatMap (·.1)).length) d.toInt = some target)
    (regs : RegsRel m₁ x₁) (r28 : m₁.regs 28 = ctx)
    (xw : ∀ i < 8, m₁.mem.read64 (ctx + BitVec.ofNat 64 (mabi.ctxOff (.xReg i))) = xWords i) :
    ∃ y, RunWithin (a64LTS code) A64St.pc x₁.pc
        (x₁.pc + 4 * 8 + 4 * (sblocks.flatMap (·.1)).length + 4) x₁ y ∧
      y.pc = target ∧
      RegsRel (MachEv.shiftRun c k (xentryState Arch.a64 xWords 8 m₁)) y := by
  obtain ⟨hcLS, hcB⟩ := codeAt_append hc
  obtain ⟨hcL, hcS⟩ := codeAt_append hcLS
  simp only [List.length_map, List.length_range, List.length_append] at hcS hcB
  have r0 : RegsRel (xentryState Arch.a64 xWords 0 m₁) x₁ := by
    have : xentryState Arch.a64 xWords 0 m₁ = m₁ := by
      simp only [xentryState, List.take_zero, List.not_mem_nil, if_false]
    rw [this]; exact regs
  obtain ⟨s, run1, pc1, rel1⟩ := a64_xloads hw (le_refl _) hcL r28 xw _ 0 x₁ rfl (by omega) (by simp) r0
  let blocks := sblocks.map (fun e => (e.1, effOp e.2))
  have hfm : blocks.flatMap (·.1) = sblocks.flatMap (·.1) := by simp [blocks, List.flatMap_map]
  have hfold : ∀ m, blocks.foldl (fun m b => b.2 m) m = MachEv.shiftRun c k m := by
    intro m
    simp only [blocks, List.foldl_map]
    rw [← MachEv.shiftOps_fold c (b := 28#u8) (s0 := 17#u8) (s1 := 15#u8) (by rw [hc0.1]; rfl)
      (by rw [hc0.2.1]; rfl) (by rw [hc0.2.2]; rfl), ← hops, List.foldl_map]
  have hb : ∀ b ∈ blocks, BlockInA64 b.1 b.2 := by
    intro b hmem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact hsb e he
  obtain ⟨s2, run2, pc2, rel2⟩ :=
    a64_blocks_run blocks (x₁.pc + 4 * 8) s _ hb (by rw [hfm]; exact hcS) pc1 rel1
  rw [hfm] at run2 pc2
  rw [hfold] at rel2
  let y : A64St := { s2 with pc := target }
  have hfb : fetch32 code s2.pc = some wb := by
    rw [pc2, show x₁.pc + 4 * 8 + 4 * (sblocks.flatMap (·.1)).length =
      x₁.pc + 4 * (8 + (sblocks.flatMap (·.1)).length) by ring]; exact codeAt_head hcB
  have hexb : ExecA64 s2 (.branch false d) y := ExecA64.branch (by rw [pc2]; exact tgt)
  have stepb : (a64LTS code).step s2 none y := a64_step hfb hdb hexb
  have run3 : RunWithin (a64LTS code) A64St.pc x₁.pc
      (x₁.pc + 4 * 8 + 4 * (sblocks.flatMap (·.1)).length + 4) s2 y := by
    refine .step (by rw [pc2]; omega) (by rw [pc2]; omega) stepb ?_
      (RunWithin.refl (L := a64LTS code) (pcOf := A64St.pc) y)
    rintro e u ⟨-, w', i', hf', hd', hex'⟩
    rw [hfb] at hf'; cases hf'
    rw [hdb] at hd'; cases hd'
    exact a64_exec_det hex' hexb (by rintro ⟨_, _, h, _⟩; cases h)
  refine ⟨y, ?_, rfl, rel2⟩
  exact ((run1.mono (Nat.le_refl _) (by omega)).trans (run2.mono (by omega) (by omega))).trans run3

end BeamcProofs.Top
