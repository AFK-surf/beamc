/-
**(a) AArch64: the non-local `MachEvStep` edges of the F0 code on the relocation-aware machine**
(Front B, for K2's B4 first hop).

Each lemma starts from `a64Match x.pc ms.m x` (the pc-valued match; at a fused-pair boundary
`a64_fused_match_boundary` turns `A64FusedMatch` into it), runs on `a64LTSR code relocs` (#1160)
and ends with the edge as an explicit `MachEvStep` target state, the match at the next ISA pc,
and the ISA run. Re-establishing the whole `IsaMachEvRelA64` (layout, stack bounds, `retTop` /
`retSaved`, `Guard`) is B4's.

| F0 op(s) | words | lemma | edge |
|---|---|---|---|
| `FrameEnter frame` (`emit_op`) | `a64_emit_frameEnter` | `a64_frameEnter_edge` | `frameEnter` |
| `FrameEnter 16`, no CSRs (`a64_pairs`) | `stp xzr, x30, [sp, #-16]!` | `a64_frameEnter16_edge` | `frameEnter` |
| `FrameExit frame` (`emit_op`) | `a64_emit_frameExit` | `a64_frameExit_edge` | `frameExit` |
| `FrameExit 16` of the `a64_pairs` tail | `ldp xzr, x30, [sp], #16` | `a64_frameExit_edge` + `a64_ldpFrame16_run` | `frameExit` |
| `FrameExit 16` in the Return stub | `ldr x30, [sp, #8]; add sp, sp, #16` | `a64_frameExit_edge` + `a64_returnStubExit_run` | `frameExit` |
| `Ret` | `ret` | `a64_ret_edge` / `a64_retTop_edge` | `ret` / `retTop` |
| `TailJmpInd r` | `br xr` | `a64_tailInd_edge` | `tailInd` |
| `Trap` | `brk #0` | `a64_trap_edge` | `trap` (and `a64LTSR` has no step) |
| Return site: `b stub` + `MovRI x0 19` | `b`; `movz x0, #19` | `a64_returnSite_movRI_edge` | `localOp` (the `b` is in-block stutter) |

The words are those of `compile_program_certified` on `tests/fixtures/f0/f0.beam` for
`LinuxAArch64` (`module_info/0`: `stp`, `ldp`+`br`; `module_info/1`: the `emit_op` frame of 32;
the Return stub at 116). The path premise `hfree` is the B0b side condition (`ENC-EXTERN-RELOC`):
no state the block steps from stands at an external branch or a relocated word.
-/
import BeamcProofs.Sim.MachToIsa.IsaMachEvRel
import BeamcProofs.Sim.MachToIsa.ExternReloc
import BeamcProofs.Sim.MachToIsa.RetTrapMachEv
import BeamcProofs.Sim.MachToIsa.A64FrameEv
import BeamcProofs.Sim.MachToIsa.A64CallEv
import BeamcProofs.Sim.MachToIsa.SpillReadWrite

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The pc-valued match on AArch64: pc at `pc`, registers / flags / SP / memory related.
`A64Match addr m s` is `a64Match (addr m.pc) m s` by definition. -/
def a64Match (pc : Nat) (m : MState) (s : A64St) : Prop :=
  s.pc = pc ∧ RegsRel m s

theorem a64Match_iff {addr : Nat → Nat} {m : MState} {s : A64St} :
    A64Match addr m s ↔ a64Match (addr m.pc) m s := Iff.rfl

/-- The B0b side condition along an `a64LTS` run from `x`. -/
def A64PathFree (code : List Std.U8) (relocs : List Reloc) (x : A64St) : Prop :=
  ∀ u, Star (a64LTS code) x [] u → (∃ v, (a64LTS code).step u none v) →
    ¬ A64ExternAt code relocs u.pc ∧ NoRelocIn relocs u.pc 4

theorem A64PathFree.lift {code : List Std.U8} {relocs : List Reloc} {x t : A64St}
    (hf : A64PathFree code relocs x) (h : Star (a64LTS code) x [] t) :
    Star (a64LTSR code relocs) x [] t :=
  a64LTSR_star_of (s := x) hf h

/-! ## Frame words -/

theorem a64_frameEnter_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc} {frame : Std.U32}
    {mask : Nat} {ws : List (BitVec 32)} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter frame)) (hf0 : frame.val ≠ 0)
    (hf : A64FrameOk frame.val mask)
    (hsaved : prog.saved Arch.a64 ms.func = savedCsrs Arch.a64.csrs mask)
    (hws : ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length, sp := s.sp - BitVec.ofNat 64 frame.val,
                 mem := storeSeq s.mem (s.sp - BitVec.ofNat 64 frame.val)
                   (a64SlotBase frame.val mask) ((a64FrameSaves mask).map s.x) })
    (hc : CodeAt code x.pc ws) (hm : a64Match x.pc ms.m x) (hfree : A64PathFree code relocs x) :
    ∃ x' m', Star (a64LTSR code relocs) x [] x' ∧ a64Match (x.pc + 4 * ws.length) m' x' ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms [] { ms with m := m', entered := true } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ := a64_frameEnter_post hf hws x ms.m hc hm.2
  exact ⟨x', m', hfree.lift hrunx, ⟨hpc, hrel⟩,
    MachEvStep.frameEnter hrun hop hf0 (by rw [hsaved]; exact hpost)⟩

theorem a64_frameExit_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc} {frame : Std.U32}
    {mask : Nat} {ws : List (BitVec 32)} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameExit frame)) (hf0 : frame.val ≠ 0)
    (hf : A64FrameOk frame.val mask)
    (hsaved : prog.saved Arch.a64 ms.func = savedCsrs Arch.a64.csrs mask)
    (hws : ∀ code (s : A64St), CodeAt code s.pc ws → Star (a64LTS code) s []
        { s with pc := s.pc + 4 * ws.length,
                 x := loadSeq s.x s.mem s.sp (a64SlotBase frame.val mask) (a64FrameSaves mask),
                 sp := s.sp + BitVec.ofNat 64 frame.val })
    (hc : CodeAt code x.pc ws) (hm : a64Match x.pc ms.m x) (hfree : A64PathFree code relocs x) :
    ∃ x' m', Star (a64LTSR code relocs) x [] x' ∧ a64Match (x.pc + 4 * ws.length) m' x' ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms [] { ms with m := m' } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ := a64_frameExit_post hf hws x ms.m hc hm.2
  exact ⟨x', m', hfree.lift hrunx, ⟨hpc, hrel⟩,
    MachEvStep.frameExit hrun hop hf0 (by rw [hsaved]; exact hpost)⟩

theorem decode_stpFrame16 : decodeA64 0xA9BF7BFF#32 = some (.pair false 3 31 30 31 0x7E#7) := by
  decide

/-- `stp xzr, x30, [sp, #-16]!` (`a64_pairs`' 16-byte frame): SP − 16, zero at the new SP and
`x30` above it. -/
theorem a64_stpFrame16_run {code : List Std.U8} {s : A64St}
    (hc : CodeAt code s.pc [0xA9BF7BFF#32]) :
    Star (a64LTS code) s []
      { s with pc := s.pc + 4, sp := s.sp - 16,
               mem := (s.mem.write64 (s.sp - 16) 0).write64 (s.sp - 16 + 8) (s.x 30) } := by
  refine star_eq (star_one (a64_step (codeAt_head hc) decode_stpFrame16
    (ExecA64.pair (by decide) (by simp) (by decide)))) ?_
  have hoff : (0x7E#7 : BitVec 7).signExtend 64 <<< 3 = -16#64 := by decide
  simp only [A64St.pairExec, A64St.rsp, A64St.rz, A64St.wsp, A64St.adv, hoff, ite_true,
    Bool.false_eq_true, ite_false, show (3 : BitVec 2) ≠ 1 by decide,
    show (3 : BitVec 2) ≠ 2 by decide, show (30 : Reg) ≠ 31 by decide, ← BitVec.sub_eq_add_neg]
  rfl

private theorem off_lt {base a : BitVec 64} {n : Nat} (hn : n < 16)
    (ha : ¬ (a - base).toNat < 16) (h : a = base + BitVec.ofNat 64 n) : False := by
  apply ha
  rw [h, show base + BitVec.ofNat 64 n - base = BitVec.ofNat 64 n by
    rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat]
  omega

/-- **`FrameEnter 16` on the `a64_pairs` path** (no CSRs saved): the compact `stp` refines
`FrameEnterPost` (its extra zero word lies inside the frame). -/
theorem a64_frameEnter16_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc}
    {frame : Std.U32} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.FrameEnter frame)) (h16 : frame.val = 16)
    (hsaved : prog.saved Arch.a64 ms.func = [])
    (hc : CodeAt code x.pc [0xA9BF7BFF#32]) (hm : a64Match x.pc ms.m x)
    (hfree : A64PathFree code relocs x) :
    ∃ x' m', Star (a64LTSR code relocs) x [] x' ∧ a64Match (x.pc + 4) m' x' ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms [] { ms with m := m', entered := true } := by
  have hr := hm.2
  have hsp : ms.m.regs 31 = x.sp := hr.sp.symm
  let sp' := x.sp - 16
  let mem' := (x.mem.write64 sp' 0).write64 (sp' + 8) (x.x 30)
  let m' : MState := { ms.m with pc := ms.m.pc + 1, regs := Function.update ms.m.regs 31 sp', mem := mem', flags := none, mulOverflow := none, xflags := none }
  have hR : m'.regs = Function.update ms.m.regs 31 sp' := rfl
  have hsp16 : ms.m.regs 31 - BitVec.ofNat 64 16 = sp' := by rw [hsp]; rfl
  refine ⟨_, m', hfree.lift (a64_stpFrame16_run hc), ⟨rfl, ?_⟩,
    MachEvStep.frameEnter hrun hop (by omega) ?_⟩
  · refine ⟨fun r htr => ?_, fun a b h => by simp [m'] at h, ?_, rfl, fun ov h => by simp [m'] at h,
      fun src h => by simp [m'] at h, ?_, hr.flagless⟩
    · show x.x r = m'.regs r
      rw [hR, Function.update_of_ne (tracked_ne31 htr), hr.tracked r htr]
    · show sp' = m'.regs 31
      rw [hR, Function.update_self]
    · show x.x 17 = m'.regs 17
      rw [hR, Function.update_of_ne (show (17 : Nat) ≠ 31 by decide), hr.x17]
  · rw [hsaved, h16]
    refine ⟨?_, ?_, fun k hk => absurd hk (by simp), ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · show m'.regs 31 = _
      rw [hR, Function.update_self]
      exact hsp16.symm
    · intro r hr31
      rw [a64_sp] at hr31
      rw [hR, Function.update_of_ne hr31]
    · intro lr slot hlr
      rw [a64_lr, Option.some.injEq, Prod.mk.injEq] at hlr
      obtain ⟨rfl, rfl⟩ := hlr
      show (mem').read64 _ = _
      rw [show ms.m.regs Arch.a64.spReg - BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 - 8)
          = sp' + 8 by rw [a64_sp, hsp16]; rfl, Memory.read64_write64_same]
      exact hr.tracked 30 lr_tracked
    · intro a ha
      rw [a64_sp, hsp16] at ha
      show mem' a = _
      rw [← hr.mem]
      simp only [mem']
      rw [write64_byte_keep _ _ _ _ (fun i hi h => off_lt (n := 8 + i) (by omega) ha
            (by rw [h, BitVec.add_assoc, BitVec.ofNat_add]; rfl)),
        write64_byte_keep _ _ _ _ (fun i hi h => off_lt (n := i) (by omega) ha h)]

theorem decode_ldpFrame16 : decodeA64 0xA8C17BFF#32 = some (.pair true 1 31 30 31 2) := by
  decide

/-- `ldp xzr, x30, [sp], #16` (`a64_pairs`' frame pop) is the `FrameExit 16` word sequence for
no CSRs: the `hws` premise of `a64_frameExit_edge` with `ws = [ldp]`, `frame = 16`, `mask = 0`. -/
theorem a64_ldpFrame16_run : ∀ code (s : A64St), CodeAt code s.pc [0xA8C17BFF#32] →
    Star (a64LTS code) s []
      { s with pc := s.pc + 4 * [0xA8C17BFF#32].length,
               x := loadSeq s.x s.mem s.sp (a64SlotBase 16 0) (a64FrameSaves 0),
               sp := s.sp + BitVec.ofNat 64 16 } := by
  intro code s hc
  have h1 := star_one (a64_step (codeAt_head hc) decode_ldpFrame16
    (ExecA64.pair (s := s) (by decide) (fun _ => by decide) (fun _ => rfl)))
  refine star_eq h1 ?_
  have hsel : a64FrameSaves 0 = [30] := by decide
  have hbase : a64SlotBase 16 0 = 8 := by decide
  simp only [hsel, hbase, loadSeq, A64St.pairExec, A64St.rsp, A64St.wz, A64St.wsp, A64St.adv,
    ite_true, show (1 : BitVec 2) ≠ 2 by decide, show (30 : Reg) ≠ 31 by decide, ite_false,
    List.length_singleton]
  rfl

theorem decode_returnStubExit :
    [0xF94007FE#32, 0x910043FF#32].map decodeA64 =
      [some (.ldStImm true false 30 31 1), some (.addSubImm false false false 31 31 16)] := by
  decide

/-- The Return stub's `ldr x30, [sp, #8]; add sp, sp, #16` is the `FrameExit 16` word sequence
for no CSRs (the `hws` premise of `a64_frameExit_edge`). -/
theorem a64_returnStubExit_run : ∀ code (s : A64St),
    CodeAt code s.pc [0xF94007FE#32, 0x910043FF#32] →
    Star (a64LTS code) s []
      { s with pc := s.pc + 4 * [0xF94007FE#32, 0x910043FF#32].length,
               x := loadSeq s.x s.mem s.sp (a64SlotBase 16 0) (a64FrameSaves 0),
               sp := s.sp + BitVec.ofNat 64 16 } := by
  intro code s hc
  have hdec := decode_returnStubExit
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hdec
  obtain ⟨d1, d2, -⟩ := hdec
  have c2 := codeAt_tail hc
  have hsel : a64FrameSaves 0 = [30] := by decide
  have hbase : a64SlotBase 16 0 = 8 := by decide
  have e1 : ExecA64 s (.ldStImm true false 30 31 1)
      { s with pc := s.pc + 4, x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) } := by
    have := ExecA64.ldStImm (s := s) (load := true) (rt := 30) (rn := 31) (off := 1)
    convert this using 1
    simp [A64St.transfer64, A64St.wz, A64St.rsp, A64St.adv]
  have e2 : ExecA64 { s with pc := s.pc + 4, x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) }
      (.addSubImm false false false 31 31 16)
      { s with pc := s.pc + 4 + 4, sp := s.sp + 16,
               x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) } := by
    have := ExecA64.addSubImm
      (s := { s with pc := s.pc + 4, x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) })
      (sub := false) (flags := false) (lsl := false) (rd := 31) (rn := 31) (imm12 := 16)
    convert this using 1
    simp [A64St.wsp, A64St.rsp, A64St.adv]
  refine star_eq (star_trans0 (star_one (a64_step (codeAt_head hc) d1 e1))
    (star_one (a64_step (codeAt_head c2) d2 e2))) ?_
  simp only [hsel, hbase, loadSeq, List.length_cons, List.length_nil]
  congr 1 <;> first | omega | rfl

/-! ## Ret, TailJmpInd, Trap -/

/-- `Ret` to the caller: on AArch64 the return address is `x30` (`raOf Arch.a64`); SP is back at
the frame's entry SP. `henv`: the caller's constants are AArch64's (flagless). -/
theorem a64_ret_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc}
    {fr : MachFrame} {rest : List MachFrame} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some .Ret) (hfr : ms.frames = fr :: rest)
    (hsp : ms.m.regs Arch.a64.spReg = fr.sp)
    (hra : ms.m.regs 30 = prog.retAddr fr.func fr.retOp)
    (henv : (prog.consts fr.func).logicFlags = false ∧ (prog.consts fr.func).shiftFlags = false)
    (hc : CodeAt code x.pc [encode.aarch64.RET.bv]) (hm : a64Match x.pc ms.m x)
    (hfree : A64PathFree code relocs x) :
    ∃ x' m', Star (a64LTSR code relocs) x [] x' ∧
      a64Match (prog.retAddr fr.func fr.retOp).toNat m' x' ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms []
        { ms with m := m', func := fr.func, frames := rest, entered := true } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ := a64_ret_machEv fr.retOp hc hm.2 henv
  have hraOf : raOf Arch.a64 ms.m = prog.retAddr fr.func fr.retOp := hra
  exact ⟨x', m', hfree.lift hrunx, ⟨by rw [hpc, hraOf], hrel⟩,
    MachEvStep.ret hrun hop hfr hsp hraOf hpost⟩

/-- `Ret` from the entry function to the boot trampoline. -/
theorem a64_retTop_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc}
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some .Ret)
    (hfr : ms.frames = []) (hra : ms.m.regs 30 = prog.entryRet)
    (hc : CodeAt code x.pc [encode.aarch64.RET.bv]) (hm : a64Match x.pc ms.m x)
    (hfree : A64PathFree code relocs x) :
    ∃ x', Star (a64LTSR code relocs) x [] x' ∧ x'.pc = prog.entryRet.toNat ∧
      x'.x Arch.a64.retReg = ms.m.regs Arch.a64.retReg ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms []
        { ms with outcome := .returned (ms.m.regs Arch.a64.retReg) } := by
  obtain ⟨x', hrunx, hpc, hret⟩ := a64_retTop_machEv hc hm.2
  have hraOf : raOf Arch.a64 ms.m = prog.entryRet := hra
  exact ⟨x', hfree.lift hrunx, by rw [hpc, hraOf], hret, MachEvStep.retTop hrun hop hfr hraOf⟩

/-- `TailJmpInd r` (`br xr`). `henv`: the target's constants are AArch64's (flagless). -/
theorem a64_tailInd_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc} {r : Std.U8} {f : Nat}
    {w : BitVec 32} (hrun : ms.outcome = .running)
    (hop : prog.opAt ms.func ms.m.pc = some (.TailJmpInd r))
    (hfun : prog.funcAt (ms.m.regs r.val) = some f) (hlt : f < prog.funcs.length)
    (hc : CodeAt code x.pc [w]) (dec : decodeA64 w = some (.br (r.bv.setWidth 5)))
    (hr31 : r.val < 31) (hr16 : r.val ≠ 16)
    (henv : (prog.consts f).logicFlags = false ∧ (prog.consts f).shiftFlags = false)
    (hm : a64Match x.pc ms.m x) (hfree : A64PathFree code relocs x) :
    ∃ x' m', Star (a64LTSR code relocs) x [] x' ∧ a64Match (ms.m.regs r.val).toNat m' x' ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms []
        { ms with m := m', func := f, entered := false } := by
  obtain ⟨x', m', hrunx, hpc, hpost, hrel⟩ :=
    a64_tailJmpInd_machEv (env := prog.consts f) (entry := (ms.m.regs r.val).toNat) hc dec hr31
      hr16 rfl henv hm.2
  exact ⟨x', m', hfree.lift hrunx, ⟨hpc, hrel⟩, MachEvStep.tailInd hrun hop hfun hlt hpost⟩

/-- `Trap` (`brk #0`): the fault edge, and no `a64LTSR` step. -/
theorem a64_trap_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : Runtime W}
    {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc}
    (hrun : ms.outcome = .running) (hop : prog.opAt ms.func ms.m.pc = some .Trap)
    (hc : CodeAt code x.pc [encode.aarch64.BRK0.bv]) :
    MachEvStep Arch.a64 abi prog tbl runtime ms [] { ms with outcome := .fault } ∧
      ∀ e x', ¬ (a64LTSR code relocs).step x e x' := by
  obtain ⟨hedge, hstuck⟩ := a64_trap_machEv (abi := abi) (tbl := tbl) (runtime := runtime) ms hrun
    hop hc
  refine ⟨hedge, fun e x' hst => ?_⟩
  obtain ⟨-, ⟨⟨-, w, hf, hw⟩, -⟩ | ⟨-, -, hx⟩⟩ := hst
  · rw [codeAt_head hc] at hf
    cases hf
    revert hw
    unfold encode.aarch64.BRK0
    decide
  · exact hstuck none x' hx

/-! ## The Return site's first block -/

theorem decode_movzX0_19 : decodeA64 0xD2800260#32 = some (.movWide 2 0 19 0) := by decide

/-- The Return site: `b stub` (in-function, in-block stutter) and the stub's `movz x0, #19` for
`MovRI x0 19`, a `localOp` edge. The stub's `FrameExit 16` is `a64_frameExit_edge` with
`a64_returnStubExit_run` at `stub + 4`, its `Ret` is `a64_ret_edge` at `stub + 12`. -/
theorem a64_returnSite_movRI_edge {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {ms : State W} {x : A64St} {code : List Std.U8} {relocs : List Reloc}
    {ops : List mach.MachOp} {w : BitVec 32} {imm : BitVec 26} {stub : Nat}
    (hrun : ms.outcome = .running) (hfn : prog.funcs[ms.func]? = some ops)
    (hi : ops[ms.m.pc]? = some (.MovRI 0#u8 19#u64))
    (hc : CodeAt code x.pc [w]) (hd : decodeA64 w = some (.branch false imm))
    (ht : brTarget x.pc imm.toInt = some stub) (hstub : CodeAt code stub [0xD2800260#32])
    (hm : a64Match x.pc ms.m x) (hfree : A64PathFree code relocs x) :
    ∃ x', Star (a64LTSR code relocs) x [] x' ∧ a64Match (stub + 4) (ms.m.set 0 19).adv x' ∧
      MachEvStep Arch.a64 abi prog tbl runtime ms [] { ms with m := (ms.m.set 0 19).adv } := by
  have h1 := a64_b_run hc hd ht
  set u : A64St := { x with pc := stub } with hu
  have e1 : ExecA64 u (.movWide 2 0 19 0) { u with pc := stub + 4, x := Function.update u.x 0 19 } := by
    have := ExecA64.movWide (s := u) (opc := 2) (rd := 0) (imm := 19) (hw := 0)
      (y := 19) (by unfold MovStep; exact Or.inl ⟨rfl, by decide⟩)
    convert this using 1
    simp [A64St.wz, A64St.adv, hu]
  have h2 := star_one (a64_step (s := u) (codeAt_head hstub) decode_movzX0_19 e1)
  have hrel : RegsRel (ms.m.set 0 19) { u with x := Function.update u.x 0 19 } :=
    rel_write_keep hm.2 (d := 0) (.inl ⟨by decide, by decide, by decide⟩) 19
  have hgpr : IsGpr 0#u8 := by unfold IsGpr; decide
  refine ⟨_, hfree.lift (star_trans0 h1 h2), ⟨rfl, hrel⟩,
    MachEvStep.localOp hrun hfn (MachStep.movRI hi hgpr)⟩

end BeamcProofs.Sim
