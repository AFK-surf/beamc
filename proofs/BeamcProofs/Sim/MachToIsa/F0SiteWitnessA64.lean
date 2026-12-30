/-
`ENC-STUB-BYTES` on the F0 instance (AArch64): the steps of `module_info/0` that
`encode_function` emits through `a64_pairs` (Step kind 8) or a setup site (`a64_setup`, kind 7)
instead of `emit_op`, evaluated on the ISA model. Seven steps (`stepsF0A64`), six lemmas:
`FrameEnter`, `Cmp` (`CmpRI` + `Jcc`, one step) and `FrameExit` are kind 8, `TailInd` is kind 0
(`emit_op`'s `br`), `CallImm`, `Yield` and `Return` are kind 7; `f0_a64_tailInd_site` runs the
`FrameExit` and `TailInd` steps together, as they follow each other in the text.

| step | Mach ops | site words | stub words |
|---|---|---|---|
| FrameEnter | `FrameEnter 16` | `stp xzr, x30, [sp, #-16]!` | — |
| Cmp | `CmpRI x0 0` + `Jcc Eq` | `cbz x0, label` | — |
| FrameExit | `FrameExit 16` | `ldp xzr, x30, [sp], #16` | — |
| TailInd | `TailJmpInd x0` | `br x0` | — |
| CallImm | `MovRI x1 <MFA>` + `CallFunc` | `bl stub` | `movz/movk/movk x1; b thunk` |
| Yield | `MovRR x0 x28` + `CallRt Yield` | `bl stub` | `mov x0, x28; b thunk` |
| Return | `MovRI x0 19` + `FrameExit 16` + `Ret` | `b stub` | `movz x0, #19; ldr x30, [sp, #8]; add sp, sp, #16; ret` |

The words are those of `compile_program_certified` on `tests/fixtures/f0/f0.beam` for
`LinuxAArch64` (`module_info/0` is function 1, text 8..56; its stubs at 116, 148 and 168); the
branch targets are premises (`brTarget … = some …`), as relocations and stub placement resolve
them. Each lemma takes the words as `CodeAt` premises, to be read off the AArch64 image's
`.text` once P3's data has it; that the encoder emits them in general is the `ENC-STUB-BYTES`
obligation. `cbz` leaves NZCV alone where `CmpRI` sets it, so the fusion is sound only when the
flags are dead after the `Jcc` on both paths; `a64_pairs` checks only that the next op is not a
`Jcc` / `SetCC` (`reads_flags(rest.first())`), and `verify_encoded` checks nothing more
(`ENCODE-FUSED-SHAPE`).
-/
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0SiteWitnessA64

open BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Sim

/-- Closes a site run's final-state equation: `rfl`, else field by field, splitting the
`Function.update`s. -/
local macro "site_close" : tactic =>
  `(tactic| first
    | rfl
    | (congr 1 <;> first
        | rfl
        | (funext k; unfold Function.update; split_ifs <;> first | rfl | simp_all | omega)))

/-! ## FrameEnter 16: `stp xzr, x30, [sp, #-16]!` -/

theorem decode_stpFrame16 : decodeA64 0xA9BF7BFF#32 = some (.pair false 3 31 30 31 0x7E#7) := by
  decide

/-- `FrameEnter 16` on the pair path: SP − 16, the zero word at the new SP and the return
address (`x30`) above it; registers and flags unchanged. -/
theorem f0_a64_frameEnter_site {code : List Std.U8} {s : A64St}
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

/-! ## Cmp: `cbz x0, label` for `CmpRI x0 0` + `Jcc Eq` -/

theorem decode_cbzX0 : decodeA64 0xB40000A0#32 = some (.cbz false 0 5) := by decide

/-- `CmpRI x0 0` + `Jcc Eq` fused into `cbz x0`: to the label when `x0 = 0`, else on. -/
theorem f0_a64_cmp_site {code : List Std.U8} {s : A64St} {w : BitVec 32} {imm : BitVec 19}
    {t : Nat} (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.cbz false 0 imm))
    (ht : brTarget s.pc imm.toInt = some t) :
    (s.x 0 = 0 → Star (a64LTS code) s [] { s with pc := t }) ∧
      (s.x 0 ≠ 0 → Star (a64LTS code) s [] s.adv) := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · exact star_one (a64_step (codeAt_head hc) hd
      (ExecA64.cbzTaken (by simp [cbTaken, A64St.rz, h0]) ht))
  · exact star_one (a64_step (codeAt_head hc) hd
      (ExecA64.cbzNot (by simpa [cbTaken, A64St.rz] using h0)))

/-! ## FrameExit 16 (kind 8) then TailJmpInd (kind 0): `ldp xzr, x30, [sp], #16; br x0` -/

theorem decode_ldpFrame16 : decodeA64 0xA8C17BFF#32 = some (.pair true 1 31 30 31 2) := by
  decide

theorem decode_brX0 : decodeA64 0xD61F0000#32 = some (.br 0) := by decide

/-- The `FrameExit 16` step (pair, `ldp`) then the `TailJmpInd x0` step (`br`): `x30` reloaded
from `[SP + 8]`, SP + 16, then to `x0`. -/
theorem f0_a64_tailInd_site {code : List Std.U8} {s : A64St}
    (hc : CodeAt code s.pc [0xA8C17BFF#32, 0xD61F0000#32]) :
    Star (a64LTS code) s []
      { s with pc := (s.x 0).toNat, sp := s.sp + 16,
               x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) } := by
  have h1 := star_one (a64_step (codeAt_head hc) decode_ldpFrame16
    (ExecA64.pair (s := s) (by decide) (fun _ => by decide) (fun _ => rfl)))
  have e1 : s.pairExec true 1 31 30 31 2 =
      { s with pc := s.pc + 4, sp := s.sp + 16,
               x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) } := by
    simp only [A64St.pairExec, A64St.rsp, A64St.wz, A64St.wsp, A64St.adv, ite_true,
      show (1 : BitVec 2) ≠ 2 by decide, show (30 : Reg) ≠ 31 by decide, ite_false]
    rfl
  rw [e1] at h1
  have hc2 : CodeAt code (s.pc + 4) [0xD61F0000#32] := codeAt_tail hc
  have h2 := star_one (a64_step (s := { s with pc := s.pc + 4, sp := s.sp + 16, x := Function.update s.x 30 (s.mem.read64 (s.sp + 8)) }) (codeAt_head hc2) decode_brX0 ExecA64.br)
  refine star_eq (star_trans0 h1 h2) ?_
  simp only [A64St.rz]
  site_close

/-! ## CallImm: `bl stub; stub: movz/movk/movk x1, <MFA>; b thunk` -/

theorem decode_mfaWords :
    [0xD2800321#32, 0xF2A00441#32, 0xF2C00021#32].map decodeA64 =
      [Inst.movWide 2 1 0x19 0, Inst.movWide 3 1 0x22 1, Inst.movWide 3 1 1 2].map some := by
  decide

/-- The `CallImm` site of `module_info/0` (`MovRI x1, 0x1_0022_0019` + `CallFunc` to the
`apply_mfa_packed` thunk): the ISA reaches the thunk with `x30` = the instruction after the
site, `x1` = the packed MFA, SP, memory and flags unchanged. -/
theorem f0_a64_callImm_site {code : List Std.U8} {s : A64St} {w w2 : BitVec 32}
    {imm imm2 : BitVec 26} {stub thunk : Nat}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch true imm))
    (ht : brTarget s.pc imm.toInt = some stub)
    (hstub : CodeAt code stub [0xD2800321#32, 0xF2A00441#32, 0xF2C00021#32, w2])
    (hd2 : decodeA64 w2 = some (.branch false imm2))
    (ht2 : brTarget (stub + 12) imm2.toInt = some thunk) :
    Star (a64LTS code) s []
      { s with pc := thunk,
               x := Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 1
                 0x100220019#64 } := by
  have h1 := a64_bl_run hc hd ht
  set u1 : A64St :=
    { s with pc := stub, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } with hu1
  have hc3 := (codeAt_append (ws1 := [0xD2800321#32, 0xF2A00441#32, 0xF2C00021#32])
    (ws2 := [w2]) hstub)
  have hrun : MovRun (u1.x (1 : Reg).toNat)
      [Inst.movWide 2 1 0x19 0, Inst.movWide 3 1 0x22 1, Inst.movWide 3 1 1 2] 0x100220019#64 :=
    ⟨0x19#64, by unfold MovStep; exact Or.inl ⟨rfl, by decide⟩,
      0x220019#64, by unfold MovStep; decide,
      0x100220019#64, by unfold MovStep; decide, rfl⟩
  have h2 := movrun_exec code 1 (by decide) _ _ u1 _ hc3.1 decode_mfaWords (by decide) hrun
  have h3 := a64_b_run (s := { u1 with pc := u1.pc + 4 * 3, x := Function.update u1.x (1 : Reg).toNat 0x100220019#64 })
    (by simpa [hu1] using hc3.2) hd2 (by simpa [hu1] using ht2)
  refine star_eq (star_trans0 h1 (star_trans0 h2 h3)) ?_
  simp only [hu1]
  site_close

/-! ## Yield: `bl stub; stub: mov x0, x28; b thunk` -/

theorem decode_movX0X28 : decodeA64 0xAA1C03E0#32 = some (.logicReg 1 0 0 31 28 0) := by decide

/-- The `Yield` site of `module_info/0` (`MovRR x0, x28` + `CallRt Yield`): the ISA reaches the
yield thunk with `x30` = the instruction after the site, `x0` = `x28` (ctx), SP, memory and flags
unchanged. -/
theorem f0_a64_yield_site {code : List Std.U8} {s : A64St} {w w2 : BitVec 32}
    {imm imm2 : BitVec 26} {stub thunk : Nat}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch true imm))
    (ht : brTarget s.pc imm.toInt = some stub)
    (hstub : CodeAt code stub [0xAA1C03E0#32, w2])
    (hd2 : decodeA64 w2 = some (.branch false imm2))
    (ht2 : brTarget (stub + 4) imm2.toInt = some thunk) :
    Star (a64LTS code) s []
      { s with pc := thunk,
               x := Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 0
                 (s.x 28) } := by
  have h1 := a64_bl_run hc hd ht
  set u1 : A64St :=
    { s with pc := stub, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } with hu1
  have hc1 : CodeAt code u1.pc [0xAA1C03E0#32] := codeAt_head1 hstub
  have h2 := star_one (a64_step (codeAt_head hc1) decode_movX0X28 (ExecA64.logicReg (s := u1)))
  have e2 : (let y := logicOp 1 (u1.rz 31) (shiftReg 0 (u1.rz 28) 0)
      if (1 : BitVec 2) = 3 then ((u1.wz 0 y).setF (logicFlags y)).adv else (u1.wz 0 y).adv) =
      { u1 with pc := stub + 4, x := Function.update u1.x 0 (s.x 28) } := by
    simp [A64St.wz, A64St.adv, A64St.rz, logicOp, shiftReg, hu1, Function.update]
  rw [e2] at h2
  have h3 := a64_b_run (s := { u1 with pc := stub + 4, x := Function.update u1.x 0 (s.x 28) })
    (codeAt_tail hstub) hd2 ht2
  refine star_eq (star_trans0 h1 (star_trans0 h2 h3)) ?_
  simp only [hu1]
  site_close

/-! ## Return: `b stub; stub: movz x0, #19; ldr x30, [sp, #8]; add sp, sp, #16; ret` -/

theorem decode_returnStub :
    [0xD2800260#32, 0xF94007FE#32, 0x910043FF#32, 0xD65F03C0#32].map decodeA64 =
      [some (.movWide 2 0 19 0), some (.ldStImm true false 30 31 1),
        some (.addSubImm false false false 31 31 16), some .ret] := by
  decide

/-- The `Return` step of `module_info/0` (`MovRI x0 19` + `FrameExit 16` + `Ret`): `b` to the
shared stub, which sets `x0` = 19, reloads `x30` from `[SP + 8]`, pops the 16-byte frame and
returns to that address. Memory and flags unchanged. -/
theorem f0_a64_return_site {code : List Std.U8} {s : A64St} {w : BitVec 32}
    {imm : BitVec 26} {stub : Nat}
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.branch false imm))
    (ht : brTarget s.pc imm.toInt = some stub)
    (hstub : CodeAt code stub [0xD2800260#32, 0xF94007FE#32, 0x910043FF#32, 0xD65F03C0#32]) :
    Star (a64LTS code) s []
      { s with pc := (s.mem.read64 (s.sp + 8)).toNat, sp := s.sp + 16,
               x := Function.update (Function.update s.x 0 19) 30 (s.mem.read64 (s.sp + 8)) } := by
  have hdec := decode_returnStub
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at hdec
  obtain ⟨d1, d2, d3, d4, -⟩ := hdec
  have c2 := codeAt_tail hstub
  have c3 := codeAt_tail c2
  have c4 := codeAt_tail c3
  have h1 := a64_b_run hc hd ht
  have e1 : ExecA64 { s with pc := stub } (.movWide 2 0 19 0) { s with pc := stub + 4, x := Function.update s.x 0 19 } := by
    have := ExecA64.movWide (s := { s with pc := stub }) (opc := 2) (rd := 0) (imm := 19) (hw := 0)
      (y := 19) (by unfold MovStep; exact Or.inl ⟨rfl, by decide⟩)
    convert this using 1
    simp [A64St.wz, A64St.adv]
  have e2 : ExecA64 { s with pc := stub + 4, x := Function.update s.x 0 19 } (.ldStImm true false 30 31 1) { s with pc := stub + 8, x := Function.update (Function.update s.x 0 19) 30 (s.mem.read64 (s.sp + 8)) } := by
    have := ExecA64.ldStImm (s := { s with pc := stub + 4, x := Function.update s.x 0 19 }) (load := true) (rt := 30) (rn := 31) (off := 1)
    convert this using 1
    simp [A64St.transfer64, A64St.wz, A64St.rsp, A64St.adv]
  have e3 : ExecA64 { s with pc := stub + 8, x := Function.update (Function.update s.x 0 19) 30 (s.mem.read64 (s.sp + 8)) } (.addSubImm false false false 31 31 16) { s with pc := stub + 12, sp := s.sp + 16, x := Function.update (Function.update s.x 0 19) 30 (s.mem.read64 (s.sp + 8)) } := by
    have := ExecA64.addSubImm (s := { s with pc := stub + 8, x := Function.update (Function.update s.x 0 19) 30 (s.mem.read64 (s.sp + 8)) }) (sub := false) (flags := false) (lsl := false) (rd := 31) (rn := 31) (imm12 := 16)
    convert this using 1
    simp [A64St.wsp, A64St.rsp, A64St.adv]
  have s1 := star_one (a64_step (codeAt_head hstub) d1 e1)
  have s2 := star_one (a64_step (codeAt_head c2) d2 e2)
  have s3 := star_one (a64_step (codeAt_head c3) d3 e3)
  have s4 := star_one (a64_step (s := { s with pc := stub + 12, sp := s.sp + 16, x := Function.update (Function.update s.x 0 19) 30 (s.mem.read64 (s.sp + 8)) }) (codeAt_head c4) d4 ExecA64.ret)
  refine star_eq (star_trans0 h1 (star_trans0 s1 (star_trans0 s2 (star_trans0 s3 s4)))) ?_
  simp only
  site_close

end BeamcProofs.Sim.F0SiteWitnessA64
