/-
The AArch64 F0 site steps (B0c, `ENC-STUB-BYTES` / `ENC-EXTERN-RELOC`): the setup sites the encoder
emits through a shared cold stub (`STEP_A64_SETUP`) and the in-line reload after a yield
(`STEP_SITES`), run on the pre-link machine `a64LTSR`. Each lemma takes the site's and the stub's
words as `CodeAt` premises with their decodings, so an instance reads them off the image
(`tablesF0A64.text`) and discharges the decodings by `decide`; a stub's `b` to a runtime thunk is
the relocation `RelocAtA64` at its offset, and the run ends at `externPc` of it.

| step | Mach ops | site words | stub words |
|---|---|---|---|
| CallImm | `MovRI x1 imm` + `CallFunc <apply thunk>` | `bl stub` | `movz/movk x1 …; b thunk` |
| Yield | `Store`* + `MovRR x0 x28` + `CallRt Yield` | `bl stub` | `(str xr, [sp, #off])*; mov x0, x28; b thunk` |
| Return | `MovRI x0 v` + `FrameExit n` + `Ret` | `b stub` | `movz x0 …; ldr x30, [sp, #o]; add sp, sp, #n; ret` |
| Reload | `Load xr [x31 + off]` | `ldr xr, [sp, #off]` | — |
-/
import BeamcProofs.Sim.MachToIsa.F0SiteWitness
import BeamcProofs.Sim.MachToIsa.A64GrowMachEv

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0SiteWitness

open BeamcProofs BeamcProofs.A64 BeamcProofs.Spec.Mach BeamcProofs.Sim

/-- One step of `a64LTS` at a word with no relocation in it is a step of `a64LTSR`. -/
theorem a64R_one {code : List Std.U8} {relocs : List Reloc} {s s' : A64St}
    (hn : NoRelocIn relocs s.pc 4) (h : (a64LTS code).step s none s') :
    Star (a64LTSR code relocs) s [] s' :=
  star_one (a64LTSR_step_of (not_a64ExternAt_of_noReloc hn) hn h)

/-! ## `mov_imm` words on `a64LTSR` -/

/-- The value a `movz`/`movn` + `movk`* sequence leaves, whatever the register held before
(`none` when it does not start with `movz`/`movn` or holds another instruction). -/
def movChainVal : List Inst → Option (BitVec 64)
  | .movWide opc _ imm hw :: is =>
    if opc = 2 then movChainK (imm.setWidth 64 <<< (16 * hw.toNat)) is
    else if opc = 0 then movChainK (~~~(imm.setWidth 64 <<< (16 * hw.toNat))) is
    else none
  | _ => none
where
  movChainK (x : BitVec 64) : List Inst → Option (BitVec 64)
    | [] => some x
    | .movWide opc _ imm hw :: is =>
      if opc = 3 then
        movChainK ((x &&& ~~~(0xFFFF#64 <<< (16 * hw.toNat))) |||
          (imm.setWidth 64 <<< (16 * hw.toNat))) is
      else none
    | _ => none

theorem movChainK_run : ∀ (is : List Inst) (x v : BitVec 64),
    movChainVal.movChainK x is = some v → MovRun x is v
  | [], x, v, h => by simp [movChainVal.movChainK] at h; simp [MovRun, h]
  | i :: is, x, v, h => by
    cases i with
    | movWide opc rd imm hw =>
      simp only [movChainVal.movChainK] at h
      split at h
      · exact ⟨_, Or.inr (Or.inr ⟨by assumption, rfl⟩), movChainK_run is _ v h⟩
      · simp at h
    | _ => simp [movChainVal.movChainK] at h

theorem movChainVal_run {is : List Inst} {v : BitVec 64} (h : movChainVal is = some v)
    (x : BitVec 64) : MovRun x is v := by
  match is, h with
  | .movWide opc rd imm hw :: is, h =>
    simp only [movChainVal] at h
    split at h
    · exact ⟨_, Or.inl ⟨by assumption, rfl⟩, movChainK_run is _ v h⟩
    · split at h
      · exact ⟨_, Or.inr (Or.inl ⟨by assumption, rfl⟩), movChainK_run is _ v h⟩
      · simp at h

/-- `movrun_exec` on `a64LTSR`, the words holding no relocation. -/
theorem movrunR_exec (code : List Std.U8) (relocs : List Reloc) (d : Reg) (hd31 : d ≠ 31) :
    ∀ (ws : List (BitVec 32)) (insts : List Inst) (s : A64St) (v : BitVec 64),
      NoRelocIn relocs s.pc (4 * ws.length) →
      CodeAt code s.pc ws → ws.map decodeA64 = insts.map some →
      (∀ i ∈ insts, instRd i = some d) → MovRun (s.x d.toNat) insts v →
      Star (a64LTSR code relocs) s []
        { s with pc := s.pc + 4 * ws.length, x := Function.update s.x d.toNat v }
  | [], insts, s, v, _, _, hdec, _, hrun => by
    cases insts with
    | nil =>
      simp only [MovRun] at hrun; subst hrun
      have : Function.update s.x d.toNat (s.x d.toNat) = s.x := by simp
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, this]
      exact Star.refl _
    | cons _ _ => simp at hdec
  | w :: ws, insts, s, v, hn, hc, hdec, hrd, hrun => by
    cases insts with
    | nil => simp at hdec
    | cons i is =>
      have hn' : NoRelocIn relocs s.pc (4 + 4 * ws.length) := by
        have e : 4 * (w :: ws).length = 4 + 4 * ws.length := by simp; omega
        rw [← e]; exact hn
      obtain ⟨hn1, hn2⟩ := noRelocIn_append hn'
      simp only [List.map_cons, List.cons.injEq] at hdec
      obtain ⟨hdi, hdec⟩ := hdec
      obtain ⟨z, hz, hrest⟩ := hrun
      have hri := hrd i (by simp)
      have hrz : s.rz d = s.x d.toNat := by unfold A64St.rz; rw [ite_eq_right hd31]
      have hstep : (a64LTS code).step s none
          { s with pc := s.pc + 4, x := Function.update s.x d.toNat z } := by
        apply a64_step (codeAt_head hc) hdi
        cases i with
        | movWide opc rd imm hw =>
          obtain rfl : rd = d := by simpa [instRd] using hri
          have := ExecA64.movWide (s := s) (by rw [hrz]; exact hz)
          simp only [A64St.wz, A64St.adv, ite_eq_right hd31] at this
          exact this
        | logicImm opc rd rn bm =>
          obtain rfl : rd = d := by simpa [instRd] using hri
          obtain ⟨ho, hn, hbm⟩ := hz
          subst ho hn
          have := ExecA64.logicImm (s := s) (opc := 1) (rd := rd) (rn := 31) hbm
          simp only [A64St.rz, A64St.wsp, A64St.adv, ite_eq_right hd31] at this
          simpa [logicOp] using this
        | _ => simp [MovStep] at hz
      have ih := movrunR_exec code relocs d hd31 ws is
        { s with pc := s.pc + 4, x := Function.update s.x d.toNat z } v hn2 (codeAt_tail hc) hdec
        (fun j hj => hrd j (by simp [hj])) (by simpa using hrest)
      have := star_trans0 (a64R_one hn1 hstep) ih
      simpa [update_update, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4] using this

/-! ## Call sites: `bl stub; stub: …; b thunk` -/

/-- The external `b` at the end of a stub, to the thunk `S` (the relocation at its offset). -/
theorem a64R_externB {code : List Std.U8} {relocs : List Reloc} {s : A64St} {w : BitVec 32}
    {S : String} (hc : CodeAt code s.pc [w]) (hw : w &&& 0xFC000000#32 = 0x14000000#32)
    (hr : RelocAtA64 relocs s.pc S) :
    Star (a64LTSR code relocs) s [] { s with pc := externPc s.pc } :=
  a64_extern_b_run hc hw ⟨S, hr⟩

/-- A `CallImm` site (`MovRI x1, imm` + `CallFunc` to the `apply_mfa_packed` thunk): `bl stub`,
and the stub loads `x1` with `movz`/`movk` (`ws`, decoding to `insts`, the value
`movChainVal insts = some v`) and branches to the thunk. The ISA reaches the thunk with
`x30` = the instruction after the site, `x1 = v`, and SP, NZCV and memory unchanged. -/
theorem f0_a64_callImm_site {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {wbl wb : BitVec 32} {imm26 : BitVec 26} {stub : Nat} {ws : List (BitVec 32)}
    {insts : List Inst} {v : BitVec 64}
    (hs : CodeAt code s.pc [wbl]) (hdbl : decodeA64 wbl = some (.branch true imm26))
    (ht : brTarget s.pc imm26.toInt = some stub) (hl : NoRelocIn relocs s.pc 4)
    (hstub : CodeAt code stub (ws ++ [wb])) (hl2 : NoRelocIn relocs stub (4 * ws.length))
    (hdec : ws.map decodeA64 = insts.map some) (hrd : ∀ i ∈ insts, instRd i = some 1)
    (hv : movChainVal insts = some v)
    (hwb : wb &&& 0xFC000000#32 = 0x14000000#32)
    (hr : RelocAtA64 relocs (stub + 4 * ws.length) "beamrt_apply_mfa_packed_thunk") :
    ∃ t, Star (a64LTSR code relocs) s [] t ∧ t.pc = externPc (stub + 4 * ws.length) ∧
      t.x = Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 1 v ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv ∧ t.mem = s.mem := by
  have h1 := a64R_bl_run hl hs hdbl ht
  obtain ⟨hc1, hc2⟩ := codeAt_append hstub
  have h2 := movrunR_exec code relocs 1 (by decide) ws insts
    { s with pc := stub, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } v hl2 hc1
    hdec hrd (movChainVal_run hv _)
  set x1 := Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 1 v with hx1
  have h2' : Star (a64LTSR code relocs) _ [] { s with pc := stub + 4 * ws.length, x := x1 } :=
    star_eq h2 rfl
  have h3 := a64R_externB (s := { s with pc := stub + 4 * ws.length, x := x1 }) hc2 hwb hr
  exact ⟨_, star_trans0 h1 (star_trans0 h2' h3), rfl, rfl, rfl, rfl, rfl⟩

/-- One spill store of a call stub, `str src, [sp, #off * 8]`. -/
structure A64Spill where
  word : BitVec 32
  src : Reg
  off : BitVec 12

/-- `sp.word` decodes to `str sp.src, [sp, #sp.off * 8]`. -/
def A64Spill.Ok (sp : A64Spill) : Prop :=
  decodeA64 sp.word = some (.ldStImm false false sp.src 31 sp.off)

instance (sp : A64Spill) : Decidable sp.Ok := inferInstanceAs (Decidable (_ = _))

/-- Memory after the spills with registers `x` and stack pointer `sp` (a store writes no
register): `write64 (sp + off * 8) src` in order (`src = 31` stores zero). -/
def a64SpillMem (x : Nat → BitVec 64) (sp : BitVec 64) : Memory → List A64Spill → Memory
  | m, [] => m
  | m, q :: sps => a64SpillMem x sp
      (m.write64 (sp + q.off.setWidth 64 * 8) (if q.src = 31 then 0 else x q.src.toNat)) sps

theorem a64R_spills_run {code : List Std.U8} {relocs : List Reloc} :
    ∀ (sps : List A64Spill) (s : A64St), (∀ sp ∈ sps, sp.Ok) →
      NoRelocIn relocs s.pc (4 * sps.length) → CodeAt code s.pc (sps.map (·.word)) →
      Star (a64LTSR code relocs) s []
        { s with mem := a64SpillMem s.x s.sp s.mem sps, pc := s.pc + 4 * sps.length }
  | [], s, _, _, _ => by
    have e : ({ s with mem := a64SpillMem s.x s.sp s.mem [],
                       pc := s.pc + 4 * ([] : List A64Spill).length } : A64St) = s := by
      cases s; simp [a64SpillMem]
    rw [e]; exact Star.refl _
  | sp :: sps, s, hok, hn, hc => by
    have hd : sp.Ok := hok sp (by simp)
    have hn' : NoRelocIn relocs s.pc (4 + 4 * sps.length) := by
      have e : 4 * (sp :: sps).length = 4 + 4 * sps.length := by simp; omega
      rw [← e]; exact hn
    obtain ⟨hn1, hn2⟩ := noRelocIn_append hn'
    have h1 := a64R_one hn1 (a64_step (codeAt_head hc) hd
      (ExecA64.ldStImm (s := s) (load := false) (rt := sp.src) (rn := 31) (off := sp.off)))
    have h2 := a64R_spills_run sps
      ((s.transfer64 false sp.src (s.rsp 31 + sp.off.setWidth 64 * 8)).adv)
      (fun q hq => hok q (by simp [hq])) (by simpa [A64St.adv, A64St.transfer64] using hn2)
      (by simpa [A64St.adv, A64St.transfer64] using codeAt_tail hc)
    have h := star_trans0 h1 h2
    simp only [A64St.adv, A64St.transfer64, A64St.rsp, A64St.rz, Bool.false_eq_true,
      ite_false, ite_true] at h
    simpa [a64SpillMem, A64St.rz, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4] using h

/-- A `Yield` site (`Store`s of live values to their frame slots, then `MovRR x0, x28` +
`CallRt Yield`): `bl stub`; the stub stores each spill (`str src, [sp, #off * 8]`), moves
`x28` (ctx) to `x0` (`orr x0, xzr, x28`) and branches to the yield thunk. The ISA reaches the
thunk with `x30` = the instruction after the site, `x0` = ctx, the spills stored (`bl` does not
move SP, so a frame slot `k` is `off * 8 = k`), and SP and NZCV unchanged. -/
theorem f0_a64_yield_site {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {wbl wmov wb : BitVec 32} {imm26 : BitVec 26} {stub : Nat} {sps : List A64Spill}
    (hs : CodeAt code s.pc [wbl]) (hdbl : decodeA64 wbl = some (.branch true imm26))
    (ht : brTarget s.pc imm26.toInt = some stub) (hl : NoRelocIn relocs s.pc 4)
    (hok : ∀ sp ∈ sps, sp.Ok)
    (hstub : CodeAt code stub (sps.map (·.word) ++ [wmov, wb]))
    (hl2 : NoRelocIn relocs stub (4 * sps.length + 4))
    (hdmov : decodeA64 wmov = some (.logicReg 1 0 0 31 28 0))
    (hwb : wb &&& 0xFC000000#32 = 0x14000000#32)
    (hr : RelocAtA64 relocs (stub + 4 * sps.length + 4) "beamrt_yield_thunk") :
    ∃ t, Star (a64LTSR code relocs) s [] t ∧ t.pc = externPc (stub + 4 * sps.length + 4) ∧
      t.x = Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 0 (s.x 28) ∧
      t.mem = a64SpillMem (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) s.sp s.mem sps ∧
      t.sp = s.sp ∧ t.nzcv = s.nzcv := by
  have h1 := a64R_bl_run hl hs hdbl ht
  obtain ⟨hn1, hn2⟩ := noRelocIn_append hl2
  obtain ⟨hc1, hc2⟩ := codeAt_append hstub
  have hlen : (sps.map (·.word)).length = sps.length := by simp
  rw [hlen] at hc2
  set u : A64St := { s with pc := stub, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) }
    with hu
  have h2 := a64R_spills_run sps u hok hn1 hc1
  set v : A64St := { u with mem := a64SpillMem u.x u.sp u.mem sps, pc := u.pc + 4 * sps.length }
    with hv
  have h3 := a64R_one (s := v) (by simpa [hv, hu] using hn2) (a64_step (codeAt_head hc2) hdmov
    (ExecA64.logicReg (s := v) (opc := 1) (sh := 0) (rd := 0) (rn := 31) (rm := 28) (amt := 0)))
  have h4 := a64R_externB (s := { v with pc := v.pc + 4, x := Function.update v.x 0 (v.x 28) })
    (codeAt_tail hc2) hwb (by simpa [hv, hu, Nat.add_assoc] using hr)
  have hmid : (let y := logicOp 1 (v.rz 31) (shiftReg 0 (v.rz 28) 0)
      if (1 : BitVec 2) = 3 then ((v.wz 0 y).setF (logicFlags y)).adv else (v.wz 0 y).adv) =
      { v with pc := v.pc + 4, x := Function.update v.x 0 (v.x 28) } := by
    simp [A64St.wz, A64St.adv, A64St.rz, logicOp, shiftReg]
  rw [hmid] at h3
  refine ⟨_, star_trans0 h1 (star_trans0 h2 (star_trans0 h3 h4)),
    by simp [hv, hu, Nat.add_assoc], ?_, by simp [hv, hu], by simp [hv, hu], by simp [hv, hu]⟩
  simp [hv, hu, Function.update]

/-! ## Return: `b stub; stub: mov x0 …; ldr x30, [sp, #o]; add sp, sp, #n; ret` -/

/-- A return site (`MovRI x0 v` + `FrameExit n` + `Ret`, through a shared stub): `b stub`; the
stub loads `x0` (`movz`/`movk`, `movChainVal insts = some v`), restores `x30` from
`[sp + o * 8]`, pops the frame (`add sp, sp, #n`) and returns. The ISA ends at the restored
`x30` with `x0 = v`, SP + n, memory and NZCV unchanged. -/
theorem f0_a64_return_site {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {wb wld wadd wret : BitVec 32} {imm26 : BitVec 26} {stub : Nat} {ws : List (BitVec 32)}
    {insts : List Inst} {v : BitVec 64} {o n : BitVec 12}
    (hs : CodeAt code s.pc [wb]) (hdb : decodeA64 wb = some (.branch false imm26))
    (ht : brTarget s.pc imm26.toInt = some stub) (hl : NoRelocIn relocs s.pc 4)
    (hstub : CodeAt code stub (ws ++ [wld, wadd, wret]))
    (hl2 : NoRelocIn relocs stub (4 * ws.length + 12))
    (hdec : ws.map decodeA64 = insts.map some) (hrd : ∀ i ∈ insts, instRd i = some 0)
    (hv : movChainVal insts = some v)
    (hdld : decodeA64 wld = some (.ldStImm true false 30 31 o))
    (hdadd : decodeA64 wadd = some (.addSubImm false false false 31 31 n))
    (hdret : decodeA64 wret = some .ret) :
    ∃ t, Star (a64LTSR code relocs) s [] t ∧
      t.pc = (s.mem.read64 (s.sp + o.setWidth 64 * 8)).toNat ∧
      t.x = Function.update (Function.update s.x 0 v) 30 (s.mem.read64 (s.sp + o.setWidth 64 * 8)) ∧
      t.sp = s.sp + n.setWidth 64 ∧ t.mem = s.mem ∧ t.nzcv = s.nzcv := by
  have h1 := a64R_one hl (a64_step (codeAt_head hs) hdb (ExecA64.branch (s := s) ht))
  obtain ⟨hc1, hc2⟩ := codeAt_append hstub
  have hl2' : NoRelocIn relocs stub (4 * ws.length + (4 + (4 + 4))) := by simpa using hl2
  obtain ⟨hn1, hn2⟩ := noRelocIn_append hl2'
  obtain ⟨hn2, hn3⟩ := noRelocIn_append hn2
  obtain ⟨hn3, hn4⟩ := noRelocIn_append hn3
  have h2 := movrunR_exec code relocs 0 (by decide) ws insts { s with pc := stub } v hn1 hc1
    hdec hrd (movChainVal_run hv _)
  set u : A64St := { s with pc := stub + 4 * ws.length, x := Function.update s.x 0 v } with hu
  have hc2' : CodeAt code u.pc [wld, wadd, wret] := by simpa [hu] using hc2
  have h3 := a64R_one (s := u) (by simpa [hu] using hn2) (a64_step (codeAt_head hc2') hdld
    (ExecA64.ldStImm (s := u) (load := true) (rt := 30) (rn := 31) (off := o)))
  set a : BitVec 64 := s.mem.read64 (s.sp + o.setWidth 64 * 8) with ha
  have e3 : (u.transfer64 true 30 (u.rsp 31 + o.setWidth 64 * 8)).adv =
      { u with pc := u.pc + 4, x := Function.update u.x 30 a } := by
    simp [A64St.transfer64, A64St.wz, A64St.adv, A64St.rsp, hu, ha]
  rw [e3] at h3
  set u2 : A64St := { u with pc := u.pc + 4, x := Function.update u.x 30 a } with hu2
  have h4 := a64R_one (s := u2) (by simpa [hu2, hu, Nat.add_assoc] using hn3)
    (a64_step (codeAt_head (codeAt_tail hc2')) hdadd
      (ExecA64.addSubImm (s := u2) (sub := false) (flags := false) (lsl := false) (rd := 31)
        (rn := 31) (imm12 := n)))
  set u3 : A64St := { u2 with pc := u2.pc + 4, sp := s.sp + n.setWidth 64 } with hu3
  have e4 : (let b := n.setWidth 64 <<< (if false then 12 else 0)
      let a := u2.rsp 31
      let y := if false then a - b else a + b
      if false then ((u2.wz 31 y).setF (if false then subFlags a b else addFlags a b)).adv
      else (u2.wsp 31 y).adv) = u3 := by
    simp [A64St.wsp, A64St.adv, A64St.rsp, hu3, hu2, hu]
  rw [e4] at h4
  have h5 := a64R_one (s := u3) (by simpa [hu3, hu2, hu, Nat.add_assoc] using hn4)
    (a64_step (codeAt_head (codeAt_tail (codeAt_tail hc2'))) hdret (ExecA64.ret (s := u3)))
  refine ⟨_, star_trans0 h1 (star_trans0 h2 (star_trans0 h3 (star_trans0 h4 h5))),
    by simp [hu3, hu2, hu, ha], by simp [hu3, hu2, hu, ha], by simp [hu3, hu2, hu],
    by simp [hu3, hu2, hu], by simp [hu3, hu2, hu]⟩

/-! ## Reload after a yield: `ldr xr, [sp, #off * 8]` (`STEP_SITES`) -/

/-- The in-line reload of a spilled value after the yield call returns (`Load r [x31 + off]`):
`x r := [sp + off * 8]`. -/
theorem f0_a64_reload_site {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {w : BitVec 32} {r : Reg} {off : BitVec 12} (hr31 : r ≠ 31)
    (hc : CodeAt code s.pc [w]) (hd : decodeA64 w = some (.ldStImm true false r 31 off))
    (hl : NoRelocIn relocs s.pc 4) :
    Star (a64LTSR code relocs) s []
      { s with pc := s.pc + 4,
               x := Function.update s.x r.toNat (s.mem.read64 (s.sp + off.setWidth 64 * 8)) } := by
  have h := a64R_one hl (a64_step (codeAt_head hc) hd
    (ExecA64.ldStImm (s := s) (load := true) (rt := r) (rn := 31) (off := off)))
  unfold A64St.transfer64 A64St.wz at h
  simp only [↓reduceIte, hr31] at h
  simpa [A64St.adv, A64St.rsp] using h

/-! ## Fused pairs (`STEP_A64_PAIR`): `stp` / `ldp` and `cbz` -/

/-- An `stp` / `ldp` word (`a64_pairs`: `FrameEnter` / `FrameExit` with a 16-byte frame and no
CSRs, two adjacent `Store`s) with no relocation in it: one step to `pairExec`. -/
theorem f0_a64_pair_site {code : List Std.U8} {relocs : List Reloc} {s : A64St} {w : BitVec 32}
    {load : Bool} {mode : BitVec 2} {rt1 rt2 rn : Reg} {imm7 : BitVec 7}
    (hn : NoRelocIn relocs s.pc 4) (hc : CodeAt code s.pc [w])
    (hd : decodeA64 w = some (.pair load mode rt1 rt2 rn imm7)) (hm : mode ≠ 0)
    (hl : load = true → rt1 ≠ rt2) (hb : mode ≠ 2 → rn = 31) :
    Star (a64LTSR code relocs) s [] (s.pairExec load mode rt1 rt2 rn imm7) :=
  a64R_one hn (a64_step (codeAt_head hc) hd (ExecA64.pair hm hl hb))

/-- A `cbz Xt` word (`a64_pairs`: `CmpRI t 0` + `Jcc Eq`) with no relocation in it: to the
target when `Xt = 0`, to the next word otherwise; nothing else changes (no flags are set). -/
theorem f0_a64_cbz_site {code : List Std.U8} {relocs : List Reloc} {s : A64St} {w : BitVec 32}
    {rt : Reg} {imm19 : BitVec 19} {t : Nat}
    (hn : NoRelocIn relocs s.pc 4) (hc : CodeAt code s.pc [w])
    (hd : decodeA64 w = some (.cbz false rt imm19)) (ht : brTarget s.pc imm19.toInt = some t) :
    (s.rz rt = 0 → Star (a64LTSR code relocs) s [] { s with pc := t }) ∧
    (s.rz rt ≠ 0 → Star (a64LTSR code relocs) s [] { s with pc := s.pc + 4 }) := by
  constructor
  · intro h0
    exact a64R_one hn (a64_step (codeAt_head hc) hd
      (ExecA64.cbzTaken (by simp [cbTaken, h0]) ht))
  · intro h0
    exact a64R_one hn (a64_step (codeAt_head hc) hd
      (ExecA64.cbzNot (by simp only [cbTaken]; simpa using h0)))

end BeamcProofs.Sim.F0SiteWitness
