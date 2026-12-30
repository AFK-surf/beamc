/-
**(b) x86-64 `CallRt Yield` as `MachEvStep.rtCall`** (Front B, for K2's B4 first hop).

The production Yield site (`MovRR rdi, r15` + `CallRt Yield`, `x64_setup` `Setup::Yield`) is
`call stub` with the stub `mov rdi, r15; jmp beamrt_yield_thunk`, the `jmp` field relocated to the
thunk (`f0_x86_yield_site`, B0b, on `x86LTSR`). The ISA reaches `externPc` of that field; the
yield thunk's return is `RT-COLLECT-CONTRACT` (`RtCollect.lean`): (I) `X86RtThunk` with `rtKept`
and `RtWritable`, (II) `RtCollectSem` for the yield row. From both, the two Mach edges: the
`MovRR` as `localOp`, then `CallRt Yield` as `rtCall` with `RowSat` proved
(`x86_collect_rowSat`), and the states related again at the op after the site.
-/
import BeamcProofs.Sim.MachToIsa.RtCollect
import BeamcProofs.Sim.MachToIsa.F0SiteWitness

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The yield row of the table. -/
theorem abiTable_yield_row {arch : Arch} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    (abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .Yield) =
      osBodyRow true true [] (fun _ => 0) .yield := rfl

/-- **`MovRR rdi, r15` + `CallRt Yield` refine `localOp` + `rtCall`** (x86-64). From the site and
stub bytes, the ISA reaches the yield thunk (`externPc` of the stub's `jmp` field) and the
`MovRR` edge exists; for any return of the thunk satisfying `RT-COLLECT-CONTRACT` ((I) from the
thunk entry `t`, (II) for the state `{ ms1 with m := x86GrowM ms1.m t', proc := proc' }`), the
ISA is at the instruction after the site and the `rtCall` edge exists, the states related. -/
theorem x86_yield_machEv {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {code : List Std.U8} {relocs : List Reloc} (ms : State W) (s : X86St)
    {ops : List mach.MachOp} {sym} {d d2 : BitVec 32} {stub : Nat}
    (hrun : ms.outcome = .running) (hfn : prog.funcs[ms.func]? = some ops)
    (hi : ops[ms.m.pc]? = some (.MovRR 7#u8 15#u8))
    (hcall : ops[ms.m.pc + 1]? = some (.CallRt .Yield sym))
    (hr : RegsRelX86 ms.m s)
    (hs : X86BytesAt code s.pc (call32Bytes d)) (ht : x86Target s.pc 5 d = some stub)
    (hl : NoRelocIn relocs s.pc 5) (hl2 : NoRelocIn relocs stub 3)
    (hstub : X86BytesAt code stub (F0SiteWitness.movRdiR15Bytes ++ jmp32Bytes d2))
    (hrel : RelocAtX86 relocs (stub + 3 + 1) "beamrt_yield_thunk")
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
    MachEvStep Arch.x86 abi prog tbl runtime ms [] ms1 ∧
    ∃ t, Star (x86LTSR code relocs dataAddr) s [] t ∧ t.pc = externPc (stub + 3 + 1) ∧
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
  have hgpr7 : IsGpr 7#u8 := by unfold IsGpr; decide
  have hgpr15 : IsGpr 15#u8 := by unfold IsGpr; decide
  refine ⟨MachEvStep.localOp hrun hfn (MachStep.movRR hi hgpr7 hgpr15) (.of_mem rfl), ?_⟩
  -- The production stub with no spill stores (`sps := []`).
  obtain ⟨t, hts, tpc, tr_, tmem, -⟩ :=
    F0SiteWitness.f0_x86_yield_site (sps := []) hs ht (by simp) hl hl2 hstub hrel
  replace tmem : t.mem = s.mem.write64 (s.r 4 - 8) (BitVec.ofNat 64 (s.pc + 5)) := tmem
  refine ⟨t, hts, tpc, fun t' proc' tr c sem => ?_⟩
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
    · simp only [CallSiteOk, Arch.x86]
      refine ⟨by rw [m1sp]; exact hlo, by rw [m1sp]; exact htop, by rw [m1sp]; exact halign, ?_,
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
          simp only [Arch.x86, m1sp]
          by_contra hk
          apply ha
          refine write64_byte_outside _ _ _ _ (fun k hk8 hka => hk ?_)
          have e := slot_toNat (s.r 4) k hk8 (by rw [h4]; exact hsp8)
          rw [hka, e, h4]
          show ms.stackLo.toNat ≤ _ ∧ _
          omega
        · exact c.mem a hta

end BeamcProofs.Sim
