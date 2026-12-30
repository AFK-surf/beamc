/-
**(b) AArch64 `CallRt Yield` as `MachEvStep.rtCall`** (Front B, for K2's B4 first hop).

The production Yield site (`MovRR x0, x28` + `CallRt Yield`, `a64_setup` setup site) is `bl stub`
with the stub `mov x0, x28; b beamrt_yield_thunk`, the `b` relocated to the thunk. On the pre-link
machine (`a64LTSR`, B0a) the ISA reaches `externPc` of that word (`a64R_yield_site`; the site's
`bl` and the stub's `mov` carry no relocation). The thunk's return is `RT-COLLECT-CONTRACT` on
AArch64 (`RtCollectA64.lean`): (I) `A64RtThunk` (back at `x30`, SP as at entry, `rtKept` kept,
memory only where `RtWritable` allows), (II) `RtCollectSem` for the yield row. From both, the two
Mach edges: the `MovRR` as `localOp`, then `CallRt Yield` as `rtCall` with `RowSat` proved
(`a64_collect_rowSat`), and the states related again at the op after the site.
-/
import BeamcProofs.Sim.MachToIsa.RtCollectA64
import BeamcProofs.Sim.MachToIsa.X86YieldMachEv
import BeamcProofs.Sim.MachToIsa.F0SiteWitnessA64

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv

variable {W : Type}

/-- The Yield site on the pre-link machine: `bl stub` (no relocation), the stub's `mov x0, x28`
(no relocation) and its `b`, a relocation to `beamrt_yield_thunk`: the ISA reaches `externPc` of
the `b` with `x30` = the instruction after the site and `x0` = `x28`. -/
theorem a64R_yield_site {code : List Std.U8} {relocs : List Reloc} {s : A64St}
    {w w2 : BitVec 32} {imm : BitVec 26} {stub : Nat}
    (hn : NoRelocIn relocs s.pc 4) (hc : CodeAt code s.pc [w])
    (hd : decodeA64 w = some (.branch true imm)) (ht : brTarget s.pc imm.toInt = some stub)
    (hn2 : NoRelocIn relocs stub 4) (hstub : CodeAt code stub [0xAA1C03E0#32, w2])
    (hw2 : w2 &&& 0xFC000000#32 = 0x14000000#32)
    (hr : RelocAtA64 relocs (stub + 4) "beamrt_yield_thunk") :
    Star (a64LTSR code relocs) s []
      { s with pc := externPc (stub + 4),
               x := Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 0
                 (s.x 28) } := by
  have h1 := a64R_bl_run hn hc hd ht
  set u1 : A64St :=
    { s with pc := stub, x := Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4)) } with hu1
  have hc1 : CodeAt code u1.pc [0xAA1C03E0#32] := codeAt_head1 hstub
  have h2 := star_one (a64LTSR_step_of (relocs := relocs) (not_a64ExternAt_of_noReloc hn2) hn2
    (a64_step (codeAt_head hc1) F0SiteWitnessA64.decode_movX0X28 (ExecA64.logicReg (s := u1))))
  have e2 : (let y := logicOp 1 (u1.rz 31) (shiftReg 0 (u1.rz 28) 0)
      if (1 : BitVec 2) = 3 then ((u1.wz 0 y).setF (logicFlags y)).adv else (u1.wz 0 y).adv) =
      { u1 with pc := stub + 4, x := Function.update u1.x 0 (s.x 28) } := by
    simp [A64St.wz, A64St.adv, A64St.rz, logicOp, shiftReg, hu1, Function.update]
  rw [e2] at h2
  have h3 := a64_extern_b_run (relocs := relocs)
    (s := { u1 with pc := stub + 4, x := Function.update u1.x 0 (s.x 28) })
    (codeAt_tail hstub) hw2 ⟨_, hr⟩
  refine star_eq (star_trans0 h1 (star_trans0 h2 h3)) ?_
  simp only [hu1]
  congr 1

/-- **`MovRR x0, x28` + `CallRt Yield` refine `localOp` + `rtCall`** (AArch64). From the site and
stub words, the ISA reaches the yield thunk (`externPc` of the stub's `b`) and the `MovRR` edge
exists; for any return of the thunk satisfying `RT-COLLECT-CONTRACT` ((I) from the thunk entry
`t`, (II) for the state `{ ms1 with m := a64GrowM ms1.m t', proc := proc' }`), the ISA is at the
instruction after the site and the `rtCall` edge exists, the states related. -/
theorem a64_yield_machEv {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {code : List Std.U8} {relocs : List Reloc} (ms : State W) (s : A64St)
    {ops : List mach.MachOp} {sym} {w w2 : BitVec 32} {imm : BitVec 26} {stub : Nat}
    (hrun : ms.outcome = .running) (hfn : prog.funcs[ms.func]? = some ops)
    (hi : ops[ms.m.pc]? = some (.MovRR 0#u8 28#u8))
    (hcall : ops[ms.m.pc + 1]? = some (.CallRt .Yield sym))
    (hr : RegsRel ms.m s)
    (hn : NoRelocIn relocs s.pc 4) (hc : CodeAt code s.pc [w])
    (hd : decodeA64 w = some (.branch true imm)) (ht : brTarget s.pc imm.toInt = some stub)
    (hn2 : NoRelocIn relocs stub 4) (hstub : CodeAt code stub [0xAA1C03E0#32, w2])
    (hw2 : w2 &&& 0xFC000000#32 = 0x14000000#32)
    (hrel : RelocAtA64 relocs (stub + 4) "beamrt_yield_thunk")
    (hpc : s.pc + 4 < 2 ^ 64)
    (henv : ms.m.env = prog.consts ms.func) (hsep : Separated Arch.a64 abi ms)
    (hlo : ms.stackLo.toNat ≤ (ms.m.regs 31).toNat)
    (htop : (ms.m.regs 31).toNat ≤ ms.stackTop.toNat)
    (halign : (ms.m.regs 31).toNat % 16 = 0) (hctx : ms.m.regs 28 = ms.proc.ctxAddr)
    (hentered : ms.entered = true ∨ prog.frameSize ms.func = 0)
    (hmap : (prog.stackRoots ms.func (ms.m.pc + 2)).isSome ∧
      ∀ fr ∈ ms.frames, (prog.stackRoots fr.func fr.retOp).isSome)
    (hroots : ∀ p : BitVec 64, MachEv.Loc.slot p ∈ machRoots Arch.a64 abi prog
        { ms with m := (ms.m.set 0 (ms.m.regs 28)).adv } (ms.m.pc + 1 + 1) 0 →
      (ms.stackLo.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ ms.stackTop.toNat ∧ p.toNat % 8 = 0) ∨
      ∃ g, RootField g ∧ CtxReal abi g ∧ p = ctxAt abi ms g)
    (hdisj : ∀ f g, CtxReal abi f → CtxReal abi g → f ≠ g →
      (ctxAt abi ms f).toNat + 8 ≤ (ctxAt abi ms g).toNat ∨
        (ctxAt abi ms g).toNat + 8 ≤ (ctxAt abi ms f).toNat) :
    let ms1 : State W := { ms with m := (ms.m.set 0 (ms.m.regs 28)).adv }
    let row := osBodyRow true true [] (fun _ => 0) .yield
    let tbl := abiTable (W := W) Arch.a64 thunkOf unpack exportOf
    MachEvStep Arch.a64 abi prog tbl runtime ms [] ms1 ∧
    ∃ t, Star (a64LTSR code relocs) s [] t ∧ t.pc = externPc (stub + 4) ∧
      ∀ t' (proc' : Proc W) tr,
        A64RtThunk (rtKept Arch.a64 abi prog row ms1) (RtWritable Arch.a64 abi prog row ms1) t t' →
        RtCollectSem Arch.a64 abi prog runtime tbl.signals row ms1 tr
          { ms1 with m := a64GrowM ms1.m t', proc := proc' } →
        t'.pc = s.pc + 4 ∧
        MachEvStep Arch.a64 abi prog tbl runtime ms1 tr
          { ms1 with m := a64GrowM ms1.m t', proc := proc' } ∧
        RegsRel (a64GrowM ms1.m t') t' := by
  intro ms1 row tbl
  have hgpr0 : IsGpr 0#u8 := by unfold IsGpr; decide
  have hgpr28 : IsGpr 28#u8 := by unfold IsGpr; decide
  refine ⟨MachEvStep.localOp hrun hfn (MachStep.movRR hi hgpr0 hgpr28) (.of_mem rfl), ?_⟩
  have hts := a64R_yield_site hn hc hd ht hn2 hstub hw2 hrel
  refine ⟨_, hts, rfl, fun t' proc' tr c sem => ?_⟩
  have m1regs : ∀ r, ms1.m.regs r = Function.update ms.m.regs 0 (ms.m.regs 28) r := fun _ => rfl
  have m1sp : ms1.m.regs 31 = ms.m.regs 31 := by rw [m1regs]; rfl
  have m1mem : ms1.m.mem = ms.m.mem := rfl
  have hkept : ∀ r ∈ rtKept Arch.a64 abi prog row ms1, A64Reg r ∧ r ≠ 0 := by
    intro r hr'
    simp only [rtKept, Arch.a64, List.mem_cons, List.mem_filter] at hr'
    rcases hr' with rfl | ⟨hr', -⟩
    · unfold A64Reg; decide
    · simp at hr'; unfold A64Reg; omega
  have hrel1 : RegsRel (a64GrowM ms1.m t') t' := by
    refine ⟨fun r hr' => ?_, fun a b h => by simp [a64GrowM] at h, by simp [a64GrowM], rfl,
      fun ov h => by simp [a64GrowM] at h, fun src h => by simp [a64GrowM] at h,
      by simp [a64GrowM], hr.flagless⟩
    have : r ≠ 31 := by rcases hr' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    simp [a64GrowM, this]
  refine ⟨?_, ?_, hrel1⟩
  · rw [c.ret]
    show (Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 0 (s.x 28) 30).toNat
      = s.pc + 4
    rw [Function.update_of_ne (by decide), Function.update_self, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hpc
  · refine MachEvStep.rtCall (c := .rt .Yield) hrun ?_ ?_ ?_
    · show (match prog.opAt ms.func (ms.m.pc + 1) with
        | some (.CallRt sym _) => some (Callee.rt sym)
        | some (.GrowStack _) => some .grow
        | some (.CallFunc g _) => (thunkOf g.val).map .thunk
        | _ => none) = _
      simp [Prog.opAt, hfn, hcall]
    · simp only [CallSiteOk, Arch.a64]
      refine ⟨by rw [m1sp]; exact hlo, by rw [m1sp]; exact htop, by rw [m1sp]; exact halign, ?_,
        hentered, fun _ => hmap⟩
      rw [m1regs]; simp [Function.update, hctx]
      rfl
    · have hrow : tbl.row (.rt .Yield) = row := rfl
      rw [hrow]
      refine a64_collect_rowSat row rfl rfl rfl ms1 t' proc' tr hrun henv hsep
        (by rw [m1sp]; exact hlo) (by rw [m1sp]; exact htop) hroots hdisj ?_ ?_ ?_ sem
      · rw [c.sp, m1sp]; exact hr.sp
      · intro r hr'
        obtain ⟨hreg, h0⟩ := hkept r hr'
        rw [c.keep r hr']
        show Function.update (Function.update s.x 30 (BitVec.ofNat 64 (s.pc + 4))) 0 (s.x 28) r =
          ms1.m.regs r
        have h30 : r ≠ 30 := by
          intro h; subst h
          simp only [rtKept, Arch.a64, List.mem_cons, List.mem_filter] at hr'
          rcases hr' with h | ⟨h, -⟩
          · exact absurd h (by decide)
          · simp at h
        rw [Function.update_of_ne h0, Function.update_of_ne h30, m1regs, Function.update_of_ne h0,
          hr.regs r hreg]
      · intro a ha
        exact c.mem a (by rw [m1mem, ← hr.mem] at ha; exact ha)

end BeamcProofs.Sim
