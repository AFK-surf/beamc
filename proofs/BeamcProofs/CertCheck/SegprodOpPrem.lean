import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.SegprodClobbers
import BeamcProofs.RouteB.E2.Framed

/-!
# The producer's part of `OpPrem` (E2-SEGSOUND-PREMISES (3), P4)

`SegprodDispatch.OpPrem` collects what the dispatch of one op takes besides the producer's own
call: the machine step (`hop` / `st`), facts of the machine environment (`logic`, `syms`), of the
op encoding (`setcc`, `idx`), and of the frame ops (`frameSp`, `enter`, `exit`). The frame ops'
register and arithmetic facts are the producer's, not the machine's: `produce` accepts only
x86-64 (`ERR_TARGET`), so its register roles are `X86_REGS` (`p.ri.sp` is `rsp`, `p.ri.ctx` is
`r15`); a `FrameEnter` / `FrameExit` it accepts is the function's own frame (`ERR_FRAME`,
`one_op_frameEnter_paired` / `one_op_frameExit_paired`), which passes `frame_fits` when nonzero
and is nonzero when CSRs are saved (`produce_frame_ok`); and the saved CSRs are among rbx / rbp /
r12 (`saved_csrs_mem`). `opPremP_of_call` gives these (`OpPremP`) for every call of an accepted
`produce`; `OpPrem.of_parts` assembles `OpPrem` from them and the machine's part (`OpPremM`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodOpPrem

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.CertCheck.SegprodTrace (Call Rest)
open BeamcProofs.CertCheck.SegprodDispatch (OpPrem)
open BeamcProofs.Sim.MachEv (Arch)

variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **`produce` accepts only x86-64** (`ERR_TARGET`). -/
theorem produce_target {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target}
    {nb : Usize} {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb sigs atoms = ok (.Ok out, arF)) :
    target = .LinuxX86_64 := by
  unfold mach_verify.segprod.produce at h
  obtain ⟨b, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h; simp at h
  · cases target
    · rfl
    all_goals
      exfalso
      apply hb
      simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        Target.Insts.CoreCmpPartialEqTarget, Target.Insts.CoreCmpPartialEqTarget.eq,
        read_discriminant, BeamcCore.Opt.Target.read_discriminant] at hb0
      first
        | exact hb0.symm
        | (subst hb0; rfl)
        | simp_all

/-- **The saved CSRs** (`saved_csrs`): each is rbx, rbp or r12 (`X86_CSR`), and none is saved
when the mask is zero. -/
theorem saved_csrs_mem {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) :
    (∀ r ∈ sv.val, SegprodClobbers.CsrX86 r) ∧ (mf.saved_csr_mask = 0#u8 → sv.val = []) := by
  unfold mach_verify.segprod.saved_csrs mach_verify.segprod.saved_csrs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => mach_verify.segprod.saved_csrs_loop.body mf y.1 y.2)
    (fun y => (∀ r ∈ y.1.val, SegprodClobbers.CsrX86 r) ∧
      (mf.saved_csr_mask = 0#u8 → y.1.val = []))
    (fun v => (∀ r ∈ v.val, SegprodClobbers.CsrX86 r) ∧ (mf.saved_csr_mask = 0#u8 → v.val = []))
    ?_ ?_ (alloc.vec.Vec.new U32, 0#usize) sv
    ⟨by simp [alloc.vec.Vec.new], fun _ => by simp [alloc.vec.Vec.new]⟩ h
  · rintro ⟨out, k⟩ ⟨out', k'⟩ ⟨h1, h2⟩ hb
    unfold mach_verify.segprod.saved_csrs_loop.body at hb
    try dsimp only at hb
    try dsimp only at h1
    try dsimp only at h2
    try dsimp only
    obtain ⟨s, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    by_cases hk : k < Slice.len s
    · rw [if_pos hk] at hb
      obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, hi2, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨out1, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      try dsimp only
      have ei2 : mf.saved_csr_mask &&& i1 = i2 := by
        first | exact Result.ok_injective hi2 | (simp only [lift] at hi2; exact Result.ok_injective hi2)
      by_cases hz : (i2 != 0#u8) = true
      · rw [if_pos hz] at ho
        obtain ⟨i3, hi3, ho⟩ := (bind_eq_ok _ _ _).mp ho
        obtain ⟨i4, hi4, ho⟩ := (bind_eq_ok _ _ _).mp ho
        have e4 : UScalar.cast .U32 i3 = i4 := by
          first | exact Result.ok_injective hi4 | (simp only [lift] at hi4; exact Result.ok_injective hi4)
        have hv := vec_push_ok ho
        refine ⟨fun r hr => ?_, fun hm => ?_⟩
        · rw [hv] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact h1 r hr
          · have hr' : r = i4 := List.mem_singleton.mp hr
            subst hr'
            have hval : (UScalar.cast .U32 i3).val = i3.val := by
              first | simp | scalar_tac
            unfold SegprodClobbers.CsrX86
            rw [← e4, hval]
            exact SegprodClobbers.x86csr_mem hi3
        · exfalso
          have h0 : i2.val = 0 := by
            rw [← ei2, hm]
            simp [UScalar.val_and]
          have : i2 = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
          simp [this] at hz
      · rw [if_neg hz] at ho
        cases Result.ok_injective ho
        exact ⟨h1, h2⟩
    · rw [if_neg hk] at hb
      cases Result.ok_injective hb
  · rintro ⟨out, k⟩ v ⟨h1, h2⟩ hb
    unfold mach_verify.segprod.saved_csrs_loop.body at hb
    try dsimp only at hb
    try dsimp only at h1
    try dsimp only at h2
    obtain ⟨s, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    by_cases hk : k < Slice.len s
    · rw [if_pos hk] at hb
      obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨out1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hk] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact ⟨h1, h2⟩

private theorem urem8 {x z : U64} (h : x % 8#u64 = ok z) : z.val = x.val % 8 := by
  have e : x % 8#u64 = ok ⟨BitVec.umod x.bv (8#u64).bv⟩ := by
    show UScalar.rem x 8#u64 = _
    unfold UScalar.rem
    rfl
  rw [e] at h
  have h' := (Result.ok_injective h).symm
  subst h'
  have um : ∀ (a b : BitVec 64), (a.umod b).toNat = a.toNat % b.toNat := fun a b => by
    show (a % b).toNat = _
    exact BitVec.toNat_umod ..
  show (BitVec.umod x.bv _).toNat = x.bv.toNat % 8
  rw [um]
  rfl

/-- **The producer's part of `OpPrem`** at op `op` with producer state `p`: the frame ops'
SP register, frame arithmetic and `ctx` register (`OpPrem.frameSp` and the non-machine conjuncts
of `OpPrem.enter` / `OpPrem.exit`). -/
structure OpPremP (mf : BeamcCore.Mach.mach.PhysMachFunction) (p : mach_verify.segprod.Prod)
    (op : beamc_core.mach.MachOp) : Prop where
  frameSp : ∀ frame, (op = .FrameEnter frame ∨ op = .FrameExit frame) →
    p.ri.sp.val = Arch.x86.spReg
  enter : ∀ frame, op = .FrameEnter frame → ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
    8 * sv.val.length ≤ frame.val ∧ frame.val % 8 = 0 ∧
      (∀ r ∈ sv.val, r.val < 65536) ∧ p.ri.ctx.val ≠ Arch.x86.spReg
  exit : ∀ frame, op = .FrameExit frame → ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
    8 * sv.val.length ≤ frame.val ∧ p.ri.ctx.val ∉ sv.val.map (·.val) ∧
      p.ri.ctx.val ≠ Arch.x86.spReg

/-- **The machine's part of `OpPrem`** (the consumer's, from the simulation's step and the
machine environment): `OpPrem` without `OpPremP`. -/
structure OpPremM (mf : BeamcCore.Mach.mach.PhysMachFunction) (op : beamc_core.mach.MachOp)
    (E : BeamcProofs.SsaSym.W.WEnv) (ops : List beamc_core.mach.MachOp)
    (m m' : BeamcProofs.Sim.MState) : Prop where
  hop : ops[m.pc]? = some op
  st : BeamcProofs.Sim.MachStep ops m m'
  logic : m.env.logicFlags = true
  syms : BeamcProofs.CertCheck.SegprodSound.EnvSyms E m
  setcc : ∀ cond dst, op = .SetCC cond dst → cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord
  idx : ∀ dst base index size, op = .LoadIdx dst base index size →
    size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8
  enter : ∀ frame, op = .FrameEnter frame → ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
    BeamcProofs.Sim.MachEv.FrameEnterPost Arch.x86 (sv.val.map (·.val)) frame.val m m'
  exit : ∀ frame, op = .FrameExit frame → ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
    BeamcProofs.Sim.MachEv.FrameExitPost Arch.x86 (sv.val.map (·.val)) frame.val m m'

/-- **`OpPrem` from its two parts.** -/
theorem OpPrem.of_parts {p : mach_verify.segprod.Prod} {op : beamc_core.mach.MachOp}
    {E : BeamcProofs.SsaSym.W.WEnv} {ops : List beamc_core.mach.MachOp}
    {m m' : BeamcProofs.Sim.MState} (P : OpPremP mf p op) (M : OpPremM mf op E ops m m') :
    OpPrem mf p op E ops m m' :=
  { hop := M.hop, st := M.st, logic := M.logic, syms := M.syms, setcc := M.setcc, idx := M.idx,
    frameSp := P.frameSp
    enter := fun frame hf sv hs =>
      have h := P.enter frame hf sv hs
      ⟨M.enter frame hf sv hs, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    exit := fun frame hf sv hs =>
      have h := P.exit frame hf sv hs
      ⟨M.exit frame hf sv hs, h.1, h.2.1, h.2.2⟩ }

/-- **The producer's registers** (`produce` with its `p0`, `produce_link`): `rsp` and `r15`. -/
theorem ri_of_produce {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target}
    {nb : Usize} {out : mach_verify.segprod.SegOut} {p0 : mach_verify.segprod.Prod}
    (h : mach_verify.segprod.produce ar mf target nb sigs atoms = ok (.Ok out, arF))
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
      mach_verify.segprod.regs_of ri = ok p0.ri) :
    p0.ri.sp.val = Arch.x86.spReg ∧ p0.ri.ctx.val = Arch.x86.ctxReg := by
  have ht := produce_target h
  subst ht
  obtain ⟨ri, h1, h2⟩ := hri
  have hx : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok beamc_core.mach.X86_REGS := rfl
  rw [hx] at h1
  have e : ri = beamc_core.mach.X86_REGS := (Result.ok_injective h1).symm
  subst e
  obtain ⟨-, hs, hc⟩ := SegprodGcSite.ri_x86 h2
  exact ⟨hs, hc⟩

/-- **E2-SEGSOUND-PREMISES (3), the producer's part**: at every call `c` of an accepted
`produce` (its producer state `c.pB` with `p0`'s registers, `PB`), `OpPremP` holds. -/
theorem opPremP_of_call {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {target : BeamcCore.Opt.Target}
    {nb : Usize} {out : mach_verify.segprod.SegOut} {p0 : mach_verify.segprod.Prod}
    (h : mach_verify.segprod.produce ar mf target nb sigs atoms = ok (.Ok out, arF))
    (hri : ∃ ri, BeamcCore.CertCheck.mach.reg_info target = ok ri ∧
      mach_verify.segprod.regs_of ri = ok p0.ri)
    (c : Call mf sigs atoms) {o : mach_verify.segprod.Op} (hr : c.r = .Ok o)
    (hrest : Rest p0 c.pB) :
    OpPremP mf c.pB c.op := by
  obtain ⟨hsp0, hctx0⟩ := ri_of_produce h hri
  have hsp : c.pB.ri.sp.val = Arch.x86.spReg := by rw [hrest.ri]; exact hsp0
  have hctx : c.pB.ri.ctx.val = Arch.x86.ctxReg := by rw [hrest.ri]; exact hctx0
  have hctxsp : c.pB.ri.ctx.val ≠ Arch.x86.spReg := by
    rw [hctx]; simp [Arch.x86]
  obtain ⟨hmask, hfits⟩ := BeamcProofs.RouteB.E2.produce_frame_ok h
  have e := c.eq
  rw [hr] at e
  refine ⟨fun _ _ => hsp, fun frame hf sv hs => ?_, fun frame hf sv hs => ?_⟩
  · rw [hf] at e
    obtain ⟨hfr, hnz, -, -⟩ := BeamcProofs.RouteB.E2.one_op_frameEnter_paired e
    subst hfr
    obtain ⟨v, hv, h8, -, hmod⟩ := BeamcProofs.RouteB.E2.frame_fits_true (hfits hnz)
    rw [hs] at hv
    cases Result.ok_injective hv
    have hmod' : mf.frame_size.val % 8 = 0 := by
      have h0 := urem8 hmod
      have hc : (UScalar.cast .U64 mf.frame_size).val = mf.frame_size.val := by
        first | simp | (simp [UScalar.cast_val_eq]; omega) | scalar_tac
      rw [hc] at h0
      simp at h0
      omega
    refine ⟨h8, hmod', fun r hr => ?_, hctxsp⟩
    rcases (saved_csrs_mem hs).1 r hr with h3 | h3 | h3 <;> omega
  · rw [hf] at e
    obtain ⟨hfr, -, -, -, -⟩ := BeamcProofs.RouteB.E2.one_op_frameExit_paired e
    subst hfr
    have hcsr := (saved_csrs_mem hs)
    refine ⟨?_, ?_, hctxsp⟩
    · by_cases hnz : mf.frame_size = 0#u32
      · have hm : mf.saved_csr_mask = 0#u8 := by
          by_contra hm; exact hmask hm hnz
        rw [hcsr.2 hm]; simp
      · obtain ⟨v, hv, h8, -, -⟩ := BeamcProofs.RouteB.E2.frame_fits_true (hfits hnz)
        rw [hs] at hv
        cases Result.ok_injective hv
        exact h8
    · intro hin
      obtain ⟨r, hr, hrv⟩ := List.mem_map.mp hin
      have h15 : r.val = 15 := by
        rw [hrv, hctx]; first | rfl | simp [Arch.x86]
      rcases hcsr.1 r hr with h3 | h3 | h3 <;> omega

end BeamcProofs.CertCheck.SegprodOpPrem
