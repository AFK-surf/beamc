import BeamcProofs.CertCheck.SegprodDispatch
import BeamcProofs.CertCheck.SegprodGcSite
import BeamcProofs.CertCheck.SegprodGcInline
import BeamcProofs.RouteB.E2.Framed
import BeamcProofs.CertCheck.CsrHomesAt

/-!
# E2-SEGSOUND-PREMISES (3): `OpPrem` on x86-64 from the accepted run (P3)

`SegprodDispatch.OpPrem` collects the side conditions V2's per-op lemmas take. Most of them are not
facts about the machine run but about the x86-64 register table, the producer's own checks
(`produce`, `one_op`) or the certificate's register classes (`op_class_ok`, check 66). This file
discharges those, so that `OpPrem` keeps only what the simulation itself supplies:

* **`frameSp`, `ctx ≠ SP`** (`x86_sp_ctx`): `produce` on `LinuxX86_64` reads `reg_info` =
  `X86_REGS`, so `p.ri.sp = 4 = Arch.x86.spReg`, `p.ri.ctx = 15 = Arch.x86.ctxReg`.
* **the saved CSRs** (`saved_csrs_x86`): `saved_csrs mf ⊆ X86_CSR = [3, 5, 12]`, so each is
  `< 65536` and none is `ctx`; they are the program's saved registers in order (`saved_csrs_list`,
  `saved_csrs_prog`: `Prog.saved`).
* **the frame words** (`one_op_frameEnter_guard`, `one_op_frameExit_guard`, `frame_nums`): `one_op` accepts `FrameEnter frame` /
  `FrameExit frame` only for `frame = mf.frame_size` (`ERR_FRAME`; `FrameEnter` also `≠ 0`), and
  `produce` checked `frame_fits` for a nonzero frame and a frame for any saved CSR
  (`RouteB/E2/Framed.produce_frame_ok`): `8·|saved| ≤ frame`, `frame % 8 = 0`.
* **`idx`** (`loadIdx_size`): the machine step itself (`MachStep.loadIdx`) requires
  `LoadIdxSize size`.
* **`setcc`** (`one_op_setCC_cond`): `one_op` refuses a `SetCC` on `MulOvf`, `Unord` or `Ord`
  (`setcc_cond_ok`, `ERR_OP`; the cut route's own check, not check 66, which only the strict route
  runs).
* **`logic`** (`logic_step`): `MachStep` keeps `env` (`MachStep.env_eq`), so `env.logicFlags`
  read at the segment's start holds at every step.

`opPrem_x86` assembles `OpPrem` from these and what stays the simulation's: `hop`, `st` (of a
local op only: a frame op has no `MachStep`), the start's `logicFlags`, `EnvSyms` and the `MachEv` frame step (`FrameEnterPost` / `FrameExitPost`);
`hregs` (the call's register roles are `reg_info`'s) is the consumer's, from `Inv` (`PB`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.SegprodOpPrem

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodSound
open BeamcProofs.CertCheck.SegprodDispatch
open BeamcProofs.Ssa (bind_eq_ok loop_ind)
open BeamcProofs.Sim.MachEv (Arch)

/-! ## The register table -/

/-- **`frameSp` and `ctx ≠ SP`**: on x86-64 the producer's SP and `ctx` are `Arch.x86`'s. -/
theorem x86_sp_ctx {ri : beamc_core.mach.RegInfo} {r : mach_verify.segprod.Regs}
    (h : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok ri)
    (hr : mach_verify.segprod.regs_of ri = ok r) :
    r.sp.val = Arch.x86.spReg ∧ r.ctx.val = Arch.x86.ctxReg := by
  simp only [BeamcCore.CertCheck.mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at h
  subst h
  exact (SegprodGcSite.ri_x86 hr).2

/-! ## The saved CSRs -/

/-- **`saved_csrs` names only x86-64's CSRs** (`X86_CSR = [3, 5, 12]`), and none with an empty mask. -/
theorem saved_csrs_spec {mf : BeamcCore.Mach.mach.PhysMachFunction} {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) :
    (∀ r ∈ sv.val, r.val ∈ Arch.x86.csrs) ∧ (mf.saved_csr_mask = 0#u8 → sv.val = []) := by
  unfold mach_verify.segprod.saved_csrs mach_verify.segprod.saved_csrs_loop at h
  have hlen : (Slice.len (Array.to_slice mach.X86_CSR)).val = 3 := by
    simp [Slice.len, Array.to_slice, SegprodGcInline.x86_csr_val]
  refine loop_ind (fun x : alloc.vec.Vec U32 × Usize => mach_verify.segprod.saved_csrs_loop.body mf x.1 x.2)
    (fun x => 3 - x.2.val)
    (fun x => (∀ r ∈ x.1.val, r.val ∈ Arch.x86.csrs) ∧ (mf.saved_csr_mask = 0#u8 → x.1.val = []))
    (fun y => (∀ r ∈ y.val, r.val ∈ Arch.x86.csrs) ∧ (mf.saved_csr_mask = 0#u8 → y.val = []))
    ?_ _ _ ⟨by intro r hr; simp at hr, fun _ => by simp⟩ h
  rintro ⟨out, k⟩ hI
  refine ⟨fun y hy => ?_, fun x' hx => ?_⟩
  · dsimp only at hy
    unfold mach_verify.segprod.saved_csrs_loop.body at hy
    simp only [lift, bind_ok] at hy
    split at hy
    · obtain ⟨i1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨o1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨k1, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      simp at hy
    · have := Result.ok_injective hy
      simp only [ControlFlow.done.injEq] at this
      subst this
      exact hI
  · dsimp only at hx
    unfold mach_verify.segprod.saved_csrs_loop.body at hx
    simp only [lift, bind_ok] at hx
    split at hx
    · rename_i hk
      obtain ⟨i1, -, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o1, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have e := Result.ok_injective hx
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have hkv : k1.val = k.val + 1 := BeamcProofs.Ssa.add1_ok k k1 hk1
      have hk3 : k.val < 3 := by rw [← hlen]; simpa using hk
      refine ⟨?_, by simp only; omega⟩
      split at ho
      · rename_i hne
        obtain ⟨i3, hi3, ho⟩ := (bind_eq_ok _ _ _).mp ho
        have hov := BeamcProofs.Ssa.push_ok _ _ _ ho
        refine ⟨fun r hr => ?_, fun hm => ?_⟩
        · rw [hov] at hr
          rcases List.mem_append.mp hr with hm | hm
          · exact hI.1 r hm
          · simp only [List.mem_singleton] at hm
            subst hm
            obtain ⟨_hlt, hzv⟩ := SegprodGcInline.aidx_ok _ _ _ hi3
            rw [cast32_val, hzv]
            have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
            rcases this with h0 | h0 | h0 <;> simp [h0, SegprodGcInline.x86_csr_val, Arch.x86]
        · exfalso
          rw [hm] at hne
          simp at hne
      · have := Result.ok_injective ho; subst this; exact hI
    · simp at hx

theorem saved_csrs_x86 {mf : BeamcCore.Mach.mach.PhysMachFunction} {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) : ∀ r ∈ sv.val, r.val ∈ Arch.x86.csrs :=
  (saved_csrs_spec h).1

/-- Each saved CSR is a register byte, and none is `ctx`. -/
theorem saved_csrs_small {mf : BeamcCore.Mach.mach.PhysMachFunction} {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) :
    (∀ r ∈ sv.val, r.val < 65536) ∧ Arch.x86.ctxReg ∉ sv.val.map (·.val) := by
  have hm := saved_csrs_x86 h
  refine ⟨fun r hr => ?_, fun hc => ?_⟩
  · have := hm r hr
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · obtain ⟨r, hr, he⟩ := List.mem_map.mp hc
    have := hm r hr
    simp only [Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at this he
    omega

/-- One more callee-saved register: it is listed when its mask bit is set. -/
theorem savedCsrs_step (mask k : Nat) (hk : k < 3) :
    BeamcProofs.Sim.MachEv.savedCsrs (Arch.x86.csrs.take (k + 1)) mask =
      BeamcProofs.Sim.MachEv.savedCsrs (Arch.x86.csrs.take k) mask ++
        (if mask / 2 ^ k % 2 = 1 then [Arch.x86.csrs.getD k 0] else []) := by
  have h2 : mask / 2 ^ 2 = mask / 2 / 2 := by omega
  have h1 : mask / 2 ^ 1 = mask / 2 := by simp
  have h0 : mask / 2 ^ 0 = mask := by simp
  interval_cases k
  · rw [h0]
    simp only [Arch.x86, List.take, BeamcProofs.Sim.MachEv.savedCsrs]
    split <;> rfl
  · rw [h1]
    simp only [Arch.x86, List.take, BeamcProofs.Sim.MachEv.savedCsrs]
    split <;> split <;> rfl
  · rw [h2]
    simp only [Arch.x86, List.take, BeamcProofs.Sim.MachEv.savedCsrs]
    split <;> split <;> split <;> rfl

/-- **`segprod::saved_csrs` is the mask's register list**, in order (x86-64). -/
theorem saved_csrs_list {mf : BeamcCore.Mach.mach.PhysMachFunction} {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) :
    sv.val.map (·.val) =
      BeamcProofs.Sim.MachEv.savedCsrs Arch.x86.csrs mf.saved_csr_mask.val := by
  have hlen : (Slice.len (Array.to_slice mach.X86_CSR)).val = 3 := by
    simp [Slice.len, Array.to_slice, SegprodGcInline.x86_csr_val]
  unfold mach_verify.segprod.saved_csrs mach_verify.segprod.saved_csrs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun (y : alloc.vec.Vec U32 × Usize) => mach_verify.segprod.saved_csrs_loop.body mf y.1 y.2)
    (fun y => y.2.val ≤ 3 ∧ y.1.val.map (·.val) =
      BeamcProofs.Sim.MachEv.savedCsrs (Arch.x86.csrs.take y.2.val) mf.saved_csr_mask.val)
    (fun o => o.val.map (·.val) =
      BeamcProofs.Sim.MachEv.savedCsrs Arch.x86.csrs mf.saved_csr_mask.val) ?_ ?_ _ _
    ⟨by simp, by simp [alloc.vec.Vec.new, BeamcProofs.Sim.MachEv.savedCsrs]⟩ h
  · rintro ⟨o, k⟩ y' ⟨hk3, inv⟩ step
    unfold mach_verify.segprod.saved_csrs_loop.body at step
    simp only [lift, bind_ok] at step
    dsimp only at hk3 inv
    split at step
    · rename_i hlt
      have hk : k.val < 3 := by rw [← hlen]; simpa using hlt
      obtain ⟨i1, h1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      simp only [ControlFlow.cont.injEq] at e
      subst e
      have hkv : k1.val = k.val + 1 := BeamcProofs.Ssa.add1_ok k k1 hk1
      rw [BeamcProofs.ushl_u_ok _ _ (by show k.val < 8; omega)] at h1
      have hi1 := Result.ok_injective h1
      subst hi1
      have hb := CsrHomesAt.mask_bit mf.saved_csr_mask.bv k.val hk
      have hcond : ((mf.saved_csr_mask &&& (⟨(1#u8).bv <<< k.val⟩ : U8)) != 0#u8) = true ↔
          mf.saved_csr_mask.val / 2 ^ k.val % 2 = 1 := by
        rw [bne_iff_ne, ← show mf.saved_csr_mask.bv.toNat = mf.saved_csr_mask.val from rfl, ← hb]
        exact not_congr
          ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      refine ⟨by show k1.val ≤ 3; omega, ?_⟩
      show o1.val.map (·.val) = BeamcProofs.Sim.MachEv.savedCsrs (Arch.x86.csrs.take k1.val) _
      rw [hkv, savedCsrs_step _ _ hk, ← inv]
      split at ho
      · rename_i hc
        obtain ⟨i3, hi3, ho⟩ := (bind_eq_ok _ _ _).mp ho
        have hov := BeamcProofs.Ssa.push_ok _ _ _ ho
        obtain ⟨_hlt, hzv⟩ := SegprodGcInline.aidx_ok _ _ _ hi3
        rw [hov, if_pos (hcond.mp hc), List.map_append]
        congr 1
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rw [cast32_val, hzv]
        have : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases this with h0 | h0 | h0 <;> simp [h0, SegprodGcInline.x86_csr_val, Arch.x86]
      · rename_i hc
        cases Result.ok_injective ho
        rw [if_neg (fun h => hc (hcond.mpr h)), List.append_nil]
    · cases Result.ok_injective step
  · rintro ⟨o, k⟩ y' ⟨hk3, inv⟩ step
    unfold mach_verify.segprod.saved_csrs_loop.body at step
    simp only [lift, bind_ok] at step
    dsimp only at hk3 inv
    split at step
    · obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have hk : ¬ k.val < 3 := by rw [← hlen]; simpa using hge
      have hk' : k.val = 3 := by omega
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      show o.val.map (·.val) = _
      rw [inv, hk']
      rfl

/-- **The producer's saved registers are the program's** (`Prog.saved`), for a program whose mask
of `f` is the certified function's. -/
theorem saved_csrs_prog {mf : BeamcCore.Mach.mach.PhysMachFunction} {sv : alloc.vec.Vec U32}
    (h : mach_verify.segprod.saved_csrs mf = ok sv) {P : BeamcProofs.Sim.MachEv.Prog} {f : Nat}
    (hmask : P.savedCsrMask f = mf.saved_csr_mask.val) :
    P.saved Arch.x86 f = sv.val.map (·.val) := by
  rw [saved_csrs_list h]
  show BeamcProofs.Sim.MachEv.savedCsrs _ (P.savedCsrMask f) = _
  rw [hmask]

/-! ## The frame words -/

/-- `one_op` accepts `FrameEnter frame` only for the function's own nonzero frame. -/
theorem one_op_frameEnter_guard {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    frame = mf.frame_size ∧ frame ≠ 0#u32 := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i h1
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i h2
  refine ⟨UScalar.eq_of_val_eq (by simpa using h1), fun e => ?_⟩
  subst e; simp at h2

/-- `one_op` accepts `FrameExit frame` only for the function's own frame. -/
theorem one_op_frameExit_guard {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {frame : U32} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit frame) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    frame = mf.frame_size := by
  unfold mach_verify.segprod.one_op at h
  dsimp only at h
  split at h
  · have e := Result.ok_injective h; simp at e
  rename_i h1
  exact UScalar.eq_of_val_eq (by simpa using h1)

/-- The frame facts of an accepted `produce`: with `frame = mf.frame_size`, the saved CSRs' slots
fit in the frame, and a nonzero frame is a whole number of words. -/
theorem frame_nums {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Usize}
    {cuts : Slice (U32 × U32)}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (hp : mach_verify.segprod.produce ar mf target nblocks cuts sigs atoms = ok (.Ok out, ar'))
    {sv : alloc.vec.Vec U32} (hsv : mach_verify.segprod.saved_csrs mf = ok sv) :
    8 * sv.val.length ≤ mf.frame_size.val ∧ mf.frame_size.val % 8 = 0 := by
  obtain ⟨hmask, hfit⟩ := BeamcProofs.RouteB.E2.produce_frame_ok hp
  by_cases hf : mf.frame_size = 0#u32
  · have hm : mf.saved_csr_mask = 0#u8 := by
      by_contra hne; exact absurd hf (hmask hne)
    have hnil : sv.val = [] := (saved_csrs_spec hsv).2 hm
    rw [hnil, hf]; simp
  · obtain ⟨v, hv, h8, -, hmod⟩ := BeamcProofs.RouteB.E2.frame_fits_true (hfit hf)
    obtain rfl : v = sv := Result.ok_injective (hv.symm.trans hsv)
    refine ⟨h8, ?_⟩
    have := hmod
    have sp := UScalar.rem_spec (UScalar.cast .U64 mf.frame_size) (y := 8#u64) (by decide)
    rw [this] at sp
    have hzv := (Aeneas.Std.WP.spec_ok _).mp sp
    simp at hzv
    have hc : (UScalar.cast .U64 mf.frame_size).val = mf.frame_size.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    omega

/-! ## `LoadIdx`, `SetCC`, `logicFlags` -/

/-- **`idx`**: the machine's `LoadIdx` step reads 1, 2, 4 or 8 bytes. -/
theorem loadIdx_size {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    {dst base index size : U8} (hop : ops[m.pc]? = some (.LoadIdx dst base index size))
    (st : BeamcProofs.Sim.MachStep ops m m') :
    size.val = 1 ∨ size.val = 2 ∨ size.val = 4 ∨ size.val = 8 := by
  cases st <;> simp_all [BeamcProofs.Sim.LoadIdxSize]

/-- **`setcc`**: `one_op` produces a `SetCC` step only for a compare condition: not the multiply
overflow, not a `FloatCmp` parity condition (`setcc_cond_ok`, `ERR_OP`). -/
theorem one_op_setCC_cond {p p' : mach_verify.segprod.Prod}
    {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : XA}
    {cond : beamc_core.mach.Cond} {dst : U8} {pos start : Usize} {sp sp' : I64}
    {onPath onPath' : alloc.vec.Vec U32}
    {first prev first' prev' : U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.SetCC cond dst) pos sp start onPath first
      prev sub = ok (.Ok (.Step kind ws), p', ar', sp', onPath', first', prev', sub')) :
    cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord := by
  unfold mach_verify.segprod.one_op at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hbt
    subst hbt
    cases cond <;> simp [mach_verify.segprod.setcc_cond_ok] at hb ⊢
  · simp at h

/-- **`logic`** along the steps: `MachStep` keeps the environment. -/
theorem logic_step {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (st : BeamcProofs.Sim.MachStep ops m m') (h : m.env.logicFlags = true) :
    m'.env.logicFlags = true := by
  rw [BeamcProofs.Sim.MachStep.env_eq st]; exact h

/-! ## `OpPrem` -/

/-- **`OpPrem` on x86-64**: with the producer's register roles from `reg_info .LinuxX86_64`, an
accepted `produce` and the call's own `one_op` on `op` (a `Step`), `OpPrem` needs only the
simulation's facts: the op and its machine step, the environment's `logicFlags` and symbols, and
the `MachEv` frame step. -/
theorem opPrem_x86 {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} {ar0 arF : BeamcCore.Opt.ssa_sym.sym.Arena} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (hp : mach_verify.segprod.produce ar0 mf .LinuxX86_64 nb cuts sigs atoms = ok (.Ok out, arF))
    {ri : beamc_core.mach.RegInfo} (hri : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok ri)
    (c : SegprodTrace.Call mf sigs atoms) (hregs : mach_verify.segprod.regs_of ri = ok c.pB.ri)
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hr : c.r = .Ok (.Step kind ws))
    {E : BeamcProofs.SsaSym.W.WEnv} {ops : List beamc_core.mach.MachOp} {m m' : BeamcProofs.Sim.MState}
    (hop : ops[m.pc]? = some c.op)
    (st : (∀ f, c.op ≠ .FrameEnter f) → (∀ f, c.op ≠ .FrameExit f) → BeamcProofs.Sim.MachStep ops m m')
    (logic : m.env.logicFlags = true) (syms : EnvSyms E m)
    (enterPost : ∀ frame, c.op = .FrameEnter frame → ∀ sv,
      mach_verify.segprod.saved_csrs mf = ok sv →
      BeamcProofs.Sim.MachEv.FrameEnterPost Arch.x86 (sv.val.map (·.val)) frame.val m m')
    (exitPost : ∀ frame, c.op = .FrameExit frame → ∀ sv,
      mach_verify.segprod.saved_csrs mf = ok sv →
      BeamcProofs.Sim.MachEv.FrameExitPost Arch.x86 (sv.val.map (·.val)) frame.val m m') :
    OpPrem mf c.pB c.op E ops m m' := by
  obtain ⟨hsp, hctx⟩ := x86_sp_ctx hri hregs
  have eq := c.eq
  rw [hr] at eq
  have hcs : c.pB.ri.ctx.val ≠ Arch.x86.spReg := by rw [hctx]; decide
  refine ⟨hop, st, logic, syms, fun cond dst he => ?_, fun dst base index size he => ?_,
    fun _ _ => hsp, fun frame he sv hsv => ?_, fun frame he sv hsv => ?_⟩
  · rw [he] at eq
    exact one_op_setCC_cond eq
  · have st' := st (fun _ => by rw [he]; nofun) (fun _ => by rw [he]; nofun)
    rw [he] at hop; exact loadIdx_size hop st'
  · rw [he] at eq
    obtain ⟨hfe, -⟩ := one_op_frameEnter_guard eq
    obtain ⟨h8, hm⟩ := frame_nums hp hsv
    rw [← hfe] at h8 hm
    exact ⟨enterPost frame he sv hsv, h8, hm, (saved_csrs_small hsv).1, hcs⟩
  · rw [he] at eq
    have hfe := one_op_frameExit_guard eq
    obtain ⟨h8, -⟩ := frame_nums hp hsv
    rw [← hfe] at h8
    exact ⟨exitPost frame he sv hsv, h8, by rw [hctx]; exact (saved_csrs_small hsv).2, hcs⟩

end BeamcProofs.CertCheck.SegprodOpPrem
