/-
# The Bridge: the extracted `check_func_cert` accepting implies the mirror accepts

`Sim/F0/CertCheck.lean` mirrors `crates/beamc-core/src/mach_verify/cert.rs` one function at a time
and proves the mirror sound (`checkFunc_sound`, `checkFunc_wf`). This file relates the Aeneas
extraction of `cert.rs` (`BeamcCore.MachVerify`, the `mach-verify` slice) to those mirrors.

**Direction.** Every lemma reads the extracted function's result back: `f args = ok r → r = mirror`
(or `r = true → mirror = true` for a check). The certified gate accepts a function only when
`check_func_cert` returns `ok (Ok ())`, so only the accepting runs matter; a run that fails
(`Result.fail`, an overflow or index panic in the extracted semantics) proves nothing and needs
nothing.

**Representation** (`absFx`, `ArchRel`). The extracted `Fx` holds machine integers and the real
`PhysMachFunction`; the mirror's `Fx` holds naturals and lists:
* `ArchC` ↔ `Arch`: register numbers, `ra = NO_REG` ↔ `raReg = none`, `ra_push`, `lr`, the
  argument and callee-saved register lists (`ArchRel`);
* `VLoc` ↔ `MachRel.VLoc`: `Reg r ↦ .at (.reg r)`, `Slot o ↦ .at (.slot o)`, `Imm w ↦ .imm w`;
* `Src` ↔ `F0.Src` (`srcAbs`);
* a StackMap root ↦ a frame location only when it is a physical register or a stack slot with a
  non-negative number (`rootRaw`): exactly the roots `root_has` can find.

**Split** (V2, 12-12): P2 writes the representation, the leaf functions, the shared loops, the
entry, `check_row` / `check_block` / `check_func_cert` and the `Fits` derivation; L1 writes the
row checks (`silent_row` … `tail_direct_row`) on branch `feat/l1-cert-bridge-rows`, against the
statements here.
-/
import BeamcProofs.Sim.F0.CertCheck
import BeamcCore.MachVerify.Funs
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.ScalarEval

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.CertBridge

open beamc_core BeamcProofs.Spec
open BeamcCore.Opt
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open MachEv MachRel
open BeamcCore.MachVerify
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok add1_ok)
open Result

/-- The extraction's names. -/
abbrev RFx := BeamcCore.MachVerify.mach_verify.cert.Fx
abbrev RArch := BeamcCore.MachVerify.mach_verify.cert.ArchC
abbrev RVLoc := BeamcCore.MachVerify.mach_verify.cert.VLoc
abbrev RLoc := BeamcCore.MachVerify.mach_verify.cert.LocEntry
abbrev RRow := BeamcCore.MachVerify.mach_verify.cert.RowCert
abbrev RSrc := BeamcCore.MachVerify.mach_verify.cert.Src


/-! ## Representation -/

/-- `VLoc` (`Slot` is a `u32` offset). -/
def vlocAbs : RVLoc → VLoc
  | .Reg r => .at (.reg r.val)
  | .Slot o => .at (.slot o.val)
  | .Imm w => .imm w.bv

/-- `LocEntry`. -/
def locAbs (e : RLoc) : LocE := ⟨e.id, vlocAbs e.loc⟩

/-- `RowCert`. -/
def rowAbs (r : RRow) : RowC :=
  ⟨r.op_at.val, r.ret_op_at.val, r.loc.val.map locAbs, r.loc_across.val.map locAbs, r.rank.val⟩

/-- `Src`. -/
def srcAbs : RSrc → Src
  | .Reg r => .reg r.val
  | .Slot o => .slot o.bv
  | .Ctxw o => .ctxw o.bv
  | .Xw o => .xw o.bv
  | .Imm w => .imm w.bv
  | .None => .none

/-- A StackMap root as a frame location: a physical register or a stack slot, numbered from 0
(`root_has` finds only these). -/
def rootRaw (r : abi.StackMapRoot) : Option FLoc :=
  if 0 ≤ r.reg_or_slot.val then
    match r.loc_kind with
    | .PhysReg => some (.reg r.reg_or_slot.val.toNat)
    | .StackSlot => some (.slot r.reg_or_slot.val.toNat)
    | .SavedCsrMask => none
  else none

/-- A StackMap root as the frame location the GC reads (`csrs`: the target's CSRs): a
`PhysReg` root holds the CSR's index in `csrs` (`mach.rs` `csr_index`; beamrt reads
`csr_locs[idx]`), so it stands for register `csrs[idx]`; a stack slot is its offset. -/
def rootAbs (csrs : List Nat) (r : abi.StackMapRoot) : Option FLoc :=
  match rootRaw r with
  | some (.reg i) => csrs[i]?.map FLoc.reg
  | o => o

theorem rootAbs_slot_iff (csrs : List Nat) (r : abi.StackMapRoot) (o : Nat) :
    rootAbs csrs r = some (.slot o) ↔ rootRaw r = some (.slot o) := by
  unfold rootAbs
  split <;> rename_i h <;> simp_all

theorem mem_rootAbs_slot (csrs : List Nat) (rs : List abi.StackMapRoot) (o : Nat) :
    FLoc.slot o ∈ rs.filterMap (rootAbs csrs) ↔ FLoc.slot o ∈ rs.filterMap rootRaw := by
  simp only [List.mem_filterMap, rootAbs_slot_iff]

/-- With distinct CSRs, register `csrs[i]` is a root exactly when a `PhysReg` root holds `i`. -/
theorem mem_rootAbs_reg {csrs : List Nat} (hn : csrs.Nodup) (rs : List abi.StackMapRoot)
    {i r : Nat} (hi : csrs[i]? = some r) :
    FLoc.reg r ∈ rs.filterMap (rootAbs csrs) ↔ FLoc.reg i ∈ rs.filterMap rootRaw := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩
    refine ⟨a, ha, ?_⟩
    unfold rootAbs at e
    split at e
    · rename_i j hj
      rw [hj]
      obtain ⟨r', hr', e'⟩ := Option.map_eq_some_iff.mp e
      cases e'
      have hjl : j < csrs.length := (List.getElem?_eq_some_iff.mp hr').1
      have hil : i < csrs.length := (List.getElem?_eq_some_iff.mp hi).1
      have : j = i := (List.Nodup.getElem_inj_iff hn).mp (by
        rw [(List.getElem?_eq_some_iff.mp hr').2, (List.getElem?_eq_some_iff.mp hi).2])
      rw [this]
    · rename_i hnot
      rw [e] at hnot
      exact absurd rfl (hnot r)
  · rintro ⟨a, ha, e⟩
    refine ⟨a, ha, ?_⟩
    unfold rootAbs
    rw [e]
    simp [hi]

/-- `ArchC` against the Lean `Arch`. -/
structure ArchRel (a : RArch) (arch : Arch) : Prop where
  sp : a.sp.val = arch.spReg
  ret : a.ret.val = arch.retReg
  ctx : a.ctx.val = arch.ctxReg
  heap : a.heap.val = arch.heapReg
  ra : (a.ra.val = 255 ∧ arch.raReg = none) ∨ (a.ra.val ≠ 255 ∧ arch.raReg = some a.ra.val)
  raPush : a.ra_push.val = arch.raPush
  lr : a.lr = arch.lr.isSome
  cArgs : a.c_args.val.map (·.val) = arch.cArgs
  csrs : a.csrs.val.map (·.val) = arch.csrs
  /-- The stack and context registers differ (both real architectures). -/
  spCtx : arch.spReg ≠ arch.ctxReg
  /-- The CSRs are distinct (a `PhysReg` root's index names one register). -/
  csrsNodup : arch.csrs.Nodup

/-- The mirror's `Fx` of the extraction's, with the Lean `Arch` the `ArchC` stands for. -/
def absFx (x : RFx) (arch : Arch) : Fx where
  arch := arch
  f := x.f
  ops := x.mf.ops.val
  frame := x.frame.val
  save := x.save.val
  labels := x.label_at.val.map (·.val)
  blockRow := x.block_row.val.map (·.val)
  rows := x.cert.rows.val.map rowAbs
  safepoints := x.mf.safepoints.val.map (fun s => s.roots.val.filterMap (rootAbs arch.csrs))
  csrMask := x.mf.saved_csr_mask.val

section absFx_simp
/- `labels`, `rows`, `safepoints` stay out of the simp set: `simp` would rewrite them under
`getElem?` before index lemmas about `absFx` apply. -/
variable {x : RFx} {arch : Arch}
@[simp] theorem absFx_arch : (absFx x arch).arch = arch := rfl
@[simp] theorem absFx_f : (absFx x arch).f = x.f := rfl
@[simp] theorem absFx_ops : (absFx x arch).ops = x.mf.ops.val := rfl
@[simp] theorem absFx_frame : (absFx x arch).frame = x.frame.val := rfl
@[simp] theorem absFx_save : (absFx x arch).save = x.save.val := rfl
theorem absFx_labels : (absFx x arch).labels = x.label_at.val.map (·.val) := rfl
@[simp] theorem absFx_blockRow : (absFx x arch).blockRow = x.block_row.val.map (·.val) := rfl
theorem absFx_rows : (absFx x arch).rows = x.cert.rows.val.map rowAbs := rfl
theorem absFx_safepoints :
    (absFx x arch).safepoints =
      x.mf.safepoints.val.map (fun s => s.roots.val.filterMap (rootAbs arch.csrs)) :=
  rfl
end absFx_simp

/-! ## Clones and indexing -/

theorem list_clone_id {α} {c : α → Result α} (hc : ∀ a, c a = ok a) (xs : List α) :
    List.clone c xs = ok ⟨xs, rfl⟩ := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, bind_tc_eq]
    rw [ih, bind_ok, hc a, bind_ok]; rfl

theorem vec_clone_id {α} {inst : core.clone.Clone α} (hc : ∀ a, inst.clone a = ok a)
    (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone Slice.clone
  simp only [bind_tc_eq]
  rw [list_clone_id hc, bind_ok, bind_ok]
  congr 1
  cases v
  simp [Slice.val_from]

theorem cloneRow (r : RRow) : mach_verify.cert.RowCert.Insts.CoreCloneClone.clone r = ok r := by
  have hl : ∀ a, mach_verify.cert.LocEntry.Insts.CoreCloneClone.clone a = ok a := fun _ => rfl
  unfold mach_verify.cert.RowCert.Insts.CoreCloneClone.clone
  simp only [bind_tc_eq, lift, bind_ok,
    vec_clone_id (inst := mach_verify.cert.LocEntry.Insts.CoreCloneClone) hl]
  try rfl

private theorem cloneAlu (op : mach.AluOp) : mach.AluOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
private theorem cloneShift (op : mach.ShiftOp) : mach.ShiftOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
private theorem cloneCond (op : mach.Cond) : mach.Cond.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
private theorem cloneSymbol (op : mach.RtSym) : mach.RtSym.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
private theorem cloneReference (op : mach.SymRef) : mach.SymRef.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
private theorem cloneFloatBin (op : mach.FloatBin) : mach.FloatBin.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

theorem cloneOp (op : mach.MachOp) : mach.MachOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> simp [mach.MachOp.Insts.CoreCloneClone.clone, cloneAlu, cloneShift, cloneCond,
    cloneSymbol, cloneReference, cloneFloatBin, bind_ok, lift]

theorem vidx_some {α} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'h) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e, List.getElem?_eq_getElem h]

theorem lift_ok {α} {a b : α} (h : lift a = ok b) : b = a := (Result.ok_injective h).symm

theorem valType_eq_ok {a b : ssa.ValType} {r : Bool}
    (h : BeamcCore.MachVerify.ssa.ValType.Insts.CoreCmpPartialEqValType.eq a b = ok r) :
    (r = true ↔ a = b) := by
  unfold BeamcCore.MachVerify.ssa.ValType.Insts.CoreCmpPartialEqValType.eq at h
  have h' := (Result.ok_injective h).symm
  subst h'
  cases a <;> cases b <;> simp [read_discriminant, ssa.ValType.read_discriminant]

theorem usub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  exact ⟨e.1, by have := e.2.1; omega⟩

theorem uadd_val {ty} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val ∧ x.val + y.val < 2 ^ ty.numBits := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  exact ⟨e.2.1, e.1⟩

theorem u64_max_val : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

theorem none_val : (mach_verify.cert.NONE).val = NONE := by
  simp [mach_verify.cert.NONE, NONE, core.num.U32.MAX, U32.rMax]

theorem urem_val {ty} {x y z : UScalar ty} (h : x % y = ok z) : z.val = x.val % y.val := by
  have e : x % y = UScalar.rem x y := rfl
  rw [e] at h
  unfold UScalar.rem at h
  by_cases hy : y.val = 0
  · simp [hy] at h
  · have hy' : (y.val != 0) = true := by simpa using hy
    rw [if_pos hy'] at h
    have h' := (Result.ok_injective h).symm
    subst h'
    have um : ∀ {n} (a b : BitVec n), (a.umod b).toNat = a.toNat % b.toNat := fun a b => by
      show (a % b).toNat = _
      exact BitVec.toNat_umod ..
    exact um _ _

theorem aligned_ok {a b : U32} {r : Bool} (h : mach_verify.cert.aligned a b = ok r) :
    r = (a.val % b.val == 0) := by
  unfold mach_verify.cert.aligned at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hv := urem_val hi
  have h' := (Result.ok_injective h).symm
  subst h'
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq, UScalar.eq_equiv]
  rw [hv]
  rfl

theorem urem8 {x z : U64} (h : x % 8#u64 = ok z) : z.val = x.val % 8 := by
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

theorem udiv_val {ty} {x y z : UScalar ty} (hy : y.val ≠ 0) (h : x / y = ok z) :
    z.val = x.val / y.val := by
  obtain ⟨z', hz', hv⟩ := UScalar.div_spec x hy
  rw [hz'] at h
  rw [← Result.ok_injective h, hv]

/-! ## Leaf functions (P2; statements for L1, proofs follow) -/

variable {x : RFx} {arch : Arch}

theorem slot_in_frame_ok {frame save o : U64} {b : Bool}
    (h : mach_verify.cert.slot_in_frame frame save o = .ok b) :
    b = slotInB frame.val save.val o.val := by
  unfold mach_verify.cert.slot_in_frame at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = 2 ^ 31 := by
    rw [BeamcProofs.ushl_lit _ 31 _ (by decide) (by decide)] at hi
    rw [← Result.ok_injective hi]; rfl
  unfold slotInB
  split at h
  · rename_i hf
    have hf' : frame.val < 2 ^ 31 := by rw [← hiv]; exact (UScalar.lt_equiv _ _).mp hf
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi1v := (usub_val hi1).2
    rw [u64_max_val] at hi1v
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hs, hi2v⟩ := usub_val hi2
    split at h
    · rename_i ho
      have ho' := (UScalar.le_equiv _ _).mp ho
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      have h3 := (uadd_val hi3).1
      obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
      have h4 := (uadd_val hi4).1
      have h' := (Result.ok_injective h).symm
      subst h'
      have e8 : (8#u64 : U64).val = 8 := rfl
      rw [e8] at h3 hi1v
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, UScalar.le_equiv]
      omega
    · rename_i ho
      have ho' : ¬ o.val ≤ i2.val := fun e => ho ((UScalar.le_equiv _ _).mpr e)
      have h' := (Result.ok_injective h).symm
      subst h'
      have e8 : (8#u64 : U64).val = 8 := rfl
      rw [e8] at hi1v
      symm
      simp only [decide_eq_false_iff_not]
      omega
  · rename_i hf
    have hf' : ¬ frame.val < 2 ^ 31 := fun e => hf ((UScalar.lt_equiv _ _).mpr (by rw [hiv]; exact e))
    have h' := (Result.ok_injective h).symm
    subst h'
    symm
    simp only [decide_eq_false_iff_not]
    omega

theorem slot_in_ok {o : U64} {b : Bool} (h : mach_verify.cert.Fx.slot_in x o = .ok b) :
    b = slotInB x.frame.val x.save.val o.val := by
  unfold mach_verify.cert.Fx.slot_in at h
  exact slot_in_frame_ok h

theorem x_off_ok {o : U64} {b : Bool} (h : mach_verify.cert.Fx.x_off x o = .ok b) :
    b = xOffB o.val := by
  unfold mach_verify.cert.Fx.x_off at h
  obtain ⟨base, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  have hbv : base.val = 104 := by
    rw [lift_ok hb, IScalar.hcast_val_eq]
    simp [BeamcCore.MachVerify.abi.CTX_OFF_X_REGS]
  unfold xOffB
  split at h
  · rename_i hge
    have hge' : 104 ≤ o.val := by rw [← hbv]; exact (UScalar.le_equiv _ _).mp hge
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv := (usub_val hi).2
    rw [hbv] at hiv
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi1v := urem8 hi1
    have e8 : (8#u64 : U64).val = 8 := rfl
    split at h
    · rename_i hz
      have hz' : i1.val = 0 := by have := (UScalar.eq_equiv _ _).mp hz; simpa using this
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := udiv_val (by decide) hi2
      rw [e8] at hi2v
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi3v : i3.val = 16 := by
        rw [lift_ok hi3, UScalar.cast_val_eq]
        simp [BeamcCore.MachVerify.abi.CTX_X_REG_COUNT]
      have h' := (Result.ok_injective h).symm; subst h'
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, UScalar.lt_equiv]
      omega
    · rename_i hz
      have hz' : i1.val ≠ 0 := fun q => hz ((UScalar.eq_equiv _ _).mpr (by simpa using q))
      have h' := (Result.ok_injective h).symm; subst h'
      symm; simp only [decide_eq_false_iff_not]; omega
  · rename_i hge
    have hge' : ¬ 104 ≤ o.val := fun q => hge ((UScalar.le_equiv _ _).mpr (by rw [hbv]; exact q))
    have h' := (Result.ok_injective h).symm; subst h'
    symm; simp only [decide_eq_false_iff_not]; omega

theorem ctxXExtraCount_val {c : Usize} (h : BeamcCore.MachVerify.abi.CTX_X_EXTRA_COUNT = ok c) :
    c.val = 240 := by
  have spec : BeamcCore.MachVerify.abi.CTX_X_EXTRA_COUNT ⦃ v => v.val = 240 ⦄ := by
    simp only [BeamcCore.MachVerify.abi.CTX_X_EXTRA_COUNT, BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS,
      BeamcCore.MachVerify.abi.CTX_X_REG_COUNT]
    step*
  obtain ⟨v, run, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp spec
  rw [run] at h
  cases Result.ok_injective h
  exact value

theorem ctxOffXExtra : BeamcCore.MachVerify.abi.CTX_OFF_X_EXTRA = ok 232#i32 := by
  have spec : BeamcCore.MachVerify.abi.CTX_OFF_X_EXTRA ⦃ offset => offset.val = 232 ⦄ := by
    simp only [BeamcCore.MachVerify.abi.CTX_OFF_X_EXTRA, BeamcCore.MachVerify.abi.CTX_X_REG_COUNT]
    step*
  obtain ⟨offset, run, value⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp spec
  have equal : offset = 232#i32 := IScalar.eq_of_val_eq (by simpa using value)
  rwa [equal] at run

theorem xe_off_ok {o : U64} {b : Bool} (h : mach_verify.cert.xe_off o = .ok b) :
    b = xeOffB o.val := by
  unfold mach_verify.cert.xe_off at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi1v := urem8 hi1
  unfold xeOffB
  split at h
  · rename_i hz
    have hz' : i1.val = 0 := by have := (UScalar.eq_equiv _ _).mp hz; simpa using this
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi2v := udiv_val (by decide) hi2
    have e8 : (8#u64 : U64).val = 8 := rfl
    rw [e8] at hi2v
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    have hcv := ctxXExtraCount_val hc
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = 240 := by rw [lift_ok hi3, UScalar.cast_val_eq, hcv]; rfl
    have h' := (Result.ok_injective h).symm; subst h'
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, UScalar.lt_equiv]
    omega
  · rename_i hz
    have hz' : i1.val ≠ 0 := fun q => hz ((UScalar.eq_equiv _ _).mpr (by simpa using q))
    have h' := (Result.ok_injective h).symm; subst h'
    symm; simp only [decide_eq_false_iff_not]; omega

theorem opt_eq_u8 {a b : Option U8} {r : Bool}
    (h : BeamcCore.MachVerify.core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8 a b =
      ok r) : r = decide (a = b) := by
  first
  | (cases a <;> cases b <;>
      simp_all [BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
        core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU8,
        read_discriminant] <;>
      first | (have := Result.ok_injective h; subst this; simp [UScalar.eq_equiv]) | skip)

theorem src_ok_ok {s : RSrc} {b : Bool} (h : mach_verify.cert.Fx.src_ok x s = .ok b) :
    b = srcOkB x.frame.val x.save.val (srcAbs s) := by
  cases s with
  | Reg r => exact (Result.ok_injective h).symm
  | Imm w => exact (Result.ok_injective h).symm
  | None => exact (Result.ok_injective h).symm
  | Slot o =>
    have := slot_in_ok h
    simpa [srcAbs, srcOkB] using this
  | Ctxw o =>
    have := x_off_ok (x := x) h
    simpa [srcAbs, srcOkB] using this
  | Xw o =>
    have := xe_off_ok h
    simpa [srcAbs, srcOkB] using this

theorem pinned_ok (ar : ArchRel x.a arch) {r : U8} {b : Bool}
    (h : mach_verify.cert.pinned x.a r = .ok b) : b = pinnedB arch r.val := by
  unfold mach_verify.cert.pinned at h
  unfold pinnedB
  have hsp := ar.sp; have hctx := ar.ctx; have hheap := ar.heap
  have veq : ∀ p q : U8, (p = q) ↔ p.val = q.val := fun p q => UScalar.eq_equiv p q
  split at h
  · rename_i e; have h' := (Result.ok_injective h).symm; subst h'
    have := (veq _ _).mp e; symm; simp only [decide_eq_true_eq]; left; omega
  split at h
  · rename_i _ e; have h' := (Result.ok_injective h).symm; subst h'
    have := (veq _ _).mp e; symm; simp only [decide_eq_true_eq]; right; left; omega
  split at h
  · rename_i _ _ e; have h' := (Result.ok_injective h).symm; subst h'
    have := (veq _ _).mp e; symm; simp only [decide_eq_true_eq]; right; right; left; omega
  rename_i e1 e2 e3
  have n1 := fun q => e1 ((veq _ _).mpr q)
  have n2 := fun q => e2 ((veq _ _).mpr q)
  have n3 := fun q => e3 ((veq _ _).mpr q)
  have hno : (mach_verify.cert.NO_REG).val = 255 := by
    simp [mach_verify.cert.NO_REG, core.num.U8.MAX, U8.rMax]
  split at h
  · rename_i e4
    have hne : x.a.ra.val ≠ (mach_verify.cert.NO_REG).val := by simpa using e4
    rw [hno] at hne
    have h' := (Result.ok_injective h).symm; subst h'
    rcases ar.ra with ⟨hra, _⟩ | ⟨_, hra⟩
    · exact absurd hra hne
    · rw [hra]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Option.some.injEq]
      constructor
      · intro q; right; right; right; exact ((veq _ _).mp q).symm
      · rintro (q | q | q | q)
        · exact absurd q (fun q => n1 (by omega))
        · exact absurd q (fun q => n2 (by omega))
        · exact absurd q (fun q => n3 (by omega))
        · exact (veq _ _).mpr q.symm
  · rename_i e4
    have heq : x.a.ra.val = (mach_verify.cert.NO_REG).val := by simpa using e4
    rw [hno] at heq
    have h' := (Result.ok_injective h).symm; subst h'
    symm
    simp only [decide_eq_false_iff_not, not_or]
    refine ⟨fun q => n1 (by omega), fun q => n2 (by omega), fun q => n3 (by omega), ?_⟩
    rcases ar.ra with ⟨_, hra⟩ | ⟨hra, _⟩
    · rw [hra]; simp
    · exact absurd heq hra

theorem sext_ok {off : I32} {s : U64} (h : mach_verify.cert.sext off = .ok s) :
    s.val = (off.bv.signExtend 64).toNat := by
  unfold mach_verify.cert.sext at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [lift_ok hi] at h
  have e := (Result.ok_injective h).symm
  subst e
  show ((off.bv.signExtend 64).signExtend 64).toNat = _
  rw [BitVec.signExtend_eq]

theorem addr_ok_ok (ar : ArchRel x.a arch) {base : U8} {off : I32} {b : Bool}
    (h : mach_verify.cert.Fx.addr_ok x base off = .ok b) :
    b = addrOkB arch x.frame.val x.save.val base off := by
  unfold mach_verify.cert.Fx.addr_ok at h
  unfold addrOkB
  have veq : ∀ p q : U8, (p = q) ↔ p.val = q.val := fun p q => UScalar.eq_equiv p q
  have hsp := ar.sp
  have hctx := ar.ctx
  split at h
  · rename_i e1
    have e1' : base.val = arch.spReg := by rw [← hsp]; exact (veq _ _).mp e1
    obtain ⟨sx, hsx, h⟩ := (bind_eq_ok _ _ _).mp h
    have sv := sext_ok hsx
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hb1' := slot_in_ok hb1
    rw [sv] at hb1'
    split at h
    · rename_i t
      have h' := (Result.ok_injective h).symm; subst h'
      rw [t] at hb1'
      simp [e1', ← hb1']
    · rename_i t
      have t' : b1 = false := by simpa using t
      rw [t'] at hb1'
      split at h
      · rename_i e2
        have e2' : base.val = arch.ctxReg := by rw [← hctx]; exact (veq _ _).mp e2
        have hx := x_off_ok (x := x) h
        rw [sv] at hx
        rw [hx]
        have := ar.spCtx
        simp_all
      · rename_i e2
        have e2' : base.val ≠ arch.ctxReg := fun q => e2 ((veq _ _).mpr (by rw [q, hctx]))
        have h' := (Result.ok_injective h).symm; subst h'
        have := ar.spCtx
        simp_all
  · rename_i e1
    have e1' : base.val ≠ arch.spReg := fun q => e1 ((veq _ _).mpr (by rw [q, hsp]))
    split at h
    · rename_i e2
      have e2' : base.val = arch.ctxReg := by rw [← hctx]; exact (veq _ _).mp e2
      obtain ⟨sx, hsx, h⟩ := (bind_eq_ok _ _ _).mp h
      have sv := sext_ok hsx
      have hx := x_off_ok (x := x) h
      rw [sv] at hx
      rw [hx]
      have := ar.spCtx
      simp_all
    · rename_i e2
      have e2' : base.val ≠ arch.ctxReg := fun q => e2 ((veq _ _).mpr (by rw [q, hctx]))
      have h' := (Result.ok_injective h).symm; subst h'
      simp [e1', e2']

theorem is_move_ok {op : mach.MachOp} {b : Bool} (h : mach_verify.cert.is_move op = .ok b) :
    b = isMove op := by
  cases op <;> (simp only [mach_verify.cert.is_move, ok.injEq] at h; subst h; rfl)

theorem is_gpr_ok {r : U8} {b : Bool} (h : mach_verify.cert.is_gpr r = .ok b) :
    b = decide (r.val < 32) := by
  unfold mach_verify.cert.is_gpr at h
  have e := (Result.ok_injective h).symm
  rw [e]
  simp [UScalar.lt_equiv]

theorem move_ok_ok (ar : ArchRel x.a arch) {op : mach.MachOp} {b : Bool}
    (h : mach_verify.cert.Fx.move_ok x op = .ok b) :
    b = moveOkB arch x.frame.val x.save.val op := by
  cases op
  case MovRR d src =>
    simp only [mach_verify.cert.Fx.move_ok] at h
    obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg1' := is_gpr_ok hg1
    simp only [moveOkB]
    split at h
    · rename_i t1
      obtain ⟨g2, hg2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hg2' := is_gpr_ok hg2
      split at h
      · rename_i t2
        obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
        have hp' := pinned_ok (x := x) ar hp
        have e := (Result.ok_injective h).symm
        rw [e, ← hp']
        rw [t1] at hg1'; rw [t2] at hg2'
        simp [← hg1', ← hg2']
      · rename_i t2
        have e := (Result.ok_injective h).symm
        rw [e]
        have : g2 = false := by simpa using t2
        rw [this] at hg2'
        simp [← hg2']
    · rename_i t1
      have e := (Result.ok_injective h).symm
      rw [e]
      have : g1 = false := by simpa using t1
      rw [this] at hg1'
      simp [← hg1']
  case MovRI d imm =>
    simp only [mach_verify.cert.Fx.move_ok] at h
    obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg1' := is_gpr_ok hg1
    simp only [moveOkB]
    split at h
    · rename_i t1
      obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
      have hp' := pinned_ok (x := x) ar hp
      have e := (Result.ok_injective h).symm
      rw [e, ← hp']
      rw [t1] at hg1'
      simp [← hg1']
    · rename_i t1
      have e := (Result.ok_injective h).symm
      rw [e]
      have : g1 = false := by simpa using t1
      rw [this] at hg1'
      simp [← hg1']
  case Load d base off =>
    simp only [mach_verify.cert.Fx.move_ok] at h
    obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg1' := is_gpr_ok hg1
    simp only [moveOkB]
    split at h
    · rename_i t1
      obtain ⟨g2, hg2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hg2' := is_gpr_ok hg2
      split at h
      · rename_i t2
        obtain ⟨p, hp, h⟩ := (bind_eq_ok _ _ _).mp h
        have hp' := pinned_ok (x := x) ar hp
        rw [t1] at hg1'; rw [t2] at hg2'
        split at h
        · rename_i t3
          have e := (Result.ok_injective h).symm
          rw [e]
          rw [t3] at hp'
          simp [← hg1', ← hg2', ← hp']
        · rename_i t3
          have ha := addr_ok_ok (x := x) ar h
          rw [ha]
          have : p = false := by simpa using t3
          rw [this] at hp'
          simp [← hg1', ← hg2', ← hp']
      · rename_i t2
        have e := (Result.ok_injective h).symm
        rw [e]
        have : g2 = false := by simpa using t2
        rw [this] at hg2'
        simp [← hg2']
    · rename_i t1
      have e := (Result.ok_injective h).symm
      rw [e]
      have : g1 = false := by simpa using t1
      rw [this] at hg1'
      simp [← hg1']
  case Store src base off =>
    simp only [mach_verify.cert.Fx.move_ok] at h
    obtain ⟨g1, hg1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg1' := is_gpr_ok hg1
    simp only [moveOkB]
    split at h
    · rename_i t1
      obtain ⟨g2, hg2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hg2' := is_gpr_ok hg2
      split at h
      · rename_i t2
        have ha := addr_ok_ok (x := x) ar h
        rw [ha]
        rw [t1] at hg1'; rw [t2] at hg2'
        simp [← hg1', ← hg2']
      · rename_i t2
        have e := (Result.ok_injective h).symm
        rw [e]
        have : g2 = false := by simpa using t2
        rw [this] at hg2'
        simp [← hg2']
    · rename_i t1
      have e := (Result.ok_injective h).symm
      rw [e]
      have : g1 = false := by simpa using t1
      rw [this] at hg1'
      simp [← hg1']
  all_goals
    simp only [mach_verify.cert.Fx.move_ok] at h
    exact (Result.ok_injective h).symm

theorem src_of_vloc_ok {l : RVLoc} {s : RSrc} (h : mach_verify.cert.src_of_vloc l = .ok s) :
    srcAbs s = Src.ofVLoc (vlocAbs l) := by
  cases l with
  | Reg r => simp only [mach_verify.cert.src_of_vloc, ok.injEq] at h; subst h; rfl
  | Imm w => simp only [mach_verify.cert.src_of_vloc, ok.injEq] at h; subst h; rfl
  | Slot o =>
    unfold mach_verify.cert.src_of_vloc at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    have hc' : c = UScalar.cast .U64 o := by
      simp only [lift] at hc; exact (Result.ok_injective hc).symm
    have h' : s = .Slot c := (Result.ok_injective h).symm
    subst h' hc'
    simp only [srcAbs, vlocAbs, Src.ofVLoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact UScalar.cast_val_eq .U64 o

theorem label_pos_ok {l : U32} {p : U32} (h : mach_verify.cert.Fx.label_pos x l = .ok p) :
    p.val = labelPos ((absFx x arch).labels) l.val := by
  unfold mach_verify.cert.Fx.label_pos at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcv : c.val = l.val := by rw [lift_ok hc]; exact U32.cast_Usize_val_eq l
  dsimp only at h
  show p.val = labelPos (x.label_at.val.map (·.val)) l.val
  unfold labelPos
  split at h
  · rename_i hk
    have hk' : c.val < x.label_at.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : c2 = c := by rw [lift_ok hc2, lift_ok hc]
    subst e2
    obtain ⟨_, hv⟩ := vidx_ok _ _ _ h
    rw [hv, List.getElem?_map, ← hcv, List.getElem?_eq_getElem hk']
    simp
  · rename_i hk
    have hk' : ¬ c.val < x.label_at.val.length := by simpa [alloc.vec.Vec.len] using hk
    have h' := (Result.ok_injective h).symm; subst h'
    rw [List.getElem?_map, ← hcv, List.getElem?_eq_none (by omega)]
    simp [none_val]

theorem label_at_is_ok {l : U32} {k : Usize} {b : Bool}
    (h : mach_verify.cert.Fx.label_at_is x l k = .ok b) :
    b = labelAtIs (absFx x arch).labels l.val k.val := by
  unfold mach_verify.cert.Fx.label_at_is at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcv : c.val = l.val := by rw [lift_ok hc]; exact U32.cast_Usize_val_eq l
  dsimp only at h
  show b = labelAtIs (x.label_at.val.map (·.val)) l.val k.val
  unfold labelAtIs labelPos
  split at h
  · rename_i hk
    have hk' : c.val < x.label_at.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : c2 = c := by rw [lift_ok hc2, lift_ok hc]
    subst c2
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hv3⟩ := vidx_ok _ _ _ hi3
    have hget : (x.label_at.val.map (·.val))[l.val]? = some i3.val := by
      rw [List.getElem?_map, ← hcv, List.getElem?_eq_getElem hk', hv3]; rfl
    rw [hget, Option.getD_some]
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi4v : i4.val = i3.val := by rw [lift_ok hi4]; exact U32.cast_Usize_val_eq i3
    split at h
    · rename_i heq
      have hkv : i3.val = k.val := by rw [← hi4v, heq]
      obtain ⟨c5, hc5, h⟩ := (bind_eq_ok _ _ _).mp h
      have e5 : c5 = c := by rw [lift_ok hc5, lift_ok hc]
      subst c5
      obtain ⟨i6, hi6, hlast⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hv6⟩ := vidx_ok _ _ _ hi6
      have e36 : i6 = i3 := by rw [hv6, hv3]
      have hb := (Result.ok_injective hlast).symm
      rw [e36] at hb
      subst hb
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
      constructor
      · intro hn
        refine ⟨hkv, ?_⟩
        intro q; apply hn; apply UScalar.eq_of_val_eq; rw [none_val]; omega
      · rintro ⟨_, hk2⟩ q
        apply hk2; rw [← hkv, q, none_val]
    · rename_i hne
      have hkv : i3.val ≠ k.val := fun q => hne (UScalar.eq_of_val_eq (by rw [hi4v]; exact q))
      have h' := (Result.ok_injective h).symm; subst h'
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro q; exact absurd q hkv
  · rename_i hk
    have hk' : ¬ c.val < x.label_at.val.length := by simpa [alloc.vec.Vec.len] using hk
    have h' := (Result.ok_injective h).symm; subst h'
    have hget : (x.label_at.val.map (·.val))[l.val]? = none := by
      rw [List.getElem?_map, ← hcv, List.getElem?_eq_none (by omega)]; rfl
    rw [hget, Option.getD_none]
    symm
    simp only [decide_eq_false_iff_not, not_and, not_not]
    intro q; exact q.symm

theorem op_ok {k : Usize} {o : Option mach.MachOp} (h : mach_verify.cert.Fx.op x k = .ok o) :
    o = x.mf.ops.val[k.val]? := by
  unfold mach_verify.cert.Fx.op at h
  dsimp only at h
  split at h
  · rename_i hk
    have hk' : k.val < x.mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [vidx_some _ _ hk'] at hmo
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [cloneOp] at hmo1
    have e1 := Result.ok_injective hmo
    have e2 := Result.ok_injective hmo1
    have e3 := Result.ok_injective h
    subst e1 e2 e3
    rw [List.getElem?_eq_getElem hk']
  · rename_i hk
    have hk' : ¬ k.val < x.mf.ops.val.length := by simpa [alloc.vec.Vec.len] using hk
    have e3 := Result.ok_injective h
    subst e3
    rw [List.getElem?_eq_none (by omega)]

theorem exit_ops_ok {p : Usize} {o : Option Usize} (h : mach_verify.cert.Fx.exit_ops x p = .ok o) :
    o.map (·.val) = (absFx x arch).exitOps p.val := by
  unfold mach_verify.cert.Fx.exit_ops at h
  show _ = exitOpsB x.mf.ops.val x.frame.val p.val
  unfold exitOpsB
  split at h
  · rename_i hf
    have hf' : x.frame.val = 0 := by have := (UScalar.eq_equiv _ _).mp hf; simpa using this
    have h' := (Result.ok_injective h).symm
    rw [h', if_pos hf']
    rfl
  · rename_i hf
    have hf' : x.frame.val ≠ 0 := fun q => hf ((UScalar.eq_equiv _ _).mpr (by simpa using q))
    rw [if_neg hf']
    obtain ⟨oo, hoo, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [← op_ok hoo]
    cases oo with
    | none => have h' := (Result.ok_injective h).symm; rw [h']; rfl
    | some mo =>
      cases mo
      case FrameExit fr =>
        obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
        have hcv : c.val = fr.val := by rw [lift_ok hc]; exact U32.cast_U64_val_eq fr
        split at h
        · rename_i he
          have hev : c.val = x.frame.val := by rw [he]
          obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
          have hi1v := add1_ok _ _ hi1
          have h' := (Result.ok_injective h).symm
          rw [h']
          simp only [Option.map_some]
          rw [if_pos (by omega), hi1v]
        · rename_i he
          have hev : c.val ≠ x.frame.val := fun q => he (UScalar.eq_of_val_eq q)
          have h' := (Result.ok_injective h).symm
          rw [h']
          simp only [Option.map_none]
          rw [if_neg (by omega)]
      all_goals (have h' := (Result.ok_injective h).symm; rw [h']; rfl)

theorem row_raw {i : Usize} {o : Option RRow} (h : mach_verify.cert.Fx.row x i = .ok o) :
    o = x.cert.rows.val[i.val]? := by
  unfold mach_verify.cert.Fx.row at h
  dsimp only at h
  split at h
  · rename_i hk
    have hk' : i.val < x.cert.rows.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [vidx_some _ _ hk'] at hmo
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [cloneRow] at hmo1
    have e1 := Result.ok_injective hmo
    have e2 := Result.ok_injective hmo1
    have e3 := Result.ok_injective h
    subst e1 e2 e3
    rw [List.getElem?_eq_getElem hk']
  · rename_i hk
    have hk' : ¬ i.val < x.cert.rows.val.length := by simpa [alloc.vec.Vec.len] using hk
    have e3 := Result.ok_injective h
    subst e3
    rw [List.getElem?_eq_none (by omega)]

theorem row_ok {i : Usize} {o : Option RRow} (h : mach_verify.cert.Fx.row x i = .ok o) :
    o.map rowAbs = (absFx x arch).row i.val := by
  rw [row_raw h]
  simp [Fx.row, absFx, List.getElem?_map]

theorem op_at_ok {i : Usize} {k : U32} (h : mach_verify.cert.Fx.op_at x i = .ok k) :
    k.val = (absFx x arch).opAtR i.val := by
  unfold mach_verify.cert.Fx.op_at at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hr := row_ok (arch := arch) ho
  unfold Fx.opAtR
  rw [← hr]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; simp [none_val]
  | some r => simp only [ok.injEq] at h; subst h; rfl

theorem rank_ok {i : Usize} {k : U32} (h : mach_verify.cert.Fx.rank x i = .ok k) :
    k.val = (absFx x arch).rank i.val := by
  unfold mach_verify.cert.Fx.rank at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  have hr := row_ok (arch := arch) ho
  unfold Fx.rank
  rw [← hr]
  cases o with
  | none => simp only [ok.injEq] at h; subst h; rfl
  | some r => simp only [ok.injEq] at h; subst h; rfl

/-- A row whose ids are strictly ascending (`check_row`'s location check). -/
def Ascending (ls : List RLoc) : Prop :=
  ∀ j (h : j + 1 < ls.length), ls[j].id.val < ls[j + 1].id.val

theorem ascending_mono {ls : List RLoc} (asc : Ascending ls) :
    ∀ b (hb : b < ls.length) a (hab : a < b), (ls[a]'(by omega)).id.val < (ls[b]'hb).id.val := by
  intro b
  induction b with
  | zero => intro hb a ha; omega
  | succ b ih =>
    intro hb a ha
    have step := asc b hb
    rcases Nat.lt_or_ge a b with hlt | hge
    · exact Nat.lt_trans (ih (by omega) a hlt) step
    · have : a = b := by omega
      subst this; exact step

/-- Every entry before `lo` has an id below `id`. -/
def BelowAt (ls : List RLoc) (id : U32) (lo : Nat) : Prop :=
  ∀ k (hk : k < ls.length), k < lo → (ls[k]'hk).id.val < id.val

/-- Every entry from `hi` on has an id at least `id`. -/
def AboveAt (ls : List RLoc) (id : U32) (hi : Nat) : Prop :=
  ∀ k (hk : k < ls.length), hi ≤ k → id.val ≤ (ls[k]'hk).id.val

theorem find_loc_loop_ok {ls : Slice RLoc} {id : U32} (asc : Ascending ls.val) :
    ∀ n (lo hi r : Usize), hi.val - lo.val = n → lo.val ≤ hi.val → hi.val ≤ ls.val.length →
      BelowAt ls.val id lo.val → AboveAt ls.val id hi.val →
      mach_verify.cert.find_loc_loop ls id lo hi = .ok r →
      r.val ≤ ls.val.length ∧ BelowAt ls.val id r.val ∧ AboveAt ls.val id r.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi r hn hlh hhl blo ahi h
  rw [mach_verify.cert.find_loc_loop] at h
  split at h
  · rename_i hlt
    have hlt' : lo.val < hi.val := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨i, hi', h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv := (usub_val hi').2
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi1v := udiv_val (by decide) hi1
    have e2 : (2#usize : Usize).val = 2 := by decide
    rw [e2] at hi1v
    obtain ⟨mid, hmid, h⟩ := (bind_eq_ok _ _ _).mp h
    have hmidv := (uadd_val hmid).1
    have hmlt : mid.val < hi.val := by omega
    have hmge : lo.val ≤ mid.val := by omega
    obtain ⟨le, hle, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hle'⟩ := sidx_ok _ _ _ hle
    split at h
    · rename_i hless
      have hless' : le.id.val < id.val := (UScalar.lt_equiv _ _).mp hless
      obtain ⟨lo1, hlo1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hlo1v := add1_ok _ _ hlo1
      refine ih (hi.val - lo1.val) (by omega) lo1 hi r rfl (by omega) hhl ?_ ahi h
      intro k hk hk1
      rcases Nat.lt_or_ge k mid.val with hkm | hkm
      · have := ascending_mono asc mid.val hml k hkm
        rw [← hle'] at this
        omega
      · have : k = mid.val := by omega
        subst this
        rw [← hle']; exact hless'
    · rename_i hless
      have hless' : id.val ≤ le.id.val := by
        by_contra hc
        exact hless ((UScalar.lt_equiv _ _).mpr (by omega))
      refine ih (mid.val - lo.val) (by omega) lo mid r rfl hmge (by omega) blo ?_ h
      intro k hk hk1
      rcases Nat.lt_or_ge mid.val k with hkm | hkm
      · have := ascending_mono asc k hk mid.val hkm
        rw [← hle'] at this
        omega
      · have : k = mid.val := by omega
        subst this
        rw [← hle']; exact hless'
  · rename_i hlt
    have hge : ¬ lo.val < hi.val := fun q => hlt ((UScalar.lt_equiv _ _).mpr q)
    have e := (Result.ok_injective h).symm
    subst e
    refine ⟨by omega, blo, ?_⟩
    intro k hk hk1
    exact ahi k hk (by omega)

theorem find_loc_ok {ls : Slice RLoc} {id : U32} {o : Option RVLoc} (asc : Ascending ls.val)
    (h : mach_verify.cert.find_loc ls id = .ok o) :
    o.map vlocAbs = findLoc (ls.val.map locAbs) id := by
  unfold mach_verify.cert.find_loc at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  have hlen : (Slice.len ls).val = ls.val.length := by simp [Slice.len]
  obtain ⟨rle, blo, ahi⟩ := find_loc_loop_ok asc _ 0#usize (Slice.len ls) r rfl
    (by simp) (by omega) (fun k hk hk0 => absurd hk0 (by simp)) (fun k hk hk1 => by omega) hr
  -- `find?` skips the entries before `r`.
  have skip : (ls.val.map locAbs).find? (fun e => e.id.val == id.val) =
      ((ls.val.drop r.val).find? (fun e => e.id.val == id.val)).map locAbs := by
    rw [List.find?_map]
    rw [← List.take_append_drop r.val ls.val, List.find?_append]
    have none_take : (ls.val.take r.val).find? ((fun e : LocE => e.id.val == id.val) ∘ locAbs) = none := by
      rw [List.find?_eq_none]
      intro e he
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
      rw [List.getElem_take] at hke
      have hk' : k < r.val := by simp at hk; omega
      have := blo k (by simp at hk; omega) hk'
      rw [← hke]
      simp [Function.comp, locAbs]
      omega
    rw [none_take, Option.none_or, List.drop_append_of_le_length (by simp; omega)]
    simp only [List.drop_take_self, List.nil_append]
    rfl
  unfold findLoc
  rw [skip]
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : r.val < ls.val.length := by simpa [Slice.len] using hlt
    obtain ⟨le, hle, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hle'⟩ := sidx_ok _ _ _ hle
    rw [List.drop_eq_getElem_cons hlt', List.find?_cons, ← hle']
    split at h
    · rename_i heq
      have heq' : le.id.val = id.val := by rw [heq]
      have e := (Result.ok_injective h).symm
      subst e
      simp [heq', locAbs]
    · rename_i hne
      have hne' : le.id.val ≠ id.val := fun q => hne (UScalar.eq_of_val_eq q)
      have e := (Result.ok_injective h).symm
      subst e
      have rest : (ls.val.drop (r.val + 1)).find? (fun e => e.id.val == id.val) = none := by
        rw [List.find?_eq_none]
        intro e he
        obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
        rw [List.getElem_drop] at hke
        have hk' : r.val + 1 + k < ls.val.length := by simp at hk; omega
        have m := ascending_mono asc (r.val + 1 + k) hk' r.val (by omega)
        have a := ahi r.val hlt' (le_refl _)
        rw [← hle'] at m a
        rw [← hke]
        simp
        omega
      have hb : (le.id.val == id.val) = false := by simpa using hne'
      simp [hb, rest]
  · rename_i hlt
    have hlt' : ¬ r.val < ls.val.length := by simpa [Slice.len] using hlt
    have e := (Result.ok_injective h).symm
    subst e
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl

/-- Every certificate row is ascending (from `check_row` on every row, `checkFunc`). -/
def RowsAscending (x : RFx) : Prop := ∀ r ∈ x.cert.rows.val, Ascending r.loc.val

theorem loc_ok' (asc : RowsAscending x) {i : Usize} {id : U32} {o : Option RVLoc}
    (h : mach_verify.cert.Fx.loc x i id = .ok o) :
    o.map vlocAbs = (absFx x arch).loc i.val id := by
  unfold mach_verify.cert.Fx.loc at h
  obtain ⟨ro, hro, h⟩ := (bind_eq_ok _ _ _).mp h
  have hrow := row_raw hro
  unfold Fx.loc
  rw [← row_ok (arch := arch) hro]
  cases ro with
  | none =>
    have e := (Result.ok_injective h).symm
    subst e; rfl
  | some r =>
    have hmem : r ∈ x.cert.rows.val := by
      have := hrow.symm
      exact List.mem_of_getElem? this
    dsimp only at h
    have a2 : Ascending (alloc.vec.Vec.deref r.loc).val := by
      rw [BeamcProofs.Ssa.deref_val]; exact asc r hmem
    have := find_loc_ok (ls := alloc.vec.Vec.deref r.loc) a2 h
    simpa [rowAbs] using this

theorem tyIs_iff (fx : Fx) (id : ssa.ValId) (ty : ssa.ValType) :
    fx.tyIs id ty = true ↔ fx.f.val_types.val[id.val]? = some ty := by
  simp [Fx.tyIs]

theorem ty_is_ok {id : ssa.ValId} {ty : ssa.ValType} {b : Bool}
    (h : mach_verify.cert.Fx.ty_is x id ty = .ok b) : b = (absFx x arch).tyIs id ty := by
  unfold mach_verify.cert.Fx.ty_is at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcv : c.val = id.val := by rw [lift_ok hc]; exact U32.cast_Usize_val_eq id
  dsimp only at h
  apply Bool.eq_iff_iff.mpr
  rw [tyIs_iff]
  change b = true ↔ x.f.val_types.val[id.val]? = some ty
  split at h
  · rename_i hk
    have hk' : c.val < x.f.val_types.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : c2 = c := by rw [lift_ok hc2, lift_ok hc]
    subst e2
    obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hv⟩ := vidx_ok _ _ _ hvt
    have hr := valType_eq_ok h
    have hg : x.f.val_types.val[id.val]? = some vt := by
      rw [hv, ← hcv, List.getElem?_eq_getElem hk']
    rw [hg, Option.some.injEq]
    exact hr
  · rename_i hk
    have hk' : ¬ c.val < x.f.val_types.val.length := by simpa [alloc.vec.Vec.len] using hk
    have h' := (Result.ok_injective h).symm
    subst h'
    have hg : x.f.val_types.val[id.val]? = none := by
      rw [← hcv]; exact List.getElem?_eq_none (by omega)
    rw [hg]
    simp

theorem ty_of_ok {f : ssa.SsaFunction} {id : ssa.ValId} {o : Option ssa.ValType}
    (h : mach_verify.cert.ty_of f id = .ok o) : o = tyOf f id := by
  unfold mach_verify.cert.ty_of at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcv : c.val = id.val := by rw [lift_ok hc]; exact U32.cast_Usize_val_eq id
  dsimp only at h
  unfold tyOf
  split at h
  · rename_i hk
    have hk' : c.val < f.val_types.val.length := by simpa [alloc.vec.Vec.len] using hk
    obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : c2 = c := by rw [lift_ok hc2, lift_ok hc]
    subst e2
    obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hv⟩ := vidx_ok _ _ _ hvt
    have h' := (Result.ok_injective h).symm
    subst h'
    rw [hv, ← hcv, List.getElem?_eq_getElem hk']
  · rename_i hk
    have hk' : ¬ c.val < f.val_types.val.length := by simpa [alloc.vec.Vec.len] using hk
    have h' := (Result.ok_injective h).symm
    subst h'
    rw [← hcv, List.getElem?_eq_none (by omega)]

theorem bne_u8 {p q : U8} : (p != q) = true ↔ p.val ≠ q.val := by
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv]

theorem no_reg_val : (mach_verify.cert.NO_REG).val = 255 := by
  simp [mach_verify.cert.NO_REG, core.num.U8.MAX, U8.rMax]

theorem loc_ok_ok (ar : ArchRel x.a arch) {l : RVLoc} {b : Bool}
    (h : mach_verify.cert.loc_ok x l = .ok b) : b = locOkB (absFx x arch) (vlocAbs l) := by
  cases l with
  | Imm w =>
    simp only [mach_verify.cert.loc_ok] at h
    exact (Result.ok_injective h).symm
  | Slot off =>
    simp only [mach_verify.cert.loc_ok] at h
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    have hov : o.val = off.val := by rw [lift_ok ho]; exact U32.cast_U64_val_eq off
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv := urem8 hi
    show b = (decide (off.val % 8 = 0) && slotInB x.frame.val x.save.val off.val)
    split at h
    · rename_i hz
      have hz' : i.val = 0 := by have := (UScalar.eq_equiv _ _).mp hz; simpa using this
      have hs := slot_in_ok h
      rw [hs, hov]
      have : off.val % 8 = 0 := by omega
      simp [this]
    · rename_i hz
      have hz' : i.val ≠ 0 := fun q => hz ((UScalar.eq_equiv _ _).mpr (by simpa using q))
      have e := (Result.ok_injective h).symm
      rw [e]
      have : off.val % 8 ≠ 0 := by omega
      simp [this]
  | Reg r =>
    simp only [mach_verify.cert.loc_ok] at h
    show b = !pinnedB arch r.val
    unfold pinnedB
    have hsp := ar.sp; have hctx := ar.ctx; have hheap := ar.heap
    split at h
    · rename_i n1
      have n1' : r.val ≠ arch.spReg := by rw [← hsp]; exact bne_u8.mp n1
      split at h
      · rename_i n2
        have n2' : r.val ≠ arch.ctxReg := by rw [← hctx]; exact bne_u8.mp n2
        split at h
        · rename_i n3
          have n3' : r.val ≠ arch.heapReg := by rw [← hheap]; exact bne_u8.mp n3
          split at h
          · rename_i e4
            have e4' : x.a.ra.val = 255 := by rw [e4]; exact no_reg_val
            have e := (Result.ok_injective h).symm
            rw [e]
            rcases ar.ra with ⟨_, hra⟩ | ⟨hne, _⟩
            · simp [n1', n2', n3', hra]
            · exact absurd e4' hne
          · rename_i e4
            have e4' : x.a.ra.val ≠ 255 := fun q => e4 (UScalar.eq_of_val_eq (by rw [q, no_reg_val]))
            have e := (Result.ok_injective h).symm
            rw [e]
            rcases ar.ra with ⟨hra255, _⟩ | ⟨_, hra⟩
            · exact absurd hra255 e4'
            · rw [hra]
              apply Bool.eq_iff_iff.mpr
              rw [bne_u8]
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or, Option.some.injEq]
              constructor
              · intro q; exact ⟨n1', n2', n3', fun q' => q q'⟩
              · intro q q'; exact q.2.2.2 q'
        · rename_i n3
          have n3' : r.val = arch.heapReg := by
            rw [← hheap]; by_contra c; exact n3 (bne_u8.mpr c)
          have e := (Result.ok_injective h).symm
          rw [e]; simp [n3']
      · rename_i n2
        have n2' : r.val = arch.ctxReg := by
          rw [← hctx]; by_contra c; exact n2 (bne_u8.mpr c)
        have e := (Result.ok_injective h).symm
        rw [e]; simp [n2']
    · rename_i n1
      have n1' : r.val = arch.spReg := by
        rw [← hsp]; by_contra c; exact n1 (bne_u8.mpr c)
      have e := (Result.ok_injective h).symm
      rw [e]; simp [n1']

theorem rt_align_ok (ar : ArchRel x.a arch) {n : U32} (h : mach_verify.cert.rt_align x.a = .ok n) :
    n.val = (absFx x arch).rtAlign := by
  unfold mach_verify.cert.rt_align at h
  simp only [Fx.rtAlign, absFx, ← ar.raPush]
  split at h
  · rename_i hc
    have h' := (Result.ok_injective h).symm
    subst h'
    have : x.a.ra_push.val = 8 := by rw [hc]; rfl
    simp [this]
  · rename_i hc
    have h' := (Result.ok_injective h).symm
    subst h'
    have : x.a.ra_push.val ≠ 8 := fun e => hc (UScalar.eq_of_val_eq (by simpa using e))
    simp [this]

theorem const_dst_ok {ins : ssa.SsaInstr} {o : Option ssa.ValId}
    (h : mach_verify.cert.const_dst ins = .ok o) : o = constDst ins := by
  cases ins <;> (simp only [mach_verify.cert.const_dst, ok.injEq] at h; subst h; rfl)

theorem index_of_loop_ok {vs : Slice ssa.ValId} {v : U32} (small : vs.val.length < 4294967295) :
    ∀ n (i : Usize) (pos r : U32), vs.val.length - i.val = n →
      mach_verify.cert.index_of_loop vs v i pos = .ok r →
      opt r.val = (opt pos.val).or
        (((vs.val.drop i.val).findIdx? (fun q => q.val == v.val)).map (· + i.val)) := by
  intro n
  induction n with
  | zero =>
    intro i pos r hn h
    rw [mach_verify.cert.index_of_loop] at h
    split at h
    · rename_i hi; have : i.val < vs.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; subst h'
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i pos r hn h
    rw [mach_verify.cert.index_of_loop] at h
    split at h
    · rename_i hi
      have hi' : i.val < vs.val.length := by simpa [Slice.len] using hi
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hvi'⟩ := sidx_ok _ _ _ hvi
      obtain ⟨pos1, hpos1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      have r' := ih i2 pos1 r (by omega) h
      rw [r', hi2v, List.drop_eq_getElem_cons hi', List.findIdx?_cons, ← hvi']
      split at hpos1
      · rename_i e
        have ev : vi.val = v.val := by rw [e]
        split at hpos1
        · rename_i ea
          have h1 := (Result.ok_injective hpos1).symm; subst h1
          have eav : pos.val = NONE := by rw [ea, none_val]
          have cv : (UScalar.cast .U32 i).val = i.val := by
            rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
          simp [opt, eav, cv, ev, NONE]
          omega
        · rename_i ea
          have h1 := (Result.ok_injective hpos1).symm; subst pos1
          have eav : pos.val ≠ NONE := fun q => ea (UScalar.eq_of_val_eq (by rw [q, none_val]))
          simp [opt, eav]
      · rename_i e
        have h1 := (Result.ok_injective hpos1).symm; subst pos1
        have ev : ¬ vi.val = v.val := fun q => e (UScalar.eq_of_val_eq q)
        simp only [beq_iff_eq, ev, Bool.false_eq_true, if_false, decide_false, Option.map_map]
        congr 2
        funext q
        simp only [Function.comp_apply]
        omega
    · rename_i hi; have : ¬ i.val < vs.val.length := by simpa [Slice.len] using hi
      omega

theorem index_of_ok {vs : Slice ssa.ValId} {v : U32} {n : U32}
    (small : vs.val.length < 4294967295) (h : mach_verify.cert.index_of vs v = .ok n) :
    opt n.val = indexOf vs.val v := by
  unfold mach_verify.cert.index_of at h
  rw [index_of_loop_ok small _ 0#usize _ n rfl h, none_val]
  simp [opt, indexOf]

theorem contains_val_loop_ok {vs : Slice ssa.ValId} {v : U32} :
    ∀ n (i : Usize) (found b : Bool), vs.val.length - i.val = n →
      mach_verify.cert.contains_val_loop vs v i found = .ok b →
      b = (found || (vs.val.drop i.val).any (fun q => decide (q.val = v.val))) := by
  intro n
  induction n with
  | zero =>
    intro i found b hn h
    rw [mach_verify.cert.contains_val_loop] at h
    split at h
    · rename_i hi; have : i.val < vs.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; subst h'
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i found b hn h
    rw [mach_verify.cert.contains_val_loop] at h
    split at h
    · rename_i hi
      have hi' : i.val < vs.val.length := by simpa [Slice.len] using hi
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hvi'⟩ := sidx_ok _ _ _ hvi
      obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      have r := ih i2 f1 b (by omega) h
      rw [r, List.drop_eq_getElem_cons hi', List.any_cons, ← hvi', hi2v]
      split at hf1
      · rename_i e; have e' := (Result.ok_injective hf1).symm; subst e'
        have : vi.val = v.val := by rw [e]
        simp [this]
      · rename_i e; have e' := (Result.ok_injective hf1).symm; subst e'
        have : vi.val ≠ v.val := fun q => e (UScalar.eq_of_val_eq q)
        simp [this, Bool.or_assoc]
    · rename_i hi; have : ¬ i.val < vs.val.length := by simpa [Slice.len] using hi
      omega

theorem contains_val_ok {vs : Slice ssa.ValId} {v : U32} {b : Bool}
    (h : mach_verify.cert.contains_val vs v = .ok b) :
    b = vs.val.any (fun q => decide (q.val = v.val)) := by
  unfold mach_verify.cert.contains_val at h
  have := contains_val_loop_ok _ 0#usize false b rfl h
  simpa using this

/-- Positions `a` and `b` of `vs` hold different values. -/
def Differ (vs : List ssa.ValId) (a b : Nat) : Prop := vs[a]?.map (·.val) ≠ vs[b]?.map (·.val)

theorem nodup_inner_ok {vs : Slice ssa.ValId} {i : Usize} :
    ∀ n (j : Usize) (ok1 r : Bool), vs.val.length - j.val = n →
      mach_verify.cert.nodup_loop0_loop0 vs i ok1 j = .ok r →
      (r = true ↔ ok1 = true ∧ ∀ k, j.val ≤ k → k < vs.val.length → Differ vs.val i.val k) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 r hn h
    rw [mach_verify.cert.nodup_loop0_loop0] at h
    split at h
    · rename_i hj; have : j.val < vs.val.length := by simpa [Slice.len] using hj
      omega
    · have h' := (Result.ok_injective h).symm; rw [h']
      constructor
      · intro q; exact ⟨q, fun k hk hk' => absurd hk' (by omega)⟩
      · exact fun q => q.1
  | succ n ih =>
    intro j ok1 r hn h
    rw [mach_verify.cert.nodup_loop0_loop0] at h
    split at h
    · rename_i hj
      have hj' : j.val < vs.val.length := by simpa [Slice.len] using hj
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hi, hvi'⟩ := sidx_ok _ _ _ hvi
      obtain ⟨vj, hvj, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hvj'⟩ := sidx_ok _ _ _ hvj
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 r (by omega) h
      rw [hj1v] at r'
      have hdiff : Differ vs.val i.val j.val ↔ vi.val ≠ vj.val := by
        unfold Differ
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj', ← hvi', ← hvj']
        simp
      have hok2 : ok2 = true ↔ ok1 = true ∧ vi.val ≠ vj.val := by
        split at hok2
        · rename_i e
          have e' := (Result.ok_injective hok2).symm; rw [e']
          have : vi.val = vj.val := by rw [e]
          simp [this]
        · rename_i e
          have e' := (Result.ok_injective hok2).symm; rw [e']
          have : vi.val ≠ vj.val := fun q => e (UScalar.eq_of_val_eq q)
          simp [this]
      rw [r', hok2, ← hdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun k hk hk' => ?_⟩
        rcases Nat.lt_or_ge j.val k with hlt | hge
        · exact h3 k (by omega) hk'
        · have : k = j.val := by omega
          subst this; exact h2
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, h3 j.val (le_refl _) hj'⟩, fun k hk hk' => h3 k (by omega) hk'⟩
    · rename_i hj; have : ¬ j.val < vs.val.length := by simpa [Slice.len] using hj
      omega

theorem nodup_outer_ok {vs : Slice ssa.ValId} :
    ∀ n (i : Usize) (ok1 r : Bool), vs.val.length - i.val = n →
      mach_verify.cert.nodup_loop0 vs i ok1 = .ok r →
      (r = true ↔ ok1 = true ∧
        ∀ a c, i.val ≤ a → a < c → c < vs.val.length → Differ vs.val a c) := by
  intro n
  induction n with
  | zero =>
    intro i ok1 r hn h
    rw [mach_verify.cert.nodup_loop0] at h
    split at h
    · rename_i hi; have : i.val < vs.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; rw [h']
      constructor
      · intro q; exact ⟨q, fun a c ha hac hc => absurd hc (by omega)⟩
      · exact fun q => q.1
  | succ n ih =>
    intro i ok1 r hn h
    rw [mach_verify.cert.nodup_loop0] at h
    split at h
    · rename_i hi
      have hi' : i.val < vs.val.length := by simpa [Slice.len] using hi
      obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
      have hjv := add1_ok _ _ hj
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      have inner := nodup_inner_ok _ j ok1 ok2 rfl hok2
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      have r' := ih i2 ok2 r (by omega) h
      rw [r', inner, hi2v, hjv]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun a c ha hac hc => ?_⟩
        rcases Nat.lt_or_ge i.val a with hlt | hge
        · exact h3 a c (by omega) hac hc
        · have : a = i.val := by omega
          subst this; exact h2 c (by omega) hc
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, fun k hk hk' => h3 i.val k (le_refl _) (by omega) hk'⟩,
          fun a c ha hac hc => h3 a c (by omega) hac hc⟩
    · rename_i hi; have : ¬ i.val < vs.val.length := by simpa [Slice.len] using hi
      omega

theorem nodup_ok {vs : Slice ssa.ValId} {b : Bool} (h : mach_verify.cert.nodup vs = .ok b) :
    b = nodupB vs.val := by
  unfold mach_verify.cert.nodup at h
  have o := nodup_outer_ok _ 0#usize true b rfl h
  apply Bool.eq_iff_iff.mpr
  rw [o]
  simp only [nodupB, List.all_eq_true, List.mem_range, decide_eq_true_eq, true_and]
  constructor
  · intro q a ha c hc hac
    exact q a c (Nat.zero_le _) hac hc
  · intro q a c _ hac hc
    exact q a (by omega) c hc hac

theorem contains_u8_loop_ok {rs : Slice U8} {r : U8} :
    ∀ n (i : Usize) (found b : Bool), rs.val.length - i.val = n →
      mach_verify.cert.contains_u8_loop rs r i found = .ok b →
      b = (found || (rs.val.drop i.val).any (fun q => decide (q.val = r.val))) := by
  intro n
  induction n with
  | zero =>
    intro i found b hn h
    rw [mach_verify.cert.contains_u8_loop] at h
    split at h
    · rename_i hi; have : i.val < rs.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; subst h'
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i found b hn h
    rw [mach_verify.cert.contains_u8_loop] at h
    split at h
    · rename_i hi
      have hi' : i.val < rs.val.length := by simpa [Slice.len] using hi
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hvi'⟩ := sidx_ok _ _ _ hvi
      obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      have r' := ih i2 f1 b (by omega) h
      rw [r', List.drop_eq_getElem_cons hi', List.any_cons, ← hvi', hi2v]
      split at hf1
      · rename_i e; have e' := (Result.ok_injective hf1).symm; subst e'
        have : vi.val = r.val := by rw [e]
        simp [this]
      · rename_i e; have e' := (Result.ok_injective hf1).symm; subst e'
        have : vi.val ≠ r.val := fun q => e (UScalar.eq_of_val_eq q)
        simp [this, Bool.or_assoc]
    · rename_i hi; have : ¬ i.val < rs.val.length := by simpa [Slice.len] using hi
      omega

theorem contains_u8_ok {rs : Slice U8} {r : U8} {b : Bool}
    (h : mach_verify.cert.contains_u8 rs r = .ok b) : b = decide (r.val ∈ rs.val.map (·.val)) := by
  unfold mach_verify.cert.contains_u8 at h
  have := contains_u8_loop_ok _ 0#usize false b rfl h
  rw [this]
  simp only [Bool.false_or, List.drop_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  constructor <;> rintro ⟨q, hq, e⟩ <;> exact ⟨q, hq, e⟩

theorem index_u8_loop_ok {rs : Slice U8} {r : U8} :
    ∀ n (i : Usize) (found o : Option U64), rs.val.length - i.val = n →
      mach_verify.cert.index_u8_loop rs r i found = .ok o →
      (o = found ∧ ∀ j (hj : j < rs.val.length), i.val ≤ j → rs.val[j].val ≠ r.val) ∨
      (∃ q : U64, o = some q ∧ ∃ hq : q.val < rs.val.length, rs.val[q.val].val = r.val) := by
  intro n
  induction n with
  | zero =>
    intro i found o hn h
    rw [mach_verify.cert.index_u8_loop] at h
    split at h
    · rename_i hi; have : i.val < rs.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; subst h'
      left; exact ⟨rfl, fun j hj hij => by omega⟩
  | succ n ih =>
    intro i found o hn h
    rw [mach_verify.cert.index_u8_loop] at h
    split at h
    · rename_i hi
      have hi' : i.val < rs.val.length := by simpa [Slice.len] using hi
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hvi'⟩ := sidx_ok _ _ _ hvi
      obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := add1_ok _ _ hi2
      rcases ih i2 f1 o (by omega) h with ⟨ho, hrest⟩ | hq
      · split at hf1
        · rename_i e
          obtain ⟨i3, hi3, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          have e3 := (Result.ok_injective hf1).symm
          subst e3
          right
          have hv : i3.val = i.val := by
            rw [lift_ok hi3]
            apply UScalar.cast_val_mod_pow_of_inBounds_eq
            have h1 : i.val < 2 ^ UScalarTy.Usize.numBits := i.bv.isLt
            have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits :=
              Nat.pow_le_pow_right (by norm_num)
                (by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
            omega
          refine ⟨i3, ho, by rw [hv]; exact hi', ?_⟩
          simp only [hv]
          rw [← hvi', e]
        · rename_i e
          have e3 := (Result.ok_injective hf1).symm
          subst e3
          left
          refine ⟨ho, fun j hj hij => ?_⟩
          rcases Nat.eq_or_lt_of_le hij with hij | hij
          · subst hij
            intro q; apply e; rw [hvi']; exact UScalar.eq_of_val_eq q
          · exact hrest j hj (by omega)
      · right; exact hq
    · rename_i hi; have : ¬ i.val < rs.val.length := by simpa [Slice.len] using hi
      omega

theorem index_u8_ok {rs : Slice U8} {r : U8} {o : Option U64}
    (h : mach_verify.cert.index_u8 rs r = .ok o) :
    (o = none ∧ r.val ∉ rs.val.map (·.val)) ∨
      (∃ q : U64, o = some q ∧ (rs.val.map (·.val))[q.val]? = some r.val) := by
  unfold mach_verify.cert.index_u8 at h
  rcases index_u8_loop_ok _ 0#usize none o rfl h with ⟨ho, hn⟩ | ⟨q, hq, hql, hqv⟩
  · left
    refine ⟨ho, fun hm => ?_⟩
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hn j hj (Nat.zero_le _) e
  · right
    exact ⟨q, hq, by simp [hql, hqv]⟩

theorem locKind_eq_ok {a b : abi.GcLocKind} {r : Bool}
    (h : BeamcCore.MachVerify.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind.eq a b = ok r) :
    (r = true ↔ a = b) := by
  unfold BeamcCore.MachVerify.abi.GcLocKind.Insts.CoreCmpPartialEqGcLocKind.eq at h
  have h' := (Result.ok_injective h).symm
  subst h'
  cases a <;> cases b <;> simp [read_discriminant, abi.GcLocKind.read_discriminant]

/-- The root `r` stands for frame location `t` (`slot`: a stack slot, else a register). -/
theorem rootAbs_eq_iff (r : abi.StackMapRoot) (slot : Bool) (n : Nat) :
    rootRaw r = some (if slot then FLoc.slot n else FLoc.reg n) ↔
      (r.loc_kind = (if slot then abi.GcLocKind.StackSlot else abi.GcLocKind.PhysReg) ∧
        0 ≤ r.reg_or_slot.val ∧ r.reg_or_slot.val.toNat = n) := by
  unfold rootRaw
  by_cases hv : 0 ≤ r.reg_or_slot.val
  · cases hk : r.loc_kind <;> cases slot <;> simp [hv]
  · simp [hv]

theorem root_has_loop_ok {rs : Slice abi.StackMapRoot} {slot : Bool} {n : U64} :
    ∀ m (j : Usize) (found b : Bool), rs.val.length - j.val = m →
      mach_verify.cert.root_has_loop rs slot n j found = .ok b →
      b = (found || (rs.val.drop j.val).any
        (fun r => decide (rootRaw r = some (if slot then FLoc.slot n.val else FLoc.reg n.val)))) := by
  intro m
  induction m with
  | zero =>
    intro j found b hn h
    rw [mach_verify.cert.root_has_loop] at h
    split at h
    · rename_i hi; have : j.val < rs.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; rw [h']
      rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ m ih =>
    intro j found b hn h
    rw [mach_verify.cert.root_has_loop] at h
    split at h
    · rename_i hi
      have hi' : j.val < rs.val.length := by simpa [Slice.len] using hi
      obtain ⟨kok, hk, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨f1, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 f1 b (by omega) h
      rw [r', hj1v, List.drop_eq_getElem_cons hi', List.any_cons]
      set r := rs.val[j.val] with hr
      have hkind : kok = true ↔
          r.loc_kind = (if slot then abi.GcLocKind.StackSlot else abi.GcLocKind.PhysReg) := by
        cases slot
        · obtain ⟨smr, hsmr, hk⟩ := (bind_eq_ok _ _ _).mp hk
          obtain ⟨_, hsmr'⟩ := sidx_ok _ _ _ hsmr
          rw [locKind_eq_ok hk, hsmr', ← hr]
          try simp
        · obtain ⟨smr, hsmr, hk⟩ := (bind_eq_ok _ _ _).mp hk
          obtain ⟨_, hsmr'⟩ := sidx_ok _ _ _ hsmr
          rw [locKind_eq_ok hk, hsmr', ← hr]
          try simp
      have hf : f1 = (found || decide (rootRaw r = some (if slot then FLoc.slot n.val else FLoc.reg n.val))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        rw [rootAbs_eq_iff]
        split at hf1
        · rename_i hkok
          have hk' := hkind.mp hkok
          obtain ⟨smr, hsmr, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
          obtain ⟨_, hsmr'⟩ := sidx_ok _ _ _ hsmr
          rw [hsmr'] at hf1
          split at hf1
          · rename_i hnn
            have hnn' : 0 ≤ r.reg_or_slot.val := by simpa using hnn
            obtain ⟨c, hc, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
            have hcv : c.val = r.reg_or_slot.val.toNat := by
              rw [lift_ok hc, IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
              have hb := r.reg_or_slot.hmax
              simp only [IScalarTy.I16_numBits_eq] at hb
              rw [Int.emod_eq_of_lt hnn' (by omega)]
            split at hf1
            · rename_i hcn
              have hcn' : c.val = n.val := by rw [hcn]
              have e := (Result.ok_injective hf1).symm; rw [e]
              simp [hk', hnn', ← hcv, hcn']
            · rename_i hcn
              have hcn' : c.val ≠ n.val := fun q => hcn (UScalar.eq_of_val_eq q)
              have e := (Result.ok_injective hf1).symm; rw [e]
              simp [hk', hnn']
              omega
          · rename_i hnn
            have hnn' : ¬ 0 ≤ r.reg_or_slot.val := by simpa using hnn
            have e := (Result.ok_injective hf1).symm; rw [e]
            simp [hnn']
        · rename_i hkok
          have hk' : ¬ r.loc_kind = _ := fun q => hkok (hkind.mpr q)
          have e := (Result.ok_injective hf1).symm; rw [e]
          simp [hk']
      rw [hf, Bool.or_assoc]
    · rename_i hi; have : ¬ j.val < rs.val.length := by simpa [Slice.len] using hi
      omega

theorem root_has_ok {rs : Slice abi.StackMapRoot} {slot : Bool} {n : U64} {b : Bool}
    (h : mach_verify.cert.root_has rs slot n = .ok b) :
    b = decide ((if slot then FLoc.slot n.val else FLoc.reg n.val) ∈ rs.val.filterMap rootRaw) := by
  unfold mach_verify.cert.root_has at h
  rw [root_has_loop_ok _ 0#usize false b rfl h]
  simp only [Bool.false_or, List.drop_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_filterMap,
    show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

/-- `roots_after` with the range of the safepoint it returns. -/
theorem roots_after_spec {k : Usize} {o : Option Usize}
    (h : mach_verify.cert.roots_after x k = .ok o) :
    o.bind (fun sp => (absFx x arch).safepoints[sp.val]?) = (absFx x arch).rootsAfter k.val ∧
      ∀ sp, o = some sp → sp.val < x.mf.safepoints.val.length := by
  unfold mach_verify.cert.roots_after at h
  unfold Fx.rootsAfter
  split at h
  · rename_i hk
    have hk0 : k.val = 0 := by have := (UScalar.eq_equiv _ _).mp hk; simpa using this
    have h' := (Result.ok_injective h).symm; subst h'
    simp [hk0]
  · rename_i hk
    have hk0 : k.val ≠ 0 := fun e => hk ((UScalar.eq_equiv _ _).mpr (by simpa using e))
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv : i.val = k.val - 1 := by have := (usub_val hi).2; simpa using this
    obtain ⟨oo, hoo, h⟩ := (bind_eq_ok _ _ _).mp h
    have hoo' := op_ok hoo
    simp only [hk0, if_false]
    rw [show (absFx x arch).ops = x.mf.ops.val from rfl]
    rw [← hiv, ← hoo']
    have hlen : (absFx x arch).safepoints.length = x.mf.safepoints.val.length := by
      simp [absFx]
    cases oo with
    | none => have h' := (Result.ok_injective h).symm; subst h'; simp
    | some mo =>
      cases mo
      case CallFunc f sp =>
        have hns : mach.NO_SAFEPOINT.val = 2 ^ 32 - 1 := by
          unfold mach.NO_SAFEPOINT; first | rfl | (unfold core.num.U32.MAX; rfl) | decide
        dsimp only at h
        split at h
        · rename_i hne
          have hspv : sp.val ≠ 2 ^ 32 - 1 := by
            intro e
            have e2 : sp = mach.NO_SAFEPOINT := UScalar.eq_of_val_eq (by rw [e, hns])
            rw [e2] at hne
            simp at hne
          obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
          have hcv : c.val = sp.val := by rw [lift_ok hc]; exact U32.cast_Usize_val_eq sp
          split at h
          · rename_i hlt
            have hlt' : c.val < x.mf.safepoints.val.length := by simpa [alloc.vec.Vec.len] using hlt
            obtain ⟨c3, hc3, h⟩ := (bind_eq_ok _ _ _).mp h
            have e3 : c3 = c := by rw [lift_ok hc3, lift_ok hc]
            subst e3
            have h' := (Result.ok_injective h).symm; subst h'
            have hspv' : ¬ sp.val = 4294967295 := by simpa using hspv
            refine ⟨by simp [hcv, hspv, hspv'], ?_⟩
            rintro sp' ⟨⟩; exact hlt'
          · rename_i hlt
            have hlt' : ¬ c.val < x.mf.safepoints.val.length := by simpa [alloc.vec.Vec.len] using hlt
            have h' := (Result.ok_injective h).symm; subst h'
            refine ⟨?_, by simp⟩
            have hspv' : ¬ sp.val = 4294967295 := by simpa using hspv
            simp only [Option.bind_none, hspv, hspv', if_false]
            rw [List.getElem?_eq_none (by rw [hlen]; omega)]
        · rename_i heq
          have hspv : sp.val = 2 ^ 32 - 1 := by
            by_contra hc
            apply heq
            have e2 : sp ≠ mach.NO_SAFEPOINT := fun e => hc (by rw [e, hns])
            simpa [bne_iff_ne] using e2
          have h' := (Result.ok_injective h).symm; subst h'
          have hspv' : sp.val = 4294967295 := by simpa using hspv
          exact ⟨by simp [hspv, hspv'], by simp⟩
      case CallRt f sp =>
        have hns : mach.NO_SAFEPOINT.val = 2 ^ 32 - 1 := by
          unfold mach.NO_SAFEPOINT; first | rfl | (unfold core.num.U32.MAX; rfl) | decide
        dsimp only at h
        split at h
        · rename_i hne
          have hspv : sp.val ≠ 2 ^ 32 - 1 := by
            intro e
            have e2 : sp = mach.NO_SAFEPOINT := UScalar.eq_of_val_eq (by rw [e, hns])
            rw [e2] at hne
            simp at hne
          obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
          have hcv : c.val = sp.val := by rw [lift_ok hc]; exact U32.cast_Usize_val_eq sp
          split at h
          · rename_i hlt
            have hlt' : c.val < x.mf.safepoints.val.length := by simpa [alloc.vec.Vec.len] using hlt
            obtain ⟨c3, hc3, h⟩ := (bind_eq_ok _ _ _).mp h
            have e3 : c3 = c := by rw [lift_ok hc3, lift_ok hc]
            subst e3
            have h' := (Result.ok_injective h).symm; subst h'
            have hspv' : ¬ sp.val = 4294967295 := by simpa using hspv
            refine ⟨by simp [hcv, hspv, hspv'], ?_⟩
            rintro sp' ⟨⟩; exact hlt'
          · rename_i hlt
            have hlt' : ¬ c.val < x.mf.safepoints.val.length := by simpa [alloc.vec.Vec.len] using hlt
            have h' := (Result.ok_injective h).symm; subst h'
            refine ⟨?_, by simp⟩
            have hspv' : ¬ sp.val = 4294967295 := by simpa using hspv
            simp only [Option.bind_none, hspv, hspv', if_false]
            rw [List.getElem?_eq_none (by rw [hlen]; omega)]
        · rename_i heq
          have hspv : sp.val = 2 ^ 32 - 1 := by
            by_contra hc
            apply heq
            have e2 : sp ≠ mach.NO_SAFEPOINT := fun e => hc (by rw [e, hns])
            simpa [bne_iff_ne] using e2
          have h' := (Result.ok_injective h).symm; subst h'
          have hspv' : sp.val = 4294967295 := by simpa using hspv
          exact ⟨by simp [hspv, hspv'], by simp⟩
      all_goals (have h' := (Result.ok_injective h).symm; subst h'; simp)

theorem roots_after_ok {k : Usize} {o : Option Usize}
    (h : mach_verify.cert.roots_after x k = .ok o) :
    o.bind (fun sp => (absFx x arch).safepoints[sp.val]?) = (absFx x arch).rootsAfter k.val :=
  (roots_after_spec h).1

theorem call_cert_ok (ar : ArchRel x.a arch) {k : Usize} {align : U32} {b : Bool}
    (h : mach_verify.cert.call_cert x k align = .ok b) :
    b = (absFx x arch).callCert k.val align.val := by
  unfold mach_verify.cert.call_cert at h
  obtain ⟨⟨ac, fok⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
  have hac : ac = x.a ∧ fok = (x.frame.val != 0 || arch.raPush % align.val == 0) := by
    rw [← ar.raPush]
    split at hp
    · rename_i hf
      have e := Result.ok_injective hp
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      have hf' : x.frame.val ≠ 0 := by
        intro q; simp only [bne_iff_ne, ne_eq] at hf
        exact hf ((UScalar.eq_equiv _ _).mpr (by simpa using q))
      simp [hf']
    · rename_i hf
      have hf' : x.frame.val = 0 := by
        simp only [bne_iff_ne, ne_eq, Bool.not_eq_true, not_not] at hf
        have := (UScalar.eq_equiv _ _).mp (by simpa using hf); simpa using this
      obtain ⟨fo, hfo, hp⟩ := (bind_eq_ok _ _ _).mp hp
      have e := Result.ok_injective hp
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      rw [aligned_ok hfo]
      simp [hf']
  obtain ⟨hac1, hac2⟩ := hac
  subst hac1
  unfold Fx.callCert
  show b = ((x.frame.val != 0 || arch.raPush % align.val == 0) &&
    ((absFx x arch).rootsAfter (k.val + 1)).isSome)
  rw [← hac2]
  replace h : (if fok = true then
      Std.bind (k + 1#usize) (fun i => Std.bind (mach_verify.cert.roots_after x i)
        (fun o => ok (core.option.Option.is_some o)))
    else ok false) = ok b := h
  split at h
  · rename_i hfok
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv := add1_ok _ _ hi
    obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
    have ho' : mach_verify.cert.roots_after x i = ok o := ho
    obtain ⟨hr, hrange⟩ := roots_after_spec (arch := arch) ho'
    have h' := (Result.ok_injective h).symm
    subst h'
    rw [hfok, Bool.true_and, ← hiv, ← hr]
    cases o with
    | none => rfl
    | some sp =>
      have hlt := hrange sp rfl
      have hlen : (absFx x arch).safepoints.length = x.mf.safepoints.val.length := by
        simp [absFx]
      simp [List.getElem?_eq_getElem (show sp.val < (absFx x arch).safepoints.length by omega),
        core.option.Option.is_some]
  · rename_i hfok
    have h' := (Result.ok_injective h).symm
    subst h'
    simp [Bool.eq_false_iff.mpr hfok]


/-! ## Shared loops (P2) -/

theorem moves_end_loop_false {ops : Slice mach.MachOp} {i e : Usize}
    (h : mach_verify.cert.moves_end_loop ops i false = .ok e) : e = i := by
  rw [mach_verify.cert.moves_end_loop] at h
  split at h
  · exact (Result.ok_injective h).symm
  · exact (Result.ok_injective h).symm

theorem moves_end_loop_ok {ops : Slice mach.MachOp} :
    ∀ n (i : Usize) (run : Bool) (e : Usize), ops.val.length - i.val = n →
      mach_verify.cert.moves_end_loop ops i run = .ok e →
      e.val = if run then movesEnd ops.val i.val else i.val := by
  intro n
  induction n with
  | zero =>
    intro i run e hn h
    rw [mach_verify.cert.moves_end_loop] at h
    split at h
    · rename_i hi; have : i.val < ops.val.length := by simpa [Slice.len] using hi
      omega
    · have h' := (Result.ok_injective h).symm; rw [h']
      have hge : ¬ i.val < ops.val.length := by omega
      cases run
      · rfl
      · simp only [if_true]; rw [movesEnd, dif_neg hge]
  | succ n ih =>
    intro i run e hn h
    rw [mach_verify.cert.moves_end_loop] at h
    split at h
    · rename_i hi
      have hi' : i.val < ops.val.length := by simpa [Slice.len] using hi
      split at h
      · rename_i hrun
        subst hrun
        obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, hmo'⟩ := sidx_ok _ _ _ hmo
        obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
        have hb' := is_move_ok hb
        simp only [if_true]
        rw [movesEnd, dif_pos hi', ← hmo', ← hb']
        split at h
        · rename_i hbt
          obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
          have hi2v := add1_ok _ _ hi2
          have r := ih i2 true e (by omega) h
          simp only [if_true] at r
          rw [r, hi2v, if_pos hbt]
        · rename_i hbt
          rw [moves_end_loop_false h, if_neg hbt]
      · rename_i hrun
        have h' := (Result.ok_injective h).symm; rw [h']
        simp [hrun]
    · rename_i hi; have : ¬ i.val < ops.val.length := by simpa [Slice.len] using hi
      omega

theorem moves_end_ok {ops : Slice mach.MachOp} {k : Usize} {e : Usize}
    (h : mach_verify.cert.moves_end ops k = .ok e) : e.val = movesEnd ops.val k.val := by
  unfold mach_verify.cert.moves_end at h
  have := moves_end_loop_ok _ k true e rfl h
  simpa using this

theorem sext_bv {off : I32} {s : U64} (h : mach_verify.cert.sext off = .ok s) :
    s.bv = off.bv.signExtend 64 := by
  unfold mach_verify.cert.sext at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [lift_ok hi] at h
  have e := (Result.ok_injective h).symm
  subst e
  show (off.bv.signExtend 64).signExtend 64 = _
  rw [BitVec.signExtend_eq]

theorem i32_eq_iff {a b : I32} : a = b ↔ a.val = b.val := by
  constructor
  · rintro rfl; rfl
  · intro h; exact IScalar.eq_equiv a b |>.mpr h

theorem xptr_load_ok (ar : ArchRel x.a arch) {op : mach.MachOp} {o : Option U8}
    (h : mach_verify.cert.Fx.xptr_load x op = .ok o) : o.map (·.val) = xptrB arch op := by
  have veq : ∀ p q : U8, (p = q) ↔ p.val = q.val := fun p q => UScalar.eq_equiv p q
  cases op
  case Load d b off =>
    simp only [mach_verify.cert.Fx.xptr_load] at h
    simp only [xptrB]
    split at h
    · rename_i hb
      have hb' : b.val = arch.ctxReg := by rw [← ar.ctx]; exact (veq _ _).mp hb
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [ctxOffXExtra] at hc
      cases Result.ok_injective hc
      split at h
      · rename_i ho
        have ho' : off.val = 232 := by rw [ho]; rfl
        obtain ⟨g, hg, h⟩ := (bind_eq_ok _ _ _).mp h
        have hg' := is_gpr_ok hg
        split at h
        · rename_i tg
          obtain ⟨pn, hpn, h⟩ := (bind_eq_ok _ _ _).mp h
          have hpn' := pinned_ok (x := x) ar hpn
          split at h
          · rename_i tp
            cases Result.ok_injective h
            rw [if_neg]; · rfl
            rintro ⟨-, -, -, hp⟩
            rw [← hpn', tp] at hp; cases hp
          · rename_i tp
            cases Result.ok_injective h
            rw [if_pos]; · rfl
            refine ⟨hb', ho', by rw [tg] at hg'; simpa using hg'.symm, ?_⟩
            rw [← hpn']; simpa using tp
        · rename_i tg
          cases Result.ok_injective h
          rw [if_neg]; · rfl
          rintro ⟨-, -, hd, -⟩
          have : g = false := by simpa using tg
          rw [this] at hg'; simp at hg'; omega
      · rename_i ho
        cases Result.ok_injective h
        rw [if_neg]; · rfl
        rintro ⟨-, ho', -⟩
        exact ho (i32_eq_iff.mpr (by rw [ho']; rfl))
    · rename_i hb
      cases Result.ok_injective h
      rw [if_neg]; · rfl
      rintro ⟨hb', -⟩
      exact hb ((veq _ _).mpr (by rw [ar.ctx]; exact hb'))
  all_goals (simp only [mach_verify.cert.Fx.xptr_load] at h; cases Result.ok_injective h; rfl)

theorem xe_access_ok (ar : ArchRel x.a arch) {op : mach.MachOp} {o : Option U8}
    (h : mach_verify.cert.Fx.xe_access x op = .ok o) : o.map (·.val) = xeB arch op := by
  have veq : ∀ p q : U8, (p = q) ↔ p.val = q.val := fun p q => UScalar.eq_equiv p q
  have nsp : ∀ b : U8, (b != x.a.sp) = true ↔ b.val ≠ arch.spReg := by
    intro b; rw [← ar.sp]; simp [bne_iff_ne, veq]
  have nctx : ∀ b : U8, (b != x.a.ctx) = true ↔ b.val ≠ arch.ctxReg := by
    intro b; rw [← ar.ctx]; simp [bne_iff_ne, veq]
  cases op
  case Load d b off =>
    simp only [mach_verify.cert.Fx.xe_access] at h
    simp only [xeB]
    obtain ⟨g, hg, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg' := is_gpr_ok hg
    subst hg'
    -- `ok1`: `d` a GPR that is not pinned.
    obtain ⟨ok1, hok1', h⟩ : ∃ ok1 : Bool, ok1 = (decide (d.val < 32) && !pinnedB arch d.val) ∧
        (if ok1 = true then do
            let b1 ← mach_verify.cert.is_gpr b
            if b1 = true then
              if (b != x.a.sp) = true then
                if (b != x.a.ctx) = true then do
                  let i ← mach_verify.cert.sext off
                  let b2 ← mach_verify.cert.xe_off i
                  if b2 = true then ok (some b) else ok none
                else ok none
              else ok none
            else ok none
          else ok none) = ok o := by
      by_cases hd : d.val < 32
      · simp only [hd, decide_true, ↓reduceIte] at h
        obtain ⟨⟨x1, k1⟩, hp, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨pn, hpn, hp⟩ := (bind_eq_ok _ _ _).mp hp
        have hpn' := pinned_ok (x := x) ar hpn
        have e := Result.ok_injective hp
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ⟨_, ?_, h⟩
        rw [← hpn']; simp [hd]
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
        exact ⟨false, by simp [hd], h⟩
    subst hok1'
    split at h
    · rename_i t1
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at t1
      obtain ⟨gb, hgb, h⟩ := (bind_eq_ok _ _ _).mp h
      have hgb' := is_gpr_ok hgb
      split at h
      · rename_i t2
        split at h
        · rename_i t3
          split at h
          · rename_i t4
            obtain ⟨sx, hsx, h⟩ := (bind_eq_ok _ _ _).mp h
            have hsx' := sext_bv hsx
            obtain ⟨xo, hxo, h⟩ := (bind_eq_ok _ _ _).mp h
            have hxo' := xe_off_ok hxo
            have hsv : sx.val = (off.bv.signExtend 64).toNat := by rw [← hsx']; rfl
            rw [hsv] at hxo'
            split at h
            · rename_i t5
              cases Result.ok_injective h
              rw [if_pos]; · rfl
              exact ⟨t1.1, t1.2, by rw [t2] at hgb'; simpa using hgb'.symm, (nsp b).mp t3,
                (nctx b).mp t4, by rw [← hxo']; simpa using t5⟩
            · rename_i t5
              cases Result.ok_injective h
              rw [if_neg]; · rfl
              rintro ⟨-, -, -, -, -, hx⟩
              rw [← hxo'] at hx; simp_all
          · rename_i t4
            cases Result.ok_injective h
            rw [if_neg]; · rfl
            rintro ⟨-, -, -, -, hc, -⟩
            exact t4 ((nctx b).mpr hc)
        · rename_i t3
          cases Result.ok_injective h
          rw [if_neg]; · rfl
          rintro ⟨-, -, -, hs, -⟩
          exact t3 ((nsp b).mpr hs)
      · rename_i t2
        cases Result.ok_injective h
        rw [if_neg]; · rfl
        rintro ⟨-, -, hb, -⟩
        have : gb = false := by simpa using t2
        rw [this] at hgb'; simp at hgb'; omega
    · rename_i t1
      cases Result.ok_injective h
      rw [if_neg]; · rfl
      rintro ⟨hd, hp, -⟩
      apply t1
      simp [hd, hp]
  case Store r b off =>
    simp only [mach_verify.cert.Fx.xe_access] at h
    simp only [xeB]
    obtain ⟨g, hg, h⟩ := (bind_eq_ok _ _ _).mp h
    have hg' := is_gpr_ok hg
    split at h
    · rename_i t1
      obtain ⟨gb, hgb, h⟩ := (bind_eq_ok _ _ _).mp h
      have hgb' := is_gpr_ok hgb
      split at h
      · rename_i t2
        split at h
        · rename_i t3
          split at h
          · rename_i t4
            obtain ⟨sx, hsx, h⟩ := (bind_eq_ok _ _ _).mp h
            have hsx' := sext_bv hsx
            obtain ⟨xo, hxo, h⟩ := (bind_eq_ok _ _ _).mp h
            have hxo' := xe_off_ok hxo
            have hsv : sx.val = (off.bv.signExtend 64).toNat := by rw [← hsx']; rfl
            rw [hsv] at hxo'
            split at h
            · rename_i t5
              cases Result.ok_injective h
              rw [if_pos]; · rfl
              exact ⟨by rw [t1] at hg'; simpa using hg'.symm, by rw [t2] at hgb'; simpa using hgb'.symm,
                (nsp b).mp t3, (nctx b).mp t4, by rw [← hxo']; simpa using t5⟩
            · rename_i t5
              cases Result.ok_injective h
              rw [if_neg]; · rfl
              rintro ⟨-, -, -, -, hx⟩
              rw [← hxo'] at hx; simp_all
          · rename_i t4
            cases Result.ok_injective h
            rw [if_neg]; · rfl
            rintro ⟨-, -, -, hc, -⟩
            exact t4 ((nctx b).mpr hc)
        · rename_i t3
          cases Result.ok_injective h
          rw [if_neg]; · rfl
          rintro ⟨-, -, hs, -⟩
          exact t3 ((nsp b).mpr hs)
      · rename_i t2
        cases Result.ok_injective h
        rw [if_neg]; · rfl
        rintro ⟨-, hb, -⟩
        have : gb = false := by simpa using t2
        rw [this] at hgb'; simp at hgb'; omega
    · rename_i t1
      cases Result.ok_injective h
      rw [if_neg]; · rfl
      rintro ⟨hr, -⟩
      have : g = false := by simpa using t1
      rw [this] at hg'; simp at hg'; omega
  all_goals (simp only [mach_verify.cert.Fx.xe_access] at h; cases Result.ok_injective h; rfl)

theorem moves_ok_loop_ok (ar : ArchRel x.a arch) {fr tt : Usize} :
    ∀ n (i : Usize) (ok1 r : Bool), tt.val - i.val = n →
      mach_verify.cert.Fx.moves_ok_loop x.a x.f x.mf.id x.mf.mod_atom x.mf.fun_atom x.mf.arity
        x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels x.mf.ops
        x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims x.frame
        x.save x.label_at x.block_row x.cert fr tt i ok1 = .ok r →
      r = (ok1 && (List.range (tt.val - i.val)).all
        (fun k => moveAtB arch x.frame.val x.save.val x.mf.ops.val fr.val (i.val + k))) := by
  intro n
  induction n with
  | zero =>
    intro i ok1 r hn h
    rw [mach_verify.cert.Fx.moves_ok_loop] at h
    split at h
    · split at h
      · rename_i _ hi; have : i.val < tt.val := (UScalar.lt_equiv _ _).mp hi
        omega
      · have e := (Result.ok_injective h).symm; rw [e, hn]; simp
    · have e := (Result.ok_injective h).symm; rw [e]; simp_all
  | succ n ih =>
    intro i ok1 r hn h
    rw [mach_verify.cert.Fx.moves_ok_loop] at h
    split at h
    · rename_i hok
      split at h
      · rename_i hi
        obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨hil, hmo'⟩ := vidx_ok _ _ _ hmo
        obtain ⟨oxe, hoxe, h⟩ := (bind_eq_ok _ _ _).mp h
        have hoxe' := xe_access_ok (x := x) ar hoxe
        obtain ⟨xe, hxe, h⟩ := (bind_eq_ok _ _ _).mp h
        -- `xe`: an access right after the load of its base, inside the run.
        have hxe' : xe = (match xeB arch mo with
            | some p => decide (fr.val < i.val) &&
                (match x.mf.ops.val[i.val - 1]? with
                 | some q => decide (xptrB arch q = some p)
                 | none => false)
            | none => false) := by
          cases oxe with
          | none =>
            simp only [Option.map_none] at hoxe'
            rw [← hoxe']
            exact (Result.ok_injective hxe).symm
          | some base =>
            simp only [Option.map_some] at hoxe'
            rw [← hoxe']
            simp only at hxe ⊢
            split at hxe
            · rename_i hgt
              have hgt' : fr.val < i.val := (UScalar.lt_equiv _ _).mp hgt
              obtain ⟨i11, hi11, hxe⟩ := (bind_eq_ok _ _ _).mp hxe
              have hi11v := (usub_val hi11).2
              obtain ⟨mq, hmq, hxe⟩ := (bind_eq_ok _ _ _).mp hxe
              obtain ⟨hql, hmq'⟩ := vidx_ok _ _ _ hmq
              obtain ⟨o1, ho1, hxe⟩ := (bind_eq_ok _ _ _).mp hxe
              have ho1' := xptr_load_ok (x := x) ar ho1
              have heq := opt_eq_u8 hxe
              have e1 : (1#usize : Usize).val = 1 := rfl
              rw [e1] at hi11v
              have hq : x.mf.ops.val[i.val - 1]? = some mq := by
                rw [← hi11v, List.getElem?_eq_getElem hql, ← hmq']
              simp only [decide_eq_true_eq.mpr hgt', Bool.true_and, hq, heq]
              rw [← ho1']
              cases o1 <;> simp [UScalar.eq_equiv]
            · rename_i hgt
              have hgt' : ¬ fr.val < i.val := fun q => hgt ((UScalar.lt_equiv _ _).mpr q)
              rw [← Result.ok_injective hxe]
              simp [hgt']
        obtain ⟨bm, hbm, h⟩ := (bind_eq_ok _ _ _).mp h
        have hbm' : mach_verify.cert.Fx.move_ok x mo = ok bm := hbm
        have hm := move_ok_ok ar hbm'
        obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
        have hok2' : ok2 = (ok1 && (bm || (xptrB arch mo).isSome || xe)) := by
          split at hok2
          · rename_i t
            have e : ok2 = ok1 := by
              first | exact (Result.ok_injective hok2).symm | exact hok2.symm | exact hok2
            rw [e, t]; simp
          · rename_i t
            obtain ⟨o1, ho1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            have ho1' := xptr_load_ok (x := x) ar ho1
            have tb : bm = false := by simpa using t
            rw [tb, ← ho1']
            cases o1 with
            | some _ =>
              have e : ok2 = ok1 := by
                simp at hok2
                first | exact (Result.ok_injective hok2).symm | exact hok2.symm | exact hok2
              rw [e]; simp
            | none =>
              cases xe
              · have e : ok2 = false := by
                  simp [core.option.Option.is_some] at hok2
                  first | exact (Result.ok_injective hok2).symm | exact hok2.symm | exact hok2
                rw [e]; simp
              · have e : ok2 = ok1 := by
                  simp [core.option.Option.is_some] at hok2
                  first | exact (Result.ok_injective hok2).symm | exact hok2.symm | exact hok2
                rw [e]; simp
        obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        have hi2v := add1_ok _ _ hi2
        have r' := ih i2 ok2 r (by omega) h
        rw [r', hi2v, hn, List.range_succ_eq_map, List.all_cons, List.all_map]
        have head : moveAtB arch x.frame.val x.save.val x.mf.ops.val fr.val (i.val + 0) =
            (bm || (xptrB arch mo).isSome || xe) := by
          rw [hm, hxe']
          simp only [moveAtB, Nat.add_zero, List.getElem?_eq_getElem hil, ← hmo']
          rfl
        rw [head, hok2']
        have tail : ((List.range n).all
            ((fun k => moveAtB arch x.frame.val x.save.val x.mf.ops.val fr.val (i.val + k)) ∘ Nat.succ)) =
            (List.range (tt.val - (i.val + 1))).all
              (fun k => moveAtB arch x.frame.val x.save.val x.mf.ops.val fr.val (i.val + 1 + k)) := by
          rw [show tt.val - (i.val + 1) = n by omega]
          congr 1
          funext k
          simp only [Function.comp, Nat.add_succ, Nat.succ_add]
        rw [tail]
        cases ok1 <;> simp
      · rename_i hi
        have : ¬ i.val < tt.val := fun q => hi ((UScalar.lt_equiv _ _).mpr q)
        omega
    · rename_i hok
      have e := (Result.ok_injective h).symm; rw [e]
      have : ok1 = false := by simpa using hok
      rw [this]; simp

theorem moves_ok_ok (ar : ArchRel x.a arch) {a b : Usize} {r : Bool}
    (h : mach_verify.cert.Fx.moves_ok x a b = .ok r) :
    r = (absFx x arch).movesOk a.val b.val := by
  unfold mach_verify.cert.Fx.moves_ok at h
  dsimp only at h
  have := moves_ok_loop_ok ar _ a _ r rfl h
  rw [this]
  show _ = movesOkB arch x.frame.val x.save.val x.mf.ops.val a.val b.val
  unfold movesOkB
  congr 1

theorem apart_ok {o o2 : U64} {b : Bool} (h : mach_verify.cert.apart o o2 = .ok b) :
    b = apart o.bv o2.bv := by
  unfold mach_verify.cert.apart at h
  obtain ⟨m, hm, h⟩ := (bind_eq_ok _ _ _).mp h
  have hmv := (usub_val hm).2
  rw [u64_max_val] at hmv
  have e8 : (8#u64 : U64).val = 8 := rfl
  rw [e8] at hmv
  have ho := o.hBounds
  have ho2 := o2.hBounds
  simp only [UScalarTy.U64_numBits_eq] at ho ho2
  unfold apart
  have tv : ∀ u : U64, u.bv.toNat = u.val := fun _ => rfl
  rw [tv, tv]
  split at h
  · rename_i c1
    have c1' := (UScalar.le_equiv _ _).mp c1
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi1v := (uadd_val hi1).1
    rw [e8] at hi1v
    split at h
    · rename_i c2
      have c2' := (UScalar.le_equiv _ _).mp c2
      have e := (Result.ok_injective h).symm; rw [e]
      symm; simp only [decide_eq_true_eq]; omega
    · rename_i c2
      have c2' : ¬ i1.val ≤ o2.val := fun q => c2 ((UScalar.le_equiv _ _).mpr q)
      split at h
      · rename_i c3
        have c3' := (UScalar.le_equiv _ _).mp c3
        obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        have hi2v := (uadd_val hi2).1
        rw [e8] at hi2v
        have e := (Result.ok_injective h).symm; rw [e]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, UScalar.le_equiv]
        omega
      · rename_i c3
        have c3' : ¬ o2.val ≤ m.val := fun q => c3 ((UScalar.le_equiv _ _).mpr q)
        have e := (Result.ok_injective h).symm; rw [e]
        symm; simp only [decide_eq_false_iff_not]; omega
  · rename_i c1
    have c1' : ¬ o.val ≤ m.val := fun q => c1 ((UScalar.le_equiv _ _).mpr q)
    split at h
    · rename_i c3
      have c3' := (UScalar.le_equiv _ _).mp c3
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi2v := (uadd_val hi2).1
      rw [e8] at hi2v
      have e := (Result.ok_injective h).symm; rw [e]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, UScalar.le_equiv]
      omega
    · rename_i c3
      have c3' : ¬ o2.val ≤ m.val := fun q => c3 ((UScalar.le_equiv _ _).mpr q)
      have e := (Result.ok_injective h).symm; rw [e]
      symm; simp only [decide_eq_false_iff_not]; omega

theorem u8_eq_iff {p q : U8} : p = q ↔ p.val = q.val := UScalar.eq_equiv p q
theorem u64_eq_iff {p q : U64} : p = q ↔ p.bv = q.bv := by
  rw [UScalar.eq_equiv]
  exact ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by show p.bv.toNat = q.bv.toNat; rw [h]⟩

theorem back_ok {a : RArch} (ar : ArchRel a arch) {op : mach.MachOp} {l s : RSrc}
    (h : mach_verify.cert.back a op l = .ok s) :
    srcAbs s = BeamcProofs.Sim.F0.back arch op (srcAbs l) := by
  have hsp := ar.sp
  have hctx := ar.ctx
  cases op
  case MovRR d sr =>
    cases l <;> simp only [mach_verify.cert.back] at h
    case Reg r =>
      split at h
      · rename_i e
        have e' := (Result.ok_injective h).symm; subst e'
        have : d.val = r.val := u8_eq_iff.mp e
        simp [srcAbs, BeamcProofs.Sim.F0.back, this]
      · rename_i e
        have e' := (Result.ok_injective h).symm; subst e'
        have : d.val ≠ r.val := fun q => e (u8_eq_iff.mpr q)
        simp [srcAbs, BeamcProofs.Sim.F0.back, this]
    all_goals (have e' := (Result.ok_injective h).symm; subst e'; rfl)
  case MovRI d imm =>
    cases l <;> simp only [mach_verify.cert.back] at h
    case Reg r =>
      split at h
      · rename_i e
        have e' := (Result.ok_injective h).symm; subst e'
        have : d.val = r.val := u8_eq_iff.mp e
        simp [srcAbs, BeamcProofs.Sim.F0.back, this]
      · rename_i e
        have e' := (Result.ok_injective h).symm; subst e'
        have : d.val ≠ r.val := fun q => e (u8_eq_iff.mpr q)
        simp [srcAbs, BeamcProofs.Sim.F0.back, this]
    all_goals (have e' := (Result.ok_injective h).symm; subst e'; rfl)
  case Load d base off =>
    cases l <;> simp only [mach_verify.cert.back] at h
    case Reg r =>
      split at h
      · rename_i e
        have hdr : d.val = r.val := u8_eq_iff.mp e
        split at h
        · rename_i eb
          have hb : base.val = arch.spReg := by rw [← hsp]; exact u8_eq_iff.mp eb
          obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
          have hiv := sext_bv hi
          have e' := (Result.ok_injective h).symm; subst e'
          simp [srcAbs, BeamcProofs.Sim.F0.back, hdr, hb, hiv]
        · rename_i eb
          have hb : base.val ≠ arch.spReg := fun q => eb (u8_eq_iff.mpr (by rw [q, hsp]))
          split at h
          · rename_i ec
            have hc : base.val = arch.ctxReg := by rw [← hctx]; exact u8_eq_iff.mp ec
            have hcs : ¬ arch.ctxReg = arch.spReg := by rw [← hc]; exact hb
            obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
            have hiv := sext_bv hi
            have e' := (Result.ok_injective h).symm; subst e'
            simp [srcAbs, BeamcProofs.Sim.F0.back, hdr, hb, hc, hiv, hcs]
          · rename_i ec
            have hc : base.val ≠ arch.ctxReg := fun q => ec (u8_eq_iff.mpr (by rw [q, hctx]))
            obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
            have hiv := sext_bv hi
            have e' := (Result.ok_injective h).symm; subst e'
            simp [srcAbs, BeamcProofs.Sim.F0.back, hdr, hb, hc, hiv]
      · rename_i e
        have e' := (Result.ok_injective h).symm; subst e'
        have : d.val ≠ r.val := fun q => e (u8_eq_iff.mpr q)
        simp [srcAbs, BeamcProofs.Sim.F0.back, this]
    all_goals (have e' := (Result.ok_injective h).symm; subst e'; rfl)
  case Store sr base off =>
    cases l <;> simp only [mach_verify.cert.back] at h
    case Slot o =>
      split at h
      · rename_i eb
        have hb : base.val = arch.spReg := by rw [← hsp]; exact u8_eq_iff.mp eb
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have hiv := sext_bv hi
        split at h
        · rename_i eo
          have e' := (Result.ok_injective h).symm; subst e'
          have : o.bv = off.bv.signExtend 64 := by rw [← hiv]; exact u64_eq_iff.mp eo
          simp [srcAbs, BeamcProofs.Sim.F0.back, hb, this]
        · rename_i eo
          have hne : o.bv ≠ off.bv.signExtend 64 := fun q => eo (u64_eq_iff.mpr (by rw [q, hiv]))
          obtain ⟨ap, hap, h⟩ := (bind_eq_ok _ _ _).mp h
          have hap' := apart_ok hap
          rw [hiv] at hap'
          split at h
          · rename_i t
            have e' := (Result.ok_injective h).symm; subst e'
            simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hne, ← hap', t]
          · rename_i t
            have e' := (Result.ok_injective h).symm; subst e'
            have : ap = false := by simpa using t
            simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hne, ← hap', this]
      · rename_i eb
        have hb : base.val ≠ arch.spReg := fun q => eb (u8_eq_iff.mpr (by rw [q, hsp]))
        have e' := (Result.ok_injective h).symm; subst e'
        simp [srcAbs, BeamcProofs.Sim.F0.back, hb]
    case Ctxw o =>
      split at h
      · rename_i eb
        have hb : base.val ≠ arch.ctxReg := fun q =>
          bne_iff_ne.mp eb (u8_eq_iff.mpr (by rw [q, hctx]))
        have e' := (Result.ok_injective h).symm; subst e'
        simp [srcAbs, BeamcProofs.Sim.F0.back, hb]
      · rename_i eb
        have hb : base.val = arch.ctxReg := by
          rw [← hctx]; simpa [bne_iff_ne, u8_eq_iff] using eb
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        have hiv := sext_bv hi
        split at h
        · rename_i eo
          have e' := (Result.ok_injective h).symm; subst e'
          have : o.bv = off.bv.signExtend 64 := by rw [← hiv]; exact u64_eq_iff.mp eo
          simp [srcAbs, BeamcProofs.Sim.F0.back, hb, this]
        · rename_i eo
          have hne : o.bv ≠ off.bv.signExtend 64 := fun q => eo (u64_eq_iff.mpr (by rw [q, hiv]))
          obtain ⟨ap, hap, h⟩ := (bind_eq_ok _ _ _).mp h
          have hap' := apart_ok hap
          rw [hiv] at hap'
          split at h
          · rename_i t
            have e' := (Result.ok_injective h).symm; subst e'
            simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hne, ← hap', t]
          · rename_i t
            have e' := (Result.ok_injective h).symm; subst e'
            have : ap = false := by simpa using t
            simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hne, ← hap', this]
    case Xw o =>
      split at h
      · rename_i eb
        have hb : base.val = arch.spReg := by rw [← hsp]; exact u8_eq_iff.mp eb
        have e' := (Result.ok_injective h).symm; subst e'
        simp [srcAbs, BeamcProofs.Sim.F0.back, hb]
      · rename_i eb
        have hb : base.val ≠ arch.spReg := fun q => eb (u8_eq_iff.mpr (by rw [q, hsp]))
        split at h
        · rename_i ec
          have hc : base.val = arch.ctxReg := by rw [← hctx]; exact u8_eq_iff.mp ec
          have e' := (Result.ok_injective h).symm; subst e'
          simp [srcAbs, BeamcProofs.Sim.F0.back, hc]
        · rename_i ec
          have hc : base.val ≠ arch.ctxReg := fun q => ec (u8_eq_iff.mpr (by rw [q, hctx]))
          obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
          have hiv := sext_bv hi
          split at h
          · rename_i eo
            have e' := (Result.ok_injective h).symm; subst e'
            have : o.bv = off.bv.signExtend 64 := by rw [← hiv]; exact u64_eq_iff.mp eo
            simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hc, this]
          · rename_i eo
            have hne : o.bv ≠ off.bv.signExtend 64 := fun q => eo (u64_eq_iff.mpr (by rw [q, hiv]))
            obtain ⟨ap, hap, h⟩ := (bind_eq_ok _ _ _).mp h
            have hap' := apart_ok hap
            rw [hiv] at hap'
            split at h
            · rename_i t
              have e' := (Result.ok_injective h).symm; subst e'
              simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hc, hne, ← hap', t]
            · rename_i t
              have e' := (Result.ok_injective h).symm; subst e'
              have : ap = false := by simpa using t
              simp [srcAbs, BeamcProofs.Sim.F0.back, hb, hc, hne, ← hap', this]
    all_goals (have e' := (Result.ok_injective h).symm; subst e'; rfl)
  all_goals
    simp only [mach_verify.cert.back] at h
    have e' := (Result.ok_injective h).symm; subst e'
    first | (cases s <;> rfl) | (cases l <;> rfl)

theorem moves_src_loop_ok {a : RArch} (ar : ArchRel a arch) {ops : Slice mach.MachOp} {fr : Usize} :
    ∀ n (i : Usize) (l r : RSrc), i.val - fr.val = n →
      mach_verify.cert.moves_src_loop a ops fr l i = .ok r →
      srcAbs r = (seg ops.val fr.val i.val).foldr (BeamcProofs.Sim.F0.back arch) (srcAbs l) := by
  intro n
  induction n with
  | zero =>
    intro i l r hn h
    rw [mach_verify.cert.moves_src_loop] at h
    split at h
    · rename_i hgt; have : fr.val < i.val := (UScalar.lt_equiv _ _).mp hgt
      omega
    · have e := (Result.ok_injective h).symm; subst e
      simp [seg, show i.val - fr.val = 0 by omega]
  | succ n ih =>
    intro i l r hn h
    rw [mach_verify.cert.moves_src_loop] at h
    split at h
    · rename_i hgt
      have hgt' : fr.val < i.val := (UScalar.lt_equiv _ _).mp hgt
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi1v := (usub_val hi1).2
      have e1 : (1#usize : Usize).val = 1 := rfl
      rw [e1] at hi1v
      obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hml, hmo'⟩ := sidx_ok _ _ _ hmo
      obtain ⟨s1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hb := back_ok ar hs1
      have r' := ih i1 s1 r (by omega) h
      rw [r', hb, hmo']
      have split_seg : seg ops.val fr.val i.val =
          seg ops.val fr.val i1.val ++ [ops.val[i1.val]] := by
        unfold seg
        rw [show i.val - fr.val = (i1.val - fr.val) + 1 by omega, List.take_succ]
        congr 1
        rw [List.getElem?_drop, show fr.val + (i1.val - fr.val) = i1.val by omega,
          List.getElem?_eq_getElem hml]
        rfl
      rw [split_seg, List.foldr_append]
      rfl
    · rename_i hgt
      have : ¬ fr.val < i.val := fun q => hgt ((UScalar.lt_equiv _ _).mpr q)
      omega

theorem u64_bv_ofNat (u : U64) : u.bv = BitVec.ofNat 64 u.val := by
  apply BitVec.eq_of_toNat_eq
  show u.bv.toNat = (BitVec.ofNat 64 u.bv.toNat).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt u.bv.isLt]

theorem x_src_ok {j : Usize} {s : RSrc} (h : mach_verify.cert.x_src j = .ok s) :
    srcAbs s = xSrcM j.val := by
  unfold mach_verify.cert.x_src at h
  unfold xSrcM
  have e16 : (BeamcCore.MachVerify.abi.CTX_X_REG_COUNT).val = 16 := by
    simp [BeamcCore.MachVerify.abi.CTX_X_REG_COUNT]
  have e256 : (BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS).val = 256 := by
    simp [BeamcCore.MachVerify.abi.CTX_X_MAX_ARGS]
  split at h
  · rename_i hj
    have hj' : j.val < 16 := by rw [← e16]; exact (UScalar.lt_equiv _ _).mp hj
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv : i.val = 104 := by
      rw [lift_ok hi, IScalar.hcast_val_eq]
      simp [BeamcCore.MachVerify.abi.CTX_OFF_X_REGS]
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi1v : i1.val = j.val := by
      rw [lift_ok hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e8 : (8#u64 : U64).val = 8 := rfl
    obtain ⟨z, hz, hzv⟩ := BeamcProofs.umul_ok (8#u64 : U64) i1
      (by rw [e8, hi1v]; scalar_tac)
    rw [hz] at hi2
    have hzi := Result.ok_injective hi2
    have hi2v : i2.val = 8 * j.val := by rw [← hzi, hzv, e8, hi1v]
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v := (uadd_val hi3).1
    cases Result.ok_injective h
    rw [if_pos hj']
    simp only [srcAbs]
    rw [u64_bv_ofNat]
    congr 2
    rw [hi3v, hiv, hi2v]
  · rename_i hj
    have hj' : ¬ j.val < 16 := fun q => hj ((UScalar.lt_equiv _ _).mpr (by rw [e16]; exact q))
    rw [if_neg hj']
    split at h
    · rename_i hk
      have hk' : j.val < 256 := by rw [← e256]; exact (UScalar.lt_equiv _ _).mp hk
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      have hiv := (usub_val hi).2
      rw [e16] at hiv
      obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi1v : i1.val = i.val := by
        rw [lift_ok hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
      have e8 : (8#u64 : U64).val = 8 := rfl
      obtain ⟨z, hz, hzv⟩ := BeamcProofs.umul_ok (8#u64 : U64) i1
        (by rw [e8, hi1v, hiv]; scalar_tac)
      rw [hz] at hi2
      have hzi := Result.ok_injective hi2
      have hi2v : i2.val = 8 * (j.val - 16) := by rw [← hzi, hzv, e8, hi1v, hiv]
      cases Result.ok_injective h
      rw [if_pos hk']
      simp only [srcAbs]
      rw [u64_bv_ofNat, hi2v]
    · rename_i hk
      have hk' : ¬ j.val < 256 := fun q => hk ((UScalar.lt_equiv _ _).mpr (by rw [e256]; exact q))
      cases Result.ok_injective h
      rw [if_neg hk']; rfl

theorem arg_src_ok (ar : ArchRel x.a arch) {j : Usize} {s : RSrc}
    (h : mach_verify.cert.arg_src x.a j = .ok s) : srcAbs s = argSrcM arch j.val := by
  unfold mach_verify.cert.arg_src at h
  unfold argSrcM
  have hargs : arch.cArgs = x.a.c_args.val.map (·.val) := ar.cArgs.symm
  dsimp only at h
  split at h
  · rename_i hlt
    have hlt' : j.val < x.a.c_args.val.length := by
      have := (UScalar.lt_equiv _ _).mp hlt; simpa [alloc.vec.Vec.len] using this
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, hr'⟩ := vidx_ok _ _ _ hr
    cases Result.ok_injective h
    rw [hargs, List.getElem?_map, List.getElem?_eq_getElem hlt']
    simp only [Option.map_some, srcAbs]
    rw [hr']
  · rename_i hge
    have hge' : x.a.c_args.val.length ≤ j.val := by
      have := hge; simp [alloc.vec.Vec.len, UScalar.lt_equiv] at this; omega
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have hiv := (usub_val hi).2
    rw [hargs, List.getElem?_map, List.getElem?_eq_none hge']
    simp only [Option.map_none, List.length_map]
    rw [x_src_ok h, hiv]
    simp [alloc.vec.Vec.len]

theorem srcAbs_inj {a b : RSrc} (h : srcAbs a = srcAbs b) : a = b := by
  cases a <;> cases b <;> simp only [srcAbs, reduceCtorEq] at h
  all_goals first
    | rfl
    | (congr 1; injection h with h; first
        | exact UScalar.eq_of_val_eq h
        | exact u64_eq_iff.mpr h)

open Classical in
theorem src_eq_gen_ok {a b : RSrc} {r : Bool}
    (h : mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq a b = .ok r) : r = decide (a = b) := by
  cases a <;> cases b <;>
    simp_all [mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq,
      mach_verify.cert.Src.read_discriminant, core.cmp.impls.PartialEqU8.eq,
      core.cmp.impls.PartialEqU64.eq, lift]

theorem src_ne_none_ok {p : RSrc} {b : Bool}
    (h : core.cmp.PartialEq.ne.trait_default mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc p
      mach_verify.cert.Src.None = .ok b) : b = decide (srcAbs p ≠ .none) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  cases p <;>
    simp_all [mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc,
      mach_verify.cert.Src.Insts.CoreCmpPartialEqSrc.eq, mach_verify.cert.Src.read_discriminant,
      srcAbs, lift]
  all_goals first | (subst_vars; rfl) | (rw [← Result.ok_injective h]; simp_all) | skip

theorem msrc_ok (ar : ArchRel x.a arch) {a b : Usize} {l s : RSrc}
    (h : mach_verify.cert.Fx.msrc x a b l = .ok s) :
    srcAbs s = (absFx x arch).msrc a.val b.val (srcAbs l) := by
  unfold mach_verify.cert.Fx.msrc mach_verify.cert.moves_src at h
  dsimp only at h
  rw [moves_src_loop_ok ar _ b l s rfl h]
  simp only [BeamcProofs.Ssa.deref_val]
  rfl

/-! ## Row loops (P2): `check_row`'s location and flow loops -/

/-- `check_row`'s first loop (the row's locations), on `x`'s fields. -/
abbrev locsLoop (x : RFx) (ls : alloc.vec.Vec RLoc) (j : Usize) (ok1 : Bool) : Result Bool :=
  mach_verify.cert.check_row_loop0 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
    x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom
    x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
    x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
    x.frame x.save x.label_at x.block_row x.cert ls j ok1

theorem locs_loop_ok (ar : ArchRel x.a arch) {ls : alloc.vec.Vec RLoc} :
    ∀ n (j : Usize) (ok1 r : Bool), ls.val.length - j.val = n →
      locsLoop x ls j ok1 = .ok r →
      r = (ok1 && (List.range (ls.val.length - j.val)).all
        (fun t => rowLocOk (absFx x arch) (ls.val.map locAbs) (j.val + t))) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 r hn h
    unfold locsLoop at h
    rw [mach_verify.cert.check_row_loop0] at h
    split at h
    · rename_i hj; have : j.val < ls.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega
    · have e := (Result.ok_injective h).symm; rw [e, hn]; simp
  | succ n ih =>
    intro j ok1 r hn h
    unfold locsLoop at h
    rw [mach_verify.cert.check_row_loop0] at h
    split at h
    · rename_i hj
      have hj' : j.val < ls.val.length := by simpa [alloc.vec.Vec.len] using hj
      obtain ⟨le, hle, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hle'⟩ := vidx_ok _ _ _ hle
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      have hb' : mach_verify.cert.loc_ok x le.loc = ok b := hb
      have hbv := loc_ok_ok ar hb'
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 r (by omega) h
      rw [r', hj1v, hn, List.range_succ_eq_map, List.all_cons, List.all_map]
      have tail : ((List.range n).all
          ((fun t => rowLocOk (absFx x arch) (ls.val.map locAbs) (j.val + t)) ∘ Nat.succ)) =
          (List.range (ls.val.length - (j.val + 1))).all
            (fun t => rowLocOk (absFx x arch) (ls.val.map locAbs) (j.val + 1 + t)) := by
        rw [show ls.val.length - (j.val + 1) = n by omega]
        congr 1
        funext t
        simp only [Function.comp, Nat.add_succ, Nat.succ_add]
      rw [tail]
      -- the head: `ok2 = ok1 && rowLocOk j`
      have head : ok2 = (ok1 && rowLocOk (absFx x arch) (ls.val.map locAbs) (j.val + 0)) := by
        unfold rowLocOk
        rw [Nat.add_zero, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, ← hle']
        simp only [locAbs]
        rw [← hbv]
        split at hok2
        · rename_i tb
          rw [tb]
          split at hok2
          · rename_i hpos
            have hpos' : 0 < j.val := (UScalar.lt_equiv _ _).mp hpos
            obtain ⟨jm, hjm, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            have hjmv := (usub_val hjm).2
            have e1 : (1#usize : Usize).val = 1 := rfl
            rw [e1] at hjmv
            obtain ⟨le1, hle1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
            obtain ⟨hl1, hle1'⟩ := vidx_ok _ _ _ hle1
            obtain ⟨j', hj'eq⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
            rw [hj'eq]
            simp only [Bool.true_and]
            have hprev : (ls.val.map locAbs)[j']? = some (locAbs le1) := by
              rw [List.getElem?_map, show j' = jm.val by omega, List.getElem?_eq_getElem hl1, hle1']
              rfl
            rw [hprev]
            simp only [locAbs]
            split at hok2
            · rename_i hge
              have hge' := (UScalar.le_equiv _ _).mp hge
              have e := (Result.ok_injective hok2).symm; rw [e]
              simp [show ¬ le1.id.val < le.id.val by omega]
            · rename_i hge
              have hge' : ¬ le.id.val ≤ le1.id.val := fun q => hge ((UScalar.le_equiv _ _).mpr q)
              have e := (Result.ok_injective hok2).symm; rw [e]
              simp [show le1.id.val < le.id.val by omega]
          · rename_i hpos
            have hz : j.val = 0 := by
              have : ¬ 0 < j.val := fun q => hpos ((UScalar.lt_equiv _ _).mpr q)
              omega
            have e := (Result.ok_injective hok2).symm; rw [e, hz]
            simp
        · rename_i tb
          have e := (Result.ok_injective hok2).symm; rw [e]
          have : b = false := by simpa using tb
          rw [this]; simp
      rw [head]
      simp [Bool.and_assoc]
    · rename_i hj; have : ¬ j.val < ls.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega

theorem loc_isSome_ok (asc : RowsAscending x) {i : Usize} {id : U32} {o : Option RVLoc}
    (h : mach_verify.cert.Fx.loc x i id = .ok o) :
    (core.option.Option.is_none o) = !((absFx x arch).loc i.val id).isSome := by
  have := loc_ok' (arch := arch) asc h
  rw [← this]
  cases o <;> rfl

theorem all_located_loop_ok (asc : RowsAscending x) {i : Usize} {vs : Slice ssa.ValId} :
    ∀ n (j : Usize) (ok1 r : Bool), vs.val.length - j.val = n →
      mach_verify.cert.all_located_loop x i vs j ok1 = .ok r →
      r = (ok1 && (vs.val.drop j.val).all (fun v => ((absFx x arch).loc i.val v).isSome)) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 r hn h
    rw [mach_verify.cert.all_located_loop] at h
    split at h
    · rename_i hj; have : j.val < vs.val.length := by simpa [Slice.len] using hj
      omega
    · have e := (Result.ok_injective h).symm; rw [e, List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro j ok1 r hn h
    rw [mach_verify.cert.all_located_loop] at h
    split at h
    · rename_i hj
      have hj' : j.val < vs.val.length := by simpa [Slice.len] using hj
      obtain ⟨vi, hvi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hvi'⟩ := sidx_ok _ _ _ hvi
      obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
      have hon := loc_isSome_ok (arch := arch) asc ho
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 r (by omega) h
      rw [r', hj1v, List.drop_eq_getElem_cons hj', List.all_cons, ← hvi']
      split at hok2
      · rename_i t
        have e := (Result.ok_injective hok2).symm; rw [e]
        rw [hon] at t
        cases hX : ((absFx x arch).loc i.val vs.val[j.val]).isSome <;> simp_all
      · rename_i t
        have e := (Result.ok_injective hok2).symm; rw [e]
        rw [hon] at t
        cases hX : ((absFx x arch).loc i.val vs.val[j.val]).isSome <;> simp_all
    · rename_i hj; have : ¬ j.val < vs.val.length := by simpa [Slice.len] using hj
      omega

theorem all_located_ok (asc : RowsAscending x) {i : Usize} {vs : Slice ssa.ValId} {b : Bool}
    (h : mach_verify.cert.all_located x i vs = .ok b) :
    b = allLocated (absFx x arch) i.val vs.val := by
  unfold mach_verify.cert.all_located at h
  rw [all_located_loop_ok (arch := arch) asc _ 0#usize true b rfl h]
  simp [allLocated]

/-- `check_row`'s second loop (the next row's locations against the instruction's result). -/
abbrev flowLoop (x : RFx) (i : Usize) (dst : Option ssa.ValId) (r2 : RRow) (j : Usize) (ok1 : Bool) :
    Result Bool :=
  mach_verify.cert.check_row_loop1 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
    x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom
    x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
    x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
    x.frame x.save x.label_at x.block_row x.cert i dst r2 j ok1

theorem flow_loop_ok (asc : RowsAscending x) {i : Usize} {dst : Option ssa.ValId} {r2 : RRow} :
    ∀ n (j : Usize) (ok1 r : Bool), r2.loc.val.length - j.val = n →
      flowLoop x i dst r2 j ok1 = .ok r →
      r = (ok1 && ((r2.loc.val.map locAbs).drop j.val).all (fun e =>
        (match dst with
          | some d => decide (d.val = e.id.val)
          | none => false) || ((absFx x arch).loc i.val e.id).isSome)) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 r hn h
    unfold flowLoop at h
    rw [mach_verify.cert.check_row_loop1.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj; have : j.val < r2.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega
    · have e := (Result.ok_injective h).symm
      rw [e, List.drop_eq_nil_of_le (by simp; omega)]; simp
  | succ n ih =>
    intro j ok1 r hn h
    unfold flowLoop at h
    rw [mach_verify.cert.check_row_loop1.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj
      have hj' : j.val < r2.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      obtain ⟨isd, hisd, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 r (by omega) h
      rw [r', hj1v]
      rw [List.drop_eq_getElem_cons (i := j.val) (by simpa using hj'), List.all_cons]
      simp only [List.getElem_map]
      set le := r2.loc.val[j.val] with hle
      have hisd' : isd = (match dst with | some d => decide (d.val = le.id.val) | none => false) := by
        match dst, hisd with
        | none, hisd => exact (Result.ok_injective hisd).symm
        | some d, hisd =>
          dsimp only at hisd ⊢
          obtain ⟨le0, hle0, hisd⟩ := (bind_eq_ok _ _ _).mp hisd
          obtain ⟨_, hle0'⟩ := vidx_ok _ _ _ hle0
          rw [← Result.ok_injective hisd, hle0', ← hle]
          simp [UScalar.eq_equiv]
      have hok2' : ok2 = (ok1 && (isd || ((absFx x arch).loc i.val le.id).isSome)) := by
        split at hok2
        · rename_i t
          have e := (Result.ok_injective hok2).symm; rw [e, t]; simp
        · rename_i t
          obtain ⟨le0, hle0, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨_, hle0'⟩ := vidx_ok _ _ _ hle0
          obtain ⟨o, ho, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          have ho' : mach_verify.cert.Fx.loc x i le0.id = ok o := ho
          have hon := loc_isSome_ok (arch := arch) asc ho'
          rw [hle0', ← hle] at hon
          have tf : isd = false := by simpa using t
          rw [tf]
          split at hok2
          · rename_i t2
            have e := (Result.ok_injective hok2).symm; rw [e]
            rw [hon] at t2
            cases hX : ((absFx x arch).loc i.val le.id).isSome <;> simp_all
          · rename_i t2
            have e := (Result.ok_injective hok2).symm; rw [e]
            rw [hon] at t2
            cases hX : ((absFx x arch).loc i.val le.id).isSome <;> simp_all
      rw [hok2', hisd']
      simp only [locAbs, Bool.and_assoc]
      cases dst <;> rfl
    · rename_i hj; have : ¬ j.val < r2.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega

/-- `check_row`'s third loop (the jump target's first row against the target's parameters). -/
abbrev edgeLoop (x : RFx) (i tb : Usize) (tr : RRow) (j : Usize) (ok1 : Bool) : Result Bool :=
  mach_verify.cert.check_row_loop2 x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
    x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf.id x.mf.mod_atom x.mf.fun_atom
    x.mf.arity x.mf.nparams x.mf.nrets x.mf.frame_size x.mf.saved_csr_mask x.mf.num_labels
    x.mf.ops x.mf.jump_tables x.mf.safepoints x.mf.regalloc x.mf.regalloc_source x.mf.prims
    x.frame x.save x.label_at x.block_row x.cert i tb tr j ok1

theorem edge_loop_ok (asc : RowsAscending x) {i tb : Usize} {tr : RRow} {tblk : ssa.SsaBlock}
    (htb : x.f.blocks.val[tb.val]? = some tblk) :
    ∀ n (j : Usize) (ok1 r : Bool), tr.loc.val.length - j.val = n →
      edgeLoop x i tb tr j ok1 = .ok r →
      r = (ok1 && ((tr.loc.val.map locAbs).drop j.val).all (fun e =>
        tblk.params.val.any (fun q => decide (q.val = e.id.val)) ||
          ((absFx x arch).loc i.val e.id).isSome)) := by
  intro n
  induction n with
  | zero =>
    intro j ok1 r hn h
    unfold edgeLoop at h
    rw [mach_verify.cert.check_row_loop2.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj; have : j.val < tr.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega
    · have e := (Result.ok_injective h).symm
      rw [e, List.drop_eq_nil_of_le (by simp; omega)]; simp
  | succ n ih =>
    intro j ok1 r hn h
    unfold edgeLoop at h
    rw [mach_verify.cert.check_row_loop2.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hj
      have hj' : j.val < tr.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      obtain ⟨le0, hle0, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, hle0'⟩ := vidx_ok _ _ _ hle0
      obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hsbl, hsb'⟩ := vidx_ok _ _ _ hsb
      have hsbt : sb = tblk := by
        rw [hsb']
        rw [List.getElem?_eq_getElem hsbl] at htb
        exact Option.some.inj htb
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      have hb' : b = tblk.params.val.any (fun q => decide (q.val = le0.id.val)) := by
        rw [contains_val_ok hb, hsbt]
        have dv : (alloc.vec.Vec.deref tblk.params).val = tblk.params.val := by
          show (Slice.from tblk.params.val tblk.params.property).val = _
          rw [Slice.from_val]
        rw [dv]
      obtain ⟨ok2, hok2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨j1, hj1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hj1v := add1_ok _ _ hj1
      have r' := ih j1 ok2 r (by omega) h
      rw [r', hj1v]
      rw [List.drop_eq_getElem_cons (i := j.val) (by simpa using hj'), List.all_cons]
      simp only [List.getElem_map]
      set le := tr.loc.val[j.val] with hle
      have hlee : le0 = le := by simpa [hle] using hle0'
      rw [hlee] at hb'
      have hok2' : ok2 = (ok1 && (b || ((absFx x arch).loc i.val le.id).isSome)) := by
        split at hok2
        · rename_i t
          have e := (Result.ok_injective hok2).symm; rw [e, t]; simp
        · rename_i t
          obtain ⟨o, ho, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          have ho' : mach_verify.cert.Fx.loc x i le0.id = ok o := ho
          have hon := loc_isSome_ok (arch := arch) asc ho'
          rw [hlee] at hon
          have tf : b = false := by simpa using t
          rw [tf]
          split at hok2
          · rename_i t2
            have e := (Result.ok_injective hok2).symm; rw [e]
            rw [hon] at t2
            cases hX : ((absFx x arch).loc i.val le.id).isSome <;> simp_all
          · rename_i t2
            have e := (Result.ok_injective hok2).symm; rw [e]
            rw [hon] at t2
            cases hX : ((absFx x arch).loc i.val le.id).isSome <;> simp_all
      rw [hok2', hb']
      simp only [locAbs, Bool.and_assoc]
      all_goals (first | rfl | simp)
    · rename_i hj; have : ¬ j.val < tr.loc.val.length := by simpa [alloc.vec.Vec.len] using hj
      omega

/-- `check_block`'s loop over the block's rows `k ..= n` (`bad` the first rejection seen). -/
abbrev blockLoop (x : RFx) (prog : BeamcCore.Mach.lower_rt.LowProgram) (b n k : Usize) (bad : Bool)
    (why : U16) (row : U32) : Result (Bool × U16 × U32) :=
  mach_verify.cert.check_block_loop x.a x.f.id x.f.mod_atom x.f.fun_atom x.f.arity x.f.conv
    x.f.param_types x.f.ret_types x.f.blocks x.f.val_types x.mf x.frame x.save x.label_at
    x.block_row x.cert prog b n k bad why row

/-- **`check_block`'s loop**: ending with no rejection, every row `k' ∈ [k, n]` of the block
passed `check_row` at row `block_row[b] + k'`. -/
theorem block_loop_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {b n : Usize} :
    ∀ m (k : Usize) (why : U16) (row : U32) (res : Bool × U16 × U32), n.val + 1 - k.val = m →
      blockLoop x prog b n k false why row = .ok res → res.1 = false →
      ∀ k' : Nat, k.val ≤ k' → k' ≤ n.val →
        ∃ base : U32, x.block_row.val[b.val]? = some base ∧
          ∃ (kk ii : Usize), kk.val = k' ∧ ii.val = base.val + k' ∧
            mach_verify.cert.check_row x prog b kk ii = .ok (.Ok ()) := by
  intro m
  induction m with
  | zero =>
    intro k why row res hm h hres k' hk1 hk2
    omega
  | succ m ih =>
    intro k why row res hm h hres k' hk1 hk2
    unfold blockLoop at h
    rw [mach_verify.cert.check_block_loop.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hkn
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨hbl, hi5'⟩ := vidx_ok _ _ _ hi5
      simp only [lift, bind_ok] at h
      obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
      have hi7v := (uadd_val hi7).1
      obtain ⟨cr, hcr, h⟩ := (bind_eq_ok _ _ _).mp h
      have hcr' : mach_verify.cert.check_row x prog b k i7 = .ok cr := hcr
      obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨bad1, why1, row1⟩ := st
      try simp only at h
      obtain ⟨k1, hk1', h⟩ := (bind_eq_ok _ _ _).mp h
      have hk1v := add1_ok _ _ hk1'
      have hbase : x.block_row.val[b.val]? = some i5 := by
        rw [List.getElem?_eq_getElem hbl, hi5']
      have hcast : (UScalar.cast .Usize i5).val = i5.val := U32.cast_Usize_val_eq i5
      cases cr with
      | Ok u =>
        cases u
        have e := Result.ok_injective hst
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        by_cases hkk : k' = k.val
        · subst hkk
          exact ⟨i5, hbase, k, i7, rfl, by rw [hi7v, hcast], hcr'⟩
        · exact ih k1 why row res (by omega) h hres k' (by omega) hk2
      | Err w =>
        try simp only [bind_ok, lift] at hst
        have e := Result.ok_injective hst
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        -- a rejection makes the remaining loop return `bad = true`
        have hm' : n.val + 1 - k1.val = m := by omega
        clear ih
        cases m with
        | zero =>
          rw [mach_verify.cert.check_block_loop.eq_def] at h
          try dsimp only at h
          split at h
          · rename_i hk; have : k1.val ≤ n.val := by simpa using hk
            omega
          · have e := Result.ok_injective h; subst e; simp at hres
        | succ m =>
          rw [mach_verify.cert.check_block_loop.eq_def] at h
          try dsimp only at h
          split at h
          · simp only [↓reduceIte] at h
            have e := Result.ok_injective h; subst e; simp at hres
          · have e := Result.ok_injective h; subst e; simp at hres
    · rename_i hkn; have : ¬ k.val ≤ n.val := by simpa using hkn
      omega

/-- `check_func_cert`'s block loop (`check_func_cert_loop2`): ending `Ok`, every block from `b` on passed
`check_block`. -/
theorem func_loop2_ok {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {v2 : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)} {v3 : alloc.vec.Vec ssa.LitNode}
    {v4 : alloc.vec.Vec ssa.FuncId} {v5 : alloc.vec.Vec ssa.SsaRecordDef}
    {v6 : alloc.vec.Vec ssa.SsaBlock} {i i1 i2 i3 i4 : U8} {i5 : U32} {lr : Bool}
    {v7 v8 : alloc.vec.Vec U8} {sf : ssa.SsaFunction} {pmf : BeamcCore.Mach.mach.PhysMachFunction} {frame sv : U64}
    {label_at block_row : alloc.vec.Vec U32} {fc : mach_verify.cert.FuncCert}
    (prog : BeamcCore.Mach.lower_rt.LowProgram)
    (hprog : prog = ⟨v, v1, v2, v3, v4, v5⟩) :
    ∀ m (b : Usize) (res : core.result.Result Unit mach_verify.cert.CertReject),
      v6.val.length - b.val = m →
      mach_verify.cert.check_func_cert_loop2 v v1 v2 v3 v4 v5 v6 i i1 i2 i3 i4 i5 lr v7 v8 sf pmf.id pmf.mod_atom pmf.fun_atom pmf.arity pmf.nparams pmf.nrets pmf.frame_size pmf.saved_csr_mask pmf.num_labels pmf.ops pmf.jump_tables pmf.safepoints pmf.regalloc pmf.regalloc_source pmf.prims frame sv label_at block_row fc b res = .ok (.Ok ()) →
      res = .Ok () ∧ ∀ b' : Usize, b.val ≤ b'.val → b'.val < v6.val.length →
        mach_verify.cert.check_block ⟨⟨i, i1, i2, i3, i4, i5, lr, v7, v8⟩, sf, pmf, frame, sv, label_at, block_row, fc⟩ prog b' = .ok (.Ok ()) := by
  subst hprog
  intro m
  induction m with
  | zero =>
    intro b res hm h
    rw [mach_verify.cert.check_func_cert_loop2.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hb; have : b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      omega
    · refine ⟨Result.ok_injective h, ?_⟩
      intro b' h1 h2; omega
  | succ m ih =>
    intro b res hm h
    rw [mach_verify.cert.check_func_cert_loop2.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hb
      have hb' : b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      cases res with
      | Err e =>
        simp only [core.result.Result.is_ok, bind_ok] at h
        cases Result.ok_injective h
      | Ok u =>
        cases u
        simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte] at h
        obtain ⟨res1, hres1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hb1v := add1_ok _ _ hb1
        obtain ⟨e1, rest⟩ := ih b1 res1 (by omega) h
        subst e1
        refine ⟨rfl, ?_⟩
        intro b' h1 h2
        by_cases hbb : b'.val = b.val
        · have : b' = b := UScalar.eq_of_val_eq hbb
          subst this; exact hres1
        · exact rest b' (by omega) h2
    · rename_i hb; have : ¬ b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      omega

/-- `check_func_cert`'s block loop (`check_func_cert_loop3`): ending `Ok`, every block from `b` on passed
`check_block`. -/
theorem func_loop3_ok {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {v2 : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)} {v3 : alloc.vec.Vec ssa.LitNode}
    {v4 : alloc.vec.Vec ssa.FuncId} {v5 : alloc.vec.Vec ssa.SsaRecordDef}
    {v6 : alloc.vec.Vec ssa.SsaBlock} {i i1 i2 i3 i4 : U8} {i5 : U32} {lr : Bool}
    {v7 v8 : alloc.vec.Vec U8} {sf : ssa.SsaFunction} {pmf : BeamcCore.Mach.mach.PhysMachFunction} {frame sv : U64}
    {label_at block_row : alloc.vec.Vec U32} {fc : mach_verify.cert.FuncCert}
    (prog : BeamcCore.Mach.lower_rt.LowProgram)
    (hprog : prog = ⟨v, v1, v2, v3, v4, v5⟩) :
    ∀ m (b : Usize) (res : core.result.Result Unit mach_verify.cert.CertReject),
      v6.val.length - b.val = m →
      mach_verify.cert.check_func_cert_loop3 v v1 v2 v3 v4 v5 v6 i i1 i2 i3 i4 i5 lr v7 v8 sf pmf.id pmf.mod_atom pmf.fun_atom pmf.arity pmf.nparams pmf.nrets pmf.frame_size pmf.saved_csr_mask pmf.num_labels pmf.ops pmf.jump_tables pmf.safepoints pmf.regalloc pmf.regalloc_source pmf.prims frame sv label_at block_row fc b res = .ok (.Ok ()) →
      res = .Ok () ∧ ∀ b' : Usize, b.val ≤ b'.val → b'.val < v6.val.length →
        mach_verify.cert.check_block ⟨⟨i, i1, i2, i3, i4, i5, lr, v7, v8⟩, sf, pmf, frame, sv, label_at, block_row, fc⟩ prog b' = .ok (.Ok ()) := by
  subst hprog
  intro m
  induction m with
  | zero =>
    intro b res hm h
    rw [mach_verify.cert.check_func_cert_loop3.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hb; have : b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      omega
    · refine ⟨Result.ok_injective h, ?_⟩
      intro b' h1 h2; omega
  | succ m ih =>
    intro b res hm h
    rw [mach_verify.cert.check_func_cert_loop3.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hb
      have hb' : b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      cases res with
      | Err e =>
        simp only [core.result.Result.is_ok, bind_ok] at h
        cases Result.ok_injective h
      | Ok u =>
        cases u
        simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte] at h
        obtain ⟨res1, hres1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hb1v := add1_ok _ _ hb1
        obtain ⟨e1, rest⟩ := ih b1 res1 (by omega) h
        subst e1
        refine ⟨rfl, ?_⟩
        intro b' h1 h2
        by_cases hbb : b'.val = b.val
        · have : b' = b := UScalar.eq_of_val_eq hbb
          subst this; exact hres1
        · exact rest b' (by omega) h2
    · rename_i hb; have : ¬ b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      omega


/-- `check_func_cert`'s block loop (`check_func_cert_loop5`): ending `Ok`, every block from `b` on passed
`check_block`. -/
theorem func_loop5_ok {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec BeamcCore.Mach.lower_rt.LowFunction}
    {v2 : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)} {v3 : alloc.vec.Vec ssa.LitNode}
    {v4 : alloc.vec.Vec ssa.FuncId} {v5 : alloc.vec.Vec ssa.SsaRecordDef}
    {v6 : alloc.vec.Vec ssa.SsaBlock} {i i1 i2 i3 i4 : U8} {i5 : U32} {lr : Bool}
    {v7 v8 : alloc.vec.Vec U8} {sf : ssa.SsaFunction} {pmf : BeamcCore.Mach.mach.PhysMachFunction} {frame sv : U64}
    {label_at block_row : alloc.vec.Vec U32} {fc : mach_verify.cert.FuncCert}
    (prog : BeamcCore.Mach.lower_rt.LowProgram)
    (hprog : prog = ⟨v, v1, v2, v3, v4, v5⟩) :
    ∀ m (b : Usize) (res : core.result.Result Unit mach_verify.cert.CertReject),
      v6.val.length - b.val = m →
      mach_verify.cert.check_func_cert_loop5 v v1 v2 v3 v4 v5 v6 i i1 i2 i3 i4 i5 lr v7 v8 sf pmf.id pmf.mod_atom pmf.fun_atom pmf.arity pmf.nparams pmf.nrets pmf.frame_size pmf.saved_csr_mask pmf.num_labels pmf.ops pmf.jump_tables pmf.safepoints pmf.regalloc pmf.regalloc_source pmf.prims frame sv label_at block_row fc b res = .ok (.Ok ()) →
      res = .Ok () ∧ ∀ b' : Usize, b.val ≤ b'.val → b'.val < v6.val.length →
        mach_verify.cert.check_block ⟨⟨i, i1, i2, i3, i4, i5, lr, v7, v8⟩, sf, pmf, frame, sv, label_at, block_row, fc⟩ prog b' = .ok (.Ok ()) := by
  subst hprog
  intro m
  induction m with
  | zero =>
    intro b res hm h
    rw [mach_verify.cert.check_func_cert_loop5.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hb; have : b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      omega
    · refine ⟨Result.ok_injective h, ?_⟩
      intro b' h1 h2; omega
  | succ m ih =>
    intro b res hm h
    rw [mach_verify.cert.check_func_cert_loop5.eq_def] at h
    try dsimp only at h
    split at h
    · rename_i hb
      have hb' : b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      cases res with
      | Err e =>
        simp only [core.result.Result.is_ok, bind_ok] at h
        cases Result.ok_injective h
      | Ok u =>
        cases u
        simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte] at h
        obtain ⟨res1, hres1, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
        have hb1v := add1_ok _ _ hb1
        obtain ⟨e1, rest⟩ := ih b1 res1 (by omega) h
        subst e1
        refine ⟨rfl, ?_⟩
        intro b' h1 h2
        by_cases hbb : b'.val = b.val
        · have : b' = b := UScalar.eq_of_val_eq hbb
          subst this; exact hres1
        · exact rest b' (by omega) h2
    · rename_i hb; have : ¬ b.val < v6.val.length := by simpa [alloc.vec.Vec.len] using hb
      omega
/-- **`check_block` accepts block `b`** only when every row `k ≤ |instrs|` of it passes
`check_row` at row `block_row[b] + k`. -/
theorem check_block_ok {prog : BeamcCore.Mach.lower_rt.LowProgram} {b : Usize}
    (h : mach_verify.cert.check_block x prog b = .ok (.Ok ())) :
    ∃ blk, x.f.blocks.val[b.val]? = some blk ∧
      ∀ k' : Nat, k' ≤ blk.instrs.val.length →
        ∃ base : U32, x.block_row.val[b.val]? = some base ∧
          ∃ (kk ii : Usize), kk.val = k' ∧ ii.val = base.val + k' ∧
            mach_verify.cert.check_row x prog b kk ii = .ok (.Ok ()) := by
  unfold mach_verify.cert.check_block at h
  obtain ⟨sb, hsb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hbl, hsb'⟩ := vidx_ok _ _ _ hsb
  obtain ⟨st, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨bad, why, row⟩ := st
  have hbad : bad = false := by
    cases bad
    · rfl
    · simp at h
  refine ⟨sb, by rw [List.getElem?_eq_getElem hbl, hsb'], ?_⟩
  intro k' hk'
  have hst' : blockLoop x prog b (alloc.vec.Vec.len sb.instrs) 0#usize false 0#u16 0#u32 =
      .ok (bad, why, row) := hst
  exact block_loop_ok _ 0#usize 0#u16 0#u32 _ rfl hst' hbad k' (by simp)
    (by simpa [alloc.vec.Vec.len] using hk')

end BeamcProofs.Sim.F0.CertBridge
