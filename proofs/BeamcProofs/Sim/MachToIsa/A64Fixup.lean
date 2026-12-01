/- A single iteration of the extracted local-branch backpatching loop. -/
import BeamcProofs.Sim.MachToIsa.A64EmitPass
import BeamcProofs.Sim.MachToIsa.A64PatchWord

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open encode.aarch64 (A64Emitter OpsState)

theorem a64_displacement (t p : Std.U32) (d : Int)
    (hd : (t.val : Int) - p.val = 4 * d) :
    ∃ dif z : Std.I64, UScalar.hcast .I64 t - UScalar.hcast .I64 p = ok dif ∧
      dif / 4#i64 = ok z ∧ z.val = d := by
  have castVal (x : Std.U32) : (UScalar.hcast .I64 x).val = x.val := by
    rw [UScalar.hcast_val_eq, IScalarTy.I64_numBits_eq]
    have hx := x.bv.isLt
    change x.val < 4294967296 at hx
    apply Int.bmod_eq_of_le <;> (norm_num <;> omega)
  have ht := t.bv.isLt
  have hp := p.bv.isLt
  change t.val < 4294967296 at ht
  change p.val < 4294967296 at hp
  obtain ⟨dif, hsub, vsub⟩ := result_spec_ok (I64.sub_spec
    (x := UScalar.hcast .I64 t) (y := UScalar.hcast .I64 p)
    (by rw [castVal, castVal, I64.min_eq]; omega)
    (by rw [castVal, castVal, I64.max_eq]; omega))
  obtain ⟨z, hdiv, vz⟩ := IScalar.div_spec (x := dif) (y := 4#i64) (by decide)
    (by intro h; exact (by decide : (4#i64 : Std.I64).val ≠ -1) h.2)
  refine ⟨dif, z, hsub, hdiv, ?_⟩
  rw [vz, vsub, castVal, castVal, hd]
  change (4 * d).tdiv 4 = d
  rw [Int.mul_comm, Int.mul_tdiv_cancel _ (by decide : (4 : Int) ≠ 0)]

def A64BranchRange (cc : Option mach.Cond) (d : Int) : Prop :=
  match cc with
  | none => -(2 ^ 25) ≤ d ∧ d < 2 ^ 25
  | some _ => -(2 ^ 18) ≤ d ∧ d < 2 ^ 18

/-- The three fixup vectors refer to one placeholder and the corresponding label address. -/
structure A64FixupAt (st : OpsState) (k : Nat) (p t : Std.U32)
    (cc : Option mach.Cond) (d : Int) : Prop where
  pos : st.fix_pos.val[k]? = some p
  label : ∃ l : Std.U32, st.fix_label.val[k]? = some l ∧ st.labels.val[l.val]? = some t
  kind : st.fix_kind.val[k]? = some (a64FixKind cc)
  resolved : t ≠ core.num.U32.MAX
  aligned : (t.val : Int) - p.val = 4 * d
  range : A64BranchRange cc d

private theorem i64_neg_literal (x y : Std.I64) (h : y.val = -x.val)
    (hin : IScalar.inBounds .I64 (-x.val)) : (-. x : Result Std.I64) = ok y := by
  obtain ⟨z, hz, hv⟩ := ineg_ok x hin
  have hzy : z = y := IScalar.eq_of_val_eq (hv.trans h.symm)
  rw [hz, hzy]

private theorem shift25 : (1#i64 <<< 25#i32 : Result Std.I64) = ok 33554432#i64 := by
  change IScalar.shiftLeft_IScalar (1#i64 : Std.I64) (25#i32 : Std.I32) = _
  simp only [IScalar.shiftLeft_IScalar, IScalar.shiftLeft,
    show (25#i32 : Std.I32).val = 25 by decide, show (25#i32 : Std.I32).toNat = 25 by decide,
    IScalarTy.I64_numBits_eq, Nat.reduceLT, ite_true]
  congr 1

private theorem shift18 : (1#i64 <<< 18#i32 : Result Std.I64) = ok 262144#i64 := by
  change IScalar.shiftLeft_IScalar (1#i64 : Std.I64) (18#i32 : Std.I32) = _
  simp only [IScalar.shiftLeft_IScalar, IScalar.shiftLeft,
    show (18#i32 : Std.I32).val = 18 by decide, show (18#i32 : Std.I32).toNat = 18 by decide,
    IScalarTy.I64_numBits_eq, Nat.reduceLT, ite_true]
  congr 1

private theorem neg25 : (-. (33554432#i64 : Std.I64) : Result Std.I64) = ok (-33554432)#i64 :=
  i64_neg_literal _ _ (by decide) (by decide)

private theorem neg18 : (-. (262144#i64 : Std.I64) : Result Std.I64) = ok (-262144)#i64 :=
  i64_neg_literal _ _ (by decide) (by decide)

theorem a64_fixup_body (e : A64Emitter) (st : OpsState) (k : Std.Usize) (p t : Std.U32)
    (cc : Option mach.Cond) (d : Int) (hfix : A64FixupAt st k.val p t cc d)
    (hword : CodeAt e.buf.val p.val [a64Placeholder cc]) :
    ∃ e' k', encode.aarch64.emit_ops_loop1.body e st k = ok (cont (e', st, k')) ∧
      k'.val = k.val + 1 ∧ e'.buf.val.length = e.buf.val.length ∧ ∀ j,
        e'.buf.val[j]? = if p.val ≤ j ∧ j < p.val + 4
          then some (Patch.byteOf (a64PatchedWord cc (BitVec.ofInt 32 d)) (j - p.val))
          else e.buf.val[j]? := by
  obtain ⟨l, hl, ht⟩ := hfix.label
  have hlt : k.val < st.fix_pos.val.length := by
    by_contra hn
    have hh := hfix.pos
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hh
    cases hh
  have hlt' : k < st.fix_pos.len := hlt
  obtain ⟨k', hinc, vinc⟩ := uadd_ok k 1#usize (by
    have hs := st.fix_pos.slice.property
    rw [UScalar.max_USize_eq]
    change k.val + 1 ≤ Usize.max
    exact (Nat.succ_le_of_lt hlt).trans hs)
  obtain ⟨dif, z, hsub, hdiv, vz⟩ := a64_displacement t p d hfix.aligned
  have hread := a64_read e p (a64Placeholder cc) hword
  have htarget := vec_index_at st.labels (UScalar.cast .Usize l) t
    (by simpa only [U32.cast_Usize_val_eq] using ht)
  have hv : (IScalar.hcast .U32 z).bv = BitVec.ofInt 32 d := by
    change BitVec.ofInt 32 z.val = BitVec.ofInt 32 d
    exact congrArg (BitVec.ofInt 32) vz
  obtain ⟨e', he', hlen, hbytes⟩ := a64_patch e p ⟨a64PatchedWord cc (BitVec.ofInt 32 d)⟩
    (codeAt_single_bytes hword).1
  refine ⟨e', k', ?_, vinc, hlen, hbytes⟩
  unfold encode.aarch64.emit_ops_loop1.body
  simp only [hlt', ite_true, vec_index_at st.fix_label k l hl, htarget, bind_ok, lift,
    hfix.resolved, ite_false, vec_index_at st.fix_pos k p hfix.pos,
    vec_index_at st.fix_kind k (a64FixKind cc) hfix.kind, hread, hinc]
  simp only [hsub, hdiv, bind_ok]
  have hkind : encode.aarch64.FIX_B19 ≠ encode.aarch64.FIX_B26 := by
    rw [encode.aarch64.FIX_B19, encode.aarch64.FIX_B26]; decide
  have hr := hfix.range
  cases cc with
  | none =>
    change -33554432 ≤ d ∧ d < 33554432 at hr
    have hlo : ¬ z < (-33554432)#i64 := by
      change ¬ z.val < -33554432
      omega
    have hhi : ¬ z ≥ 33554432#i64 := by
      change ¬ 33554432 ≤ z.val
      omega
    have hword' :
        (⟨a64Placeholder none⟩ &&& 4227858432#u32 |||
          (IScalar.hcast .U32 z &&& 67108863#u32) : Std.U32) =
        ⟨a64PatchedWord none (BitVec.ofInt 32 d)⟩ := by
      apply (UScalar.eq_equiv_bv_eq _ _).2
      simp only [UScalar.bv_and, UScalar.bv_or, hv]
      rfl
    simp (disch := decide) only [a64FixKind, ite_true, ushl_lit, bind_ok, hword',
      shift25, neg25,
      hlo, hhi, ite_false, he']
    cases st <;> rfl
  | some cc =>
    change -262144 ≤ d ∧ d < 262144 at hr
    have hlo : ¬ z < (-262144)#i64 := by
      change ¬ z.val < -262144
      omega
    have hhi : ¬ z ≥ 262144#i64 := by
      change ¬ 262144 ≤ z.val
      omega
    have hword' :
        (⟨a64Placeholder (some cc)⟩ &&& 4278190111#u32 |||
          (⟨((IScalar.hcast .U32 z &&& 524287#u32).bv <<< 5)⟩ : Std.U32) : Std.U32) =
        ⟨a64PatchedWord (some cc) (BitVec.ofInt 32 d)⟩ := by
      apply (UScalar.eq_equiv_bv_eq _ _).2
      simp only [UScalar.bv_and, UScalar.bv_or, hv]
      rfl
    simp (disch := decide) only [a64FixKind, hkind, ite_false, bind_ok, ushl_lit, hword',
      shift18, neg18,
      hlo, hhi, he']
    cases st <;> rfl

end BeamcProofs.Sim
