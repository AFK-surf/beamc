/- The extracted x86-64 fixup step patches the signed displacement relative to the next RIP. -/
import BeamcProofs.Sim.MachToIsa.X86EmitBranch
import BeamcProofs.Sim.MachToIsa.ByteLayout

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86
open encode.x86_64 (OpsState)

def x86Displacement (p t : Std.U32) : BitVec 32 :=
  BitVec.ofInt 32 ((t.val : Int) - (p.val + 4 : Nat))

structure X86FixupAt (st : OpsState) (k : Nat) (p t : Std.U32) : Prop where
  pos : st.fix_pos.val[k]? = some p
  label : ∃ l : Std.U32, st.fix_label.val[k]? = some l ∧ st.labels.val[l.val]? = some t
  resolved : t ≠ core.num.U32.MAX

theorem x86_fixup_body (e : Em) (st : OpsState) (k : Std.Usize) (p t : Std.U32)
    (hfix : X86FixupAt st k.val p t) (hbound : p.val + 4 ≤ e.buf.val.length)
    (hsize : e.buf.val.length ≤ U32.max) :
    ∃ e' k', encode.x86_64.emit_ops_loop1.body e st k = ok (cont (e', st, k')) ∧
      k'.val = k.val + 1 ∧ e'.buf.val.length = e.buf.val.length ∧ ∀ j,
        e'.buf.val[j]? = if p.val ≤ j ∧ j < p.val + 4
          then some (Patch.byteOf (x86Displacement p t) (j - p.val))
          else e.buf.val[j]? := by
  obtain ⟨l, hl, ht⟩ := hfix.label
  have hlt : k.val < st.fix_pos.val.length := by
    by_contra hn
    have hh := hfix.pos
    rw [List.getElem?_eq_none (by omega)] at hh
    cases hh
  have hlt' : k < st.fix_pos.len := hlt
  obtain ⟨k', hinc, vinc⟩ := uadd_ok k 1#usize (by
    rw [UScalar.max_USize_eq]; change k.val + 1 ≤ Usize.max
    exact (Nat.succ_le_of_lt hlt).trans st.fix_pos.slice.property)
  have hfour : (4#u32 : Std.U32).val = 4 := by decide
  obtain ⟨q, hq, vq⟩ := uadd_ok p 4#u32 (by
    rw [hfour, UScalar.max_UScalarTy_U32_eq]; omega)
  rw [hfour] at vq
  have htarget := vec_index_at st.labels (UScalar.cast .Usize l) t
    (by simpa only [U32.cast_Usize_val_eq] using ht)
  have hd : core.num.U32.wrapping_sub t q = ⟨x86Displacement p t⟩ := by
    apply (UScalar.eq_equiv_bv_eq _ _).2
    refine (core.num.U32.wrapping_sub_bv_eq t q).trans ?_
    have castBV (x : Std.U32) : BitVec.ofInt 32 (x.val : Int) = x.bv := by
      rw [BitVec.ofInt_natCast]
      exact U32.Nat_cast_BitVec_val x
    change (U32.bv t : BitVec 32) - (U32.bv q : BitVec 32) = x86Displacement p t
    rw [← castBV t, ← castBV q, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, vq]
    rfl
  let p' := UScalar.cast .Usize p
  have hp' : p'.val = p.val := U32.cast_Usize_val_eq _
  obtain ⟨b, hb, hlen, hget⟩ := Patch.patch_u32_spec e.buf.slice p' ⟨x86Displacement p t⟩
    (by rw [hp']; exact hbound)
  refine ⟨{ buf := { slice := b } }, k', ?_, vinc, hlen, ?_⟩
  · unfold encode.x86_64.emit_ops_loop1.body
    simp only [hlt', ite_true, vec_index_at st.fix_label k l hl, htarget, bind_ok, lift,
      hfix.resolved, ite_false, vec_index_at st.fix_pos k p hfix.pos,
      alloc.vec.Vec.deref_mut, hq, hd, hinc]
    have hb' : encode.patch_u32 e.buf.slice (UScalar.cast .Usize p) ⟨x86Displacement p t⟩ = ok b := hb
    change Aeneas.Std.bind (Aeneas.Std.bind
      (encode.patch_u32 e.buf.slice (UScalar.cast .Usize p) ⟨x86Displacement p t⟩)
      (fun s => ok (({ buf := { slice := s } } : Em), st.bad))) _ = _
    rw [hb', bind_ok, bind_ok]
    cases st; rfl
  · intro j
    change b.val[j]? = _
    rw [hget, hp']
    rfl

end BeamcProofs.Sim
