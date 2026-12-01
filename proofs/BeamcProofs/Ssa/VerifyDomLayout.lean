import BeamcProofs.Ssa.VerifyDomEuler
import BeamcProofs.Ssa.VerifyDomEvents

open Aeneas Aeneas.Std

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def recordedLayout (idom pre post events : List Std.U32) (h : DomEvents pre post events pre.length)
    (hroot : slot pre 0 = 0#u32) : EulerLayout where
  numbered := marked pre
  pre := timeOf pre
  post := timeOf post
  parent := timeOf idom
  entry_numbered := by
    intro he
    change slot pre 0 = ssa.verify.NONE at he
    have := congrArg UScalar.val (hroot.symm.trans he)
    simp [none_val, U32.max, U32.numBits] at this
  entry_pre := by simp [timeOf, hroot]
  opens_before_exit := fun v hv => (h.registered v (marked_in_range hv) hv).1
  unique_open := by
    intro a b ha hb ht
    have hpa := (h.registered a (marked_in_range ha) ha).2.2.1.2
    have hpb := (h.registered b (marked_in_range hb) hb).2.2.1.2
    rw [ht] at hpa
    exact hpa.symm.trans hpb
  unique_exit := by
    intro a b ha hb ht
    have hpa := (h.registered a (marked_in_range ha) ha).2.2.2.2
    have hpb := (h.registered b (marked_in_range hb) hb).2.2.2.2
    rw [ht] at hpa
    exact hpa.symm.trans hpb
  distinct_events := by
    intro a b ha hb ht
    have hpa := (h.registered a (marked_in_range ha) ha).2.2.1.2
    have hpb := (h.registered b (marked_in_range hb) hb).2.2.2.2
    rw [ht] at hpa
    have he := hpa.symm.trans hpb
    subst b
    exact (Nat.ne_of_lt (h.registered a (marked_in_range ha) ha).1) ht

def decodedTop (top : Std.U32) : Option Nat :=
  if top = ssa.verify.NONE then none else some top.val

theorem decoded_numbered (v : Std.U32) (h : v ≠ ssa.verify.NONE) : decodedTop v = some v.val := by
  simp [decodedTop, h]

theorem decoded_empty : decodedTop ssa.verify.NONE = none := by simp [decodedTop]

end BeamcProofs.Ssa
