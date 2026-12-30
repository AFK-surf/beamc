/- The second x86-64 pass writes disjoint rel32 fields and leaves the opcode bytes intact. -/
import BeamcProofs.Sim.MachToIsa.X86Resolve

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.X86
open encode.x86_64 (OpsState)

abbrev X86Plan {ops start finish} (h : X86History ops ops.length start finish) :=
  (k : Fin finish.2.fix_pos.val.length) → X86ResolvedBranch h k.val

def X86Plan.pos {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) (k : Nat) : Nat :=
  if hk : k < finish.2.fix_pos.val.length then (r ⟨k, hk⟩).pos.val else 0

def X86Plan.disp {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) (k : Nat) : BitVec 32 :=
  if hk : k < finish.2.fix_pos.val.length then x86Displacement (r ⟨k, hk⟩).pos (r ⟨k, hk⟩).dest else 0

theorem X86Plan.disjoint {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) (k l : Fin finish.2.fix_pos.val.length) (hne : k.val ≠ l.val) :
    (r k).pos.val + 4 ≤ (r l).pos.val ∨ (r l).pos.val + 4 ≤ (r k).pos.val := by
  let a := r k
  let b := r l
  have hon : a.origin ≠ b.origin := by
    intro he
    apply hne
    rw [a.index, b.index, he]
  change a.pos.val + 4 ≤ b.pos.val ∨ b.pos.val + 4 ≤ a.pos.val
  rw [← a.next, ← b.next, a.addrPos, b.addrPos]
  rcases Nat.lt_or_gt_of_ne hon with hlt | hlt
  · exact Or.inl (Nat.le_trans (h.addr_mono (by omega) (by have := b.originLt; omega)) (Nat.le_add_right _ _))
  · exact Or.inr (Nat.le_trans (h.addr_mono (by omega) (by have := a.originLt; omega)) (Nat.le_add_right _ _))

abbrev X86Patched {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) (k : Nat) (code : List Std.U8) :=
  PatchedWords finish.1.buf.val r.pos r.disp k code

theorem x86_patch_loop {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) (hbuf : finish.1.buf.val.length ≤ U32.max) :
    ∃ e, encode.x86_64.emit_ops_loop1 finish.1 finish.2 0#usize =
      ok (e, finish.2.sp_pcs, finish.2.relocs, finish.2.func_fixups, finish.2.sym_fixups, finish.2.bad) ∧
      X86Patched r finish.2.fix_pos.val.length e.buf.val := by
  let st := finish.2
  let I (x : Em × OpsState × Std.Usize) : Prop :=
    x.2.1 = st ∧ x.2.2.val ≤ st.fix_pos.val.length ∧ X86Patched r x.2.2.val x.1.buf.val
  let Q (o : Em × alloc.vec.Vec Std.U32 × alloc.vec.Vec encode.x86_64.RelocReq ×
      alloc.vec.Vec encode.FuncFixup × alloc.vec.Vec (Std.U32 × mach.SymRef) × Bool) : Prop :=
    o.2 = (st.sp_pcs, st.relocs, st.func_fixups, st.sym_fixups, st.bad) ∧
      X86Patched r st.fix_pos.val.length o.1.buf.val
  have hloop : WP.spec (encode.x86_64.emit_ops_loop1 finish.1 st 0#usize) Q := by
    unfold encode.x86_64.emit_ops_loop1
    apply loop.spec_decr_nat (fun x : Em × OpsState × Std.Usize => st.fix_pos.val.length - x.2.2.val) I
    · rintro ⟨e, current, k⟩ ⟨heq, hle, hinv⟩
      change current = st at heq
      subst current
      change k.val ≤ st.fix_pos.val.length at hle
      change X86Patched r k.val e.buf.val at hinv
      change WP.spec (encode.x86_64.emit_ops_loop1.body e st k) _
      by_cases hk : k.val < st.fix_pos.val.length
      · have hk' : k.val < finish.2.fix_pos.val.length := hk
        let b := r ⟨k.val, hk'⟩
        have hb : b.pos.val + 4 ≤ finish.1.buf.val.length := by
          have hm := h.addr_mono (i := b.origin + 1) (j := ops.length)
            (by have := b.originLt; omega) (Nat.le_refl _)
          rw [b.next] at hm
          change _ ≤ (h.atOp ops.length).1.buf.val.length at hm
          simpa only [h.last] using hm
        obtain ⟨e', k', he, vk, hlen, hbytes⟩ :=
          x86_fixup_body e st k _ _ b.valid (by rw [hinv.len]; exact hb) (by rw [hinv.len]; exact hbuf)
        rw [he, WP.spec_ok]
        have hnext : X86Patched r (k.val + 1) e'.buf.val := by
          refine hinv.step ?_ ?_ hlen ?_
          · simpa only [X86Plan.pos, dite_eq_left hk'] using hb
          · intro l hl
            have hl' : l < finish.2.fix_pos.val.length := by omega
            simpa only [X86Plan.pos, dite_eq_left hk', dite_eq_left hl'] using
              r.disjoint ⟨k.val, hk'⟩ ⟨l, hl'⟩ (by change k.val ≠ l; omega)
          · simpa only [X86Plan.pos, X86Plan.disp, dite_eq_left hk'] using hbytes
        change (st = st ∧ k'.val ≤ st.fix_pos.val.length ∧ X86Patched r k'.val e'.buf.val) ∧
          st.fix_pos.val.length - k'.val < st.fix_pos.val.length - k.val
        exact ⟨⟨rfl, by omega, vk ▸ hnext⟩, by omega⟩
      · have hlt : ¬ k < st.fix_pos.len := hk
        have heq : k.val = st.fix_pos.val.length := by omega
        simp only [encode.x86_64.emit_ops_loop1.body, hlt, ite_false, WP.spec_ok, Q]
        exact ⟨trivial, heq ▸ hinv⟩
    · exact ⟨rfl, Nat.zero_le _, ⟨rfl, by simp, fun _ _ => rfl⟩⟩
  obtain ⟨⟨e, out⟩, he, hout, hpatch⟩ := result_spec_ok hloop
  change out = _ at hout
  subst out
  exact ⟨e, he, hpatch⟩

end BeamcProofs.Sim
