/- The second encoder pass replaces each placeholder in place. -/
import BeamcProofs.Sim.MachToIsa.A64Fixup
import BeamcProofs.Sim.MachToIsa.ByteLayout

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs
open encode.aarch64 (A64Emitter OpsState)

structure A64Fixups (st : OpsState) (original : List Std.U8) where
  pos : Nat → Std.U32
  dest : Nat → Std.U32
  cond : Nat → Option mach.Cond
  disp : Nat → Int
  valid : ∀ k, k < st.fix_pos.val.length → A64FixupAt st k (pos k) (dest k) (cond k) (disp k)
  words : ∀ k, k < st.fix_pos.val.length → CodeAt original (pos k).val [a64Placeholder (cond k)]
  disjoint : ∀ k l, k < st.fix_pos.val.length → l < st.fix_pos.val.length → k ≠ l →
    (pos k).val + 4 ≤ (pos l).val ∨ (pos l).val + 4 ≤ (pos k).val

def A64Fixups.word {st original} (f : A64Fixups st original) (k : Nat) : BitVec 32 :=
  a64PatchedWord (f.cond k) (BitVec.ofInt 32 (f.disp k))

abbrev A64Patched {st original} (f : A64Fixups st original) (k : Nat)
    (code : List Std.U8) :=
  PatchedWords original (fun l => (f.pos l).val) f.word k code

theorem a64_patch_loop (e0 : A64Emitter) (st : OpsState) (f : A64Fixups st e0.buf.val) :
    ∃ e, encode.aarch64.emit_ops_loop1 e0 st 0#usize =
      ok (e, st.sp_pcs, st.relocs, st.func_fixups, st.bad) ∧
      A64Patched f st.fix_pos.val.length e.buf.val := by
  let I (x : A64Emitter × OpsState × Std.Usize) : Prop :=
    x.2.1 = st ∧ x.2.2.val ≤ st.fix_pos.val.length ∧ A64Patched f x.2.2.val x.1.buf.val
  let Q (o : A64Emitter × alloc.vec.Vec Std.U32 × alloc.vec.Vec encode.aarch64.RelocReq ×
      alloc.vec.Vec encode.FuncFixup × Bool) : Prop :=
    o.2 = (st.sp_pcs, st.relocs, st.func_fixups, st.bad) ∧ A64Patched f st.fix_pos.val.length o.1.buf.val
  have hloop : WP.spec (encode.aarch64.emit_ops_loop1 e0 st 0#usize) Q := by
    unfold encode.aarch64.emit_ops_loop1
    apply loop.spec_decr_nat (fun x : A64Emitter × OpsState × Std.Usize => st.fix_pos.val.length - x.2.2.val) I
    · rintro ⟨e, current, k⟩ ⟨heq, hle, hinv⟩
      change current = st at heq
      subst current
      change k.val ≤ st.fix_pos.val.length at hle
      change A64Patched f k.val e.buf.val at hinv
      change WP.spec (encode.aarch64.emit_ops_loop1.body e st k) _
      by_cases hk : k.val < st.fix_pos.val.length
      · obtain ⟨hlen, hbytes⟩ := codeAt_single_bytes (f.words k.val hk)
        have hword : CodeAt e.buf.val (f.pos k.val).val [a64Placeholder (f.cond k.val)] := by
          apply codeAt_single_of_bytes (by rw [hinv.len]; exact hlen)
          intro n hn
          rw [hinv.unchanged _ ?_]
          · exact hbytes n hn
          · intro l hl hh
            rcases f.disjoint l k.val (by omega) hk (by omega) with hd | hd <;> omega
        obtain ⟨e', k', he, vk, hlen', hbytes'⟩ :=
          a64_fixup_body e st k _ _ _ _ (f.valid _ hk) hword
        rw [he, WP.spec_ok]
        have hnext := hinv.step hlen (fun l hl => f.disjoint _ _ hk (by omega) (by omega)) hlen' hbytes'
        change (st = st ∧ k'.val ≤ st.fix_pos.val.length ∧ A64Patched f k'.val e'.buf.val) ∧
          st.fix_pos.val.length - k'.val < st.fix_pos.val.length - k.val
        exact ⟨⟨rfl, by omega, vk ▸ hnext⟩, by omega⟩
      · have hlt : ¬ k < st.fix_pos.len := hk
        have heq : k.val = st.fix_pos.val.length := by omega
        simp only [encode.aarch64.emit_ops_loop1.body, hlt, ite_false, WP.spec_ok, Q]
        exact ⟨trivial, heq ▸ hinv⟩
    · exact ⟨rfl, Nat.zero_le _, ⟨rfl, by simp, fun _ _ => rfl⟩⟩
  obtain ⟨⟨e, out⟩, he, hout, hpatch⟩ := result_spec_ok hloop
  change out = _ at hout
  subst out
  exact ⟨e, he, hpatch⟩

end BeamcProofs.Sim
