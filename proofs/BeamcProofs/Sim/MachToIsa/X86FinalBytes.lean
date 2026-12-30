/- The displacement backpatch completes the original opcode bytes. -/
import BeamcProofs.Sim.MachToIsa.X86PatchPass

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86

theorem x86_decode_branch (cc : Option mach.Cond) (d : BitVec 32) :
    decodeX86 ((x86BranchBytes cc d).map (·.bv)) =
      some ⟨0, false, x86BranchOpcode cc, 0, none, (le32 d).map (·.bv)⟩ := by
  cases cc with
  | none => simp (config := {decide := true}) [x86BranchBytes, x86BranchOpcode, decodeX86, kind, le32]
  | some c =>
    cases c <;> simp (config := {decide := true}) [x86BranchBytes, x86BranchOpcode, condX86,
      decodeX86, kind, le32]

/-- The relaxed `rel8` branch bytes decode to the short-form instruction. -/
theorem x86_decode_branch8 (cc : Option mach.Cond) (a : BitVec 8) :
    decodeX86 (x86Branch8Opcode cc ++ [a]) = some ⟨0, false, x86Branch8Opcode cc, 0, none, [a]⟩ := by
  cases cc with
  | none => simp (config := {decide := true}) [x86Branch8Opcode, decodeX86, kind]
  | some c =>
    cases c <;> simp (config := {decide := true}) [x86Branch8Opcode, condX86, decodeX86, kind]

theorem X86Plan.branch_bytes {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) {code} (hp : X86Patched r finish.2.fix_pos.val.length code)
    (k : Fin finish.2.fix_pos.val.length) :
    BytesAt code (h.addr (r k).origin)
      (x86BranchBytes (r k).cond (x86Displacement (r k).pos (r k).dest)) := by
  let br := r k
  let opcode : List Std.U8 := (x86BranchOpcode br.cond).map (fun v => ⟨v⟩)
  have hlen : opcode.length = (x86BranchOpcode br.cond).length := List.length_map ..
  have hstart : BytesAt finish.1.buf.val (h.addr br.origin) opcode := by
    obtain ⟨pre, post, he, hpre⟩ := br.bytes
    exact ⟨pre, le32 0 ++ post, by simpa [x86BranchBytes, opcode, List.append_assoc] using he, hpre⟩
  have hprefix : BytesAt code (h.addr br.origin) opcode := by
    apply hstart.preserve hp.len
    intro j hj hj'
    apply hp.unchanged
    intro l hl hc
    let other := r ⟨l, hl⟩
    change r.pos l ≤ j ∧ j < r.pos l + 4 at hc
    simp only [X86Plan.pos, dite_eq_left hl] at hc
    change other.pos.val ≤ j ∧ j < other.pos.val + 4 at hc
    rcases Nat.lt_trichotomy other.origin br.origin with hbefore | heq | hafter
    · have hm := h.addr_mono (i := other.origin + 1) (j := br.origin)
        (by omega) (by have := br.originLt; omega)
      rw [other.next] at hm
      omega
    · have hind : l = k.val := by
        have ho : l = (h.atOp other.origin).2.fix_pos.val.length := other.index
        rw [ho, heq, ← br.index]
      have hval : other.pos.val = br.pos.val :=
        congrArg UScalar.val (Option.some.inj (other.valid.pos.symm.trans (hind.symm ▸ br.valid.pos)))
      rw [hval, br.addrPos] at hc
      omega
    · have hm := h.addr_mono (i := br.origin + 1) (j := other.origin)
        (by omega) (by have := other.originLt; omega)
      rw [br.next, br.addrPos] at hm
      have ho := other.addrPos
      omega
  have haddr : h.addr br.origin + opcode.length = br.pos.val := by rw [hlen, br.addrPos]
  have hdisp := hp.words k.val k.isLt
  have hk : (k : Nat) < finish.2.fix_pos.val.length := k.isLt
  simp only [X86Plan.pos, X86Plan.disp, dite_eq_left hk] at hdisp
  change BytesAt code br.pos.val (le32 (x86Displacement br.pos br.dest)) at hdisp
  exact hprefix.append (haddr.symm ▸ hdisp)

theorem X86Plan.origin_eq {ops start finish} {h : X86History ops ops.length start finish}
    (r : X86Plan h) {k : Fin finish.2.fix_pos.val.length} {i cc l p}
    (hi : i < ops.length) (hget : ops[i]? = some (localBranchOp cc l))
    (hrecord : X86Recorded finish.2 k.val p l)
    (hv : p.val = h.addr i + (x86BranchOpcode cc).length) (hn : h.addr (i + 1) = p.val + 4) :
    (r k).origin = i ∧ (r k).cond = cc ∧ (r k).label = l := by
  let b := r k
  have hp := congrArg UScalar.val (Option.some.inj (b.valid.pos.symm.trans hrecord.pos))
  have heq : b.origin = i := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hm := h.addr_mono (i := b.origin + 1) (j := i) (by omega) (by omega)
      rw [b.next, hp] at hm
      omega
    · have hm := h.addr_mono (i := i + 1) (j := b.origin) (by omega) (by have := b.originLt; omega)
      rw [hn, ← hp] at hm
      have had := b.addrPos
      omega
  have hok := b.source
  rw [heq] at hok
  exact ⟨heq, branch_op_inj (Option.some.inj (hok.symm.trans hget))⟩

theorem x86_branch_target (pc size : Nat) (p t : Std.U32)
    (hnext : pc + size = p.val + 4)
    (hr : -(2 ^ 31 : Int) ≤ (t.val : Int) - (p.val + 4 : Nat) ∧
      (t.val : Int) - (p.val + 4 : Nat) < 2 ^ 31) :
    x86Target pc size (x86Displacement p t) = some t.val := by
  unfold x86Target x86Displacement
  rw [BitVec.toInt_ofInt_eq_self (by decide) hr.1 hr.2]
  have hsum : (pc : Int) + size + ((t.val : Int) - (p.val + 4 : Nat)) = t.val := by omega
  simp only [Nat.cast_add, Nat.cast_ofNat] at hsum ⊢
  simp [hsum]

end BeamcProofs.Sim
