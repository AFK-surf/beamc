/- Resolve every rel32 record using the final x86-64 label table. -/
import BeamcProofs.Sim.MachToIsa.X86HistoryLabels
import BeamcProofs.Sim.MachToIsa.X86HistoryFixups
import BeamcProofs.Sim.MachToIsa.X86Fixup

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs

structure X86ResolvedBranch {ops start finish} (h : X86History ops ops.length start finish)
    (k : Nat) where
  origin : Nat
  target : Nat
  cond : Option mach.Cond
  label : Std.U32
  pos : Std.U32
  dest : Std.U32
  originLt : origin < ops.length
  source : ops[origin]? = some (localBranchOp cond label)
  targetLabel : LabelAt ops label target
  index : k = (h.atOp origin).2.fix_pos.val.length
  addrPos : pos.val = h.addr origin + (x86BranchOpcode cond).length
  addrDest : dest.val = h.addr target
  next : h.addr (origin + 1) = pos.val + 4
  valid : X86FixupAt finish.2 k pos dest
  bytes : X86BytesAt finish.1.buf.val (h.addr origin) (x86BranchBytes cond 0)
  range : -(2 ^ 31 : Int) ≤ (dest.val : Int) - (pos.val + 4 : Nat) ∧
    (dest.val : Int) - (pos.val + 4 : Nat) < 2 ^ 31

theorem resolve_x86_branch {ops start finish} (h : X86History ops ops.length start finish)
    (hlabels : LocalLabels ops start.2.labels.val.length)
    (hp : start.2.fix_pos.val = [])
    (hl : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (hsentinel : finish.1.buf.val.length < U32.max)
    (hsize : finish.1.buf.val.length < start.1.buf.val.length + 2147483648)
    (k : Nat) (hidx : k < finish.2.fix_pos.val.length) : Nonempty (X86ResolvedBranch h k) := by
  let p := finish.2.fix_pos.val[k]'hidx
  have hfind : (h.atOp ops.length).2.fix_pos.val[k]? = some p := by
    rw [h.last]
    exact List.getElem?_eq_getElem hidx
  obtain ⟨i, hi, cc, l, hrecord, hop, vp, hn, hrec, hw⟩ :=
    h.fix_origin hp hl (Nat.le_refl _) hfind
  rw [h.last] at hrec
  obtain ⟨j, hj⟩ := hlabels.target i cc l hop
  obtain ⟨t, ht, vt, _⟩ := h.label_at hj
    (fun j' h' => hlabels.unique _ _ _ h' hj) (hlabels.inRange _ _ hj)
  have hj' := getSome_lt hj
  have hle (i : Nat) (hi : i ≤ ops.length) :
      start.1.buf.val.length ≤ h.addr i ∧ h.addr i ≤ finish.1.buf.val.length := by
    have hf : h.addr 0 = start.1.buf.val.length := by simp [X86History.addr, h.first]
    have hl : h.addr ops.length = finish.1.buf.val.length := by simp [X86History.addr, h.last]
    exact ⟨hf ▸ h.addr_mono (Nat.zero_le i) hi, hl ▸ h.addr_mono hi (Nat.le_refl _)⟩
  have hpi := hle (i + 1) (by omega)
  have htj := hle j (by omega)
  have hne : t ≠ core.num.U32.MAX := by
    intro he
    have hv := congrArg UScalar.val he
    have hmax : (core.num.U32.MAX : Std.U32).val = U32.max := by rw [u32_max_eq]; decide
    rw [hmax, vt] at hv
    omega
  refine ⟨⟨i, j, cc, l, p, t, hi, hop, hj, hrecord, vp, vt, hn,
    ⟨hrec.pos, ⟨l, hrec.label, ht⟩, hne⟩, hw, ?_⟩⟩
  rw [vt, ← hn]
  norm_num
  omega

end BeamcProofs.Sim
