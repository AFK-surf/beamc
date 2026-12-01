/- Resolve the first pass's recorded fixups using the final label table. -/
import BeamcProofs.Sim.MachToIsa.A64HistoryLabels
import BeamcProofs.Sim.MachToIsa.A64HistoryFixups
import BeamcProofs.Sim.MachToIsa.A64PatchPass

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs

structure A64ResolvedBranch {ops start finish} (h : A64History ops ops.length start finish)
    (k : Nat) where
  origin : Nat
  target : Nat
  cond : Option mach.Cond
  label : Std.U32
  pos : Std.U32
  dest : Std.U32
  disp : Int
  originLt : origin < ops.length
  source : ops[origin]? = some (localBranchOp cond label)
  targetLabel : LabelAt ops label target
  index : k = (h.atOp origin).2.fix_pos.val.length
  addrPos : pos.val = h.addr origin
  addrDest : dest.val = h.addr target
  next : h.addr (origin + 1) = h.addr origin + 4
  valid : A64FixupAt finish.2 k pos dest cond disp
  word : CodeAt finish.1.buf.val pos.val [a64Placeholder cond]

theorem resolve_a64_branch {ops start finish} (h : A64History ops ops.length start finish)
    (hlabels : LocalLabels ops start.2.labels.val.length)
    (hp : start.2.fix_pos.val = [])
    (hl : start.2.fix_label.val.length = start.2.fix_pos.val.length)
    (hk : start.2.fix_kind.val.length = start.2.fix_pos.val.length)
    (hsentinel : finish.1.buf.val.length < U32.max)
    (hsize : finish.1.buf.val.length < start.1.buf.val.length + 1048576)
    (k : Nat) (hidx : k < finish.2.fix_pos.val.length) : Nonempty (A64ResolvedBranch h k) := by
  let p := finish.2.fix_pos.val[k]'hidx
  have hfind : (h.atOp ops.length).2.fix_pos.val[k]? = some p := by
    rw [h.last]
    exact List.getElem?_eq_getElem hidx
  obtain ⟨i, hi, cc, l, hrecord, hop, vp, hn, hrec, hw⟩ :=
    h.fix_origin hp hl hk (Nat.le_refl _) hfind
  rw [h.last] at hrec
  obtain ⟨j, hj⟩ := hlabels.target i cc l hop
  obtain ⟨t, ht, vt, _⟩ := h.label_at hj
    (fun j' h' => hlabels.unique _ _ _ h' hj) (hlabels.inRange _ _ hj)
  have hj' := getSome_lt hj
  have hle (i : Nat) (hi : i ≤ ops.length) :
      start.1.buf.val.length ≤ h.addr i ∧ h.addr i ≤ finish.1.buf.val.length := by
    have hf : h.addr 0 = start.1.buf.val.length := by simp [A64History.addr, h.first]
    have hl : h.addr ops.length = finish.1.buf.val.length := by simp [A64History.addr, h.last]
    exact ⟨hf ▸ h.addr_mono (Nat.zero_le i) hi, hl ▸ h.addr_mono hi (Nat.le_refl _)⟩
  have hpi := hle i (by omega)
  have htj := hle j (by omega)
  have hne : t ≠ core.num.U32.MAX := by
    intro he
    have hv := congrArg UScalar.val he
    have hmax : (core.num.U32.MAX : Std.U32).val = U32.max := by rw [u32_max_eq]; decide
    rw [hmax, vt] at hv
    omega
  have hm : t.val % 4 = p.val % 4 := by
    rw [vp, vt, h.addr_aligned (Nat.zero_le i) (by omega), h.addr_aligned (Nat.zero_le j) (by omega)]
  let d : Int := ((t.val : Int) - p.val) / 4
  have hd : (t.val : Int) - p.val = 4 * d := by
    dsimp [d]
    omega
  have hrange : A64BranchRange cc d := by
    cases cc <;> simp only [A64BranchRange] <;> norm_num <;> omega
  exact ⟨⟨i, j, cc, l, p, t, d, hi, hop, hj, hrecord, vp, vt, hn,
    ⟨hrec.pos, ⟨l, hrec.label, ht⟩, hrec.kind, hne, hd, hrange⟩, hw⟩⟩

end BeamcProofs.Sim
