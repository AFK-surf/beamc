/- The extracted x86-64 encoder computes a forward simulation of the local machine fragment. -/
import BeamcProofs.Sim.MachToIsa.X86FinalLayout

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec.Mach
open BeamcProofs.X86
open encode.x86_64 (OpsState)

private theorem emission_bad {op e st e' st'} (h : X86Emission op e st e' st') :
    st'.bad = st.bad := by
  cases h with
  | label => rfl
  | straight => rfl
  | branch _ _ _ _ _ hb => exact hb

private theorem prefix_bad {ops e0 st0 n e st} (h : X86Prefix ops e0 st0 n e st) : st.bad = st0.bad := by
  induction h with
  | nil => rfl
  | snoc _ _ he ih => exact (emission_bad he).trans ih

/-- Successful emission exposes the patched layout, including the decoded
reduction debits at their actual byte addresses. -/
theorem x86_emit_ops_layout (e0 : Em) (ops : Slice mach.MachOp)
    (numLabels : Std.U32) (numSafepoints : Std.Usize) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragX86 op)
    (hl : LocalLabels ops.val numLabels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648) :
    ∃ out e addr, encode.x86_64.emit_ops e0 ops numLabels numSafepoints pb = ok (out, e) ∧
      out.bad = false ∧ addr 0 = e0.buf.val.length ∧
      X86Layout ops.val e.buf.val addr := by
  let labelCount := UScalar.cast .Usize numLabels
  obtain ⟨labels, hlabels, hvlabels⟩ := result_spec_ok (alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) labelCount core.num.U32.MAX rfl)
  obtain ⟨sps, hsps, _⟩ := result_spec_ok (alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) numSafepoints core.num.U32.MAX rfl)
  have hlen : labels.val.length = numLabels.val := by
    rw [hvlabels, List.resize_length]
    exact U32.cast_Usize_val_eq numLabels
  let st0 : OpsState :=
    { labels := labels, fix_pos := alloc.vec.Vec.new _, fix_label := alloc.vec.Vec.new _,
      sp_pcs := sps, relocs := alloc.vec.Vec.new _,
      func_fixups := alloc.vec.Vec.new _, sym_fixups := alloc.vec.Vec.new _, saved_csr_mask := 0#u8, bad := false }
  have hlabelInit : st0.labels.val.length = numLabels.val := hlen
  have hcost : ops.val.length ≤ U32.max := by omega
  obtain ⟨e1, st, he1, hprefix⟩ := x86_emit_loop e0 st0 ops pb hf
    (by intro i l h; rw [hlabelInit]; exact hl.inRange i l h) (by omega)
    (by simpa [st0] using hcost) (by simpa [st0] using hcost)
  have hbad := prefix_bad hprefix
  obtain ⟨hist⟩ := hprefix.history
  have hb := hprefix.bounds.1
  have hlabels' : LocalLabels ops.val st0.labels.val.length := hlabelInit.symm ▸ hl
  have resolved (k : Fin st.fix_pos.val.length) : Nonempty (X86ResolvedBranch hist k.val) :=
    resolve_x86_branch hist hlabels' rfl rfl
      (by change e1.buf.val.length < U32.max; omega)
      (by change e1.buf.val.length < e0.buf.val.length + 2147483648; omega) k.val k.isLt
  let plan : X86Plan hist := fun k => Classical.choice (resolved k)
  obtain ⟨e, he, hpatch⟩ := x86_patch_loop plan (by change e1.buf.val.length ≤ U32.max; omega)
  have layout := x86_layout_after_patch hist hlabels' rfl plan hpatch
  refine ⟨⟨st.sp_pcs, st.relocs, st.func_fixups, st.sym_fixups, st.bad⟩, e, hist.addr, ?_,
    hbad, by simp [X86History.addr, hist.first], layout⟩
  unfold encode.x86_64.emit_ops
  dsimp only [labelCount] at hlabels
  simp only [lift, bind_ok, hlabels, hsps]
  change Aeneas.Std.bind (encode.x86_64.emit_ops_loop0 e0 ops pb st0 0#usize) (fun first =>
    Aeneas.Std.bind (encode.x86_64.emit_ops_loop1 first.1 first.2 0#usize) (fun last =>
      ok ((⟨last.2.1, last.2.2.1, last.2.2.2.1, last.2.2.2.2.1, last.2.2.2.2.2⟩ : encode.x86_64.OpsOut), last.1))) = _
  rw [he1, bind_ok]
  change Aeneas.Std.bind (encode.x86_64.emit_ops_loop1 e1 st 0#usize) _ = _
  rw [he, bind_ok]

/-- The patched layout simulates every Mach step of the fragment. -/
theorem x86_emit_ops_sim (e0 : Em) (ops : Slice mach.MachOp)
    (numLabels : Std.U32) (numSafepoints : Std.Usize) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragX86 op)
    (hl : LocalLabels ops.val numLabels.val)
    (hbuf : e0.buf.val.length + 10 * ops.val.length < U32.max)
    (hsize : 10 * ops.val.length < 2147483648) :
    ∃ out e addr, encode.x86_64.emit_ops e0 ops numLabels numSafepoints pb = ok (out, e) ∧
      out.bad = false ∧ addr 0 = e0.buf.val.length ∧
      SimMachToIsa (machLTS ops.val) (x86LTS e.buf.val) (X86Match addr) := by
  obtain ⟨out, e, addr, emitted, valid, entry, layout⟩ :=
    x86_emit_ops_layout e0 ops numLabels numSafepoints pb hf hl hbuf hsize
  exact ⟨out, e, addr, emitted, valid, entry, sim_x86_of_layout layout⟩

end BeamcProofs.Sim
