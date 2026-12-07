/- The extracted AArch64 encoder computes a forward simulation of the local machine fragment. -/
import BeamcProofs.Sim.MachToIsa.A64FinalLayout

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec.Mach
open encode.aarch64 (A64Emitter OpsState)

private theorem emission_bad {op e st e' st' phaseIn phaseOut} (h : A64Emission op e st e' st' phaseIn phaseOut) :
    st'.bad = st.bad := by
  cases h with
  | label => rfl
  | straight => rfl
  | branch _ _ _ _ _ _ _ _ _ hb => exact hb

private theorem prefix_bad {ops e0 st0 n e st pending} (h : A64Prefix ops e0 st0 n e st pending) : st.bad = st0.bad := by
  induction h with
  | nil => rfl
  | snoc _ _ he ih => exact (emission_bad he).trans ih

/-- Successful emission exposes the patched layout, pending move phases,
and the decoded reduction debits at non-fused boundaries. -/
theorem a64_emit_ops_layout (e0 : A64Emitter) (ops : Slice mach.MachOp)
    (numLabels : Std.U32) (numSafepoints : Std.Usize) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (hl : LocalLabels ops.val numLabels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576) :
    ∃ out e addr pending, encode.aarch64.emit_ops e0 ops numLabels numSafepoints pb = ok (out, e) ∧
      out.bad = false ∧ addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧ pending ops.val.length = none ∧
      A64Layout ops.val e.buf.val addr pending := by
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
      fix_kind := alloc.vec.Vec.new _, sp_pcs := sps, relocs := alloc.vec.Vec.new _,
      func_fixups := alloc.vec.Vec.new _, saved_csr_mask := 0#u8, bad := false }
  have hlabelInit : st0.labels.val.length = numLabels.val := hlen
  have hcost : ops.val.length ≤ U32.max := by omega
  obtain ⟨e1, st, he1, hprefix⟩ := a64_emit_loop e0 st0 ops pb hf
    (by intro i l h; rw [hlabelInit]; exact hl.inRange i l h) (by omega)
    (by simpa [st0] using hcost) (by simpa [st0] using hcost) (by simpa [st0] using hcost)
  have hbad := prefix_bad hprefix
  obtain ⟨hist, hpending⟩ := hprefix.history
  have hb := hprefix.bounds.1
  have hlabels' : LocalLabels ops.val st0.labels.val.length := hlabelInit.symm ▸ hl
  have resolved (k : Fin st.fix_pos.val.length) : Nonempty (A64ResolvedBranch hist k.val) :=
    resolve_a64_branch hist hlabels' rfl rfl rfl
      (by change e1.buf.val.length < U32.max; omega)
      (by change e1.buf.val.length < e0.buf.val.length + 1048576; omega) k.val k.isLt
  let plan : A64Plan hist := fun k => Classical.choice (resolved k)
  obtain ⟨e, he, hpatch⟩ := a64_patch_loop e1 st plan.fixups
  have layout := a64_layout_after_patch hist hlabels' rfl rfl plan hpatch
  refine ⟨⟨st.sp_pcs, st.relocs, st.func_fixups, st.bad⟩, e, hist.addr, hist.pending, ?_,
    hbad, by simp [A64History.addr, hist.first], hist.firstPending, hpending, layout⟩
  unfold encode.aarch64.emit_ops
  dsimp only [labelCount] at hlabels
  simp only [lift, bind_ok, hlabels, hsps]
  change Aeneas.Std.bind (encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize) (fun first =>
    Aeneas.Std.bind (encode.aarch64.emit_ops_loop1 first.1 first.2 0#usize) (fun last =>
      ok ((⟨last.2.1, last.2.2.1, last.2.2.2.1, last.2.2.2.2⟩ : encode.aarch64.OpsOut), last.1))) = _
  rw [he1, bind_ok]
  change Aeneas.Std.bind (encode.aarch64.emit_ops_loop1 e1 st 0#usize) _ = _
  rw [he, bind_ok]

/-- The patched layout simulates every Mach step of the fragment. -/
theorem a64_emit_ops_sim (e0 : A64Emitter) (ops : Slice mach.MachOp)
    (numLabels : Std.U32) (numSafepoints : Std.Usize) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (hl : LocalLabels ops.val numLabels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576) :
    ∃ out e addr pending, encode.aarch64.emit_ops e0 ops numLabels numSafepoints pb = ok (out, e) ∧
      out.bad = false ∧ addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧ pending ops.val.length = none ∧
      SimMachToIsa (machLTS ops.val) (a64LTS e.buf.val) (A64FusedMatch addr pending) := by
  obtain ⟨out, e, addr, pending, emitted, valid, entry, first, last, layout⟩ :=
    a64_emit_ops_layout e0 ops numLabels numSafepoints pb hf hl hbuf hsize
  exact ⟨out, e, addr, pending, emitted, valid, entry, first, last, sim_a64_of_layout layout⟩

end BeamcProofs.Sim
