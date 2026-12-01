/- A prefix invariant of the AArch64 encoder's first pass. -/
import BeamcProofs.Sim.MachToIsa.A64EmitBranch

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64
open encode.aarch64 (A64Emitter OpsState)

/-- One recorded source op, with its exact byte image and changes to the fixup tables. -/
inductive A64Emission : mach.MachOp → A64Emitter → OpsState → A64Emitter → OpsState → Prop where
  | label {l e st p} : p.val = e.buf.val.length →
      A64Emission (.Label l) e st e
        { st with labels := st.labels.set (UScalar.cast .Usize l) p }
  | branch {cc l e st e' st' p} : e'.buf.val = e.buf.val ++ le32 (a64Placeholder cc) →
      p.val = e.buf.val.length → st'.fix_pos.val = st.fix_pos.val ++ [p] →
      st'.fix_label.val = st.fix_label.val ++ [l] → st'.fix_kind.val = st.fix_kind.val ++ [a64FixKind cc] →
      st'.labels = st.labels → st'.sp_pcs = st.sp_pcs → st'.relocs = st.relocs →
      st'.func_fixups = st.func_fixups → st'.bad = st.bad →
      A64Emission (localBranchOp cc l) e st e' st'
  | straight {op e st e' ws} : Straight op → BlockA64 ws (effOp op) → ws.length ≤ 5 →
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten → A64Emission op e st e' st

private theorem emission_bounds {op e st e' st'} (he : A64Emission op e st e' st') :
    e'.buf.val.length ≤ e.buf.val.length + 20 ∧
    st'.labels.val.length = st.labels.val.length ∧
    st'.fix_pos.val.length ≤ st.fix_pos.val.length + 1 ∧
    st'.fix_label.val.length ≤ st.fix_label.val.length + 1 ∧
    st'.fix_kind.val.length ≤ st.fix_kind.val.length + 1 := by
  cases he with
  | label hp => simp
  | branch hb _ hp hl hk hlabels _ _ _ _ => simp [hb, le32, hp, hl, hk, hlabels]
  | straight _ _ hlen hb => simp only [hb, List.length_append, flat_len, true_and]; omega

theorem a64_emit_op (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hf : FragA64 op)
    (hl : ∀ l, op = .Label l → l.val < st.labels.val.length)
    (hnf : ∀ d s, op = .MovRR d s → NoFuse d (ops.val[i.val + 1]?))
    (hb : e.buf.val.length + 20 ≤ U32.max)
    (hp : st.fix_pos.val.length + 1 ≤ U32.max)
    (hfl : st.fix_label.val.length + 1 ≤ U32.max)
    (hk : st.fix_kind.val.length + 1 ≤ U32.max) :
    ∃ e' st', encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      A64Emission op e st e' st' := by
  by_cases hs : Straight op
  · obtain ⟨e', ws, he, hbytes, hlen, hrun⟩ := emit_op_straight e st ops i pb op hop hs hf hnf hb
    exact ⟨e', st, he, .straight hs hrun hlen hbytes⟩
  · cases op with
    | Label l =>
      obtain ⟨st', he, p, vp, rfl⟩ := emit_op_label e st ops i pb l hop (hl _ rfl) (by omega)
      exact ⟨_, _, he, .label vp⟩
    | Jmp l =>
      obtain ⟨e', st', p, he, hb, vp, hpos, hls, hkind, hlabels, hsp, hr, hf, hbad⟩ :=
        emit_op_branch e st ops i pb l none hop (by omega) hp hfl hk
      exact ⟨e', st', he, .branch (cc := none) hb vp hpos hls hkind hlabels hsp hr hf hbad⟩
    | Jcc cc l =>
      obtain ⟨e', st', p, he, hb, vp, hpos, hls, hkind, hlabels, hsp, hr, hf, hbad⟩ :=
        emit_op_branch e st ops i pb l (some cc) hop (by omega) hp hfl hk
      exact ⟨e', st', he, .branch (cc := some cc) hb vp hpos hls hkind hlabels hsp hr hf hbad⟩
    | _ => exact False.elim (hs trivial)

/-- From the start state to the current byte buffer, one emission for each consumed source op. -/
inductive A64Prefix (ops : List mach.MachOp) (e0 : A64Emitter) (st0 : OpsState) :
    Nat → A64Emitter → OpsState → Prop where
  | nil : A64Prefix ops e0 st0 0 e0 st0
  | snoc {i e st op e' st'} : A64Prefix ops e0 st0 i e st → ops[i]? = some op →
      A64Emission op e st e' st' → A64Prefix ops e0 st0 (i + 1) e' st'

theorem A64Prefix.bounds {ops e0 st0 i e st} (h : A64Prefix ops e0 st0 i e st) :
    e.buf.val.length ≤ e0.buf.val.length + 20 * i ∧
    st.labels.val.length = st0.labels.val.length ∧
    st.fix_pos.val.length ≤ st0.fix_pos.val.length + i ∧
    st.fix_label.val.length ≤ st0.fix_label.val.length + i ∧
    st.fix_kind.val.length ≤ st0.fix_kind.val.length + i := by
  induction h with
  | nil => simp
  | snoc _ _ he ih =>
    obtain ⟨hb, hs, hp, hl, hk⟩ := emission_bounds he
    obtain ⟨ib, il, ip, ifl, ik⟩ := ih
    exact ⟨by omega, hs.trans il, by omega, by omega, by omega⟩

theorem a64_emit_loop (e0 : A64Emitter) (st0 : OpsState) (ops : Slice mach.MachOp) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (hl : ∀ (i : Nat) (l : Std.U32), ops.val[i]? = some (mach.MachOp.Label l) → l.val < st0.labels.val.length)
    (hnf : ∀ (i : Nat) (d s : Std.U8), ops.val[i]? = some (mach.MachOp.MovRR d s) → NoFuse d (ops.val[i + 1]?))
    (hb : e0.buf.val.length + 20 * ops.val.length ≤ U32.max)
    (hp : st0.fix_pos.val.length + ops.val.length ≤ U32.max)
    (hfl : st0.fix_label.val.length + ops.val.length ≤ U32.max)
    (hk : st0.fix_kind.val.length + ops.val.length ≤ U32.max) :
    ∃ e st, encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize = ok (e, st) ∧
      A64Prefix ops.val e0 st0 ops.val.length e st := by
  let I (x : A64Emitter × OpsState × Std.Usize) : Prop :=
    x.2.2.val ≤ ops.val.length ∧ A64Prefix ops.val e0 st0 x.2.2.val x.1 x.2.1
  let Q (out : A64Emitter × OpsState) : Prop := A64Prefix ops.val e0 st0 ops.val.length out.1 out.2
  have hloop : WP.spec (encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize) Q := by
    unfold encode.aarch64.emit_ops_loop0
    apply loop.spec_decr_nat (fun x : A64Emitter × OpsState × Std.Usize => ops.val.length - x.2.2.val) I
    · rintro ⟨e, st, i⟩ ⟨hi, hprefix⟩
      change i.val ≤ ops.val.length at hi
      change A64Prefix ops.val e0 st0 i.val e st at hprefix
      unfold encode.aarch64.emit_ops_loop0.body
      by_cases hlt : i < ops.len
      · have hlt' : i.val < ops.val.length := hlt
        let op := ops.val[i.val]'hlt'
        have hget : ops.val[i.val]? = some op := List.getElem?_eq_getElem hlt'
        obtain ⟨eb, es, ep, ef, ek⟩ := hprefix.bounds
        obtain ⟨e', st', he, hemit⟩ := a64_emit_op e st ops i pb op hget
          (hf _ _ hget) (by intro l h; rw [h] at hget; rw [es]; exact hl _ _ hget)
          (by intro d s h; rw [h] at hget; exact hnf _ _ _ hget)
          (by omega) (by omega) (by omega) (by omega)
        obtain ⟨i', hs, vs⟩ := uadd_ok i 1#usize (by
          have := ops.property
          rw [UScalar.max_USize_eq]
          change i.val + 1 ≤ Usize.max
          omega)
        simp only [hlt, ite_true, he, bind_ok]
        change WP.spec (Aeneas.Std.bind (i + 1#usize) (fun next =>
          ok (cont (e', st', next)))) _
        simp only [hs, bind_ok, WP.spec_ok, I]
        change i'.val = i.val + 1 at vs
        exact ⟨⟨by omega, vs ▸ .snoc hprefix hget hemit⟩, by omega⟩
      · have hge : ¬ i.val < ops.val.length := hlt
        have hi' : i.val = ops.val.length := by omega
        simp only [hlt, ite_false, WP.spec_ok, Q]
        exact hi' ▸ hprefix
    · exact ⟨Nat.zero_le _, .nil⟩
  obtain ⟨⟨e, st⟩, he, htrace⟩ := result_spec_ok hloop
  exact ⟨e, st, he, htrace⟩

end BeamcProofs.Sim
