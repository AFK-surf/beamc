/- The extracted x86-64 first pass emits one chunk per source operation. -/
import BeamcProofs.Sim.MachToIsa.X86EmitBranch

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.X86
open encode.x86_64 (OpsState)

inductive X86Emission : mach.MachOp → Em → OpsState → Em → OpsState → Prop where
  | label {l e st p} : p.val = e.buf.val.length →
      X86Emission (.Label l) e st e { st with labels := st.labels.set (UScalar.cast .Usize l) p }
  | branch {cc l e st e' st' p} : e'.buf.val = e.buf.val ++ x86BranchBytes cc 0 →
      p.val = e.buf.val.length + (x86BranchOpcode cc).length → st'.fix_pos.val = st.fix_pos.val ++ [p] →
      st'.fix_label.val = st.fix_label.val ++ [l] → st'.labels = st.labels → st'.bad = st.bad →
      X86Emission (localBranchOp cc l) e st e' st'
  | straight {op e st e' bs} : Straight op → BlockX86 bs (effOp op) (EffPre op) → bs.length ≤ 10 →
      e'.buf.val = e.buf.val ++ bs → X86DebitEncoding op bs → X86Emission op e st e' st

theorem x86_branch_len (cc : Option mach.Cond) (d : BitVec 32) :
    (x86BranchBytes cc d).length = (x86BranchOpcode cc).length + 4 := by
  simp [x86BranchBytes, le32]

private theorem emission_bounds {op e st e' st'} (he : X86Emission op e st e' st') :
    e'.buf.val.length ≤ e.buf.val.length + 10 ∧ st'.labels.val.length = st.labels.val.length ∧
    st'.fix_pos.val.length ≤ st.fix_pos.val.length + 1 ∧
    st'.fix_label.val.length ≤ st.fix_label.val.length + 1 := by
  cases he with
  | label => simp
  | @branch cc _ _ _ _ _ _ hb _ hp hl hlabels _ =>
    cases cc <;> simp [hb, x86BranchBytes, x86BranchOpcode, le32, hp, hl, hlabels]
  | straight _ _ hn hb _ => simp [hb]; exact hn

theorem x86_emit_op (e : Em) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hf : FragX86 op)
    (hl : ∀ l, op = .Label l → l.val < st.labels.val.length)
    (hb : e.buf.val.length + 10 ≤ U32.max)
    (hp : st.fix_pos.val.length + 1 ≤ U32.max) (hfl : st.fix_label.val.length + 1 ≤ U32.max) :
    ∃ e' st', encode.x86_64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      X86Emission op e st e' st' := by
  by_cases hs : Straight op
  · obtain ⟨e', bs, he, hbytes, hlen, hrun⟩ := x86_emit_op_straight e st ops i pb op hop hs hf hb
    refine ⟨e', st, he, .straight hs hrun hlen hbytes ?_⟩
    intro imm same
    subst op
    obtain ⟨encoded, ⟨emitted, emit, bytes⟩, _, decoded⟩ :=
      BeamcProofs.X86.alu_ri_spec e .Sub 14#u8 imm (by intro different; cases different) (by omega)
    have actual : encode.x86_64.emit_op e st ops i pb = ok (1#usize, emitted, st) := by
      simp only [encode.x86_64.emit_op, slice_index_ok' ops i _ hop, bind_ok, emit]
    have same := congrArg (fun result : Usize × Em × OpsState => result.2.1)
      (ok_injective (he.symm.trans actual))
    change e' = emitted at same
    rw [← same] at bytes
    have matched := List.append_cancel_left (hbytes.symm.trans bytes)
    have digit : (5#u8).bv.setWidth 4 = 5 := by decide
    have pinned : (14#u8).bv.setWidth 4 = 14 := by decide
    simpa only [← matched, aluDigit, digit, pinned] using decoded
  · cases op with
    | Label l =>
      obtain ⟨p, vp, he⟩ := x86_emit_op_label e st ops i pb l hop (hl _ rfl) (by omega)
      exact ⟨_, _, he, .label vp⟩
    | Jmp l =>
      obtain ⟨e', st', p, he, hb, vp, hpos, hls, hlabels, _, _, _, _, hbad⟩ :=
        x86_emit_op_branch e st ops i pb l none hop (by omega) hp hfl
      exact ⟨e', st', he, .branch (cc := none) hb vp hpos hls hlabels hbad⟩
    | Jcc cc l =>
      obtain ⟨e', st', p, he, hb, vp, hpos, hls, hlabels, _, _, _, _, hbad⟩ :=
        x86_emit_op_branch e st ops i pb l (some cc) hop (by omega) hp hfl
      exact ⟨e', st', he, .branch (cc := some cc) hb vp hpos hls hlabels hbad⟩
    | _ => exact False.elim (hs trivial)

inductive X86Prefix (ops : List mach.MachOp) (e0 : Em) (st0 : OpsState) :
    Nat → Em → OpsState → Prop where
  | nil : X86Prefix ops e0 st0 0 e0 st0
  | snoc {i e st op e' st'} : X86Prefix ops e0 st0 i e st → ops[i]? = some op →
      X86Emission op e st e' st' → X86Prefix ops e0 st0 (i + 1) e' st'

theorem X86Prefix.bounds {ops e0 st0 i e st} (h : X86Prefix ops e0 st0 i e st) :
    e.buf.val.length ≤ e0.buf.val.length + 10 * i ∧ st.labels.val.length = st0.labels.val.length ∧
    st.fix_pos.val.length ≤ st0.fix_pos.val.length + i ∧
    st.fix_label.val.length ≤ st0.fix_label.val.length + i := by
  induction h with
  | nil => simp
  | snoc _ _ he ih =>
    obtain ⟨hb, hs, hp, hl⟩ := emission_bounds he
    obtain ⟨ib, il, ip, ifl⟩ := ih
    exact ⟨by omega, hs.trans il, by omega, by omega⟩

theorem x86_emit_loop (e0 : Em) (st0 : OpsState) (ops : Slice mach.MachOp) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragX86 op)
    (hl : ∀ (i : Nat) (l : Std.U32), ops.val[i]? = some (mach.MachOp.Label l) → l.val < st0.labels.val.length)
    (hb : e0.buf.val.length + 10 * ops.val.length ≤ U32.max)
    (hp : st0.fix_pos.val.length + ops.val.length ≤ U32.max)
    (hfl : st0.fix_label.val.length + ops.val.length ≤ U32.max) :
    ∃ e st, encode.x86_64.emit_ops_loop0 e0 ops pb st0 0#usize = ok (e, st) ∧
      X86Prefix ops.val e0 st0 ops.val.length e st := by
  let I (x : Em × OpsState × Std.Usize) : Prop :=
    x.2.2.val ≤ ops.val.length ∧ X86Prefix ops.val e0 st0 x.2.2.val x.1 x.2.1
  let Q (o : Em × OpsState) : Prop := X86Prefix ops.val e0 st0 ops.val.length o.1 o.2
  have hloop : WP.spec (encode.x86_64.emit_ops_loop0 e0 ops pb st0 0#usize) Q := by
    unfold encode.x86_64.emit_ops_loop0
    apply loop.spec_decr_nat (fun x : Em × OpsState × Std.Usize => ops.val.length - x.2.2.val) I
    · rintro ⟨e, st, i⟩ ⟨hi, hprefix⟩
      change i.val ≤ ops.val.length at hi
      change X86Prefix ops.val e0 st0 i.val e st at hprefix
      unfold encode.x86_64.emit_ops_loop0.body
      by_cases hlt : i < ops.len
      · have hlt' : i.val < ops.val.length := hlt
        let op := ops.val[i.val]'hlt'
        have hget : ops.val[i.val]? = some op := List.getElem?_eq_getElem hlt'
        obtain ⟨eb, es, ep, ef⟩ := hprefix.bounds
        obtain ⟨e', st', he, hemit⟩ := x86_emit_op e st ops i pb op hget
          (hf _ _ hget) (by intro l h; rw [h] at hget; rw [es]; exact hl _ _ hget)
          (by omega) (by omega) (by omega)
        obtain ⟨i', hs, vs⟩ := uadd_ok i 1#usize (by
          have := ops.property
          rw [UScalar.max_USize_eq]
          change i.val + 1 ≤ Usize.max
          omega)
        simp only [hlt, ite_true, he, bind_ok]
        change WP.spec (Aeneas.Std.bind (i + 1#usize) (fun next => ok (cont (e', st', next)))) _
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
