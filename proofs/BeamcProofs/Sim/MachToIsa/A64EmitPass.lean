/- A prefix invariant of the AArch64 encoder's first pass. -/
import BeamcProofs.Sim.MachToIsa.A64EmitBranch
import BeamcProofs.Sim.MachToIsa.A64Fuse

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim

open beamc_core BeamcProofs BeamcProofs.A64
open encode.aarch64 (A64Emitter OpsState)

abbrev A64PendingMove := Option (Std.U8 × Std.U8)

/-- A fused move takes a source step without emitting bytes. Its successor then runs
the instruction block for the pair, starting from the registers before the move. -/
inductive A64StraightEffect : mach.MachOp → A64PendingMove → A64PendingMove → List (BitVec 32) → Prop
  | ordinary {op ws} : BlockA64 ws (effOp op) (EffPre op) → A64StraightEffect op none none ws
  | defer {d a} : A64StraightEffect (.MovRR d a) none (some (d, a)) []
  | fused {op d a ws} : BlockA64 ws (effFusedMove d a op)
      (fun m => EffPre op (m.set d.val (m.regs a.val))) →
      A64StraightEffect op (some (d, a)) none ws

/-- A pinned counter debit at a non-fused boundary emits one `SUBS`. -/
def A64DebitEncoding (op : mach.MachOp) (words : List (BitVec 32)) : Prop :=
  ∀ imm, op = .AluRI .Sub 27#u8 imm → 0 ≤ imm.val → imm.val < 4096 →
    ∃ word, words = [word] ∧ decodeA64 word = some (.addSubImm true true false 27 27 (imm.bv.setWidth 12))

/-- One recorded source op, with its exact byte image and changes to the fixup tables. -/
inductive A64Emission :
    mach.MachOp → A64Emitter → OpsState → A64Emitter → OpsState → A64PendingMove → A64PendingMove → Prop where
  | label {l e st p} : p.val = e.buf.val.length →
      A64Emission (.Label l) e st e
        { st with labels := st.labels.set (UScalar.cast .Usize l) p } none none
  | branch {cc l e st e' st' p} : e'.buf.val = e.buf.val ++ le32 (a64Placeholder cc) →
      p.val = e.buf.val.length → st'.fix_pos.val = st.fix_pos.val ++ [p] →
      st'.fix_label.val = st.fix_label.val ++ [l] → st'.fix_kind.val = st.fix_kind.val ++ [a64FixKind cc] →
      st'.labels = st.labels → st'.sp_pcs = st.sp_pcs → st'.relocs = st.relocs →
      st'.func_fixups = st.func_fixups → st'.bad = st.bad →
      A64Emission (localBranchOp cc l) e st e' st' none none
  | straight {op e st e' ws phaseIn phaseOut} : Straight op → A64StraightEffect op phaseIn phaseOut ws → ws.length ≤ 5 →
      e'.buf.val = e.buf.val ++ (ws.map le32).flatten → (phaseIn = none → A64DebitEncoding op ws) →
      A64Emission op e st e' st phaseIn phaseOut

private theorem emission_bounds {op e st e' st' phaseIn phaseOut} (he : A64Emission op e st e' st' phaseIn phaseOut) :
    e'.buf.val.length ≤ e.buf.val.length + 20 ∧
    st'.labels.val.length = st.labels.val.length ∧
    st'.fix_pos.val.length ≤ st.fix_pos.val.length + 1 ∧
    st'.fix_label.val.length ≤ st.fix_label.val.length + 1 ∧
    st'.fix_kind.val.length ≤ st.fix_kind.val.length + 1 := by
  cases he with
  | label hp => simp
  | branch hb _ hp hl hk hlabels _ _ _ _ => simp [hb, le32, hp, hl, hk, hlabels]
  | straight _ _ hlen hb _ => simp only [hb, List.length_append, flat_len, true_and]; omega

private theorem a64_emit_one (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
    (i : Std.Usize) (pb : Std.U32) (op : mach.MachOp)
    (hop : ops.val[i.val]? = some op) (hf : FragA64 op)
    (hl : ∀ l, op = .Label l → l.val < st.labels.val.length)
    (hnf : ∀ d s next, op = .MovRR d s → ops.val[i.val + 1]? = some next →
      A64Emitter.fuse_mov e d s next = ok (false, e))
    (hb : e.buf.val.length + 20 ≤ U32.max)
    (hp : st.fix_pos.val.length + 1 ≤ U32.max)
    (hfl : st.fix_label.val.length + 1 ≤ U32.max)
    (hk : st.fix_kind.val.length + 1 ≤ U32.max) :
    ∃ e' st', encode.aarch64.emit_op e st ops i pb = ok (1#usize, e', st') ∧
      A64Emission op e st e' st' none none := by
  by_cases hs : Straight op
  · obtain ⟨e', ws, he, hbytes, hlen, hrun⟩ := emit_op_straight e st ops i pb op hop hs hf.toS hnf hb
    refine ⟨e', st, he, .straight hs (.ordinary hrun) hlen hbytes ?_⟩
    intro _ imm same nonnegative fits
    subst op
    obtain ⟨emitted, word, emit, bytes, decoded⟩ :=
      alu_ri3_addsub_spec e true 27#u8 27#u8 imm nonnegative fits (by omega)
    have actual : encode.aarch64.emit_op e st ops i pb = ok (1#usize, emitted, st) := by
      simp only [encode.aarch64.emit_op, slice_index_ok' ops i _ hop, bind_ok,
        A64Emitter.alu_ri, addSubOp] at emit ⊢
      rw [emit, bind_ok]
    have same := congrArg (fun result : Usize × A64Emitter × OpsState => result.2.1)
      (ok_injective (he.symm.trans actual))
    change e' = emitted at same
    rw [← same] at bytes
    have flat : (ws.map le32).flatten = le32 word := List.append_cancel_left (hbytes.symm.trans bytes)
    have size := congrArg List.length flat
    simp only [flat_len, le32, List.length_cons, List.length_nil] at size
    have one : ws.length = 1 := by omega
    obtain ⟨other, rfl⟩ := List.length_eq_one_iff.mp one
    have loaded : fetch32 (le32 other) 0 = some other := by simpa using fetch32_le32 [] [] other
    have loadedWord : fetch32 (le32 word) 0 = some word := by simpa using fetch32_le32 [] [] word
    have eqBytes : le32 other = le32 word := by simpa using flat
    rw [eqBytes] at loaded
    have matched : other = word := Option.some.inj (loaded.symm.trans loadedWord)
    exact ⟨word, congrArg List.singleton matched, by simpa using decoded⟩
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
    Nat → A64Emitter → OpsState → A64PendingMove → Prop where
  | nil : A64Prefix ops e0 st0 0 e0 st0 none
  | snoc {i e st op e' st' phaseIn phaseOut} : A64Prefix ops e0 st0 i e st phaseIn → ops[i]? = some op →
      A64Emission op e st e' st' phaseIn phaseOut → A64Prefix ops e0 st0 (i + 1) e' st' phaseOut

theorem A64Prefix.bounds {ops e0 st0 i e st pending} (h : A64Prefix ops e0 st0 i e st pending) :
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

private theorem a64_emit_next {e0 st0 e st} (ops : Slice mach.MachOp) (pb : Std.U32)
    (i : Std.Usize) (op : mach.MachOp) (hget : ops.val[i.val]? = some op)
    (hprefix : A64Prefix ops.val e0 st0 i.val e st none)
    (hf : ∀ (j : Nat) (o : mach.MachOp), ops.val[j]? = some o → FragA64 o)
    (hl : ∀ l, op = .Label l → l.val < st.labels.val.length)
    (hb : e.buf.val.length + 20 ≤ U32.max) (hp : st.fix_pos.val.length + 1 ≤ U32.max)
    (hfl : st.fix_label.val.length + 1 ≤ U32.max) (hk : st.fix_kind.val.length + 1 ≤ U32.max) :
    ∃ (used : Std.Usize) (e' : A64Emitter) (st' : OpsState), encode.aarch64.emit_op e st ops i pb = ok (used, e', st') ∧
      0 < used.val ∧ i.val + used.val ≤ ops.val.length ∧
      A64Prefix ops.val e0 st0 (i.val + used.val) e' st' none := by
  have hi := getSome_lt hget
  have one (hnf : ∀ d a next, op = .MovRR d a → ops.val[i.val + 1]? = some next →
      A64Emitter.fuse_mov e d a next = ok (false, e)) :
      ∃ (used : Std.Usize) (e' : A64Emitter) (st' : OpsState), encode.aarch64.emit_op e st ops i pb = ok (used, e', st') ∧
        0 < used.val ∧ i.val + used.val ≤ ops.val.length ∧
        A64Prefix ops.val e0 st0 (i.val + used.val) e' st' none := by
    obtain ⟨e', st', he, hist⟩ := a64_emit_one e st ops i pb op hget (hf _ _ hget) hl hnf hb hp hfl hk
    exact ⟨1#usize, e', st', he, by decide, by change i.val + 1 ≤ _; omega, .snoc hprefix hget hist⟩
  by_cases hm : ∃ d a, op = mach.MachOp.MovRR d a
  · obtain ⟨d, a, rfl⟩ := hm
    have hreg := hf _ _ hget
    by_cases hg : A64Reg d.val ∧ A64Reg a.val
    · cases hnext : ops.val[i.val + 1]? with
      | none => exact one (by simp [hnext])
      | some next =>
        rcases a64_fuse_mov e d a next hg.1 hg.2 (hf _ _ hnext) hb with hno |
          ⟨e', ws, hyes, hbytes, hlen, hs, hblock⟩
        · apply one
          intro d' a' next' heq hn'
          cases heq
          rw [hnext] at hn'
          cases hn'
          exact hno
        · have hi' := getSome_lt hnext
          have he := a64_emit_fused e e' st ops i pb d a next hg.1 hg.2 hget hnext hyes
          have defer := A64Emission.straight (e := e) (st := st) (e' := e) (by trivial)
            (A64StraightEffect.defer (d := d) (a := a)) (by decide) (by simp) (by
              intro _ imm same; cases same)
          have fused := A64Emission.straight (st := st) hs
            (.fused (fun c p s m hb hp hr _ => hblock c p s m hb hp hr trivial)) hlen hbytes
            (by intro impossible; cases impossible)
          exact ⟨2#usize, e', st, he, by decide, by change i.val + 2 ≤ _; omega,
            .snoc (.snoc hprefix hget defer) hnext fused⟩
    · apply one
      intro d' a' next he _
      cases he
      have hfp : A64Fpr d.val ∨ A64Fpr a.val := by
        rcases hreg.1 with hd | hd <;> rcases hreg.2 with ha | ha
        · exact False.elim (hg ⟨hd, ha⟩)
        · exact .inr ha
        · exact .inl hd
        · exact .inl hd
      have ge31 (r : Std.U8) (hr : A64Fpr r.val) : r ≥ 31#u8 := by
        have := hr.1
        change 31 ≤ r.val
        omega
      rcases hfp with hd | ha
      · simp [A64Emitter.fuse_mov, ge31 d hd]
      · simp [A64Emitter.fuse_mov, ge31 a ha]
  · exact one (fun d a _ he _ => False.elim (hm ⟨d, a, he⟩))

theorem a64_emit_loop (e0 : A64Emitter) (st0 : OpsState) (ops : Slice mach.MachOp) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (hl : ∀ (i : Nat) (l : Std.U32), ops.val[i]? = some (mach.MachOp.Label l) → l.val < st0.labels.val.length)
    (hb : e0.buf.val.length + 20 * ops.val.length ≤ U32.max)
    (hp : st0.fix_pos.val.length + ops.val.length ≤ U32.max)
    (hfl : st0.fix_label.val.length + ops.val.length ≤ U32.max)
    (hk : st0.fix_kind.val.length + ops.val.length ≤ U32.max) :
    ∃ e st, encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize = ok (e, st) ∧
      A64Prefix ops.val e0 st0 ops.val.length e st none := by
  let I (x : A64Emitter × OpsState × Std.Usize) : Prop :=
    x.2.2.val ≤ ops.val.length ∧ A64Prefix ops.val e0 st0 x.2.2.val x.1 x.2.1 none
  let Q (out : A64Emitter × OpsState) : Prop := A64Prefix ops.val e0 st0 ops.val.length out.1 out.2 none
  have hloop : WP.spec (encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize) Q := by
    unfold encode.aarch64.emit_ops_loop0
    apply loop.spec_decr_nat (fun x : A64Emitter × OpsState × Std.Usize => ops.val.length - x.2.2.val) I
    · rintro ⟨e, st, i⟩ ⟨hi, hprefix⟩
      change i.val ≤ ops.val.length at hi
      change A64Prefix ops.val e0 st0 i.val e st none at hprefix
      unfold encode.aarch64.emit_ops_loop0.body
      by_cases hlt : i < ops.len
      · have hlt' : i.val < ops.val.length := hlt
        let op := ops.val[i.val]'hlt'
        have hget : ops.val[i.val]? = some op := List.getElem?_eq_getElem hlt'
        obtain ⟨eb, es, ep, ef, ek⟩ := hprefix.bounds
        obtain ⟨used, e', st', he, hpos, hbound, hem⟩ := a64_emit_next ops pb i op hget hprefix hf
          (by intro l h; rw [h] at hget; rw [es]; exact hl _ _ hget)
          (by omega) (by omega) (by omega) (by omega)
        obtain ⟨i', hs, vs⟩ := uadd_ok i used (by
          have := ops.property
          rw [UScalar.max_USize_eq]
          omega)
        simp only [hlt, ite_true, he, bind_ok]
        change WP.spec (Aeneas.Std.bind (i + used) (fun next => ok (cont (e', st', next)))) _
        simp only [hs, bind_ok, WP.spec_ok, I]
        exact ⟨⟨by omega, vs ▸ hem⟩, by omega⟩
      · have hge : ¬ i.val < ops.val.length := hlt
        have hi' : i.val = ops.val.length := by omega
        simp only [hlt, ite_false, WP.spec_ok, Q]
        exact hi' ▸ hprefix
    · exact ⟨Nat.zero_le _, .nil⟩
  obtain ⟨⟨e, st⟩, he, htrace⟩ := result_spec_ok hloop
  exact ⟨e, st, he, htrace⟩

end BeamcProofs.Sim
