import BeamcProofs.Sim.MachToIsa.A64Program

namespace BeamcProofs.Sim.A64Recorded

open Aeneas Aeneas.Std Result ControlFlow
open beamc_core BeamcProofs.A64
open encode.aarch64 (OpsState A64Emitter)

private theorem emit_one (e : A64Emitter) (st : OpsState) (ops : Slice mach.MachOp)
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
  · obtain ⟨e', ws, he, hbytes, hlen, hrun⟩ := emit_op_straight e st ops i pb op hop hs hf hnf hb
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


private def Recorded (ops : Slice mach.MachOp) (pb : U32) (n : Nat)
    (start finish : A64Emitter × OpsState) : Prop :=
  ∃ h : A64History ops.val n start finish,
    h.pending n = none ∧
    ∀ i : Usize, i.val < n →
      encode.aarch64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i pb =
        ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2)

private theorem record_next {ops pb j e st next nextState e0 st0 op}
    (old : Recorded ops pb j.val (e0, st0) (e, st))
    (row : ops.val[j.val]? = some op)
    (executed : encode.aarch64.emit_op e st ops j pb = ok (1#usize, next, nextState))
    (emission : A64Emission op e st next nextState none none) :
    Recorded ops pb (j.val + 1) (e0, st0) (next, nextState) := by
  obtain ⟨h, active, steps⟩ := old
  let snapshots (i : Nat) := if i ≤ j.val then h.atOp i else (next, nextState)
  let pending (i : Nat) := if i ≤ j.val then h.pending i else none
  refine ⟨⟨snapshots, pending, by simp [pending, h.firstPending], by simp [snapshots, h.first],
    by simp [snapshots], ?_⟩, by simp [pending], ?_⟩
  · intro i operation bounded atRow
    by_cases atLast : i = j.val
    · subst i
      obtain rfl := Option.some.inj (row.symm.trans atRow)
      simpa [snapshots, h.last, pending, active] using emission
    · have earlier : i < j.val := by omega
      simpa [snapshots, pending, earlier.le, Nat.succ_le_of_lt earlier] using
        h.step i operation earlier atRow
  · intro i bounded
    by_cases atLast : i.val = j.val
    · have same : i = j := UScalar.eq_of_val_eq atLast
      subst i
      simpa [snapshots, h.last] using executed
    · have earlier : i.val < j.val := by omega
      simpa [snapshots, earlier.le, Nat.succ_le_of_lt earlier] using steps i earlier

private theorem emit_recorded_loop (e0 : A64Emitter) (st0 : OpsState) (ops : Slice mach.MachOp) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (unfused : ∀ (i : Nat) d s, ops.val[i]? ≠ some (mach.MachOp.MovRR d s))
    (hl : ∀ (i : Nat) (l : Std.U32), ops.val[i]? = some (mach.MachOp.Label l) → l.val < st0.labels.val.length)
    (hb : e0.buf.val.length + 20 * ops.val.length ≤ U32.max)
    (hp : st0.fix_pos.val.length + ops.val.length ≤ U32.max)
    (hfl : st0.fix_label.val.length + ops.val.length ≤ U32.max)
    (hk : st0.fix_kind.val.length + ops.val.length ≤ U32.max) :
    ∃ e st, encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize = ok (e, st) ∧
      A64Prefix ops.val e0 st0 ops.val.length e st none ∧ Recorded ops pb ops.val.length (e0, st0) (e, st) := by
  let I (x : A64Emitter × OpsState × Std.Usize) : Prop :=
    x.2.2.val ≤ ops.val.length ∧ (A64Prefix ops.val e0 st0 x.2.2.val x.1 x.2.1 none ∧ Recorded ops pb x.2.2.val (e0, st0) (x.1, x.2.1))
  let Q (o : A64Emitter × OpsState) : Prop := A64Prefix ops.val e0 st0 ops.val.length o.1 o.2 none ∧ Recorded ops pb ops.val.length (e0, st0) o
  have hloop : WP.spec (encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize) Q := by
    unfold encode.aarch64.emit_ops_loop0
    apply loop.spec_decr_nat (fun x : A64Emitter × OpsState × Std.Usize => ops.val.length - x.2.2.val) I
    · rintro ⟨e, st, i⟩ ⟨hi, hprefix, recorded⟩
      change i.val ≤ ops.val.length at hi
      change A64Prefix ops.val e0 st0 i.val e st none at hprefix
      unfold encode.aarch64.emit_ops_loop0.body
      by_cases hlt : i < ops.len
      · have hlt' : i.val < ops.val.length := hlt
        let op := ops.val[i.val]'hlt'
        have hget : ops.val[i.val]? = some op := List.getElem?_eq_getElem hlt'
        obtain ⟨eb, es, ep, ef, ek⟩ := hprefix.bounds
        obtain ⟨e', st', he, hemit⟩ := emit_one e st ops i pb op hget
          (hf _ _ hget) (by intro l h; rw [h] at hget; rw [es]; exact hl _ _ hget)
          (by intro d s _ h _; exact False.elim (unfused _ d s (by simpa only [h] using hget)))
          (by omega) (by omega) (by omega) (by omega)
        obtain ⟨i', hs, vs⟩ := uadd_ok i 1#usize (by
          have := ops.property
          rw [UScalar.max_USize_eq]
          change i.val + 1 ≤ Usize.max
          omega)
        simp only [hlt, ite_true, he, bind_ok]
        change WP.spec (Aeneas.Std.bind (i + 1#usize) (fun next => ok (cont (e', st', next)))) _
        simp only [hs, bind_ok, WP.spec_ok, I]
        change i'.val = i.val + 1 at vs
        exact ⟨⟨by omega, vs ▸ ⟨.snoc hprefix hget hemit, record_next recorded hget he hemit⟩⟩, by omega⟩
      · have hge : ¬ i.val < ops.val.length := hlt
        have hi' : i.val = ops.val.length := by omega
        simp only [hlt, ite_false, WP.spec_ok, Q]
        exact hi' ▸ ⟨hprefix, recorded⟩
    · refine ⟨Nat.zero_le _, .nil, ?_⟩
      change Recorded ops pb 0 (e0, st0) (e0, st0)
      exact ⟨⟨fun _ => (e0, st0), fun _ => none, rfl, rfl, rfl, by omega⟩,
        rfl, by intro i h; omega⟩
  obtain ⟨⟨e, st⟩, he, htrace⟩ := result_spec_ok hloop
  exact ⟨e, st, he, htrace⟩

/-- The emitted layout together with the actual first-pass calls at each source index. -/
theorem a64_emit_ops_recorded (e0 : A64Emitter) (ops : Slice mach.MachOp)
    (numLabels : Std.U32) (numSafepoints : Std.Usize) (pb : Std.U32)
    (hf : ∀ (i : Nat) (op : mach.MachOp), ops.val[i]? = some op → FragA64 op)
    (unfused : ∀ (i : Nat) d s, ops.val[i]? ≠ some (mach.MachOp.MovRR d s))
    (hl : LocalLabels ops.val numLabels.val)
    (hbuf : e0.buf.val.length + 20 * ops.val.length < U32.max)
    (hsize : 20 * ops.val.length < 1048576) :
    ∃ out e e1 st st0,
      encode.aarch64.emit_ops e0 ops numLabels numSafepoints pb = ok (out, e) ∧ out.bad = false ∧
      e1.buf.val.length ≤ e0.buf.val.length + 20 * ops.val.length ∧
      ∃ h : A64History ops.val ops.val.length (e0, st0) (e1, st),
        ∃ plan : A64Plan h,
          A64Patched plan.fixups st.fix_pos.val.length e.buf.val ∧
          A64Layout ops.val e.buf.val h.addr h.pending ∧
          ∀ i : Usize, i.val < ops.val.length →
            encode.aarch64.emit_op (h.atOp i.val).1 (h.atOp i.val).2 ops i pb =
              ok (1#usize, (h.atOp (i.val + 1)).1, (h.atOp (i.val + 1)).2) := by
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
  obtain ⟨e1, st, he1, hprefix, recorded⟩ := emit_recorded_loop e0 st0 ops pb hf unfused
    (by intro i l h; rw [hlabelInit]; exact hl.inRange i l h) (by omega)
    (by simpa [st0] using hcost) (by simpa [st0] using hcost) (by simpa [st0] using hcost)
  have hbad := prefix_bad hprefix
  obtain ⟨hist, _, executed⟩ := recorded
  have hb := hprefix.bounds.1
  have hlabels' : LocalLabels ops.val st0.labels.val.length := hlabelInit.symm ▸ hl
  have resolved (k : Fin st.fix_pos.val.length) : Nonempty (A64ResolvedBranch hist k.val) :=
    resolve_a64_branch hist hlabels' rfl rfl rfl
      (by change e1.buf.val.length < U32.max; omega)
      (by change e1.buf.val.length < e0.buf.val.length + 1048576; omega) k.val k.isLt
  let plan : A64Plan hist := fun k => Classical.choice (resolved k)
  obtain ⟨e, he, hpatch⟩ := a64_patch_loop e1 st plan.fixups
  have layout := a64_layout_after_patch hist hlabels' rfl rfl plan hpatch
  refine ⟨⟨st.sp_pcs, st.relocs, st.func_fixups, st.bad⟩, e, e1, st, st0,
    ?_, hbad, hb, hist, plan, hpatch, layout, executed⟩
  unfold encode.aarch64.emit_ops
  dsimp only [labelCount] at hlabels
  simp only [lift, bind_ok, hlabels, hsps]
  change Aeneas.Std.bind (encode.aarch64.emit_ops_loop0 e0 ops pb st0 0#usize) (fun first =>
    Aeneas.Std.bind (encode.aarch64.emit_ops_loop1 first.1 first.2 0#usize) (fun last =>
      ok ((⟨last.2.1, last.2.2.1, last.2.2.2.1, last.2.2.2.2⟩ : encode.aarch64.OpsOut), last.1))) = _
  rw [he1, bind_ok]
  change Aeneas.Std.bind (encode.aarch64.emit_ops_loop1 e1 st 0#usize) _ = _
  rw [he, bind_ok]


/-- Patch writes stay outside any straight instruction's emitted interval. -/
theorem straight_bytes {ops start finish} (h : A64History ops ops.length start finish)
    (r : A64Plan h) {code : List U8} (hp : A64Patched r.fixups finish.2.fix_pos.val.length code)
    {i op} (hget : ops[i]? = some op) (hs : Straight op) {ws : List (BitVec 32)}
    (hb : (h.atOp (i + 1)).1.buf.val = (h.atOp i).1.buf.val ++ (ws.map le32).flatten) :
    CodeAt code (h.addr i) ws ∧ h.addr (i + 1) = h.addr i + 4 * ws.length := by
  have hi := getSome_lt hget
  have hn : h.addr (i + 1) = h.addr i + 4 * ws.length := by
    change (h.atOp (i + 1)).1.buf.val.length = (h.atOp i).1.buf.val.length + _
    rw [hb, List.length_append, flat_len]
  have hw : BytesAt finish.1.buf.val (h.addr i) (ws.map le32).flatten := h.final_bytes hi hb
  refine ⟨hw.preserve hp.len ?_, hn⟩
  intro j hj hj'
  rw [flat_len] at hj'
  apply hp.unchanged
  intro k hlt hc
  let b := r ⟨k, hlt⟩
  simp only [A64Plan.fixups, dite_eq_left hlt] at hc
  change b.pos.val ≤ j ∧ j < b.pos.val + 4 at hc
  have hne : b.origin ≠ i := by
    intro heq
    have hsource := b.source
    rw [heq] at hsource
    have hop := Option.some.inj (hget.symm.trans hsource)
    rw [hop] at hs
    have notStraight (cc : Option mach.Cond) (l : Std.U32) : ¬ Straight (localBranchOp cc l) :=
      by cases cc <;> exact id
    exact notStraight _ _ hs
  rcases Nat.lt_or_gt_of_ne hne with hbefore | hafter
  · have hm := h.addr_mono (i := b.origin + 1) (j := i) (by omega) (by omega)
    rw [b.next, ← b.addrPos] at hm
    omega
  · have hm := h.addr_mono (i := i + 1) (j := b.origin) (by omega) (by have := b.originLt; omega)
    rw [hn, ← b.addrPos] at hm
    omega

theorem end_address {ops start finish} (h : A64History ops ops.length start finish)
    (r : A64Plan h) {code : List U8} (hp : A64Patched r.fixups finish.2.fix_pos.val.length code) :
    h.addr ops.length = code.length := by
  rw [A64History.addr, h.last, hp.len]


theorem jump_width {ops start finish} (h : A64History ops ops.length start finish)
    {i l} (row : ops[i]? = some (.Jmp l)) :
    h.addr (i + 1) = h.addr i + 4 := by
  have emitted := h.step i _ (getSome_lt row) row
  unfold A64History.addr
  generalize h.atOp i = before at emitted ⊢
  generalize h.atOp (i + 1) = after at emitted ⊢
  obtain ⟨before, beforeState⟩ := before
  obtain ⟨after, afterState⟩ := after
  generalize h.pending i = pendingBefore at emitted
  generalize h.pending (i + 1) = pendingAfter at emitted
  generalize same : (mach.MachOp.Jmp l) = op at emitted
  cases emitted with
  | label => cases same
  | straight onlyStraight =>
    subst op
    exact False.elim onlyStraight
  | @branch cc _ _ _ _ _ _ bytes =>
    cases cc with
    | some c => cases same
    | none => rw [bytes, List.length_append]; rfl

end BeamcProofs.Sim.A64Recorded
