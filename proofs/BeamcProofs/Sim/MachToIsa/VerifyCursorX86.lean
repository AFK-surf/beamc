/-
Workflow E, E3-In / Jmp-Jcc base (x86-64): what `verify_encoded_layout`'s walk does with its
cursor. In the narrow certified build (every step `OUT_NONE`, no outlining) step `j` of a
function starts at the cursor, the cursor then moves by the bytes the step checked, the steps
tile the ops in order (`StepsCover`), and a `Label l` step binds label `l` to its own address.
-/
import BeamcProofs.Sim.MachToIsa.VerifyEnvBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyCursorX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)

/-! ## The `WalkOut` pieces a step leaves alone -/

theorem record_sps_loop_labels (pc : Std.U32) (sps : Slice (Std.U32 × Std.U32)) :
    ∀ n (o : encode.verify.WalkOut) (ok1 : Bool) (k : Std.Usize) {o' : encode.verify.WalkOut}
      {b : Bool}, sps.val.length - k.val = n →
      encode.verify.record_sps_loop o pc sps ok1 k = ok (o', b) → o'.labels = o.labels := by
  intro n
  induction n with
  | zero =>
    intro o ok1 k o' b hn h
    have hge : ¬ (k < Slice.len sps) := by
      intro hc; have : k.val < sps.val.length := hc; omega
    unfold encode.verify.record_sps_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.record_sps_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.1]
  | succ n ih =>
    intro o ok1 k o' b hn h
    have hlt : k < Slice.len sps := by
      show k.val < sps.val.length; omega
    have hmax := usize_max_ge
    have hp := sps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.record_sps_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.record_sps_loop.body, hlt, ite_true] at hb
    obtain ⟨⟨sp, off⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨⟨v, ok2⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨k1', hk1', hb⟩ := (bind_eq_ok _ _ _).mp hb
    rw [hk1] at hk1'
    cases Result.ok_injective hk1'
    cases Result.ok_injective hb
    dsimp only at h
    exact ih { o with sp_pcs := v } ok2 k1 (by simp at vk1; omega)
      (by unfold encode.verify.record_sps_loop; exact h)

/-- `record_sps` leaves the label table alone. -/
theorem record_sps_labels {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut} {pc : Std.U32}
    {sps : Slice (Std.U32 × Std.U32)} {r}
    (h : encode.verify.record_sps prog out prims o pc sps = ok (r, o')) :
    o'.labels = o.labels := by
  unfold encode.verify.record_sps at h
  obtain ⟨⟨o1, ok1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := record_sps_loop_labels pc sps _ o true 0#usize rfl h1
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, e]
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, e]

/-! ## `bind_label` -/

/-- **`bind_label` accepting**: a non-label step leaves the table alone; a `Label l` step was
not bound before and is now bound to `pc`, every other entry unchanged. -/
theorem bind_label_spec {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} {s : encode.verify.Step} {c : encode.verify.Cursor}
    {pc : Std.U32} {op : mach.MachOp}
    (hop : f.ops.val[s.first.val]? = some op)
    (h : encode.verify.bind_label prog out prims o f s c pc false = ok (.Ok (), o')) :
    o'.step_at = o.step_at ∧
      ((∀ l, op = .Label l → l = core.num.U32.MAX) → o'.labels = o.labels) ∧
      (∀ l, op = .Label l → l ≠ core.num.U32.MAX → l.val < f.num_labels.val ∧
        o.labels.val[c.label_base.val + l.val]? = some core.num.U32.MAX ∧
        o'.labels.val = o.labels.val.set (c.label_base.val + l.val) pc) := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok op := vec_index_at f.ops _ _ (by simpa using hop)
  refine ⟨VerifyX86.bind_label_step_at h, ?_⟩
  unfold encode.verify.bind_label at h
  simp only [lift, bind_ok, hix] at h
  obtain ⟨lb, hlb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hmax
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨fun _ => rfl, fun l hl hne => ?_⟩
    subst hl
    simp [encode.verify.op_label] at hlb
    subst hlb
    exact absurd hmax hne
  rename_i hnmax
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hlt
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hfree
  rw [if_neg (by simp)] at h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hi4] at hi7
  cases Result.ok_injective hi7
  obtain ⟨⟨x, back⟩, hmut, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have vi4 := uadd_val hi4
  have hlab : ∃ l, op = .Label l ∧ lb = l := by
    cases op <;> simp [encode.verify.op_label] at hlb <;> first
      | exact ⟨_, rfl, hlb.symm⟩
      | (subst hlb; exact absurd rfl hnmax)
  obtain ⟨l0, rfl, rfl⟩ := hlab
  refine ⟨fun H => absurd (H lb rfl) hnmax, fun l hl _ => ?_⟩
  cases hl
  obtain ⟨hl5, rfl⟩ := vidx_ok _ _ _ hi5
  have hc : (UScalar.cast .Usize lb).val = lb.val := VerifyStepAddr.cast_usize_u32 lb
  have hcn : (UScalar.cast .Usize f.num_labels).val = f.num_labels.val :=
    VerifyStepAddr.cast_usize_u32 f.num_labels
  refine ⟨?_, ?_, ?_⟩
  · have : ¬ ((UScalar.cast .Usize lb).val ≥ (UScalar.cast .Usize f.num_labels).val) := hlt
    rw [hc, hcn] at this; omega
  · have hfree' : o.labels.val[i4.val] = core.num.U32.MAX :=
      UScalar.eq_of_val_eq (by simpa using hfree)
    have e4 : i4.val = c.label_base.val + lb.val := by rw [vi4, hc]
    rw [← e4, List.getElem?_eq_getElem hl5, hfree']
  · obtain ⟨_, _, hb⟩ := VerifyStepAddr.vidx_mut_ok hmut
    subst hb
    first
      | (simp only [alloc.vec.Vec.set_val_eq, vi4, hc])
      | (simp [alloc.vec.Vec.set, vi4, hc])
      | (rw [vi4, hc] at *; rfl)

/-! ## `x86_place` and `x86_step` in the narrow build -/

/-- A step not outlined (`OUT_NONE`) outside a call stub is placed at the cursor. -/
theorem x86_place_none {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w : encode.verify.Walk} {s : encode.verify.Step}
    {c : encode.verify.Cursor} (hout : s.out = encode.verify.OUT_NONE)
    (hstub : c.in_call_stub = false) :
    encode.verify.x86_place prog out prims w s c = ok (.Ok false, w, c) := by
  unfold encode.verify.x86_place
  rw [hout, hstub]
  simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST, encode.verify.OUT_TAIL_FIRST,
    encode.verify.OUT_CALL_NEXT, encode.verify.OUT_TAIL_NEXT]

set_option hygiene false in
/-- The tail of an accepted `x86_step` after the `step_at` push, for an expectation `e`: the
straight-line check gave `val1`, `record_sps` the `WalkOut`, and the cursor moved by `val1`. -/
macro "tail_some" : tactic => `(tactic| (
  try dsimp only at h
  try simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  first
    | split at h
    | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; split at h)
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨⟨r2, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r2 with val1 | e
  rotate_left
  · branch_err e
  branch_ok val1
  obtain ⟨⟨r3, o2⟩, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r3 with u3 | e
  rotate_left
  · branch_err e
  branch_ok u3
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  iterate 3 (try (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h))
  have hfin := Result.ok_injective h
  simp only [Prod.mk.injEq] at hfin
  obtain ⟨-, -, rfl, rfl⟩ := hfin
  have vi8 := uadd_val hi8
  obtain ⟨w0, hcb⟩ := VerifyX86.x86_straight_len_ok hs
  have hsa := VerifyX86.record_sps_step_at hrs
  have hla := record_sps_labels hrs))

set_option hygiene false in
/-- As `tail_some`, for a branch step (no expectation). -/
macro "tail_none" : tactic => `(tactic| (
  try dsimp only at h
  try simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  first
    | split at h
    | (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; split at h)
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨⟨r2, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r2 with val1 | e
  rotate_left
  · branch_err e
  branch_ok val1
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  iterate 3 (try (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h))
  have hfin := Result.ok_injective h
  simp only [Prod.mk.injEq] at hfin
  obtain ⟨-, -, rfl, rfl⟩ := hfin
  have vi8 := uadd_val hi8))

set_option maxHeartbeats 1600000 in
/-- **An accepted step of the narrow build** (`OUT_NONE`, outside a call stub): it is the op at
the cursor's `next_op`, placed at the cursor `c.cur`, which then moves by the bytes the step
checked (`check_bytes` for a step with an expectation, `x86_branch_len` for a branch); a
`Label l` step binds `l` to `c.cur`. -/
theorem x86_step_cursor {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.Expect}
    {op : mach.MachOp}
    (hf : prog.functions.val[fi.val]? = some f) (hop : f.ops.val[s.first.val]? = some op)
    (hout : s.out = encode.verify.OUT_NONE) (hstub : c.in_call_stub = false)
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    s.first.val = c.next_op.val ∧ c'.next_op.val = c.next_op.val + s.count.val ∧
      c'.in_call_stub = false ∧ c'.label_base = c.label_base ∧
      o'.step_at.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, c.cur)] ∧
      ((∀ l, op = .Label l → l = core.num.U32.MAX) → o'.labels = o.labels) ∧
      (∀ l, op = .Label l → l ≠ core.num.U32.MAX → l.val < f.num_labels.val ∧
        o.labels.val[c.label_base.val + l.val]? = some core.num.U32.MAX ∧
        o'.labels.val = o.labels.val.set (c.label_base.val + l.val) c.cur) ∧
      ∃ len : Std.U32, c'.cur.val = c.cur.val + len.val ∧
        (∀ e, ex = some e → ∃ w0 w1,
          encode.verify.check_bytes prog out prims w0 fi c.cur e = ok (.Ok len, w1)) ∧
        (ex = none → ∃ w0 w1,
          encode.verify.x86_branch_len prog out prims w0 fi s c.cur false = ok (.Ok len, w1)) := by
  have hmax := usize_max_ge
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  unfold encode.verify.x86_step at h
  simp only [hfx, bind_ok, lift] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hne
  have hfirst : s.first.val = c.next_op.val := by
    have := hne; simp at this; first | exact this | omega
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi4 := uadd_val hi4
  rw [x86_place_none hout (by simpa using hstub), bind_ok] at h
  branch_ok false
  simp only [encode.verify.sel_u32, Bool.false_eq_true, ite_false, bind_ok] at h
  obtain ⟨⟨r1, o1⟩, hbl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => branch_err e
  | Ok u1 =>
  cases u1
  obtain ⟨hsa1, hlab1, hlab2⟩ := bind_label_spec hop hbl
  try dsimp only at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  repeat (first
    | (have : ∃ q, alloc.vec.Vec.push o1.step_at q = ok v := ⟨_, hv⟩; fail)
    | (have hv0 := Result.ok_injective hv; subst hv0; try dsimp only at h
       obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h))
  have vv := VerifyX86.vpush_ok hv
  have hcnt : (UScalar.cast .Usize s.count).val = s.count.val := VerifyStepAddr.cast_usize_u32 _
  -- the common conclusion, from the tail's facts
  have fin : ∀ (o2 : encode.verify.WalkOut) (val1 : Std.U32) (i8 : Std.U32),
      o2.step_at = v → o2.labels = o1.labels → i8.val = c.cur.val + val1.val →
      (∀ e, ex = some e → ∃ w0 w1,
        encode.verify.check_bytes prog out prims w0 fi c.cur e = ok (.Ok val1, w1)) →
      (ex = none → ∃ w0 w1,
        encode.verify.x86_branch_len prog out prims w0 fi s c.cur false = ok (.Ok val1, w1)) →
      s.first.val = c.next_op.val ∧
        ({ c with next_op := i4, cur := i8 } : encode.verify.Cursor).next_op.val =
          c.next_op.val + s.count.val ∧
        ({ c with next_op := i4, cur := i8 } : encode.verify.Cursor).in_call_stub = false ∧
        ({ c with next_op := i4, cur := i8 } : encode.verify.Cursor).label_base = c.label_base ∧
        o2.step_at.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, c.cur)] ∧
        ((∀ l, op = .Label l → l = core.num.U32.MAX) → o2.labels = o.labels) ∧
        (∀ l, op = .Label l → l ≠ core.num.U32.MAX → l.val < f.num_labels.val ∧
          o.labels.val[c.label_base.val + l.val]? = some core.num.U32.MAX ∧
          o2.labels.val = o.labels.val.set (c.label_base.val + l.val) c.cur) ∧
        ∃ len : Std.U32,
          ({ c with next_op := i4, cur := i8 } : encode.verify.Cursor).cur.val = c.cur.val + len.val ∧
          (∀ e, ex = some e → ∃ w0 w1,
            encode.verify.check_bytes prog out prims w0 fi c.cur e = ok (.Ok len, w1)) ∧
          (ex = none → ∃ w0 w1,
            encode.verify.x86_branch_len prog out prims w0 fi s c.cur false = ok (.Ok len, w1)) := by
    intro o2 val1 i8 hs hl hi8 hcb hbr
    refine ⟨hfirst, by first | (rw [vi4, hcnt]) | (simp only; rw [vi4, hcnt]) | simp [vi4, hcnt], hstub, rfl,
      by first | (rw [hs, vv, ← hsa1]) | (rw [hs, vv, ← hsa1]; rfl),
      fun H => by rw [hl]; exact hlab1 H, fun l hl' hne' => ?_, val1, hi8, hcb, hbr⟩
    obtain ⟨a, b, c2⟩ := hlab2 l hl' hne'
    exact ⟨a, b, by rw [hl]; exact c2⟩
  try dsimp only at h
  obtain ⟨cost, _, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : (cost != 0#u32) = true
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ex with
    | none =>
      tail_none
      exact fin _ val1 i8 rfl rfl vi8 (fun e he => by cases he) (fun _ => ⟨_, _, hs⟩)
    | some e =>
      tail_some
      exact fin _ val1 i8 hsa hla vi8 (fun e' he' => by cases he'; exact ⟨w0, _, hcb⟩)
        (fun hn => by cases hn)
  · rw [if_neg hc] at h
    cases ex with
    | none =>
      tail_none
      exact fin _ val1 i8 rfl rfl vi8 (fun e he => by cases he) (fun _ => ⟨_, _, hs⟩)
    | some e =>
      tail_some
      exact fin _ val1 i8 hsa hla vi8 (fun e' he' => by cases he'; exact ⟨w0, _, hcb⟩)
        (fun hn => by cases hn)

/-! ## The walk's loop as a sequence of accepted steps -/

/-- **The walk's loop, as states**: if it ends with `run_ok`, there are walk states `W j`,
outputs `O j` and cursors `C j` for `k ≤ j ≤ |steps|`, from the loop's start to its end, and
step `j` was accepted by `x86_step` from state `j` into state `j + 1`. -/
theorem walk_loop_seq (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.Expect)) :
    ∀ n (k : Std.Usize) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
      (c : encode.verify.Cursor) (s : Str)
      (s1 : String) {w' : encode.verify.Walk} {o' : encode.verify.WalkOut}
      {c' : encode.verify.Cursor} {s' : Str} {s1' : String},
      steps.val.length - k.val = n → k.val ≤ steps.val.length →
      encode.verify.walk_function_loop prog.atom_table prog.functions prog.exports prog.literals
      prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
      out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
      out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi steps pre c true s s1 k =
        ok (w', o', c', true, s', s1') →
      ∃ (W : Nat → encode.verify.Walk) (O : Nat → encode.verify.WalkOut)
        (C : Nat → encode.verify.Cursor),
        W k.val = w ∧ O k.val = o ∧ C k.val = c ∧ W steps.val.length = w' ∧
        O steps.val.length = o' ∧ C steps.val.length = c' ∧
        ∀ j st e, k.val ≤ j → steps.val[j]? = some st → pre.val[j]? = some e →
          encode.verify.x86_step prog out prims (W j) (O j) fi st (C j) e =
            ok (.Ok (), W (j + 1), O (j + 1), C (j + 1)) := by
  intro n
  induction n with
  | zero =>
    intro k w o c s s1 w' o' c' s' s1' hn hk h
    have hge : ¬ (k < Slice.len steps) := by
      intro hc; have : k.val < steps.val.length := hc; omega
    unfold encode.verify.walk_function_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_function_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    have hkl : k.val = steps.val.length := by omega
    refine ⟨fun _ => w, fun _ => o, fun _ => c, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro j st e hkj hst _
    have := (List.getElem?_eq_some_iff.mp hst).1
    omega
  | succ n ih =>
    intro k w o c s s1 w' o' c' s' s1' hn hk h
    have hlt : k < Slice.len steps := by
      show k.val < steps.val.length; omega
    unfold encode.verify.walk_function_loop at h
    rw [loop] at h
    have hmax := usize_max_ge
    have hp := steps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_function_loop.body, hlt, ite_true] at hb
    obtain ⟨step, hstep, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨e0, he0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1, o2, c1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (w1, o2, c1, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (VerifyX86.walk_loop_false prog out prims _ _ fi steps pre _ _ _ _ (by
        unfold encode.verify.walk_function_loop; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (w1, o2, c1, true, s, s1, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have vk1' : k1.val = k.val + 1 := by simp at vk1; omega
      obtain ⟨W, O, C, hW, hO, hC, hWe, hOe, hCe, hrest⟩ := ih k1 w1 o2 c1 s s1 (by omega) (by omega)
        (by unfold encode.verify.walk_function_loop; exact h)
      cases u
      refine ⟨fun j => if j = k.val then w else W j, fun j => if j = k.val then o else O j,
        fun j => if j = k.val then c else C j, by simp, by simp, by simp,
        by simp only [show steps.val.length ≠ k.val by omega, if_false]; exact hWe,
        by simp only [show steps.val.length ≠ k.val by omega, if_false]; exact hOe,
        by simp only [show steps.val.length ≠ k.val by omega, if_false]; exact hCe, ?_⟩
      intro j st e hkj hst he
      rcases Nat.lt_or_ge k.val j with hj | hj
      · simp only [show j ≠ k.val by omega, show j + 1 ≠ k.val by omega, if_false]
        exact hrest j st e (by omega) hst he
      · have hkj' : j = k.val := by omega
        subst hkj'
        simp only [if_true, show k.val + 1 ≠ k.val by omega, if_false]
        rw [← vk1', hW, hO, hC]
        obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
        obtain ⟨hi2, rfl⟩ := sidx_ok _ _ _ he0
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hst
        rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at he
        subst hst he
        exact hr

/-- An accepted step's first op is an op of its function. -/
theorem x86_step_first_lt {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.Expect}
    (hf : prog.functions.val[fi.val]? = some f)
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    s.first.val < f.ops.val.length := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  unfold encode.verify.x86_step at h
  simp only [hfx, bind_ok, lift] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  rename_i hlt
  have hc := VerifyStepAddr.cast_usize_u32 s.first
  have hl : ¬ (f.ops.val.length ≤ (UScalar.cast .Usize s.first).val) := by
    intro hle; apply hlt; first | exact hle | (simp; omega) | scalar_tac
  omega

/-! ## Facts along an accepted narrow sequence of steps -/

section Seq
variable {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
  {prims : encode.prim_table.PrimTable} {fi : Std.Usize} {f : mach.PhysMachFunction}
  {steps : Slice encode.verify.Step} {pre : Slice (Option encode.verify.Expect)}
  {W : Nat → encode.verify.Walk} {O : Nat → encode.verify.WalkOut}
  {C : Nat → encode.verify.Cursor} {k : Nat}

/-- The hypotheses of a narrow accepted sequence from `k`. -/
structure NarrowSeq (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize) (f : mach.PhysMachFunction)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.Expect))
    (W : Nat → encode.verify.Walk) (O : Nat → encode.verify.WalkOut)
    (C : Nat → encode.verify.Cursor) (k : Nat) : Prop where
  hf : prog.functions.val[fi.val]? = some f
  hpre : pre.val.length = steps.val.length
  hnar : ∀ (j : Nat) (st : encode.verify.Step), steps.val[j]? = some st →
    st.out = encode.verify.OUT_NONE
  hseq : ∀ (j : Nat) (st : encode.verify.Step) (e : Option encode.verify.Expect), k ≤ j →
    steps.val[j]? = some st → pre.val[j]? = some e →
    encode.verify.x86_step prog out prims (W j) (O j) fi st (C j) e =
      ok (.Ok (), W (j + 1), O (j + 1), C (j + 1))

theorem NarrowSeq.mono (hs : NarrowSeq prog out prims fi f steps pre W O C k) {k' : Nat}
    (hk : k ≤ k') : NarrowSeq prog out prims fi f steps pre W O C k' :=
  ⟨hs.hf, hs.hpre, hs.hnar, fun j st e hj => hs.hseq j st e (by omega)⟩

/-- Step `j` of the sequence, with its op, and what `x86_step_cursor` says of it. -/
theorem NarrowSeq.step (hs : NarrowSeq prog out prims fi f steps pre W O C k) {j : Nat}
    (hkj : k ≤ j) (hj : j < steps.val.length) (hst : (C j).in_call_stub = false) :
    ∃ st e op, steps.val[j]? = some st ∧ pre.val[j]? = some e ∧
      f.ops.val[st.first.val]? = some op ∧
      st.first.val = (C j).next_op.val ∧
      (C (j + 1)).next_op.val = (C j).next_op.val + st.count.val ∧
      (C (j + 1)).in_call_stub = false ∧ (C (j + 1)).label_base = (C j).label_base ∧
      (O (j + 1)).step_at.val = (O j).step_at.val ++ [(UScalar.cast .U32 fi, st.first, (C j).cur)] ∧
      ((∀ l, op = .Label l → l = core.num.U32.MAX) → (O (j + 1)).labels = (O j).labels) ∧
      (∀ l, op = .Label l → l ≠ core.num.U32.MAX → l.val < f.num_labels.val ∧
        (O j).labels.val[(C j).label_base.val + l.val]? = some core.num.U32.MAX ∧
        (O (j + 1)).labels.val = (O j).labels.val.set ((C j).label_base.val + l.val) (C j).cur) ∧
      ∃ len : Std.U32, (C (j + 1)).cur.val = (C j).cur.val + len.val ∧
        (∀ x, e = some x → ∃ w0 w1,
          encode.verify.check_bytes prog out prims w0 fi (C j).cur x = ok (.Ok len, w1)) ∧
        (e = none → ∃ w0 w1,
          encode.verify.x86_branch_len prog out prims w0 fi st (C j).cur false =
            ok (.Ok len, w1)) := by
  have hsj : steps.val[j]? = some steps.val[j] := List.getElem?_eq_getElem hj
  have hjp : j < pre.val.length := by rw [hs.hpre]; exact hj
  have hej : pre.val[j]? = some pre.val[j] := List.getElem?_eq_getElem hjp
  have hout := hs.hnar j _ hsj
  have hfl := x86_step_first_lt hs.hf (hs.hseq j _ _ hkj hsj hej)
  have hop : f.ops.val[steps.val[j].first.val]? = some f.ops.val[steps.val[j].first.val] :=
    List.getElem?_eq_getElem hfl
  exact ⟨_, _, _, hsj, hej, hop, x86_step_cursor hs.hf hop hout hst (hs.hseq j _ _ hkj hsj hej)⟩

/-- The invariant along the sequence from `k`, `d` steps on. -/
theorem NarrowSeq.inv (hs : NarrowSeq prog out prims fi f steps pre W O C k)
    (hst : (C k).in_call_stub = false) :
    ∀ d, k + d ≤ steps.val.length →
      (C (k + d)).in_call_stub = false ∧ (C (k + d)).label_base = (C k).label_base ∧
      (O (k + d)).step_at.val.length = (O k).step_at.val.length + d ∧
      (O k).step_at.val <+: (O (k + d)).step_at.val ∧
      (O (k + d)).labels.val.length = (O k).labels.val.length ∧
      (∀ (idx : Nat) (v : Std.U32), (O k).labels.val[idx]? = some v → v ≠ core.num.U32.MAX →
        (O (k + d)).labels.val[idx]? = some v) ∧
      (∀ (idx : Nat) (v : Std.U32), (O (k + d)).labels.val[idx]? = some v → v ≠ core.num.U32.MAX →
        (O k).labels.val[idx]? = some v ∨
        ∃ (j : Nat) (st : encode.verify.Step) (l : Std.U32), k ≤ j ∧ j < k + d ∧ steps.val[j]? = some st ∧
          f.ops.val[st.first.val]? = some (.Label l) ∧ l ≠ core.num.U32.MAX ∧
          l.val < f.num_labels.val ∧ idx = (C k).label_base.val + l.val ∧ v = (C j).cur) := by
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨hst, rfl, by simp, List.prefix_refl _, rfl, fun idx v h _ => h,
      fun idx v h _ => Or.inl h⟩
  | succ d ih =>
    intro hd
    obtain ⟨hs1, hb1, hl1, hp1, hll1, hper1, hori1⟩ := ih (by omega)
    obtain ⟨st, e, op, hsj, hej, hop, _, _, hs2, hb2, hsa, hlab1, hlab2, _⟩ :=
      hs.step (j := k + d) (by omega) (by omega) hs1
    rw [show k + (d + 1) = k + d + 1 by omega]
    rw [hb1] at hlab2
    -- the labels of step `k + d`
    have hlabs : ((O (k + d + 1)).labels = (O (k + d)).labels) ∨
        ∃ l, op = .Label l ∧ l ≠ core.num.U32.MAX ∧ l.val < f.num_labels.val ∧
          (O (k + d)).labels.val[(C k).label_base.val + l.val]? = some core.num.U32.MAX ∧
          (O (k + d + 1)).labels.val =
            (O (k + d)).labels.val.set ((C k).label_base.val + l.val) (C (k + d)).cur := by
      by_cases hL : ∃ l, op = .Label l ∧ l ≠ core.num.U32.MAX
      · obtain ⟨l, hl, hne⟩ := hL
        obtain ⟨hlt, hm, hset⟩ := hlab2 l hl hne
        exact Or.inr ⟨l, hl, hne, hlt, hm, hset⟩
      · refine Or.inl (hlab1 fun l hl => ?_)
        by_contra hne
        exact hL ⟨l, hl, hne⟩
    refine ⟨hs2, by rw [hb2, hb1], by rw [hsa]; simp [hl1]; omega,
      hp1.trans (by rw [hsa]; exact List.prefix_append _ _), ?_, ?_, ?_⟩
    · rcases hlabs with heq | ⟨l, _, _, _, _, hset⟩
      · rw [heq, hll1]
      · rw [hset, List.length_set, hll1]
    · intro idx v h hv
      have h' := hper1 idx v h hv
      rcases hlabs with heq | ⟨l, _, _, _, hm, hset⟩
      · rw [heq]; exact h'
      · rw [hset, List.getElem?_set]
        split
        · rename_i hi; subst hi; rw [hm] at h'; cases h'; exact absurd rfl hv
        · exact h'
    · intro idx v h hv
      rcases hlabs with heq | ⟨l, hl, hne, hlt, hm, hset⟩
      · rw [heq] at h
        rcases hori1 idx v h hv with h0 | ⟨j, st', l', h1, h2, h3⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, st', l', h1, by omega, h3⟩
      · rw [hset, List.getElem?_set] at h
        split at h
        · rename_i hi
          split at h
          · cases h
            subst hl
            exact Or.inr ⟨k + d, st, l, by omega, by omega, hsj, hop, hne, hlt, hi.symm, rfl⟩
          · cases h
        · rcases hori1 idx v h hv with h0 | ⟨j, st', l', h1, h2, h3⟩
          · exact Or.inl h0
          · exact Or.inr ⟨j, st', l', h1, by omega, h3⟩

theorem NarrowSeq.stub_at (hs : NarrowSeq prog out prims fi f steps pre W O C k)
    (hst : (C k).in_call_stub = false) {j : Nat} (hkj : k ≤ j) (hj : j ≤ steps.val.length) :
    (C j).in_call_stub = false ∧ (C j).label_base = (C k).label_base := by
  obtain ⟨h1, h2, -⟩ := hs.inv hst (j - k) (by omega)
  rw [show k + (j - k) = j by omega] at h1 h2
  exact ⟨h1, h2⟩

/-- **A bound label keeps its address**: a `Label l` step `j` at a cursor other than `u32::MAX`
leaves label `l` bound to that cursor at the end of the sequence. -/
theorem NarrowSeq.label_final (hs : NarrowSeq prog out prims fi f steps pre W O C k)
    (hst : (C k).in_call_stub = false) {j : Nat} {st : encode.verify.Step} {l : Std.U32}
    (hkj : k ≤ j) (hsj : steps.val[j]? = some st)
    (hop : f.ops.val[st.first.val]? = some (.Label l)) (hne : l ≠ core.num.U32.MAX)
    (hpc : (C j).cur ≠ core.num.U32.MAX) :
    (O steps.val.length).labels.val[(C k).label_base.val + l.val]? = some (C j).cur := by
  have hj : j < steps.val.length := (List.getElem?_eq_some_iff.mp hsj).1
  obtain ⟨hstj, hbj⟩ := hs.stub_at hst hkj (by omega)
  obtain ⟨st', e, op, hsj', -, hop', -, -, hs1, -, -, -, hlab2, -⟩ := hs.step hkj hj hstj
  rw [hsj] at hsj'; cases hsj'
  rw [hop] at hop'; cases hop'
  obtain ⟨-, hm, hset⟩ := hlab2 l rfl hne
  rw [hbj] at hm hset
  have hlt : (C k).label_base.val + l.val < (O j).labels.val.length :=
    (List.getElem?_eq_some_iff.mp hm).1
  have h1 : (O (j + 1)).labels.val[(C k).label_base.val + l.val]? = some (C j).cur := by
    rw [hset, List.getElem?_set_self hlt]
  have hs' := hs.mono (k' := j + 1) (by omega)
  obtain ⟨-, -, -, -, -, hper, -⟩ := hs'.inv hs1 (steps.val.length - (j + 1)) (by omega)
  have := hper _ _ h1 hpc
  rwa [show j + 1 + (steps.val.length - (j + 1)) = steps.val.length by omega] at this

/-- **Labels are bound once**: two `Label l` steps for one label can only both be accepted at
cursor `u32::MAX` (where the first binding still reads as unbound). -/
theorem NarrowSeq.label_unique (hs : NarrowSeq prog out prims fi f steps pre W O C k)
    (hst : (C k).in_call_stub = false) {j j' : Nat} {st st' : encode.verify.Step} {l : Std.U32}
    (hkj : k ≤ j) (hjj : j < j') (hsj : steps.val[j]? = some st)
    (hsj' : steps.val[j']? = some st')
    (hop : f.ops.val[st.first.val]? = some (.Label l))
    (hop' : f.ops.val[st'.first.val]? = some (.Label l)) (hne : l ≠ core.num.U32.MAX) :
    (C j).cur = core.num.U32.MAX := by
  by_contra hpc
  have hj : j < steps.val.length := (List.getElem?_eq_some_iff.mp hsj).1
  have hj' : j' < steps.val.length := (List.getElem?_eq_some_iff.mp hsj').1
  obtain ⟨hstj, hbj⟩ := hs.stub_at hst hkj (by omega)
  obtain ⟨st1, e, op, hs1', -, hop1, -, -, hs1, -, -, -, hlab2, -⟩ := hs.step hkj hj hstj
  rw [hsj] at hs1'; cases hs1'
  rw [hop] at hop1; cases hop1
  obtain ⟨-, hm, hset⟩ := hlab2 l rfl hne
  rw [hbj] at hm hset
  have hlt : (C k).label_base.val + l.val < (O j).labels.val.length :=
    (List.getElem?_eq_some_iff.mp hm).1
  have h1 : (O (j + 1)).labels.val[(C k).label_base.val + l.val]? = some (C j).cur := by
    rw [hset, List.getElem?_set_self hlt]
  have hs' := hs.mono (k' := j + 1) (by omega)
  obtain ⟨-, -, -, -, -, hper, -⟩ := hs'.inv hs1 (j' - (j + 1)) (by omega)
  have h2 := hper _ _ h1 hpc
  rw [show j + 1 + (j' - (j + 1)) = j' by omega] at h2
  obtain ⟨hstj', hbj'⟩ := hs.stub_at hst (j := j') (by omega) (by omega)
  obtain ⟨st2, e2, op2, hs2', -, hop2, -, -, -, -, -, -, hlab2', -⟩ := hs.step (by omega) hj' hstj'
  rw [hsj'] at hs2'; cases hs2'
  rw [hop'] at hop2; cases hop2
  obtain ⟨-, hm', -⟩ := hlab2' l rfl hne
  rw [hbj', h2] at hm'
  exact hpc (Option.some.inj hm')

/-- What the sequence's `step_at` holds: the start's, and one placement per step. -/
theorem NarrowSeq.mem (hs : NarrowSeq prog out prims fi f steps pre W O C k)
    (hst : (C k).in_call_stub = false) :
    ∀ d, k + d ≤ steps.val.length → ∀ e ∈ (O (k + d)).step_at.val,
      e ∈ (O k).step_at.val ∨ ∃ (j : Nat) (st : encode.verify.Step), k ≤ j ∧ j < k + d ∧ steps.val[j]? = some st ∧
        e = (UScalar.cast .U32 fi, st.first, (C j).cur) := by
  intro d
  induction d with
  | zero => intro _ e he; exact Or.inl he
  | succ d ih =>
    intro hd e he
    obtain ⟨hs1, -⟩ := hs.stub_at hst (j := k + d) (by omega) (by omega)
    obtain ⟨st, _, _, hsj, -, -, -, -, -, -, hsa, -⟩ := hs.step (j := k + d) (by omega) (by omega) hs1
    rw [show k + (d + 1) = k + d + 1 by omega, hsa, List.mem_append] at he
    rcases he with he | he
    · rcases ih (by omega) e he with h1 | ⟨j, st', h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, st', h1, by omega, h3⟩
    · simp only [List.mem_singleton] at he
      exact Or.inr ⟨k + d, st, by omega, by omega, hsj, he⟩

end Seq

/-! ## The walk of one function -/

set_option maxHeartbeats 800000 in
/-- **The walk of one function, as a narrow sequence**: an accepted `walk_function` whose steps
are all `OUT_NONE` runs its steps as a `NarrowSeq` from a cursor at the function's
`text_offset` (outside a call stub, at op 0, with the given label base), ending with every op
covered (`next_op = |ops|`) and the cursor at the function's end. -/
theorem walk_function_cursor {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hnar : ∀ (j : Nat) (st : encode.verify.Step), steps.val[j]? = some st →
      st.out = encode.verify.OUT_NONE)
    (hw : encode.verify.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o')) :
    ∃ (cf : encode.CompiledFunc) (W : Nat → encode.verify.Walk)
      (O : Nat → encode.verify.WalkOut) (C : Nat → encode.verify.Cursor),
      out.funcs.val[fi.val]? = some cf ∧
      NarrowSeq prog out prims fi f steps pre W O C 0 ∧
      W 0 = w ∧ W steps.val.length = w' ∧
      O 0 = o ∧ O steps.val.length = o' ∧
      C 0 = { cur := cf.text_offset, stub := 0#u32, in_call_stub := false, next_op := 0#usize,
              label_base := lb } ∧
      (C steps.val.length).next_op.val = f.ops.val.length ∧
      (C steps.val.length).cur.val = cf.text_offset.val + cf.text_len.val := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  have h := hw
  unfold encode.verify.walk_function at h
  simp only [hfx, bind_ok, lift] at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcf' : out.funcs.val[fi.val]? = some cf := by
    obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hcf
    exact List.getElem?_eq_getElem hi
  have hca := U32.checked_add_bv_spec cf.text_offset cf.text_len
  rcases hco : U32.checked_add cf.text_offset cf.text_len with _ | e
  · rw [hco] at h; try dsimp only at h
    verr_absurd
  rw [hco] at hca h
  obtain ⟨-, hev, -⟩ := hca
  try dsimp only at h
  vsplit
  vsplit
  rename_i hlen
  have hpre : pre.val.length = steps.val.length := by
    simp at hlen; first | exact hlen | omega
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, o2, c, run, s', s1'⟩, hwl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  obtain ⟨W, O, C, hW, hO, hC, hWe, hOe, hCe, hseq⟩ :=
    walk_loop_seq prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl (by simp) hwl
  have hs : NarrowSeq prog out prims fi f steps pre W O C 0 :=
    ⟨hf, hpre, hnar, fun j st e _ => hseq j st e (by simp)⟩
  have hC' : C 0 = { cur := cf.text_offset, stub := 0#u32, in_call_stub := false, next_op := 0#usize, label_base := lb } := by simpa using hC
  have hO' : O 0 = o := by simpa using hO
  have hW' : W 0 = w := by simpa using hW
  have hst0 : (C 0).in_call_stub = false := by rw [hC']
  obtain ⟨hstn, -⟩ := hs.stub_at hst0 (j := steps.val.length) (by omega) le_rfl
  rw [hCe] at hstn
  change (if c.in_call_stub = true then _ else _) = _ at h
  rw [hstn] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · verr_absurd
  rename_i hno
  split at h
  · verr_absurd
  rename_i hcur
  have hfin := Result.ok_injective h
  simp only [Prod.mk.injEq] at hfin
  obtain ⟨-, rfl, rfl⟩ := hfin
  refine ⟨cf, W, O, C, hcf', hs, hW', hWe, hO', hOe, hC', ?_, ?_⟩
  · rw [hCe]; simp at hno; first | exact hno | (rw [hno]; rfl) | omega
  · rw [hCe, ← hev]; simp at hcur; first | rw [hcur] | omega

/-! ## One cursor sequence per function, through the chunk -/

/-- Function `i`'s step count (0 past the end). -/
def stepsLen (steps : List (alloc.vec.Vec encode.verify.Step)) (i : Nat) : Nat :=
  ((steps[i]?).map (fun v => v.val.length)).getD 0

/-- **The run of function `fi`**: its walk is the narrow sequence `C` from the function's
`text_offset` to its end, covering every op. -/
def RunX86 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (pre : Slice encode.verify.PreparedFunc)
    (steps : Slice (alloc.vec.Vec encode.verify.Step)) (fi : Std.Usize)
    (W : Nat → encode.verify.Walk) (C : Nat → encode.verify.Cursor) : Prop :=
  ∃ (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
    (pf : encode.verify.PreparedFunc) (cf : encode.CompiledFunc)
    (O : Nat → encode.verify.WalkOut) (lb : Std.Usize),
    prog.functions.val[fi.val]? = some f ∧ steps.val[fi.val]? = some v ∧
    pre.val[fi.val]? = some pf ∧ out.funcs.val[fi.val]? = some cf ∧
    NarrowSeq prog out prims fi f (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref pf.x86) W O C 0 ∧
    C 0 = { cur := cf.text_offset, stub := 0#u32, in_call_stub := false, next_op := 0#usize,
            label_base := lb } ∧
    (C v.val.length).next_op.val = f.ops.val.length ∧
    (C v.val.length).cur.val = cf.text_offset.val + cf.text_len.val

/-- A placement in function `fi`'s run `Cs fi`. -/
def GoodCurX86 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (pre : Slice encode.verify.PreparedFunc)
    (steps : Slice (alloc.vec.Vec encode.verify.Step)) (Cs : Nat → Nat → encode.verify.Cursor)
    (lo : Nat) (e : Std.U32 × Std.U32 × Std.U32) : Prop :=
  ∃ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
    lo ≤ fi.val ∧ steps.val[fi.val]? = some v ∧ v.val[j]? = some st ∧
    e = (UScalar.cast .U32 fi, st.first, (Cs fi.val j).cur)

/-- **`walk_one` on x86-64, narrow**: function `fi`'s walk is one run. -/
theorem walk_one_cursor {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    (hnar : ∀ (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      steps.val[fi.val]? = some v → v.val[j]? = some st →
      st.out = encode.verify.OUT_NONE)
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp false pf =
      ok (.Ok (), w', o', sp')) :
    ∃ (v : alloc.vec.Vec encode.verify.Step) (cf : encode.CompiledFunc)
      (W : Nat → encode.verify.Walk) (O : Nat → encode.verify.WalkOut)
      (C : Nat → encode.verify.Cursor),
      steps.val[fi.val]? = some v ∧ out.funcs.val[fi.val]? = some cf ∧
      NarrowSeq prog out prims fi f (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref pf.x86) W O C 0 ∧
      W 0 = w ∧ W v.val.length = w' ∧
      (O 0).step_at = o.step_at ∧ (O 0).labels = o.labels ∧ O v.val.length = o' ∧
      C 0 = { cur := cf.text_offset, stub := 0#u32, in_call_stub := false, next_op := 0#usize,
              label_base := lb } ∧
      (C v.val.length).next_op.val = f.ops.val.length ∧
      (C v.val.length).cur.val = cf.text_offset.val + cf.text_len.val := by
  unfold encode.verify.walk_one at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, w1, o1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok u =>
    cases u
    branch_ok ()
    obtain ⟨⟨o2, sp2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl, _⟩ := h
    have ho2 := VerifyStepAddr.walk_one_loop1_out _ _ _ o1 _ 0#usize rfl hl
    subst ho2
    obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hv
    have hv' : steps.val[fi.val]? = some steps.val[fi.val] := List.getElem?_eq_getElem hi
    obtain ⟨cf, W, O, C, hcf, hs, hW, hWe, hO, hOe, hC0, hne, hce⟩ := walk_function_cursor hf
      (fun j st hst => hnar _ j st hv' (by simpa [alloc.vec.Vec.deref] using hst)) hr
    refine ⟨_, cf, W, O, C, hv', hcf, hs, hW, ?_, by rw [hO], by rw [hO], ?_, hC0, ?_, ?_⟩
    · simpa [alloc.vec.Vec.deref] using hWe
    · simpa [alloc.vec.Vec.deref] using hOe
    · simpa [alloc.vec.Vec.deref] using hne
    · simpa [alloc.vec.Vec.deref] using hce

/-- **The chunk loop, narrow** (x86-64): there is one run per function walked, and every
placement it records lies in its function's run. -/
theorem chunk_loop_cursor (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step))
    (prims : encode.prim_table.PrimTable)
    (lbs sbs : alloc.vec.Vec Std.Usize) (hhi : hi.val ≤ prog.functions.val.length)
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE) :
    ∀ n (k : Std.Usize) (sp : alloc.vec.Vec Std.U32) (o : encode.verify.WalkOut)
      (w : encode.verify.Walk) (s : Str) (s1 : String)
      {sp' : alloc.vec.Vec Std.U32} {o' : encode.verify.WalkOut} {w' : encode.verify.Walk}
      {s' : Str} {s1' : String},
      hi.val - k.val = n →
      encode.verify.walk_chunk_loop0 prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims false
        lbs sbs k sp o w true s s1 = ok (sp', o', w', true, s', s1') →
      ∃ (Ws : Nat → Nat → encode.verify.Walk) (Cs : Nat → Nat → encode.verify.Cursor),
        (∀ fi : Std.Usize, k.val ≤ fi.val → fi.val < hi.val →
          RunX86 prog out prims pre (alloc.vec.Vec.deref steps) fi (Ws fi.val) (Cs fi.val) ∧
          lbs.val[fi.val]? = some (Cs fi.val 0).label_base) ∧
        (k.val < hi.val → Ws k.val 0 = w) ∧
        (∀ i, k.val ≤ i → i + 1 < hi.val → Ws (i + 1) 0 = Ws i (stepsLen steps.val i)) ∧
        (k.val < hi.val → w' = Ws (hi.val - 1) (stepsLen steps.val (hi.val - 1))) ∧
        (hi.val ≤ k.val → w' = w) ∧
        (∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
          GoodCurX86 prog out prims pre (alloc.vec.Vec.deref steps) Cs k.val e) ∧
        ∀ (idx : Nat) (x : Std.U32), o'.labels.val[idx]? = some x → x ≠ core.num.U32.MAX →
          o.labels.val[idx]? = some x ∨
          ∃ (fi : Std.Usize) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
            (j : Nat) (st : encode.verify.Step) (l : Std.U32),
            k.val ≤ fi.val ∧ fi.val < hi.val ∧ prog.functions.val[fi.val]? = some f ∧
            steps.val[fi.val]? = some v ∧ v.val[j]? = some st ∧
            f.ops.val[st.first.val]? = some (.Label l) ∧ l.val < f.num_labels.val ∧
            idx = (Cs fi.val 0).label_base.val + l.val ∧ x = (Cs fi.val j).cur := by
  intro n
  induction n with
  | zero =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hge : ¬ (k < hi) := by
      intro hc; have : k.val < hi.val := hc; omega
    unfold encode.verify.walk_chunk_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl, _⟩ := h
    exact ⟨fun _ _ => w, fun _ _ => { cur := 0#u32, stub := 0#u32, in_call_stub := false, next_op := 0#usize, label_base := 0#usize }, fun fi h1 h2 => absurd (by omega : k.val < hi.val) hge,
      fun h1 => absurd (by omega : k.val < hi.val) hge, fun i h1 h2 => by omega,
      fun h1 => absurd (by omega : k.val < hi.val) hge, fun _ => rfl,
      fun e he => Or.inl he, fun idx x hx _ => Or.inl hx⟩
  | succ n ih =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hlt : k < hi := by
      show k.val < hi.val; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.walk_chunk_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop0.body, hlt, ite_true] at hb
    obtain ⟨lbk, hlbk, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨s3, back⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨pf0, hpf0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1, o1, s4⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, false, e.stage, e.message)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (VerifyX86.chunk_loop_false prog out pre hi steps prims false lbs sbs _ _ _ _ _ _
        (by unfold encode.verify.walk_chunk_loop0; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, true, s, s1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have vk1' : k1.val = k.val + 1 := by simp at vk1; omega
      obtain ⟨Ws, Cs, hruns, hW0, hWc, hWe, hWn, hrest, hlori⟩ := ih k1 _ o1 w1 s s1 (by omega) (by
        unfold encode.verify.walk_chunk_loop0; exact h)
      obtain ⟨hlbi, rfl⟩ := vidx_ok _ _ _ hlbk
      cases u
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hpf0
      have hk : k.val < prog.functions.val.length := by
        have : k.val < hi.val := hlt; omega
      have hfk := List.getElem?_eq_getElem hk
      obtain ⟨v, cf, W, O, C, hv, hcf, hs, hWw, hWw', hO0, hOl, hOe, hC0, hne, hce⟩ :=
        walk_one_cursor hfk (fun v j st hv hst => hnar _ v j st
          (by simpa [alloc.vec.Vec.deref] using hv) hst) hr
      have hst0 : (C 0).in_call_stub = false := by rw [hC0]
      have hlenk : stepsLen steps.val k.val = v.val.length := by
        simp [stepsLen, (by simpa [alloc.vec.Vec.deref] using hv :
          steps.val[k.val]? = some v)]
      refine ⟨fun i => if i = k.val then W else Ws i, fun i => if i = k.val then C else Cs i,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro fi h1 h2
        by_cases hfi : fi.val = k.val
        · simp only [hfi, if_true]
          have hfi' : fi = k := UScalar.eq_of_val_eq hfi
          subst hfi'
          refine ⟨⟨_, v, _, cf, O, _, hfk, hv, List.getElem?_eq_getElem hi1, hcf, hs, hC0, hne,
            hce⟩, ?_⟩
          rw [hC0]
          exact List.getElem?_eq_getElem hlbi
        · simp only [hfi, if_false]
          exact hruns fi (by omega) h2
      · intro _; simp only [if_true]; exact hWw
      · intro i h1 h2
        rcases Nat.lt_or_ge k.val i with hki | hki
        · simp only [show i + 1 ≠ k.val by omega, show i ≠ k.val by omega, if_false]
          exact hWc i (by omega) h2
        · have hik : i = k.val := by omega
          subst hik
          simp only [show k.val + 1 ≠ k.val by omega, if_true, if_false]
          rw [← vk1', hW0 (by omega), hlenk, hWw']
      · intro _
        rcases Nat.lt_or_ge k1.val hi.val with hk1 | hk1
        · rw [hWe hk1]
          simp only [show hi.val - 1 ≠ k.val by omega, if_false]
        · have hhk : hi.val - 1 = k.val := by omega
          rw [hWn hk1, hhk]
          simp only [if_true]
          rw [hlenk, hWw']
      · intro h1; have : k.val < hi.val := hlt; omega
      · intro e he
        rcases hrest e he with h1 | ⟨fi, v', j, st, hlo, hv', hst, rfl⟩
        · -- in `o1`: from `o` or from function `k`'s run
          have hmem := hs.mem hst0 (alloc.vec.Vec.deref v).val.length (by omega) e
            (by rw [Nat.zero_add]; simpa [alloc.vec.Vec.deref, hOe] using h1)
          rcases hmem with h2 | ⟨j, st, -, hj, hst, rfl⟩
          · exact Or.inl (by rw [hO0] at h2; exact h2)
          · refine Or.inr ⟨k, v, j, st, le_rfl, hv, by simpa [alloc.vec.Vec.deref] using hst, ?_⟩
            simp
        · refine Or.inr ⟨fi, v', j, st, by omega, hv', hst, ?_⟩
          simp only [show fi.val ≠ k.val by omega, if_false]
      · intro idx x hx hxm
        have hvl : (alloc.vec.Vec.deref v).val.length = v.val.length := by
          simp [alloc.vec.Vec.deref]
        obtain ⟨-, -, -, -, -, -, hori⟩ := hs.inv hst0 (alloc.vec.Vec.deref v).val.length (by omega)
        rcases hlori idx x hx hxm with h1 | ⟨fi, f, v', j, st, l, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · -- bound in `o1`: before function `k`, or by function `k`'s run
          have h1' : (O (0 + (alloc.vec.Vec.deref v).val.length)).labels.val[idx]? = some x := by
            rw [Nat.zero_add, hvl, hOe]; exact h1
          rcases hori idx x h1' hxm with h2 | ⟨j, st, l, -, hj, hsj, hop, hne', hll, hidx, hxv⟩
          · exact Or.inl (by rw [hOl] at h2; exact h2)
          · refine Or.inr ⟨k, _, v, j, st, l, le_rfl, (by have : k.val < hi.val := hlt; omega), hfk,
              by simpa [alloc.vec.Vec.deref] using hv,
              by simpa [alloc.vec.Vec.deref] using hsj, hop, hll, ?_, ?_⟩
            · simp only [if_true]; exact hidx
            · simp only [if_true]; exact hxv
        · refine Or.inr ⟨fi, f, v', j, st, l, by omega, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
          · simp only [show fi.val ≠ k.val by omega, if_false]; exact h8
          · simp only [show fi.val ≠ k.val by omega, if_false]; exact h9

/-- What no walk function writes: `beamc_xret`'s offset and the primitive table's row count and place
(`walk_bases`' answer). -/
abbrev wfix (w : encode.verify.Walk) : Std.U32 × Std.U32 × Std.Usize := (w.xret, w.prim_rows, w.prim_base)

set_option maxHeartbeats 1000000 in
/-- **An accepted narrow `walk_chunk`** (x86-64, all functions): one run per function, and
every placement lies in its function's run. -/
theorem walk_chunk_cursor {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∃ (Ws : Nat → Nat → encode.verify.Walk) (Cs : Nat → Nat → encode.verify.Cursor)
      (lbs sbs : alloc.vec.Vec Std.Usize),
      encode.verify.walk_bases_of prog = ok (lbs, sbs) ∧
      (∀ fi : Std.Usize, fi.val < n.val →
        RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val) ∧
        lbs.val[fi.val]? = some (Cs fi.val 0).label_base) ∧
      (0 < n.val → (Ws 0 0).pend.branches.val = []) ∧
      (0 < n.val → (Ws 0 0).cov.val.length = out.text.val.length ∧
        ∀ v, encode.verify.walk_bases out = ok (.Ok v) → wfix (Ws 0 0) = (v.1, v.2.2, v.2.1)) ∧
      (∀ i, i + 1 < n.val → Ws (i + 1) 0 = Ws i (stepsLen wit.steps.val i)) ∧
      (∃ (wEnd w1 : encode.verify.Walk) (r : encode.verify.Entries),
        (0 < n.val → wEnd = Ws (n.val - 1) (stepsLen wit.steps.val (n.val - 1))) ∧
        (n.val = 0 → wEnd.pend.branches.val = []) ∧
        encode.verify.check_x86_entries prog out wit.prims wEnd 0#usize n = ok (.Ok r, w1) ∧
        val.w.pend = w1.pend ∧ val.w.cov = w1.cov ∧ wfix val.w = wfix w1) ∧
      (∀ e ∈ val.o.step_at.val,
        GoodCurX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) Cs 0 e) ∧
      ∀ (idx : Nat) (x : Std.U32), val.o.labels.val[idx]? = some x → x ≠ core.num.U32.MAX →
        ∃ (fi : Std.Usize) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step)
          (j : Nat) (st : encode.verify.Step) (l : Std.U32),
          fi.val < n.val ∧ prog.functions.val[fi.val]? = some f ∧
          wit.steps.val[fi.val]? = some v ∧ v.val[j]? = some st ∧
          f.ops.val[st.first.val]? = some (.Label l) ∧ l.val < f.num_labels.val ∧
          idx = (Cs fi.val 0).label_base.val + l.val ∧ x = (Cs fi.val j).cur := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht, VerifyX86.target_ne_self] at ha64
  cases Result.ok_injective ha64
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨lbs, sbs⟩, hwb, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, hwbs, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok vb =>
  branch_ok vb
  obtain ⟨cov0, hcov0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hcovl : cov0.val.length = out.text.val.length := by
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU8 (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.len out.text) 0#u8 rfl
    rw [hcov0] at spec
    have content : cov0.val = List.replicate (alloc.vec.Vec.len out.text).val 0#u8 := by
      simpa [List.resize] using (WP.spec_ok cov0).mp spec
    rw [content]; simp
  obtain ⟨i4, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lab0, hlab0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨spp, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sp1, o, w, run, s, s1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  have hmax0 : ∀ (idx : Nat) (x : Std.U32), lab0.val[idx]? = some x → x = core.num.U32.MAX := by
    intro idx x hx
    have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) i4
      core.num.U32.MAX rfl
    rw [hlab0] at spec
    have content : lab0.val = List.replicate i4.val core.num.U32.MAX := by
      simpa [List.resize] using (WP.spec_ok lab0).mp spec
    rw [content, List.getElem?_replicate] at hx
    split at hx
    · exact (Option.some.inj hx).symm
    · cases hx
  obtain ⟨Ws, Cs, hruns, hW0, hWc, hWe, hWn, hnew, hlori⟩ :=
    chunk_loop_cursor prog out pre n wit.steps wit.prims lbs sbs
    (by rw [hn]; simp) hnar (n.val - (0#usize : Std.Usize).val) 0#usize spp _ _ _ _ rfl hl
  change Std.bind _ _ = _ at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨r1, w1⟩, hent, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => branch_err e
  | Ok v1 =>
  branch_ok v1
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  refine ⟨Ws, Cs, lbs, sbs, hwb, fun fi hfi => hruns fi (by simp) hfi,
    fun hn0 => by
      have h0 := hW0 (by simpa using hn0)
      simp only [show (0#usize : Std.Usize).val = 0 by simp] at h0
      rw [h0]; rfl,
    fun hn0 => by
      have h0 := hW0 (by simpa using hn0)
      simp only [show (0#usize : Std.Usize).val = 0 by simp] at h0
      rw [h0]
      refine ⟨hcovl, fun v hv => ?_⟩
      rw [hwbs] at hv
      have hv' := Result.ok_injective hv
      simp only [core.result.Result.Ok.injEq] at hv'
      subst hv'
      rfl,
    fun i hi => hWc i (by simp) (by simpa using hi),
    ⟨_, w1, _, fun hn0 => by rw [hWe (by simpa using hn0)]; try simp,
      fun hn0 => by rw [hWn (by simp; omega)]; rfl, hent, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro e he
    rcases hnew e he with h1 | h1
    · simp [alloc.vec.Vec.new] at h1
    · simpa using h1
  · intro idx x hx hxm
    rcases hlori idx x hx hxm with h1 | ⟨fi, f, v, j, st, l, -, h2, rest⟩
    · exact absurd (hmax0 idx x h1) hxm
    · exact ⟨fi, f, v, j, st, l, h2, rest⟩

open VerifyStepAddr in
/-- **The validator's step addresses are the walk's cursors** (x86-64, narrow build): if
`verify_encoded_layout` accepts with `step_addrs`, each function has one run `Cs fi` (from its
`text_offset`, covering its ops, to its end), and step `j` of function `fi` is at
`stepAddr step_addrs fi j = (Cs fi j).cur`. So consecutive steps are adjacent:
`stepAddr (j + 1) = stepAddr j + len_j`, with `len_j` the bytes step `j` checked. -/
theorem verify_encoded_layout_cursor {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE) :
    ∃ (pre : Slice encode.verify.PreparedFunc) (Ws : Nat → Nat → encode.verify.Walk)
      (Cs : Nat → Nat → encode.verify.Cursor),
      (∀ fi : Std.Usize, fi.val < prog.functions.val.length →
        (∃ pf, pre.val[fi.val]? = some pf ∧
          encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf)) ∧
        RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val)) ∧
      ∀ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
        (st : encode.verify.Step), wit.steps.val[fi.val]? = some v → v.val[j]? = some st →
        EncodeVerify.stepAddr addrs fi.val j = (Cs fi.val j).cur.val := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  obtain ⟨Ws, Cs, _lbs, _sbs, _, hruns, _, _, _, _, hgood, _⟩ := walk_chunk_cursor ht rfl hnar hwc
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodCurX86 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps) Cs 0)
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  refine ⟨alloc.vec.Vec.deref all, Ws, Cs, fun fi hfi => ⟨?_, (hruns fi (by simpa using hfi)).1⟩, ?_⟩
  · obtain ⟨pf, hpf, hprep⟩ := hall fi (by simp) hfi
    exact ⟨pf, by simpa [alloc.vec.Vec.deref] using hpf, hprep⟩
  · intro fi v j st hv hst
    obtain ⟨e, hemem, hkey, hae⟩ :=
      hspec fi.val v j st (by simpa [alloc.vec.Vec.deref] using hv) hst
    obtain ⟨fi', v', j', st', -, hv', hst', rfl⟩ := hsa e hemem
    rw [keyOf_cast] at hkey
    have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
    obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val)
      (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hv hst hkey
    have hfi : fi' = fi := UScalar.eq_of_val_eq hii
    subst hfi hjj
    obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
    simp [EncodeVerify.stepAddr, hrow, hpcj]

/-! ## What a run says of each step -/

/-- **Step `j` of a run**: it is placed at the cursor `C j`, covers ops from `next_op`, and the
next cursor is `len` bytes on, `len` being what the step checked. -/
theorem RunX86.step {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {pre : Slice encode.verify.PreparedFunc}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {fi : Std.Usize}
    {W : Nat → encode.verify.Walk} {C : Nat → encode.verify.Cursor}
    (hr : RunX86 prog out prims pre steps fi W C)
    {v : alloc.vec.Vec encode.verify.Step} (hv : steps.val[fi.val]? = some v) {j : Nat}
    (hj : j < v.val.length) :
    ∃ (f : mach.PhysMachFunction) (pf : encode.verify.PreparedFunc) (st : encode.verify.Step)
      (e : Option encode.verify.Expect) (op : mach.MachOp),
      prog.functions.val[fi.val]? = some f ∧ pre.val[fi.val]? = some pf ∧
      v.val[j]? = some st ∧ pf.x86.val[j]? = some e ∧ f.ops.val[st.first.val]? = some op ∧
      st.first.val = (C j).next_op.val ∧
      (C (j + 1)).next_op.val = (C j).next_op.val + st.count.val ∧
      ∃ len : Std.U32, (C (j + 1)).cur.val = (C j).cur.val + len.val ∧
        (∀ x, e = some x → ∃ w0 w1,
          encode.verify.check_bytes prog out prims w0 fi (C j).cur x = ok (.Ok len, w1)) ∧
        (e = none → ∃ w0 w1,
          encode.verify.x86_branch_len prog out prims w0 fi st (C j).cur false =
            ok (.Ok len, w1)) := by
  obtain ⟨f, v', pf, cf, O, lb, hf, hv', hpf, -, hs, hC0, -, -⟩ := hr
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  have hst0 : (C 0).in_call_stub = false := by rw [hC0]
  have hlen : (alloc.vec.Vec.deref v).val.length = v.val.length := by simp [alloc.vec.Vec.deref]
  obtain ⟨hstj, -⟩ := hs.stub_at hst0 (j := j) (by omega) (by omega)
  obtain ⟨st, e, op, hsj, hej, hop, h1, h2, -, -, -, -, -, hl⟩ :=
    hs.step (j := j) (by omega) (by omega) hstj
  exact ⟨f, pf, st, e, op, hf, hpf, by simpa [alloc.vec.Vec.deref] using hsj,
    by simpa [alloc.vec.Vec.deref] using hej, hop, h1, h2, hl⟩

/-- **Steps tile the ops** (one op per step, as in the certified plain encoding): step `j`
is op `j`, and the function has as many steps as ops. -/
theorem RunX86.first_eq {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {pre : Slice encode.verify.PreparedFunc}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {fi : Std.Usize}
    {W : Nat → encode.verify.Walk} {C : Nat → encode.verify.Cursor}
    (hr : RunX86 prog out prims pre steps fi W C)
    {v : alloc.vec.Vec encode.verify.Step} (hv : steps.val[fi.val]? = some v)
    (hcount : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1) :
    (∀ j, j ≤ v.val.length → (C j).next_op.val = j) ∧
    (∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.first.val = j) ∧
    ∀ f, prog.functions.val[fi.val]? = some f → v.val.length = f.ops.val.length := by
  have hnext : ∀ j, j ≤ v.val.length → (C j).next_op.val = j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC0, _, _⟩ := hr
      rw [hC0]; rfl
    | succ j ih =>
      intro hj
      obtain ⟨_, _, st, _, _, _, _, hsj, _, _, _, h2, _⟩ := hr.step hv (j := j) (by omega)
      rw [h2, ih (by omega), hcount j st hsj]
  refine ⟨hnext, fun j st hsj => ?_, fun f hf => ?_⟩
  · have hj : j < v.val.length := (List.getElem?_eq_some_iff.mp hsj).1
    obtain ⟨_, _, st', _, _, _, _, hsj', _, _, h1, _⟩ := hr.step hv hj
    rw [hsj, Option.some.injEq] at hsj'
    subst hsj'
    rw [h1, hnext j (by omega)]
  · obtain ⟨f', v', _, _, _, _, hf', hv', _, _, _, _, hend, _⟩ := hr
    rw [hv, Option.some.injEq] at hv'
    subst hv'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [← hend, hnext _ le_rfl]

/-! ## Label bases -/

/-- Function `i`'s first label slot: the labels of the functions before it. -/
def lbase (fs : List mach.PhysMachFunction) (i : Nat) : Nat :=
  ((fs.take i).map (fun f => f.num_labels.val)).sum

theorem lbase_succ (fs : List mach.PhysMachFunction) (i : Nat) {f : mach.PhysMachFunction}
    (h : fs[i]? = some f) : lbase fs (i + 1) = lbase fs i + f.num_labels.val := by
  unfold lbase
  rw [List.take_succ, h]
  simp

theorem lbase_le_succ (fs : List mach.PhysMachFunction) (i : Nat) :
    lbase fs i ≤ lbase fs (i + 1) := by
  unfold lbase
  rw [List.take_succ]
  simp

theorem lbase_mono (fs : List mach.PhysMachFunction) {i j : Nat} (h : i ≤ j) :
    lbase fs i ≤ lbase fs j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hl | hl
    · exact (ih (by omega)).trans (lbase_le_succ fs j)
    · have : i = j + 1 := by omega
      subst this; exact le_rfl

/-- Label slots of different functions are disjoint. -/
theorem lbase_disjoint (fs : List mach.PhysMachFunction) {i j a b : Nat}
    {fa fb : mach.PhysMachFunction} (hi : fs[i]? = some fa) (hj : fs[j]? = some fb)
    (ha : a < fa.num_labels.val) (hb : b < fb.num_labels.val)
    (h : lbase fs i + a = lbase fs j + b) : i = j ∧ a = b := by
  have hsi := lbase_succ fs i hi
  have hsj := lbase_succ fs j hj
  rcases Nat.lt_trichotomy i j with hl | he | hg
  · have := lbase_mono fs (show i + 1 ≤ j by omega); omega
  · subst he; omega
  · have := lbase_mono fs (show j + 1 ≤ i by omega); omega

theorem walk_bases_loop_spec (fs : alloc.vec.Vec mach.PhysMachFunction) (n : Std.Usize)
    (hn : n.val ≤ fs.val.length) :
    ∀ m (lbs sbs : alloc.vec.Vec Std.Usize) (nl ns fi : Std.Usize)
      {lbs' sbs' : alloc.vec.Vec Std.Usize} {nl' ns' : Std.Usize},
      n.val - fi.val = m → fi.val ≤ n.val → lbs.val.length = fi.val →
      (∀ i, i < fi.val → ∃ x : Std.Usize, lbs.val[i]? = some x ∧ x.val = lbase fs.val i) →
      nl.val = lbase fs.val fi.val →
      encode.verify.walk_bases_of_loop fs n lbs sbs nl ns fi = ok (lbs', sbs', nl', ns') →
      lbs'.val.length = n.val ∧
      (∀ i, i < n.val → ∃ x : Std.Usize, lbs'.val[i]? = some x ∧ x.val = lbase fs.val i) ∧
      nl'.val = lbase fs.val n.val := by
  intro m
  induction m with
  | zero =>
    intro lbs sbs nl ns fi lbs' sbs' nl' ns' hm hfi hl hall hnl h
    have hge : ¬ (fi < n) := by
      intro hc; have : fi.val < n.val := hc; omega
    unfold encode.verify.walk_bases_of_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_bases_of_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl, -⟩ := h
    have hfn : fi.val = n.val := by omega
    exact ⟨by omega, fun i hi => hall i (by omega), by rw [hnl, hfn]⟩
  | succ m ih =>
    intro lbs sbs nl ns fi lbs' sbs' nl' ns' hm hfi hl hall hnl h
    have hlt : fi < n := by
      show fi.val < n.val; omega
    have hmax := usize_max_ge
    unfold encode.verify.walk_bases_of_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_bases_of_loop.body, hlt, ite_true, lift, bind_ok] at hb
    obtain ⟨lbs1, hlbs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨sbs1, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨pmf, hpmf, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨nl1, hnl1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ns1, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨fi1, hfi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    dsimp only at h
    have vfi1 := uadd_val hfi1
    have vnl1 := uadd_val hnl1
    have vl := BeamcProofs.Ssa.push_ok _ _ _ hlbs1
    obtain ⟨hpi, rfl⟩ := vidx_ok _ _ _ hpmf
    have hfs : fs.val[fi.val]? = some fs.val[fi.val] := List.getElem?_eq_getElem hpi
    have hc : (UScalar.cast .Usize fs.val[fi.val].num_labels).val = fs.val[fi.val].num_labels.val :=
      VerifyStepAddr.cast_usize_u32 _
    refine ih lbs1 sbs1 nl1 ns1 fi1 (by simp at vfi1; omega) (by simp at vfi1; omega)
      (by rw [vl]; simp at vfi1; simp; omega) ?_ ?_ (by unfold encode.verify.walk_bases_of_loop; exact h)
    · intro i hi
      rw [vl]
      rcases Nat.lt_or_ge i fi.val with h1 | h1
      · obtain ⟨x, hx, hxv⟩ := hall i h1
        exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hx, hxv⟩
      · have hi' : i = fi.val := by simp at vfi1; omega
        subst hi'
        exact ⟨nl, by rw [List.getElem?_append_right (by omega)]; simp [hl], hnl⟩
    · simp at vfi1
      rw [show fi1.val = fi.val + 1 by omega, lbase_succ fs.val fi.val hfs]
      rw [vnl1, hc, hnl]

/-- **`walk_bases_of`**: function `i`'s label base is the labels of the functions before it. -/
theorem walk_bases_of_spec {prog : mach.PhysMachProgram} {lbs sbs : alloc.vec.Vec Std.Usize}
    (h : encode.verify.walk_bases_of prog = ok (lbs, sbs)) :
    ∀ i, i < prog.functions.val.length →
      ∃ x : Std.Usize, lbs.val[i]? = some x ∧ x.val = lbase prog.functions.val i := by
  unfold encode.verify.walk_bases_of at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨lb1, sb1, nl, ns⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lb2, hlb2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨sb2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hlen, hall, -⟩ := walk_bases_loop_spec prog.functions (alloc.vec.Vec.len prog.functions)
    (by simp) _ _ _ _ _ 0#usize rfl (by simp) (by simp [alloc.vec.Vec.with_capacity])
    (by intro i hi; simp at hi) (by simp [lbase]) hl
  have vl := BeamcProofs.Ssa.push_ok _ _ _ hlb2
  intro i hi
  obtain ⟨x, hx, hxv⟩ := hall i (by simpa using hi)
  exact ⟨x, by rw [vl, List.getElem?_append_left (by simp at hlen; omega)]; exact hx, hxv⟩

/-! ## The labels at the end of the walk -/

/-- `walk_chunk` checks there is one prepared function per function. -/
theorem walk_chunk_pre_len {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {lo hi : Std.Usize}
    {val : encode.verify.WalkChunk}
    (h : encode.verify.walk_chunk prog out wit pre lo hi = ok (.Ok val)) :
    pre.val.length = prog.functions.val.length := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  vsplit
  vsplit
  rename_i h3
  simp at h3; first | exact h3 | omega

open VerifyStepAddr in
/-- The validator's step addresses, from one chunk whose placements lie in the runs `Cs`. -/
theorem addrs_of_good {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    {pre : Slice encode.verify.PreparedFunc} {Cs : Nat → Nat → encode.verify.Cursor}
    {chunks : alloc.vec.Vec encode.verify.WalkChunk} {val : encode.verify.WalkChunk} {t}
    (hch : chunks.val = [val])
    (hfin : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t))
    (haddr : t.2.2.2.1 = addrs)
    (hgood : ∀ e ∈ val.o.step_at.val,
      GoodCurX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) Cs 0 e) :
    ∀ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[fi.val]? = some v → v.val[j]? = some st →
      EncodeVerify.stepAddr addrs fi.val j = (Cs fi.val j).cur.val := by
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodCurX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) Cs 0)
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  intro fi v j st hv hst
  obtain ⟨e, hemem, hkey, hae⟩ :=
    hspec fi.val v j st (by simpa [alloc.vec.Vec.deref] using hv) hst
  obtain ⟨fi', v', j', st', -, hv', hst', rfl⟩ := hsa e hemem
  rw [keyOf_cast] at hkey
  have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
  obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val)
    (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hv hst hkey
  have hfi : fi' = fi := UScalar.eq_of_val_eq hii
  subst hfi hjj
  obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
  simp [EncodeVerify.stepAddr, hrow, hpcj]

open VerifyStepAddr in
/-- **The walk `verify_encoded_layout` runs, and its step addresses** (x86-64, narrow build), for
the prepared functions `all` and chunk `val` of that walk (as `check_branches` reads them): the
runs `Ws` / `Cs` of `walk_chunk_cursor` on `val`, with `stepAddr step_addrs fi j = Cs fi j`. -/
theorem verify_encoded_layout_chunk {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE)
    {all : alloc.vec.Vec encode.verify.PreparedFunc} {val : encode.verify.WalkChunk}
    (hlen : all.val.length = prog.functions.val.length)
    (hprep : ∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf,
      all.val[j.val]? = some pf ∧
      encode.verify.prepare_function prog wit out.target j = ok (.Ok pf))
    (hwc : encode.verify.walk_chunk prog out wit (alloc.vec.Vec.deref all) 0#usize
      (alloc.vec.Vec.len prog.functions) = ok (.Ok val)) :
    ∃ (Ws : Nat → Nat → encode.verify.Walk) (Cs : Nat → Nat → encode.verify.Cursor),
      (∀ fi : Std.Usize, fi.val < prog.functions.val.length →
        RunX86 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps) fi
          (Ws fi.val) (Cs fi.val)) ∧
      (0 < prog.functions.val.length → (Ws 0 0).pend.branches.val = []) ∧
      (0 < prog.functions.val.length → (Ws 0 0).cov.val.length = out.text.val.length ∧
        ∀ v, encode.verify.walk_bases out = ok (.Ok v) → wfix (Ws 0 0) = (v.1, v.2.2, v.2.1)) ∧
      (∀ i, i + 1 < prog.functions.val.length → Ws (i + 1) 0 = Ws i (stepsLen wit.steps.val i)) ∧
      (∃ (wEnd w1 : encode.verify.Walk) (r : encode.verify.Entries),
        (0 < prog.functions.val.length →
          wEnd = Ws (prog.functions.val.length - 1)
            (stepsLen wit.steps.val (prog.functions.val.length - 1))) ∧
        (prog.functions.val.length = 0 → wEnd.pend.branches.val = []) ∧
        encode.verify.check_x86_entries prog out wit.prims wEnd 0#usize
          (alloc.vec.Vec.len prog.functions) = ok (.Ok r, w1) ∧
        val.w.pend = w1.pend ∧ val.w.cov = w1.cov ∧ wfix val.w = wfix w1) ∧
      ∀ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
        (st : encode.verify.Step), wit.steps.val[fi.val]? = some v → v.val[j]? = some st →
        EncodeVerify.stepAddr addrs fi.val j = (Cs fi.val j).cur.val := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all0, _, ⟨val0, chunks, t0, hwc0, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hl0 : all0.val.length = prog.functions.val.length := by
    simpa [alloc.vec.Vec.deref] using walk_chunk_pre_len hwc0
  have heqv : all0.val = all.val := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < prog.functions.val.length
    · have hpl := prog.functions.property
      let iu : Std.Usize := UScalar.ofNatCore i (by scalar_tac)
      have hiu : iu.val = i := UScalar.ofNatCore_val_eq _
      obtain ⟨pf, h1, h2⟩ := hall iu (by simp) (by omega)
      obtain ⟨pf', h1', h2'⟩ := hprep iu (by omega)
      rw [h2] at h2'
      have := Result.ok_injective h2'
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      rw [hiu] at h1 h1'
      rw [h1, h1']
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have heq : all0 = all := (alloc.vec.Vec.eq_iff _ _).mpr heqv
  subst heq
  rw [hwc] at hwc0
  have hv0 : val = val0 := by
    have := Result.ok_injective hwc0
    simpa using this
  subst hv0
  obtain ⟨Ws, Cs, lbs, sbs, -, hruns, hW0, hWl, hWc, hWe, hgood, -⟩ := walk_chunk_cursor ht rfl hnar hwc
  have haddr : t0.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  refine ⟨Ws, Cs, fun fi hfi => (hruns fi (by simpa using hfi)).1, fun h0 => hW0 (by simpa using h0),
    fun h0 => hWl (by simpa using h0),
    fun i hi => hWc i (by simpa using hi), ?_, addrs_of_good hch hfin haddr hgood⟩
  obtain ⟨wEnd, w1, r, h1, h2, h3, h4⟩ := hWe
  exact ⟨wEnd, w1, r, fun h0 => h1 (by simpa using h0), fun h0 => h2 (by simpa using h0), h3, h4⟩

open VerifyStepAddr in
/-- **Labels are bound to their `Label` step's address** (x86-64, narrow build). For the walk
`verify_encoded_layout` runs (given here by its prepared functions `all`, its chunk `val` and
the label bases `lb`, as `check_branches` reads them): a bound label `l` of function `f`
(`labels[lb[f] + l] = t ≠ u32::MAX`) is bound by a `Label l` step `j` of `f`, and
`t = stepAddr step_addrs f j`. -/
theorem verify_encoded_layout_labels {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hnar : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step), wit.steps.val[i]? = some v →
      v.val[j]? = some st → st.out = encode.verify.OUT_NONE)
    {all : alloc.vec.Vec encode.verify.PreparedFunc} {val : encode.verify.WalkChunk}
    {lb sb : alloc.vec.Vec Std.Usize}
    (hlen : all.val.length = prog.functions.val.length)
    (hprep : ∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf,
      all.val[j.val]? = some pf ∧
      encode.verify.prepare_function prog wit out.target j = ok (.Ok pf))
    (hwc : encode.verify.walk_chunk prog out wit (alloc.vec.Vec.deref all) 0#usize
      (alloc.vec.Vec.len prog.functions) = ok (.Ok val))
    (hwb : encode.verify.walk_bases_of prog = ok (lb, sb))
    {f : Nat} {fn : mach.PhysMachFunction} {l : Std.U32} {b : Std.Usize} {t : Std.U32}
    (hf : prog.functions.val[f]? = some fn) (hl : l.val < fn.num_labels.val)
    (hb : lb.val[f]? = some b) (hlab : val.o.labels.val[b.val + l.val]? = some t)
    (hne : t ≠ core.num.U32.MAX) :
    ∃ (j : Nat) (v : alloc.vec.Vec encode.verify.Step) (st : encode.verify.Step),
      wit.steps.val[f]? = some v ∧ v.val[j]? = some st ∧
      fn.ops.val[st.first.val]? = some (.Label l) ∧ t.val = EncodeVerify.stepAddr addrs f j := by
  have hfl : f < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all0, _, ⟨val0, chunks, t0, hwc0, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hl0 : all0.val.length = prog.functions.val.length := by
    simpa [alloc.vec.Vec.deref] using walk_chunk_pre_len hwc0
  have heqv : all0.val = all.val := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < prog.functions.val.length
    · have hpl := prog.functions.property
      let iu : Std.Usize := UScalar.ofNatCore i (by scalar_tac)
      have hiu : iu.val = i := UScalar.ofNatCore_val_eq _
      obtain ⟨pf, h1, h2⟩ := hall iu (by simp) (by omega)
      obtain ⟨pf', h1', h2'⟩ := hprep iu (by omega)
      rw [h2] at h2'
      have := Result.ok_injective h2'
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      rw [hiu] at h1 h1'
      rw [h1, h1']
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have heq : all0 = all := by
    exact (alloc.vec.Vec.eq_iff _ _).mpr heqv
  subst heq
  rw [hwc] at hwc0
  have hv0 : val = val0 := by
    have := Result.ok_injective hwc0
    simpa using this
  subst hv0
  obtain ⟨Ws, Cs, lbs, sbs, hwb', hruns, _, _, _, _, hgood, hlori⟩ := walk_chunk_cursor ht rfl hnar hwc
  rw [hwb] at hwb'
  have hlbs := Result.ok_injective hwb'
  simp only [Prod.mk.injEq] at hlbs
  obtain ⟨rfl, rfl⟩ := hlbs
  have haddr : t0.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  have hsa := addrs_of_good hch hfin haddr hgood
  obtain ⟨fi, f', v, j, st, l', hfi, hf', hv, hst, hop, hlt', hidx, hx⟩ := hlori _ t hlab hne
  obtain ⟨-, hlbfi⟩ := hruns fi (by simpa using hfi)
  have hfil : fi.val < prog.functions.val.length := by simpa using hfi
  obtain ⟨x1, hx1, hx1v⟩ := walk_bases_of_spec hwb f hfl
  obtain ⟨x2, hx2, hx2v⟩ := walk_bases_of_spec hwb fi.val hfil
  rw [hb, Option.some.injEq] at hx1
  rw [hlbfi, Option.some.injEq] at hx2
  subst hx1 hx2
  have hd := lbase_disjoint prog.functions.val hf' hf hlt' hl
    (by rw [← hx2v, ← hx1v]; exact hidx.symm)
  obtain ⟨hff, hll⟩ := hd
  have hl' : l' = l := UScalar.eq_of_val_eq hll
  subst hl'
  rw [hff] at hf' hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  refine ⟨j, v, st, hv, hst, hop, ?_⟩
  have := hsa fi v j st (by rw [hff]; exact hv) hst
  rw [hx, ← hff]
  exact this.symm

/-- **The cursor only moves forward** along a run. -/
theorem RunX86.cur_mono {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {pre : Slice encode.verify.PreparedFunc}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {fi : Std.Usize}
    {W : Nat → encode.verify.Walk} {C : Nat → encode.verify.Cursor}
    (hr : RunX86 prog out prims pre steps fi W C)
    {v : alloc.vec.Vec encode.verify.Step} (hv : steps.val[fi.val]? = some v)
    {j j' : Nat} (hjj : j ≤ j') (hj' : j' ≤ v.val.length) :
    (C j).cur.val ≤ (C j').cur.val := by
  induction j' with
  | zero => have : j = 0 := by omega
            subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with hl | hl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, len, hlen, _⟩ := hr.step hv (j := n) (by omega)
      have := ih (by omega) (by omega)
      omega
    · have : j = n + 1 := by omega
      subst this; exact le_rfl

end BeamcProofs.Sim.VerifyCursorX86
