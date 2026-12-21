import BeamcProofs.RouteB.E2.Barrier

/-!
# E2 producer: every collection is on its side of the frame (`SEGPROD-GROW-UNENTERED` (a))

`certcheck_mach::csr_home_slot` decides a CSR's home at a collection from the collection's kind,
which the checker reads off the segment: the stack-growth `Gc` step (`sp = NONE`) is outside the
frame, every other collection inside it. The producer places them so
(`segprod::collects_where_framed`, used by `gc_roots` and `call_roots`): a collection that is not
where the kind says gets the root `Reg NONE`, which `check_segment` refuses.

Here, for every root set the producer emits without `Reg NONE`, at stack offset `s` (0 until
`FrameEnter`):
* the stack-growth one (`safepoint = NONE`) is at `s = 0`;
* for `frame_size ≠ 0` (`MachEv.CallSiteOk`: `entered ∨ frameSize = 0`), every other collecting
  boundary is at `s ≠ 0`, for a `Gc` step's
  `gc_roots` and for every collecting barrier's `call_roots` (`one_op_send`, `one_op_callFunc`, …
  expose `call_roots p mf ar pos sp = ok (roots, ar')`);
* `FrameEnter` is only of the function's own nonzero frame, at offset 0, and leaves `-frame_size`
  (`one_op_frameEnter_paired`); `FrameExit` is only at `-frame_size` and is immediately followed by
  the path's end, `Ret` / `TailJmpFunc` / `TailJmpInd` (`one_op_frameExit_paired`,
  `ends_after_exit_true`): no step runs after it. So the offset is nonzero from `FrameEnter` to
  `FrameExit`, and **a stack growth after `FrameEnter` is unreachable**, and no collecting boundary
  lies between `FrameExit` and the end.

Open (`SEGPROD-GROW-UNENTERED` (b), RULES.md, V2): on each path `FrameEnter` and `FrameExit` use the
same frame (the E2 offset invariant, `HoldsM.pins`' `d`), so that for a framed function at a
collecting boundary `d ≠ 0 ↔ s.entered` of `MachEv`; and the use by rule 7 `gc_sound` (owner V2). No Lean proof touches the checker's `gc_boundary` / `apply_gc` / `csr_home_slot`
yet.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.E2

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- `collects_where_framed` accepting: the stack growth at offset 0; any other collection of a
framed function at an offset other than 0. -/
theorem collects_where_framed_true {mf : BeamcCore.Mach.mach.PhysMachFunction} {safepoint : Std.U32}
    {s : Std.I64} (h : mach_verify.segprod.collects_where_framed mf safepoint s = ok true) :
    (safepoint = opt_verify.seg.NONE → s = 0#i64) ∧
    (safepoint ≠ opt_verify.seg.NONE → mf.frame_size ≠ 0#u32 → s ≠ 0#i64) := by
  unfold mach_verify.segprod.collects_where_framed at h
  split at h
  · rename_i hn
    have e := Result.ok_injective h
    refine ⟨fun _ => by simpa using e, fun hne => absurd hn hne⟩
  · rename_i hn
    refine ⟨fun he => absurd he hn, fun _ hm hs => ?_⟩
    split at h
    · rename_i hz
      exact absurd hs (by simpa using hz)
    · have e := Result.ok_injective h
      exact hm (by simpa using e)

/-- The refusal root `Reg NONE`. -/
abbrev refusedRoot : opt_verify.seg.Loc := opt_verify.seg.Loc.Reg opt_verify.seg.NONE

/-- **`gc_roots` placed**: a root set without `Reg NONE` comes from an accepting
`collects_where_framed`. -/
theorem gc_roots_framed {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {safepoint : Std.U32} {s : Std.I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.gc_roots p mf ar safepoint s = ok (roots, ar'))
    (hok : refusedRoot ∉ roots.val) :
    (safepoint = opt_verify.seg.NONE → s = 0#i64) ∧
    (safepoint ≠ opt_verify.seg.NONE → mf.frame_size ≠ 0#u32 → s ≠ 0#i64) := by
  unfold mach_verify.segprod.gc_roots at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b with
  | true => exact collects_where_framed_true hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact absurd (by rw [BeamcProofs.Ssa.push_ok _ _ _ hr]; simp [refusedRoot]) hok

/-- **`call_roots` placed**: a collecting call's root set without `Reg NONE` is at an offset
other than 0 when the function has a frame (inside it). -/
theorem call_roots_framed {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.call_roots p mf ar pos s = ok (roots, ar'))
    (hok : refusedRoot ∉ roots.val) :
    mf.frame_size ≠ 0#u32 → s ≠ 0#i64 := by
  intro hm
  unfold mach_verify.segprod.call_roots at h
  obtain ⟨sp, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b with
    | true =>
      have hz : (0#u32 : Std.U32) ≠ opt_verify.seg.NONE := by
        unfold opt_verify.seg.NONE; decide
      exact (collects_where_framed_true hb).2 hz hm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      exact absurd (by rw [BeamcProofs.Ssa.push_ok _ _ _ hr]; simp [refusedRoot]) hok
  · rename_i hsp
    exact (gc_roots_framed h hok).2 hsp hm

/-- **T9 `CallRt Send`, placed**: a `Send` barrier the checker accepts (no refusal root) of a
framed function is produced inside its frame. -/
theorem one_op_send_framed {k : Std.U32} {imm args roots ws}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Send k) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub'))
    (ho : o = .Step (.Barrier mach_verify.segprod.B_SEND imm args roots) ws)
    (hok : refusedRoot ∉ roots.val) (hm : mf.frame_size ≠ 0#u32) : sp ≠ 0#i64 := by
  obtain ⟨-, -, a1, a2, pid, msg, ar1, ar2, args', ws', ar3, roots', -, -, -, -, -, hr, -, ho'⟩ :=
    one_op_send h
  rw [ho'] at ho
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := ho
  exact call_roots_framed hr hok hm

/-- `hcast` of a `U32` into an `I64` keeps the value. -/
theorem hcast_u32_i64_val (x : Std.U32) : (UScalar.hcast .I64 x : Std.I64).val = (x.val : Int) := by
  have hi : x.val < 2 ^ 32 := by scalar_tac
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]; omega

/-- `-. x = ok z`: `z` is `-x`. -/
theorem ineg_val {x z : Std.I64} (h : (-. x : Result Std.I64) = ok z) : z.val = -x.val := by
  have e := IScalar.tryMk_eq .I64 (-x.val)
  have hn : (-. x : Result Std.I64) = IScalar.tryMk .I64 (-x.val) := rfl
  rw [hn] at h
  rw [h] at e
  exact e.1

/-- `x - y = ok z`: `z` is `x - y`. -/
theorem isub_val {x y z : Std.I64} (h : x - y = ok z) : z.val = x.val - y.val := by
  have e := IScalar.sub_equiv x y
  rw [h] at e
  exact e.2.1

/-- **T5 `FrameExit frame`, paired** (`ERR_FRAME`): only the function's own frame, at offset
`-frame_size`; one `Float` step (the CSR reloads, `frame_exit_writes`), the producer's state
unchanged, and the stack offset becomes `sp + frame`. -/
theorem one_op_frameExit_paired {frame : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit frame) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    frame = mf.frame_size ∧ sp.val = -(mf.frame_size.val : Int) ∧
    mach_verify.segprod.ends_after_exit mf pos = ok true ∧
    p' = p ∧ ∃ f ws, UScalar.hcast .I64 frame = f ∧
      mach_verify.segprod.frame_exit_writes mf ar sp f = ok (ws, ar') ∧
      sp + f = ok sp' ∧ o = .Step .Float ws := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  split at h
  · simp at h
  · rename_i hfr
    have efr : frame = mf.frame_size := UScalar.eq_of_val_eq (by simpa using hfr)
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    · rename_i hsp
      have esp : sp = i1 := IScalar.eq_of_val_eq (by simpa using hsp)
      have ei : UScalar.hcast .I64 mf.frame_size = i := by
        first | exact Result.ok_injective hi | (simp only [lift] at hi; exact Result.ok_injective hi)
      have hspv : sp.val = -(mf.frame_size.val : Int) := by
        rw [esp, ineg_val hi1, ← ei, hcast_u32_i64_val]
      obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      swap
      · simp at h
      rename_i hbt
      subst hbt
      obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ws, ar1⟩, hws, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨sp1, hsp1, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e
      have ef : UScalar.hcast .I64 frame = f := by
        first | exact Result.ok_injective hf | (simp only [lift] at hf; exact Result.ok_injective hf)
      exact ⟨efr, hspv, hb, rfl, f, ws, ef, hws, hsp1, rfl⟩

/-- `ends_after_exit` accepting: the op after `pos` is the path's end, `Ret`, `TailJmpFunc` or
`TailJmpInd` (no step runs after a `FrameExit`). -/
theorem ends_after_exit_true {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Std.Usize}
    (h : mach_verify.segprod.ends_after_exit mf pos = ok true) :
    ∃ i mo, pos + 1#usize = ok i ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops i = ok mo ∧
      (mo = .Ret ∨ (∃ c, mo = .TailJmpFunc c) ∨ (∃ r, mo = .TailJmpInd r)) := by
  unfold mach_verify.segprod.ends_after_exit at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  try simp only [letFun] at h
  split at h
  · simp at h
  · obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    refine ⟨i, mo, hi, hmo, ?_⟩
    clear hmo hi
    cases mo
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨_, rfl⟩)
      | exact Or.inr (Or.inr ⟨_, rfl⟩)
      | (exfalso; revert h; simp only [Result.ok.injEq]; decide)
      | (exfalso; revert h; simp)

/-- **T5 `FrameExit frame`**: the stack offset becomes `sp + frame` (`one_op_frameExit_paired`). -/
theorem one_op_frameExit_offset {frame : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameExit frame) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    p' = p ∧ ∃ f ws, UScalar.hcast .I64 frame = f ∧
      mach_verify.segprod.frame_exit_writes mf ar sp f = ok (ws, ar') ∧
      sp + f = ok sp' ∧ o = .Step .Float ws :=
  (one_op_frameExit_paired h).2.2.2

/-- **T5 `FrameEnter frame`, paired** (`ERR_FRAME`): only the function's own frame, at offset 0;
the offset becomes `-frame_size`. -/
theorem one_op_frameEnter_paired {frame : Std.U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.FrameEnter frame) pos sp start on_path
      first prev sub = ok (.Ok o, p', ar', sp', on', first', prev', sub')) :
    frame = mf.frame_size ∧ frame ≠ 0#u32 ∧ sp = 0#i64 ∧ sp'.val = -(mf.frame_size.val : Int) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  split at h
  · simp at h
  · rename_i hfr
    have efr : frame = mf.frame_size := UScalar.eq_of_val_eq (by simpa using hfr)
    split at h
    · simp at h
    rename_i hf0
    split at h
    · simp at h
    · rename_i hsp
      have esp : sp = 0#i64 := IScalar.eq_of_val_eq (by simpa using hsp)
      obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨sp1, hsp1, h⟩ := (bind_eq_ok _ _ _).mp h
      have ef : UScalar.hcast .I64 frame = f := by
        first | exact Result.ok_injective hf | (simp only [lift] at hf; exact Result.ok_injective hf)
      have hv : sp1.val = -(mf.frame_size.val : Int) := by
        rw [isub_val hsp1, esp, ← ef, hcast_u32_i64_val, efr]; simp
      obtain ⟨w, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨ws, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨saved, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      obtain ⟨n, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨ar1, ws1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨-, -, -, rfl, -⟩ := e
      exact ⟨efr, hf0, esp, hv⟩

/-- **Edge offset** (`ERR_FRAME`): a segment ends `Edge block` only at the stack offset the
segment of `block` starts at (`edge_offset`: 0 for the entry, `-frame_size` in a framed
function). -/
theorem push_edge_offset {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block e : Std.U32} {s : Std.I64}
    (h : mach_verify.segprod.push_edge p mf block s = ok (.Ok e, p')) :
    ∃ o, mach_verify.segprod.edge_offset p mf block = ok o ∧ s = o := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · simp at h
  · rename_i hs
    exact ⟨o, ho, IScalar.eq_of_val_eq (by simpa using hs)⟩

/-- **The frame of `produce`** (`ERR_FRAME`): a function that saves CSRs has a frame, and a
nonzero frame passes `frame_fits`. -/
theorem produce_frame_ok {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Std.Usize}
    {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nblocks sigs atoms = ok (.Ok out, ar')) :
    (mf.saved_csr_mask ≠ 0#u8 → mf.frame_size ≠ 0#u32) ∧
    (mf.frame_size ≠ 0#u32 → mach_verify.segprod.frame_fits mf = ok true) := by
  unfold mach_verify.segprod.produce at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hb : b = true
  · rw [if_pos hb] at h; simp at h
  rw [if_neg hb] at h
  by_cases hn : nblocks = 0#usize
  · rw [if_pos hn] at h; simp at h
  rw [if_neg hn] at h
  by_cases hm : (mf.saved_csr_mask != 0#u8) = true
  · rw [if_pos hm] at h
    by_cases hf0 : mf.frame_size = 0#u32
    · rw [if_pos hf0] at h; simp at h
    rw [if_neg hf0] at h
    by_cases hne : (mf.frame_size != 0#u32) = true
    · rw [if_pos hne] at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hb1t : b1 = true
      · subst hb1t
        exact ⟨fun _ => hf0, fun _ => hb1⟩
      · rw [if_neg hb1t] at h; simp at h
    · exact absurd (UScalar.eq_of_val_eq (by simpa using hne)) hf0
  · rw [if_neg hm] at h
    have hm0 : mf.saved_csr_mask = 0#u8 := UScalar.eq_of_val_eq (by simpa using hm)
    by_cases hne : (mf.frame_size != 0#u32) = true
    · rw [if_pos hne] at h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      by_cases hb1t : b1 = true
      · subst hb1t
        exact ⟨fun hm' => absurd hm0 hm', fun _ => hb1⟩
      · rw [if_neg hb1t] at h; simp at h
    · have hf0 : mf.frame_size = 0#u32 := UScalar.eq_of_val_eq (by simpa using hne)
      exact ⟨fun hm' => absurd hm0 hm', fun hf => absurd hf0 hf⟩

/-- `produce_saved_framed`: a function `produce` accepts that saves CSRs has a frame. -/
theorem produce_saved_framed {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {target : BeamcCore.Opt.Target} {nblocks : Std.Usize}
    {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nblocks sigs atoms = ok (.Ok out, ar')) :
    mf.saved_csr_mask ≠ 0#u8 → mf.frame_size ≠ 0#u32 :=
  (produce_frame_ok h).1

/-- `frame_fits` accepting (`MachEv.Prog.FrameFits` on x86-64, plus a whole number of words): the
saved CSRs' slots fit in the frame, the frame fits in 31 bits, and it is a multiple of 8. -/
theorem frame_fits_true {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (h : mach_verify.segprod.frame_fits mf = ok true) :
    ∃ v, mach_verify.segprod.saved_csrs mf = ok v ∧
      8 * v.val.length ≤ mf.frame_size.val ∧ mf.frame_size.val < 2 ^ 31 ∧
      (UScalar.cast .U64 mf.frame_size) % 8#u64 = ok 0#u64 := by
  unfold mach_verify.segprod.frame_fits at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f, hf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have en : UScalar.cast .U64 (alloc.vec.Vec.len v) = n := by
    first | exact Result.ok_injective hn | (simp only [lift] at hn; exact Result.ok_injective hn)
  have ef : UScalar.cast .U64 mf.frame_size = f := by
    first | exact Result.ok_injective hf | (simp only [lift] at hf; exact Result.ok_injective hf)
  have hlen : (alloc.vec.Vec.len v).val < 2 ^ 64 := by
    have hle : (alloc.vec.Vec.len v).val ≤ Usize.max := by scalar_tac
    have hmx : Usize.max < 2 ^ 64 := by
      have hp := System.Platform.numBits_eq
      first
      | (rcases hp with hp | hp <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, hp])
      | (rcases hp with hp | hp <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, hp] <;> omega)
      | (simp [Usize.max, Usize.numBits, UScalarTy.numBits]; rcases hp with hp | hp <;> simp [hp])
    omega
  have e1 : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  have hnv : n.val = v.val.length := by
    rw [← en, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; rw [← e1]; omega
  have hfv : f.val = mf.frame_size.val := by
    have : mf.frame_size.val < 2 ^ 32 := by scalar_tac
    rw [← ef, UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hi1v : i1.val = 8 * n.val := by
    have e := UScalar.mul_equiv 8#u64 n
    have hm : (8#u64 * n : Result Std.U64) = UScalar.mul 8#u64 n := rfl
    rw [← hm, hi1] at e
    simpa using e.2.1
  split at h
  · rename_i hle
    have hle' : i1.val ≤ f.val := hle
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e2 : (1#u64 <<< 31#i32 : Result Std.U64) = ok 2147483648#u64 := by rfl
    rw [e2] at hi2
    cases Result.ok_injective hi2
    split at h
    · rename_i hlt
      have hlt' : f.val < 2147483648 := hlt
      obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
      have e3 := Result.ok_injective h
      have h30 : i3 = 0#u64 := by simpa using e3
      subst h30
      refine ⟨v, hv, by omega, by omega, by rw [ef]; exact hi3⟩
    · simp at h
  · simp at h

end BeamcProofs.RouteB.E2
