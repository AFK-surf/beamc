/-
E7 `⇒` on x86-64 (V1b's `EncodedFacts` E7 conjunct, the direction `nativeMachEv_x86`'s `F` input reads): every
reduction-check site the validator returns (`reds_sites`) is a debit `sub r14, imm` at its address.

The chain:
* `x86_step` pushes `(at, cost)` onto `o.reds` exactly when the extracted `reds_cost` of the step is
  non-zero, at the address `at` where it compares the step's expected bytes (`check_bytes`); every
  other writer of `WalkOut` leaves `reds` alone (`bind_label_reds`, `record_sps_reds`);
* the walk's loops, `walk_one`, the chunk loop and `walk_chunk` keep that (`*_reds`);
* `finish_walk_sites` returns `sort_sites` of the chunk's `reds`, and `sort_sites` returns only
  rows of its input (`sort_sites_mem`);
* on the certified build a site's step is a one-op `STEP_OP` step (`layout_kind_op`) whose op is
  `AluRI Sub r14 imm` (`reds_site_cost_ne`), so its expected bytes are `emit_op`'s with
  `X86DebitEncoding` (`expect_x86_kind0In`), and `check_bytes` puts them at `at`.
-/
import BeamcProofs.Sim.MachToIsa.VerifyStepAddr
import BeamcProofs.Sim.MachToIsa.VerifyKindX86
import BeamcProofs.Sim.MachToIsa.VerifyStraightX86
import BeamcProofs.Top.NativeEncodedInX86Cert

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyRedsSites

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err vpush_ok target_ne_self)
open BeamcProofs.Sim.VerifyStepAddr (PlacedX86 merge_out_step_at efs_ok vset_len vidx_mut_ok
  mem_set_or layout_loop_ok)

/-! ## `reds` is written only by `x86_step` -/

/-- `bind_label` only binds a label: the sites are unchanged. -/
theorem bind_label_reds {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} {s : encode.verify.Step} {c : encode.verify.Cursor}
    {pc : Std.U32} {outlined : Bool} {r}
    (h : encode.verify.bind_label prog out prims o f s c pc outlined = ok (r, o')) :
    o'.reds = o.reds := by
  unfold encode.verify.bind_label at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · out_fin
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    out_fin
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    out_fin
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    out_fin
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  out_fin

theorem record_sps_loop_reds (pc : Std.U32) (sps : Slice (Std.U32 × Std.U32)) :
    ∀ n (o : encode.verify.WalkOut) (ok1 : Bool) (k : Std.Usize) {o' : encode.verify.WalkOut}
      {b : Bool}, sps.val.length - k.val = n →
      encode.verify.record_sps_loop o pc sps ok1 k = ok (o', b) → o'.reds = o.reds := by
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

/-- `record_sps` only records safepoint addresses: the sites are unchanged. -/
theorem record_sps_reds {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {o o' : encode.verify.WalkOut} {pc : Std.U32}
    {sps : Slice (Std.U32 × Std.U32)} {r}
    (h : encode.verify.record_sps prog out prims o pc sps = ok (r, o')) :
    o'.reds = o.reds := by
  unfold encode.verify.record_sps at h
  obtain ⟨⟨o1, ok1⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := record_sps_loop_reds pc sps _ o true 0#usize rfl h1
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, e]
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    rw [← h.2, e]

/-! ## `x86_step` -/

/-- The site an accepted step may push: `(pc, c)` with the step's non-zero `reds_cost` `c`. -/
def Pushed (prog : mach.PhysMachProgram) (fi : Std.Usize) (s : encode.verify.Step) (pc : Std.U32)
    (r r' : List (Std.U32 × Std.U32)) : Prop :=
  r' = r ∨ ∃ (f : mach.PhysMachFunction) (c : Std.U32), prog.functions.val[fi.val]? = some f ∧
    encode.verify.reds_cost f s mach.X86_REGS.reds = ok c ∧ c ≠ 0#u32 ∧ r' = r ++ [(pc, c)]

set_option hygiene false in
/-- `x86_step` up to its cost (`x86_place`, `bind_label` accepted): names the function `f0`
(`hf0`), the address `pc`, `bind_label`'s `hbl` and the cost `cst` (`hcost`). -/
macro "x86_head_r" : tactic => `(tactic| (
  unfold encode.verify.x86_step at h
  obtain ⟨f0, hf0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r, w1, c1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with val | e
  rotate_left
  branch_err e
  branch_ok val
  obtain ⟨pc, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r1, o1⟩, hbl, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r1 with u | e
  rotate_left
  branch_err e
  branch_ok u
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cst, hcost, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨pc, ?_⟩))

set_option maxHeartbeats 1600000 in
/-- **A step the walk accepted** pushed at most one site, `(pc, reds_cost)` with a non-zero cost,
at the address `pc` where it compared its expectation (`check_bytes`). -/
theorem x86_step_reds {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.Expect}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    ∃ pc : Std.U32, Pushed prog fi s pc o.reds.val o'.reds.val ∧
      ∀ e, ex = some e → ∃ w0 n w1,
        encode.verify.check_bytes prog out prims w0 fi pc e = ok (.Ok n, w1) := by
  have hpush : ∀ {pc : Std.U32} {f0 : mach.PhysMachFunction} {cst : Std.U32}
      {v1 : alloc.vec.Vec (Std.U32 × Std.U32)} {o1 : encode.verify.WalkOut},
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
        prog.functions fi = ok f0 →
      encode.verify.reds_cost f0 s mach.X86_REGS.reds = ok cst → cst ≠ 0#u32 →
      o1.reds = o.reds → alloc.vec.Vec.push o1.reds (pc, cst) = ok v1 →
      Pushed prog fi s pc o.reds.val v1.val := by
    intro pc f0 cst v1 o1 hf0 hcost hne ho1 hv1
    obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hf0
    exact Or.inr ⟨_, cst, List.getElem?_eq_getElem hi, hcost, hne, by rw [vpush_ok hv1, ho1]⟩
  cases ex with
  | none =>
    x86_head_r
    split at h
    · rename_i hne
      obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
      iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      step_fin
      exact ⟨hpush hf0 hcost (by simpa using hne) (bind_label_reds hbl) hv1, fun e he => by cases he⟩
    · iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      step_fin
      exact ⟨Or.inl (by simp [bind_label_reds hbl]), fun e he => by cases he⟩
  | some ex =>
    x86_head_r
    split at h
    · rename_i hne
      obtain ⟨v1, hv1, h⟩ := (bind_eq_ok _ _ _).mp h
      iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      obtain ⟨⟨r3, o2⟩, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r3 with
      | Err e => branch_err e
      | Ok u2 =>
      branch_ok u2
      step_fin
      refine ⟨?_, ?_⟩
      · rw [record_sps_reds hrs]
        exact hpush hf0 hcost (by simpa using hne) (bind_label_reds hbl) hv1
      · intro e' he'
        cases he'
        obtain ⟨w0, hc⟩ := VerifyX86.x86_straight_len_ok hs
        exact ⟨w0, n, w2, hc⟩
    · iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, hs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      obtain ⟨⟨r3, o2⟩, hrs, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r3 with
      | Err e => branch_err e
      | Ok u2 =>
      branch_ok u2
      step_fin
      refine ⟨Or.inl (by rw [record_sps_reds hrs]; simp [bind_label_reds hbl]), ?_⟩
      intro e' he'
      cases he'
      obtain ⟨w0, hc⟩ := VerifyX86.x86_straight_len_ok hs
      exact ⟨w0, n, w2, hc⟩

/-! ## The walk -/

/-- A site recorded by step `j` of function `fi` (with prepared expectations `pre`). -/
def StepSite (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize) (steps : Slice encode.verify.Step)
    (pre : Slice (Option encode.verify.Expect)) (j : Nat) (r : Std.U32 × Std.U32) : Prop :=
  ∃ (st : encode.verify.Step) (f : mach.PhysMachFunction), steps.val[j]? = some st ∧
    prog.functions.val[fi.val]? = some f ∧
    encode.verify.reds_cost f st mach.X86_REGS.reds = ok r.2 ∧ r.2 ≠ 0#u32 ∧
    PlacedX86 prog out prims fi pre j r.1

/-- **The walk's loop** records only sites of its own steps (from `k` on). -/
theorem walk_loop_reds (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.Expect)) :
    ∀ n (k : Std.Usize) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
      (c : encode.verify.Cursor) (s : Str)
      (s1 : String) {w' : encode.verify.Walk} {o' : encode.verify.WalkOut}
      {c' : encode.verify.Cursor} {s' : Str} {s1' : String},
      steps.val.length - k.val = n →
      encode.verify.walk_function_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi steps pre
        c true s s1 k = ok (w', o', c', true, s', s1') →
      ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
        ∃ j, k.val ≤ j ∧ StepSite prog out prims fi steps pre j r := by
  intro n
  induction n with
  | zero =>
    intro k w o c s s1 w' o' c' s' s1' hn h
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
    obtain ⟨_, rfl, _⟩ := h
    intro r hr
    exact Or.inl hr
  | succ n ih =>
    intro k w o c s s1 w' o' c' s' s1' hn h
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
      have hrest := ih k1 w1 o2 c1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_function_loop; exact h)
      cases u
      obtain ⟨pc, hpush, hcb⟩ := x86_step_reds hr
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
      obtain ⟨hi2, rfl⟩ := sidx_ok _ _ _ he0
      intro r hrm
      rcases hrest r hrm with h2 | ⟨j, hj, hsite⟩
      · rcases hpush with he | ⟨f, cst, hf, hcost, hne, he⟩
        · rw [he] at h2; exact Or.inl h2
        · rw [he] at h2
          rcases List.mem_append.mp h2 with h3 | h3
          · exact Or.inl h3
          · right
            rw [List.mem_singleton] at h3
            subst h3
            refine ⟨k.val, le_refl _, _, f, List.getElem?_eq_getElem hi1, hf, hcost, hne, ?_⟩
            intro ex hex
            rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hex
            exact hcb ex hex
      · right
        exact ⟨j, by simp at vk1; omega, hsite⟩

/-- **`walk_function`** records only sites of its own steps. -/
theorem walk_function_reds {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hw : encode.verify.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o')) :
    ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨ ∃ j, StepSite prog out prims fi steps pre j r := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  have h := hw
  unfold encode.verify.walk_function at h
  simp only [hfx, bind_ok, lift] at h
  obtain ⟨cf, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h <;> try verr_absurd
  try dsimp only at h
  vsplit
  vsplit
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, o2, c, run, s', s1'⟩, hwl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  have ho : o' = o2 := by
    clear hwl
    change (if c.in_call_stub = true then _ else _) = _ at h
    split at h
    · obtain ⟨⟨r, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r with
      | Err e => branch_err e
      | Ok u =>
        branch_ok u
        vsplit
        split at h
        · verr_absurd
        · out_last
    · vsplit
      split at h
      · verr_absurd
      · out_last
  subst ho
  intro r hr
  rcases walk_loop_reds prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl hwl r hr with
    h1 | ⟨j, _, hsite⟩
  · exact Or.inl h1
  · exact Or.inr ⟨j, hsite⟩

/-- **`walk_one` on x86-64** records only sites of function `fi`'s witness steps. -/
theorem walk_one_reds {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp false pf =
      ok (.Ok (), w', o', sp')) :
    ∃ v, steps.val[fi.val]? = some v ∧ ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
      ∃ j, StepSite prog out prims fi (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref pf.x86) j r := by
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
    obtain ⟨_, _, rfl, _⟩ := h
    have ho2 := VerifyStepAddr.walk_one_loop1_out _ _ _ o1 _ 0#usize rfl hl
    subst ho2
    obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hv
    exact ⟨_, List.getElem?_eq_getElem hi, fun r hm => walk_function_reds hf hr r hm⟩

/-- A site of step `j` of function `fi`, walked with prepared function `pf`. -/
def GoodSite (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (pre : Slice encode.verify.PreparedFunc)
    (steps : Slice (alloc.vec.Vec encode.verify.Step)) (r : Std.U32 × Std.U32) : Prop :=
  ∃ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (v : alloc.vec.Vec encode.verify.Step)
    (j : Nat), pre.val[fi.val]? = some pf ∧ steps.val[fi.val]? = some v ∧
    StepSite prog out prims fi (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref pf.x86) j r

/-- **The chunk loop** (x86-64) records only good sites. -/
theorem chunk_loop_reds (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (prims : encode.prim_table.PrimTable)
    (lbs sbs : alloc.vec.Vec Std.Usize) (hhi : hi.val ≤ prog.functions.val.length) :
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
      ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
        GoodSite prog out prims pre (alloc.vec.Vec.deref steps) r := by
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
    obtain ⟨_, rfl, _⟩ := h
    intro r hr
    exact Or.inl hr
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
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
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
      have hrest := ih k1 _ o1 w1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_chunk_loop0; exact h)
      cases u
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hpf0
      have hk : k.val < prog.functions.val.length := by
        have : k.val < hi.val := hlt; omega
      obtain ⟨v, hv, hnew⟩ := walk_one_reds (List.getElem?_eq_getElem hk) hr
      intro r hrm
      rcases hrest r hrm with h1 | h1
      · rcases hnew r h1 with h2 | ⟨j, hsite⟩
        · exact Or.inl h2
        · exact Or.inr ⟨k, _, v, j, List.getElem?_eq_getElem hi1, hv, hsite⟩
      · exact Or.inr h1

set_option maxHeartbeats 1000000 in
/-- **An accepted `walk_chunk`** (x86-64, all functions) records only good sites. -/
theorem walk_chunk_reds {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∀ r ∈ val.o.reds.val, GoodSite prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) r := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht, target_ne_self] at ha64
  cases Result.ok_injective ha64
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨lbs, sbs⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Err e => branch_err e
  | Ok vb =>
  branch_ok vb
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨spp, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨sp1, o, w, run, s, s1⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases run with
  | false => first | (simp at h) | (dsimp only at h; simp at h)
  | true =>
  have hnew := chunk_loop_reds prog out pre n wit.steps wit.prims lbs sbs (by rw [hn]; simp)
    (n.val - (0#usize : Std.Usize).val) 0#usize spp _ _ _ _ rfl hl
  change Std.bind _ _ = _ at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨r1, w1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => branch_err e
  | Ok v1 =>
  branch_ok v1
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  intro r hr
  rcases hnew r hr with h1 | h1
  · simp [alloc.vec.Vec.new] at h1
  · exact h1

/-! ## `finish_walk_sites` and `sort_sites` -/

theorem merge_out_reds {a b r : encode.verify.WalkOut}
    (h : encode.verify.merge_out a b = ok r) : r.reds.val = a.reds.val ++ b.reds.val := by
  unfold encode.verify.merge_out at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  have := efs_ok h2
  simpa [alloc.vec.Vec.deref] using this

/-- **The chunk loop of `finish_walk_sites`** gathers only sites the chunks recorded. -/
theorem finish_loop0_reds (P : Std.U32 × Std.U32 → Prop)
    (mout : encode.verify.WalkOut) (hm : ∀ e ∈ mout.reds.val, P e)
    (sp_bases : alloc.vec.Vec Std.Usize) :
    ∀ n (sp_pcs : alloc.vec.Vec Std.U32) (seen : alloc.vec.Vec Bool)
      (master : Option encode.verify.Walk) (mout1 : encode.verify.WalkOut)
      (entries : encode.verify.Entries) (ok1 : Bool)
      (chunks : alloc.vec.Vec encode.verify.WalkChunk) (ci : Std.Usize) {r},
      chunks.val.length - ci.val = n →
      (∀ c ∈ chunks.val, ∀ e ∈ c.o.reds.val, P e) → (∀ e ∈ mout1.reds.val, P e) →
      encode.verify.finish_walk_sites_loop0 mout sp_bases sp_pcs seen master mout1 entries ok1
        chunks ci = ok r →
      ∀ e ∈ r.2.2.2.1.reds.val, P e := by
  intro n
  induction n with
  | zero =>
    intro sp_pcs seen master mout1 entries ok1 chunks ci r hn hc hm1 h
    have hge : ¬ (ci < alloc.vec.Vec.len chunks) := by
      intro hc'; have : ci.val < chunks.val.length := hc'; omega
    unfold encode.verify.finish_walk_sites_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.finish_walk_sites_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    exact hm1
  | succ n ih =>
    intro sp_pcs seen master mout1 entries ok1 chunks ci r hn hc hm1 h
    have hlt : ci < alloc.vec.Vec.len chunks := by
      show ci.val < chunks.val.length; omega
    unfold encode.verify.finish_walk_sites_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.finish_walk_sites_loop0.body, hlt, ite_true, lift, bind_ok] at hb
    obtain ⟨⟨wc, back⟩, hwc, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, hwcv, rfl⟩ := vidx_mut_ok hwc
    obtain ⟨w0, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only [core.mem.replace] at hb
    obtain ⟨⟨wc1, back1⟩, hwc1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, hwc1e, rfl⟩ := vidx_mut_ok hwc1
    try dsimp only [core.mem.replace] at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨mout2, hm2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ci1, hci1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vci := uadd_val hci1
    cases Result.ok_injective hb
    dsimp only at h
    have hwc1v : wc1.o = wc.o := by
      rw [hwc1e]
      simp [alloc.vec.Vec.set_val_eq]
    have hci1 : ci1.val = ci.val + 1 := by simp at vci; omega
    refine ih _ _ _ mout2 _ _ _ ci1 ?_ ?_ ?_ (by
      unfold encode.verify.finish_walk_sites_loop0; exact h)
    · rw [vset_len, vset_len]; omega
    · intro c hcm e he
      simp only [alloc.vec.Vec.set_val_eq] at hcm
      rcases mem_set_or hcm with hcm | rfl
      · rcases mem_set_or hcm with hcm | rfl
        · exact hc c hcm e he
        · exact hc _ (List.getElem_mem _) e (by rw [← hwcv]; exact he)
      · exact hm e he
    · intro e he
      rw [merge_out_reds hm2] at he
      rcases List.mem_append.mp he with he | he
      · exact hm1 e he
      · rw [hwc1v, hwcv] at he
        exact hc _ (List.getElem_mem _) e he

open VerifyStepAddr in
set_option maxHeartbeats 1000000 in
/-- **`finish_walk_sites`** returns `sort_sites` of sites the chunks recorded. -/
theorem finish_sort (P : Std.U32 × Std.U32 → Prop) {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness}
    {chunks : alloc.vec.Vec encode.verify.WalkChunk} {t}
    (hc : ∀ c ∈ chunks.val, ∀ e ∈ c.o.reds.val, P e)
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t)) :
    ∃ sr : Slice (Std.U32 × Std.U32), (∀ e ∈ sr.val, P e) ∧
      encode.verify.sort_sites sr = ok (.Ok t.2.2.1) := by
  unfold encode.verify.finish_walk_sites at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨lbs, sbs⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mout, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  have hm : ∀ e ∈ mout.reds.val, P e := by
    unfold encode.verify.empty_out at hmo
    cases Result.ok_injective hmo
    simp [alloc.vec.Vec.new]
  obtain ⟨r0, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgood := finish_loop0_reds P mout hm sbs _ _ _ _ mout _ _ chunks 0#usize rfl hc hm hl0
  obtain ⟨sp1, seen1, master, mout1, entries, ok1⟩ := r0
  try dsimp only at h
  obtain ⟨ok2, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases master with
  | none => verr_absurd
  | some m =>
  try dsimp only at h
  vsplit
  chk u0
  chk u1
  chk2 val m1
  chk u2
  chk u4
  chk u5
  chk u6
  obtain ⟨r7, h7, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r7 with val1 | e7
  rotate_left
  · branch_err' e7
  branch_ok val1
  chk val2
  chk val3
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  exact ⟨_, by simpa [alloc.vec.Vec.deref] using hgood, h7⟩

/-- `sort_sites`' merge loop returns only rows of its input. -/
theorem sort_loop1_mem (v : Slice (Std.U32 × Std.U32)) (order : alloc.vec.Vec Std.U32) :
    ∀ n (i : Std.Usize) (out : alloc.vec.Vec (Std.U32 × Std.U32)) {res},
      order.val.length - i.val = n → (∀ x ∈ out.val, x ∈ v.val) →
      encode.verify.sort_sites_loop1 v i order out = ok (.Ok res) → ∀ x ∈ res.val, x ∈ v.val := by
  intro n
  induction n with
  | zero =>
    intro i out res hn hout h
    have hge : ¬ (i < alloc.vec.Vec.len order) := by
      intro hc; have : i.val < order.val.length := hc; omega
    unfold encode.verify.sort_sites_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.sort_sites_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    exact hout
  | succ n ih =>
    intro i out res hn hout h
    have hlt : i < alloc.vec.Vec.len order := by
      show i.val < order.val.length; omega
    have hmax := usize_max_ge
    have hp := order.property
    unfold encode.verify.sort_sites_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.sort_sites_loop1.body, hlt, ite_true, lift, bind_ok] at hb
    obtain ⟨i2, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨site, hsite, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨hsi, rfl⟩ := sidx_ok _ _ _ hsite
    have hmem : v.val[(UScalar.cast .Usize i2).val] ∈ v.val := List.getElem_mem _
    split at hb
    · obtain ⟨out1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i4, hi4, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vi4 := uadd_val hi4
      cases Result.ok_injective hb
      dsimp only at h
      refine ih i4 out1 (by simp at vi4; omega) ?_ (by unfold encode.verify.sort_sites_loop1; exact h)
      intro x hx
      rw [vpush_ok ho1] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hout x hx
      · rw [List.mem_singleton] at hx; subst hx; exact hmem
    · obtain ⟨i4, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨⟨i5, x5⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      generalize v.val[(UScalar.cast .Usize i2).val] = site at hb hmem
      obtain ⟨i6, i7⟩ := site
      change (if (i5 != i6) = true then _ else _) = ok stp at hb
      split at hb
      · obtain ⟨out1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨i8, hi8, hb⟩ := (bind_eq_ok _ _ _).mp hb
        have vi8 := uadd_val hi8
        cases Result.ok_injective hb
        dsimp only at h
        refine ih i8 out1 (by simp at vi8; omega) ?_
          (by unfold encode.verify.sort_sites_loop1; exact h)
        intro x hx
        rw [vpush_ok ho1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hout x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hmem
      · obtain ⟨⟨y8, i8⟩, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
        change (if (i8 != i7) = true then _ else _) = ok stp at hb
        split at hb
        · obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
          cases Result.ok_injective hb
          dsimp only at h
          have h := Result.ok_injective h
          simp at h
        · obtain ⟨i9, hi9, hb⟩ := (bind_eq_ok _ _ _).mp hb
          have vi9 := uadd_val hi9
          cases Result.ok_injective hb
          dsimp only at h
          exact ih i9 out (by simp at vi9; omega) hout
            (by unfold encode.verify.sort_sites_loop1; exact h)

/-- **`sort_sites`** returns only rows of its input. -/
theorem sort_sites_mem {v : Slice (Std.U32 × Std.U32)} {res : alloc.vec.Vec (Std.U32 × Std.U32)}
    (h : encode.verify.sort_sites v = ok (.Ok res)) : ∀ x ∈ res.val, x ∈ v.val := by
  unfold encode.verify.sort_sites at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨order, _, h⟩ := (bind_eq_ok _ _ _).mp h
  exact sort_loop1_mem v order _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h

/-! ## Every site of `verify_encoded_layout` is a good site -/

/-- **The sites of `verify_encoded_layout`** (x86-64): every returned site was recorded by a step
of the walk with a non-zero cost, at the address where the walk compared that step's bytes. -/
theorem layout_sites_good {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets))) :
    ∃ all : alloc.vec.Vec encode.verify.PreparedFunc,
      (∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf, all.val[j.val]? = some pf ∧
        encode.verify.prepare_function prog wit out.target j = ok (.Ok pf)) ∧
      ∀ r ∈ reds.val, GoodSite prog out wit.prims (alloc.vec.Vec.deref all)
        (alloc.vec.Vec.deref wit.steps) r := by
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hgood := walk_chunk_reds ht rfl hwc
  obtain ⟨sr, hsr, hsort⟩ := finish_sort
    (GoodSite prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps))
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  have hred : t.2.2.1 = reds := by
    simp only [Prod.mk.injEq] at hp; exact hp.1.symm
  rw [hred] at hsort
  refine ⟨all, fun j hj => hall j (Nat.zero_le _) hj, fun r hr => hsr r (sort_sites_mem hsort r hr)⟩

/-! ## The debit at a site -/

/-- **`reds_site_cost`**: a non-zero cost is a debit `AluRI Sub reds imm` (`imm > 0`) followed by
`Jcc Le`, and the cost is `imm`. -/
theorem reds_site_cost_ne {ops : Slice mach.MachOp} {k : Std.Usize} {reds : Std.U8} {c : Std.U32}
    (h : encode.verify.reds_site_cost ops k reds = ok c) (hc : c ≠ 0#u32) :
    ∃ (imm : Std.I32) (l : Std.U32), ops.val[k.val]? = some (.AluRI .Sub reds imm) ∧
      ops.val[k.val + 1]? = some (.Jcc .Le l) ∧ 0 < imm.val ∧ c = IScalar.hcast .U32 imm := by
  have hmax := usize_max_ge
  have hp := ops.property
  unfold encode.verify.reds_site_cost at h
  obtain ⟨i, hi, h1⟩ := (bind_eq_ok _ _ _).mp h
  clear h
  dsimp only at h1
  split at h1
  · exact absurd (Result.ok_injective h1).symm hc
  rename_i hlt
  have vi := uadd_val hi
  obtain ⟨m0, hmo, h2⟩ := (bind_eq_ok _ _ _).mp h1
  clear h1
  obtain ⟨m1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h2
  clear h2
  obtain ⟨hk0, hmo'⟩ := sidx_ok _ _ _ hmo
  obtain ⟨hk1, hmo1'⟩ := sidx_ok _ _ _ hmo1
  have hik : i.val = k.val + 1 := by simp at vi; omega
  have e0 : ops.val[k.val]? = some m0 := by rw [hmo', List.getElem?_eq_getElem hk0]
  have e1 : ops.val[k.val + 1]? = some m1 := by
    rw [hmo1', ← hik, List.getElem?_eq_getElem hk1]
  clear hmo hmo1 hmo' hmo1'
  cases m0 with
  | AluRI ao dst imm =>
    cases m1 with
    | Jcc cnd l =>
      cases ao with
      | Sub =>
        cases cnd with
        | Le =>
          dsimp only at h
          split_ifs at h with hd himm
          · subst hd
            refine ⟨imm, l, e0, e1, ?_, (Result.ok_injective h).symm⟩
            have : (0#i32 : Std.I32) < imm := himm
            simpa using this
          · exact absurd (Result.ok_injective h).symm hc
          · exact absurd (Result.ok_injective h).symm hc
        | _ => exact absurd (Result.ok_injective h).symm hc
      | _ => exact absurd (Result.ok_injective h).symm hc
    | _ => exact absurd (Result.ok_injective h).symm hc
  | _ => exact absurd (Result.ok_injective h).symm hc

/-- The cost of a debit `imm > 0` as the `Nat` the site table carries. -/
theorem hcast_val_pos {imm : Std.I32} (h : 0 < imm.val) : (IScalar.hcast .U32 imm).val = imm.val.toNat := by
  rw [IScalar.hcast_val_eq]
  have hb := imm.hmax
  have hlt : imm.val < 2 ^ 32 := by
    have : imm.val < 2 ^ 31 := by simpa [IScalar.max, IScalarTy.numBits] using hb
    omega
  congr 1
  exact Int.emod_eq_of_lt (by omega) (by simpa using hlt)

/-- The site table as a cost lookup: literally `Image.redsSites` (`Top/Pipeline.lean`) of a
table whose `redsSites` is `some (reds.val.map fun s => (s.1.val, s.2.val))`. -/
def siteCost (reds : alloc.vec.Vec (Std.U32 × Std.U32)) (p : Nat) : Option Nat :=
  ((reds.val.map fun s => (s.1.val, s.2.val)).find? (fun s => s.1 == p)).map (·.2)

theorem siteCost_mem {reds : alloc.vec.Vec (Std.U32 × Std.U32)} {p c : Nat}
    (h : siteCost reds p = some c) : ∃ r ∈ reds.val, r.1.val = p ∧ r.2.val = c := by
  unfold siteCost at h
  obtain ⟨⟨a, b⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨r, hr, by simpa using hp, rfl⟩

open BeamcProofs.Sim.VerifyLocalX86 (NarrowKind NotRuleOp prepare_kind_op prep_step) in
open BeamcProofs.EncodeVerify.Certified (CertifiedStep verify_certified_narrowKinds) in
set_option maxHeartbeats 1000000 in
/-- **E7 ⇒ (x86-64, certified build)**: a site of the table is a debit `sub r14, imm` at its
address, with cost `imm`. -/
theorem site_debit {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    {p c : Nat} (hc : siteCost reds p = some c) :
    ∃ (imm : Std.I32) (bs : List Std.U8), X86BytesAt out.text.val p bs ∧
      0 < imm.val ∧ c = imm.val.toNat ∧
      decodeX86 (bs.map (·.bv)) =
        some ⟨0, true, [(immForm imm).1], 5, some (.reg 14), (immForm imm).2⟩ := by
  obtain ⟨hcs, hl⟩ := verify_certified_narrowKinds prog out w _ h
  obtain ⟨r, hr, hrp, hrc⟩ := siteCost_mem hc
  obtain ⟨all, hall, hgood⟩ := layout_sites_good ht hl
  obtain ⟨fi, pf, v, j, hpf, hv, st, f, hst, hf, hcost, hne, hpl⟩ := hgood r hr
  have hv' : w.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv
  have hst' : v.val[j]? = some st := by simpa [alloc.vec.Vec.deref] using hst
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  -- the op: a debit `AluRI Sub r14 imm`
  unfold encode.verify.reds_cost at hcost
  simp only [lift, bind_ok] at hcost
  obtain ⟨imm, l, hop, -, himm, hcv⟩ := reds_site_cost_ne hcost hne
  have hreds : mach.X86_REGS.reds = 14#u8 := by simp only [mach.X86_REGS]
  rw [hreds] at hop
  have hop' : f.ops.val[st.first.val]? = some (.AluRI .Sub 14#u8 imm) := by
    simpa [alloc.vec.Vec.deref] using hop
  -- the step: certified, one op, `STEP_OP`
  have hcert : CertifiedStep st := hcs v (List.mem_of_getElem? hv') st (List.mem_of_getElem? hst')
  have hnk : NarrowKind st := by
    unfold NarrowKind
    rcases hcert.1 with e | e | e | e <;> rw [e]
    · left; simp [encode.verify.STEP_OP]
    · right; left; simp [encode.verify.STEP_PRIM]
    · right; right; left; simp [encode.verify.STEP_RT]
    · right; right; right; simp [encode.verify.STEP_GROW_CALL]
  obtain ⟨pf', hpf', hprep⟩ := hall fi hfl
  have hpfe : pf' = pf := by
    have : (alloc.vec.Vec.deref all).val[fi.val]? = some pf' := by
      simpa [alloc.vec.Vec.deref] using hpf'
    rw [hpf] at this; exact (Option.some.inj this).symm
  subst hpfe
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', ho, hstep⟩ := prep_step hf hprep hv' hst'
  have hnr : NotRuleOp (.AluRI .Sub 14#u8 imm) :=
    ⟨(by intro d l' he; cases he), (by intro s sp he; cases he), (by intro fr he; cases he)⟩
  have hk := prepare_kind_op hnk hcert.2.1 hop' (by intro l' he; cases he) hnr hstep
  have hout := hcert.2.2.1
  obtain ⟨ex, sites1, rfl, hex⟩ := VerifyX86.prepare_step_kind0 hk hop' trivial
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_FIRST])
    (by rw [hout]; simp [encode.verify.OUT_NONE, encode.verify.OUT_CALL_NEXT]) hstep
  obtain ⟨bs, hbs, hfields, hsps, -, hdeb⟩ :=
    VerifyX86.expect_x86_kind0In hk hcert.2.1 hop' trivial (by show (14 : Nat) < 16; decide) hex
  obtain ⟨w0, n, w1, hcb⟩ := hpl ex (by simpa [alloc.vec.Vec.deref] using ho)
  obtain ⟨hle, hpfx⟩ := VerifyX86.check_bytes_plain hfields hsps hcb
  refine ⟨imm, bs, ?_, himm, ?_, hdeb imm rfl⟩
  · rw [← hrp]; exact x86BytesAt_of_prefix (hbs ▸ hpfx) (by omega)
  · rw [← hrc, hcv]; exact hcast_val_pos himm

/-- `decodeX86`'s prefix and `REX.W` fields, whatever the opcode bytes. -/
theorem decode_fields {pfx : BitVec 8} {rex : BitVec 4} {bs : List (BitVec 8)} {i : Inst}
    (h : (let w := rex.getLsbD 3
      let opc : Option (List (BitVec 8) × List (BitVec 8)) := match bs with
        | b :: c :: r => if b &&& 0xFF#8 = 0x0F#8 then some ([b, c], r) else some ([b], c :: r)
        | [b] => some ([b], [])
        | [] => none
      match opc with
      | none => none
      | some (op, bs) =>
        match kind w op with
        | none => none
        | some (.plain n) =>
          if bs.length = n then some ⟨pfx, w, op, 0, none, bs⟩ else none
        | some (.plusR n) =>
          let last := op.getLast?.getD 0
          let op' := op.dropLast ++ [last &&& 0xF8#8]
          if bs.length = n then
            some ⟨pfx, w, op', rex.extractLsb' 0 1 ++ last.extractLsb' 0 3, none, bs⟩
          else none
        | some (.modrm n) =>
          match modrm rex bs with
          | none => none
          | some (reg, rm, bs) => if bs.length = n then some ⟨pfx, w, op, reg, some rm, bs⟩ else none) = some i) :
    i.pfx = pfx ∧ i.w = rex.getLsbD 3 := by
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h; exact ⟨rfl, rfl⟩
    · split at h <;> cases h; exact ⟨rfl, rfl⟩
    · split at h
      · cases h
      · split at h <;> cases h; exact ⟨rfl, rfl⟩

/-- An instruction `decodeX86` reads with no legacy prefix and `REX.W` starts with a `REX.W` byte
(`0x48`–`0x4F`). -/
theorem decode_rexw {bs : List (BitVec 8)} {i : Inst} (h : decodeX86 bs = some i)
    (hp : i.pfx = 0#8) (hw : i.w = true) : ∃ b r, bs = b :: r ∧ b &&& 0xF8#8 = 0x48#8 := by
  rcases bs with _ | ⟨b, r⟩
  · simp [decodeX86] at h
  refine ⟨b, r, rfl, ?_⟩
  unfold decodeX86 at h
  by_cases hpre : b &&& 0xFF#8 = 0x66#8 ∨ b &&& 0xFF#8 = 0xF2#8 ∨ b &&& 0xFF#8 = 0xF3#8
  · exfalso
    simp only [hpre, ite_true] at h
    rcases r with _ | ⟨b2, r2⟩
    · try dsimp only at h
      first | (cases h) | (have := (decode_fields h).1; rw [hp] at this; subst this; revert hpre; decide)
    · by_cases hr : b2 &&& 0xF0#8 = 0x40#8
      · simp only [hr, ite_true] at h
        try dsimp only at h
        first | (cases h) | (have := (decode_fields h).1; rw [hp] at this; subst this; revert hpre; decide)
      · simp only [hr, ite_false] at h
        try dsimp only at h
        first | (cases h) | (have := (decode_fields h).1; rw [hp] at this; subst this; revert hpre; decide)
  · simp only [hpre, ite_false] at h
    by_cases hr : b &&& 0xF0#8 = 0x40#8
    · simp only [hr, ite_true] at h
      try dsimp only at h
      first | (cases h) | (have := (decode_fields h).2; rw [hw] at this
                           revert hr this; generalize b = x; revert x; decide)
    · simp only [hr, ite_false] at h
      try dsimp only at h
      first | (cases h) | (have := (decode_fields h).2; rw [hw] at this; simp at this)

/-- **`costs_none_of_not_debit`** (x86-64, certified build): where the byte at `p` is not a
`REX.W` prefix (`0x48`–`0x4F`), there is no reduction-check site. -/
theorem costs_none_of_not_debit {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    {p : Nat} (hp : ∀ b : Std.U8, X86BytesAt out.text.val p [b] → b.bv &&& 0xF8#8 ≠ 0x48#8) :
    siteCost reds p = none := by
  cases hc : siteCost reds p with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨imm, bs, hat, -, -, hdec⟩ := site_debit ht h hc
    obtain ⟨b, r, hbs, hb⟩ := decode_rexw hdec rfl rfl
    rcases bs with _ | ⟨b0, rest⟩
    · simp at hbs
    simp only [List.map_cons, List.cons.injEq] at hbs
    obtain ⟨hb0, -⟩ := hbs
    apply hp b0 _ (by rw [hb0]; exact hb)
    obtain ⟨pre, post, hcode, hlen⟩ := hat
    exact ⟨pre, rest ++ post, by rw [hcode]; simp, hlen⟩

end BeamcProofs.Sim.VerifyRedsSites
