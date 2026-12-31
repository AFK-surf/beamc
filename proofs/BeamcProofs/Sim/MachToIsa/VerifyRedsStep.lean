/-
E7 `⇒` with the site's place (x86-64, certified build): a site of `reds_sites` is the validated
step address `stepAddr addrs i j` of a one-op `STEP_OP` step `j` (op `j`) of function `i` whose op
is the debit `AluRI Sub r14 imm` followed by `Jcc Le`, and that step takes bytes
(`p < stepAddr addrs i (j + 1)`).

`x86_step` pushes the site `(at, cost)` and the placement `(fi, first, at)` at the same `at`
(`x86_step_reds2`); the walk keeps "every site has its placement" (`*_reds2`), and
`walk_chunk_cursor` / `addrs_of_good` (Front B) name every placement's address `Cs fi j`, the
validated `stepAddr`.
-/
import BeamcProofs.Sim.MachToIsa.VerifyRedsSites

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyRedsSites

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err vpush_ok target_ne_self
  bind_label_step_at record_sps_step_at)
open BeamcProofs.Sim.VerifyStepAddr (layout_loop_ok)

set_option hygiene false in
/-- `x86_step` up to its cost, naming also the placement push `hv'`. -/
macro "x86_head_s" : tactic => `(tactic| (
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
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cst, hcost, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfi : i5 = UScalar.cast .U32 fi := by
    simp only [lift] at hi5; exact (Result.ok_injective hi5).symm
  have hv' : v.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, pc)] := by
    rw [vpush_ok hv, bind_label_step_at hbl, hfi]
  refine ⟨pc, ?_⟩))

set_option maxHeartbeats 1600000 in
/-- **A step the walk accepted** pushed its placement `(fi, first, pc)` and at most one site, at
the same `pc`. -/
theorem x86_step_reds2 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {ex : Option encode.verify.Expect}
    (h : encode.verify.x86_step prog out prims w o fi s c ex = ok (.Ok (), w', o', c')) :
    ∃ pc : Std.U32, o'.step_at.val = o.step_at.val ++ [(UScalar.cast .U32 fi, s.first, pc)] ∧
      Pushed prog fi s pc o.reds.val o'.reds.val := by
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
    x86_head_s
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
      exact ⟨hv', hpush hf0 hcost (by simpa using hne) (bind_label_reds hbl) hv1⟩
    · iterate 3 obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      vsplit
      obtain ⟨⟨r2, w2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err e => branch_err e
      | Ok n =>
      branch_ok n
      step_fin
      exact ⟨hv', Or.inl (by simp [bind_label_reds hbl])⟩
  | some ex =>
    x86_head_s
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
      refine ⟨by rw [record_sps_step_at hrs]; exact hv', ?_⟩
      rw [record_sps_reds hrs]
      exact hpush hf0 hcost (by simpa using hne) (bind_label_reds hbl) hv1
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
      exact ⟨by rw [record_sps_step_at hrs]; exact hv',
        Or.inl (by rw [record_sps_reds hrs]; simp [bind_label_reds hbl])⟩

/-- A site of step `j` of function `fi` whose placement is in `sa`. -/
def SiteAt (prog : mach.PhysMachProgram) (fi : Std.Usize) (steps : Slice encode.verify.Step)
    (sa : List (Std.U32 × Std.U32 × Std.U32)) (j : Nat) (r : Std.U32 × Std.U32) : Prop :=
  ∃ (st : encode.verify.Step) (f : mach.PhysMachFunction), steps.val[j]? = some st ∧
    prog.functions.val[fi.val]? = some f ∧
    encode.verify.reds_cost f st mach.X86_REGS.reds = ok r.2 ∧ r.2 ≠ 0#u32 ∧
    (UScalar.cast .U32 fi, st.first, r.1) ∈ sa

theorem SiteAt.mono {prog fi steps sa sa' j r} (h : SiteAt prog fi steps sa j r)
    (hs : sa <+: sa') : SiteAt prog fi steps sa' j r := by
  obtain ⟨st, f, h1, h2, h3, h4, h5⟩ := h
  exact ⟨st, f, h1, h2, h3, h4, hs.subset h5⟩

/-- **The walk's loop** keeps every placement and every site's placement. -/
theorem walk_loop_reds2 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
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
      o.step_at.val <+: o'.step_at.val ∧ ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
        ∃ j, SiteAt prog fi steps o'.step_at.val j r := by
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
    exact ⟨List.prefix_refl _, fun r hr => Or.inl hr⟩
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
      obtain ⟨hpre, hrest⟩ := ih k1 w1 o2 c1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_function_loop; exact h)
      cases u
      obtain ⟨pc, hsa, hpush⟩ := x86_step_reds2 hr
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
      have hpre0 : o.step_at.val <+: o2.step_at.val := by rw [hsa]; exact List.prefix_append _ _
      refine ⟨hpre0.trans hpre, fun r hrm => ?_⟩
      rcases hrest r hrm with h2 | h2
      · rcases hpush with he | ⟨f, cst, hf, hcost, hne, he⟩
        · rw [he] at h2; exact Or.inl h2
        · rw [he] at h2
          rcases List.mem_append.mp h2 with h3 | h3
          · exact Or.inl h3
          · right
            rw [List.mem_singleton] at h3
            subst h3
            refine ⟨k.val, _, f, List.getElem?_eq_getElem hi1, hf, hcost, hne, hpre.subset ?_⟩
            rw [hsa]; simp
      · exact Or.inr h2

/-- **`walk_function`** keeps every placement and every site's placement. -/
theorem walk_function_reds2 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hw : encode.verify.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o')) :
    o.step_at.val <+: o'.step_at.val ∧ ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
      ∃ j, SiteAt prog fi steps o'.step_at.val j r := by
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
  exact walk_loop_reds2 prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl hwl

/-- **`walk_one` on x86-64** keeps every placement and every site's placement. -/
theorem walk_one_reds2 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp false pf =
      ok (.Ok (), w', o', sp')) :
    ∃ v, steps.val[fi.val]? = some v ∧ o.step_at.val <+: o'.step_at.val ∧
      ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
        ∃ j, SiteAt prog fi (alloc.vec.Vec.deref v) o'.step_at.val j r := by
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
    obtain ⟨hp, hs⟩ := walk_function_reds2 hf hr
    exact ⟨_, List.getElem?_eq_getElem hi, hp, fun r hm => hs r hm⟩

/-- A site of the chunk with its placement in `sa`. -/
def GoodSite2 (prog : mach.PhysMachProgram) (steps : Slice (alloc.vec.Vec encode.verify.Step))
    (sa : List (Std.U32 × Std.U32 × Std.U32)) (r : Std.U32 × Std.U32) : Prop :=
  ∃ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat),
    steps.val[fi.val]? = some v ∧ SiteAt prog fi (alloc.vec.Vec.deref v) sa j r

/-- **The chunk loop** (x86-64) keeps every placement and every site's placement. -/
theorem chunk_loop_reds2 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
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
      o.step_at.val <+: o'.step_at.val ∧ ∀ r ∈ o'.reds.val, r ∈ o.reds.val ∨
        GoodSite2 prog (alloc.vec.Vec.deref steps) o'.step_at.val r := by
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
    exact ⟨List.prefix_refl _, fun r hr => Or.inl hr⟩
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
      obtain ⟨hpre, hrest⟩ := ih k1 _ o1 w1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_chunk_loop0; exact h)
      cases u
      have hk : k.val < prog.functions.val.length := by
        have : k.val < hi.val := hlt; omega
      obtain ⟨v, hv, hp1, hnew⟩ := walk_one_reds2 (List.getElem?_eq_getElem hk) hr
      refine ⟨hp1.trans hpre, fun r hrm => ?_⟩
      rcases hrest r hrm with h1 | h1
      · rcases hnew r h1 with h2 | ⟨j, hsite⟩
        · exact Or.inl h2
        · exact Or.inr ⟨k, v, j, hv, hsite.mono hpre⟩
      · exact Or.inr h1

set_option maxHeartbeats 1000000 in
/-- **An accepted `walk_chunk`** (x86-64): every site has its placement in the chunk's. -/
theorem walk_chunk_reds2 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∀ r ∈ val.o.reds.val, GoodSite2 prog (alloc.vec.Vec.deref wit.steps) val.o.step_at.val r := by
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
  have hnew := chunk_loop_reds2 prog out pre n wit.steps wit.prims lbs sbs (by rw [hn]; simp)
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
  rcases hnew.2 r hr with h1 | h1
  · simp [alloc.vec.Vec.new] at h1
  · exact h1

open BeamcProofs.Sim.VerifyLocalX86 (NarrowKind NotRuleOp prepare_kind_op prep_step NarrowWit) in
open BeamcProofs.EncodeVerify.Certified (CertifiedStep verify_certified_narrowKinds) in
open BeamcProofs.Sim.VerifyCursorX86 (walk_chunk_cursor addrs_of_good RunX86) in
set_option maxHeartbeats 2000000 in
/-- **E7 ⇒ with the place (x86-64, certified build)**: a site is the validated address of a
one-op `STEP_OP` step `j` (op `j`) of function `i` over the debit `AluRI Sub r14 imm; Jcc Le`,
with cost `imm`, and the step takes bytes. -/
theorem site_step {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok (reds, addrs, rets)))
    {p c : Nat} (hc : siteCost reds p = some c) :
    ∃ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) (imm : Std.I32) (l : Std.U32),
      prog.functions.val[i]? = some f ∧ w.steps.val[i]? = some v ∧ v.val[j]? = some st ∧
      st.first.val = j ∧ EncodeVerify.stepAddr addrs i j = p ∧
      st.kind = encode.verify.STEP_OP ∧ st.count = 1#u32 ∧
      f.ops.val[j]? = some (.AluRI .Sub 14#u8 imm) ∧ f.ops.val[j + 1]? = some (.Jcc .Le l) ∧
      0 < imm.val ∧ c = imm.val.toNat ∧ p < EncodeVerify.stepAddr addrs i (j + 1) := by
  obtain ⟨hcs, hl⟩ := verify_certified_narrowKinds prog out w _ h
  have hw : NarrowWit prog w := EncInX86.narrowWit_of_certified h
  obtain ⟨r, hr, hrp, hrc⟩ := siteCost_mem hc
  have hl' := hl
  unfold encode.verify.verify_encoded_layout at hl'
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out w _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) hl'
  -- the site is the chunk's, with its placement
  have hgood := walk_chunk_reds2 ht rfl hwc
  obtain ⟨sr, hsr, hsort⟩ := finish_sort (· ∈ val.o.reds.val)
    (by intro c' hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact he) hfin
  have hred : t.2.2.1 = reds := by
    simp only [Prod.mk.injEq] at hp; exact hp.1.symm
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [hred] at hsort
  obtain ⟨fi, v, j, hv, st, f, hst, hf, hcost, hne, hmem⟩ := hgood r (hsr r (sort_sites_mem hsort r hr))
  have hv' : w.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv
  have hst' : v.val[j]? = some st := by simpa [alloc.vec.Vec.deref] using hst
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  -- the placements' addresses
  obtain ⟨Ws, Cs, lbs, sbs, -, hruns, -, -, -, -, hgc, -⟩ := walk_chunk_cursor ht rfl hw.out_none hwc
  have hsa := addrs_of_good hch hfin haddr hgc
  obtain ⟨fi', v', j', st', -, hv2, hst2, heq⟩ := hgc _ hmem
  have hv2' : w.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv2
  have hst2' : v'.val[j']? = some st' := by simpa [alloc.vec.Vec.deref] using hst2
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hcast, hfirst, hpc⟩ := heq
  -- the placement is step `(fi, j)`'s own (keys name one step)
  obtain ⟨sa, -, hsbf⟩ := VerifyStepAddr.finish_sbf
    (VerifyCursorX86.GoodCurX86 prog out w.prims (alloc.vec.Vec.deref all)
      (alloc.vec.Vec.deref w.steps) Cs 0)
    (by intro c' hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgc e he) hfin
  rw [haddr] at hsbf
  obtain ⟨hinc, -⟩ := VerifyStepAddr.sbf_spec hsbf
  have hkey : VerifyStepAddr.keyNat (fi'.val % 2^32) st'.first.val =
      VerifyStepAddr.keyNat (fi.val % 2^32) st.first.val := by
    have e1 := VerifyStepAddr.keyOf_cast fi st.first r.1
    have e2 := VerifyStepAddr.keyOf_cast fi' st'.first (Cs fi'.val j').cur
    rw [← e1, ← e2]
    simp only [VerifyStepAddr.keyOf, hcast, hfirst]
  obtain ⟨hii, hjj⟩ := VerifyStepAddr.key_unique (L := w.steps.val)
    (by simpa [alloc.vec.Vec.deref] using hinc) hv2' hst2' hv' hst' hkey
  have hfi : fi' = fi := UScalar.eq_of_val_eq hii
  subst hfi hjj
  have ev : v' = v := Option.some.inj (hv2'.symm.trans hv')
  subst ev
  have es : st' = st := Option.some.inj (hst2'.symm.trans hst')
  subst es
  -- the run of function `fi`
  have hrun := (hruns fi' (by simpa [alloc.vec.Vec.len] using hfl)).1
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v'.val[j]? = some st → st.count.val = 1 := by
    intro j st hs; rw [hw.count_one _ v' j st hv' hs]; rfl
  obtain ⟨-, hfst, hlenv⟩ := hrun.first_eq hv hcnt
  have hj : st'.first.val = j' := hfst j' st' hst'
  have hvl := hlenv f hf
  -- the op: a debit `AluRI Sub r14 imm; Jcc Le`
  unfold encode.verify.reds_cost at hcost
  simp only [lift, bind_ok] at hcost
  obtain ⟨imm, l, hop, hop1, himm, hcv⟩ := reds_site_cost_ne hcost hne
  have hreds : mach.X86_REGS.reds = 14#u8 := by simp only [mach.X86_REGS]
  rw [hreds] at hop
  have hop' : f.ops.val[st'.first.val]? = some (.AluRI .Sub 14#u8 imm) := by
    simpa [alloc.vec.Vec.deref] using hop
  have hop1' : f.ops.val[j' + 1]? = some (.Jcc .Le l) := by
    rw [← hj]; simpa [alloc.vec.Vec.deref] using hop1
  -- the step: certified, one op, `STEP_OP`
  have hcert : CertifiedStep st' := hcs v' (List.mem_of_getElem? hv') st' (List.mem_of_getElem? hst')
  have hnk : NarrowKind st' := by
    unfold NarrowKind
    rcases hcert.1 with e | e | e | e <;> rw [e]
    · left; simp [encode.verify.STEP_OP]
    · right; left; simp [encode.verify.STEP_PRIM]
    · right; right; left; simp [encode.verify.STEP_RT]
    · right; right; right; simp [encode.verify.STEP_GROW_CALL]
  obtain ⟨pf, hpf, hprep⟩ := hall fi' (Nat.zero_le _) hfl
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
  have hbs0 : 0 < bs.length := by
    rcases bs with _ | ⟨b, bs⟩
    · have := hdeb imm rfl; simp [decodeX86] at this
    · simp
  -- the step's bytes at its address, and the next step's address
  have hjl : j' < v'.val.length := (List.getElem?_eq_some_iff.mp hst').1
  obtain ⟨f2, pf2, st2, e2, op2, hf2, hpf2, hst2, he2, -, -, -, len, hnext, hcb, -⟩ :=
    hrun.step hv hjl
  rw [hf, Option.some.injEq] at hf2
  subst hf2
  have hpfe : pf2 = pf := by
    have : (alloc.vec.Vec.deref all).val[fi'.val]? = some pf := by
      simpa [alloc.vec.Vec.deref] using hpf
    rw [hpf2] at this; exact Option.some.inj this
  subst hpfe
  rw [hst', Option.some.injEq] at hst2
  subst hst2
  rw [ho, Option.some.injEq] at he2
  obtain ⟨w0, w1, hcb'⟩ := hcb ex he2.symm
  obtain ⟨hlen, -, -⟩ := VerifyLocalX86.check_bytes_plain_len hfields hsps hcb'
  have hj1 : j' + 1 < v'.val.length := by
    have := (List.getElem?_eq_some_iff.mp hop1').1; omega
  have hst3 : v'.val[j' + 1]? = some v'.val[j' + 1] := List.getElem?_eq_getElem hj1
  have ha0 := hsa fi' v' j' st' hv' hst'
  have ha1 := hsa fi' v' (j' + 1) _ hv' hst3
  refine ⟨fi'.val, f, v', j', st', imm, l, hf, hv', hst', hj, ?_, hk, hcert.2.1, by rw [← hj]; exact hop',
    hop1', himm, ?_, ?_⟩
  · rw [ha0, ← hpc, hrp]
  · rw [← hrc, hcv]; exact hcast_val_pos himm
  · rw [ha1, hnext, ← hpc, hrp, hlen, hbs]; omega

end BeamcProofs.Sim.VerifyRedsSites
