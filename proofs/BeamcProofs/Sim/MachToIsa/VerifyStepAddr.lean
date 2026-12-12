/-
`verify_encoded_layout` binds each kind-0 step to its own address (workflow E, ENCODE-WITNESS-BIND):
when the extracted validator accepts and returns `step_addrs`, every kind-0 effect step `j` of
function `i` has, at `stepAddr step_addrs i j`, bytes (x86-64) or words (AArch64) implementing its
op.

The chain:
* every placement the walk records in `step_at` is *good*: it is `(fi, first, pc)` of some witness
  step `k` of function `fi` that the walk placed at `pc` and, with an expectation, compared there
  (`walk_*_new`, `chunk_loop_new`, `walk_chunk_good`);
* `finish_walk_sites` hands the walk's `step_at` to `steps_by_function` unchanged (one chunk);
* `steps_by_function` sets `step_addrs[i][j]` to the address of a placement whose key equals step
  `(i, j)`'s key, and the keys of the steps are strictly increasing, so that placement was
  recorded by step `(i, j)` itself.
-/
import BeamcProofs.Sim.MachToIsa.VerifyA64Kind0

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyStepAddr

open beamc_core BeamcProofs BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err vpush_ok target_ne_self)

/-! ## x86-64: every placement the walk records is a step's own -/

/-- Step `k` of function `fi` placed at `pc`: with an expectation, the walk compared it there. -/
def PlacedX86 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (pre : Slice (Option encode.verify.Expect)) (k : Nat) (pc : Std.U32) : Prop :=
  ∀ ex, pre.val[k]? = some (some ex) → ∃ w0 n w1,
    encode.verify.check_bytes prog out prims w0 fi pc ex = ok (.Ok n, w1)

/-- **The walk's loop** records only placements of its own steps (from `k` on). -/
theorem walk_loop_new (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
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
      ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
        ∃ j st pc, k.val ≤ j ∧ steps.val[j]? = some st ∧
          e = (UScalar.cast .U32 fi, st.first, pc) ∧ PlacedX86 prog out prims fi pre j pc := by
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
    intro e he
    exact Or.inl he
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
      obtain ⟨pc, hpc, hcb⟩ := VerifyX86.x86_step_ok_out hr
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
      obtain ⟨hi2, rfl⟩ := sidx_ok _ _ _ he0
      intro e he
      rcases hrest e he with he2 | ⟨j, st, pc', hj, hst, rfl, hpl⟩
      · rw [hpc] at he2
        rcases List.mem_append.mp he2 with h1 | h1
        · exact Or.inl h1
        · right
          rw [List.mem_singleton] at h1
          refine ⟨k.val, _, pc, le_refl _, List.getElem?_eq_getElem hi1, h1, ?_⟩
          intro ex hex
          rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hex
          exact hcb ex hex
      · right
        exact ⟨j, st, pc', by simp at vk1; omega, hst, rfl, hpl⟩

/-- **`walk_function`** records only placements of its own steps. -/
theorem walk_function_new {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hw : encode.verify.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o')) :
    ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
      ∃ j st pc, steps.val[j]? = some st ∧
        e = (UScalar.cast .U32 fi, st.first, pc) ∧ PlacedX86 prog out prims fi pre j pc := by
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
  intro e he
  rcases walk_loop_new prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl hwl e he with
    h1 | ⟨j, st, pc, _, hst, rfl, hpl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨j, st, pc, hst, rfl, hpl⟩

/-- `walk_one`'s safepoint copy-out leaves the `WalkOut` alone. -/
theorem walk_one_loop1_out (sp_base nsp : Std.Usize) :
    ∀ n (o : encode.verify.WalkOut) (sp : Slice Std.U32) (k : Std.Usize)
      {o' : encode.verify.WalkOut} {sp' : Slice Std.U32}, nsp.val - k.val = n →
      encode.verify.walk_one_loop1 o sp_base sp nsp k = ok (o', sp') → o' = o := by
  intro n
  induction n with
  | zero =>
    intro o sp k o' sp' hn h
    have hge : ¬ (k < nsp) := by
      intro hc; have : k.val < nsp.val := hc; omega
    unfold encode.verify.walk_one_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_one_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    exact h.1.symm
  | succ n ih =>
    intro o sp k o' sp' hn h
    have hlt : k < nsp := by
      show k.val < nsp.val; omega
    unfold encode.verify.walk_one_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_one_loop1.body, hlt, ite_true] at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨sp2, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    exact ih o sp2 k1 (by simp at vk1; omega) (by unfold encode.verify.walk_one_loop1; exact h)

/-- **`walk_one` on x86-64** records only placements of function `fi`'s witness steps. -/
theorem walk_one_new {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp false pf =
      ok (.Ok (), w', o', sp')) :
    ∃ v, steps.val[fi.val]? = some v ∧ ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
      ∃ j st pc, v.val[j]? = some st ∧ e = (UScalar.cast .U32 fi, st.first, pc) ∧
        PlacedX86 prog out prims fi (alloc.vec.Vec.deref pf.x86) j pc := by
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
    have ho2 := walk_one_loop1_out _ _ _ o1 _ 0#usize rfl hl
    subst ho2
    obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hv
    refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
    intro e he
    rcases walk_function_new hf hr e he with h1 | ⟨j, st, pc, hst, he', hpl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j, st, pc, by simpa [alloc.vec.Vec.deref] using hst, he', hpl⟩

/-- A placement of step `j` of function `fi`, walked with prepared function `pf`. -/
def GoodX86 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (pre : Slice encode.verify.PreparedFunc)
    (steps : Slice (alloc.vec.Vec encode.verify.Step)) (e : Std.U32 × Std.U32 × Std.U32) : Prop :=
  ∃ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (v : alloc.vec.Vec encode.verify.Step)
    (j : Nat) (st : encode.verify.Step) (pc : Std.U32), pre.val[fi.val]? = some pf ∧ steps.val[fi.val]? = some v ∧
    v.val[j]? = some st ∧ e = (UScalar.cast .U32 fi, st.first, pc) ∧
    PlacedX86 prog out prims fi (alloc.vec.Vec.deref pf.x86) j pc

/-- **The chunk loop** (x86-64) records only good placements. -/
theorem chunk_loop_new (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (prims : encode.prim_table.PrimTable)
    (lbs sbs : alloc.vec.Vec Std.Usize) (hhi : hi.val ≤ prog.functions.val.length) :
    ∀ n (k : Std.Usize) (sp : alloc.vec.Vec Std.U32) (o : encode.verify.WalkOut)
      (w : encode.verify.Walk) (s : Str) (s1 : String)
      {sp' : alloc.vec.Vec Std.U32} {o' : encode.verify.WalkOut} {w' : encode.verify.Walk}
      {s' : Str} {s1' : String},
      hi.val - k.val = n →
      encode.verify.walk_chunk_loop1 prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims false
        lbs sbs k sp o w true s s1 = ok (sp', o', w', true, s', s1') →
      ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
        GoodX86 prog out prims pre (alloc.vec.Vec.deref steps) e := by
  intro n
  induction n with
  | zero =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hge : ¬ (k < hi) := by
      intro hc; have : k.val < hi.val := hc; omega
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    intro e he
    exact Or.inl he
  | succ n ih =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hlt : k < hi := by
      show k.val < hi.val; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hlt, ite_true] at hb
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
        (by unfold encode.verify.walk_chunk_loop1; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, true, s, s1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have hrest := ih k1 _ o1 w1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_chunk_loop1; exact h)
      cases u
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hpf0
      have hk : k.val < prog.functions.val.length := by
        have : k.val < hi.val := hlt; omega
      obtain ⟨v, hv, hnew⟩ := walk_one_new (List.getElem?_eq_getElem hk) hr
      intro e he
      rcases hrest e he with h1 | h1
      · rcases hnew e h1 with h2 | ⟨j, st, pc, hst, rfl, hpl⟩
        · exact Or.inl h2
        · exact Or.inr ⟨k, _, v, j, st, pc, List.getElem?_eq_getElem hi1, hv, hst, rfl, hpl⟩
      · exact Or.inr h1

set_option maxHeartbeats 1000000 in
/-- **An accepted `walk_chunk`** (x86-64, all functions) records only good placements. -/
theorem walk_chunk_good {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∀ e ∈ val.o.step_at.val, GoodX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) e := by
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
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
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
  have hnew := chunk_loop_new prog out pre n wit.steps wit.prims lbs sbs (by rw [hn]; simp)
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
  intro e he
  rcases hnew e he with h1 | h1
  · simp [alloc.vec.Vec.new] at h1
  · exact h1

/-! ## `steps_by_function`: keys -/

theorem spec_iff_ok {α} (m : Result α) (p : α → Prop) : WP.spec m p ↔ ∃ v, m = ok v ∧ p v := by
  constructor
  · intro h
    cases m with
    | ret v => exact ⟨v, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨v, rfl, hv⟩; simpa using hv

/-- The key of `(function, first op)`, as `steps_by_function` compares them. -/
def keyNat (a b : Nat) : Nat := a * 2^32 + b

/-- The key of a recorded placement. -/
def keyOf (e : Std.U32 × Std.U32 × Std.U32) : Nat := keyNat e.1.val e.2.1.val

theorem or_key (a b : Nat) (hb : b < 2^32) : a * 2^32 ||| b = a * 2^32 + b := by
  rw [← Nat.shiftLeft_eq]
  exact (Nat.shiftLeft_add_eq_or_of_lt hb a).symm

theorem shl32 (x : Std.U64) :
    ∃ z, (x <<< 32#i32 : Result Std.U64) = ok z ∧ z.val = x.val * 2^32 % 2^64 := by
  obtain ⟨z, hz, hzv, -⟩ := (spec_iff_ok _ _).1
    (U64.ShiftLeft_IScalar_spec x 32#i32 (by scalar_tac) (by scalar_tac))
  refine ⟨z, hz, ?_⟩
  rw [hzv]
  have h32 : (32#i32 : Std.I32).toNat = 32 := by decide
  simp [h32, Nat.shiftLeft_eq, U64.size, U64.numBits]

/-- The key `steps_by_function` computes for a placement `(a, b, _)`. -/
theorem entry_key {a b : Std.U32} {z k : Std.U64}
    (hz : (core.convert.num.FromU64U32.from a <<< 32#i32 : Result Std.U64) = ok z)
    (hk : k = z ||| core.convert.num.FromU64U32.from b) : k.val = keyNat a.val b.val := by
  obtain ⟨z', hz', hzv⟩ := shl32 (core.convert.num.FromU64U32.from a)
  rw [hz] at hz'
  cases Result.ok_injective hz'
  subst hk
  rw [UScalar.val_or, hzv, core.convert.num.FromU64U32.from_val_eq,
    core.convert.num.FromU64U32.from_val_eq]
  have ha' : a.val < 2^32 := by have := a.hmax; simpa using this
  have hb' : b.val < 2^32 := by have := b.hmax; simpa using this
  rw [Nat.mod_eq_of_lt (by omega), or_key _ _ hb']
  rfl

/-- The key `step_keys` computes for step `st` of function `fi` (`fi` wraps at `2^32`, as the
placement's `fi as u32` does). -/
theorem step_key {fi : Std.Usize} {first : Std.U32} {z k : Std.U64}
    (hz : (UScalar.cast .U64 fi <<< 32#i32 : Result Std.U64) = ok z)
    (hk : k = z ||| core.convert.num.FromU64U32.from first) :
    k.val = keyNat (fi.val % 2^32) first.val := by
  obtain ⟨z', hz', hzv⟩ := shl32 (UScalar.cast .U64 fi)
  rw [hz] at hz'
  cases Result.ok_injective hz'
  subst hk
  have hb' : first.val < 2^32 := by have := first.hmax; simpa using this
  have hf : fi.val < 2^64 := lt_of_lt_of_le fi.hmax (Nat.pow_le_pow_right (by norm_num)
    (by cases System.Platform.numBits_eq <;> simp [*]))
  rw [UScalar.val_or, hzv, core.convert.num.FromU64U32.from_val_eq, UScalar.cast_val_eq]
  simp only [UScalarTy.U64_numBits_eq]
  rw [Nat.mod_eq_of_lt hf]
  have : fi.val * 2^32 % 2^64 = fi.val % 2^32 * 2^32 := by
    rw [show (2:Nat)^64 = 2^32 * 2^32 by norm_num]
    exact Nat.mul_mod_mul_right _ _ _
  rw [this, or_key _ _ hb']
  rfl

/-- A placement recorded for function `fi`'s step with first op `first` has that step's key. -/
theorem keyOf_cast (fi : Std.Usize) (first pc : Std.U32) :
    keyOf (UScalar.cast .U32 fi, first, pc) = keyNat (fi.val % 2^32) first.val := by
  simp [keyOf, UScalar.cast_val_eq]

/-! ## `steps_by_function`: the loops -/

/-- The keys of all steps, function then step order, functions numbered from `f0`. -/
def keysFrom (f0 : Nat) : List (alloc.vec.Vec encode.verify.Step) → List Nat
  | [] => []
  | v :: vs => v.val.map (fun st => keyNat (f0 % 2^32) st.first.val) ++ keysFrom (f0 + 1) vs

/-- Step `j` of function `i`'s position in function-then-step order. -/
def flatIdx : List (alloc.vec.Vec encode.verify.Step) → Nat → Nat → Nat
  | _, 0, j => j
  | [], _ + 1, j => j
  | v :: vs, i + 1, j => v.val.length + flatIdx vs i j

theorem keysFrom_at : ∀ (L : List (alloc.vec.Vec encode.verify.Step)) (f0 i j : Nat)
    (v : alloc.vec.Vec encode.verify.Step) (st : encode.verify.Step),
    L[i]? = some v → v.val[j]? = some st →
    (keysFrom f0 L)[flatIdx L i j]? = some (keyNat ((f0 + i) % 2^32) st.first.val) := by
  intro L
  induction L with
  | nil => intro f0 i j v st h; simp at h
  | cons w ws ih =>
    intro f0 i j v st hv hst
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      have hj := (List.getElem?_eq_some_iff.mp hst).1
      simp only [keysFrom, flatIdx, Nat.add_zero]
      rw [List.getElem?_append_left (by simpa using hj)]
      simp [hst]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hv
      simp only [keysFrom, flatIdx]
      rw [List.getElem?_append_right (by simp)]
      simp only [List.length_map, Nat.add_sub_cancel_left]
      rw [ih (f0 + 1) i j v st hv hst]
      congr 3
      omega

theorem flatIdx_inj : ∀ (L : List (alloc.vec.Vec encode.verify.Step)) (i j i' j' : Nat)
    (v v' : alloc.vec.Vec encode.verify.Step),
    L[i]? = some v → j < v.val.length → L[i']? = some v' → j' < v'.val.length →
    flatIdx L i j = flatIdx L i' j' → i = i' ∧ j = j' := by
  intro L
  induction L with
  | nil => intro i j i' j' v v' h; simp at h
  | cons w ws ih =>
    intro i j i' j' v v' hv hj hv' hj' he
    cases i with
    | zero =>
      cases i' with
      | zero => simp [flatIdx] at he; exact ⟨rfl, he⟩
      | succ i' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp only [flatIdx] at he; omega
    | succ i =>
      cases i' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv'
        subst hv'
        simp only [flatIdx] at he; omega
      | succ i' =>
        simp only [List.getElem?_cons_succ] at hv hv'
        simp only [flatIdx] at he
        obtain ⟨h1, h2⟩ := ih i j i' j' v v' hv hj hv' hj' (by omega)
        exact ⟨by omega, h2⟩

theorem sbf_loop0 («at» : Slice (Std.U32 × Std.U32 × Std.U32)) :
    ∀ n (keys : alloc.vec.Vec Std.U64) (i : Std.Usize) {keys' : alloc.vec.Vec Std.U64},
      «at».val.length - i.val = n →
      encode.verify.steps_by_function_loop0 «at» keys i = ok keys' →
      keys'.val.map (·.val) = keys.val.map (·.val) ++ («at».val.drop i.val).map keyOf := by
  intro n
  induction n with
  | zero =>
    intro keys i keys' hn h
    have hge : ¬ (i < Slice.len «at») := by
      intro hc; have : i.val < «at».val.length := hc; omega
    unfold encode.verify.steps_by_function_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.steps_by_function_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    simp [List.drop_eq_nil_of_le (by omega : «at».val.length ≤ i.val)]
  | succ n ih =>
    intro keys i keys' hn h
    have hlt : i < Slice.len «at» := by
      show i.val < «at».val.length; omega
    unfold encode.verify.steps_by_function_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.steps_by_function_loop0.body, hlt, ite_true, lift, bind_ok] at hb
    obtain ⟨⟨a, b, c⟩, he, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨z, hz, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨keys1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨i1, hi1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vi1 := uadd_val hi1
    cases Result.ok_injective hb
    dsimp only at h
    have hrest := ih keys1 i1 (by simp at vi1; omega) (by
      unfold encode.verify.steps_by_function_loop0; exact h)
    obtain ⟨hil, hev⟩ := sidx_ok _ _ _ he
    rw [hrest, vpush_ok hk1, List.drop_eq_getElem_cons hil, ← hev]
    have hkey := entry_key (b := b) hz rfl
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
    rw [hkey]
    simp only [keyOf] at *
    have : i1.val = i.val + 1 := by simp at vi1; omega
    rw [this]

theorem sk_inner (steps : Slice (alloc.vec.Vec encode.verify.Step)) (fi : Std.Usize)
    (hfi : fi.val < steps.val.length) :
    ∀ n (out : alloc.vec.Vec Std.U64) (k : Std.Usize) {out' : alloc.vec.Vec Std.U64},
      (steps.val[fi.val]).val.length - k.val = n →
      encode.verify.step_keys_loop0_loop0 steps out fi k = ok out' →
      out'.val.map (·.val) = out.val.map (·.val) ++
        ((steps.val[fi.val]).val.drop k.val).map (fun st => keyNat (fi.val % 2^32) st.first.val) := by
  intro n
  induction n with
  | zero =>
    intro out k out' hn h
    unfold encode.verify.step_keys_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.step_keys_loop0_loop0.body] at hb
    obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hv
    split at hb
    · rename_i hc; exfalso; have : k.val < (steps.val[fi.val]).val.length := hc; omega
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    simp [List.drop_eq_nil_of_le (by omega : (steps.val[fi.val]).val.length ≤ k.val)]
  | succ n ih =>
    intro out k out' hn h
    unfold encode.verify.step_keys_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.step_keys_loop0_loop0.body] at hb
    obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hv
    split at hb
    swap
    · rename_i hc; exfalso; exact hc (by show k.val < (steps.val[fi.val]).val.length; omega)
    have hkl0 : k.val < (steps.val[fi.val]).val.length := by omega
    simp only [lift, bind_ok] at hb
    obtain ⟨z, hz, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨st, hst, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨out1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    have hrest := ih out1 k1 (by simp at vk1; omega) (by
      unfold encode.verify.step_keys_loop0_loop0; exact h)
    obtain ⟨hkl, hstv⟩ := vidx_ok _ _ _ hst
    rw [hrest, vpush_ok ho1, List.drop_eq_getElem_cons hkl, ← hstv]
    have hkey := step_key (first := st.first) hz rfl
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append]
    rw [hkey]
    have : k1.val = k.val + 1 := by simp at vk1; omega
    rw [this]

theorem sk_outer (steps : Slice (alloc.vec.Vec encode.verify.Step)) :
    ∀ n (out : alloc.vec.Vec Std.U64) (fi : Std.Usize) {out' : alloc.vec.Vec Std.U64},
      steps.val.length - fi.val = n →
      encode.verify.step_keys_loop0 steps out fi = ok out' →
      out'.val.map (·.val) = out.val.map (·.val) ++ keysFrom fi.val (steps.val.drop fi.val) := by
  intro n
  induction n with
  | zero =>
    intro out fi out' hn h
    have hge : ¬ (fi < Slice.len steps) := by
      intro hc; have : fi.val < steps.val.length := hc; omega
    unfold encode.verify.step_keys_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.step_keys_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    simp [List.drop_eq_nil_of_le (by omega : steps.val.length ≤ fi.val), keysFrom]
  | succ n ih =>
    intro out fi out' hn h
    have hlt : fi < Slice.len steps := by
      show fi.val < steps.val.length; omega
    unfold encode.verify.step_keys_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.step_keys_loop0.body, hlt, ite_true] at hb
    obtain ⟨out1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨fi1, hf1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vf1 := uadd_val hf1
    cases Result.ok_injective hb
    dsimp only at h
    have hrest := ih out1 fi1 (by simp at vf1; omega) (by
      unfold encode.verify.step_keys_loop0; exact h)
    have hin := sk_inner steps fi (show fi.val < steps.val.length from hlt) _ out 0#usize rfl ho1
    rw [show ((0#usize : Std.Usize).val) = 0 from rfl, List.drop_zero] at hin
    rw [hrest, hin, List.drop_eq_getElem_cons (show fi.val < steps.val.length from hlt)]
    simp only [keysFrom, List.drop_zero, List.append_assoc]
    have : fi1.val = fi.val + 1 := by simp at vf1; omega
    rw [this]

theorem step_keys_val {steps : Slice (alloc.vec.Vec encode.verify.Step)} {ex : alloc.vec.Vec Std.U64}
    (h : encode.verify.step_keys steps = ok ex) : ex.val.map (·.val) = keysFrom 0 steps.val := by
  unfold encode.verify.step_keys at h
  have := sk_outer steps _ _ 0#usize rfl h
  simpa [alloc.vec.Vec.new] using this

theorem cast_usize_u32 (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have h1 := x.hmax
  have h2 : (2:Nat)^UScalarTy.U32.numBits ≤ 2^UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by norm_num) (by cases System.Platform.numBits_eq <;> simp [*])
  omega

/-- The validator's check that the step keys strictly increase. -/
theorem sbf_inc (expected : alloc.vec.Vec Std.U64) :
    ∀ n (inc : Bool) (k : Std.Usize), expected.val.length - k.val = n → 1 ≤ k.val →
      encode.verify.steps_by_function_loop1 expected inc k = ok true →
      inc = true ∧ ∀ q, k.val ≤ q → (hq : q < expected.val.length) →
        (expected.val[q - 1]'(by omega)).val < (expected.val[q]'hq).val := by
  intro n
  induction n with
  | zero =>
    intro inc k hn hk h
    have hge : ¬ (k < alloc.vec.Vec.len expected) := by
      intro hc; have : k.val < expected.val.length := hc; omega
    unfold encode.verify.steps_by_function_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.steps_by_function_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    exact ⟨Result.ok_injective h, fun q hq hq' => by omega⟩
  | succ n ih =>
    intro inc k hn hk h
    have hlt : k < alloc.vec.Vec.len expected := by
      show k.val < expected.val.length; omega
    unfold encode.verify.steps_by_function_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.steps_by_function_loop1.body, hlt, ite_true] at hb
    obtain ⟨km, hkm, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨a, ha, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨b, hbv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    have vkm : km.val = k.val - 1 := by
      have e := UScalar.sub_equiv k 1#usize
      rw [hkm] at e
      simp at e; omega
    cases Result.ok_injective hb
    dsimp only at h
    obtain ⟨hinc, hrest⟩ := ih _ k1 (by simp at vk1; omega) (by simp at vk1; omega) (by
      unfold encode.verify.steps_by_function_loop1; exact h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hinc
    obtain ⟨hi, hab⟩ := hinc
    refine ⟨hi, fun q hq hq' => ?_⟩
    rcases Nat.lt_or_ge k.val q with hkq | hkq
    · exact hrest q (by simp at vk1; omega) hq'
    · have : q = k.val := by omega
      subst this
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ ha
      obtain ⟨_, rfl⟩ := vidx_ok _ _ _ hbv
      simp only [vkm] at hab
      exact hab

/-- Strictly increasing between neighbours: strictly increasing. -/
theorem strict_of_adj {l : List Std.U64}
    (h : ∀ q (hq : q < l.length), 1 ≤ q → (l[q - 1]'(by omega)).val < (l[q]'hq).val) :
    ∀ (p q a b : Nat), p < q → (l.map (·.val))[p]? = some a → (l.map (·.val))[q]? = some b → a < b := by
  intro p q
  induction q with
  | zero => intro a b hpq; omega
  | succ q ih =>
    intro a b hpq ha hb
    have hq : q + 1 < l.length := by
      have := (List.getElem?_eq_some_iff.mp hb).1; simpa using this
    have hb' : b = (l[q + 1]).val := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hq] at hb; simpa using hb.symm
    have hstep := h (q + 1) hq (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    rcases Nat.lt_or_ge p q with hpq' | hpq'
    · have hq' : q < l.length := by omega
      have := ih a (l[q]).val hpq' ha (by rw [List.getElem?_map, List.getElem?_eq_getElem hq']; rfl)
      omega
    · have : p = q := by omega
      subst this
      have ha' : a = (l[p]).val := by
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)] at ha; simpa using ha.symm
      omega

theorem sbf_loop2 («at» : Slice (Std.U32 × Std.U32 × Std.U32)) (keys : alloc.vec.Vec Std.U64)
    (order : alloc.vec.Vec Std.U32) (expected : alloc.vec.Vec Std.U64) :
    ∀ n (ok1 : Bool) (flat : alloc.vec.Vec Std.U32) (j : Std.Usize) {ok' : Bool}
      {flat' : alloc.vec.Vec Std.U32},
      order.val.length - j.val = n →
      encode.verify.steps_by_function_loop2 «at» keys order expected ok1 flat j = ok (ok', flat') →
      (∀ p, p < flat.val.length → flat'.val[p]? = flat.val[p]?) ∧
      (ok' = true → ok1 = true ∧ ∀ jj, j.val ≤ jj → jj < order.val.length →
        ∃ e oi, order.val[jj]? = some oi ∧ «at».val[oi.val]? = some e ∧
          keys.val[oi.val]? = expected.val[jj]? ∧
          flat'.val[flat.val.length + (jj - j.val)]? = some e.2.2) := by
  intro n
  induction n with
  | zero =>
    intro ok1 flat j ok' flat' hn h
    have hge : ¬ (j < alloc.vec.Vec.len order) := by
      intro hc; have : j.val < order.val.length := hc; omega
    unfold encode.verify.steps_by_function_loop2 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.steps_by_function_loop2.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun p _ => rfl, fun hok => ⟨hok, fun jj hj hj' => by omega⟩⟩
  | succ n ih =>
    intro ok1 flat j ok' flat' hn h
    have hlt : j < alloc.vec.Vec.len order := by
      show j.val < order.val.length; omega
    unfold encode.verify.steps_by_function_loop2 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.steps_by_function_loop2.body, hlt, ite_true, lift, bind_ok] at hb
    obtain ⟨oi, hoi, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨e, he, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨kk, hkk, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ek, hek, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    try dsimp only at hb
    obtain ⟨flat1, hf1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨j1, hj1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vj1 := uadd_val hj1
    cases Result.ok_injective hb
    dsimp only at h
    obtain ⟨hpre, hrest⟩ := ih ok2 flat1 j1 (by simp at vj1; omega) (by
      unfold encode.verify.steps_by_function_loop2; exact h)
    have vf1 := vpush_ok hf1
    have hj1v : j1.val = j.val + 1 := by simp at vj1; omega
    obtain ⟨hjo, rfl⟩ := vidx_ok _ _ _ hoi
    obtain ⟨hia, rfl⟩ := sidx_ok _ _ _ he
    obtain ⟨hik, rfl⟩ := vidx_ok _ _ _ hkk
    obtain ⟨hje, rfl⟩ := vidx_ok _ _ _ hek
    refine ⟨fun p hp => by rw [hpre p (by rw [vf1]; simp; omega), vf1,
      List.getElem?_append_left hp], fun hok => ?_⟩
    obtain ⟨hok2t, hall⟩ := hrest hok
    subst hok2t
    split at hok2
    · cases Result.ok_injective hok2
    rename_i hne
    have hok1 : ok1 = true := Result.ok_injective hok2
    refine ⟨hok1, fun jj hj hj' => ?_⟩
    rcases Nat.lt_or_ge j.val jj with hjj | hjj
    · obtain ⟨e', oi', h1, h2, h3, h4⟩ := hall jj (by omega) hj'
      refine ⟨e', oi', h1, h2, h3, ?_⟩
      rw [← h4, vf1]
      congr 1
      simp; omega
    · have : jj = j.val := by omega
      subst this
      have hkeq : keys.val[(UScalar.cast .Usize order.val[j.val]).val] = expected.val[j.val] :=
        UScalar.eq_of_val_eq (by simpa using hne)
      have hcv := cast_usize_u32 order.val[j.val]
      refine ⟨«at».val[(UScalar.cast .Usize order.val[j.val]).val], order.val[j.val],
        List.getElem?_eq_getElem hjo, ?_, ?_, ?_⟩
      · rw [← hcv, List.getElem?_eq_getElem hia]
      · rw [← hcv, List.getElem?_eq_getElem hik, List.getElem?_eq_getElem hje, hkeq]
      · have := hpre flat.val.length (by rw [vf1]; simp)
        rw [Nat.sub_self, Nat.add_zero, this, vf1]
        simp

theorem sr_inner (flat : Slice Std.U32) (steps : Slice (alloc.vec.Vec encode.verify.Step))
    (fi : Std.Usize) (hfi : fi.val < steps.val.length) :
    ∀ n (j : Std.Usize) (row : alloc.vec.Vec Std.U32) (k : Std.Usize) {j' : Std.Usize}
      {row' : alloc.vec.Vec Std.U32},
      (steps.val[fi.val]).val.length - k.val = n → k.val ≤ (steps.val[fi.val]).val.length →
      encode.verify.split_rows_loop0_loop0 flat steps j fi row k = ok (j', row') →
      j'.val = j.val + ((steps.val[fi.val]).val.length - k.val) ∧
      (∀ p, p < row.val.length → row'.val[p]? = row.val[p]?) ∧
      ∀ q, q < (steps.val[fi.val]).val.length - k.val →
        row'.val[row.val.length + q]? = flat.val[j.val + q]? := by
  intro n
  induction n with
  | zero =>
    intro j row k j' row' hn hk h
    unfold encode.verify.split_rows_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0_loop0.body] at hb
    obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hv
    split at hb
    · rename_i hc; exfalso; have : k.val < (steps.val[fi.val]).val.length := hc; omega
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by omega, fun p _ => rfl, fun q hq => by omega⟩
  | succ n ih =>
    intro j row k j' row' hn hk h
    unfold encode.verify.split_rows_loop0_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0_loop0.body] at hb
    obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, rfl⟩ := sidx_ok _ _ _ hv
    split at hb
    swap
    · rename_i hc; exfalso; exact hc (by show k.val < (steps.val[fi.val]).val.length; omega)
    obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨row1, hr1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨j1, hj1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vj1 := uadd_val hj1
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    have hj1v : j1.val = j.val + 1 := by simp at vj1; omega
    have hk1v : k1.val = k.val + 1 := by simp at vk1; omega
    obtain ⟨hje, hpre, hrest⟩ := ih j1 row1 k1 (by omega) (by omega) (by
      unfold encode.verify.split_rows_loop0_loop0; exact h)
    have vr1 := vpush_ok hr1
    obtain ⟨hxl, rfl⟩ := sidx_ok _ _ _ hx
    refine ⟨by omega, fun p hp => by rw [hpre p (by rw [vr1]; simp; omega), vr1,
      List.getElem?_append_left hp], fun q hq => ?_⟩
    cases q with
    | zero =>
      rw [Nat.add_zero, Nat.add_zero, hpre _ (by rw [vr1]; simp), vr1]
      simp [List.getElem?_eq_getElem hxl]
    | succ q =>
      have := hrest q (by omega)
      rw [vr1] at this
      simp only [List.length_append, List.length_singleton] at this
      rw [show row.val.length + (q + 1) = row.val.length + 1 + q by omega, this, hj1v]
      congr 1; omega

/-- `flatIdx` of the functions from `fi` on. -/
theorem flatIdx_drop_succ (L : List (alloc.vec.Vec encode.verify.Step)) (fi i q : Nat)
    (hfi : fi < L.length) (hi : fi < i) :
    flatIdx (L.drop fi) (i - fi) q = (L[fi]).val.length + flatIdx (L.drop (fi + 1)) (i - (fi + 1)) q := by
  rw [List.drop_eq_getElem_cons hfi]
  obtain ⟨d, hd⟩ : ∃ d, i - fi = d + 1 := ⟨i - fi - 1, by omega⟩
  rw [hd]
  simp only [flatIdx]
  congr 2
  omega

theorem sr_outer (flat : Slice Std.U32) (steps : Slice (alloc.vec.Vec encode.verify.Step)) :
    ∀ n (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j fi : Std.Usize)
      {out' : alloc.vec.Vec (alloc.vec.Vec Std.U32)},
      steps.val.length - fi.val = n → out.val.length = fi.val →
      encode.verify.split_rows_loop0 flat steps out j fi = ok out' →
      (∀ p, p < out.val.length → out'.val[p]? = out.val[p]?) ∧
      ∀ i q, fi.val ≤ i → (hi : i < steps.val.length) → q < (steps.val[i]).val.length →
        (out'.val[i]?.bind (fun r => r.val[q]?)) =
          flat.val[j.val + flatIdx (steps.val.drop fi.val) (i - fi.val) q]? := by
  intro n
  induction n with
  | zero =>
    intro out j fi out' hn hl h
    have hge : ¬ (fi < Slice.len steps) := by
      intro hc; have : fi.val < steps.val.length := hc; omega
    unfold encode.verify.split_rows_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    cases Result.ok_injective h
    exact ⟨fun p _ => rfl, fun i q hi hi' => by omega⟩
  | succ n ih =>
    intro out j fi out' hn hl h
    have hlt : fi < Slice.len steps := by
      show fi.val < steps.val.length; omega
    unfold encode.verify.split_rows_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.split_rows_loop0.body, hlt, ite_true] at hb
    obtain ⟨v, hv, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨j1, row1⟩, hin, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨out1, ho1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨fi1, hf1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vf1 := uadd_val hf1
    have hf1v : fi1.val = fi.val + 1 := by simp at vf1; omega
    cases Result.ok_injective hb
    dsimp only at h
    have vo1 := vpush_ok ho1
    obtain ⟨hpre, hrest⟩ := ih out1 j1 fi1 (by omega) (by rw [vo1]; simp; omega) (by
      unfold encode.verify.split_rows_loop0; exact h)
    have hltn : fi.val < steps.val.length := hlt
    obtain ⟨hje, hrpre, hrow⟩ := sr_inner flat steps fi hltn _ j
      (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len v)) 0#usize rfl (Nat.zero_le _) hin
    have hr0 : (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len v)).val.length = 0 := rfl
    have z0 : ((0#usize : Std.Usize).val) = 0 := rfl
    rw [hr0, z0] at hrow
    rw [z0] at hje
    refine ⟨fun p hp => by rw [hpre p (by rw [vo1]; simp; omega), vo1,
      List.getElem?_append_left hp], fun i q hi hi' hq => ?_⟩
    rcases Nat.lt_or_ge fi.val i with hfi | hfi
    · rw [hrest i q (by omega) hi' hq, flatIdx_drop_succ _ _ _ _ hltn hfi, hje, hf1v]
      simp only [Nat.sub_zero]
      congr 1; omega
    · have : i = fi.val := by omega
      subst this
      rw [hpre _ (by rw [vo1]; simp; omega), vo1, List.getElem?_append_right (by omega), hl,
        Nat.sub_self]
      rw [List.getElem?_cons_zero]
      change row1.val[q]? = _
      have := hrow q (by omega)
      rw [Nat.zero_add] at this
      rw [this]
      simp [flatIdx]

/-! ## `finish_walk_sites` hands the walk's placements to `steps_by_function` -/

theorem efs_ok {T : Type} {v w : alloc.vec.Vec T} {sl : Slice T}
    (h : alloc.vec.Vec.extend_from_slice (BuiltinClone T) v sl = ok w) :
    w.val = v.val ++ sl.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨l', hl, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l'', hl'', hv, -⟩ := (spec_iff_ok _ _).1
      (List.clone_spec (clone := (BuiltinClone T).clone) (l := sl.val) (fun _ _ => rfl))
    rw [hl''] at hl
    cases Result.ok_injective hl
    cases Result.ok_injective h
    rw [alloc.vec.Vec.from_val, hv]
  · simp at h

theorem merge_out_step_at {a b r : encode.verify.WalkOut}
    (h : encode.verify.merge_out a b = ok r) : r.step_at.val = a.step_at.val ++ b.step_at.val := by
  unfold encode.verify.merge_out at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  have := efs_ok h3
  simpa [alloc.vec.Vec.deref] using this

theorem vset_len {α} (v : alloc.vec.Vec α) (i : Std.Usize) (x : α) :
    (alloc.vec.Vec.set v i x).val.length = v.val.length := by
  rw [alloc.vec.Vec.set_val_eq, List.length_set]

theorem vidx_mut_ok {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] ∧ back = alloc.vec.Vec.set v i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hi, hx⟩ := vidx_ok v i y (by rw [alloc.vec.Vec.index_slice_index]; exact hy)
  exact ⟨hi, hx, rfl⟩

theorem mem_set_or {α} {l : List α} {i : Nat} {y x : α} (h : x ∈ l.set i y) : x ∈ l ∨ x = y :=
  List.mem_or_eq_of_mem_set h

/-- **The chunk loop of `finish_walk_sites`** gathers only placements the chunks recorded. -/
theorem finish_loop0_good (P : Std.U32 × Std.U32 × Std.U32 → Prop)
    (mout : encode.verify.WalkOut) (hm : ∀ e ∈ mout.step_at.val, P e)
    (sp_bases : alloc.vec.Vec Std.Usize) :
    ∀ n (sp_pcs : alloc.vec.Vec Std.U32) (seen : alloc.vec.Vec Bool)
      (master : Option encode.verify.Walk) (mout1 : encode.verify.WalkOut)
      (entries : encode.verify.Entries) (ok1 : Bool)
      (chunks : alloc.vec.Vec encode.verify.WalkChunk) (ci : Std.Usize) {r},
      chunks.val.length - ci.val = n →
      (∀ c ∈ chunks.val, ∀ e ∈ c.o.step_at.val, P e) → (∀ e ∈ mout1.step_at.val, P e) →
      encode.verify.finish_walk_sites_loop0 mout sp_bases sp_pcs seen master mout1 entries ok1
        chunks ci = ok r →
      ∀ e ∈ r.2.2.2.1.step_at.val, P e := by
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
      rw [merge_out_step_at hm2] at he
      rcases List.mem_append.mp he with he | he
      · exact hm1 e he
      · rw [hwc1v, hwcv] at he
        exact hc _ (List.getElem_mem _) e he

set_option hygiene false in
/-- Read `branch (Err e)` in `h` whose break arm is `from_residual` itself. -/
macro "branch_err'" e:term : tactic => `(tactic| (
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective
    (hcf : ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err $e)) = ok cf)
  try dsimp only at h
  rw [from_residual_err] at h
  exact absurd (Result.ok_injective h) (by simp)))

set_option hygiene false in
/-- Read one `?` on a `Result` whose break arm is `from_residual`: name the `Ok` value. -/
macro "chk" v:ident : tactic => `(tactic| (
  obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with $v:ident | e
  rotate_left
  · branch_err' e
  branch_ok $v))

set_option hygiene false in
/-- `chk` for a call returning `(Result, state)`. -/
macro "chk2" v:ident m:ident : tactic => `(tactic| (
  obtain ⟨⟨r, $m:ident⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with $v:ident | e
  rotate_left
  · branch_err' e
  branch_ok $v))

set_option maxHeartbeats 1000000 in
/-- **`finish_walk_sites`** accepts only after `steps_by_function` accepted the placements the
chunks recorded, and returns its `step_addrs`. -/
theorem finish_sbf (P : Std.U32 × Std.U32 × Std.U32 → Prop) {prog : mach.PhysMachProgram}
    {out : encode.CompiledProgram} {wit : encode.EncodeWitness}
    {chunks : alloc.vec.Vec encode.verify.WalkChunk} {t}
    (hc : ∀ c ∈ chunks.val, ∀ e ∈ c.o.step_at.val, P e)
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t)) :
    ∃ sa : Slice (Std.U32 × Std.U32 × Std.U32), (∀ e ∈ sa.val, P e) ∧
      encode.verify.steps_by_function sa (alloc.vec.Vec.deref wit.steps) = ok (.Ok t.2.2.2.1) := by
  unfold encode.verify.finish_walk_sites at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨lbs, sbs⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mout, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  have hm : ∀ e ∈ mout.step_at.val, P e := by
    unfold encode.verify.empty_out at hmo
    cases Result.ok_injective hmo
    simp [alloc.vec.Vec.new]
  obtain ⟨r0, hl0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hgood := finish_loop0_good P mout hm sbs _ _ _ _ mout _ _ chunks 0#usize rfl hc hm hl0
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
  chk u2
  chk2 val m1
  chk u4
  chk u5
  chk u6
  chk val1
  obtain ⟨r8, h8, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r8 with val2 | e8
  rotate_left
  · branch_err' e8
  branch_ok val2
  chk val3
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  exact ⟨_, by simpa [alloc.vec.Vec.deref] using hgood, h8⟩

/-! ## `verify_encoded_layout` -/

theorem layout_loop_ok (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (wit : encode.EncodeWitness) :
    ∀ n (fi : Std.Usize) (pre : alloc.vec.Vec encode.verify.PreparedFunc) {p},
      prog.functions.val.length - fi.val = n → pre.val.length = fi.val →
      encode.verify.verify_encoded_layout_loop prog.atom_table prog.functions prog.exports
        prog.literals prog.on_load prog.records out wit pre fi = ok (.Ok p) →
      ∃ all : alloc.vec.Vec encode.verify.PreparedFunc, pre.val <+: all.val ∧
        (∃ val chunks t, encode.verify.walk_chunk prog out wit (alloc.vec.Vec.deref all) 0#usize
            (alloc.vec.Vec.len prog.functions) = ok (.Ok val) ∧ chunks.val = [val] ∧
          encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t) ∧
          p = (t.2.2.1, t.2.2.2.1, t.2.2.2.2)) ∧
        ∀ (j : Std.Usize), fi.val ≤ j.val → j.val < prog.functions.val.length →
          ∃ pf, all.val[j.val]? = some pf ∧
            encode.verify.prepare_function prog wit out.target j = ok (.Ok pf) := by
  intro n
  induction n with
  | zero =>
    intro fi pre p hn hl h
    have hge : ¬ (fi < alloc.vec.Vec.len prog.functions) := by
      intro hc; have : fi.val < prog.functions.val.length := hc; omega
    unfold encode.verify.verify_encoded_layout_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.verify_encoded_layout_loop.body, hge, ite_false] at hb
    obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    rcases r with val | e
    · obtain ⟨cf, hcf, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective
        (hcf : ok (core.ops.control_flow.ControlFlow.Continue val) = ok cf)
      try dsimp only at hb
      obtain ⟨chunks1, hc1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨r1, hr1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      rcases r1 with t | e1
      · cases Result.ok_injective hb
        dsimp only at h
        cases Result.ok_injective h
        refine ⟨pre, List.prefix_refl _, ⟨val, chunks1, t, hr, ?_, hr1, rfl⟩, ?_⟩
        · rw [vpush_ok hc1]; rfl
        · intro j hj hj'
          omega
      · cases Result.ok_injective hb
        dsimp only at h
        cases Result.ok_injective h
    · try dsimp only at hb
      obtain ⟨cf, hcf, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective
        (hcf : ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) = ok cf)
      try dsimp only at hb
      obtain ⟨r1, hr1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      rw [from_residual_err] at hr1
      cases Result.ok_injective hr1
      cases Result.ok_injective hb
      dsimp only at h
      cases Result.ok_injective h
  | succ n ih =>
    intro fi pre p hn hl h
    have hlt : fi < alloc.vec.Vec.len prog.functions := by
      show fi.val < prog.functions.val.length; omega
    have hmax := usize_max_ge
    have hpl := prog.functions.property
    obtain ⟨fi1, hfi1, vfi1⟩ := uadd_ok fi 1#usize (by simp; scalar_tac)
    unfold encode.verify.verify_encoded_layout_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.verify_encoded_layout_loop.body, hlt, ite_true] at hb
    obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_residual_err] at hb
      cases Result.ok_injective hb
      dsimp only at h
      cases Result.ok_injective h
    | Ok pf =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hb
      obtain ⟨pre1, hpre1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have vpre1 := BeamcProofs.Ssa.push_ok pre pf pre1 hpre1
      simp only [hfi1, bind_ok] at hb
      cases Result.ok_injective hb
      dsimp only at h
      obtain ⟨all, hpfx, hvp, hall⟩ := ih fi1 pre1 (by simp at vfi1; omega)
        (by simp at vfi1; rw [vpre1]; simp; omega) (by
          unfold encode.verify.verify_encoded_layout_loop; exact h)
      refine ⟨all, (List.prefix_append _ _).trans (vpre1 ▸ hpfx), hvp, ?_⟩
      intro j hj hj'
      rcases Nat.lt_or_ge fi.val j.val with hk | hk
      · exact hall j (by simp at vfi1; omega) hj'
      · have hjk : j = fi := UScalar.eq_of_val_eq (by omega)
        subst hjk
        refine ⟨pf, ?_, hr⟩
        obtain ⟨t, ht⟩ := hpfx
        rw [← ht, vpre1]
        simp [hl]


/-- **`steps_by_function`**: step `j` of function `i` gets the address of a placement with its key. -/
theorem sbf_spec {sa : Slice (Std.U32 × Std.U32 × Std.U32)}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)}
    {addrs : alloc.vec.Vec (alloc.vec.Vec Std.U32)}
    (h : encode.verify.steps_by_function sa steps = ok (.Ok addrs)) :
    (∀ (p q a b : Nat), p < q → (keysFrom 0 steps.val)[p]? = some a →
      (keysFrom 0 steps.val)[q]? = some b → a < b) ∧
    ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      steps.val[i]? = some v → v.val[j]? = some st →
      ∃ e ∈ sa.val, keyOf e = keyNat (i % 2^32) st.first.val ∧
        (addrs.val[i]?.bind (fun r => r.val[j]?)) = some e.2.2 := by
  unfold encode.verify.steps_by_function at h
  simp only [lift, bind_ok] at h
  split at h
  · verr_absurd
  split at h
  · verr_absurd
  obtain ⟨keys1, hk1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨order, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨expected, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  split at h
  · verr_absurd
  rename_i hne
  have hlen : expected.val.length = order.val.length := by simpa using hne
  obtain ⟨incr, hincr, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · verr_absurd
  rename_i hit
  subst hit
  have hexp := step_keys_val hex
  obtain ⟨-, hadj⟩ := sbf_inc expected _ true 1#usize rfl (by simp) hincr
  have hstrict : ∀ (p q a b : Nat), p < q → (keysFrom 0 steps.val)[p]? = some a →
      (keysFrom 0 steps.val)[q]? = some b → a < b := by
    rw [← hexp]
    exact strict_of_adj (fun q hq h1 => hadj q (by simpa using h1) hq)
  refine ⟨hstrict, ?_⟩
  obtain ⟨⟨ok1, flat1⟩, hl1, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  · rename_i hok
    obtain ⟨v, hsr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    have hkeys := sbf_loop0 sa _ _ 0#usize rfl hk1
    simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, List.map_nil, List.nil_append,
      List.drop_zero] at hkeys
    obtain ⟨_, hl1t⟩ := sbf_loop2 sa keys1 order expected _ true _ 0#usize rfl hl1
    obtain ⟨-, hl1a⟩ := hl1t hok
    unfold encode.verify.split_rows at hsr
    obtain ⟨-, hsr⟩ := sr_outer _ steps _ _ 0#usize 0#usize rfl (by simp [alloc.vec.Vec.with_capacity,
      alloc.vec.Vec.new]) hsr
    intro i v j st hv hst
    have hkf := keysFrom_at steps.val 0 i j v st hv hst
    rw [← hexp, Nat.zero_add] at hkf
    have hp : flatIdx steps.val i j < expected.val.length := by
      have := (List.getElem?_eq_some_iff.mp hkf).1; simpa using this
    obtain ⟨e, oi, hoi, he, hke, hfl⟩ := hl1a (flatIdx steps.val i j) (by simp) (by omega)
    refine ⟨e, List.mem_of_getElem? he, ?_, ?_⟩
    · have h1 : (keys1.val.map (·.val))[oi.val]? = some (keyOf e) := by
        rw [hkeys]; simp [he]
      have h2 : (expected.val.map (·.val))[flatIdx steps.val i j]? =
          some (keyNat (i % 2^32) st.first.val) := hkf
      simp only [List.getElem?_map, hke] at h1
      rw [List.getElem?_map] at h2
      rw [h1] at h2
      simpa using h2
    · have hi : i < steps.val.length := (List.getElem?_eq_some_iff.mp hv).1
      have hvv : steps.val[i] = v := by simpa [List.getElem?_eq_getElem hi] using hv
      have hj : j < (steps.val[i]).val.length := by
        rw [hvv]; exact (List.getElem?_eq_some_iff.mp hst).1
      rw [hsr i j (Nat.zero_le _) hi hj]
      rw [show ∀ k, (alloc.vec.Vec.with_capacity Std.U32 k).val.length = 0 from fun _ => rfl,
        Nat.zero_add] at hfl
      simpa [alloc.vec.Vec.deref] using hfl
  · verr_absurd

/-- With strictly increasing step keys (the validator's check), a key names one step. -/
theorem key_unique {L : List (alloc.vec.Vec encode.verify.Step)}
    (hinc : ∀ (p q a b : Nat), p < q → (keysFrom 0 L)[p]? = some a → (keysFrom 0 L)[q]? = some b →
      a < b)
    {i i' j j' : Nat} {v v' : alloc.vec.Vec encode.verify.Step} {st st' : encode.verify.Step}
    (hv : L[i]? = some v) (hst : v.val[j]? = some st) (hv' : L[i']? = some v')
    (hst' : v'.val[j']? = some st')
    (hk : keyNat (i % 2^32) st.first.val = keyNat (i' % 2^32) st'.first.val) :
    i = i' ∧ j = j' := by
  have h1 := keysFrom_at L 0 i j v st hv hst
  have h2 := keysFrom_at L 0 i' j' v' st' hv' hst'
  rw [Nat.zero_add] at h1 h2
  rw [hk] at h1
  have hpq : flatIdx L i j = flatIdx L i' j' := by
    rcases Nat.lt_trichotomy (flatIdx L i j) (flatIdx L i' j') with hlt | heq | hgt
    · exact absurd (hinc _ _ _ _ hlt h1 h2) (lt_irrefl _)
    · exact heq
    · exact absurd (hinc _ _ _ _ hgt h2 h1) (lt_irrefl _)
  exact flatIdx_inj L i j i' j' v v' hv (List.getElem?_eq_some_iff.mp hst).1 hv'
    (List.getElem?_eq_some_iff.mp hst').1 hpq

/-! ## The theorem (x86-64) -/

open VerifyX86 in
/-- **Kind-0 soundness of `verify_encoded_layout` on x86-64, at the validator's own step
addresses.** If the extracted validator accepts and returns `step_addrs`, every kind-0 step `j`
of function `fi` outside a call stub whose op is an effect op with a block lemma has, at
`stepAddr step_addrs fi j`, bytes in `.text` that implement the op. -/
theorem verify_encoded_layout_kind0 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hout1 : st.out ≠ encode.verify.OUT_CALL_FIRST) (hout2 : st.out ≠ encode.verify.OUT_CALL_NEXT)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EffectOp op) (hF : EncodedX86 op) :
    x86BlockAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) op := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hgood := walk_chunk_good ht rfl hwc
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodX86 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps))
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  obtain ⟨e, hemem, hkey, hae⟩ :=
    hspec fi.val ss j st (by simpa [alloc.vec.Vec.deref] using hss) hst
  obtain ⟨fi', pf', v', j', st', pc, hpf', hv', hst', rfl, hpl⟩ := hsa e hemem
  rw [keyOf_cast] at hkey
  have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
  obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val) (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hss hst hkey
  have hfi : fi' = fi := UScalar.eq_of_val_eq hii
  subst hfi hjj
  rw [hss, Option.some.injEq] at hv''
  subst hv''
  rw [hst', Option.some.injEq] at hst
  subst hst
  -- the address
  have hsa' : EncodeVerify.stepAddr addrs fi'.val j' = pc.val := by
    obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
    simp [EncodeVerify.stepAddr, hrow, hpcj]
  rw [hsa']
  -- the expectation of step `j'`
  obtain ⟨pf, hpf, hprep⟩ := hall fi' (by simp) hfl
  have hpfe : pf' = pf := by
    have : (alloc.vec.Vec.deref all).val[fi'.val]? = some pf := by
      simpa [alloc.vec.Vec.deref] using hpf
    rw [hpf'] at this; exact Option.some.inj this
  subst hpfe
  rw [ht] at hprep
  obtain ⟨v, hv, hpx⟩ := prepare_function_x86 hprep
  rw [hss, Option.some.injEq] at hv
  subst hv
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi' = ok f := vec_index_at _ _ _ hf
  have hp := hpx
  unfold encode.verify.prepare_x86 at hp
  simp only [hfx, bind_ok, alloc.vec.Vec.with_capacity] at hp
  obtain ⟨sites0, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨⟨out1, run_ok, s, s1⟩, hloop, hp⟩ := (bind_eq_ok _ _ _).mp hp
  cases run_ok with
  | false => simp at hp
  | true =>
  try dsimp only at hp
  try simp only [ite_true] at hp
  have hp := Result.ok_injective hp
  simp only [core.result.Result.Ok.injEq] at hp
  rw [← hp] at hpl
  obtain ⟨_, hall'⟩ := prepare_loop_all prog wit.prims f _ _ 0#usize _ _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨o, sites2, relocs2, sites2', relocs2', hpre, hstep⟩ :=
    hall' j' st' (by simp) (by simpa [alloc.vec.Vec.deref] using hst')
  obtain ⟨ex, sites3, rfl, hex⟩ := prepare_step_kind0 hk hop hE hout1 hout2 hstep
  obtain ⟨bs, hbs, hfields, hsps, hblk⟩ := expect_x86_kind0 hk hc hop hE hF hex
  obtain ⟨w0, n, w1', hcb⟩ := hpl ex (by simpa [alloc.vec.Vec.deref] using hpre)
  obtain ⟨hle, hpfx⟩ := check_bytes_plain hfields hsps hcb
  exact ⟨bs, x86BytesAt_of_prefix (hbs ▸ hpfx) (by omega), hblk⟩

/-! ## AArch64: every placement the walk records is a step's own -/

/-- Step `k` of function `fi` placed at `pc`: with an expectation, the walk compared it there. -/
def PlacedA64 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (pre : Slice (Option encode.verify.a64.Expect)) (k : Nat) (pc : Std.U32) : Prop :=
  ∀ ex, pre.val[k]? = some (some ex) → ∃ w0 n w1,
    encode.verify.a64.check_step prog out prims w0 fi pc ex = ok (.Ok n, w1)

/-- **The walk's loop** records only placements of its own steps (from `k` on). -/
theorem walk_loop_new_a64 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (fi : Std.Usize)
    (steps : Slice encode.verify.Step) (pre : Slice (Option encode.verify.a64.Expect)) :
    ∀ n (k : Std.Usize) (w : encode.verify.Walk) (o : encode.verify.WalkOut)
      (c : encode.verify.Cursor) (s : Str)
      (s1 : String) {w' : encode.verify.Walk} {o' : encode.verify.WalkOut}
      {c' : encode.verify.Cursor} {s' : Str} {s1' : String},
      steps.val.length - k.val = n →
      encode.verify.a64.walk_function_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets prims w o fi steps pre
        c true s s1 k = ok (w', o', c', true, s', s1') →
      ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
        ∃ j st pc, k.val ≤ j ∧ steps.val[j]? = some st ∧
          e = (UScalar.cast .U32 fi, st.first, pc) ∧ PlacedA64 prog out prims fi pre j pc := by
  intro n
  induction n with
  | zero =>
    intro k w o c s s1 w' o' c' s' s1' hn h
    have hge : ¬ (k < Slice.len steps) := by
      intro hc; have : k.val < steps.val.length := hc; omega
    unfold encode.verify.a64.walk_function_loop at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.a64.walk_function_loop.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    intro e he
    exact Or.inl he
  | succ n ih =>
    intro k w o c s s1 w' o' c' s' s1' hn h
    have hlt : k < Slice.len steps := by
      show k.val < steps.val.length; omega
    unfold encode.verify.a64.walk_function_loop at h
    rw [loop] at h
    have hmax := usize_max_ge
    have hp := steps.property
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.a64.walk_function_loop.body, hlt, ite_true] at hb
    obtain ⟨step, hstep, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨e0, he0, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨r, w1, o2, c1⟩, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases r with
    | Err e =>
      have hstp : ok stp = ok (cont (w1, o2, c1, false, e.stage, e.message, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      exact absurd (VerifyA64.walk_loop_false prog out prims _ _ fi steps pre _ _ _ _ (by
        unfold encode.verify.a64.walk_function_loop; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (w1, o2, c1, true, s, s1, k1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have hrest := ih k1 w1 o2 c1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.a64.walk_function_loop; exact h)
      cases u
      obtain ⟨pc, hpc, hcb⟩ := VerifyA64.a64_step_ok_out hr
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hstep
      obtain ⟨hi2, rfl⟩ := sidx_ok _ _ _ he0
      intro e he
      rcases hrest e he with he2 | ⟨j, st, pc', hj, hst, rfl, hpl⟩
      · rw [hpc] at he2
        rcases List.mem_append.mp he2 with h1 | h1
        · exact Or.inl h1
        · right
          rw [List.mem_singleton] at h1
          refine ⟨k.val, _, pc, le_refl _, List.getElem?_eq_getElem hi1, h1, ?_⟩
          intro ex hex
          rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hex
          exact hcb ex hex
      · right
        exact ⟨j, st, pc', by simp at vk1; omega, hst, rfl, hpl⟩

/-- **`walk_function`** records only placements of its own steps. -/
theorem walk_function_new_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize}
    {steps : Slice encode.verify.Step} {lb : Std.Usize}
    {pre : Slice (Option encode.verify.a64.Expect)} {f : mach.PhysMachFunction}
    (hf : prog.functions.val[fi.val]? = some f)
    (hw : encode.verify.a64.walk_function prog out prims w o fi steps lb pre = ok (.Ok (), w', o')) :
    ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
      ∃ j st pc, steps.val[j]? = some st ∧
        e = (UScalar.cast .U32 fi, st.first, pc) ∧ PlacedA64 prog out prims fi pre j pc := by
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi = ok f := vec_index_at _ _ _ hf
  have h := hw
  unfold encode.verify.a64.walk_function at h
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
        · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          out_last
    · vsplit
      split at h
      · verr_absurd
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        out_last
  subst ho
  intro e he
  rcases walk_loop_new_a64 prog out prims fi steps pre _ 0#usize _ _ _ _ _ rfl hwl e he with
    h1 | ⟨j, st, pc, _, hst, rfl, hpl⟩
  · exact Or.inl h1
  · exact Or.inr ⟨j, st, pc, hst, rfl, hpl⟩

/-- `walk_one`'s safepoint copy-out leaves the `WalkOut` alone. -/
theorem walk_one_loop0_out_a64 (sp_base nsp : Std.Usize) :
    ∀ n (o : encode.verify.WalkOut) (sp : Slice Std.U32) (k : Std.Usize)
      {o' : encode.verify.WalkOut} {sp' : Slice Std.U32}, nsp.val - k.val = n →
      encode.verify.walk_one_loop0 o sp_base sp nsp k = ok (o', sp') → o' = o := by
  intro n
  induction n with
  | zero =>
    intro o sp k o' sp' hn h
    have hge : ¬ (k < nsp) := by
      intro hc; have : k.val < nsp.val := hc; omega
    unfold encode.verify.walk_one_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_one_loop0.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    exact h.1.symm
  | succ n ih =>
    intro o sp k o' sp' hn h
    have hlt : k < nsp := by
      show k.val < nsp.val; omega
    unfold encode.verify.walk_one_loop0 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_one_loop0.body, hlt, ite_true] at hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨sp2, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have vk1 := uadd_val hk1
    cases Result.ok_injective hb
    dsimp only at h
    exact ih o sp2 k1 (by simp at vk1; omega) (by unfold encode.verify.walk_one_loop0; exact h)

/-- **`walk_one` on AArch64** records only placements of function `fi`'s witness steps. -/
theorem walk_one_new_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {lb spb : Std.Usize}
    {sp sp' : Slice Std.U32} {pf : encode.verify.PreparedFunc} {o o' : encode.verify.WalkOut}
    {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    (h : encode.verify.walk_one prog out prims w o fi steps lb spb sp true pf =
      ok (.Ok (), w', o', sp')) :
    ∃ v, steps.val[fi.val]? = some v ∧ ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
      ∃ j st pc, v.val[j]? = some st ∧ e = (UScalar.cast .U32 fi, st.first, pc) ∧
        PlacedA64 prog out prims fi (alloc.vec.Vec.deref pf.a64) j pc := by
  unfold encode.verify.walk_one at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [ite_true] at h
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
    have ho2 := walk_one_loop0_out_a64 _ _ _ o1 _ 0#usize rfl hl
    subst ho2
    obtain ⟨hi, rfl⟩ := sidx_ok _ _ _ hv
    refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
    intro e he
    rcases walk_function_new_a64 hf hr e he with h1 | ⟨j, st, pc, hst, he', hpl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j, st, pc, by simpa [alloc.vec.Vec.deref] using hst, he', hpl⟩

/-- A placement of step `j` of function `fi`, walked with prepared function `pf`. -/
def GoodA64 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (pre : Slice encode.verify.PreparedFunc)
    (steps : Slice (alloc.vec.Vec encode.verify.Step)) (e : Std.U32 × Std.U32 × Std.U32) : Prop :=
  ∃ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (v : alloc.vec.Vec encode.verify.Step)
    (j : Nat) (st : encode.verify.Step) (pc : Std.U32), pre.val[fi.val]? = some pf ∧ steps.val[fi.val]? = some v ∧
    v.val[j]? = some st ∧ e = (UScalar.cast .U32 fi, st.first, pc) ∧
    PlacedA64 prog out prims fi (alloc.vec.Vec.deref pf.a64) j pc

/-- **The chunk loop** (AArch64) records only good placements. -/
theorem chunk_loop_new_a64 (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (pre : Slice encode.verify.PreparedFunc) (hi : Std.Usize)
    (steps : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (prims : encode.prim_table.PrimTable)
    (lbs sbs : alloc.vec.Vec Std.Usize) (hhi : hi.val ≤ prog.functions.val.length) :
    ∀ n (k : Std.Usize) (sp : alloc.vec.Vec Std.U32) (o : encode.verify.WalkOut)
      (w : encode.verify.Walk) (s : Str) (s1 : String)
      {sp' : alloc.vec.Vec Std.U32} {o' : encode.verify.WalkOut} {w' : encode.verify.Walk}
      {s' : Str} {s1' : String},
      hi.val - k.val = n →
      encode.verify.walk_chunk_loop1 prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out.target out.atom_table out.text out.relocs out.funcs out.rodata
        out.relro out.literal_bss_size out.relro_relocs out.symbols out.stack_maps out.pcln
        out.reflection_atoms out.reds_sites out.step_addrs out.safepoint_rets pre hi steps prims true
        lbs sbs k sp o w true s s1 = ok (sp', o', w', true, s', s1') →
      ∀ e ∈ o'.step_at.val, e ∈ o.step_at.val ∨
        GoodA64 prog out prims pre (alloc.vec.Vec.deref steps) e := by
  intro n
  induction n with
  | zero =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hge : ¬ (k < hi) := by
      intro hc; have : k.val < hi.val := hc; omega
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hge, ite_false] at hb
    cases Result.ok_injective hb
    dsimp only at h
    have h := Result.ok_injective h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h
    intro e he
    exact Or.inl he
  | succ n ih =>
    intro k sp o w s s1 sp' o' w' s' s1' hn h
    have hlt : k < hi := by
      show k.val < hi.val; omega
    have hmax := usize_max_ge
    obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by simp; scalar_tac)
    unfold encode.verify.walk_chunk_loop1 at h
    rw [loop] at h
    obtain ⟨stp, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.walk_chunk_loop1.body, hlt, ite_true] at hb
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
      exact absurd (VerifyA64.chunk_loop_false prog out pre hi steps prims true lbs sbs _ _ _ _ _ _
        (by unfold encode.verify.walk_chunk_loop1; exact h)) (by simp)
    | Ok u =>
      have hstp : ok stp = ok (cont (k1, back s4, o1, w1, true, s, s1)) := by
        rw [← hb]; simp [hk1]
      cases Result.ok_injective hstp
      dsimp only at h
      have hrest := ih k1 _ o1 w1 s s1 (by simp at vk1; omega) (by
        unfold encode.verify.walk_chunk_loop1; exact h)
      cases u
      obtain ⟨hi1, rfl⟩ := sidx_ok _ _ _ hpf0
      have hk : k.val < prog.functions.val.length := by
        have : k.val < hi.val := hlt; omega
      obtain ⟨v, hv, hnew⟩ := walk_one_new_a64 (List.getElem?_eq_getElem hk) hr
      intro e he
      rcases hrest e he with h1 | h1
      · rcases hnew e h1 with h2 | ⟨j, st, pc, hst, rfl, hpl⟩
        · exact Or.inl h2
        · exact Or.inr ⟨k, _, v, j, st, pc, List.getElem?_eq_getElem hi1, hv, hst, rfl, hpl⟩
      · exact Or.inr h1

set_option maxHeartbeats 1000000 in
/-- **An accepted `walk_chunk`** (AArch64, all functions) records only good placements. -/
theorem walk_chunk_good_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc} {n : Std.Usize}
    {val : encode.verify.WalkChunk} (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (hn : n = alloc.vec.Vec.len prog.functions)
    (h : encode.verify.walk_chunk prog out wit pre 0#usize n = ok (.Ok val)) :
    ∀ e ∈ val.o.step_at.val, GoodA64 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) e := by
  unfold encode.verify.walk_chunk at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [VerifyA64.target_a64_ne_x86 ht] at ha64
  cases Result.ok_injective ha64
  vsplit
  vsplit
  vsplit
  vsplit
  vsplit
  obtain ⟨⟨lbs, sbs⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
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
  have hnew := chunk_loop_new_a64 prog out pre n wit.steps wit.prims lbs sbs (by rw [hn]; simp)
    (n.val - (0#usize : Std.Usize).val) 0#usize spp _ _ _ _ rfl hl
  change Std.bind _ _ = _ at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [ite_true] at h
  obtain ⟨⟨r1, w1⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => branch_err e
  | Ok v1 =>
  branch_ok v1
  have h := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  intro e he
  rcases hnew e he with h1 | h1
  · simp [alloc.vec.Vec.new] at h1
  · exact h1


open VerifyA64 in
/-- **Kind-0 soundness of `verify_encoded_layout` on AArch64, at the validator's own step
addresses.** If the extracted validator accepts and returns `step_addrs`, every kind-0 step `j`
of function `fi` whose op is an effect op with a block lemma has, at
`stepAddr step_addrs fi j`, words in `.text` that implement the op. -/
theorem verify_encoded_layout_kind0_a64 {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = .LinuxAArch64 ∨ out.target = .MacOSAArch64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    {fi : Std.Usize} {f : mach.PhysMachFunction} {ss : alloc.vec.Vec encode.verify.Step}
    (hf : prog.functions.val[fi.val]? = some f) (hss : wit.steps.val[fi.val]? = some ss)
    {j : Nat} {st : encode.verify.Step} {op : mach.MachOp} (hst : ss.val[j]? = some st)
    (hk : st.kind = encode.verify.STEP_OP) (hc : st.count = 1#u32)
    (hop : f.ops.val[st.first.val]? = some op) (hE : EffectOp op) (hF : EncodedA64 op) :
    a64BlockAt out.text.val (EncodeVerify.stepAddr addrs fi.val j) op := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold encode.verify.verify_encoded_layout at h
  obtain ⟨all, _, ⟨val, chunks, t, hwc, hch, hfin, hp⟩, hall⟩ :=
    layout_loop_ok prog out wit _ 0#usize _ rfl (by simp [alloc.vec.Vec.with_capacity]) h
  have hgood := walk_chunk_good_a64 ht rfl hwc
  obtain ⟨sa, hsa, hsbf⟩ := finish_sbf
    (GoodA64 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps))
    (by intro c hcm e he; rw [hch] at hcm; simp at hcm; subst hcm; exact hgood e he) hfin
  have haddr : t.2.2.2.1 = addrs := by
    simp only [Prod.mk.injEq] at hp; exact hp.2.1.symm
  rw [haddr] at hsbf
  obtain ⟨hinc, hspec⟩ := sbf_spec hsbf
  obtain ⟨e, hemem, hkey, hae⟩ :=
    hspec fi.val ss j st (by simpa [alloc.vec.Vec.deref] using hss) hst
  obtain ⟨fi', pf', v', j', st', pc, hpf', hv', hst', rfl, hpl⟩ := hsa e hemem
  rw [keyOf_cast] at hkey
  have hv'' : wit.steps.val[fi'.val]? = some v' := by simpa [alloc.vec.Vec.deref] using hv'
  obtain ⟨hii, hjj⟩ := key_unique (L := wit.steps.val) (by simpa [alloc.vec.Vec.deref] using hinc) hv'' hst' hss hst hkey
  have hfi : fi' = fi := UScalar.eq_of_val_eq hii
  subst hfi hjj
  rw [hss, Option.some.injEq] at hv''
  subst hv''
  rw [hst', Option.some.injEq] at hst
  subst hst
  -- the address
  have hsa' : EncodeVerify.stepAddr addrs fi'.val j' = pc.val := by
    obtain ⟨row, hrow, hpcj⟩ := Option.bind_eq_some_iff.mp hae
    simp [EncodeVerify.stepAddr, hrow, hpcj]
  rw [hsa']
  -- the expectation of step `j'`
  obtain ⟨pf, hpf, hprep⟩ := hall fi' (by simp) hfl
  have hpfe : pf' = pf := by
    have : (alloc.vec.Vec.deref all).val[fi'.val]? = some pf := by
      simpa [alloc.vec.Vec.deref] using hpf
    rw [hpf'] at this; exact Option.some.inj this
  subst hpfe
  obtain ⟨v, hv, hpx⟩ := prepare_function_a64 ht hprep
  rw [hss, Option.some.injEq] at hv
  subst hv
  have hfx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.PhysMachFunction)
      prog.functions fi' = ok f := vec_index_at _ _ _ hf
  have hp := hpx
  unfold encode.verify.a64.prepare at hp
  simp only [hfx, bind_ok, alloc.vec.Vec.with_capacity] at hp
  iterate 6 obtain ⟨_, _, hp⟩ := (bind_eq_ok _ _ _).mp hp
  obtain ⟨⟨out1, run_ok, s, s1⟩, hloop, hp⟩ := (bind_eq_ok _ _ _).mp hp
  cases run_ok with
  | false => simp at hp
  | true =>
  try dsimp only at hp
  try simp only [ite_true] at hp
  have hp := Result.ok_injective hp
  simp only [core.result.Result.Ok.injEq] at hp
  rw [← hp] at hpl
  obtain ⟨_, hall'⟩ := prepare_loop_all prog wit.prims f _ _ 0#usize _ _ _ _ rfl
    (by simp [alloc.vec.Vec.new]) hloop
  obtain ⟨ex, state0, state0', hpre, hstep⟩ :=
    hall' j' st' (by simp) (by simpa [alloc.vec.Vec.deref] using hst')
  obtain ⟨ws, hbs, hfields, hsps, hblk⟩ := expect_a64_kind0 hk hc hop hE hF hstep
  obtain ⟨w0, n, w1', hcb⟩ := hpl ex (by simpa [alloc.vec.Vec.deref] using hpre)
  obtain ⟨hle, hpfx⟩ := check_step_plain hfields hsps hcb
  exact ⟨ws, codeAt_of_prefix (hbs ▸ hpfx) (by omega), hblk⟩

end BeamcProofs.Sim.VerifyStepAddr
