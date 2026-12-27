/-
Workflow E, E3-In (x86-64), clause 5 (`layout_code_noreloc`): when `verify_encoded_layout`
accepts (narrow build), no relocation patches a byte the walk checked as code: an op's bytes
outside its field windows, a local branch's opcode bytes, an x-entry stub's bytes, `beamc_xret`.

The chain: the step that checks the bytes marks them code in the walk's `cov`
(`check_bytes_marks`, `check_x86_branch`'s `cover`); every later walk function keeps the marks
(`VerifyCodeKeep`); the chunk's final walk is the one `check_reloc_cover` reads, and it accepts
only when no relocation's window holds a code byte (`reloc_cover_spec`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyCodeKeep
import BeamcProofs.Sim.MachToIsa.VerifyEntryX86
import BeamcProofs.Sim.MachToIsa.VerifyBranchLayoutX86
import BeamcProofs.Sim.MachToIsa.VerifyCodeFieldsX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)
open BeamcProofs.Sim.VerifyBranchKeep
open BeamcProofs.Sim.VerifyCodeKeep
open BeamcProofs.Sim.VerifyCursorX86
open BeamcProofs.Sim.VerifyBranchLayoutX86 (chain_ck finish_reloc)

/-! ## A straight step of the narrow walk -/

set_option maxHeartbeats 1600000 in
/-- **A narrow straight step** (`OUT_NONE`, outside a call stub, expectation `e`):
`x86_straight_len` ran at the cursor on a walk keeping the step's code marks, the next walk has
its output's `cov`, and the cursor moved by its length. -/
theorem x86_step_straight_walk {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor} {e : encode.verify.Expect}
    (hf : prog.functions.val[fi.val]? = some f)
    (hout : s.out = encode.verify.OUT_NONE) (hstub : c.in_call_stub = false)
    (h : encode.verify.x86_step prog out prims w o fi s c (some e) = ok (.Ok (), w', o', c')) :
    ∃ (len : Std.U32) (w2 : encode.verify.Walk),
      encode.verify.x86_straight_len prog out prims w fi s c.cur false e = ok (.Ok len, w2) ∧
      w'.cov = w2.cov ∧ c'.cur.val = c.cur.val + len.val := by
  have hmax := usize_max_ge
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
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [x86_place_none hout (by simpa using hstub), bind_ok] at h
  branch_ok false
  simp only [encode.verify.sel_u32, Bool.false_eq_true, ite_false, bind_ok] at h
  obtain ⟨⟨r1, o1⟩, hbl, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r1 with
  | Err e => branch_err e
  | Ok u1 =>
  try dsimp only at h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  repeat (first
    | (have : ∃ q, alloc.vec.Vec.push o1.step_at q = ok v := ⟨_, hv⟩; fail)
    | (have hv0 := Result.ok_injective hv; subst hv0; try dsimp only at h
       obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h))
  try dsimp only at h
  obtain ⟨cost, _, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hc : (cost != 0#u32) = true
  · rw [if_pos hc] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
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
    rcases r2 with val1 | e2
    rotate_left
    · branch_err e2
    branch_ok val1
    obtain ⟨⟨r3, o2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases r3 with u3 | e3
    rotate_left
    · branch_err e3
    branch_ok u3
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    iterate 3 (try (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h))
    have hfin := Result.ok_injective h
    simp only [Prod.mk.injEq] at hfin
    obtain ⟨-, hw, -, rfl⟩ := hfin
    have vi8 := uadd_val hi8
    exact ⟨val1, w2, hs, by rw [← hw], vi8⟩
  · rw [if_neg hc] at h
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
    rcases r2 with val1 | e2
    rotate_left
    · branch_err e2
    branch_ok val1
    obtain ⟨⟨r3, o2⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases r3 with u3 | e3
    rotate_left
    · branch_err e3
    branch_ok u3
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    iterate 3 (try (obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h))
    have hfin := Result.ok_injective h
    simp only [Prod.mk.injEq] at hfin
    obtain ⟨-, hw, -, rfl⟩ := hfin
    have vi8 := uadd_val hi8
    exact ⟨val1, w2, hs, by rw [← hw], vi8⟩

/-- `x86_straight_len` is `check_bytes` on its walk with the statistics bumped. -/
theorem straight_len_bytes {prog out prims w fi s pc e len w2}
    (h : encode.verify.x86_straight_len prog out prims w fi s pc false e = ok (.Ok len, w2)) :
    ∃ w0 : encode.verify.Walk, (w0.cov = w.cov ∧ wfix w0 = wfix w) ∧
      encode.verify.check_bytes prog out prims w0 fi pc e = ok (.Ok len, w2) := by
  unfold encode.verify.x86_straight_len at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, imb⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  first
    | (refine ⟨_, ⟨?_, ?_⟩, h⟩ <;> rfl)
    | (obtain ⟨a, _, h⟩ := (bind_eq_ok _ _ _).mp h
       refine ⟨_, ⟨?_, ?_⟩, h⟩ <;> rfl)

/-! ## `beamc_xret` and the primitive table along the walk -/

/-- Along a run, the walk keeps its `beamc_xret` offset and the primitive table's place. -/
theorem RunX86.xr {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {pre : Slice encode.verify.PreparedFunc}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {fi : Std.Usize}
    {W : Nat → encode.verify.Walk} {C : Nat → encode.verify.Cursor}
    (hr : RunX86 prog out prims pre steps fi W C)
    {v : alloc.vec.Vec encode.verify.Step} (hv : steps.val[fi.val]? = some v)
    {j j' : Nat} (hjj : j ≤ j') (hj' : j' ≤ v.val.length) : wfix (W j') = wfix (W j) := by
  obtain ⟨f, v', pf, cf, O, lb, hf, hv', hpf, -, hs, -, -, -⟩ := hr
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  induction hjj with
  | refl => rfl
  | step hle ih =>
    rename_i m
    refine Eq.trans ?_ (ih (by omega))
    have hm : m < (alloc.vec.Vec.deref v).val.length := by
      simp [alloc.vec.Vec.deref]; omega
    have hmp : m < (alloc.vec.Vec.deref pf.x86).val.length := by rw [hs.hpre]; exact hm
    exact kx_x86_step (hs.hseq m _ _ (Nat.zero_le _) (List.getElem?_eq_getElem hm)
      (List.getElem?_eq_getElem hmp))

/-- From the first walk to the last function's final walk, `beamc_xret` and the primitive table's place stay. -/
theorem chain_xr {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc}
    {Ws : Nat → Nat → encode.verify.Walk} {Cs : Nat → Nat → encode.verify.Cursor}
    (hruns : ∀ fi : Std.Usize, fi.val < prog.functions.val.length →
      RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val))
    (hchain : ∀ i, i + 1 < prog.functions.val.length →
      Ws (i + 1) 0 = Ws i (stepsLen wit.steps.val i)) :
    ∀ d (i : Nat), i + d + 1 = prog.functions.val.length →
      wfix (Ws (i + d) (stepsLen wit.steps.val (i + d))) = wfix (Ws i 0) := by
  have hrun : ∀ i, i < prog.functions.val.length →
      wfix (Ws i (stepsLen wit.steps.val i)) = wfix (Ws i 0) := by
    intro i hi
    obtain ⟨fi, rfl⟩ := fn_usize hi
    obtain ⟨_, v, _, _, _, _, _, hv, _⟩ := hruns fi hi
    have hv' : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv
    have hsl : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
    exact RunX86.xr (hruns fi hi) hv (Nat.zero_le _) (by omega)
  intro d
  induction d with
  | zero => intro i hi; simpa using hrun i (by omega)
  | succ d ih =>
    intro i hi
    have h2 := ih (i + 1) (by omega)
    rw [hchain i (by omega)] at h2
    rw [show i + (d + 1) = i + 1 + d by omega]
    exact h2.trans (hrun i (by omega))

/-! ## The layout's walk: code marks reach the relocation check -/

/-- **The walk `verify_encoded_layout` runs** (x86-64, narrow build), with what clause 5 reads of
it: every walk of a function's run is `.text`-long and its code marks reach the walk `w1` after
`check_x86_entries`; `check_xret` runs on a walk `wv` with `w1`'s marks and `beamc_xret` (the
`walk_bases` one), and the code bytes of the walk `mx` it leaves are under no relocation. -/
theorem layout_code_ctx {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∃ (all : alloc.vec.Vec encode.verify.PreparedFunc) (Ws : Nat → Nat → encode.verify.Walk)
      (Cs : Nat → Nat → encode.verify.Cursor) (wEnd w1 wv mx : encode.verify.Walk)
      (r : encode.verify.Entries) (xr : Std.U32 × Std.U32),
      (∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf,
        all.val[j.val]? = some pf ∧
        encode.verify.prepare_function prog wit out.target j = ok (.Ok pf)) ∧
      (∀ fi : Std.Usize, fi.val < prog.functions.val.length →
        RunX86 prog out wit.prims (alloc.vec.Vec.deref all) (alloc.vec.Vec.deref wit.steps) fi
          (Ws fi.val) (Cs fi.val)) ∧
      (∀ (fi : Std.Usize) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
        (st : encode.verify.Step), wit.steps.val[fi.val]? = some v → v.val[j]? = some st →
        EncodeVerify.stepAddr addrs fi.val j = (Cs fi.val j).cur.val) ∧
      0 < prog.functions.val.length ∧
      wEnd = Ws (prog.functions.val.length - 1)
          (stepsLen wit.steps.val (prog.functions.val.length - 1)) ∧
      encode.verify.check_x86_entries prog out wit.prims wEnd 0#usize
        (alloc.vec.Vec.len prog.functions) = ok (.Ok r, w1) ∧
      wv.cov = w1.cov ∧
      encode.verify.check_xret prog out wit.prims wv false = ok (.Ok xr, mx) ∧
      (∀ v, encode.verify.walk_bases out = ok (.Ok v) → wv.xret = v.1) ∧
      (∀ p, Code mx.cov p → NoRelocAt out.relocs.val p) ∧
      (∀ p, Code w1.cov p → NoRelocAt out.relocs.val p) ∧
      (∀ i j, i < prog.functions.val.length → j ≤ stepsLen wit.steps.val i →
        CK w1.cov (Ws i j).cov ∧ (Ws i j).cov.val.length = out.text.val.length) := by
  have h0 := h
  unfold encode.verify.verify_encoded_layout at h0
  obtain ⟨all, _, ⟨val, chunks, t0, hwc, hch, hfin, -⟩, hall⟩ :=
    VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
      (by simp [alloc.vec.Vec.with_capacity]) h0
  have hlen : all.val.length = prog.functions.val.length := by
    simpa [alloc.vec.Vec.deref] using walk_chunk_pre_len hwc
  have hprep : ∀ (j : Std.Usize), j.val < prog.functions.val.length → ∃ pf,
      all.val[j.val]? = some pf ∧
      encode.verify.prepare_function prog wit out.target j = ok (.Ok pf) :=
    fun j hj => hall j (by simp) hj
  obtain ⟨Ws, Cs, hruns, -, hW0l, hchain, ⟨wEnd, w1, r, hEnd, -, hent, -, hcov, hxw⟩, hsa⟩ :=
    verify_encoded_layout_chunk ht h hw.out_none hlen hprep hwc
  obtain ⟨xr, mx, hxr, hrc⟩ := finish_reloc ht hch hfin
  have hn0 : 0 < prog.functions.val.length := by
    have hx := hxr
    unfold encode.verify.check_xret at hx
    obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
    by_contra hc
    have : prog.functions.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, this] at hb
    subst hb
    simp only [ite_true] at hx
    obtain ⟨_, _, hx⟩ := (bind_eq_ok _ _ _).mp hx
    simp at hx
  have hk := kc_check_x86_entries hent
  have hxk := kc_check_xret hxr
  refine ⟨all, Ws, Cs, wEnd, w1, val.w, mx, r, xr, hprep, hruns, hsa, hn0, hEnd hn0, hent, hcov,
    hxr, fun v hv => ?_, fun p hp => noReloc_of_code hrc hp,
    fun p hp => noReloc_of_code hrc (hxk.2 _ (by rw [hcov]; exact hp)), fun i j hi hj => ?_⟩
  · have hc := chain_xr hruns hchain (prog.functions.val.length - 1) 0 (by omega)
    rw [show 0 + (prog.functions.val.length - 1) = prog.functions.val.length - 1 by omega,
      ← hEnd hn0] at hc
    exact congrArg (·.1) (hxw.trans ((kx_check_x86_entries hent).trans (hc.trans ((hW0l hn0).2 v hv))))
  have hc1 := chain_ck hruns hchain (prog.functions.val.length - 1 - i) i (by omega) j hj
  have hc0 := chain_ck hruns hchain (prog.functions.val.length - 1) 0 (by omega) 0 (Nat.zero_le _)
  rw [show i + (prog.functions.val.length - 1 - i) = prog.functions.val.length - 1 by omega,
    ← hEnd hn0] at hc1
  rw [show 0 + (prog.functions.val.length - 1) = prog.functions.val.length - 1 by omega,
    ← hEnd hn0] at hc0
  refine ⟨hk.trans hc1, ?_⟩
  rw [← hc1.1, hc0.1]
  exact (hW0l hn0).1

/-! ## (1) An op's bytes outside its fields -/

set_option maxHeartbeats 800000 in
/-- **Clause 5, op steps** (x86-64, narrow build): when `verify_encoded_layout` accepts, the
bytes of op `k`'s prepared expectation `e` outside its field windows, at `encAddr k + q`, are
under no relocation. -/
theorem layout_code_noreloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (k : Nat) (e : encode.verify.Expect),
      encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) →
      pf.x86.val[k]? = some (some e) → e.bytes.val.length ≤ U32.max →
      ∀ q, q < e.bytes.val.length →
        (∀ fl ∈ e.fields.val, ¬ ((VerifyEnvField.fieldPos fl).val ≤ q ∧
          q < (VerifyEnvField.fieldPos fl).val + 4)) →
        NoRelocAt out.relocs.val (encAddr out addrs fi.val k + q) := by
  intro fi pf k e hpf hek hbl q hq hqf
  obtain ⟨all, Ws, Cs, wEnd, w1, wv, mx, r, xr, hprep, hruns, hsa, -, -, -, -, -, -, -, hno, hck⟩ :=
    layout_code_ctx ht h hw
  have hpf' := hpf
  rw [ht] at hpf'
  obtain ⟨v, hv', -⟩ := VerifyX86.prepare_function_x86 hpf'
  have hfl : fi.val < prog.functions.val.length := by
    have := (List.getElem?_eq_some_iff.mp hv').1
    have h0 := h
    unfold encode.verify.verify_encoded_layout at h0
    obtain ⟨_, _, ⟨_, _, _, hwc, -, -, -⟩, -⟩ :=
      VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
        (by simp [alloc.vec.Vec.with_capacity]) h0
    rw [walk_chunk_steps_len hwc] at this
    exact this
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hfl
  have hr := hruns fi hfl
  obtain ⟨f', v2, pf2, cf, O, lbase, hf', hv2, hpf2, -, hs, hC0, -, -⟩ := hruns fi hfl
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hv2' : wit.steps.val[fi.val]? = some v2 := by simpa [alloc.vec.Vec.deref] using hv2
  rw [hv', Option.some.injEq] at hv2'
  subst hv2'
  have hpfe : pf2 = pf := by
    obtain ⟨pf3, hpf3, hp3⟩ := hprep fi hfl
    rw [hpf] at hp3
    have e3 : pf = pf3 := by
      have := Result.ok_injective hp3
      simpa using this
    have e2 : (alloc.vec.Vec.deref all).val[fi.val]? = some pf3 := by
      simpa [alloc.vec.Vec.deref] using hpf3
    rw [e2, Option.some.injEq] at hpf2
    rw [← hpf2, e3]
  subst hpfe
  have hpfv : pf2.x86.val.length = v.val.length := by
    have := hs.hpre; simpa [alloc.vec.Vec.deref] using this
  have hk : k < v.val.length := by
    rw [← hpfv]; exact (List.getElem?_eq_some_iff.mp hek).1
  have hst0 : v.val[k]? = some v.val[k] := List.getElem?_eq_getElem hk
  have hsk : (alloc.vec.Vec.deref v).val[k]? = some v.val[k] := by
    simpa [alloc.vec.Vec.deref] using hst0
  have hek' : (alloc.vec.Vec.deref pf2.x86).val[k]? = some (some e) := by
    simpa [alloc.vec.Vec.deref] using hek
  have hstep := hs.hseq k _ _ (Nat.zero_le _) hsk hek'
  have hstub : (Cs fi.val k).in_call_stub = false := by
    have hst0' : (Cs fi.val 0).in_call_stub = false := by rw [hC0]
    exact (hs.stub_at hst0' (Nat.zero_le _) (by simp [alloc.vec.Vec.deref]; omega)).1
  obtain ⟨len, w2, hsl, hw', -⟩ :=
    x86_step_straight_walk hf (hw.out_none _ _ _ _ hv' hst0) hstub hstep
  obtain ⟨w0, ⟨hw0, -⟩, hcb⟩ := straight_len_bytes hsl
  have hsl' : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
  have hl0 := (hck fi.val k hfl (by rw [hsl']; omega)).2
  have hmark := check_bytes_marks (by rw [hw0]; exact hl0) hbl hcb q hq hqf
  rw [← hw'] at hmark
  have hk1 := (hck fi.val (k + 1) hfl (by rw [hsl']; omega)).1
  rw [encAddr_cursor h hsa hr hv' hk.le]
  exact hno _ (hk1.2 _ hmark)


set_option maxHeartbeats 800000 in
/-- **Clause 5, op steps, resolved fields included** (x86-64, narrow build): when
`verify_encoded_layout` accepts, the bytes of op `k`'s prepared expectation `e` outside the windows
of its relocated, call, stub and table fields, at `encAddr k + q`, are under no relocation: a
resolved `rip` displacement and a primitive ID count as code (`codeFieldPos`). -/
theorem layout_code_noreloc_fields {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ (fi : Std.Usize) (pf : encode.verify.PreparedFunc) (k : Nat) (e : encode.verify.Expect),
      encode.verify.prepare_function prog wit out.target fi = ok (.Ok pf) →
      pf.x86.val[k]? = some (some e) → e.bytes.val.length ≤ U32.max →
      ∀ q, q < e.bytes.val.length →
        (∀ fl ∈ e.fields.val, (VerifyEnvField.fieldPos fl).val ≤ q →
          q < (VerifyEnvField.fieldPos fl).val + 4 → (VerifyCodeKeep.codeFieldPos fl).isSome) →
        NoRelocAt out.relocs.val (encAddr out addrs fi.val k + q) := by
  intro fi pf k e hpf hek hbl q hq hqf
  obtain ⟨all, Ws, Cs, wEnd, w1, wv, mx, r, xr, hprep, hruns, hsa, -, -, -, -, -, -, -, hno, hck⟩ :=
    layout_code_ctx ht h hw
  have hpf' := hpf
  rw [ht] at hpf'
  obtain ⟨v, hv', -⟩ := VerifyX86.prepare_function_x86 hpf'
  have hfl : fi.val < prog.functions.val.length := by
    have := (List.getElem?_eq_some_iff.mp hv').1
    have h0 := h
    unfold encode.verify.verify_encoded_layout at h0
    obtain ⟨_, _, ⟨_, _, _, hwc, -, -, -⟩, -⟩ :=
      VerifyStepAddr.layout_loop_ok prog out wit _ 0#usize _ rfl
        (by simp [alloc.vec.Vec.with_capacity]) h0
    rw [walk_chunk_steps_len hwc] at this
    exact this
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hfl
  have hr := hruns fi hfl
  obtain ⟨f', v2, pf2, cf, O, lbase, hf', hv2, hpf2, -, hs, hC0, -, -⟩ := hruns fi hfl
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hv2' : wit.steps.val[fi.val]? = some v2 := by simpa [alloc.vec.Vec.deref] using hv2
  rw [hv', Option.some.injEq] at hv2'
  subst hv2'
  have hpfe : pf2 = pf := by
    obtain ⟨pf3, hpf3, hp3⟩ := hprep fi hfl
    rw [hpf] at hp3
    have e3 : pf = pf3 := by
      have := Result.ok_injective hp3
      simpa using this
    have e2 : (alloc.vec.Vec.deref all).val[fi.val]? = some pf3 := by
      simpa [alloc.vec.Vec.deref] using hpf3
    rw [e2, Option.some.injEq] at hpf2
    rw [← hpf2, e3]
  subst hpfe
  have hpfv : pf2.x86.val.length = v.val.length := by
    have := hs.hpre; simpa [alloc.vec.Vec.deref] using this
  have hk : k < v.val.length := by
    rw [← hpfv]; exact (List.getElem?_eq_some_iff.mp hek).1
  have hst0 : v.val[k]? = some v.val[k] := List.getElem?_eq_getElem hk
  have hsk : (alloc.vec.Vec.deref v).val[k]? = some v.val[k] := by
    simpa [alloc.vec.Vec.deref] using hst0
  have hek' : (alloc.vec.Vec.deref pf2.x86).val[k]? = some (some e) := by
    simpa [alloc.vec.Vec.deref] using hek
  have hstep := hs.hseq k _ _ (Nat.zero_le _) hsk hek'
  have hstub : (Cs fi.val k).in_call_stub = false := by
    have hst0' : (Cs fi.val 0).in_call_stub = false := by rw [hC0]
    exact (hs.stub_at hst0' (Nat.zero_le _) (by simp [alloc.vec.Vec.deref]; omega)).1
  obtain ⟨len, w2, hsl, hw', -⟩ :=
    x86_step_straight_walk hf (hw.out_none _ _ _ _ hv' hst0) hstub hstep
  obtain ⟨w0, ⟨hw0, -⟩, hcb⟩ := straight_len_bytes hsl
  have hsl' : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
  have hl0 := (hck fi.val k hfl (by rw [hsl']; omega)).2
  have hmark := VerifyCodeKeep.check_bytes_marks_code (by rw [hw0]; exact hl0) hbl hcb q hq hqf
  rw [← hw'] at hmark
  have hk1 := (hck fi.val (k + 1) hfl (by rw [hsl']; omega)).1
  rw [encAddr_cursor h hsa hr hv' hk.le]
  exact hno _ (hk1.2 _ hmark)



/-! ## (3) The x-entry stubs -/

set_option maxHeartbeats 800000 in
/-- **An accepted `check_entry_bytes`** (on a `.text`-long walk, `.text` at most 4 GiB) marks code
every byte of the stub, its function fields included. -/
theorem check_entry_bytes_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {«at» : Std.U32}
    {bytes : Slice Std.U8} {fixups : Slice encode.FuncFixup}
    (hl : w.cov.val.length = out.text.val.length) (htext : out.text.val.length ≤ U32.max)
    (h : encode.verify.check_entry_bytes prog out prims w «at» bytes fixups = ok (.Ok (), w')) :
    ∀ q, q < bytes.val.length → Code w'.cov («at».val + q) := by
  have hmax := usize_max_ge
  intro q hq
  unfold encode.verify.check_entry_bytes at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi2 := uadd_val hi2
  have hav : (UScalar.cast .Usize «at»).val = «at».val := VerifyStepAddr.cast_usize_u32 _
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hle
  have hle' : «at».val + bytes.val.length ≤ out.text.val.length := by
    have : ¬ (alloc.vec.Vec.len out.text).val < i2.val := hle
    simp at this vi2; omega
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨⟨u, w1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w2, ok1⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h
  try dsimp only at h
  split at h
  swap
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  have hfin := Result.ok_injective h
  simp only [Prod.mk.injEq] at hfin
  obtain ⟨-, rfl⟩ := hfin
  have hbl : bytes.val.length ≤ U32.max := by omega
  have hcl : (UScalar.cast .U32 (Slice.len bytes)).val = bytes.val.length := by
    simp; scalar_tac
  have hm := cover_marks (by rw [cov_two]) (by rw [hl, hcl]; exact hle') hc («at».val + q)
    (by omega) (by rw [hcl]; omega)
  exact (kc_check_entry_bytes_loop hl2).2 _ hm

set_option maxHeartbeats 800000 in
/-- **An accepted `x86_entry`** of a function with an x-entry (on a `.text`-long walk) marks code
its whole x-entry stub. -/
theorem x86_entry_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {exp : Slice Std.U32} {si si' : Std.Usize} {en en' : encode.verify.Entries}
    {f : mach.PhysMachFunction} {cf : encode.CompiledFunc}
    (hl : w.cov.val.length = out.text.val.length) (htext : out.text.val.length ≤ U32.max)
    (h : encode.verify.x86_entry prog out prims w fi exp si en = ok (.Ok (), w', si', en'))
    (hf : prog.functions.val[fi.val]? = some f) (hcf : out.funcs.val[fi.val]? = some cf)
    (hxe : cf.xentry ≠ 0#u32) :
    ∃ b fx, encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) ∧
      ∀ q, q < b.val.length → Code w'.cov (cf.xentry.val + q) := by
  unfold encode.verify.x86_entry at h
  simp only [vec_index_at _ _ _ hf, vec_index_at _ _ _ hcf, bind_ok] at h
  have hx : (cf.xentry != 0#u32) = true := by simpa using hxe
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f1, ww⟩, hf1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hf1' : f1 = f := by
    split at hf1
    · obtain ⟨_, _, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
      have := Result.ok_injective hf1; simp only [Prod.mk.injEq] at this; exact this.1.symm
    · have := Result.ok_injective hf1; simp only [Prod.mk.injEq] at this; exact this.1.symm
  by_cases hcn : cf.cabi_symbol = none
  · simp only [hcn] at h
    change (if (cf.xentry != 0#u32) = true then _ else _) = _ at h
    rw [if_pos hx] at h
    obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r, w1⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    rcases r with u | e
    rotate_left
    · branch_err e
    branch_ok u
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    have hfin := Result.ok_injective h
    simp only [Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, -⟩ := hfin
    cases u
    exact ⟨_, _, (by rw [← hf1']; exact hex), fun q hq => check_entry_bytes_marks hl htext hceb q
      (by simpa [alloc.vec.Vec.deref] using hq)⟩
  · obtain ⟨nm, hnm⟩ := Option.ne_none_iff_exists'.mp hcn
    simp only [hnm] at h
    change (if ww = true then _ else _) = _ at h
    split at h
    swap
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨bytes0, fixups0⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r, w1⟩, hc0, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    rcases r with u | e
    rotate_left
    · branch_err e
    branch_ok u
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    try rw [if_pos hx] at h
    obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r1, w2⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
    try dsimp only at h
    rcases r1 with u1 | e1
    rotate_left
    · branch_err e1
    branch_ok u1
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    have hfin := Result.ok_injective h
    simp only [Prod.mk.injEq] at hfin
    obtain ⟨-, rfl, -⟩ := hfin
    have hl1 : w1.cov.val.length = out.text.val.length := by
      rw [(kc_check_entry_bytes hc0).1]; exact hl
    exact ⟨_, _, (by rw [← hf1']; exact hex), fun q hq => check_entry_bytes_marks hl1 htext hceb q
      (by simpa [alloc.vec.Vec.deref] using hq)⟩

/-- **`check_x86_entries`' loop, with its walks**: accepting, function `j`'s `x86_entry` ran on a
walk keeping the loop's first walk's marks, and the loop's last walk keeps its output's. -/
theorem cxe_loop_ck (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (prims : encode.prim_table.PrimTable) (hi : Std.Usize) (exp : alloc.vec.Vec Std.U32) :
    ∀ m (w : encode.verify.Walk) (en : encode.verify.Entries) (si : Std.Usize) (s : Str)
      (s1 : String) (fi : Std.Usize) {w' : encode.verify.Walk} {en' : encode.verify.Entries}
      {s' : Str} {s1' : String}, hi.val - fi.val = m →
      encode.verify.check_x86_entries_loop prog.atom_table prog.functions prog.exports prog.literals
        prog.on_load prog.records out prims w hi exp en si true s s1 fi = ok (w', en', true, s', s1') →
      ∀ j : Std.Usize, fi.val ≤ j.val → j.val < hi.val → ∃ w0 en0 si0 w1 si1 en1,
        encode.verify.x86_entry prog out prims w0 j (alloc.vec.Vec.deref exp) si0 en0 =
          ok (.Ok (), w1, si1, en1) ∧ CK w0.cov w.cov ∧ CK w'.cov w1.cov := by
  have hmax := usize_max_ge
  intro m
  induction m with
  | zero =>
    intro w en si s s1 fi w' en' s' s1' hm h j h1 h2
    omega
  | succ m ih =>
    intro w en si s s1 fi w' en' s' s1' hm h j h1 h2
    have hlt : fi < hi := by show fi.val < hi.val; omega
    obtain ⟨fi1, hfi1, vfi1⟩ := uadd_ok fi 1#usize (by simp; scalar_tac)
    unfold encode.verify.check_x86_entries_loop at h
    rw [loop] at h
    obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [encode.verify.check_x86_entries_loop.body, hlt, ite_true] at hc
    obtain ⟨⟨r, w1, si1, en1⟩, hr, hc⟩ := (bind_eq_ok _ _ _).mp hc
    try dsimp only at hc
    obtain ⟨⟨ro, s3, s4⟩, hro, hc⟩ := (bind_eq_ok _ _ _).mp hc
    have hc' : c = cont (w1, en1, si1, ro, s3, s4, fi1) := by
      simp [hfi1] at hc; first | exact hc.symm | exact hc
    subst hc'
    dsimp only at h
    cases r with
    | Err e =>
      simp only at hro
      cases Result.ok_injective hro
      have := cxe_loop_false prog out prims hi exp _ _ _ _ _ _ fi1 rfl (by
        unfold encode.verify.check_x86_entries_loop; exact h)
      simp at this
    | Ok u =>
      simp only at hro
      have e := Result.ok_injective hro
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have hk1 := kc_x86_entry hr
      have hloop : encode.verify.check_x86_entries_loop prog.atom_table prog.functions
          prog.exports prog.literals prog.on_load prog.records out prims w1 hi exp en1 si1 true
          s s1 fi1 = ok (w', en', true, s', s1') := by
        unfold encode.verify.check_x86_entries_loop; exact h
      rcases Nat.lt_or_ge fi.val j.val with hj | hj
      · obtain ⟨w0, en0, si0, w2, si2, en2, hx, hk0, hk2⟩ := ih w1 en1 si1 s s1 fi1
          (by simp at vfi1; omega) hloop j (by simp at vfi1; omega) h2
        exact ⟨w0, en0, si0, w2, si2, en2, hx, hk0.trans hk1, hk2⟩
      · have hjf : j = fi := UScalar.eq_of_val_eq (by omega)
        rw [hjf]
        cases u
        exact ⟨_, _, _, _, _, _, hr, CK.refl _, kc_check_x86_entries_loop hloop⟩

/-- **`check_x86_entries`, with its walks**. -/
theorem check_x86_entries_ck {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {lo hi : Std.Usize}
    {en : encode.verify.Entries}
    (h : encode.verify.check_x86_entries prog out prims w lo hi = ok (.Ok en, w')) :
    ∃ exp : alloc.vec.Vec Std.U32,
      ∀ j : Std.Usize, lo.val ≤ j.val → j.val < hi.val → ∃ w0 en0 si0 w1 si1 en1,
        encode.verify.x86_entry prog out prims w0 j (alloc.vec.Vec.deref exp) si0 en0 =
          ok (.Ok (), w1, si1, en1) ∧ CK w0.cov w.cov ∧ CK w'.cov w1.cov := by
  unfold encode.verify.check_x86_entries at h
  obtain ⟨exp, hexp, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w1, en1, ro, s1, s2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  cases ro with
  | false => simp at h
  | true =>
  have hw := Result.ok_injective h
  simp only [Prod.mk.injEq] at hw
  obtain ⟨-, rfl⟩ := hw
  exact ⟨exp, cxe_loop_ck prog out prims hi exp _ _ _ _ _ _ lo rfl hl⟩

/-- **Clause 5, x-entry stubs** (x86-64, narrow build): when
`verify_encoded_layout` accepts, the bytes of a function's x-entry stub outside its function
fields are under no relocation. -/
theorem layout_xentry_noreloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ (fi : Std.Usize) (f : mach.PhysMachFunction) (cf : encode.CompiledFunc) b fx,
      prog.functions.val[fi.val]? = some f → out.funcs.val[fi.val]? = some cf →
      cf.xentry ≠ 0#u32 → encode.x86_64.expected_entry fi f 1#u8 = ok (b, fx) →
      ∀ q, q < b.val.length → ¬ InFixup fx.val q →
        NoRelocAt out.relocs.val (cf.xentry.val + q) := by
  intro fi f cf b fx hf hcf hxe hexp q hq _
  obtain ⟨all, Ws, Cs, wEnd, w1, wv, mx, r, xr, -, hruns, -, hn0, hEnd, hent, -, -, -, -, hno, hck⟩ :=
    layout_code_ctx ht h hw
  have htext := layout_text_len h
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hlE : wEnd.cov.val.length = out.text.val.length := by
    rw [hEnd]
    exact (hck _ _ (by omega) le_rfl).2
  obtain ⟨exp, hx⟩ := check_x86_entries_ck hent
  obtain ⟨w0, en0, si0, w2, si2, en2, hxe', hk0, hk2⟩ := hx fi (Nat.zero_le _) (by simpa using hfl)
  obtain ⟨b', fx', hex', hm⟩ := x86_entry_marks (by rw [hk0.1]; exact hlE) htext hxe' hf hcf hxe
  rw [hexp] at hex'
  have e := Result.ok_injective hex'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact hno _ (hk2.2 _ (hm q hq))

/-! ## (4) `beamc_xret` -/

/-- **An accepted `check_xret` on x86-64** (on a `.text`-long walk, `.text` at most 4 GiB) marks
code the five bytes of `beamc_xret`. -/
theorem check_xret_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {v : Std.U32 × Std.U32}
    (hl : w.cov.val.length = out.text.val.length) (htext : out.text.val.length ≤ U32.max)
    (h : encode.verify.check_xret prog out prims w false = ok (.Ok v, w')) :
    ∀ q, q < 5 → Code w'.cov (w.xret.val + q) := by
  unfold encode.verify.check_xret at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨pmf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bytes, fixups⟩, hex, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hbv, -⟩ := expected_xret hex
  obtain ⟨⟨r, w1⟩, hceb, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with u | e
  rotate_left
  · branch_err e
  branch_ok u
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfin := Result.ok_injective h
  simp only [Prod.mk.injEq] at hfin
  obtain ⟨-, rfl⟩ := hfin
  intro q hq
  exact check_entry_bytes_marks hl htext hceb q (by simp [alloc.vec.Vec.deref, hbv, xretLoad]; omega)

/-- **Clause 5, `beamc_xret`** (x86-64, narrow build): when `verify_encoded_layout` accepts, the
five bytes at the `beamc_xret` offset `walk_bases` reads are under no relocation. -/
theorem layout_xret_noreloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) :
    ∀ v, encode.verify.walk_bases out = ok (.Ok v) → ∀ q, q < 5 →
      NoRelocAt out.relocs.val (v.1.val + q) := by
  intro v hv q hq
  obtain ⟨all, Ws, Cs, wEnd, w1, wv, mx, r, xr, -, -, -, hn0, hEnd, -, hcov, hxr, hxw, hnm, -, hck⟩ :=
    layout_code_ctx ht h hw
  have hl : wv.cov.val.length = out.text.val.length := by
    rw [hcov, (hck _ _ (by omega : prog.functions.val.length - 1 < _) le_rfl).1.1]
    exact (hck _ _ (by omega : prog.functions.val.length - 1 < _) le_rfl).2
  have hm := check_xret_marks hl (layout_text_len h) hxr q hq
  rw [hxw v hv] at hm
  exact hnm _ hm

end BeamcProofs.Sim.VerifyLocalX86
