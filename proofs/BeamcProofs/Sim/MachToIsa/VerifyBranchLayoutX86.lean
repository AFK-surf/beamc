/-
Workflow E (Front B, d): local branches on x86-64 at their encoded addresses. When
`verify_encoded_layout` accepts (narrow build), every `Jmp l` / `Jcc cc l` op decodes at `encAddr`
and its displacement reaches `encAddr` of the `Label l` op (`local_jmp`, `local_jcc`), the
`jmp` / `jcc` fields of `X86LocalLayout`.

The chain: each branch step's `x86_branch_len` appends its displacement field to the walk's
`pend.branches` (`x86_step_branch_walk`, `check_x86_branch_ok`); the fields only grow along the
walk (`VerifyBranchKeep`), so the field is in the chunk's final walk, which `finish_walk_sites`
hands to `check_branches` with the chunk's label table (`finish_single`); `check_branches` accepted
it (`check_branches_loop_ok`), and the label table binds the label to its `Label` step's address
(`verify_encoded_layout_labels`).
-/
import BeamcProofs.Sim.MachToIsa.VerifyBranchX86
import BeamcProofs.Sim.MachToIsa.VerifyBranchKeep
import BeamcProofs.Sim.MachToIsa.VerifyCodeKeep
import BeamcProofs.Sim.MachToIsa.VerifyLocalX86
import BeamcProofs.Mach.SelectMerge

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyBranchLayoutX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err)
open BeamcProofs.Sim.VerifyBranchKeep
open BeamcProofs.Sim.VerifyCodeKeep
open BeamcProofs.Sim.VerifyBranchX86
open BeamcProofs.Sim.VerifyCursorX86 BeamcProofs.Sim.VerifyLocalX86

/-! ## `finish_walk_sites` on one chunk -/

theorem vimut {α} {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    ∃ hi : i.val < v.val.length, p.1 = v.val[i.val] ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, rfl⟩ := vidx_ok _ _ _ hx'
  cases Result.ok_injective h
  exact ⟨hi, rfl, fun y => by simp⟩

/-- A table whose bound (non-`MAX`) entries are `bt`'s. -/
def BoundIn (acc bt : alloc.vec.Vec Std.U32) : Prop :=
  ∀ (k : Nat) (x : Std.U32), acc.val[k]? = some x → x ≠ core.num.U32.MAX → bt.val[k]? = some x

/-- `merge_out_loop acc bt` copies `bt`'s bound entries into `acc`: bound entries stay `bt`'s. -/
theorem merge_loop_bound (bt : alloc.vec.Vec Std.U32) :
    ∀ (acc : alloc.vec.Vec Std.U32) (i : Std.Usize) {r},
      BoundIn acc bt → encode.verify.merge_out_loop acc bt i = ok r → BoundIn r bt := by
  intro acc i r h0 h
  unfold encode.verify.merge_out_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => BoundIn x.1 bt) (fun r => BoundIn r bt)
    ?_ ?_ _ _ h0 h
  all_goals
    intro x y hx h
    change encode.verify.merge_out_loop.body _ _ _ = _ at h
    unfold encode.verify.merge_out_loop.body at h
    vbk_spl
    · vbk_bndx a ha
      obtain ⟨hi, ha'⟩ := vidx_ok _ _ _ ha
      vbk_bndx b hb
      have hb1 : BoundIn b bt := by
        clear h
        have h := hb
        clear hb
        vbk_spl
        · vbk_bndx q hq
          obtain ⟨hqi, -, hset⟩ := vimut hq
          vbk_okh
          simp only [Result.ok.injEq] at h
          subst h
          intro k z hk hz
          rw [hset] at hk
          by_cases hki : k = x.2.val
          · subst hki
            rw [List.getElem?_set_self hqi] at hk
            cases hk
            rw [ha']; exact List.getElem?_eq_getElem hi
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hx k z hk hz
        · vbk_okh
          simp only [Result.ok.injEq] at h
          subst h
          exact hx
      vbk_bnd
      vbk_lleaf hb1
    · vbk_lleaf hx

theorem resize_empty_max {v r : alloc.vec.Vec Std.U32} {n : Std.Usize} (hv : v.val = [])
    (h : alloc.vec.Vec.resize core.clone.CloneU32 v n core.num.U32.MAX = ok r) :
    ∀ (k : Nat) (x : Std.U32), r.val[k]? = some x → x = core.num.U32.MAX := by
  have key : ∀ (c : Std.U32) (hl : ((v.val.resize n.val c).length ≤ Usize.max)),
      c = core.num.U32.MAX → ∀ (k : Nat) (x : Std.U32),
      (alloc.vec.Vec.from (v.val.resize n.val c) hl).val[k]? = some x → x = core.num.U32.MAX := by
    intro c hl hc k x hk
    subst hc
    have hk' : (v.val.resize n.val core.num.U32.MAX)[k]? = some x := by
      simpa only [alloc.vec.Vec.from_val] using hk
    rw [hv] at hk'
    have hm := List.mem_of_getElem? hk'
    simp only [List.resize, List.length_nil, Nat.sub_zero, List.take_nil, List.nil_append] at hm
    exact List.eq_of_mem_replicate hm
  unfold alloc.vec.Vec.resize at h
  split at h
  · cases Result.ok_injective h
    exact key _ _ rfl
  · obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
    have hc' : c = core.num.U32.MAX := by
      first | exact (Result.ok_injective hc).symm | (cases hc; rfl) | simpa using hc.symm
    cases Result.ok_injective h
    exact key _ _ hc'

/-- Merging a chunk's output into the empty output: its bound labels are the chunk's. -/
theorem merge_out_empty {a b r : encode.verify.WalkOut} (ha : a.labels.val = [])
    (h : encode.verify.merge_out a b = ok r) : BoundIn r.labels b.labels := by
  unfold encode.verify.merge_out at h
  vbk_bndx v hv
  have h0 : BoundIn v b.labels := by
    clear h
    have h := hv
    clear hv
    vbk_spl
    · intro k x hk hx
      exact absurd (resize_empty_max ha h k x hk) hx
    · vbk_okh
      simp only [Result.ok.injEq] at h
      subst h
      intro k x hk
      simp [ha] at hk
  vbk_bndx v1 hv1
  have h1 := merge_loop_bound _ _ _ h0 hv1
  vbk_bnd; vbk_bnd
  vbk_okh
  simp only [Result.ok.injEq] at h
  subst h
  exact h1

theorem absorb_none {c cw ok1 seen sp_pcs sp_bases entries r}
    (h : encode.verify.absorb_chunk c cw none ok1 seen sp_pcs sp_bases entries = ok r) :
    r.1.1 = none ∨ r.1.1 = some cw := by
  unfold encode.verify.absorb_chunk at h
  vbk_bnd; vbk_bnd
  vbk_spl
  · vbk_bnd; vbk_bnd; vbk_bnd; vbk_bnd
    vbk_spl
    · vbk_bnd
      vbk_okh
      simp only [Result.ok.injEq] at h
      subst h
      exact .inr rfl
    · vbk_okh
      simp only [Result.ok.injEq] at h
      subst h
      exact .inl rfl
  · vbk_okh
    simp only [Result.ok.injEq] at h
    subst h
    exact .inl rfl

/-- **`finish_walk_sites`' chunk loop on one chunk**: the master walk is the chunk's (or none), and
the merged labels' bound entries are the chunk's. -/
theorem loop0_single {mout : encode.verify.WalkOut} {sp_bases sp_pcs seen entries}
    {chunks : alloc.vec.Vec encode.verify.WalkChunk} {val : encode.verify.WalkChunk} {L}
    (hch : chunks.val = [val]) (hmo : mout.labels.val = [])
    (h : encode.verify.finish_walk_sites_loop0 mout sp_bases sp_pcs seen none mout entries true
      chunks 0#usize = ok L) :
    (L.2.2.1 = none ∨ L.2.2.1 = some val.w) ∧ BoundIn L.2.2.2.1.labels val.o.labels := by
  unfold encode.verify.finish_walk_sites_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x => x.2.2.2.2.2.2.1.val.length = 1 ∧
      ((x.2.2.2.2.2.2.2.val = 0 ∧ x.2.2.2.2.2.2.1.val = [val] ∧ x.2.2.1 = none ∧
          x.2.2.2.1.labels.val = []) ∨
        (x.2.2.2.2.2.2.2.val = 1 ∧ (x.2.2.1 = none ∨ x.2.2.1 = some val.w) ∧
          BoundIn x.2.2.2.1.labels val.o.labels)))
    (fun r => (r.2.2.1 = none ∨ r.2.2.1 = some val.w) ∧ BoundIn r.2.2.2.1.labels val.o.labels)
    ?_ ?_ _ _ ⟨by simp [hch], .inl ⟨rfl, hch, rfl, hmo⟩⟩ h
  all_goals
    intro x y hx h
    change encode.verify.finish_walk_sites_loop0.body _ _ _ _ _ _ _ _ _ _ = _ at h
    unfold encode.verify.finish_walk_sites_loop0.body at h
    obtain ⟨hlen, hx⟩ := hx
    vbk_spl
    · rcases hx with ⟨h0, hc0, hm0, hl0⟩ | ⟨h1, -, -⟩
      swap
      · exfalso
        have : x.2.2.2.2.2.2.2.val < x.2.2.2.2.2.2.1.val.length := hc
        omega
      vbk_bndx p1 hp1
      obtain ⟨hi1, hp11, hp1s⟩ := vimut hp1
      vbk_bndx ew hew
      vbk_bndx p2 hp2
      obtain ⟨hi2, hp21, hp2s⟩ := vimut hp2
      vbk_bnd
      vbk_bnd; vbk_bnd
      vbk_bndx ab hab
      vbk_bndx mo2 hmo2
      vbk_bndx ci1 hci1
      have hv1 : p1.1 = val := by
        rw [hp11]; simp [hc0, h0]
      have hv2 : p2.1.o = val.o := by
        rw [hp21]
        simp only [hp1s, h0, hc0]
        simp [hv1]
      vbk_lleaf ⟨by simp [hp2s, hp1s, hc0], .inr ⟨by
          have e := uadd_val hci1; rw [h0] at e; simpa using e,
        by
          rcases absorb_none (by simpa [hm0] using hab) with e | e
          · exact .inl e
          · exact .inr (by rw [e]; simp [hv1]),
        merge_out_empty hl0 (by simpa [hv2] using hmo2)⟩⟩
    · rcases hx with ⟨h0, hc0, -, -⟩ | ⟨h1, hm1, hb1⟩
      · exfalso
        apply hc
        show x.2.2.2.2.2.2.2.val < x.2.2.2.2.2.2.1.val.length
        rw [h0, hlen]; omega
      · vbk_lleaf ⟨hm1, hb1⟩

/-- **`finish_walk_sites` on one chunk**: if it accepts, `check_branches` accepted the chunk's
walk, with label bases `walk_bases_of` and a label table whose bound entries are the chunk's. -/
theorem finish_single {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {chunks : alloc.vec.Vec encode.verify.WalkChunk}
    {val : encode.verify.WalkChunk} {t} (hch : chunks.val = [val])
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t)) :
    ∃ (lb sb : alloc.vec.Vec Std.Usize) (labs : alloc.vec.Vec Std.U32),
      encode.verify.walk_bases_of prog = ok (lb, sb) ∧ BoundIn labs val.o.labels ∧
      encode.verify.check_branches prog out wit.prims val.w (alloc.vec.Vec.deref labs)
        (alloc.vec.Vec.deref lb) = ok (.Ok ()) := by
  unfold encode.verify.finish_walk_sites at h
  vbk_bnd
  vbk_bndx bs hbs
  vbk_bnd; vbk_bnd; vbk_bnd
  vbk_bndx mo hmo
  have hmo' : mo.labels.val = [] := by
    unfold encode.verify.empty_out at hmo
    cases Result.ok_injective hmo
    rfl
  vbk_bndx L hL
  obtain ⟨hm, hlab⟩ := loop0_single hch hmo' hL
  vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_okh
    simp at h
  · rename_i m hmL
    vbk_spl
    · vbk_bndx r hr
      vbk_bndx cf hcf
      rcases r with u | e
      · cases u
        have hmv : m = val.w := by
          rcases hm with e | e
          · rw [hmL] at e; cases e
          · rw [hmL] at e; exact Option.some.inj e
        subst hmv
        exact ⟨bs.1, bs.2, _, hbs, hlab, hr⟩
      · exfalso
        cases Result.ok_injective
          (hcf : ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) = ok cf)
        dsimp only at h
        rw [from_residual_err] at h
        vbk_okh
        simp at h
    · vbk_bnd
      vbk_okh
      simp at h

/-! ## A branch step of the narrow walk -/

set_option maxHeartbeats 1600000 in
/-- **A narrow branch step** (`OUT_NONE`, outside a call stub, no expectation): `x86_branch_len`
ran on the step's own walk at the cursor, the next walk has the pending fields of its output, and
the cursor moved by its length. -/
theorem x86_step_branch_walk {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk}
    {o o' : encode.verify.WalkOut} {fi : Std.Usize} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {c c' : encode.verify.Cursor}
    (hf : prog.functions.val[fi.val]? = some f)
    (hout : s.out = encode.verify.OUT_NONE) (hstub : c.in_call_stub = false)
    (h : encode.verify.x86_step prog out prims w o fi s c none = ok (.Ok (), w', o', c')) :
    ∃ (len : Std.U32) (w1 : encode.verify.Walk),
      encode.verify.x86_branch_len prog out prims w fi s c.cur false = ok (.Ok len, w1) ∧
      w'.pend = w1.pend ∧ w'.cov = w1.cov ∧ c'.cur.val = c.cur.val + len.val := by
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
    obtain ⟨-, hw, -, rfl⟩ := hfin
    have vi8 := uadd_val hi8
    exact ⟨val1, w2, hs, by rw [← hw], by rw [← hw], vi8⟩
  · rw [if_neg hc] at h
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
    obtain ⟨-, hw, -, rfl⟩ := hfin
    have vi8 := uadd_val hi8
    exact ⟨val1, w2, hs, by rw [← hw], by rw [← hw], vi8⟩

set_option maxHeartbeats 2000000 in
/-- **An accepted branch length check** reads back (`BranchRead`) at the op its step covers. -/
theorem x86_branch_len_read {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w1 : encode.verify.Walk} {fi : Std.Usize}
    {s : encode.verify.Step} {pc len : Std.U32}
    (h : encode.verify.x86_branch_len prog out prims w fi s pc false = ok (.Ok len, w1)) :
    ∃ (f : mach.PhysMachFunction) (op : mach.MachOp), prog.functions.val[fi.val]? = some f ∧
      f.ops.val[s.first.val]? = some op ∧
      BranchRead out.text.val pc.val op len.val fi w.pend.branches.val w1.pend.branches.val := by
  unfold encode.verify.x86_branch_len at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f, hfx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.Mach.SelectRefinement.cloneOp, bind_ok] at h
  obtain ⟨_, hf'⟩ := vidx_ok _ _ _ hfx
  obtain ⟨_, hmo'⟩ := vidx_ok _ _ _ hmo
  have hi2v := lift_u32_usize hi2
  have hr := check_x86_branch_ok h
  refine ⟨f, mo, ?_, ?_, hr⟩
  · rw [hf']; exact List.getElem?_eq_getElem _
  · rw [hmo', ← hi2v]; exact List.getElem?_eq_getElem _

/-! ## The pending fields grow along the walk -/

/-- Along a run, the walk's pending branch fields only grow. -/
theorem RunX86.pre {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {pre : Slice encode.verify.PreparedFunc}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {fi : Std.Usize}
    {W : Nat → encode.verify.Walk} {C : Nat → encode.verify.Cursor}
    (hr : RunX86 prog out prims pre steps fi W C)
    {v : alloc.vec.Vec encode.verify.Step} (hv : steps.val[fi.val]? = some v)
    {j j' : Nat} (hjj : j ≤ j') (hj' : j' ≤ v.val.length) : Pre (W j) (W j') := by
  obtain ⟨f, v', pf, cf, O, lb, hf, hv', hpf, -, hs, -, -, -⟩ := hr
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  induction hjj with
  | refl => exact Pre.refl _
  | step hle ih =>
    rename_i m
    refine (ih (by omega)).trans ?_
    have hm : m < (alloc.vec.Vec.deref v).val.length := by
      simp [alloc.vec.Vec.deref]; omega
    have hmp : m < (alloc.vec.Vec.deref pf.x86).val.length := by rw [hs.hpre]; exact hm
    exact pre_x86_step (hs.hseq m _ _ (Nat.zero_le _) (List.getElem?_eq_getElem hm)
      (List.getElem?_eq_getElem hmp))

/-! ## Branch steps carry no expectation -/

/-- The kind premise of branch steps (with `NarrowWit.label_op`'s shape): the step covering a
`Jmp` / `Jcc` is an op step. -/
def BranchKind (prog : mach.PhysMachProgram) (wit : encode.EncodeWitness) : Prop :=
  ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
    (st : encode.verify.Step) (c : mach.Cond) (l : Std.U32), prog.functions.val[i]? = some f →
    wit.steps.val[i]? = some v → v.val[j]? = some st →
    (f.ops.val[st.first.val]? = some (.Jmp l) ∨ f.ops.val[st.first.val]? = some (.Jcc c l)) →
    st.kind = encode.verify.STEP_OP

theorem op_is_branch_of {op : mach.MachOp} {cc l} (h : condLabel op = some (cc, l)) :
    encode.verify.op_is_branch op = ok true := by
  cases op <;> simp_all [condLabel, encode.verify.op_is_branch]

/-- An op step covering a local branch is prepared with no expectation. -/
theorem prep_branch_none {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {st : encode.verify.Step} {sites relocs sites' relocs'}
    {o : Option encode.verify.Expect} {op : mach.MachOp} {cc l}
    (hk : st.kind = encode.verify.STEP_OP) (hop : f.ops.val[st.first.val]? = some op)
    (hcl : condLabel op = some (cc, l))
    (h : encode.verify.prepare_x86_step prog prims f st sites relocs = ok (.Ok o, sites', relocs')) :
    o = none := by
  unfold encode.verify.prepare_x86_step at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  have hfv := lift_u32_usize hfirst
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, hmo'⟩ := vidx_ok _ _ _ hmo
  have hmo2 : mo = op := by
    have : f.ops.val[first.val]? = some mo := by rw [hmo']; exact List.getElem?_eq_getElem _
    rw [hfv, hop] at this
    exact (Option.some.inj this).symm
  subst hmo2
  rw [op_is_branch_of hcl, bind_ok] at h
  have hc : ((st.kind = encode.verify.STEP_OP) && true) = true := by simp [hk]
  rw [if_pos hc] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  · have := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
    exact this.1.symm

/-! ## The chain of walks to the master walk -/

/-- From any walk of the layout's run to the chunk's final walk, the pending fields grow. -/
theorem chain_pre {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc}
    {Ws : Nat → Nat → encode.verify.Walk} {Cs : Nat → Nat → encode.verify.Cursor}
    (hruns : ∀ fi : Std.Usize, fi.val < prog.functions.val.length →
      RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val))
    (hchain : ∀ i, i + 1 < prog.functions.val.length →
      Ws (i + 1) 0 = Ws i (stepsLen wit.steps.val i)) :
    ∀ d (i : Nat), i + d + 1 = prog.functions.val.length → ∀ j, j ≤ stepsLen wit.steps.val i →
      Pre (Ws i j) (Ws (i + d) (stepsLen wit.steps.val (i + d))) := by
  have hrun : ∀ i, i < prog.functions.val.length → ∀ j j', j ≤ j' →
      j' ≤ stepsLen wit.steps.val i → Pre (Ws i j) (Ws i j') := by
    intro i hi j j' hjj hj'
    obtain ⟨fi, rfl⟩ := fn_usize hi
    obtain ⟨_, v, _, _, _, _, _, hv, _⟩ := hruns fi hi
    have hv' : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv
    have hsl : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
    exact RunX86.pre (hruns fi hi) hv hjj (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi j hj
    simpa using hrun i (by omega) j _ hj le_rfl
  | succ d ih =>
    intro i hi j hj
    have h1 := hrun i (by omega) j _ hj le_rfl
    have h2 := ih (i + 1) (by omega) 0 (Nat.zero_le _)
    rw [hchain i (by omega)] at h2
    rw [show i + (d + 1) = i + 1 + d by omega]
    exact h1.trans h2

/-! ## Displacement arithmetic -/

theorem bytesAt_get {text : List Std.U8} {pc : Nat} {bs : List Std.U8} (h : X86BytesAt text pc bs)
    {q : Nat} (hq : q < bs.length) : text[pc + q]? = bs[q]? := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hq]

theorem target8 {pc n t : Nat} {a : Std.U8} (h : (pc : Int) + n + 1 + a.bv.toInt = t) :
    x86Target pc (n + 1) (a.bv.signExtend 32) = some t := by
  unfold x86Target
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  have e : (pc : Int) + ((n + 1 : Nat) : Int) + a.bv.toInt = t := by push_cast; omega
  rw [e]
  simp

/-- `x86_target` read back: the `rel32` at `pos` and the target it names (`.text` below 4 GiB). -/
theorem x86_target_val {text : Slice Std.U8} {pos t : Std.U32} (hlen : text.val.length ≤ U32.max)
    (h : encode.verify.x86_target text pos = ok (some t)) :
    ∃ d : Std.U32, pos.val + 4 ≤ text.val.length ∧
      (∀ k < 4, text.val[pos.val + k]? = (le32 d.bv)[k]?) ∧
      (t.val : Int) = pos.val + 4 + d.bv.toInt := by
  unfold encode.verify.x86_target at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv := lift_u32_usize hi
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => simp at h
  | some d =>
    obtain ⟨hle, hbytes⟩ := BeamcProofs.Sim.VerifyEnvPrim.rd32_spec ho
    try dsimp only at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨tt, htt, h⟩ := (bind_eq_ok _ _ _).mp h
    have v1 := i64_of_u32 hi1
    have v2 := iadd_val hi2
    have v3 : i3.val = d.bv.toInt := by
      simp only [lift] at hi3; rw [← Result.ok_injective hi3]
      simp only [IScalar.val, UScalar.hcast_bv_eq]; rfl
    have v4 : i4.val = i3.val := by
      simp only [lift] at hi4; rw [← Result.ok_injective hi4]
      exact core.convert.num.FromI64I32.from_val_eq i3
    have v5 := iadd_val htt
    split at h
    · rename_i hpos
      try dsimp only at h
      obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i hle'
        obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
        have hit : i7 = t := Option.some.inj (Result.ok_injective h)
        subst hit
        have hl32 : text.val.length ≤ 4294967295 := by simpa [U32.max, U32.numBits] using hlen
        have v6 : i6.val = text.val.length := by
          simp only [lift] at hi6; rw [← Result.ok_injective hi6]
          rw [UScalar.hcast_val_eq]
          have : (Slice.len text).val = text.val.length := by simp
          rw [this]
          apply Int.bmod_eq_of_le <;> simp [IScalarTy.numBits] <;> omega
        have hp : (0 : Int) ≤ tt.val := by
          have : (0#i64 : Std.I64) ≤ tt := hpos
          simpa using this
        have hq : tt.val ≤ i6.val := hle'
        have v7 : (i7.val : Int) = tt.val := by
          simp only [lift] at hi7; rw [← Result.ok_injective hi7]
          rw [IScalar.hcast_val_eq]
          have e : tt.val % ((2 : Int) ^ UScalarTy.U32.numBits) = tt.val :=
            Int.emod_eq_of_lt hp (by simp [UScalarTy.numBits]; omega)
          rw [e]
          omega
        refine ⟨d, by rw [← hiv]; omega, fun k hk => by rw [← hiv]; exact hbytes k hk, ?_⟩
        rw [v7, v5, v4, v3, v2, v1]
        simp
      · simp at h
    · simp at h

/-! ## The code marks along the walk -/

/-- Along a run, the walk keeps its code marks. -/
theorem RunX86.ck {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {pre : Slice encode.verify.PreparedFunc}
    {steps : Slice (alloc.vec.Vec encode.verify.Step)} {fi : Std.Usize}
    {W : Nat → encode.verify.Walk} {C : Nat → encode.verify.Cursor}
    (hr : RunX86 prog out prims pre steps fi W C)
    {v : alloc.vec.Vec encode.verify.Step} (hv : steps.val[fi.val]? = some v)
    {j j' : Nat} (hjj : j ≤ j') (hj' : j' ≤ v.val.length) : CK (W j').cov (W j).cov := by
  obtain ⟨f, v', pf, cf, O, lb, hf, hv', hpf, -, hs, -, -, -⟩ := hr
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  induction hjj with
  | refl => exact CK.refl _
  | step hle ih =>
    rename_i m
    refine CK.trans ?_ (ih (by omega))
    have hm : m < (alloc.vec.Vec.deref v).val.length := by
      simp [alloc.vec.Vec.deref]; omega
    have hmp : m < (alloc.vec.Vec.deref pf.x86).val.length := by rw [hs.hpre]; exact hm
    exact kc_x86_step (hs.hseq m _ _ (Nat.zero_le _) (List.getElem?_eq_getElem hm)
      (List.getElem?_eq_getElem hmp))

/-- From any walk of the layout's run to the last function's final walk, the code marks stay. -/
theorem chain_ck {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {pre : Slice encode.verify.PreparedFunc}
    {Ws : Nat → Nat → encode.verify.Walk} {Cs : Nat → Nat → encode.verify.Cursor}
    (hruns : ∀ fi : Std.Usize, fi.val < prog.functions.val.length →
      RunX86 prog out wit.prims pre (alloc.vec.Vec.deref wit.steps) fi (Ws fi.val) (Cs fi.val))
    (hchain : ∀ i, i + 1 < prog.functions.val.length →
      Ws (i + 1) 0 = Ws i (stepsLen wit.steps.val i)) :
    ∀ d (i : Nat), i + d + 1 = prog.functions.val.length → ∀ j, j ≤ stepsLen wit.steps.val i →
      CK (Ws (i + d) (stepsLen wit.steps.val (i + d))).cov (Ws i j).cov := by
  have hrun : ∀ i, i < prog.functions.val.length → ∀ j j', j ≤ j' →
      j' ≤ stepsLen wit.steps.val i → CK (Ws i j').cov (Ws i j).cov := by
    intro i hi j j' hjj hj'
    obtain ⟨fi, rfl⟩ := fn_usize hi
    obtain ⟨_, v, _, _, _, _, _, hv, _⟩ := hruns fi hi
    have hv' : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv
    have hsl : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
    exact RunX86.ck (hruns fi hi) hv hjj (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi j hj
    simpa using hrun i (by omega) j _ hj le_rfl
  | succ d ih =>
    intro i hi j hj
    have h1 := hrun i (by omega) j _ hj le_rfl
    have h2 := ih (i + 1) (by omega) 0 (Nat.zero_le _)
    rw [hchain i (by omega)] at h2
    rw [show i + (d + 1) = i + 1 + d by omega]
    exact h2.trans h1

/-! ## `finish_walk_sites` on one chunk reads its final walk -/

/-- With one chunk (x86-64), `finish_walk_sites` checks `beamc_xret` on the chunk's final walk,
then the relocations against the walk that leaves. -/
theorem finish_reloc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {chunks : alloc.vec.Vec encode.verify.WalkChunk}
    {val : encode.verify.WalkChunk} {t} (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (hch : chunks.val = [val])
    (h : encode.verify.finish_walk_sites prog out wit chunks = ok (.Ok t)) :
    ∃ (xr : Std.U32 × Std.U32) (m1 : encode.verify.Walk),
      encode.verify.check_xret prog out wit.prims val.w false = ok (.Ok xr, m1) ∧
      encode.verify.check_reloc_cover prog out wit.prims m1 = ok (.Ok ()) := by
  unfold encode.verify.finish_walk_sites at h
  obtain ⟨a64, ha64, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [ht, VerifyX86.target_ne_self] at ha64
  cases Result.ok_injective ha64
  vbk_bndx bs hbs
  vbk_bnd; vbk_bnd; vbk_bnd
  vbk_bndx mo hmo
  have hmo' : mo.labels.val = [] := by
    unfold encode.verify.empty_out at hmo
    cases Result.ok_injective hmo
    rfl
  vbk_bndx L hL
  obtain ⟨hm, -⟩ := loop0_single hch hmo' hL
  vbk_bnd
  vbk_spl
  · vbk_bnd
    vbk_okh
    simp at h
  · rename_i m hmL
    have hmv : m = val.w := by
      rcases hm with e | e
      · rw [hmL] at e; cases e
      · rw [hmL] at e; exact Option.some.inj e
    subst hmv
    vbk_spl
    · obtain ⟨r, -, h⟩ := (bind_eq_ok _ _ _).mp h
      rcases r with u | e
      · branch_ok u
        obtain ⟨r1, -, h⟩ := (bind_eq_ok _ _ _).mp h
        rcases r1 with u1 | e1
        · branch_ok u1
          obtain ⟨⟨r2, m1⟩, hx, h⟩ := (bind_eq_ok _ _ _).mp h
          rcases r2 with xr | e2
          · branch_ok xr
            obtain ⟨r3, hr3, h⟩ := (bind_eq_ok _ _ _).mp h
            rcases r3 with u3 | e3
            · cases u3; exact ⟨xr, m1, hx, hr3⟩
            · branch_err e3
          · branch_err e2
        · branch_err e1
      · branch_err e
    · vbk_bnd
      vbk_okh
      simp at h

/-! ## (2) A local branch's opcode bytes -/

set_option maxHeartbeats 1600000 in
/-- **An accepted `check_x86_branch`** (on a `.text`-long walk) marks code its bytes before the
displacement field it appends, and its displacement too: all its `len` bytes. -/
theorem check_x86_branch_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w' : encode.verify.Walk} {fi : Std.Usize}
    {pc : Std.U32} {op : mach.MachOp} {len : Std.U32}
    (hl : w.cov.val.length = out.text.val.length)
    (h : encode.verify.check_x86_branch prog out prims w fi pc op = ok (.Ok len, w')) :
    ∃ (field : Std.U32) (x : Std.U32 × Std.U32 × Std.U32 × Std.U8),
      w'.pend.branches.val = w.pend.branches.val ++ [x] ∧ x.1 = field ∧
      (∀ j, pc.val ≤ j → j < field.val → Code w'.cov j) ∧
      ∀ j, pc.val ≤ j → j < pc.val + len.val → Code w'.cov j := by
  have hmax := usize_max_ge
  have h0 := h
  unfold encode.verify.check_x86_branch at h
  obtain ⟨a, ha, h⟩ := (bind_eq_ok _ _ _).mp h
  have hav : a.val = pc.val := VerifyBranchX86.lift_u32_usize ha
  vbx_esplit hin (a >= alloc.vec.Vec.len out.text)
  obtain ⟨⟨label, isj, cc⟩, hop, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨len0, field, width⟩, htri, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the opcode's length, field and width: the field and the width end the branch
  have hfw : len0.val = 0 ∨ field.val + width.val = pc.val + len0.val := by
    clear h
    simp only [lift, bind_ok] at htri
    split_ifs at htri
    all_goals first
      | (left; cases Result.ok_injective htri; first | rfl | simp)
      | (right
         obtain ⟨i, hi, htri⟩ := (bind_eq_ok _ _ _).mp htri
         have vi := uadd_val hi
         cases Result.ok_injective htri
         first | omega | (simp at vi ⊢ <;> omega))
  change (if len0 = 0#u32 then _ else _) = _ at h
  vbx_esplit hlen0 (len0 = 0#u32)
  have hfw' : field.val + width.val = pc.val + len0.val := by
    rcases hfw with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by simp [h0]) : len0 = 0#u32) hlen0
    · exact h0
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi3v : i3.val = len0.val := VerifyBranchX86.lift_u32_usize hi3
  have hi4v := uadd_val hi4
  vbx_esplit hfit (i4 > alloc.vec.Vec.len out.text)
  have hfit' : pc.val + len0.val ≤ out.text.val.length := by
    have : ¬ (alloc.vec.Vec.len out.text).val < i4.val := fun q => hfit q
    simp at this; omega
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨u1, w1⟩, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨⟨u2, w2⟩, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨w3, hw3, h⟩ := (bind_eq_ok _ _ _).mp h
  have k3 : CK w3.cov w2.cov := by
    split at hw3
    · iterate 3 obtain ⟨_, _, hw3⟩ := (bind_eq_ok _ _ _).mp hw3
      cases Result.ok_injective hw3; exact CK.refl _
    · cases Result.ok_injective hw3; exact CK.refl _
  have hp3 : w3.pend = w.pend := by
    rw [← VerifyBranchX86.cover_pend hc1, ← VerifyBranchX86.cover_pend hc2]
    split at hw3
    · iterate 3 obtain ⟨_, _, hw3⟩ := (bind_eq_ok _ _ _).mp hw3
      cases Result.ok_injective hw3; rfl
    · cases Result.ok_injective hw3; rfl
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hpend : v.val = w.pend.branches.val ++ [(field, label, UScalar.cast .U32 fi, UScalar.cast .U8 width)] := by
    rw [VerifyX86.vpush_ok hv, hp3]
    simp only [lift] at hi7 hi8
    rw [← Result.ok_injective hi7, ← Result.ok_injective hi8]
  -- the field from the read-back
  obtain ⟨cc', l', opc, dbs, disp, field', width', -, -, -, hlenv, hfield, -, -, hpost⟩ :=
    VerifyBranchX86.check_x86_branch_ok h0
  have hfe : field' = field := by
    have e := hpost.symm.trans hpend
    simp only [List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq] at e
    exact e.1.1
  subst hfe
  have hle : field'.val ≤ pc.val + len0.val := by
    simp at hlenv; omega
  have a6 := UScalar.sub_equiv field' pc
  rw [hi6] at a6
  simp at a6
  refine ⟨field', _, hpend, rfl, fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
  · have hm := cover_marks (by rw [cov_two]) (by rw [hl]; omega) hc1 j h1 (by omega)
    exact k3.2 _ ((kc_cover hc2).2 _ hm)
  · rcases Nat.lt_or_ge j field'.val with hj | hj
    · have hm := cover_marks (by rw [cov_two]) (by rw [hl]; omega) hc1 j h1 (by omega)
      exact k3.2 _ ((kc_cover hc2).2 _ hm)
    · have hm := cover_marks (by rw [cov_two]) (by rw [(kc_cover hc1).1, hl]; omega) hc2 j hj
        (by omega)
      exact k3.2 _ hm


/-- **An accepted `x86_branch_len`** (on a `.text`-long walk) marks code the branch's bytes
before the displacement field it appends, and all its `len` bytes. -/
theorem x86_branch_len_marks {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {prims : encode.prim_table.PrimTable} {w w1 : encode.verify.Walk} {fi : Std.Usize}
    {s : encode.verify.Step} {pc len : Std.U32}
    (hl : w.cov.val.length = out.text.val.length)
    (h : encode.verify.x86_branch_len prog out prims w fi s pc false = ok (.Ok len, w1)) :
    ∃ (field : Std.U32) (x : Std.U32 × Std.U32 × Std.U32 × Std.U8),
      w1.pend.branches.val = w.pend.branches.val ++ [x] ∧ x.1 = field ∧
      (∀ j, pc.val ≤ j → j < field.val → Code w1.cov j) ∧
      ∀ j, pc.val ≤ j → j < pc.val + len.val → Code w1.cov j := by
  unfold encode.verify.x86_branch_len at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨f, hfx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [BeamcProofs.Mach.SelectRefinement.cloneOp, bind_ok] at h
  have k := check_x86_branch_marks (by exact hl) h
  exact k

/-! ## Each local branch at its encoded address -/

set_option maxHeartbeats 1600000 in
/-- **A local branch op (`Jmp` / `Jcc`) at its encoded address**: its bytes decode to it, the next
op is right after them, and its displacement reaches the address of its label's `Label` op. -/
theorem branch_at {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (hbk : BranchKind prog wit)
    {fi : Std.Usize} {f : mach.PhysMachFunction} (hf : prog.functions.val[fi.val]? = some f)
    {k : Nat} {op : mach.MachOp} {cc : Option mach.Cond} {l : Std.U32}
    (hop : f.ops.val[k]? = some op) (hcl : condLabel op = some (cc, l)) :
    ∃ (bs : List Std.U8) (disp : BitVec 32),
      X86BytesAt out.text.val (encAddr out addrs fi.val k) bs ∧
      X86BranchDecode cc (bs.map (·.bv)) disp ∧
      (∀ q, q < bs.length →
        VerifyLocalX86.NoRelocAt out.relocs.val (encAddr out addrs fi.val k + q)) ∧
      encAddr out addrs fi.val (k + 1) = encAddr out addrs fi.val k + bs.length ∧
      (∀ k', LabelAt f.ops.val l k' →
        x86Target (encAddr out addrs fi.val k) bs.length disp = some (encAddr out addrs fi.val k')) ∧
      ∃ k', LabelAt f.ops.val l k' := by
  have hfl : fi.val < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hnfn := layout_fn_count h
  -- the layout's one chunk, its runs and its `check_branches`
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
  obtain ⟨Ws, Cs, hruns, -, hW0l, hchain, ⟨wEnd, w1, r, hEnd, -, hent, hpend, hcov⟩, hsa⟩ :=
    verify_encoded_layout_chunk ht h hw.out_none hlen hprep hwc
  obtain ⟨lb, sb, labs, hwb, hbound, hcb⟩ := finish_single hch hfin
  obtain ⟨xr, mx, hxr, hrc⟩ := finish_reloc ht hch hfin
  have hxk := kc_check_xret hxr
  have hhit : ∀ (q : Nat) (e : Std.U32 × Std.U32 × Std.U32 × Std.U8),
      val.w.pend.branches.val[q]? = some e →
      BranchHit prog out labs.val lb.val e := by
    unfold encode.verify.check_branches at hcb
    obtain ⟨ok1, hok1, hcb⟩ := (bind_eq_ok _ _ _).mp hcb
    cases ok1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcb
      obtain ⟨_, _, hcb⟩ := (bind_eq_ok _ _ _).mp hcb
      simp at hcb
    · intro q e he
      have := (check_branches_loop_ok prog val.w _ _ _ out true 0#usize rfl hok1).2 q e
        (Nat.zero_le _) he
      simpa [alloc.vec.Vec.deref] using this
  -- the run of `fi` and its step `k`
  have hr := hruns fi hfl
  obtain ⟨f', v, pf, cf, O, lbase, hf', hv, hpf, -, hs, hC0, -, -⟩ := hruns fi hfl
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  have hv' : wit.steps.val[fi.val]? = some v := by simpa [alloc.vec.Vec.deref] using hv
  have hcount : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 :=
    fun j st hst => by rw [hw.count_one _ _ _ _ hv' hst]; rfl
  obtain ⟨-, hfirst, hvlen⟩ := RunX86.first_eq hr hv hcount
  have hvl := hvlen _ hf
  have hk : k < v.val.length := by rw [hvl]; exact (List.getElem?_eq_some_iff.mp hop).1
  have hsk : (alloc.vec.Vec.deref v).val[k]? = some v.val[k] := by
    simpa [alloc.vec.Vec.deref] using List.getElem?_eq_getElem hk
  have hst0 : v.val[k]? = some v.val[k] := List.getElem?_eq_getElem hk
  have hfk : (v.val[k]).first.val = k := hfirst k _ hst0
  have hopk : f.ops.val[(v.val[k]).first.val]? = some op := by rw [hfk]; exact hop
  -- its expectation is none
  have hpfv : pf.x86.val.length = v.val.length := by
    have := hs.hpre; simpa [alloc.vec.Vec.deref] using this
  have hek : (alloc.vec.Vec.deref pf.x86).val[k]? = some none := by
    have hkind : (v.val[k]).kind = encode.verify.STEP_OP := by
      cases op <;> simp [condLabel] at hcl
      · exact hbk _ _ _ _ _ .Eq _ hf hv' hst0 (.inl hopk)
      · exact hbk _ _ _ _ _ _ _ hf hv' hst0 (.inr hopk)
    have hpre : encode.verify.prepare_function prog wit BeamcCore.Opt.Target.LinuxX86_64 fi =
        ok (.Ok pf) := by
      obtain ⟨pf2, hpf2, hp2⟩ := hprep fi hfl
      have : pf2 = pf := by
        have e1 : (alloc.vec.Vec.deref all).val[fi.val]? = some pf2 := by
          simpa [alloc.vec.Vec.deref] using hpf2
        rw [e1, Option.some.injEq] at hpf
        exact hpf
      rw [← this, ← ht]; exact hp2
    obtain ⟨o, _, _, _, _, ho, hpo⟩ := prep_step hf hpre hv' hst0
    rw [prep_branch_none hkind hopk hcl hpo] at ho
    simpa [alloc.vec.Vec.deref] using ho
  have hstep := hs.hseq k _ _ (Nat.zero_le _) hsk hek
  have hstub : (Cs fi.val k).in_call_stub = false := by
    have hst0' : (Cs fi.val 0).in_call_stub = false := by rw [hC0]
    exact (hs.stub_at hst0' (Nat.zero_le _) (by simp [alloc.vec.Vec.deref]; omega)).1
  obtain ⟨len, w1', hbl, hpw, hcw, hcur⟩ :=
    x86_step_branch_walk hf (hw.out_none _ _ _ _ hv' hst0) hstub hstep
  obtain ⟨f2, op2, hf2, hop2, hread⟩ := x86_branch_len_read hbl
  rw [hf, Option.some.injEq] at hf2
  subst hf2
  rw [hopk, Option.some.injEq] at hop2
  subst hop2
  obtain ⟨cc', l', opc, dbs, disp, field, width, hcl', hbytes, hdec, hlenv, hfield, hwidth,
    hbd, hpost⟩ := hread
  rw [hcl, Option.some.injEq, Prod.mk.injEq] at hcl'
  obtain ⟨rfl, rfl⟩ := hcl'
  -- the field is among the master walk's pending fields
  have hmem : val.w.pend.branches.val[(Ws fi.val k).pend.branches.val.length]? =
      some (field, l, UScalar.cast .U32 fi, UScalar.cast .U8 width) := by
    have hsl : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
    have hn0 : 0 < prog.functions.val.length := by omega
    have hp1 : Pre (Ws fi.val (k + 1))
        (Ws (prog.functions.val.length - 1) (stepsLen wit.steps.val (prog.functions.val.length - 1))) := by
      have := chain_pre hruns hchain (prog.functions.val.length - 1 - fi.val) fi.val (by omega)
        (k + 1) (by rw [hsl]; omega)
      rwa [show fi.val + (prog.functions.val.length - 1 - fi.val) =
        prog.functions.val.length - 1 by omega] at this
    rw [← hEnd hn0] at hp1
    have hp2 : Pre wEnd val.w := Pre.of_keep (by
      rw [hpend]; exact kb_check_x86_entries hent)
    obtain ⟨suf, hsuf⟩ := hp1.trans hp2
    rw [hsuf]
    have e1 : (Ws fi.val (k + 1)).pend.branches = w1'.pend.branches := by rw [hpw]
    rw [e1, hpost, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨fn, b, t, hfn, hl, hb, ht', hne, h8, h32⟩ := hhit _ _ hmem
  have hcast : (UScalar.cast .U32 fi).val = fi.val := by
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  simp only [hcast] at hfn hb
  rw [hf, Option.some.injEq] at hfn
  subst hfn
  -- the label's `Label` op and its address
  obtain ⟨j, v2, st2, hv2, hst2, hlab, htj⟩ := verify_encoded_layout_labels ht h hw.out_none
    hlen hprep hwc hwb hf hl hb (hbound _ _ ht' hne) hne
  rw [hv', Option.some.injEq] at hv2
  subst hv2
  have hj : j < v.val.length := (List.getElem?_eq_some_iff.mp hst2).1
  have hfj : st2.first.val = j := hfirst j _ hst2
  have haddr : ∀ m, m ≤ v.val.length → encAddr out addrs fi.val m = (Cs fi.val m).cur.val :=
    fun m hm => encAddr_cursor h hsa hr hv' hm
  have htj' : t.val = encAddr out addrs fi.val j := by
    rw [htj, haddr j hj.le]; exact hsa fi v j st2 hv' hst2
  -- every `Label l` op is that one
  have huniq : ∀ k', LabelAt f.ops.val l k' → k' = j := by
    intro k' hk'
    have hk'l : k' < v.val.length := by rw [hvl]; exact (List.getElem?_eq_some_iff.mp hk').1
    have hst' : v.val[k']? = some v.val[k'] := List.getElem?_eq_getElem hk'l
    have hf' : (v.val[k']).first.val = k' := hfirst k' _ hst'
    have hop' : f.ops.val[(v.val[k']).first.val]? = some (.Label l) := by rw [hf']; exact hk'
    have hopj : f.ops.val[st2.first.val]? = some (.Label l) := hlab
    have hst0' : (Cs fi.val 0).in_call_stub = false := by rw [hC0]
    have hlmax : l ≠ core.num.U32.MAX := by
      intro e; subst e
      have := f.num_labels.hBounds
      have m : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
        (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
      rw [m] at hl
      simp at this
      omega
    rcases Nat.lt_trichotomy k' j with hlt | heq | hgt
    · exfalso
      have hm := hs.label_unique hst0' (Nat.zero_le _) hlt
        (by simpa [alloc.vec.Vec.deref] using hst') (by simpa [alloc.vec.Vec.deref] using hst2)
        hop' hopj hlmax
      have hmono := RunX86.cur_mono hr hv hlt.le hj.le
      rw [hm] at hmono
      have : t.val = (Cs fi.val j).cur.val := by rw [htj', haddr j hj.le]
      have hmax : (Cs fi.val j).cur.val ≤ core.num.U32.MAX.val := by
        have := (Cs fi.val j).cur.hBounds
        have m : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
          (simp [core.num.U32.MAX]) <;> first | rfl | decide | simp [U32.rMax, U32.numBits]
        rw [m]
        simp at this
        omega
      apply hne
      apply UScalar.eq_of_val_eq
      omega
    · exact heq
    · exfalso
      have hm := hs.label_unique hst0' (Nat.zero_le _) hgt
        (by simpa [alloc.vec.Vec.deref] using hst2) (by simpa [alloc.vec.Vec.deref] using hst')
        hopj hop' hlmax
      apply hne
      apply UScalar.eq_of_val_eq
      rw [htj', haddr j hj.le, hm]
  -- the addresses
  have hak : encAddr out addrs fi.val k = (Cs fi.val k).cur.val := haddr k hk.le
  have hak1 : encAddr out addrs fi.val (k + 1) = (Cs fi.val (k + 1)).cur.val := haddr (k + 1) hk
  -- the branch's bytes, displacement included, are code of the master walk, so under no
  -- relocation
  have hnr : ∀ q, q < (opc ++ dbs).length →
      VerifyLocalX86.NoRelocAt out.relocs.val (encAddr out addrs fi.val k + q) := by
    intro q hq
    have hn0 : 0 < prog.functions.val.length := by omega
    have hsl : stepsLen wit.steps.val fi.val = v.val.length := by simp [stepsLen, hv']
    have hcA := chain_ck hruns hchain (prog.functions.val.length - 1 - fi.val) fi.val (by omega) k
      (by rw [hsl]; omega)
    have hcB := chain_ck hruns hchain (prog.functions.val.length - 1 - fi.val) fi.val (by omega)
      (k + 1) (by rw [hsl]; omega)
    have hc0 := chain_ck hruns hchain (prog.functions.val.length - 1) 0 (by omega) 0 (Nat.zero_le _)
    rw [show fi.val + (prog.functions.val.length - 1 - fi.val) = prog.functions.val.length - 1 by
      omega] at hcA hcB
    rw [show 0 + (prog.functions.val.length - 1) = prog.functions.val.length - 1 by omega] at hc0
    have hl : (Ws fi.val k).cov.val.length = out.text.val.length := by
      rw [← hcA.1, hc0.1]; exact (hW0l hn0).1
    obtain ⟨fld, x, hx, hx1, -, hmk⟩ := x86_branch_len_marks hl hbl
    have hxe : x = (field, l, UScalar.cast .U32 fi, UScalar.cast .U8 width) := by
      have e := hx.symm.trans hpost
      simpa using e
    subst hxe
    simp only at hx1
    subst hx1
    have hc : Code (Ws fi.val (k + 1)).cov ((Cs fi.val k).cur.val + q) := by
      rw [hcw]; exact hmk _ (by omega) (by omega)
    have hkE := kc_check_x86_entries hent
    rw [← hEnd hn0] at hcB
    rw [hak]
    exact noReloc_of_code hrc (hxk.2 _ (by rw [hcov.1]; exact hkE.2 _ (hcB.2 _ hc)))
  refine ⟨opc ++ dbs, disp, hak ▸ hbytes, hdec, hnr, by rw [hak1, hak, hcur, hlenv], ?_,
    ⟨j, by unfold LabelAt; rw [← hfj]; exact hlab⟩⟩
  intro k' hk'
  rw [huniq k' hk', ← htj', hak]
  -- the displacement reaches `t`
  rcases hbd with ⟨a, rfl, rfl⟩ | ⟨a, b', c', d', rfl, rfl⟩
  · have hw1 : (UScalar.cast .U8 width).val = 1 := by
      rw [UScalar.cast_val_eq, hwidth]; rfl
    obtain ⟨a', ha', hsum⟩ := h8 hw1
    have hfa : out.text.val[field.val]? = some a := by
      rw [hfield]
      have := bytesAt_get hbytes (q := opc.length) (by simp)
      rw [this]; simp
    rw [hfa, Option.some.injEq] at ha'
    subst ha'
    rw [List.length_append, List.length_singleton]
    exact target8 (by rw [hfield] at hsum; push_cast at hsum ⊢; omega)
  · have hw4 : (UScalar.cast .U8 width).val ≠ 1 := by rw [UScalar.cast_val_eq, hwidth]; simp
    have hw4' : (UScalar.cast .U8 width).val ≤ 4 := by rw [UScalar.cast_val_eq, hwidth]; simp
    have hx := h32 hw4 hw4'
    obtain ⟨dd, -, hdd, htv⟩ := x86_target_val (by simpa [alloc.vec.Vec.deref] using layout_text_len h) hx
    have hq : ∀ q < 4, (le32 dd.bv)[q]? = [a, b', c', d'][q]? := by
      intro q hq
      rw [← hdd q hq]
      have e := bytesAt_get hbytes (q := opc.length + q) (by simp; omega)
      rw [← Nat.add_assoc, ← hfield] at e
      rw [show (alloc.vec.Vec.deref out.text).val = out.text.val by simp [alloc.vec.Vec.deref], e,
        List.getElem?_append_right (by omega)]
      simp
    have e0 := hq 0 (by decide)
    have e1 := hq 1 (by decide)
    have e2 := hq 2 (by decide)
    have e3 := hq 3 (by decide)
    simp only [le32, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at e0 e1 e2 e3
    subst e0 e1 e2 e3
    rw [show le32val _ _ _ _ = dd.bv from BeamcProofs.X86.le32val_le32 dd.bv]
    unfold x86Target
    have e : ((Cs fi.val k).cur.val : Int) +
        ((opc ++ [(⟨dd.bv.setWidth 8⟩ : Std.U8), ⟨(dd.bv >>> 8).setWidth 8⟩,
          ⟨(dd.bv >>> 16).setWidth 8⟩, ⟨(dd.bv >>> 24).setWidth 8⟩]).length : Nat) +
        dd.bv.toInt = (t.val : Nat) := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [htv, hfield]
      push_cast
      omega
    rw [e]
    simp

/-- **`X86LocalLayout.jmp`**: a `Jmp l` op decodes at its encoded address and reaches the address
of the `Label l` op. -/
theorem local_jmp {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (hbk : BranchKind prog wit) :
    ∀ i, i < prog.functions.val.length → ∀ k l, (fnOps prog i)[k]? = some (.Jmp l) →
      ∃ bs disp, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        X86BranchDecode none (bs.map (·.bv)) disp ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + bs.length ∧
        ∀ k', LabelAt (fnOps prog i) l k' →
          x86Target (encAddr out addrs i k) bs.length disp = some (encAddr out addrs i k') := by
  intro i hi k l hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop ⊢
  obtain ⟨bs, disp, hb, hd, -, h1, ht', -⟩ := branch_at ht h hw hbk hf hop rfl
  exact ⟨bs, disp, hb, hd, h1, ht'⟩

/-- **`X86LocalLayout.jcc`**: a `Jcc cc l` op decodes at its encoded address, the next op is right
after its bytes, and it reaches the address of the `Label l` op. -/
theorem local_jcc {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (hbk : BranchKind prog wit) :
    ∀ i, i < prog.functions.val.length → ∀ k cc l, (fnOps prog i)[k]? = some (.Jcc cc l) →
      ∃ bs disp, X86BytesAt out.text.val (encAddr out addrs i k) bs ∧
        X86BranchDecode (some cc) (bs.map (·.bv)) disp ∧
        encAddr out addrs i (k + 1) = encAddr out addrs i k + bs.length ∧
        ∀ k', LabelAt (fnOps prog i) l k' →
          x86Target (encAddr out addrs i k) bs.length disp = some (encAddr out addrs i k') := by
  intro i hi k cc l hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop ⊢
  obtain ⟨bs, disp, hb, hd, -, h1, h2, -⟩ := branch_at ht h hw hbk hf hop rfl
  exact ⟨bs, disp, hb, hd, h1, h2⟩

/-- A `Jcc cc l` op's label exists: `check_branches` refuses an unbound target
(`verify_encoded_layout_labels`). -/
theorem local_jcc_label {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (hbk : BranchKind prog wit) :
    ∀ i, i < prog.functions.val.length → ∀ (k : Nat) (cc : mach.Cond) (l : Std.U32),
      (fnOps prog i)[k]? = some (mach.MachOp.Jcc cc l) → ∃ k', LabelAt (fnOps prog i) l k' := by
  intro i hi k cc l hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop ⊢
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := branch_at ht h hw hbk hf hop rfl
  exact h3

/-- A `Jmp l` op's label exists: `check_branches` refuses an unbound target
(`verify_encoded_layout_labels`). -/
theorem local_jmp_label {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit) (hbk : BranchKind prog wit) :
    ∀ i, i < prog.functions.val.length → ∀ (k : Nat) (l : Std.U32),
      (fnOps prog i)[k]? = some (mach.MachOp.Jmp l) → ∃ k', LabelAt (fnOps prog i) l k' := by
  intro i hi k l hop
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hf : prog.functions.val[fi.val]? = some prog.functions.val[fi.val] :=
    List.getElem?_eq_getElem hi
  rw [fnOps_of hf] at hop ⊢
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := branch_at ht h hw hbk hf hop rfl
  exact h3

end BeamcProofs.Sim.VerifyBranchLayoutX86
