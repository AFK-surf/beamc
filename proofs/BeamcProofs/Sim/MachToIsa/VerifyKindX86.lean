/-
Workflow E, E3-In (x86-64): the step kind of an op the narrow build encodes inline. The narrow
build's steps have kind `OP`, `PRIM`, `RT` or `GROW_CALL` (`NarrowKinds`). The `PRIM` rule takes
only `PrimDesc`, the `RT` rule only `CallRt`, and x86-64 has no `GROW_CALL` rule; a rule that
takes no op makes `expect_x86` reject the one-op step (`used != count`). So an accepted step over
any other non-label op has kind `OP`.
-/
import BeamcProofs.Sim.MachToIsa.VerifySiteX86
import BeamcProofs.Sim.MachToIsa.VerifyBranchLayoutX86

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Sim.VerifyLocalX86

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec.Mach BeamcProofs.Top BeamcProofs.Sim
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcCore.Mach BeamcCore.Verify
open BeamcProofs.Sim.VerifyX86 (uadd_val from_residual_err label_inside_one expect_loop0_len)
open BeamcProofs.Sim.VerifyCursorX86

/-- The step kinds of the narrow build (`NarrowKinds`): `OP`, `PRIM`, `RT`, `GROW_CALL`. -/
def NarrowKind (s : encode.verify.Step) : Prop :=
  s.kind.val = 0 ∨ s.kind.val = 2 ∨ s.kind.val = 4 ∨ s.kind.val = 9

/-- An op the `PRIM`, `RT` and `GROW_CALL` rules do not take. -/
def NotRuleOp (op : mach.MachOp) : Prop :=
  (∀ d l, op ≠ .PrimDesc d l) ∧ (∀ s sp, op ≠ .CallRt s sp) ∧ ∀ fr, op ≠ .GrowStack fr

/-- `x86_rule` on a step of a kind other than `OP`, `SITES`, `TABLE` whose op the `PRIM` / `RT`
rules do not take: it takes no op. -/
theorem x86_rule_zero {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {em : encode.verify.X86Em} {sites : encode.native.cold_copies.Sites}
    {rel : alloc.vec.Vec encode.Relocation} {op : mach.MachOp} (b : Bool)
    (hop : f.ops.val[s.first.val]? = some op) (hn : NotRuleOp op)
    (h0 : s.kind ≠ encode.verify.STEP_OP) (h1 : s.kind ≠ encode.verify.STEP_SITES)
    (h3 : s.kind ≠ encode.verify.STEP_TABLE) :
    encode.verify.x86_rule f s em sites rel b = ok (.Ok 0#usize, em, sites, rel) := by
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok op := vec_index_at f.ops _ op (by simpa using hop)
  obtain ⟨hp, hr, hg⟩ := hn
  unfold encode.verify.x86_rule
  rw [if_neg h0]
  by_cases hgc : s.kind = encode.verify.STEP_GROW_CALL
  · rw [if_pos hgc]
    unfold encode.verify.x86_rule_grow_call
    simp only [lift, bind_ok, hix]
    cases op <;> first | rfl | (simp; done) | exact absurd rfl (hg _)
  rw [if_neg hgc, if_neg h1]
  split
  · unfold encode.verify.x86_rule_prim
    simp only [lift, bind_ok, hix]
    cases op <;> first | rfl | exact absurd rfl (hp _ _)
  split
  · unfold encode.verify.x86_rule_rt
    simp only [lift, bind_ok, hix]
    cases op <;> first | rfl | exact absurd rfl (hr _ _)
  first | rfl | rw [if_neg h3]

set_option maxHeartbeats 800000 in
/-- **`expect_x86` accepts a one-op step only if its rule took the op**. -/
theorem expect_x86_rule_one {prog : mach.PhysMachProgram} {f : mach.PhysMachFunction}
    {s : encode.verify.Step} {sites sites' : encode.native.cold_copies.Sites}
    {relocs relocs' : alloc.vec.Vec encode.Relocation} {ex : encode.verify.Expect}
    {op : mach.MachOp} {b : Bool}
    (hc : s.count = 1#u32) (hop : f.ops.val[s.first.val]? = some op) (hnl : ∀ l, op ≠ .Label l)
    (h : encode.verify.expect_x86 prog f s sites relocs b = ok (.Ok ex, sites', relocs')) :
    ∃ em sites0 rel0 em' sites1 rel1,
      encode.verify.x86_rule f s em sites0 rel0 b = ok (.Ok 1#usize, em', sites1, rel1) := by
  have hmax := usize_max_ge
  have hcnt : UScalar.cast .Usize s.count = 1#usize := UScalar.eq_of_val_eq (by rw [hc]; simp)
  unfold encode.verify.expect_x86 at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨count, hcount, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective (hfirst : ok (UScalar.cast .Usize s.first) = ok first)
  cases Result.ok_injective (hcount : ok (UScalar.cast .Usize s.count) = ok count)
  rw [hcnt] at h
  rw [if_neg (by intro h0; have := congrArg UScalar.val h0; simp at this)] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have vi := uadd_val hi
  have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  dsimp only at h
  rw [if_neg (show ¬ (i > alloc.vec.Vec.len f.ops) from by
    intro hc; have : (alloc.vec.Vec.len f.ops).val < i.val := hc; simp at this vi; omega)] at h
  -- the phase padding
  obtain ⟨e0, he0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, he1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨base, hbase, h⟩ := (bind_eq_ok _ _ _).mp h
  -- not a label, not a table
  obtain ⟨b0, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [label_only_nonLabel (by simpa [alloc.vec.Vec.deref] using hop) hnl] at hb
  cases Result.ok_injective hb
  rw [if_neg (by simp)] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨scr1, hscr1, h⟩ := (bind_eq_ok _ _ _).mp h
  -- the rule
  obtain ⟨⟨r, em, sites1, scr2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases r with u | e
  rotate_left
  · branch_err e
  branch_ok u
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · verr_absurd
  rename_i hne
  have hu' : u.val = 1 := by simpa using hne
  have hu : u = 1#usize := UScalar.eq_of_val_eq (by simp [hu'])
  subst hu
  exact ⟨_, _, _, _, _, _, hr⟩

/-- **The step kind of an accepted one-op step** (narrow build): a non-label op the `PRIM` / `RT`
rules do not take is on an `OP` step. -/
theorem prepare_kind_op {prog : mach.PhysMachProgram} {prims : encode.prim_table.PrimTable}
    {f : mach.PhysMachFunction} {s : encode.verify.Step}
    {sites sites' : encode.native.cold_copies.Sites} {relocs relocs' : alloc.vec.Vec encode.Relocation}
    {o : Option encode.verify.Expect} {op : mach.MachOp}
    (hnk : NarrowKind s) (hc : s.count = 1#u32) (hop : f.ops.val[s.first.val]? = some op)
    (hnl : ∀ l, op ≠ .Label l) (hn : NotRuleOp op)
    (h : encode.verify.prepare_x86_step prog prims f s sites relocs = ok (.Ok o, sites', relocs')) :
    s.kind = encode.verify.STEP_OP := by
  by_contra h0
  have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MachOp) f.ops
      (UScalar.cast .Usize s.first) = ok op := vec_index_at f.ops _ op (by simpa using hop)
  have hk1 : s.kind ≠ encode.verify.STEP_SITES := by
    intro he; unfold NarrowKind at hnk; rw [he] at hnk; simp [encode.verify.STEP_SITES] at hnk
  have hk3 : s.kind ≠ encode.verify.STEP_TABLE := by
    intro he; unfold NarrowKind at hnk; rw [he] at hnk; simp [encode.verify.STEP_TABLE] at hnk
  unfold encode.verify.prepare_x86_step at h
  simp only [lift, bind_ok] at h
  vsplit
  obtain ⟨sites1, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [hix, bind_ok, h0, decide_false, Bool.false_and, Bool.false_eq_true, ite_false] at h
  split at h <;>
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r, sites2, relocs1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err e => branch_err e
    | Ok ex =>
      obtain ⟨em, sites0, rel0, em', sites3, rel3, hrule⟩ := expect_x86_rule_one hc hop hnl hr
      rw [x86_rule_zero _ hop hn h0 hk1 hk3] at hrule
      have := Result.ok_injective hrule
      simp at this

/-- **Every inline non-label op is on an `OP` step** (x86-64, narrow build): when
`verify_encoded_layout` accepts with steps of the narrow kinds, a step over an op that is not a
`Label`, `PrimDesc` or `CallRt` has kind `OP`. This discharges the `hkind` premises of the
layout lemmas and LV's `BranchKind`. -/
theorem layout_kind_op {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hnk : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      wit.steps.val[i]? = some v → v.val[j]? = some st → NarrowKind st) :
    ∀ (i : Nat) (f : mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) (op : mach.MachOp), prog.functions.val[i]? = some f →
      wit.steps.val[i]? = some v → v.val[j]? = some st → f.ops.val[st.first.val]? = some op →
      (∀ l, op ≠ .Label l) → NotRuleOp op → st.kind = encode.verify.STEP_OP := by
  obtain ⟨pre, Ws, Cs, H⟩ := layout_ops ht h hw
  obtain ⟨pre', Ws', Cs', hruns, -⟩ := verify_encoded_layout_cursor ht h hw.out_none
  intro i f v j st op hf hv hst hop hnl hn
  have hi : i < prog.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨fi, rfl⟩ := fn_usize hi
  have hcnt : ∀ (j : Nat) (st : encode.verify.Step), v.val[j]? = some st → st.count.val = 1 := by
    intro j st hst; rw [hw.count_one _ v j st hv hst]; rfl
  obtain ⟨-, hfirst', -⟩ := (hruns fi hi).2.first_eq (by simpa [alloc.vec.Vec.deref] using hv) hcnt
  have hj := hfirst' j st hst
  obtain ⟨-, -, hops⟩ := H fi f hf
  obtain ⟨v', st', pf, e, len, hv', hst', hfirst, hc, -, hprep, hej, -⟩ := hops _ op hop
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  rw [hj, hst, Option.some.injEq] at hst'
  subst hst'
  rw [ht] at hprep
  obtain ⟨o, s0, r0, s0', r0', -, hstep⟩ := prep_step hf hprep hv hst
  exact prepare_kind_op (hnk _ _ _ _ hv hst) hc hop hnl hn hstep

/-- **LV's `BranchKind`** from the narrow kinds: `Jmp` / `Jcc` steps have kind `OP`. -/
theorem branchKind_of_layout {prog : mach.PhysMachProgram} {out : encode.CompiledProgram}
    {wit : encode.EncodeWitness} {reds addrs rets}
    (ht : out.target = BeamcCore.Opt.Target.LinuxX86_64)
    (h : encode.verify.verify_encoded_layout prog out wit = ok (.Ok (reds, addrs, rets)))
    (hw : NarrowWit prog wit)
    (hnk : ∀ (i : Nat) (v : alloc.vec.Vec encode.verify.Step) (j : Nat) (st : encode.verify.Step),
      wit.steps.val[i]? = some v → v.val[j]? = some st → NarrowKind st) :
    VerifyBranchLayoutX86.BranchKind prog wit := by
  intro i f v j st c l hf hv hst hop
  rcases hop with hop | hop
  · exact layout_kind_op ht h hw hnk i f v j st _ hf hv hst hop (by intro l' he; cases he)
      ⟨(by intro d l' he; cases he), (by intro s sp he; cases he), (by intro fr he; cases he)⟩
  · exact layout_kind_op ht h hw hnk i f v j st _ hf hv hst hop (by intro l' he; cases he)
      ⟨(by intro d l' he; cases he), (by intro s sp he; cases he), (by intro fr he; cases he)⟩

end BeamcProofs.Sim.VerifyLocalX86
