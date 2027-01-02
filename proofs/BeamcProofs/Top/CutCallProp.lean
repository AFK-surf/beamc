import BeamcProofs.Top.CutCtxOf

/-!
# CALL-PROP-CHECK: what an accepted CUT build says about its calls (V1b)

`check_program_cut` ends with `cut_calls`: at every call of the selected program, either the call cannot
raise, or its exception leaves the function, or the call is `call_bif_direct` and the function's own check
follows it. `callProp_of_cut` reads it off the acceptance:

* `CallProp.closed`: the functions with their bit in `nt` (`segprod::mach_nothrow`) are closed: each of
  their ops is a `quiet_op` under `nt` itself (`quietOp_inv`: a call or tail call of a function in `nt`, a
  runtime call that leaves no exception, no indirect call or jump, or an op that is no call);
* `CallProp.checked`: every op passes `call_checked`. At a `CallFunc` (`callFunc_inv`): the callee is in
  `nt`, or the call is `call_bif_direct` and its answer is returned as it is (`returnedAsIs_inv`), or the
  exception check follows (`checkFollows_inv`), or the call is `call_bif_direct` and a check that is not
  folded follows (`ownChecked_inv`: the exception stays in the function). At a `CallInd` or a dynamic apply's
  resolver the folded check follows (`indirect_inv`). Whichever holds at a `CallFunc`, an answer
  compared with the exception value is one term (`callFunc_compared`, `callFunc_compared_ret`): the producer
  may fold the comparison away.

How `mach_nothrow` computes `nt` is not read: only `nothrow_closed`'s answer is. The stack invariant that
uses these facts is P4's (`RouteB/Checker/CallChecks.lean`: `NtSet` from `closed`, `site` from `checked`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Top.CutCallProp

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok loop_ind vidx_ok sidx_ok add1_ok)

private theorem u32_usize (x : Std.U32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

private theorem sget {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  obtain ⟨hl, e⟩ := sidx_ok _ _ _ h
  rw [List.getElem?_eq_getElem hl, e]

theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

private theorem slen_val {α} (s : Slice α) : (Slice.len s).val = s.val.length := by
  first | rfl | simp [Slice.len_val, Slice.length]

private theorem vlen_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  first | rfl | simp [alloc.vec.Vec.len]

private theorem lt_slen {α} {s : Slice α} {k : Std.Usize} :
    k < Slice.len s ↔ k.val < s.val.length := by
  rw [← slen_val]; exact Iff.rfl

private theorem lt_vlen {α} {v : alloc.vec.Vec α} {k : Std.Usize} :
    k < alloc.vec.Vec.len v ↔ k.val < v.val.length := by
  rw [← vlen_val]; exact Iff.rfl

/-! ## The loops -/

/-- `quiet_ops` accepting: every op is a `quiet_op`. -/
theorem quietOps_all {ops : Slice beamc_core.mach.MachOp} {nt : Slice Bool}
    (h : mach_verify.segprod.quiet_ops ops nt = ok true) :
    ∀ (j : Nat) op, ops.val[j]? = some op → mach_verify.segprod.quiet_op op nt = ok true := by
  unfold mach_verify.segprod.quiet_ops mach_verify.segprod.quiet_ops_loop at h
  refine loop_ind _ (fun x => ops.val.length - x.1.val)
    (fun x => x.2 = true → ∀ (j : Nat) op, j < x.1.val → ops.val[j]? = some op →
      mach_verify.segprod.quiet_op op nt = ok true)
    (fun y => y = true → ∀ (j : Nat) op, ops.val[j]? = some op →
      mach_verify.segprod.quiet_op op nt = ok true)
    ?_ (0#usize, true) true (fun _ j _ hj => absurd hj (by simp)) h rfl
  rintro ⟨k, b⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.quiet_ops_loop.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hb
        cases Result.ok_injective hy
        exact fun e => absurd e hb
    · rename_i hk
      have hk' : ¬ k.val < ops.val.length := by rw [← lt_slen]; exact hk
      cases Result.ok_injective hy
      intro e j op hj
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact hI e j op (by omega) hj
  · intro x' hx
    unfold mach_verify.segprod.quiet_ops_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hk
      have hk' : k.val < ops.val.length := by rw [← lt_slen]; exact hk
      split at hx
      · rename_i hb
        obtain ⟨mo, hmo, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b2, hb2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have ek := add1_ok _ _ hk1
        have e := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨fun hb2t j op hj hop => ?_, by dsimp only; omega⟩
        dsimp only at hb2t hj
        rcases Nat.lt_or_ge j k.val with lt | ge
        · exact hI hb j op lt hop
        · obtain rfl : j = k.val := by omega
          obtain ⟨hl, em⟩ := sidx_ok _ _ _ hmo
          rw [List.getElem?_eq_getElem hl, ← em] at hop
          cases hop
          rw [hb2t] at hb2
          exact hb2
      · simp at hx
    · simp at hx

/-- `fn_calls_checked` accepting: `call_checked` at every op, with one label table. -/
theorem fnCallsChecked_all {low : BeamcCore.Mach.lower_rt.LowProgram} {nt : Slice Bool}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {nblocks : Std.Usize} {arg1 arg2 r0 cret : Std.U8}
    (h : mach_verify.segprod.fn_calls_checked low nt mf nblocks arg1 arg2 r0 cret = ok true) :
    ∃ labels : alloc.vec.Vec Std.Usize,
      mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) =
        ok labels ∧
      ∀ j, j < mf.ops.val.length → ∃ jj : Std.Usize, jj.val = j ∧
        mach_verify.segprod.call_checked low nt mf (alloc.vec.Vec.deref labels)
          nblocks arg1 arg2 r0 cret mf.frame_size jj = ok true := by
  unfold mach_verify.segprod.fn_calls_checked at h
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hi
  obtain ⟨labels, hlab, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨labels, hlab, ?_⟩
  unfold mach_verify.segprod.fn_calls_checked_loop at h
  refine loop_ind _ (fun x => mf.ops.val.length - x.1.val)
    (fun x => x.2 = true → ∀ j, j < x.1.val → ∃ jj : Std.Usize, jj.val = j ∧
      mach_verify.segprod.call_checked low nt mf (alloc.vec.Vec.deref labels)
        nblocks arg1 arg2 r0 cret mf.frame_size jj = ok true)
    (fun y => y = true → ∀ j, j < mf.ops.val.length → ∃ jj : Std.Usize, jj.val = j ∧
      mach_verify.segprod.call_checked low nt mf (alloc.vec.Vec.deref labels)
        nblocks arg1 arg2 r0 cret mf.frame_size jj = ok true)
    ?_ (0#usize, true) true (fun _ j hj => absurd hj (by simp)) h rfl
  rintro ⟨k, b⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.fn_calls_checked_loop.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hb
        cases Result.ok_injective hy
        exact fun e => absurd e hb
    · rename_i hk
      have hk' : ¬ k.val < mf.ops.val.length := by rw [← lt_vlen]; exact hk
      cases Result.ok_injective hy
      intro e j hj
      exact hI e j (by omega)
  · intro x' hx
    unfold mach_verify.segprod.fn_calls_checked_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hk
      have hk' : k.val < mf.ops.val.length := by rw [← lt_vlen]; exact hk
      split at hx
      · rename_i hb
        obtain ⟨b2, hb2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have ek := add1_ok _ _ hk1
        have e := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨fun hb2t j hj => ?_, by dsimp only; omega⟩
        dsimp only at hb2t hj
        rcases Nat.lt_or_ge j k.val with lt | ge
        · exact hI hb j lt
        · obtain rfl : j = k.val := by omega
          rw [hb2t] at hb2
          exact ⟨k, rfl, hb2⟩
      · simp at hx
    · simp at hx

/-- `nothrow_closed` accepting: `nt` has one bit for each function, and every op of a function with its bit
is a `quiet_op` under `nt`. -/
theorem nothrowClosed_all {prog : BeamcCore.Mach.mach.PhysMachProgram} {nt : Slice Bool}
    (h : mach_verify.segprod.nothrow_closed prog nt = ok true) :
    nt.val.length = prog.functions.val.length ∧
    ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction),
        prog.functions.val[g]? = some mf → nt.val[g]? = some true →
      ∀ (j : Nat) op, mf.ops.val[j]? = some op → mach_verify.segprod.quiet_op op nt = ok true := by
  unfold mach_verify.segprod.nothrow_closed at h
  dsimp only at h
  unfold mach_verify.segprod.nothrow_closed_loop at h
  have start : decide (Slice.len nt = alloc.vec.Vec.len prog.functions) = true →
      nt.val.length = prog.functions.val.length := by
    intro e
    have e : (Slice.len nt).val = (alloc.vec.Vec.len prog.functions).val :=
      congrArg UScalar.val (of_decide_eq_true e)
    rw [slen_val, vlen_val] at e
    exact e
  refine loop_ind _ (fun x => prog.functions.val.length - x.1.val)
    (fun x => x.2 = true → nt.val.length = prog.functions.val.length ∧
      ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction),
          g < x.1.val → prog.functions.val[g]? = some mf → nt.val[g]? = some true →
        ∀ (j : Nat) op, mf.ops.val[j]? = some op → mach_verify.segprod.quiet_op op nt = ok true)
    (fun y => y = true → nt.val.length = prog.functions.val.length ∧
      ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction),
          prog.functions.val[g]? = some mf → nt.val[g]? = some true →
        ∀ (j : Nat) op, mf.ops.val[j]? = some op → mach_verify.segprod.quiet_op op nt = ok true)
    ?_ (0#usize, decide (Slice.len nt = alloc.vec.Vec.len prog.functions)) true
    (fun e => ⟨start e, fun g _ hg => absurd hg (by simp)⟩) h rfl
  rintro ⟨k, b⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.nothrow_closed_loop.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        simp at hy
      · rename_i hb
        cases Result.ok_injective hy
        exact fun e => absurd e hb
    · rename_i hk
      have hk' : ¬ k.val < prog.functions.val.length := by rw [← lt_vlen]; exact hk
      cases Result.ok_injective hy
      intro e
      refine ⟨(hI e).1, fun g mf hg => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hg).1
      exact (hI e).2 g mf (by omega) hg
  · intro x' hx
    unfold mach_verify.segprod.nothrow_closed_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hk
      have hk' : k.val < prog.functions.val.length := by rw [← lt_vlen]; exact hk
      split at hx
      · rename_i hb
        obtain ⟨c, hc, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b2, hb2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have ek := add1_ok _ _ hk1
        have e := Result.ok_injective hx
        simp only [ControlFlow.cont.injEq] at e
        subst e
        refine ⟨fun hb2t => ⟨(hI hb).1, fun g mf hg hmf hnt => ?_⟩, by dsimp only; omega⟩
        dsimp only at hb2t hg
        rcases Nat.lt_or_ge g k.val with lt | ge
        · exact (hI hb).2 g mf lt hmf hnt
        · obtain rfl : g = k.val := by omega
          obtain ⟨hl, ec⟩ := sidx_ok _ _ _ hc
          rw [List.getElem?_eq_getElem hl, ← ec] at hnt
          cases hnt
          rw [if_pos rfl] at hb2
          obtain ⟨pmf, hpmf, hb2⟩ := (bind_eq_ok _ _ _).mp hb2
          obtain ⟨hl2, ep⟩ := vidx_ok _ _ _ hpmf
          rw [List.getElem?_eq_getElem hl2, ← ep] at hmf
          cases hmf
          rw [hb2t] at hb2
          intro j op hop
          refine quietOps_all hb2 j op ?_
          rw [deref_val]
          exact hop
      · simp at hx
    · simp at hx

/-- `calls_checked`'s loop reaching the end: `fn_calls_checked` accepts every function. -/
theorem callsCheckedLoop_all {low : BeamcCore.Mach.lower_rt.LowProgram}
    {prog : BeamcCore.Mach.mach.PhysMachProgram} {nt : alloc.vec.Vec Bool} {cret r0 arg1 arg2 : Std.U8} {n : Std.Usize}
    (h : mach_verify.segprod.calls_checked_loop low.atom_table low.functions low.exports low.literals
      low.on_load low.records prog.functions nt cret r0 arg1 arg2 0#usize true = ok n)
    (hn : ¬ n.val < prog.functions.val.length) :
    ∀ g : Nat, g < prog.functions.val.length → ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (mf : BeamcCore.Mach.mach.PhysMachFunction),
        low.functions.val[g]? = some lf ∧
      prog.functions.val[g]? = some mf ∧
      mach_verify.segprod.fn_calls_checked low (alloc.vec.Vec.deref nt) mf (alloc.vec.Vec.len lf.ssa.blocks)
        arg1 arg2 r0 cret = ok true := by
  unfold mach_verify.segprod.calls_checked_loop at h
  refine loop_ind _ (fun x => 2 * (prog.functions.val.length - x.1.val) + (if x.2 = true then 1 else 0))
    (fun x => ∀ g : Nat, g < x.1.val → ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (mf : BeamcCore.Mach.mach.PhysMachFunction),
        low.functions.val[g]? = some lf ∧
      prog.functions.val[g]? = some mf ∧
      mach_verify.segprod.fn_calls_checked low (alloc.vec.Vec.deref nt) mf (alloc.vec.Vec.len lf.ssa.blocks)
        arg1 arg2 r0 cret = ok true)
    (fun y => ¬ y.val < prog.functions.val.length → ∀ g : Nat, g < prog.functions.val.length →
      ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (mf : BeamcCore.Mach.mach.PhysMachFunction),
          low.functions.val[g]? = some lf ∧ prog.functions.val[g]? = some mf ∧
      mach_verify.segprod.fn_calls_checked low (alloc.vec.Vec.deref nt) mf (alloc.vec.Vec.len lf.ssa.blocks)
        arg1 arg2 r0 cret = ok true)
    ?_ (0#usize, true) n (fun g hg => absurd hg (by simp)) h hn
  rintro ⟨k, b⟩ hI
  dsimp only at hI ⊢
  constructor
  · intro y hy
    unfold mach_verify.segprod.calls_checked_loop.body at hy
    dsimp only at hy
    split at hy
    · split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        split at hy
        · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
          simp at hy
        · simp at hy
      · cases Result.ok_injective hy
        intro hy1 g hg
        exact hI g (by omega)
    · cases Result.ok_injective hy
      intro hy1 g hg
      exact hI g (by omega)
  · intro x' hx
    unfold mach_verify.segprod.calls_checked_loop.body at hx
    dsimp only at hx
    split at hx
    · rename_i hk
      have hk' : k.val < prog.functions.val.length := by rw [← lt_vlen]; exact hk
      split at hx
      · rename_i hb
        obtain ⟨lf, hlf, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨mf, hmf, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b2, hb2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        split at hx
        · rename_i hb2t
          obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
          have ek := add1_ok _ _ hk1
          have e := Result.ok_injective hx
          simp only [ControlFlow.cont.injEq] at e
          subst e
          refine ⟨fun g hg => ?_, by dsimp only; rw [if_pos hb2t, if_pos hb]; omega⟩
          dsimp only at hg
          rcases Nat.lt_or_ge g k.val with lt | ge
          · exact hI g lt
          · obtain rfl : g = k.val := by omega
            obtain ⟨h1, e1⟩ := vidx_ok _ _ _ hlf
            obtain ⟨h2, e2⟩ := vidx_ok _ _ _ hmf
            rw [hb2t] at hb2
            exact ⟨lf, mf, by rw [List.getElem?_eq_getElem h1, e1], by rw [List.getElem?_eq_getElem h2, e2],
              hb2⟩
        · rename_i hb2f
          have e := Result.ok_injective hx
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact ⟨hI, by dsimp only; rw [if_neg hb2f, if_pos hb]; omega⟩
      · simp at hx
    · simp at hx

/-! ## The acceptance -/

/-- What `cut_calls` accepting says of the program: `nt` is the set of functions that raise nothing. -/
structure CallProp (low : BeamcCore.Mach.lower_rt.LowProgram) (target : BeamcCore.Opt.Target)
    (prog : BeamcCore.Mach.mach.PhysMachProgram) (nt : Slice Bool) (cret : Std.U8) : Prop where
  reg : ∃ ri, mach.reg_info target = ok ri ∧ ri.cret = cret
  ntLen : nt.val.length = prog.functions.val.length
  closed : ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction),
      prog.functions.val[g]? = some mf → nt.val[g]? = some true →
    ∀ (k : Nat) op, mf.ops.val[k]? = some op → mach_verify.segprod.quiet_op op nt = ok true
  checked : ∀ g : Nat, g < prog.functions.val.length →
      ∃ (lf : BeamcCore.Mach.lower_rt.LowFunction) (mf : BeamcCore.Mach.mach.PhysMachFunction)
        (labels : alloc.vec.Vec Std.Usize) (arg1 arg2 r0 : Std.U8),
      (∀ ri, mach.reg_info target = ok ri → ri.rets.val[0]? = some r0) ∧
      low.functions.val[g]? = some lf ∧
    prog.functions.val[g]? = some mf ∧
    mach_verify.segprod.label_table (alloc.vec.Vec.deref mf.ops) (UScalar.cast .Usize mf.num_labels) =
      ok labels ∧
    ∀ k, k < mf.ops.val.length → ∃ kk : Std.Usize, kk.val = k ∧
      mach_verify.segprod.call_checked low nt mf (alloc.vec.Vec.deref labels)
        (alloc.vec.Vec.len lf.ssa.blocks) arg1 arg2 r0 cret mf.frame_size kk = ok true

private theorem valid_ne_callProp : certcheck_mach.path_check.CUT_CALL_PROP ≠ opt_verify.VALID := by
  unfold certcheck_mach.path_check.CUT_CALL_PROP opt_verify.VALID; decide

theorem callProp_of_cutCalls {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {prog : BeamcCore.Mach.mach.PhysMachProgram} {k : Std.Usize}
    (h : certcheck_mach.path_check.cut_calls low target prog = ok (k, opt_verify.VALID)) :
    ∃ nt cret, CallProp low target prog nt cret := by
  unfold certcheck_mach.path_check.cut_calls at h
  obtain ⟨fi, hfi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · exact absurd (congrArg Prod.snd (Result.ok_injective h)) valid_ne_callProp
  rename_i hge
  have hge' : ¬ fi.val < prog.functions.val.length := by rw [← lt_vlen]; exact hge
  -- `calls_checked` answers 0 when it refuses the whole program: only an empty one passes with it
  unfold mach_verify.segprod.calls_checked at hfi
  obtain ⟨nt, -, hfi⟩ := (bind_eq_ok _ _ _).mp hfi
  dsimp only at hfi
  have empty : fi = 0#usize → prog.functions.val.length = 0 := by
    intro e
    have e0 : fi.val = 0 := by rw [e]; rfl
    omega
  have reg : ∃ ri, mach.reg_info target = ok ri := by
    cases target <;> exact ⟨_, rfl⟩
  have none_ : fi = 0#usize → ∃ nt cret, CallProp low target prog nt cret := by
    intro e
    have h0 := empty e
    have hn : ∀ g : Nat, ¬ g < prog.functions.val.length := fun g => by omega
    obtain ⟨ri, hri⟩ := reg
    refine ⟨alloc.vec.Vec.deref (alloc.vec.Vec.new Bool), ri.cret, ⟨ri, hri, rfl⟩, ?_, ?_, fun g hg => absurd hg (hn g)⟩
    · rw [h0, deref_val]; rfl
    · intro g mf hg
      exact absurd (List.getElem?_eq_some_iff.mp hg).1 (hn g)
  split at hfi
  · exact none_ (Result.ok_injective hfi).symm
  obtain ⟨b, hb, hfi⟩ := (bind_eq_ok _ _ _).mp hfi
  split at hfi
  · rename_i hbt
    rw [hbt] at hb
    obtain ⟨ri, hri, hfi⟩ := (bind_eq_ok _ _ _).mp hfi
    obtain ⟨r0, hr0, hfi⟩ := (bind_eq_ok _ _ _).mp hfi
    obtain ⟨arg1, -, hfi⟩ := (bind_eq_ok _ _ _).mp hfi
    obtain ⟨arg2, -, hfi⟩ := (bind_eq_ok _ _ _).mp hfi
    obtain ⟨hlen, hcl⟩ := nothrowClosed_all hb
    refine ⟨alloc.vec.Vec.deref nt, ri.cret, ⟨ri, hri, rfl⟩, hlen, hcl, fun g hg => ?_⟩
    obtain ⟨lf, mf, h1, h2, h3⟩ := callsCheckedLoop_all hfi hge' g hg
    obtain ⟨labels, hl, hall⟩ := fnCallsChecked_all h3
    refine ⟨lf, mf, labels, arg1, arg2, r0, ?_, h1, h2, hl, hall⟩
    intro ri' hri'
    cases Result.ok_injective (hri.symm.trans hri')
    unfold Slice.index_usize at hr0
    rw [show ri.rets[0#usize]? = ri.rets.val[0]? from rfl] at hr0
    cases hx : ri.rets.val[0]? with
    | none => rw [hx] at hr0; simp at hr0
    | some x =>
      rw [hx] at hr0
      cases Result.ok_injective hr0
      rfl
  · exact none_ (Result.ok_injective hfi).symm

/-- **CALL-PROP-CHECK of an accepted `check_program_cut`.** -/
theorem callProp_of_cut {low : BeamcCore.Mach.lower_rt.LowProgram} {target : BeamcCore.Opt.Target}
    {prog : BeamcCore.Mach.mach.PhysMachProgram} {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Std.Usize}
    (h : certcheck_mach.path_check.check_program_cut low target prog certs = ok (k, opt_verify.VALID)) :
    ∃ nt cret, CallProp low target prog nt cret :=
  callProp_of_cutCalls (BeamcProofs.Top.CutCtxOf.cutCalls_of_checkProgramCut h)

/-! ## One op -/

theorem rtQuiet_inv {s : beamc_core.mach.RtSym} (h : mach_verify.segprod.rt_quiet s = ok true) :
    s = .Yield ∨ s = .GcAlloc ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun := by
  unfold mach_verify.segprod.rt_quiet at h
  cases s <;> simp at h ⊢

theorem quietCallee_inv {nt : Slice Bool} {f : Std.U32}
    (h : mach_verify.segprod.quiet_callee nt f = ok true) : nt.val[f.val]? = some true := by
  unfold mach_verify.segprod.quiet_callee at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have e : UScalar.cast .Usize f = i2 := Result.ok_injective hi2
    have hg := sget h
    rw [← e, u32_usize] at hg
    exact hg
  · simp at h

/-- **A `quiet_op`**: a direct call or tail call goes to a function of `nt`, a runtime call leaves no
exception, and nothing is indirect. -/
theorem quietOp_inv {op : beamc_core.mach.MachOp} {nt : Slice Bool}
    (h : mach_verify.segprod.quiet_op op nt = ok true) :
    (∀ f n, op = .CallFunc f n → nt.val[f.val]? = some true) ∧
    (∀ f, op = .TailJmpFunc f → nt.val[f.val]? = some true) ∧
    (∀ s n, op = .CallRt s n → mach_verify.segprod.rt_quiet s = ok true) ∧
    (∀ r n, op ≠ .CallInd r n) ∧ ∀ r, op ≠ .TailJmpInd r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro f n rfl; exact quietCallee_inv h
  · rintro f rfl; exact quietCallee_inv h
  · rintro s n rfl; exact h
  · rintro r n rfl
    unfold mach_verify.segprod.quiet_op mach_verify.segprod.plain_op at h
    simp at h
  · rintro r rfl
    unfold mach_verify.segprod.quiet_op mach_verify.segprod.plain_op at h
    simp at h

/-- The arithmetic check follows no `CallFunc`. -/
private theorem arithChecked_callFunc {ops : Slice beamc_core.mach.MachOp} {labels : Slice Std.Usize} {nb : Std.Usize}
    {cret : Std.U8} {frame : Std.U32} {k : Std.Usize} {f n : Std.U32}
    (hop : ops.val[k.val]? = some (.CallFunc f n)) :
    ¬ mach_verify.segprod.arith_checked ops labels nb cret frame k = ok true := by
  intro h
  unfold mach_verify.segprod.arith_checked at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, em⟩ := sidx_ok _ _ _ hmo
  rw [List.getElem?_eq_getElem hl, ← em] at hop
  cases hop
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold mach_verify.segprod.is_arith_call at hb
  cases Result.ok_injective hb
  simp at h

private theorem isPackedApply_inv {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.is_packed_apply op = ok true) :
    ∃ f n, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧ op = .CallFunc f n := by
  unfold mach_verify.segprod.is_packed_apply at h
  cases op <;> simp at h
  rename_i f n
  obtain ⟨f0, hf0, h⟩ := (bind_eq_ok _ _ _).mp h
  have : f = f0 := by simpa using Result.ok_injective h
  subst this
  exact ⟨f, n, hf0, rfl⟩

private theorem isCallIndReg_inv {op : beamc_core.mach.MachOp} {r : Std.U8}
    (h : mach_verify.segprod.is_call_ind_reg op r = ok true) :
    ∃ n, op = .CallInd r n := by
  unfold mach_verify.segprod.is_call_ind_reg at h
  cases op <;> simp at h
  rename_i r' n
  exact ⟨n, by rw [h]⟩

private theorem isCmpZero_inv {op : beamc_core.mach.MachOp} {r : Std.U8}
    (h : mach_verify.segprod.is_cmp_zero op r = ok true) :
    op = .CmpRI r 0#i32 := by
  unfold mach_verify.segprod.is_cmp_zero at h
  cases op <;> simp at h
  rw [h.1, h.2]

private theorem boundLabel_inv {op : beamc_core.mach.MachOp} {l : Std.U32}
    (h : mach_verify.segprod.bound_label op = ok l) (hne : l ≠ opt_verify.seg.NONE) :
    op = .Label l := by
  unfold mach_verify.segprod.bound_label at h
  cases op <;> (try (simp at h; exact (hne h.symm).elim))
  simp at h; rw [h]

private theorem eqTarget_ne_none {op : beamc_core.mach.MachOp} {l : Std.U32}
    (h : mach_verify.segprod.eq_target op = ok l) (hne : l ≠ opt_verify.seg.NONE) :
    op = .Jcc .Eq l := by
  unfold mach_verify.segprod.eq_target at h
  cases op
  case Jcc c m =>
    dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      rw [e] at hb
      rw [BeamcProofs.CertCheck.SegprodSound.cond_eq_true hb, Result.ok_injective h]
    · exact absurd (Result.ok_injective h).symm hne
  all_goals exact absurd (Result.ok_injective h).symm hne

/-- **An accepted Option B cold trampoline** (`tramp_shape_at`). -/
theorem trampShapeAt_inv {ops : Slice beamc_core.mach.MachOp} {labels : Slice Std.Usize}
    {r0 cret : Std.U8} {pos : Std.Usize}
    (h : mach_verify.segprod.tramp_shape_at ops labels r0 cret pos = ok true) :
    ∃ (f n n_ind : Std.U32) (l_rerr l_chk target : Std.U32),
      mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f ∧
      ops.val[pos.val]? = some (.CallFunc f n) ∧
      ops.val[pos.val + 1]? = some (.CmpRI cret 0#i32) ∧
      ops.val[pos.val + 2]? = some (.Jcc .Eq l_rerr) ∧
      ops.val[pos.val + 3]? = some (.CallInd cret n_ind) ∧
      ops.val[pos.val + 4]? = some (.Label l_chk) ∧
      (∃ op5, ops.val[pos.val + 5]? = some op5 ∧
        mach_verify.segprod.is_cmp_value op5 r0 abi.TERM_THE_NON_VALUE = ok true) ∧
      ops.val[pos.val + 6]? = some (.Jcc .Eq target) ∧
      mach_verify.segprod.not_prop ops labels cret target = ok true := by
  unfold mach_verify.segprod.tramp_shape_at at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  by_cases hge : i6 ≥ Slice.len ops
  · rw [if_pos hge] at h
    cases Result.ok_injective h
  rw [if_neg hge] at h
  obtain ⟨mo0, hmo0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b0 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨f, n, hf, en⟩ := isPackedApply_inv hb0
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  have e1 := isCmpZero_inv hb1
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l_rerr, hl_rerr, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hne_rerr : l_rerr = opt_verify.seg.NONE
  · rw [if_pos hne_rerr] at h; cases Result.ok_injective h
  rw [if_neg hne_rerr] at h
  have e2 := eqTarget_ne_none hl_rerr hne_rerr
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b2 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨n_ind, e3⟩ := isCallIndReg_inv hb2
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨l_chk, hl_chk, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hne_chk : l_chk = opt_verify.seg.NONE
  · rw [if_pos hne_chk] at h; cases Result.ok_injective h
  rw [if_neg hne_chk] at h
  have e4 := boundLabel_inv hl_chk hne_chk
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, hmo5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b3 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨mo6, hmo6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨target, htarget, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hne_tgt : target = opt_verify.seg.NONE
  · rw [if_pos hne_tgt] at h; cases Result.ok_injective h
  rw [if_neg hne_tgt] at h
  have e6 := eqTarget_ne_none htarget hne_tgt
  obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b4 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  have add_val' : ∀ {a b c : Std.Usize}, a + b = ok c → c.val = a.val + b.val := by
    intro a b c hab
    have e := UScalar.add_equiv a b
    rw [hab] at e
    exact e.2.1
  refine ⟨f, n, n_ind, l_rerr, l_chk, target,
    hf,
    by rw [sget hmo0, en],
    by rw [show pos.val + 1 = i1.val from (add_val' hi1).symm, sget hmo1, e1],
    by rw [show pos.val + 2 = i2.val from (add_val' hi2).symm, sget hmo2, e2],
    by rw [show pos.val + 3 = i3.val from (add_val' hi3).symm, sget hmo3, e3],
    by rw [show pos.val + 4 = i4.val from (add_val' hi4).symm, sget hmo4, e4],
    ⟨mo5, by rw [show pos.val + 5 = i5.val from (add_val' hi5).symm, sget hmo5], hb3⟩,
    by rw [show pos.val + 6 = i6.val from (add_val' hi6).symm, sget hmo6, e6],
    hb4⟩

/-- The cold-block jump from `l_rerr` to `l_chk` checked by `tramp_shape_at`. -/
theorem trampShapeAt_rerr {ops : Slice beamc_core.mach.MachOp} {labels : Slice Std.Usize}
    {r0 cret : Std.U8} {pos : Std.Usize} {l_rerr l_chk : Std.U32}
    (h : mach_verify.segprod.tramp_shape_at ops labels r0 cret pos = ok true)
    (he2 : ops.val[pos.val + 2]? = some (.Jcc .Eq l_rerr))
    (he4 : ops.val[pos.val + 4]? = some (.Label l_chk)) :
    ∃ (atPos : Usize), labels.val[l_rerr.val]? = some atPos ∧ atPos.val + 2 < ops.val.length ∧
      (∃ op7, ops.val[atPos.val + 1]? = some op7 ∧
        mach_verify.segprod.is_mov_value op7 r0 abi.TERM_THE_NON_VALUE = ok true) ∧
      ops.val[atPos.val + 2]? = some (.Jmp l_chk) := by
  unfold mach_verify.segprod.tramp_shape_at at h
  obtain ⟨i6, hi6, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  by_cases hge : i6 ≥ Slice.len ops
  · rw [if_pos hge] at h; cases Result.ok_injective h
  rw [if_neg hge] at h
  obtain ⟨mo0, hmo0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b0 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lr, hlr, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hne_r : lr = opt_verify.seg.NONE
  · rw [if_pos hne_r] at h; cases Result.ok_injective h
  rw [if_neg hne_r] at h
  have add_val' : ∀ {a b c : Std.Usize}, a + b = ok c → c.val = a.val + b.val := by
    intro a b c hab
    have e := UScalar.add_equiv a b
    rw [hab] at e
    exact e.2.1
  have e2 := eqTarget_ne_none hlr hne_r
  have hlr_eq : lr = l_rerr := by
    have := he2
    rw [show pos.val + 2 = i2.val from (add_val' hi2).symm, sget hmo2, e2] at this
    exact (beamc_core.mach.MachOp.Jcc.inj (Option.some.inj this)).2
  rw [hlr_eq] at h hne_r
  obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo3, hmo3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b2 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i4, hi4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo4, hmo4, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨lc, hlc, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hne_c : lc = opt_verify.seg.NONE
  · rw [if_pos hne_c] at h; cases Result.ok_injective h
  rw [if_neg hne_c] at h
  have e4 := boundLabel_inv hlc hne_c
  have hlc_eq : lc = l_chk := by
    have := he4
    rw [show pos.val + 4 = i4.val from (add_val' hi4).symm, sget hmo4, e4] at this
    exact beamc_core.mach.MachOp.Label.inj (Option.some.inj this)
  rw [hlc_eq] at h hne_c
  obtain ⟨i5, hi5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo5, hmo5, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b3 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨mo6, hmo6, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨tgt, htgt, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hne_t : tgt = opt_verify.seg.NONE
  · rw [if_pos hne_t] at h; cases Result.ok_injective h
  rw [if_neg hne_t] at h
  obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b4 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨i7, hi7, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hge7 : i7 ≥ Slice.len labels
  · rw [if_pos hge7] at h; cases Result.ok_injective h
  rw [if_neg hge7] at h
  obtain ⟨i9, hi9, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨atPos, hatPos, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hge10 : atPos ≥ Slice.len ops
  · rw [if_pos hge10] at h; cases Result.ok_injective h
  rw [if_neg hge10] at h
  obtain ⟨i11, hi11, h⟩ := (bind_eq_ok _ _ _).mp h
  by_cases hge11 : i11 ≥ Slice.len ops
  · rw [if_pos hge11] at h; cases Result.ok_injective h
  rw [if_neg hge11] at h
  obtain ⟨i13, hi13, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo7, hmo7, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b5, hb5, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b5 with
  | false => rw [if_neg (by decide)] at h; cases Result.ok_injective h
  | true =>
  rw [if_pos rfl] at h
  obtain ⟨mo8, hmo8, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i14, hi14, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi14_eq : i14 = l_chk := by simpa using Result.ok_injective h
  have hi9v : i9.val = l_rerr.val := by
    have e := Result.ok_injective hi9; subst e
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hlt11 : i11.val < ops.val.length := by
    have : ¬ i11.val ≥ ops.val.length := hge11
    omega
  have hjmp : mo8 = .Jmp l_chk := by
    cases mo8 with
    | Jmp l =>
      have e : l = i14 := Result.ok_injective (by simpa [mach_verify.segprod.jmp_target] using hi14)
      exact congrArg beamc_core.mach.MachOp.Jmp (e.trans hi14_eq)
    | _ =>
      have e : opt_verify.seg.NONE = i14 := Result.ok_injective (by simpa [mach_verify.segprod.jmp_target] using hi14)
      exact (hne_c (e.trans hi14_eq).symm).elim
  refine ⟨atPos, by rw [← hi9v, sget hatPos], by rw [show atPos.val + 2 = i11.val from (add_val' hi11).symm]; exact hlt11,
    ⟨mo7, by rw [show atPos.val + 1 = i13.val from (add_val' hi13).symm, sget hmo7], hb5⟩,
    by rw [show atPos.val + 2 = i11.val from (add_val' hi11).symm, sget hmo8, hjmp]⟩

/-- **A direct call that passes**: the callee is in `nt`, the answer is returned as it is, the folded check
follows, the function's own does, or it sits in an Option B cold trampoline (`tramp_checked`). -/
theorem callFunc_inv {low : BeamcCore.Mach.lower_rt.LowProgram} {nt : Slice Bool}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : Slice Std.Usize} {nb : Std.Usize}
    {arg1 arg2 r0 cret : Std.U8} {frame : Std.U32} {k : Std.Usize} {f n : Std.U32}
    (h : mach_verify.segprod.call_checked low nt mf labels nb arg1 arg2 r0 cret frame k = ok true)
    (hop : mf.ops.val[k.val]? = some (.CallFunc f n)) :
    nt.val[f.val]? = some true ∨ mach_verify.segprod.returned_as_is (alloc.vec.Vec.deref mf.ops) frame k = ok true ∨
      (∃ v, mach_verify.segprod.exc_value (.CallFunc f n) = ok (some v) ∧
        mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) labels nb cret frame v k = ok true) ∨
      mach_verify.segprod.own_checked (alloc.vec.Vec.deref mf.ops) labels cret k = ok true ∨
      mach_verify.segprod.tramp_checked (alloc.vec.Vec.deref mf.ops) labels r0 cret k = ok true := by
  unfold mach_verify.segprod.call_checked at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, em⟩ := vidx_ok _ _ _ hmo
  have hop' := hop
  rw [List.getElem?_eq_getElem hl, ← em] at hop
  cases hop
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hb0
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    unfold mach_verify.segprod.exc_value at ho
    dsimp only at ho
    obtain ⟨i, -, ho⟩ := (bind_eq_ok _ _ _).mp ho
    split at ho <;> simp at ho
  | some v =>
    dsimp only at h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      rw [e] at hb
      exact .inl ((quietOp_inv hb).1 f n rfl)
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      rw [e] at hb1
      exact .inr (.inl hb1)
    obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · unfold mach_verify.segprod.exc_checked at h
      obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i e
        rw [e] at hb3
        exact .inr (.inr (.inl ⟨v, ho, hb3⟩))
      · obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · rename_i e
          rw [e] at hb4
          exact .inr (.inr (.inr (.inl hb4)))
        · obtain ⟨b5, hb5, h⟩ := (bind_eq_ok _ _ _).mp h
          split at h
          · rename_i e
            rw [e] at hb5
            exact absurd hb5 (arithChecked_callFunc (by rw [deref_val]; exact hop'))
          · exact .inr (.inr (.inr (.inr h)))
    · simp at h

/-- **A `send` that passes**: the folded check against the non-value follows. -/
theorem send_inv {low : BeamcCore.Mach.lower_rt.LowProgram} {nt : Slice Bool}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : Slice Std.Usize} {nb : Std.Usize}
    {arg1 arg2 r0 cret : Std.U8} {frame : Std.U32} {k : Std.Usize} {n : Std.U32}
    (h : mach_verify.segprod.call_checked low nt mf labels nb arg1 arg2 r0 cret frame k = ok true)
    (hop : mf.ops.val[k.val]? = some (.CallRt .Send n)) :
    mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) labels nb cret frame abi.TERM_THE_NON_VALUE k = ok true := by
  unfold mach_verify.segprod.call_checked at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, em⟩ := vidx_ok _ _ _ hmo
  have e : mf.ops.val[k.val]? = some mo := by rw [List.getElem?_eq_getElem hl, ← em]
  rw [hop] at e
  cases e
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hb0
  have hv : mach_verify.segprod.exc_value (.CallRt .Send n) = ok (some abi.TERM_THE_NON_VALUE) := by
    simp [mach_verify.segprod.exc_value, mach_verify.segprod.rt_quiet]
  have hq : mach_verify.segprod.quiet_op (.CallRt .Send n) nt = ok false := by
    simp [mach_verify.segprod.quiet_op, mach_verify.segprod.rt_quiet]
  have hats : Slice.index_usize (alloc.vec.Vec.deref mf.ops) k = ok (.CallRt .Send n) := by
    unfold Slice.index_usize
    rw [show (alloc.vec.Vec.deref mf.ops)[k]? = (alloc.vec.Vec.deref mf.ops).val[k.val]? from rfl,
      deref_val, hop]
  have hr : mach_verify.segprod.returned_as_is (alloc.vec.Vec.deref mf.ops) frame k = ok false := by
    unfold mach_verify.segprod.returned_as_is
    simp [hats, mach_verify.segprod.is_bif_direct]
  change (if false = true then _ else _) = _ at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [hv] at h
  simp only [bind_ok, hq, hr, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · simp at h
  unfold mach_verify.segprod.exc_checked at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b1 with
  | true => exact hb1
  | false =>
    unfold mach_verify.segprod.own_checked mach_verify.segprod.arith_checked at h
    simp [hats, mach_verify.segprod.is_bif_direct, mach_verify.segprod.is_compiled_call,
      mach_verify.segprod.is_arith_call, mach_verify.segprod.tramp_checked] at h
    obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
    cases b2 with
    | true =>
      obtain ⟨_, _, _, _, _, _, -, h0, -⟩ := trampShapeAt_inv hb2
      rw [deref_val, hop] at h0
      cases h0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, _, _, _, _, -, -, -, -, h3, -⟩ := trampShapeAt_inv h
        have hi3 : i.val + 3 = k.val := by
          have e1 := UScalar.sub_equiv k 3#usize
          rw [hi] at e1
          exact e1.2.1.symm
        rw [hi3, deref_val, hop] at h3
        cases h3
      · simp at h

/-- From op `a` the function leaves with the return register as it is. -/
def Leaves (ops : List beamc_core.mach.MachOp) (frame : Std.U32) (a : Nat) : Prop :=
  (frame = 0#u32 ∧ ops[a]? = some .Ret) ∨
    (frame ≠ 0#u32 ∧ ops[a]? = some (.FrameExit frame) ∧ ops[a + 1]? = some .Ret)

private theorem isRet_inv {op : beamc_core.mach.MachOp} (h : mach_verify.segprod.is_ret op = ok true) :
    op = .Ret := by
  unfold mach_verify.segprod.is_ret at h
  cases op <;> simp at h ⊢

private theorem isExitOf_inv {op : beamc_core.mach.MachOp} {fr : Std.U32}
    (h : mach_verify.segprod.is_exit_of op fr = ok true) : op = .FrameExit fr := by
  unfold mach_verify.segprod.is_exit_of at h
  cases op <;> simp at h ⊢
  exact h

private theorem isLabelOp_inv {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.is_label_op op = ok true) : ∃ l, op = .Label l := by
  unfold mach_verify.segprod.is_label_op at h
  cases op <;> simp at h ⊢

private theorem add_val {a b c : Std.Usize} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this
  simp at this
  simpa using this.2.1

theorem leavesAt_inv {ops : Slice beamc_core.mach.MachOp} {frame : Std.U32} {a : Std.Usize}
    (h : mach_verify.segprod.leaves_at ops frame a = ok true) : Leaves ops.val frame a.val := by
  unfold mach_verify.segprod.leaves_at at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [isRet_inv h] at hmo
      exact .inl ⟨h0, sget hmo⟩
    · simp at h
  · rename_i h0
    dsimp only at h
    split at h
    · simp at h
    obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · simp at h
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      rw [e] at hb
      obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
      rw [isExitOf_inv hb] at hmo
      rw [isRet_inv h] at hmo1
      have e1 := sget hmo1
      rw [add1_ok _ _ hi1] at e1
      exact .inr ⟨h0, sget hmo, e1⟩
    · simp at h

private theorem isBifDirect_inv {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.is_bif_direct op = ok true) :
    ∃ f n, op = .CallFunc f n ∧ mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f := by
  unfold mach_verify.segprod.is_bif_direct at h
  cases op with
  | CallFunc f n =>
    dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
    have e : f = i := of_decide_eq_true (Result.ok_injective h)
    exact ⟨f, n, rfl, by rw [e]; exact hi⟩
  | _ => simp at h

/-- **Returned as it is**: the call at `k` is `call_bif_direct`, and after at most one label the function
leaves. -/
theorem returnedAsIs_inv {ops : Slice beamc_core.mach.MachOp} {frame : Std.U32} {k : Std.Usize}
    (h : mach_verify.segprod.returned_as_is ops frame k = ok true) :
    (∃ f n, ops.val[k.val]? = some (.CallFunc f n) ∧ mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f) ∧
    (Leaves ops.val frame (k.val + 1) ∨
      ((∃ l, ops.val[k.val + 1]? = some (.Label l)) ∧ Leaves ops.val frame (k.val + 2))) := by
  unfold mach_verify.segprod.returned_as_is at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb
    refine ⟨?_, ?_⟩
    · obtain ⟨f, n, em, hf⟩ := isBifDirect_inv hb
      exact ⟨f, n, by rw [sget hmo, em], hf⟩
    · obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      dsimp only at h
      split at h
      · simp at h
      obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i e1
        rw [e1] at hb1
        obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨l, el⟩ := isLabelOp_inv hb1
        have hl := sget hmo1
        rw [add1_ok _ _ hi, el] at hl
        have hv := leavesAt_inv h
        rw [add_val hi2] at hv
        exact .inr ⟨⟨l, hl⟩, hv⟩
      · have hv := leavesAt_inv h
        rw [add1_ok _ _ hi] at hv
        exact .inl hv
  · simp at h

/-- **The check follows**: `CmpRI cret, _` right after the call, then a branch whose `Eq` target passes
`prop_at`. -/
theorem checkFollows_inv {ops : Slice beamc_core.mach.MachOp} {labels : Slice Std.Usize} {nb : Std.Usize}
    {cret : Std.U8} {frame : Std.U32} {v : Std.U64} {k : Std.Usize}
    (h : mach_verify.segprod.check_follows ops labels nb cret frame v k = ok true) :
    ∃ op1 op2 l, ops.val[k.val + 1]? = some op1 ∧ ops.val[k.val + 2]? = some op2 ∧
      mach_verify.segprod.is_cmp_value op1 cret v = ok true ∧ mach_verify.segprod.eq_target op2 = ok l ∧
      mach_verify.segprod.prop_at ops labels nb cret frame l = ok true := by
  unfold mach_verify.segprod.check_follows at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := sget hmo
    rw [add1_ok _ _ hi2] at e1
    have e2 := sget hmo1
    rw [add_val hi] at e2
    exact ⟨mo, mo1, l, e1, e2, hb, hl, h⟩
  · simp at h

/-- **An exception check follows**, to any label: `CmpRI cret, THE_NON_VALUE` right after the call, then an
`Eq` branch. -/
theorem ownCheckAt_inv {ops : Slice beamc_core.mach.MachOp} {cret : Std.U8} {k : Std.Usize}
    (h : mach_verify.segprod.own_check_at ops cret k = ok true) :
    ∃ op1 op2 l, ops.val[k.val + 1]? = some op1 ∧ ops.val[k.val + 2]? = some op2 ∧
      mach_verify.segprod.is_cmp_value op1 cret abi.TERM_THE_NON_VALUE = ok true ∧
      mach_verify.segprod.eq_target op2 = ok l ∧ l ≠ ssa_sym.sym.NONE := by
  unfold mach_verify.segprod.own_check_at at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  dsimp only at h
  split at h
  · simp at h
  obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb
    obtain ⟨mo1, hmo1, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨l, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e1 := sget hmo
    rw [add1_ok _ _ hi2] at e1
    have e2 := sget hmo1
    rw [add_val hi] at e2
    have hN : opt_verify.seg.NONE = ssa_sym.sym.NONE := by
      unfold opt_verify.seg.NONE ssa_sym.sym.NONE; rfl
    exact ⟨mo, mo1, l, e1, e2, hb, hl, by rw [← hN]; simpa using Result.ok_injective h⟩
  · simp at h

/-- `is_compiled_call` accepts only a compiled `CallFunc` (below `0xFFFF_FF00`). -/
private theorem isCompiledCall_inv {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.is_compiled_call op = ok true) :
    ∃ f n, op = .CallFunc f n ∧ f.val < 4294967040 := by
  unfold mach_verify.segprod.is_compiled_call at h
  cases op <;> simp at h
  case CallFunc f n =>
    exact ⟨f, n, rfl, by scalar_tac⟩

/-- **The function's own check follows**: the call at `k` is `call_bif_direct` or a compiled `CallFunc`,
then the check, whose `Eq` target passes `not_prop`: the producer does not fold it. -/
theorem ownChecked_inv {ops : Slice beamc_core.mach.MachOp} {labels : Slice Std.Usize} {cret : Std.U8}
    {k : Std.Usize} (h : mach_verify.segprod.own_checked ops labels cret k = ok true) :
    (∃ f n, ops.val[k.val]? = some (.CallFunc f n) ∧
      (mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f ∨ f.val < 4294967040)) ∧
    ∃ op1 op2 l, ops.val[k.val + 1]? = some op1 ∧ ops.val[k.val + 2]? = some op2 ∧
      mach_verify.segprod.is_cmp_value op1 cret abi.TERM_THE_NON_VALUE = ok true ∧
      mach_verify.segprod.eq_target op2 = ok l ∧ l ≠ ssa_sym.sym.NONE ∧
      mach_verify.segprod.not_prop ops labels cret l = ok true := by
  unfold mach_verify.segprod.own_checked at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb
    obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e1
      rw [e1] at hb1
      obtain ⟨op1, op2, l, h1, h2, hc, hl, hn⟩ := ownCheckAt_inv hb1
      obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨l', hl', h⟩ := (bind_eq_ok _ _ _).mp h
      have e2 := sget hmo2
      rw [add_val hi] at e2
      cases h2.symm.trans e2
      rw [hl] at hl'
      cases Result.ok_injective hl'
      obtain ⟨f, n, em, hf⟩ := isBifDirect_inv hb
      exact ⟨⟨f, n, by rw [sget hmo, em], .inl hf⟩, op1, op2, l, h1, h2, hc, hl, hn, h⟩
    · simp at h
  · obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e1
      rw [e1] at hb1
      obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i e2
        rw [e2] at hb2
        obtain ⟨op1, op2, l, h1, h2, hc, hl, hn⟩ := ownCheckAt_inv hb2
        obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨mo2, hmo2, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨l', hl', h⟩ := (bind_eq_ok _ _ _).mp h
        have e3 := sget hmo2
        rw [add_val hi] at e3
        cases h2.symm.trans e3
        rw [hl] at hl'
        cases Result.ok_injective hl'
        obtain ⟨f, n, em, hf⟩ := isCompiledCall_inv hb1
        exact ⟨⟨f, n, by rw [sget hmo, em], .inr hf⟩, op1, op2, l, h1, h2, hc, hl, hn, h⟩
      · simp at h
    · simp at h

/-- **A call through an address, or a dynamic apply's resolver, that passes** has the folded check after it,
or sits in an Option B cold trampoline (`tramp_checked`). -/
theorem indirect_inv {low : BeamcCore.Mach.lower_rt.LowProgram} {nt : Slice Bool}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : Slice Std.Usize} {nb : Std.Usize}
    {arg1 arg2 r0 cret : Std.U8} {frame : Std.U32} {k : Std.Usize} {op : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.call_checked low nt mf labels nb arg1 arg2 r0 cret frame k = ok true)
    (hop : mf.ops.val[k.val]? = some op)
    (hc : (∃ r n, op = .CallInd r n) ∨ (∃ n, op = .CallRt .ApplyMfa n) ∨ ∃ n, op = .CallRt .ApplyFun n) :
    (∃ v, mach_verify.segprod.exc_value op = ok (some v) ∧
      mach_verify.segprod.check_follows (alloc.vec.Vec.deref mf.ops) labels nb cret frame v k = ok true) ∨
      mach_verify.segprod.tramp_checked (alloc.vec.Vec.deref mf.ops) labels r0 cret k = ok true := by
  unfold mach_verify.segprod.call_checked at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, em⟩ := vidx_ok _ _ _ hmo
  have e : mf.ops.val[k.val]? = some mo := by rw [List.getElem?_eq_getElem hl, ← em]
  rw [hop] at e
  cases e
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  have hb0f : b0 = false := by
    rcases hc with ⟨r, n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> exact (Result.ok_injective hb0).symm
  subst hb0f
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨v, rfl⟩ : ∃ v, o = some v := by
    unfold mach_verify.segprod.exc_value at ho
    rcases hc with ⟨r, n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> exact ⟨_, (Result.ok_injective ho).symm⟩
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb
    exfalso
    rcases hc with ⟨r, n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact (quietOp_inv hb).2.2.2.1 r n rfl
    · have q := (quietOp_inv hb).2.2.1 _ n rfl
      unfold mach_verify.segprod.rt_quiet at q
      cases Result.ok_injective q
    · have q := (quietOp_inv hb).2.2.1 _ n rfl
      unfold mach_verify.segprod.rt_quiet at q
      cases Result.ok_injective q
  -- the ways that are a direct builtin call's
  have nd : ∀ f n, mf.ops.val[k.val]? ≠ some (.CallFunc f n) := by
    intro f n e
    rw [hop] at e
    rcases hc with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases e
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb1
    obtain ⟨⟨f, n, e, -⟩, -⟩ := returnedAsIs_inv hb1
    exact (nd f n (by rw [← deref_val]; exact e)).elim
  obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · unfold mach_verify.segprod.exc_checked at h
    obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · rename_i e
      rw [e] at hb3
      exact .inl ⟨v, ho, hb3⟩
    · obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · rename_i e
        rw [e] at hb4
        obtain ⟨⟨f, n, e, -⟩, -⟩ := ownChecked_inv hb4
        exact (nd f n (by rw [← deref_val]; exact e)).elim
      · obtain ⟨b4a, hb4a, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · rename_i e
          rw [e] at hb4a
          unfold mach_verify.segprod.arith_checked at hb4a
          obtain ⟨mo, hmo, hb4a⟩ := (bind_eq_ok _ _ _).mp hb4a
          have hmo' : mf.ops.val[k.val]? = some mo := by
            have := sget hmo
            rw [deref_val] at this
            exact this
          have heq_mo : mo = op := Option.some.inj (hmo'.symm.trans hop)
          subst heq_mo
          obtain ⟨b5, hb5, hb4a⟩ := (bind_eq_ok _ _ _).mp hb4a
          rcases hc with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            (have hb5f : b5 = false := by
               simp only [mach_verify.segprod.is_arith_call] at hb5
               exact (Result.ok_injective hb5).symm
             subst hb5f
             exact absurd (Result.ok_injective hb4a) (by simp))
        · exact .inr h
  · simp at h

private theorem comparedNext_of {ops : Slice beamc_core.mach.MachOp} {cret : Std.U8} {v : Std.U64}
    {k : Std.Usize} {op1 : beamc_core.mach.MachOp} {b : Bool} (h1 : ops.val[k.val + 1]? = some op1)
    (hc : mach_verify.segprod.is_cmp_value op1 cret v = ok true)
    (h : mach_verify.segprod.compared_next ops cret v k = ok b) : b = true := by
  unfold mach_verify.segprod.compared_next at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi' := add1_ok _ _ hi
  dsimp only at h
  split at h
  · rename_i hge
    have hlt := (List.getElem?_eq_some_iff.mp h1).1
    have hle : (Slice.len ops).val ≤ i.val := hge
    rw [slen_val] at hle
    omega
  · obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := sget hmo
    rw [hi', h1] at e
    cases e
    rw [hc] at h
    exact (Result.ok_injective h).symm

/-- **An answer compared with the exception value is one term**, whichever arm the call passed by. The
producer folds that comparison (T11) for every callee, and a result of another type can be the word
with nothing raised. -/
theorem callFunc_compared {low : BeamcCore.Mach.lower_rt.LowProgram} {nt : Slice Bool}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : Slice Std.Usize} {nb : Std.Usize} {arg1 arg2 r0 cret : Std.U8}
    {frame : Std.U32} {k : Std.Usize} {f n : Std.U32} {v : Std.U64} {op1 : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.call_checked low nt mf labels nb arg1 arg2 r0 cret frame k = ok true)
    (hop : mf.ops.val[k.val]? = some (.CallFunc f n))
    (hv : mach_verify.segprod.exc_value (.CallFunc f n) = ok (some v))
    (h1 : mf.ops.val[k.val + 1]? = some op1)
    (hc : mach_verify.segprod.is_cmp_value op1 cret v = ok true) :
    mach_verify.segprod.term_result low (.CallFunc f n) = ok true := by
  have hat : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops k =
      ok (.CallFunc f n) := by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, hop]
  unfold mach_verify.segprod.call_checked at h
  obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hl, em⟩ := vidx_ok _ _ _ hmo
  have e : mf.ops.val[k.val]? = some mo := by rw [List.getElem?_eq_getElem hl, ← em]
  rw [hop] at e
  cases e
  obtain ⟨b0, hb0, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective hb0
  obtain ⟨o, ho, h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hv] at ho
  cases Result.ok_injective ho
  dsimp only at h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · exact h
    · rename_i hn
      exact absurd (comparedNext_of (by rw [deref_val]; exact h1) hc hb1) hn
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb1
    obtain ⟨-, hl⟩ := returnedAsIs_inv hb1
    unfold Leaves at hl
    exfalso
    rcases hl with (⟨-, hr⟩ | ⟨-, hr, -⟩) | ⟨⟨l, hr⟩, -⟩ <;>
      · rw [deref_val, h1] at hr
        cases hr
        unfold mach_verify.segprod.is_cmp_value at hc
        simp at hc
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i e
    rw [e] at hb2
    exact hb2
  · simp at h

private theorem eqTerm {t : BeamcCore.Opt.ssa.ValType}
    (h : ssa.ValType.Insts.CoreCmpPartialEqValType.eq t BeamcCore.Opt.ssa.ValType.Term = ok true) :
    t = BeamcCore.Opt.ssa.ValType.Term := by
  cases t
  case Term => rfl
  all_goals
    exfalso
    revert h
    simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, read_discriminant,
      BeamcCore.Opt.ssa.ValType.read_discriminant] <;> decide

private theorem oneTerm_eq {tys : Slice BeamcCore.Opt.ssa.ValType}
    (h : mach_verify.segprod.one_term tys = ok true) : tys.val = [BeamcCore.Opt.ssa.ValType.Term] := by
  unfold mach_verify.segprod.one_term at h
  dsimp only at h
  split at h
  · rename_i hl
    have hl1 : tys.val.length = 1 := by
      have e := slen_val tys
      rw [hl] at e
      simpa using e.symm
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hl1
    obtain ⟨vt, hvt, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := sget hvt
    rw [ht] at e
    have e' : t = vt := by simpa using e
    rw [ht, e', eqTerm h]
  · simp at h

/-- `term_result` accepting a call of a function of the program: it returns one term. (A thunk is not in
`low.functions`, and `term_result` says nothing of it.) -/
theorem termResult_ret {low : BeamcCore.Mach.lower_rt.LowProgram} {f n : Std.U32}
    (h : mach_verify.segprod.term_result low (.CallFunc f n) = ok true)
    {lf : BeamcCore.Mach.lower_rt.LowFunction} (hf : low.functions.val[f.val]? = some lf) :
    lf.ssa.ret_types.val = [BeamcCore.Opt.ssa.ValType.Term] := by
  unfold mach_verify.segprod.term_result at h
  dsimp only at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have ei : i.val = f.val := by
    have e := Result.ok_injective (show lift (UScalar.cast .Usize f) = ok i from hi)
    rw [← e, u32_usize]
  have hlt : f.val < low.functions.val.length := (List.getElem?_eq_some_iff.mp hf).1
  try dsimp only at h
  split at h
  · obtain ⟨j, hj, h⟩ := (bind_eq_ok _ _ _).mp h
    have ej : j.val = f.val := by
      have e := Result.ok_injective (show lift (UScalar.cast .Usize f) = ok j from hj)
      rw [← e, u32_usize]
    obtain ⟨lf', hlf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hin, e⟩ := vidx_ok _ _ _ hlf
    have e2 : low.functions.val[j.val]? = some lf' := by
      rw [List.getElem?_eq_getElem hin, e]
    rw [ej, hf] at e2
    cases e2
    rw [← deref_val]
    exact oneTerm_eq h
  · rename_i hn
    exact absurd (lt_vlen.mpr (by rw [ei]; exact hlt)) hn

/-- `callFunc_compared` for a callee of the program, on its type: it returns one term. -/
theorem callFunc_compared_ret {low : BeamcCore.Mach.lower_rt.LowProgram} {nt : Slice Bool}
    {mf : BeamcCore.Mach.mach.PhysMachFunction} {labels : Slice Std.Usize} {nb : Std.Usize} {arg1 arg2 r0 cret : Std.U8}
    {frame : Std.U32} {k : Std.Usize} {f n : Std.U32} {v : Std.U64} {op1 : beamc_core.mach.MachOp}
    (h : mach_verify.segprod.call_checked low nt mf labels nb arg1 arg2 r0 cret frame k = ok true)
    (hop : mf.ops.val[k.val]? = some (.CallFunc f n))
    (hv : mach_verify.segprod.exc_value (.CallFunc f n) = ok (some v))
    (h1 : mf.ops.val[k.val + 1]? = some op1)
    (hc : mach_verify.segprod.is_cmp_value op1 cret v = ok true) :
    ∀ lf, low.functions.val[f.val]? = some lf →
      lf.ssa.ret_types.val = [BeamcCore.Opt.ssa.ValType.Term] :=
  fun _ hf => termResult_ret (callFunc_compared h hop hv h1 hc) hf

end BeamcProofs.Top.CutCallProp
