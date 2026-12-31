import BeamcProofs.CertCheck.CutShape
import BeamcProofs.CertCheck.BarrierRow

/-! # The cut walk interface: the target walk's cursor follows the path's arm run (LV, CUT-SWITCH)

`iter_cursor`: one continuing iteration of the extracted target walk
(`certcheck_mach.next_event_loop.body`) from a running state whose cursor `(step, choice)` starts
an `ArmRun` of the path's remaining arms (`CurRun`) visits the run's head step and leaves the
cursor at the start of the run's tail, or stops at an event:

* `Stutter` / `Join` / an infallible `Float` (silent, still running), `Gc`, a fallible `Float`'s
  arm `0`, a `Branch` (an event, not running): the cursor starts the tail's run;
* a fallible `Float`'s arm `1` (`Fails`): the run ends there, the cursor's step is `NONE`;
* `Barrier` / `End` (an event): the cursor is unchanged (`tgt_event` moves past a barrier). At
  `End` the run requires every arm consumed (`arms = []`): the caller gets that from `path`'s
  `cur.choice = len g_arms` check (`PathRank.path_valid`).

With V2's `cohAt_iter` (`RouteB/Checker/Walk.lean`) this indexes the walk invariant by the trace
position `j` (`cur.step = tr[j].1`, the arms consumed the `choiceAt` prefix). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok)
open BeamcProofs.CertCheck.ArmsReach

/-- The cursor starts an arm run of the remaining arms. -/
def CurRun (s : opt_verify.seg.Segment) (choices : Slice Std.U32) (cur : certcheck_mach.Cursor)
    (tr : List (Nat × Nat)) : Prop :=
  ArmRun s cur.step.val (choices.val.drop cur.choice.val) tr

/-- The events that end a walk call with the cursor past the step. -/
def Moved (ev : certcheck_mach.Ev) : Prop :=
  (∃ a b c, ev = .Branch a b c) ∨ (∃ a b c, ev = .Fails a b c) ∨ ∃ a, ev = .Gc a

/-- The events that end a walk call at the step. -/
def AtStep (cur : certcheck_mach.Cursor) (ev : certcheck_mach.Ev) : Prop :=
  (∃ op imm a, ev = .Barrier cur.step op imm a) ∨ ∃ r, ev = .End cur.step r

theorem drop_head {l : List Std.U32} {k : Nat} {a : Std.U32} {rest : List Std.U32}
    (h : l.drop k = a :: rest) :
    ∃ hk : k < l.length, l[k] = a ∧ l.drop (k + 1) = rest := by
  have hk : k < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  refine ⟨hk, ?_, ?_⟩
  · rw [List.drop_eq_getElem_cons hk] at h
    exact (List.cons.inj h).1
  · rw [List.drop_eq_getElem_cons hk] at h
    exact (List.cons.inj h).2

/-! ## Inverting an arm run at a known step -/

theorem inv_floatPlain {s st arms tr stp} (run : ArmRun s st arms tr)
    (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .Float) (hf : stp.fails = ssa_sym.sym.NONE) :
    ∃ tr', tr = (st, 0) :: tr' ∧ ArmRun s stp.next.val arms tr' := by
  cases run with
  | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | fail hs' _ hf' => rw [hs] at hs'; cases hs'; exact absurd hf hf'
  | pass hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf hf'
  | float hs' _ _ r => rw [hs] at hs'; cases hs'; exact ⟨_, rfl, r⟩
  | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim

theorem inv_floatFail {s st arms tr stp} (run : ArmRun s st arms tr)
    (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .Float) (hf : stp.fails ≠ ssa_sym.sym.NONE) :
    (arms = [1#u32] ∧ tr = [(st, 1)]) ∨
      ∃ rest tr', arms = 0#u32 :: rest ∧ tr = (st, 0) :: tr' ∧ ArmRun s stp.next.val rest tr' := by
  cases run with
  | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | fail => exact .inl ⟨rfl, rfl⟩
  | pass hs' _ _ r => rw [hs] at hs'; cases hs'; exact .inr ⟨_, _, rfl, rfl, r⟩
  | float hs' _ hf' _ => rw [hs] at hs'; cases hs'; exact absurd hf' hf
  | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim

theorem inv_branch {s st arms tr stp c th el} (run : ArmRun s st arms tr)
    (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .Branch c th el) :
    ∃ a rest tr', arms = a :: rest ∧ a.val ≤ 1 ∧ tr = (st, a.val) :: tr' ∧
      ArmRun s (if a.val = 0 then th.val else el.val) rest tr' := by
  cases run with
  | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | branch hs' hk' ha r =>
    rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'; exact ⟨_, _, _, rfl, ha, rfl, r⟩
  | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim

theorem inv_plain {s st arms tr stp} (run : ArmRun s st arms tr)
    (hs : s.steps.val[st]? = some stp) (hk : Plain stp.kind) :
    ∃ tr', tr = (st, 0) :: tr' ∧ ArmRun s stp.next.val arms tr' := by
  cases run with
  | stop hs' hk' => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
  | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
  | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
  | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
  | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk'] at hk; exact hk.elim
  | plain hs' _ r => rw [hs] at hs'; cases hs'; exact ⟨_, rfl, r⟩

theorem inv_end {s st arms tr stp} (run : ArmRun s st arms tr)
    (hs : s.steps.val[st]? = some stp) (hk : stp.kind = .End) :
    arms = [] ∧ tr = [(st, 0)] := by
  cases run with
  | stop => exact ⟨rfl, rfl⟩
  | fail hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | pass hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | float hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | branch hs' hk' _ _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; cases hk'
  | plain hs' hk' _ => rw [hs] at hs'; cases hs'; rw [hk] at hk'; exact hk'.elim

/-- `UScalar.add_equiv`'s simp normal form puts the value equation second (`.2.1`). -/
theorem add1_u32 (k k1 : Std.U32) (h : k + 1#u32 = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#u32
  rw [h] at this; simp at this; simpa using this.2.1

/-- Index `cur.step` of the steps, read through its `Usize` cast. -/
theorem step_at {s : opt_verify.seg.Segment} {cur : certcheck_mach.Cursor} {i2 : Std.Usize}
    {stp : opt_verify.seg.SymStep} (hi2 : lift (UScalar.cast .Usize cur.step) = ok i2)
    (hstp : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice opt_verify.seg.SymStep)
      s.steps i2 = ok stp) : s.steps.val[cur.step.val]? = some stp := by
  have e := Result.ok_injective hi2
  have := ArmsReach.getElem?_of_vidx hstp
  rw [← e] at this; simpa using this

/-- The arm at `cur.choice`, read through its `Usize` cast. -/
theorem arm_at {choices : Slice Std.U32} {cur : certcheck_mach.Cursor} {i7 : Std.Usize}
    {i8 : Std.U32} (hi7 : lift (UScalar.cast .Usize cur.choice) = ok i7)
    (hi8 : Slice.index_usize choices i7 = ok i8) :
    ∃ h : cur.choice.val < choices.val.length, choices.val[cur.choice.val] = i8 := by
  have e := Result.ok_injective hi7
  obtain ⟨hl, rfl⟩ := sidx_ok _ _ _ hi8
  have hv : i7.val = cur.choice.val := by rw [← e]; simp
  exact ⟨hv ▸ hl, by simp [hv]⟩

/-- A branch returning a `Bad` event: `ok_inj` splits the `cont (ar, st, cur, ev, running)` tuple
equation and `.2.2.2.1` is its event component (`ev'`), which `nb` excludes. -/
local macro "bad" h:ident nb:ident : tactic =>
  `(tactic| (ok_inj $h:ident; exact absurd $h:ident.2.2.2.1.symm ($nb:ident $h:ident.2.2.2.2.symm _)))

/-- **The cursor follows the run.** -/
theorem iter_cursor {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState}
    {cur' : certcheck_mach.Cursor} {ev' : certcheck_mach.Ev} {running' : Bool}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', ev', running')))
    (nb : running' = false → ∀ k, ev' ≠ .Bad k) {tr : List (Nat × Nat)} (run : CurRun s choices cur tr) :
    ∃ c tr', tr = (cur.step.val, c) :: tr' ∧
      ((running' = true ∧ CurRun s choices cur' tr') ∨
       (running' = false ∧ Moved ev' ∧
         (CurRun s choices cur' tr' ∨ (tr' = [] ∧ cur'.step = ssa_sym.sym.NONE))) ∨
       (running' = false ∧ cur' = cur ∧ AtStep cur ev' ∧
         (tr' = [] ∨ ∀ stp, s.steps.val[cur.step.val]? = some stp →
           ArmRun s stp.next.val (choices.val.drop cur.choice.val) tr'))) := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · bad h nb
  peel_bind h as i with hi
  split at h
  · bad h nb
  peel_bind h as i2 with hi2
  peel_bind h as stp with hstp
  have hs := step_at hi2 hstp
  unfold CurRun at run ⊢
  split at h
  · -- Float
    rename_i hk
    split at h
    · rename_i hf
      have hf' : stp.fails ≠ ssa_sym.sym.NONE := by simpa using hf
      peel_bind h
      split at h
      · bad h nb
      peel_bind h
      peel_bind h
      split at h
      · bad h nb
      peel_bind h as i7 with hi7
      peel_bind h as i8 with hi8
      peel_bind h as i9 with hi9
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      obtain ⟨hcl, harm⟩ := arm_at hi7 hi8
      have hi9v := add1_u32 _ _ hi9
      split at h
      · bad h nb
      split at h
      · rename_i h1
        ok_inj h
        obtain ⟨-, -, rfl, rfl, rfl⟩ := h
        rcases inv_floatFail run hs hk hf' with ⟨harms, rfl⟩ | ⟨rest, tr', harms, -, -⟩
        · exact ⟨1, [], rfl, .inr (.inl ⟨rfl, .inr (.inl ⟨_, _, _, rfl⟩), .inr ⟨rfl, rfl⟩⟩)⟩
        · obtain ⟨_, ha, -⟩ := drop_head harms
          rw [harm, h1] at ha; cases ha
      · rename_i h1
        peel_bind h as ⟨b, ar2, st2⟩
        try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
        split at h
        · ok_inj h
          obtain ⟨-, -, rfl, rfl, rfl⟩ := h
          rcases inv_floatFail run hs hk hf' with ⟨harms, -⟩ | ⟨rest, tr', harms, rfl, r⟩
          · obtain ⟨_, ha, -⟩ := drop_head harms
            rw [harm] at ha; exact absurd ha h1
          · obtain ⟨_, _, hrest⟩ := drop_head harms
            refine ⟨0, tr', rfl, .inr (.inl ⟨rfl, .inr (.inl ⟨_, _, _, rfl⟩), .inl ?_⟩)⟩
            simp only [hi9v]
            rw [hrest]; exact r
        · bad h nb
    · rename_i hf
      have hf' : stp.fails = ssa_sym.sym.NONE := UScalar.eq_of_val_eq (by simpa using hf)
      peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · ok_inj h
        obtain ⟨-, -, rfl, rfl, rfl⟩ := h
        obtain ⟨tr', rfl, r⟩ := inv_floatPlain run hs hk hf'
        exact ⟨0, tr', rfl, .inl ⟨rfl, r⟩⟩
      · bad h nb
  · -- Stutter
    rename_i hk
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · ok_inj h
      obtain ⟨-, -, rfl, rfl, rfl⟩ := h
      obtain ⟨tr', rfl, r⟩ := inv_plain run hs (by rw [hk]; trivial)
      exact ⟨0, tr', rfl, .inl ⟨rfl, r⟩⟩
    · bad h nb
  · -- Barrier
    rename_i op imm args hk
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · -- `B_BIFCMP` (BIFCMP-FLOAT-NOT-BARRIER): BITMAP-PROVENANCE on its arguments, the writes,
      -- then a new epoch; a `Gc` event
      peel_bind h as ⟨a, ar0, st0⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h as hb
      split at h
      · bad h nb
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · bad h nb
      peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · peel_bind h as carry
        peel_bind h as st2
        peel_bind h as st3
        ok_inj h
        obtain ⟨-, -, rfl, rfl, rfl⟩ := h
        obtain ⟨tr', rfl, r⟩ := inv_plain run hs (by rw [hk]; trivial)
        exact ⟨0, tr', rfl, .inr (.inl ⟨rfl, .inr (.inr ⟨_, rfl⟩), .inl r⟩)⟩
      · bad h nb
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h as b
    split at h
    · bad h nb
    -- BITMAP-PROVENANCE: an argument holding a bitmap base is refused
    peel_bind h as b1
    split at h
    · bad h nb
    peel_bind h as v
    ok_inj h
    obtain ⟨-, -, rfl, rfl, rfl⟩ := h
    obtain ⟨tr', rfl, r⟩ := inv_plain run hs (by rw [hk]; trivial)
    refine ⟨0, tr', rfl, .inr (.inr ⟨rfl, rfl, .inl ⟨_, _, _, rfl⟩, .inr fun stp' hs' => ?_⟩)⟩
    rw [hs] at hs'; cases hs'; exact r
  · -- Gc
    rename_i k roots kept room hk
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · ok_inj h
      obtain ⟨-, -, rfl, rfl, rfl⟩ := h
      obtain ⟨tr', rfl, r⟩ := inv_plain run hs (by rw [hk]; trivial)
      exact ⟨0, tr', rfl, .inr (.inl ⟨rfl, .inr (.inr ⟨_, rfl⟩), .inl r⟩)⟩
    · bad h nb
  · -- Branch
    rename_i cond th el hk
    peel_bind h
    split at h
    · bad h nb
    peel_bind h
    peel_bind h
    split at h
    · bad h nb
    peel_bind h as i7 with hi7
    peel_bind h as i8 with hi8
    peel_bind h as i9 with hi9
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    obtain ⟨hcl, harm⟩ := arm_at hi7 hi8
    have hi9v := add1_u32 _ _ hi9
    split at h
    · bad h nb
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    obtain ⟨a, rest, tr', harms, ha1, rfl, r⟩ := inv_branch run hs hk
    obtain ⟨_, ha, hrest⟩ := drop_head harms
    rw [harm] at ha; subst ha
    split at h
    · rename_i h0
      ok_inj h
      obtain ⟨-, -, rfl, rfl, rfl⟩ := h
      refine ⟨_, tr', rfl, .inr (.inl ⟨rfl, .inl ⟨_, _, _, rfl⟩, .inl ?_⟩)⟩
      have h0' : i8.val = 0 := by rw [h0]; rfl
      simp only [hi9v, h0', ↓reduceIte] at r ⊢
      rw [hrest]; exact r
    · rename_i h0
      ok_inj h
      obtain ⟨-, -, rfl, rfl, rfl⟩ := h
      refine ⟨_, tr', rfl, .inr (.inl ⟨rfl, .inl ⟨_, _, _, rfl⟩, .inl ?_⟩)⟩
      have h0' : i8.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      simp only [hi9v, h0', ↓reduceIte] at r ⊢
      rw [hrest]; exact r
  · -- Join
    rename_i hk
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · ok_inj h
      obtain ⟨-, -, rfl, rfl, rfl⟩ := h
      obtain ⟨tr', rfl, r⟩ := inv_plain run hs (by rw [hk]; trivial)
      exact ⟨0, tr', rfl, .inl ⟨rfl, r⟩⟩
    · bad h nb
  · -- End
    rename_i hk
    obtain ⟨-, rfl⟩ := inv_end run hs hk
    peel_bind h as o
    split at h
    · bad h nb
    peel_bind h as ⟨o1, ar1, st1⟩
    rcases o1 with _ | r
    · change ok _ = _ at h; bad h nb
    -- BITMAP-PROVENANCE: an end value holding a bitmap base is refused
    change (Std.bind _ _) = _ at h
    peel_bind h as b
    split at h
    · bad h nb
    ok_inj h
    obtain ⟨-, -, rfl, rfl, rfl⟩ := h
    exact ⟨0, [], rfl, .inr (.inr ⟨rfl, rfl, .inr ⟨_, rfl⟩, .inl rfl⟩)⟩

end BeamcProofs.CertCheck.CutWalk
