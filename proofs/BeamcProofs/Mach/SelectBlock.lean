import BeamcProofs.Mach.SelectProgram

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Sim (MState machLTS)
open BeamcProofs.Spec.Mach (Star)

/-- The instruction-loop wrapper passes the selected instruction and its updated
    byte-string bound into the next production selection state. -/
theorem select_instruction_with_state_success
    {prog : lower_rt.LowProgram} {f : ssa.SsaFunction} {nt : Slice Bool}
    {instrs : Slice ssa.SsaInstr} {state next : mach.SelectionState} {k : Usize}
    (run : mach.select_instruction_with_state prog f nt state instrs k = ok (next, .Ok ())) :
    ∃ (ri : mach.RegInfo) (ins : ssa.SsaInstr) (entry selected updated : mach.Sel),
      mach.reg_info state.target = ok ri ∧
      mach.Sel.from_parts { prog, f, ri, nothrow := nt } state = ok entry ∧
      Slice.index_usize instrs k = ok ins ∧
      mach.sel_instr { entry with cur_k := k } ins = ok (.Ok (), selected) ∧
      mach.update_bs_bound selected ins = ok updated ∧
      mach.Sel.into_state updated = ok next := by
  unfold mach.select_instruction_with_state at run
  obtain ⟨ri, hri, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨entry, hentry, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ins, hins, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨result, updated⟩, hresult, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨final, hfinal, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold mach.select_one_instruction at hresult
  obtain ⟨⟨result, selected⟩, hsel, hresult⟩ := (bind_eq_ok _ _ _).mp hresult
  cases result with
  | Err err =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
      (core.result.Result.Err err))) _ = _ at hresult
    rw [bind_ok] at hresult
    have residual : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err err) = ok (.Err err) := by
      change Std.bind (ok err) _ = _
      rw [bind_ok]
    change Std.bind (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame BeamcCore.Opt.CompileError) (.Err err)) _ = _ at hresult
    rw [residual, bind_ok] at hresult
    cases Result.ok_injective hresult
  | Ok success =>
    cases success
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _ at hresult
    rw [bind_ok] at hresult
    obtain ⟨afterUpdate, hupdate, hresult⟩ := (bind_eq_ok _ _ _).mp hresult
    cases Result.ok_injective hresult
    exact ⟨ri, ins, entry, selected, updated, hri, hentry, hins, hsel, hupdate, hfinal⟩

/-- A successful production instruction loop preserves an indexed invariant,
    including the selector's explicit skip for the fused instruction. -/
theorem select_block_instructions_preserves
    {prog : lower_rt.LowProgram} {f : ssa.SsaFunction} {nt : Slice Bool}
    {instrs : Slice ssa.SsaInstr} {fused : Usize} {entry out : mach.SelectionState}
    (I : mach.SelectionState → Usize → Prop)
    (initial : I entry 0#usize)
    (select : ∀ state next k k', I state k → k < instrs.len → (k != fused) = true →
      k + 1#usize = ok k' →
      mach.select_instruction_with_state prog f nt state instrs k = ok (next, .Ok ()) → I next k')
    (skip : ∀ state k k', I state k → k < instrs.len → (k != fused) ≠ true →
      k + 1#usize = ok k' → I state k')
    (run : mach.select_block_instructions prog f nt entry instrs fused = ok (out, .Ok ())) :
    ∃ k, ¬ k < instrs.len ∧ I out k := by
  let body := fun (p : mach.SelectionState × Usize) =>
    mach.select_block_instructions_loop.body prog f nt instrs fused p.1 p.2
  let Q := fun (p : mach.SelectionState × core.result.Result Unit BeamcCore.Opt.CompileError) =>
    p.2 = .Ok () → ∃ k, ¬ k < instrs.len ∧ I p.1 k
  change loop body (entry, 0#usize) = ok (out, .Ok ()) at run
  refine loop_success body (fun p => I p.1 p.2) Q ?_ ?_ _ _ initial run rfl
  · rintro ⟨state, k⟩ ⟨next, k'⟩ inv step
    simp only [body, mach.select_block_instructions_loop.body] at step
    split at step
    · rename_i inBounds
      split at step
      · rename_i ordinary
        obtain ⟨⟨selected, result⟩, hsel, step⟩ := (bind_eq_ok _ _ _).mp step
        cases result with
        | Err _ => cases Result.ok_injective step
        | Ok successUnit =>
          cases successUnit
          obtain ⟨_, hinc, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          exact select state next k k' inv inBounds ordinary hinc hsel
      · rename_i fusedHere
        obtain ⟨_, hinc, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
        exact skip state k k' inv inBounds fusedHere hinc
    · cases Result.ok_injective step
  · rintro ⟨state, k⟩ ⟨last, result⟩ inv step success
    simp only [body, mach.select_block_instructions_loop.body] at step
    split at step
    · split at step
      · obtain ⟨⟨next, selected⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases selected with
        | Err err =>
          cases Result.ok_injective step
          cases success
        | Ok _ =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i atEnd
      cases Result.ok_injective step
      exact ⟨k, atEnd, inv⟩

/-- Successful block selection has a production prelude, instruction loop, and
    terminator in order. The prelude includes the actual optional byte scan. -/
theorem select_block_success
    {s : mach.Sel} {b : Usize} {blk : ssa.SsaBlock} {out : mach.SelectionState}
    (run : mach.select_block s b blk = ok (out, .Ok ())) :
    ∃ (fused : Usize) (bound : Option (U32 × U64)) (prelude : mach.Sel)
      (inputs : mach.SelectionInputs) (entry mid : mach.SelectionState) (termIn termOut : mach.Sel),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) s.plan.fused b = ok fused ∧
      mach.entry_bs_bound { s with cur_b := b } b = ok bound ∧
      (if s.compact_cold then prelude = { s with cur_b := b, bs_bound := bound, heap_context := none }
        else mach.byte_scan.select { s with cur_b := b, bs_bound := bound, heap_context := none } b =
          ok (.Ok (), prelude)) ∧
      mach.Sel.into_parts prelude = ok (inputs, entry) ∧
      mach.select_block_instructions inputs.prog inputs.f inputs.nothrow entry blk.instrs.deref fused =
        ok (mid, .Ok ()) ∧
      mach.Sel.from_parts inputs mid = ok termIn ∧
      mach.sel_term { termIn with cur_k := blk.instrs.len } blk.term = ok (.Ok (), termOut) ∧
      mach.Sel.into_state termOut = ok out := by
  unfold mach.select_block at run
  obtain ⟨fused, hfused, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bound, hbound, run⟩ := (bind_eq_ok _ _ _).mp run
  let start := { s with cur_b := b, bs_bound := bound, heap_context := none }
  have finish : ∀ (prelude : mach.Sel),
      (do
        let (inputs, entry) ← mach.Sel.into_parts prelude
        let (mid, result) ←
          mach.select_block_instructions inputs.prog inputs.f inputs.nothrow entry blk.instrs.deref fused
        match result with
        | .Ok _ =>
          let termIn ← mach.Sel.from_parts inputs mid
          let (result, termOut) ← mach.sel_term { termIn with cur_k := blk.instrs.len } blk.term
          let final ← mach.Sel.into_state termOut
          ok (final, result)
        | .Err _ => ok (mid, result)) = ok (out, .Ok ()) →
      ∃ inputs entry mid termIn termOut,
        mach.Sel.into_parts prelude = ok (inputs, entry) ∧
        mach.select_block_instructions inputs.prog inputs.f inputs.nothrow entry blk.instrs.deref fused =
          ok (mid, .Ok ()) ∧
        mach.Sel.from_parts inputs mid = ok termIn ∧
        mach.sel_term { termIn with cur_k := blk.instrs.len } blk.term = ok (.Ok (), termOut) ∧
        mach.Sel.into_state termOut = ok out := by
    intro prelude run
    obtain ⟨⟨inputs, entry⟩, hparts, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨mid, result⟩, hinstrs, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err err => cases Result.ok_injective run
    | Ok successUnit =>
      cases successUnit
      obtain ⟨termIn, htermIn, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨result, termOut⟩, hterm, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨final, hfinal, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact ⟨inputs, entry, mid, termIn, termOut, hparts, hinstrs, htermIn, hterm, hfinal⟩
  refine ⟨fused, bound, ?_⟩
  split at run
  · rename_i compact
    obtain ⟨inputs, entry, mid, termIn, termOut, hparts, hinstrs, htermIn, hterm, hfinal⟩ :=
      finish start run
    refine ⟨start, inputs, entry, mid, termIn, termOut, hfused, hbound, ?_, hparts,
      hinstrs, htermIn, hterm, hfinal⟩
    simp only [compact, ite_true, start]
  · rename_i ordinary
    obtain ⟨⟨result, prelude⟩, hprelude, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err err =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    | Ok successUnit =>
      cases successUnit
      obtain ⟨inputs, entry, mid, termIn, termOut, hparts, hinstrs, htermIn, hterm, hfinal⟩ :=
        finish prelude run
      refine ⟨prelude, inputs, entry, mid, termIn, termOut, hfused, hbound, ?_, hparts,
        hinstrs, htermIn, hterm, hfinal⟩
      simpa only [ordinary, Bool.false_eq_true, ite_false] using hprelude

/-- Local simulation obligations after the production selector fixes its
    input state, prelude and fused instruction index. -/
def BlockRefinement
    (s : mach.Sel) (b : Usize) (blk : ssa.SsaBlock) (out : mach.SelectionState)
    (code : List mach.MachOp) (initial : MState)
    (R : mach.SelectionState → Usize → MState → Prop)
    (endRel : mach.SelectionState → MState → Prop) : Prop :=
  ∀ (fk : Usize) (bound : Option (U32 × U64)) (prelude : mach.Sel)
      (inputs : mach.SelectionInputs) (entry : mach.SelectionState),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) s.plan.fused b = ok fk →
      mach.entry_bs_bound { s with cur_b := b } b = ok bound →
      (if s.compact_cold then prelude = { s with cur_b := b, bs_bound := bound, heap_context := none }
        else mach.byte_scan.select { s with cur_b := b, bs_bound := bound, heap_context := none } b =
          ok (.Ok (), prelude)) →
      mach.Sel.into_parts prelude = ok (inputs, entry) →
      (∃ m, Star (machLTS code) initial [] m ∧ R entry 0#usize m) ∧
      (∀ state next k k' m, R state k m → k < blk.instrs.deref.len → (k != fk) = true →
        k + 1#usize = ok k' →
        mach.select_instruction_with_state inputs.prog inputs.f inputs.nothrow state blk.instrs.deref k =
          ok (next, .Ok ()) →
        ∃ m', Star (machLTS code) m [] m' ∧ R next k' m') ∧
      (∀ state k k' m, R state k m → k < blk.instrs.deref.len →
        (k != fk) ≠ true → k + 1#usize = ok k' → R state k' m) ∧
      (∀ mid termIn termOut k m, R mid k m → ¬ k < blk.instrs.deref.len →
        mach.Sel.from_parts inputs mid = ok termIn →
        mach.sel_term { termIn with cur_k := blk.instrs.len } blk.term = ok (.Ok (), termOut) →
        mach.Sel.into_state termOut = ok out →
        ∃ m', Star (machLTS code) m [] m' ∧ endRel out m')

/-- Compose local simulations over the same final Mach code. The entry proof
    supplies the local obligations after the selector has fixed its prelude,
    inputs and fused instruction index. -/
theorem sel_block_refines
    {s : mach.Sel} {b : Usize} {blk : ssa.SsaBlock} {out : mach.SelectionState}
    {code : List mach.MachOp} {initial : MState}
    (R : mach.SelectionState → Usize → MState → Prop)
    (endRel : mach.SelectionState → MState → Prop)
    (refineBlock : BlockRefinement s b blk out code initial R endRel)
    (run : mach.select_block s b blk = ok (out, .Ok ())) :
    ∃ m', Star (machLTS code) initial [] m' ∧ endRel out m' := by
  obtain ⟨fk, bound, prelude, inputs, entry, mid, termIn, termOut, hf, hb, hp, hparts,
    hinstr, htermIn, hterm, hfinal⟩ := select_block_success run
  obtain ⟨⟨m, preTrace, entryRel⟩, instruction, skip, terminator⟩ :=
    refineBlock fk bound prelude inputs entry hf hb hp hparts
  let I := fun st k => ∃ m, Star (machLTS code) initial [] m ∧ R st k m
  have initialInv : I entry 0#usize := ⟨m, preTrace, entryRel⟩
  obtain ⟨k, done, m, beforeTerm, atTerm⟩ :=
    select_block_instructions_preserves I initialInv
      (fun st next k k' ⟨m, run, rel⟩ within ordinary step selected => by
        obtain ⟨m', trace, reaches⟩ := instruction st next k k' m rel within ordinary step selected
        exact ⟨m', run.trans trace, reaches⟩)
      (fun st k k' ⟨m, run, rel⟩ within isFused step =>
        ⟨m, run, skip st k k' m rel within isFused step⟩) hinstr
  obtain ⟨m', tail, final⟩ := terminator mid termIn termOut k m atTerm done htermIn hterm hfinal
  exact ⟨m', beforeTerm.trans tail, final⟩

end BeamcProofs.Mach.SelectRefinement
