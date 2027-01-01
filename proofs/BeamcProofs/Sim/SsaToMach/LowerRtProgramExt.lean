/-
L6 on `programExt`: the certified build's `lower_rt` as one `StageResumable` stage of the
full-form translation (the type of the `lowHop` field).

Each function is replaced in turn by its `insert_cycle_reductions` output (L2, `inserted_stage_ext`)
and then by its `rebuild_heap_checks` output (L3, `rebuilt_stage_ext`); L1 rejects wide operations
and L4 / L5 do not run in the certified build (`lower_function_certified`). Every intermediate
program is in the domain by `replace_lowers_ext` / `prefixed_lowers`.

No named premise: the strip compaction keeps the row after every kept wait on both sides
(`stripWaitNextKept`, from C3's `waitNextKept_strip_check`), and `functionExt_some`,
`functionExt_waits` and the exception landings (`heapHandlers`, `handlerAt_strip_check`) are
theorems.
-/
import BeamcProofs.Sim.SsaToMach.LowerRtProgram
import BeamcProofs.Sim.SsaToMach.LowerRtResumableExt
import BeamcProofs.Sim.SsaToMach.LowerRtStripWaitNext
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideDomain
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideStageExt
import BeamcProofs.Sim.SsaToMach.LowerRtSplitWideFacts

namespace BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt BeamcCore.Mach BeamcCore.LowerRt
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Spec FullMachine
open LowerRtPlacement (functionHeader blockWithoutChecks)

/-- The statement that **the strip compaction keeps the row after every kept wait** (`WaitNextKept`
on both sides of every check-moving replacement; proved below, `stripWaitNextKept`). -/
def StripWaitNextKept : Prop :=
  ∀ (check : LowerRtPlacement.RuntimeCheck)
    {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {slot : Usize}
    {f output : ssa.SsaFunction} (atSlot : p.functions.val[slot.val]? = some f)
    {external : Exports} {source target : FullSsa.Program},
    (functionHeader output = functionHeader f ∧
      output.blocks.val.map (blockWithoutChecks check) = f.blocks.val.map (blockWithoutChecks check)) →
    programExt p external funIndex = some source →
    programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction p slot output) external funIndex = some target →
    LowerRtResumable.ErasedExtPremises check atSlot output source target

/-- **The strip compaction keeps the row after every kept wait**, on both sides (C3's
`waitNextKept_strip_check`: a wait row ends its block, so the next row is a terminator). -/
theorem stripWaitNextKept : StripWaitNextKept := by
  intro check funIndex p slot f output atSlot external source target _ before after
  exact ⟨LowerRtReductionLink.waitNextKept_strip_check (check := check) (atSlot := atSlot) before,
    LowerRtReductionLink.waitNextKept_strip_check (check := check)
      (atSlot := LowerRtReductionLink.replacement_at atSlot output) after⟩

/-- Every export row naming a function of `q` has that function's parameter count as its arity
(what `lower_rt.export_rows_arity` checks in the certified build). -/
def ExportArity (q : ssa.SsaProgram) : Prop :=
  ∀ m n a id, (programLink (funIndex := none) q).exportId m n a = some id →
    ∀ g, q.functions.val[id.val]? = some g → a = g.param_types.val.length

/-- **The check-moving stages of one function** (L2 `insert_cycle_reductions`, L3
`rebuild_heap_checks`), from the function `g0` at slot `i`: the result translates, and is a
resumable stage. -/
theorem tail_stage {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {World : Type} (runtime : Runtime World) {q : ssa.SsaProgram} {i : Usize}
    {g0 withReds out : ssa.SsaFunction} (at_ : q.functions.val[i.val]? = some g0)
    (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out)) (waitsG : WaitsLast g0)
    {external : Exports} (outG : LowerRtReductionLink.ExternalOutside external g0.mod_atom.val)
    {A : FullSsa.Program} (hA : programExt q external funIndex = some A) :
    (∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N) ∧
      BeamcProofs.Top.StageEntered runtime external funIndex q
        (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) := by
  have reds := LowerRtPlacement.insert_cycle_reductions_layout inserted
  have heap := LowerRtPlacement.rebuild_heap_checks_layout rebuilt
  obtain ⟨s1, r1⟩ := shape_of_layout .reductions reds
  obtain ⟨s2, r2⟩ := shape_of_layout .heap heap
  have waitsR := waitsLast_inserted inserted waitsG
  obtain ⟨M, hM⟩ := replace_lowers_ext at_ reds.1 s1 r1
    (sameBlockRows_of_layout .reductions reds.2) waitsR
    (handlers_inserted inserted) hA
  let mid := BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i withReds
  have atMid : mid.functions.val[i.val]? = some withReds := by
    simp only [mid, BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨N, hN⟩ := replace_lowers_ext atMid heap.1 s2 r2
    (sameBlockRows_of_layout .heap heap.2) (waitsLast_rebuilt rebuilt waitsR)
    (heapHandlers rebuilt) hM
  have last : BeamcProofs.Opt.Extracted.Pipeline.replaceFunction mid i out =
      BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out :=
    LowerRtReductionLink.replace_twice _ _ _ _
  have outR : LowerRtReductionLink.ExternalOutside external withReds.mod_atom.val := by
    have moduleEq := congrArg ssa.SsaFunction.mod_atom reds.1
    change withReds.mod_atom = g0.mod_atom at moduleEq
    rw [moduleEq]; exact outG
  have first := LowerRtResumable.inserted_stage_ext runtime at_ inserted outG hA hM
    (stripWaitNextKept .reductions at_ reds hA hM)
  have second := LowerRtResumable.rebuilt_stage_ext runtime atMid rebuilt outR hM hN
    (stripWaitNextKept .heap atMid heap hM hN)
  rw [last] at second hN
  exact ⟨⟨N, hN⟩, first.trans second⟩

open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide in
/-- **One function of the certified build**: `f` at slot `i` replaced by its lowered SSA `out`
(through its checked split when it has wide operations, `CertifiedSplit`), a translating program
and a resumable stage. -/
theorem certified_step {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {World : Type} (runtime : Runtime World) {q : ssa.SsaProgram} {i : Usize}
    {f g0 withReds out : ssa.SsaFunction} {all : U32} (at_ : q.functions.val[i.val]? = some f)
    (cs : CertifiedSplit f all g0) (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out))
    {external : Exports} (outF : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {A : FullSsa.Program} (hA : programExt q external funIndex = some A)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds q) (rows : ExportArity q) :
    (∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N) ∧
      BeamcProofs.Top.StageEntered runtime external funIndex q
        (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) := by
  have inP : f ∈ q.functions.val := List.mem_of_getElem? at_
  obtain ⟨base, placed⟩ := exists_module_function_at inP
  obtain ⟨code, _, _⟩ := programExt_function_code hA inP placed
  have waitsF : WaitsLast f := functionExtWaits _ code.lowered
  rcases cs with ⟨-, rfl⟩ | ⟨-, hverify, hun, hplain, hsplit⟩
  · exact tail_stage runtime at_ inserted rebuilt waitsF outF hA
  obtain ⟨u, ⟨s⟩⟩ := ProgramLevel.setup_exists at_ hsplit
  have ff := LowerRtSplitWide.Facts.ffacts_of_checks hverify hun
  have nh := Gate.noHandlerFail s hplain
  have hd := (BeamcProofs.Ssa.verify_struct f hverify).1
  have shape := Pad.padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  obtain ⟨sU, rU⟩ := shape_of_layout .heap shape
  obtain ⟨U, hU⟩ := replace_lowers_ext at_ shape.1 sU rU (sameBlockRows_of_layout .heap shape.2)
    (s.waitsU waitsF) (handlers_of_layout .heap shape.2) hA
  obtain ⟨T, hT⟩ := Domain.replace_split_lowers_ext s ff nh hA runtime
  have uid : u.id = f.id := by rw [s.uShape]
  have fid : f.id.val = i.val := ids i.val f at_
  have idsU : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds
      (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i u) := by
    intro j h hj
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq] at hj
    by_cases e : j = i.val
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1] at hj
      cases hj
      rw [uid]; exact fid
    · rw [List.getElem?_set_ne (Ne.symm e)] at hj
      exact ids j h hj
  have exportArity : ∀ m n a id, (programLink (funIndex := none) (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length := by
    intro m n a id found same
    rw [programLink_exportId] at found
    have found' : (programLink (funIndex := none) q).exportId m n a = some id := by
      rw [programLink_exportId]; exact found
    have : id.val = i.val := by rw [same, uid]; exact fid
    exact rows m n a id found' f (by rw [this]; exact at_)
  have wide := StageExt.wide_stage_ext s hA hT hU ff nh hverify hd idsU exportArity outF runtime
  have at' : (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i g0).functions.val[i.val]? = some g0 := by
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  have outG : LowerRtReductionLink.ExternalOutside external g0.mod_atom.val := by
    rw [(Outer.split_checked_spec hsplit).2.1]; exact outF
  obtain ⟨⟨N, hN⟩, tail⟩ := tail_stage runtime at' inserted rebuilt (s.waitsG waitsF) outG hT
  rw [LowerRtReductionLink.replace_twice] at hN tail
  exact ⟨⟨N, hN⟩, wide.trans tail⟩

/-- The domain half of `certified_step`, which needs no `ExternalOutside`. -/
theorem certified_domain {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {World : Type} (runtime : Runtime World) {q : ssa.SsaProgram} {i : Usize}
    {f g0 withReds out : ssa.SsaFunction} {all : U32} (at_ : q.functions.val[i.val]? = some f)
    (cs : CertifiedSplit f all g0) (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out))
    {external : Exports} {A : FullSsa.Program} (hA : programExt q external funIndex = some A) :
    ∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N := by
  have inP : f ∈ q.functions.val := List.mem_of_getElem? at_
  obtain ⟨base, placed⟩ := exists_module_function_at inP
  obtain ⟨code, _, _⟩ := programExt_function_code hA inP placed
  have waitsF : WaitsLast f := functionExtWaits _ code.lowered
  have tail : ∀ {q' : ssa.SsaProgram} {A' : FullSsa.Program}, q'.functions.val[i.val]? = some g0 →
      WaitsLast g0 → programExt q' external funIndex = some A' →
      ∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q' i out) external funIndex = some N := by
    intro q' A' at' waitsG hA'
    have reds := LowerRtPlacement.insert_cycle_reductions_layout inserted
    have heap := LowerRtPlacement.rebuild_heap_checks_layout rebuilt
    obtain ⟨s1, r1⟩ := shape_of_layout .reductions reds
    obtain ⟨s2, r2⟩ := shape_of_layout .heap heap
    have waitsR := waitsLast_inserted inserted waitsG
    obtain ⟨M, hM⟩ := replace_lowers_ext at' reds.1 s1 r1
      (sameBlockRows_of_layout .reductions reds.2) waitsR
      (handlers_inserted inserted) hA'
    have atMid : (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q' i withReds).functions.val[i.val]? =
        some withReds := by
      simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1
    obtain ⟨N, hN⟩ := replace_lowers_ext atMid heap.1 s2 r2
      (sameBlockRows_of_layout .heap heap.2) (waitsLast_rebuilt rebuilt waitsR)
      (heapHandlers rebuilt) hM
    rw [LowerRtReductionLink.replace_twice] at hN
    exact ⟨N, hN⟩
  rcases cs with ⟨-, rfl⟩ | ⟨-, hverify, hun, hplain, hsplit⟩
  · exact tail at_ waitsF hA
  obtain ⟨u, ⟨s⟩⟩ := LowerRtSplitWide.ProgramLevel.setup_exists at_ hsplit
  have ff := LowerRtSplitWide.Facts.ffacts_of_checks hverify hun
  have nh := LowerRtSplitWide.Gate.noHandlerFail s hplain
  obtain ⟨T, hT⟩ := LowerRtSplitWide.Domain.replace_split_lowers_ext s ff nh hA runtime
  have at' : (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i g0).functions.val[i.val]? = some g0 := by
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨N, hN⟩ := tail at' (s.waitsG waitsF) hT
  rw [LowerRtReductionLink.replace_twice] at hN
  exact ⟨N, hN⟩

/-- A runtime for statements about the translation alone (`lowLinks_certified`). -/
def unitRuntime : Runtime Unit :=
  { atoms := { erlang := 0, loadNif := 0 }
    tryClauseAtom := 0
    exceptionExitAtom := 0
    infinityAtom := 0
    timeoutValueAtom := 0
    allAtom := 0
    sliceReds := 1
    markerSlots := 8
    invokeBif := fun w _ => (.returned (.int 0), w)
    send := fun w _ _ _ => (.returned (.int 0), w)
    expired := fun _ _ _ => true }

/-- What the certified build keeps of each function's header: its id and parameter types. -/
theorem certified_ids {f : ssa.SsaFunction} {all : U32} {mode : U64}
    {lf : lower_rt.LowFunction} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_function_with_atom_mode f all mode = ok (.Ok lf)) :
    lf.ssa.id = f.id ∧ lf.ssa.param_types = f.param_types := by
  obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert run
  have header := (certified_function_shape inserted rebuilt).1
  have e1 : lf.ssa.id = g0.id := congrArg (fun h => h.id) header
  have e2 : lf.ssa.param_types = g0.param_types := congrArg (fun h => h.param_types) header
  rcases cs with ⟨-, rfl⟩ | ⟨-, -, -, -, hsplit⟩
  · exact ⟨e1, e2⟩
  · obtain ⟨i, -, -, -, -, pt, -⟩ := LowerRtSplitWide.Outer.split_checked_spec hsplit
    exact ⟨e1.trans i, e2.trans pt⟩

/-- The function ids and export arities of `p` hold of every prefix replacement whose new functions
keep the ids and parameter types. -/
theorem prefixed_tables {p : ssa.SsaProgram} {gs : List ssa.SsaFunction}
    (hlen : gs.length = p.functions.val.length)
    (same : ∀ k (hk : k < p.functions.val.length),
      (gs[k]'(by omega)).id = p.functions.val[k].id ∧
        (gs[k]'(by omega)).param_types = p.functions.val[k].param_types)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) (rows : ExportArity p)
    {k : Nat} (hk : k ≤ p.functions.val.length) :
    BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds (prefixed p gs k) ∧ ExportArity (prefixed p gs k) := by
  have at_ : ∀ j g, (prefixed p gs k).functions.val[j]? = some g →
      ∃ (hj : j < p.functions.val.length), g.id = p.functions.val[j].id ∧
        g.param_types = p.functions.val[j].param_types := by
    intro j g hg
    rw [prefixed_val p gs k hlen hk] at hg
    have hjl : j < k + (p.functions.val.length - k) := by
      have := (List.getElem?_eq_some_iff.mp hg).1
      simp only [List.length_append, List.length_take, List.length_drop] at this
      omega
    by_cases lt : j < k
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt lt] at hg
      have hj : j < p.functions.val.length := by omega
      rw [List.getElem?_eq_getElem (by omega)] at hg
      cases hg
      exact ⟨hj, same j hj⟩
    · rw [List.getElem?_append_right (by simp; omega)] at hg
      simp only [List.length_take, show min k gs.length = k by omega, List.getElem?_drop] at hg
      rw [show k + (j - k) = j by omega] at hg
      have hj : j < p.functions.val.length := (List.getElem?_eq_some_iff.mp hg).1
      rw [List.getElem?_eq_getElem hj] at hg
      cases hg
      exact ⟨hj, rfl, rfl⟩
  refine ⟨fun j g hg => ?_, fun m n a id found g hg => ?_⟩
  · obtain ⟨hj, e, -⟩ := at_ j g hg
    rw [e]; exact ids j _ (List.getElem?_eq_getElem hj)
  · obtain ⟨hj, -, e⟩ := at_ id.val g hg
    rw [e]
    have found' : (programLink (funIndex := none) p).exportId m n a = some id := by
      rw [programLink_exportId] at found ⊢; exact found
    exact rows m n a id found' _ (List.getElem?_eq_getElem hj)

/-- In a certified mode, `lower_program_mode` succeeds only if every export row's arity is its
function's parameter count (`export_rows_arity`). -/
theorem lower_program_arity {p : ssa.SsaProgram} {target : Target} {mode : U64}
    {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low)) :
    lower_rt.export_rows_arity p = ok true := by
  unfold lower_rt.lower_program_mode at run
  obtain ⟨fit, hfit, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases fit
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  unfold lower_rt.exports_fit_mode at hfit
  simp only [lift, bind_ok] at hfit
  rw [if_neg cert] at hfit
  exact hfit

/-- Every export row fitting its function (`export_rows_arity_spec`) is `ExportArity`. -/
theorem exportArity_of_rows {p : ssa.SsaProgram}
    (fits : ∀ i (hi : i < p.exports.val.length),
      LowerRtSplitWide.Gate.ExportRowFits p (p.exports.val[i]'hi)) : ExportArity p := by
  intro m n a id found g hg
  rw [programLink_exportId] at found
  obtain ⟨row, mem, hrow⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨i, hi, hrowEq⟩ := List.getElem_of_mem mem
  have fit := fits i hi
  rw [hrowEq] at fit
  obtain ⟨mA, fA, ar, fid⟩ := row
  simp only at hrow
  split at hrow
  · rename_i hc
    obtain ⟨-, -, har⟩ := hc
    cases hrow
    obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.mp hg
    have e := fit hj
    simp only [hgj] at e
    omega
  · cases hrow

/-- **`lowHop` in the certified build, on `programExt`**, from the exported entries and from the local funs. -/
theorem lowHop_entered_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {World : Type}
    (runtime : Runtime World) {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val, LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    BeamcProofs.Top.StageEntered runtime external funIndex p (BeamcProofs.Top.loweredProgram p low) := by
  obtain ⟨all, _, hlen, each⟩ := lower_program_functions run
  have rows : ExportArity p := exportArity_of_rows
    (LowerRtSplitWide.Gate.export_rows_arity_spec (lower_program_arity cert run))
  let gs := low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)
  have hlen' : gs.length = p.functions.val.length := by simp [gs, hlen]
  have same : ∀ k (hk : k < p.functions.val.length),
      (gs[k]'(by omega)).id = p.functions.val[k].id ∧
        (gs[k]'(by omega)).param_types = p.functions.val[k].param_types := by
    intro k hk
    simpa [gs] using certified_ids cert (each k (by omega) hk)
  have chain : ∀ k ≤ p.functions.val.length,
      BeamcProofs.Top.StageEntered runtime external funIndex p (prefixed p gs k) ∧
        ∃ A, programExt (prefixed p gs k) external funIndex = some A := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [prefixed_zero]
      exact ⟨BeamcProofs.Top.StageEntered.refl before, source, before⟩
    | succ k ih =>
      intro hk
      obtain ⟨stages, A, hA⟩ := ih (by omega)
      obtain ⟨i, hi, step⟩ := prefixed_succ p gs hlen' (k := k) (by omega)
      let f := p.functions.val[k]'(by omega)
      have at_ : (prefixed p gs k).functions.val[i.val]? = some f := by
        rw [prefixed_val p gs k hlen' (by omega), hi,
          List.getElem?_append_right (by simp only [List.length_take]; omega)]
        simp [f, List.getElem?_drop, show min k gs.length = k by omega]
      obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert (each k (by omega) (by omega))
      have rebuilt' : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok (gs[k]'(by omega))) := by
        simpa [gs] using rebuilt
      obtain ⟨idsK, rowsK⟩ := prefixed_tables hlen' same ids rows (k := k) (by omega)
      obtain ⟨⟨N, hN⟩, st⟩ := certified_step runtime at_ cs inserted rebuilt'
        (outside f (List.getElem_mem _)) hA idsK rowsK
      rw [← step] at hN st
      exact ⟨stages.trans st, N, hN⟩
  have final := (chain p.functions.val.length le_rfl).1
  rwa [prefixed_all p low hlen] at final

/-- **`lowHop` in the certified build, on `programExt`**: the type of the `lowHop` field. -/
theorem lowHop_certified_ext {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {World : Type}
    (runtime : Runtime World) {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val, LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    BeamcProofs.Top.StageResumable runtime external funIndex p (BeamcProofs.Top.loweredProgram p low) :=
  (lowHop_entered_ext runtime cert run before outside ids).1

/-- **The lowered program translates** in the certified build, the program `p` translating
(`programExt`), the optimized program being the lifted one. -/
theorem lowLinks_certified {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program} (before : programExt p external funIndex = some source) :
    ∃ lowered, programExt (BeamcProofs.Top.loweredProgram p low) external funIndex = some lowered := by
  obtain ⟨all, _, hlen, each⟩ := lower_program_functions run
  let gs := low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)
  have hlen' : gs.length = p.functions.val.length := by simp [gs, hlen]
  have chain : ∀ k ≤ p.functions.val.length, ∃ A, programExt (prefixed p gs k) external funIndex = some A := by
    intro k
    induction k with
    | zero => intro _; rw [prefixed_zero]; exact ⟨source, before⟩
    | succ k ih =>
      intro hk
      obtain ⟨A, hA⟩ := ih (by omega)
      obtain ⟨i, hi, step⟩ := prefixed_succ p gs hlen' (k := k) (by omega)
      have at_ : (prefixed p gs k).functions.val[i.val]? = some (p.functions.val[k]'(by omega)) := by
        rw [prefixed_val p gs k hlen' (by omega), hi,
          List.getElem?_append_right (by simp only [List.length_take]; omega)]
        simp [List.getElem?_drop, show min k gs.length = k by omega]
      obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert (each k (by omega) (by omega))
      have rebuilt' : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok (gs[k]'(by omega))) := by
        simpa [gs] using rebuilt
      obtain ⟨N, hN⟩ := certified_domain unitRuntime at_ cs inserted rebuilt' hA
      rw [← step] at hN
      exact ⟨N, hN⟩
  obtain ⟨lowered, h⟩ := chain p.functions.val.length le_rfl
  rw [prefixed_all p low hlen] at h
  exact ⟨lowered, h⟩

/-! ## Explicit `SyncStep` commutation (`Wall 1 A2`, Lead Option 1) -/

/-- Sync-preserving version of `tail_stage`. -/
theorem tail_stage_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {q : ssa.SsaProgram} {i : Usize}
    {g0 withReds out : ssa.SsaFunction} (at_ : q.functions.val[i.val]? = some g0)
    (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out)) (waitsG : WaitsLast g0)
    {external : Exports} (outG : LowerRtReductionLink.ExternalOutside external g0.mod_atom.val)
    {A : FullSsa.Program} (hA : programExt q external funIndex = some A) :
    (∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N) ∧
      BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex q
        (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) := by
  have reds := LowerRtPlacement.insert_cycle_reductions_layout inserted
  have heap := LowerRtPlacement.rebuild_heap_checks_layout rebuilt
  obtain ⟨s1, r1⟩ := shape_of_layout .reductions reds
  obtain ⟨s2, r2⟩ := shape_of_layout .heap heap
  have waitsR := waitsLast_inserted inserted waitsG
  obtain ⟨M, hM⟩ := replace_lowers_ext at_ reds.1 s1 r1
    (sameBlockRows_of_layout .reductions reds.2) waitsR
    (handlers_inserted inserted) hA
  let mid := BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i withReds
  have atMid : mid.functions.val[i.val]? = some withReds := by
    simp only [mid, BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨N, hN⟩ := replace_lowers_ext atMid heap.1 s2 r2
    (sameBlockRows_of_layout .heap heap.2) (waitsLast_rebuilt rebuilt waitsR)
    (heapHandlers rebuilt) hM
  have last : BeamcProofs.Opt.Extracted.Pipeline.replaceFunction mid i out =
      BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out :=
    LowerRtReductionLink.replace_twice _ _ _ _
  have outR : LowerRtReductionLink.ExternalOutside external withReds.mod_atom.val := by
    have moduleEq := congrArg ssa.SsaFunction.mod_atom reds.1
    change withReds.mod_atom = g0.mod_atom at moduleEq
    rw [moduleEq]; exact outG
  have first := LowerRtResumable.inserted_stage_ext_sync (commutes := commutes) (drainPrefix := drainPrefix) runtime at_ inserted outG hA hM
    (stripWaitNextKept .reductions at_ reds hA hM)
  have second := LowerRtResumable.rebuilt_stage_ext_sync (commutes := commutes) (drainPrefix := drainPrefix) runtime atMid rebuilt outR hM hN
    (stripWaitNextKept .heap atMid heap hM hN)
  rw [last] at second hN
  exact ⟨⟨N, hN⟩, first.trans second⟩

open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide in
/-- Sync-preserving version of `certified_step`. -/
theorem certified_step_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {q : ssa.SsaProgram} {i : Usize}
    {f g0 withReds out : ssa.SsaFunction} {all : U32} (at_ : q.functions.val[i.val]? = some f)
    (cs : CertifiedSplit f all g0) (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out))
    {external : Exports} (outF : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {A : FullSsa.Program} (hA : programExt q external funIndex = some A)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds q) (rows : ExportArity q) :
    (∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N) ∧
      BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex q
        (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) := by
  have inP : f ∈ q.functions.val := List.mem_of_getElem? at_
  obtain ⟨base, placed⟩ := exists_module_function_at inP
  obtain ⟨code, _, _⟩ := programExt_function_code hA inP placed
  have waitsF : WaitsLast f := functionExtWaits _ code.lowered
  rcases cs with ⟨-, rfl⟩ | ⟨-, hverify, hun, hplain, hsplit⟩
  · exact tail_stage_sync runtime at_ inserted rebuilt waitsF outF hA
  obtain ⟨u, ⟨s⟩⟩ := ProgramLevel.setup_exists at_ hsplit
  have ff := LowerRtSplitWide.Facts.ffacts_of_checks hverify hun
  have nh := Gate.noHandlerFail s hplain
  have hd := (BeamcProofs.Ssa.verify_struct f hverify).1
  have shape := Pad.padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  obtain ⟨sU, rU⟩ := shape_of_layout .heap shape
  obtain ⟨U, hU⟩ := replace_lowers_ext at_ shape.1 sU rU (sameBlockRows_of_layout .heap shape.2)
    (s.waitsU waitsF) (handlers_of_layout .heap shape.2) hA
  obtain ⟨T, hT⟩ := Domain.replace_split_lowers_ext s ff nh hA runtime
  have uid : u.id = f.id := by rw [s.uShape]
  have fid : f.id.val = i.val := ids i.val f at_
  have idsU : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds
      (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i u) := by
    intro j h hj
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq] at hj
    by_cases e : j = i.val
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1] at hj
      cases hj
      rw [uid]; exact fid
    · rw [List.getElem?_set_ne (Ne.symm e)] at hj
      exact ids j h hj
  have exportArity : ∀ m n a id, (programLink (funIndex := none) (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length := by
    intro m n a id found same
    rw [programLink_exportId] at found
    have found' : (programLink (funIndex := none) q).exportId m n a = some id := by
      rw [programLink_exportId]; exact found
    have : id.val = i.val := by rw [same, uid]; exact fid
    exact rows m n a id found' f (by rw [this]; exact at_)
  have wide := StageExt.wide_stage_ext_sync (commutes := commutes) (drainPrefix := drainPrefix) s hA hT hU ff nh hverify hd idsU exportArity outF runtime
  have at' : (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i g0).functions.val[i.val]? = some g0 := by
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  have outG : LowerRtReductionLink.ExternalOutside external g0.mod_atom.val := by
    rw [(Outer.split_checked_spec hsplit).2.1]; exact outF
  obtain ⟨⟨N, hN⟩, tail⟩ := tail_stage_sync runtime at' inserted rebuilt (s.waitsG waitsF) outG hT
  rw [LowerRtReductionLink.replace_twice] at hN tail
  exact ⟨⟨N, hN⟩, wide.trans tail⟩

/-- **`lowHop` in the certified build, on `programExt`, preserving explicit `SyncStep`.** -/
theorem lowHop_certified_ext_sync {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val, LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex p
      (BeamcProofs.Top.loweredProgram p low) := by
  obtain ⟨all, _, hlen, each⟩ := lower_program_functions run
  have rows : ExportArity p := exportArity_of_rows
    (LowerRtSplitWide.Gate.export_rows_arity_spec (lower_program_arity cert run))
  let gs := low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)
  have hlen' : gs.length = p.functions.val.length := by simp [gs, hlen]
  have same : ∀ k (hk : k < p.functions.val.length),
      (gs[k]'(by omega)).id = p.functions.val[k].id ∧
        (gs[k]'(by omega)).param_types = p.functions.val[k].param_types := by
    intro k hk
    simpa [gs] using certified_ids cert (each k (by omega) hk)
  have chain : ∀ k ≤ p.functions.val.length,
      BeamcProofs.Top.StageResumableSync runtime commutes drainPrefix external funIndex p (prefixed p gs k) ∧
        ∃ A, programExt (prefixed p gs k) external funIndex = some A := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [prefixed_zero]
      exact ⟨BeamcProofs.Top.StageResumableSync.refl (runtime := runtime) (commutes := commutes) (drainPrefix := drainPrefix) before, source, before⟩
    | succ k ih =>
      intro hk
      obtain ⟨stages, A, hA⟩ := ih (by omega)
      obtain ⟨i, hi, step⟩ := prefixed_succ p gs hlen' (k := k) (by omega)
      let f := p.functions.val[k]'(by omega)
      have at_ : (prefixed p gs k).functions.val[i.val]? = some f := by
        rw [prefixed_val p gs k hlen' (by omega), hi,
          List.getElem?_append_right (by simp only [List.length_take]; omega)]
        simp [f, List.getElem?_drop, show min k gs.length = k by omega]
      obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert (each k (by omega) (by omega))
      have rebuilt' : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok (gs[k]'(by omega))) := by
        simpa [gs] using rebuilt
      obtain ⟨idsK, rowsK⟩ := prefixed_tables hlen' same ids rows (k := k) (by omega)
      obtain ⟨⟨N, hN⟩, st⟩ := certified_step_sync runtime at_ cs inserted rebuilt'
        (outside f (List.getElem_mem _)) hA idsK rowsK
      rw [← step] at hN st
      exact ⟨stages.trans st, N, hN⟩
  have final := (chain p.functions.val.length le_rfl).1
  rwa [prefixed_all p low hlen] at final

/-- Sync-preserving version of `tail_stage`, also preserving `AtSyncChainOf ErasableCheck`. -/
theorem tail_stage_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {q : ssa.SsaProgram} {i : Usize}
    {g0 withReds out : ssa.SsaFunction} (at_ : q.functions.val[i.val]? = some g0)
    (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out)) (waitsG : WaitsLast g0)
    {external : Exports} (outG : LowerRtReductionLink.ExternalOutside external g0.mod_atom.val)
    {A : FullSsa.Program} (hA : programExt q external funIndex = some A) :
    (∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N) ∧
      BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
        (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
        external funIndex q (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) := by
  have reds := LowerRtPlacement.insert_cycle_reductions_layout inserted
  have heap := LowerRtPlacement.rebuild_heap_checks_layout rebuilt
  obtain ⟨s1, r1⟩ := shape_of_layout .reductions reds
  obtain ⟨s2, r2⟩ := shape_of_layout .heap heap
  have waitsR := waitsLast_inserted inserted waitsG
  obtain ⟨M, hM⟩ := replace_lowers_ext at_ reds.1 s1 r1
    (sameBlockRows_of_layout .reductions reds.2) waitsR
    (handlers_inserted inserted) hA
  let mid := BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i withReds
  have atMid : mid.functions.val[i.val]? = some withReds := by
    simp only [mid, BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨N, hN⟩ := replace_lowers_ext atMid heap.1 s2 r2
    (sameBlockRows_of_layout .heap heap.2) (waitsLast_rebuilt rebuilt waitsR)
    (heapHandlers rebuilt) hM
  have last : BeamcProofs.Opt.Extracted.Pipeline.replaceFunction mid i out =
      BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out :=
    LowerRtReductionLink.replace_twice _ _ _ _
  have outR : LowerRtReductionLink.ExternalOutside external withReds.mod_atom.val := by
    have moduleEq := congrArg ssa.SsaFunction.mod_atom reds.1
    change withReds.mod_atom = g0.mod_atom at moduleEq
    rw [moduleEq]; exact outG
  have first := LowerRtResumable.inserted_stage_ext_syncAt (commutes := commutes) (drainPrefix := drainPrefix) runtime at_ inserted outG hA hM
    (stripWaitNextKept .reductions at_ reds hA hM)
  have second := LowerRtResumable.rebuilt_stage_ext_syncAt (commutes := commutes) (drainPrefix := drainPrefix) runtime atMid rebuilt outR hM hN
    (stripWaitNextKept .heap atMid heap hM hN)
  rw [last] at second hN
  exact ⟨⟨N, hN⟩, first.trans second⟩

open BeamcProofs.Sim.SsaToMach.LowerRtSplitWide in
/-- Sync-preserving version of `certified_step`, also preserving `AtSyncChainOf ErasableCheck`. -/
theorem certified_step_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {q : ssa.SsaProgram} {i : Usize}
    {f g0 withReds out : ssa.SsaFunction} {all : U32} (at_ : q.functions.val[i.val]? = some f)
    (cs : CertifiedSplit f all g0) (inserted : lower_rt.insert_cycle_reductions g0 = ok withReds)
    (rebuilt : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok out))
    {external : Exports} (outF : LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    {A : FullSsa.Program} (hA : programExt q external funIndex = some A)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds q) (rows : ExportArity q) :
    (∃ N, programExt (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) external funIndex = some N) ∧
      BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
        (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
        external funIndex q (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i out) := by
  have inP : f ∈ q.functions.val := List.mem_of_getElem? at_
  obtain ⟨base, placed⟩ := exists_module_function_at inP
  obtain ⟨code, _, _⟩ := programExt_function_code hA inP placed
  have waitsF : WaitsLast f := functionExtWaits _ code.lowered
  rcases cs with ⟨-, rfl⟩ | ⟨-, hverify, hun, hplain, hsplit⟩
  · exact tail_stage_syncAt runtime at_ inserted rebuilt waitsF outF hA
  obtain ⟨u, ⟨s⟩⟩ := ProgramLevel.setup_exists at_ hsplit
  have ff := LowerRtSplitWide.Facts.ffacts_of_checks hverify hun
  have nh := Gate.noHandlerFail s hplain
  have hd := (BeamcProofs.Ssa.verify_struct f hverify).1
  have shape := Pad.padded_shape hsplit s.uShape s.ulen fun b h1 h2 h3 =>
    ⟨(s.blocks b h1 h2 h3).2.1, (s.tri h1 h2 h3).padRows⟩
  obtain ⟨sU, rU⟩ := shape_of_layout .heap shape
  obtain ⟨U, hU⟩ := replace_lowers_ext at_ shape.1 sU rU (sameBlockRows_of_layout .heap shape.2)
    (s.waitsU waitsF) (handlers_of_layout .heap shape.2) hA
  obtain ⟨T, hT⟩ := Domain.replace_split_lowers_ext s ff nh hA runtime
  have uid : u.id = f.id := by rw [s.uShape]
  have fid : f.id.val = i.val := ids i.val f at_
  have idsU : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds
      (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i u) := by
    intro j h hj
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq] at hj
    by_cases e : j = i.val
    · subst e
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1] at hj
      cases hj
      rw [uid]; exact fid
    · rw [List.getElem?_set_ne (Ne.symm e)] at hj
      exact ids j h hj
  have exportArity : ∀ m n a id, (programLink (funIndex := none) (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i u)).exportId m n a = some id →
      id.val = u.id.val → a = f.param_types.val.length := by
    intro m n a id found same
    rw [programLink_exportId] at found
    have found' : (programLink (funIndex := none) q).exportId m n a = some id := by
      rw [programLink_exportId]; exact found
    have : id.val = i.val := by rw [same, uid]; exact fid
    exact rows m n a id found' f (by rw [this]; exact at_)
  have wide := StageExt.wide_stage_ext_syncAt (commutes := commutes) (drainPrefix := drainPrefix) s hA hT hU ff nh hverify hd idsU exportArity outF runtime
  have at' : (BeamcProofs.Opt.Extracted.Pipeline.replaceFunction q i g0).functions.val[i.val]? = some g0 := by
    simp only [BeamcProofs.Opt.Extracted.Pipeline.replaceFunction, alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  have outG : LowerRtReductionLink.ExternalOutside external g0.mod_atom.val := by
    rw [(Outer.split_checked_spec hsplit).2.1]; exact outF
  obtain ⟨⟨N, hN⟩, tail⟩ := tail_stage_syncAt runtime at' inserted rebuilt (s.waitsG waitsF) outG hT
  rw [LowerRtReductionLink.replace_twice] at hN tail
  exact ⟨⟨N, hN⟩, wide.trans tail⟩

/-- **`lowHop` in the certified build, preserving explicit `SyncStep` and `AtSyncChainOf ErasableCheck`.** -/
theorem lowHop_certified_ext_syncAt {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
    {World : Type} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    {p : ssa.SsaProgram} {target : Target}
    {mode : U64} {low : lower_rt.LowProgram} (cert : mode &&& build_mode.CERTIFIED ≠ 0#u64)
    (run : lower_rt.lower_program_mode p target mode = ok (.Ok low))
    {external : Exports} {source : FullSsa.Program}
    (before : programExt p external funIndex = some source)
    (outside : ∀ f ∈ p.functions.val, LowerRtReductionLink.ExternalOutside external f.mod_atom.val)
    (ids : BeamcProofs.Opt.FullPassSound.Gvn.FunctionIds p) :
    BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
      (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
      external funIndex p (BeamcProofs.Top.loweredProgram p low) := by
  obtain ⟨all, _, hlen, each⟩ := lower_program_functions run
  have rows : ExportArity p := exportArity_of_rows
    (LowerRtSplitWide.Gate.export_rows_arity_spec (lower_program_arity cert run))
  let gs := low.functions.val.map (fun lf : lower_rt.LowFunction => lf.ssa)
  have hlen' : gs.length = p.functions.val.length := by simp [gs, hlen]
  have same : ∀ k (hk : k < p.functions.val.length),
      (gs[k]'(by omega)).id = p.functions.val[k].id ∧
        (gs[k]'(by omega)).param_types = p.functions.val[k].param_types := by
    intro k hk
    simpa [gs] using certified_ids cert (each k (by omega) hk)
  have chain : ∀ k ≤ p.functions.val.length,
      BeamcProofs.Top.StageResumableSyncAt runtime commutes drainPrefix
        (fun P x => BeamcProofs.Top.AtSyncChainOf LowerRtReductionTrace.ErasableCheck P x.currentModule x.frame.point.pc)
        external funIndex p (prefixed p gs k) ∧
        ∃ A, programExt (prefixed p gs k) external funIndex = some A := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [prefixed_zero]
      exact ⟨BeamcProofs.Top.StageResumableSyncAt.refl (runtime := runtime) (commutes := commutes) (drainPrefix := drainPrefix) before, source, before⟩
    | succ k ih =>
      intro hk
      obtain ⟨stages, A, hA⟩ := ih (by omega)
      obtain ⟨i, hi, step⟩ := prefixed_succ p gs hlen' (k := k) (by omega)
      let f := p.functions.val[k]'(by omega)
      have at_ : (prefixed p gs k).functions.val[i.val]? = some f := by
        rw [prefixed_val p gs k hlen' (by omega), hi,
          List.getElem?_append_right (by simp only [List.length_take]; omega)]
        simp [f, List.getElem?_drop, show min k gs.length = k by omega]
      obtain ⟨g0, cs, withReds, inserted, rebuilt, -⟩ := lower_function_certified cert (each k (by omega) (by omega))
      have rebuilt' : LowerRtPlacement.rebuildHeapChecks withReds = ok (.Ok (gs[k]'(by omega))) := by
        simpa [gs] using rebuilt
      obtain ⟨idsK, rowsK⟩ := prefixed_tables hlen' same ids rows (k := k) (by omega)
      obtain ⟨⟨N, hN⟩, st⟩ := certified_step_syncAt runtime at_ cs inserted rebuilt'
        (outside f (List.getElem_mem _)) hA idsK rowsK
      rw [← step] at hN st
      exact ⟨stages.trans st, N, hN⟩
  have final := (chain p.functions.val.length le_rfl).1
  rwa [prefixed_all p low hlen] at final

end BeamcProofs.Sim.SsaToMach.LowerRtProgram.DomainShape
