import BeamcProofs.Opt.Extracted.FactCallGraph

namespace BeamcProofs.Opt.Extracted.FactRoots

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)

private abbrev Bits := opt.util.BitSet

/-- Adding an in-range entry preserves the previous roots and marks the
function index. -/
private theorem mark_root {old new : Bits} {bound : Usize} {root : U32}
    (ran : (if UScalar.cast .Usize root < bound then do
      let (_, bits) ← old.insert (UScalar.cast .Usize root)
      ok bits
    else ok old) = ok new) :
    (∀ id, bmem old id = true → bmem new id = true) ∧
      (root.val < bound.val → bmem new root.val = true) := by
  split at ran
  · obtain ⟨bits, inserted, update⟩ := insert_spec old (UScalar.cast .Usize root)
    simp only [inserted, bind_ok] at ran
    cases Result.ok_injective ran
    refine ⟨fun id prior => ?_, fun _ => ?_⟩
    · rw [update, prior]
      rfl
    · simp only [update, cast_usize, decide_true, Bool.or_true]
  · rename_i outside
    cases Result.ok_injective ran
    exact ⟨fun _ marked => marked, fun inside => (outside (by simpa only [UScalar.lt_equiv, cast_usize] using inside)).elim⟩

private theorem scan_roots
    {body : Bits × Usize → Result (ControlFlow (Bits × Usize) Bits)}
    {old new : Bits} {entries : Nat → Nat → Prop} {width : Nat}
    (done : ∀ bits i out, body (bits, i) = ok (.done out) → out = bits ∧ width ≤ i.val)
    (step : ∀ bits i bits' j, body (bits, i) = ok (.cont (bits', j)) →
      j.val = i.val + 1 ∧ (∀ id, bmem bits id = true → bmem bits' id = true) ∧
        ∀ id, entries i.val id → bmem bits' id = true)
    (ran : loop body (old, 0#usize) = ok new) :
    (∀ id, bmem old id = true → bmem new id = true) ∧
      ∀ i < width, ∀ id, entries i id → bmem new id = true := by
  have initial : (∀ id, bmem old id = true → bmem old id = true) ∧
      ∀ i < (0#usize).val, ∀ id, entries i id → bmem old id = true := by
    refine ⟨fun _ found => found, ?_⟩
    intro i before
    simp at before
  refine loop_partial _
    (fun state : Bits × Usize =>
      (∀ id, bmem old id = true → bmem state.1 id = true) ∧
        ∀ i < state.2.val, ∀ id, entries i id → bmem state.1 id = true)
    (fun bits => (∀ id, bmem old id = true → bmem bits id = true) ∧
      ∀ i < width, ∀ id, entries i id → bmem bits id = true)
    ?_ _ initial _ ran
  rintro ⟨bits, cursor⟩ ⟨kept, scanned⟩
  constructor
  · intro out stopped
    obtain ⟨rfl, complete⟩ := done bits cursor out stopped
    exact ⟨kept, fun i inside => scanned i (inside.trans_le complete)⟩
  · rintro ⟨bits', next⟩ advanced
    obtain ⟨moved, keep, mark⟩ := step bits cursor bits' next advanced
    refine ⟨fun id known => keep id (kept id known), fun i less id found => ?_⟩
    change i < next.val at less
    by_cases current : i = cursor.val
    · exact mark id (current ▸ found)
    · exact keep id (scanned i (show i < cursor.val by omega) id found)

private theorem export_roots
    {exports : alloc.vec.Vec (U32 × U32 × U32 × ssa.FuncId)} {nf : Usize} {old new : Bits}
    (ran : opt.facts.CallInfo.new_loop1 exports nf old 0#usize = ok new) :
    (∀ id, bmem old id = true → bmem new id = true) ∧
      ∀ m n a id, (m, n, a, id) ∈ exports.val → id.val < nf.val → bmem new id.val = true := by
  unfold opt.facts.CallInfo.new_loop1 at ran
  have scanned := scan_roots (width := exports.val.length)
    (entries := fun i natural => ∃ (m n a id : U32), exports.val[i]? = some (m, n, a, id) ∧
      id.val = natural ∧ id.val < nf.val) ?_ ?_ ran
  · refine ⟨scanned.1, fun m n a id member bounded => ?_⟩
    obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
    exact scanned.2 i (List.getElem?_eq_some_iff.mp atIndex).1 id.val ⟨m, n, a, id, atIndex, rfl, bounded⟩
  · intro bits i out stopped
    dsimp only at stopped
    simp only [opt.facts.CallInfo.new_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i outside
      exact ⟨(ControlFlow.done.inj (Result.ok_injective stopped)).symm, by simpa using outside⟩
  · intro bits i bits' j advanced
    dsimp only at advanced
    simp only [opt.facts.CallInfo.new_loop1.body] at advanced
    split at advanced
    · obtain ⟨⟨m, n, a, selected⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, marked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨keep, marked⟩ := mark_root marked
      refine ⟨add1_ok _ _ moved, keep, fun value ⟨_, _, _, _, found, valueAt, bounded⟩ => ?_⟩
      subst value
      obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
      rw [List.getElem?_eq_getElem inside, ← atIndex] at found
      cases Option.some.inj found
      exact marked bounded
    · cases Result.ok_injective advanced

private theorem declared_roots
    {entries : alloc.vec.Vec ssa.FuncId} {nf : Usize} {old new : Bits}
    (ran : opt.facts.CallInfo.new_loop2 entries nf old 0#usize = ok new) :
    (∀ id, bmem old id = true → bmem new id = true) ∧
      ∀ id ∈ entries.val, id.val < nf.val → bmem new id.val = true := by
  unfold opt.facts.CallInfo.new_loop2 at ran
  have scanned := scan_roots (width := entries.val.length)
    (entries := fun i natural => ∃ id : U32, entries.val[i]? = some id ∧ id.val = natural ∧ id.val < nf.val)
    ?_ ?_ ran
  · refine ⟨scanned.1, fun id member bounded => ?_⟩
    obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
    exact scanned.2 i (List.getElem?_eq_some_iff.mp atIndex).1 id.val ⟨id, atIndex, rfl, bounded⟩
  · intro bits i out stopped
    dsimp only at stopped
    simp only [opt.facts.CallInfo.new_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i outside
      exact ⟨(ControlFlow.done.inj (Result.ok_injective stopped)).symm, by simpa using outside⟩
  · intro bits i bits' j advanced
    dsimp only at advanced
    simp only [opt.facts.CallInfo.new_loop2.body] at advanced
    split at advanced
    · obtain ⟨selected, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, marked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨keep, marked⟩ := mark_root marked
      refine ⟨add1_ok _ _ moved, keep, fun value ⟨id, found, valueAt, bounded⟩ => ?_⟩
      subst value
      obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
      rw [List.getElem?_eq_getElem inside, ← atIndex] at found
      cases Option.some.inj found
      exact marked bounded
    · cases Result.ok_injective advanced

private theorem made_roots
    {entries : alloc.vec.Vec U32} {nf : Usize} {old new : Bits}
    (ran : opt.facts.CallInfo.new_loop3_loop0 nf old entries 0#usize = ok new) :
    (∀ id, bmem old id = true → bmem new id = true) ∧
      ∀ id ∈ entries.val, id.val < nf.val → bmem new id.val = true := by
  unfold opt.facts.CallInfo.new_loop3_loop0 at ran
  have scanned := scan_roots (width := entries.val.length)
    (entries := fun i natural => ∃ id : U32, entries.val[i]? = some id ∧ id.val = natural ∧ id.val < nf.val)
    ?_ ?_ ran
  · refine ⟨scanned.1, fun id member bounded => ?_⟩
    obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
    exact scanned.2 i (List.getElem?_eq_some_iff.mp atIndex).1 id.val ⟨id, atIndex, rfl, bounded⟩
  · intro bits i out stopped
    dsimp only at stopped
    simp only [opt.facts.CallInfo.new_loop3_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i outside
      exact ⟨(ControlFlow.done.inj (Result.ok_injective stopped)).symm, by simpa using outside⟩
  · intro bits i bits' j advanced
    dsimp only at advanced
    simp only [opt.facts.CallInfo.new_loop3_loop0.body] at advanced
    split at advanced
    · obtain ⟨selected, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, marked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨keep, marked⟩ := mark_root marked
      refine ⟨add1_ok _ _ moved, keep, fun value ⟨id, found, valueAt, bounded⟩ => ?_⟩
      subst value
      obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ read
      rw [List.getElem?_eq_getElem inside, ← atIndex] at found
      cases Option.some.inj found
      exact marked bounded
    · cases Result.ok_injective advanced


private theorem closure_roots
    {rows : alloc.vec.Vec opt.facts.FunctionCalls} {nf : Usize} {old new : Bits}
    (ran : opt.facts.CallInfo.new_loop3 nf rows 0#usize old = ok new) :
    (∀ id, bmem old id = true → bmem new id = true) ∧
      ∀ i < nf.val, ∀ row, rows.val[i]? = some row →
        ∀ id ∈ row.made.val, id.val < nf.val → bmem new id.val = true := by
  unfold opt.facts.CallInfo.new_loop3 at ran
  refine loop_partial _
    (fun state : Usize × Bits =>
      (∀ id, bmem old id = true → bmem state.2 id = true) ∧
        ∀ i < state.1.val, ∀ row, rows.val[i]? = some row →
          ∀ id ∈ row.made.val, id.val < nf.val → bmem state.2 id.val = true)
    (fun bits =>
      (∀ id, bmem old id = true → bmem bits id = true) ∧
        ∀ i < nf.val, ∀ row, rows.val[i]? = some row →
          ∀ id ∈ row.made.val, id.val < nf.val → bmem bits id.val = true)
    ?_ _ ⟨fun _ found => found, ?_⟩ _ ran
  · rintro ⟨cursor, roots⟩ ⟨preserved, prior⟩
    constructor
    · intro out stopped
      simp only [opt.facts.CallInfo.new_loop3.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i past
        cases Result.ok_injective stopped
        have complete : nf.val ≤ cursor.val := by simpa using past
        exact ⟨preserved, fun i inside => prior i (inside.trans_le complete)⟩
    · rintro ⟨next, result⟩ advanced
      simp only [opt.facts.CallInfo.new_loop3.body] at advanced
      split at advanced
      · obtain ⟨row, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, marked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, inc, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        have count := add1_ok _ _ inc
        obtain ⟨keep, marks⟩ := made_roots marked
        refine ⟨fun id hit => keep id (preserved id hit), fun i inside actual stored id present bounded => ?_⟩
        change i < next.val at inside
        by_cases same : i = cursor.val
        · subst i
          obtain ⟨fits, rowAt⟩ := vidx_ok _ _ _ read
          rw [List.getElem?_eq_getElem fits, ← rowAt] at stored
          cases Option.some.inj stored
          exact marks id present bounded
        · exact keep id.val (prior i (show i < cursor.val by omega) actual stored id present bounded)
      · cases Result.ok_injective advanced
  · intro i inside
    simp at inside

/-- Every in-range entry in the program's declaration tables or in the
collected closure targets is marked by the production call information. -/
theorem call_info_root_bits {p : ssa.SsaProgram} {provided : alloc.vec.Vec opt.facts.FunctionCalls}
    {info : opt.facts.CallInfo} (ran : opt.facts.CallInfo.new p provided = ok info) :
    (∀ m n a id, (m, n, a, id) ∈ p.exports.val → id.val < p.functions.val.length →
      bmem info.roots id.val = true) ∧
    (∀ id ∈ p.on_load.val, id.val < p.functions.val.length → bmem info.roots id.val = true) ∧
    ∀ i < p.functions.val.length, ∀ row, info.calls.val[i]? = some row →
      ∀ id ∈ row.made.val, id.val < p.functions.val.length → bmem info.roots id.val = true := by
  simp only [opt.facts.CallInfo.new] at ran
  obtain ⟨rows, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, exports, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, loads, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, made, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨_, exportMarked⟩ := export_roots exports
  obtain ⟨keepExports, loadMarked⟩ := declared_roots loads
  obtain ⟨keepLoads, closures⟩ := closure_roots made
  exact ⟨fun m n a id listed bounded => keepLoads _ (keepExports _ (exportMarked m n a id listed bounded)),
    fun id listed bounded => keepLoads _ (loadMarked id listed bounded), closures⟩

end BeamcProofs.Opt.Extracted.FactRoots
