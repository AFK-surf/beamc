import BeamcProofs.Opt.Extracted.SroaCalls

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Functions)
open MergeBlocks (clone_vals)

private theorem increment_count {before after : U32} (add : before + 1#u32 = ok after) :
    after.val = before.val + 1 := by
  have spec := UScalar.add_equiv before 1#u32
  rw [add] at spec
  simp at spec
  simpa using spec.2.1

structure ResultAllocation (before after : Functions) (gi : Usize) (arity : Nat) (ids : Values) : Prop where
  count : ids.val.length = arity
  blocks : ∀ j : Nat, (after.val[j]?).map ssa.SsaFunction.blocks = (before.val[j]?).map ssa.SsaFunction.blocks
  other : ∀ j : Nat, j ≠ gi.val → after.val[j]? = before.val[j]?
  extended : ∀ fn, before.val[gi.val]? = some fn → ∃ fn', after.val[gi.val]? = some fn' ∧
    fn' = { fn with val_types := fn'.val_types } ∧
    fn'.val_types.val = fn.val_types.val ++ List.replicate ids.val.length .Term ∧
    ∀ (j : Nat) id, ids.val[j]? = some id → id.val = (fn.val_types.val.length + j) % 2 ^ 32

/-- The production result allocation changes the selected caller's value
types and facts, preserving the located instruction until replacement. -/
theorem allocate_results {before after : Functions} {facts updated : opt.facts.Facts} {gi wid : Usize}
    {arity : U32} {ids : Values}
    (run : opt.sroa.rewrite_calls_loop1_loop0 before facts gi wid arity
      (alloc.vec.Vec.with_capacity _ (UScalar.cast .Usize arity)) 0#u32 = ok (after, updated, ids)) :
    ResultAllocation before after gi arity.val ids := by
  unfold opt.sroa.rewrite_calls_loop1_loop0 at run
  refine loop_partial _ (fun (fs, _, values, i) => i ≤ arity ∧ ResultAllocation before fs gi i.val values)
    (fun (fs, _, values) => ResultAllocation before fs gi arity.val values) ?_ _ ?_ _ run
  · rintro ⟨fs, fx, values, i⟩ ⟨within, prior⟩
    constructor
    · intro out stop
      simp only [opt.sroa.rewrite_calls_loop1_loop0.body] at stop
      split at stop
      · simp [bind_eq_ok] at stop
      · rename_i beyond
        have eq : i = arity := le_antisymm within (le_of_not_gt beyond)
        cases Result.ok_injective stop
        exact eq ▸ prior
    · rintro ⟨fs', fx', values', i'⟩ advance
      simp only [opt.sroa.rewrite_calls_loop1_loop0.body] at advance
      split at advance
      · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨cur, put⟩, opened, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨⟨fresh, changed, _⟩, allocated, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, pushed, advance⟩ := (bind_eq_ok _ _ _).mp advance
        obtain ⟨_, inc, advance⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective advance
        have count := increment_count inc
        obtain ⟨curAt, rfl⟩ := open_row opened
        have keeps := (InlineValues.allocate_shape allocated).2.1
        have shape := InlineValues.allocate_shape allocated
        refine ⟨by scalar_tac, ⟨by simp [push_ok _ _ _ pushed, prior.count, count], ?_, ?_, ?_⟩⟩
        · intro j
          rw [alloc.vec.Vec.set_val_eq]
          by_cases same : j = gi.val
          · subst j
            rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp curAt).1, Option.map_some, keeps]
            simpa only [curAt, Option.map_some] using prior.blocks gi.val
          · rw [List.getElem?_set_ne (Ne.symm same)]
            exact prior.blocks j
        · intro j other
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other.symm]
          exact prior.other j other
        · intro fn0 at0
          obtain ⟨fn', at', header, types, ids⟩ := prior.extended fn0 at0
          rw [at'] at curAt
          cases Option.some.inj curAt
          refine ⟨changed, ?_, ?_, ?_, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at').1]
          · have freshShape : changed = { cur with val_types := changed.val_types } := by
              unfold opt.rewrite.new_val at allocated
              obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
              cases Result.ok_injective allocated
              rfl
            rw [freshShape, header]
          · rw [shape.2.2, types, push_ok _ _ _ pushed]
            simp [List.replicate_succ']
          · intro j id found
            rw [push_ok _ _ _ pushed] at found
            rw [List.getElem?_append] at found
            split at found
            · exact ids j id found
            · rename_i beyond
              rw [List.getElem?_singleton] at found
              split at found
              · cases Option.some.inj found
                rw [shape.1, UScalar.cast_val_eq]
                have lenEq : cur.val_types.val.length = fn0.val_types.val.length + values.val.length := by
                  rw [types]; simp
                simp only [alloc.vec.Vec.len_val]
                have hj : j = values.val.length := by omega
                subst hj
                exact congrArg (· % 2 ^ 32) lenEq
              · cases found
      · cases Result.ok_injective advance
  · refine ⟨by scalar_tac, ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun fn at_ => ⟨fn, at_, rfl, ?_, ?_⟩⟩⟩
    · simp [alloc.vec.Vec.with_capacity]
    · simp [alloc.vec.Vec.with_capacity]

/-- Evidence for one actual re-located caller edit. The replacement keeps
arguments and exception target, and the extracted pass applies its own
projection substitution table to the filtered blocks. -/
structure CallEdit (before after : Functions) (gi fi wid : Usize) (arity : U32) (tuple : ssa.ValId) where
  caller : ssa.SsaFunction
  callerAt : before.val[gi.val]? = some caller
  block : Usize
  index : Usize
  location : Location caller.blocks fi tuple (block, index)
  args : Values
  fail : Option ssa.BlockId
  old : ssa.SsaBlock
  oldAt : caller.blocks.val[block.val]? = some old
  original : ssa.SsaInstr
  originalAt : old.instrs.val[index.val]? = some original
  onlyResult : ∃ ids callee, ids.val = [tuple] ∧ original = .CallDirect ids callee args fail
  results : Values
  allocated : Functions
  allocations : ResultAllocation before allocated gi arity.val results
  current : ssa.SsaFunction
  currentAt : allocated.val[gi.val]? = some current
  replaced : Blocks
  replacedAt : ∃ row, replaced.val[block.val]? = some row ∧
    row.instrs.val[index.val]? = some (.CallDirect results (UScalar.cast .U32 wid) args fail)
  replacedShape : replaced = current.blocks.set block
    { old with instrs := old.instrs.set index (.CallDirect results (UScalar.cast .U32 wid) args fail) }
  substBefore : Values
  initialSubst : opt.rewrite.identity_subst current.val_types.len = ok substBefore
  filtered : Blocks
  substAfter : Values
  projectionPass : opt.sroa.rewrite_calls_loop1_loop1 tuple results replaced substBefore 0#usize =
    ok (filtered, substAfter)
  updated : ssa.SsaFunction
  aliases : Slice ssa.ValId
  substitute : opt.rewrite.apply_subst { current with blocks := filtered } substAfter.deref_mut.1 = ok (updated, aliases)
  finish : after = allocated.set gi updated

/-- A single production iteration either skips a missing site or records
a fresh multi-result call and all subsequent edits in the real loop. -/
inductive CallIteration (before after : Functions) (gi fi wid : Usize) (arity : U32) : Prop where
  | skip : after = before → CallIteration before after gi fi wid arity
  | replace {tuple : ssa.ValId} : CallEdit before after gi fi wid arity tuple →
      CallIteration before after gi fi wid arity

set_option maxHeartbeats 2400000 in
/-- A production iteration either keeps the table or edits the call of the
tuple its site recorded. -/
theorem call_iteration {gi fi wid i : Usize} {arity n : U32}
    {sites : Sites} {before : Functions} {facts : opt.facts.Facts} {flow}
    (run : opt.sroa.rewrite_calls_loop1.body gi fi wid arity sites before facts n i =
      ok flow) :
    match flow with
    | .cont (after, _, _, _) => after = before ∨
        ∃ site, sites.val[i.val]? = some site ∧ Nonempty (CallEdit before after gi fi wid arity site.2.2)
    | .done (after, _, _) => after = before := by
  simp only [opt.sroa.rewrite_calls_loop1.body] at run
  split at run
  · obtain ⟨⟨siteBlock, siteIndex, tuple⟩, siteRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨originalFn, originalRead, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨found, locator, run⟩ := (bind_eq_ok _ _ _).mp run
    cases found with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact .inl rfl
    | some located =>
      obtain ⟨b, index⟩ := located
      obtain ⟨_, cast, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨grown, _, results⟩, allocated, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨fn, putFn⟩, openedFn, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨row, putRow⟩, openedRow, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨instr, putInstr⟩, openedInstr, run⟩ := (bind_eq_ok _ _ _).mp run
      have capacity := Result.ok_injective (by simpa only [lift] using cast)
      rw [← capacity] at allocated
      have allotment := allocate_results allocated
      have location := find_site_sound locator
      obtain ⟨oldRow, oldInstr, rowAt, instrAt, call⟩ := location
      have fnAt := (open_row openedFn).1
      have oldFn := read_row originalRead
      have sameBlocks : fn.blocks = originalFn.blocks := by
        have shape := allotment.blocks gi.val
        rw [fnAt, oldFn] at shape
        exact Option.some.inj shape
      have rowEq := Option.some.inj ((open_row openedRow).1.symm.trans (by rwa [sameBlocks]))
      subst row
      have instrEq := Option.some.inj ((open_row openedInstr).1.symm.trans instrAt)
      subst instr
      obtain ⟨ids, callee, args, fail, instrShape, _, one⟩ := direct_result_sound call
      rw [instrShape] at run
      obtain ⟨newInstr, replacement, run⟩ := (bind_eq_ok _ _ _).mp run
      change Std.bind (alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone results) _ = _ at replacement
      rw [clone_vals, bind_ok] at replacement
      obtain ⟨_, castId, replacement⟩ := (bind_eq_ok _ _ _).mp replacement
      have idEq := Result.ok_injective (by simpa only [lift] using castId)
      cases Result.ok_injective replacement
      obtain ⟨initialSubst, identity, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨filtered, aliases⟩, projection, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨aliasSlice, _⟩, openedAliases, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨finished, finalAliases⟩, substitution, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨_, rfl⟩ := open_row openedFn
      have aliasEq : aliasSlice = aliases.deref_mut.1 := by
        have read := Result.ok_injective (by simpa only [lift] using openedAliases)
        exact (congrArg Prod.fst read).symm
      refine .inr ⟨(siteBlock, siteIndex, tuple), read_row siteRead, ⟨{
        caller := originalFn
        callerAt := oldFn
        block := b
        index := index
        location := ⟨oldRow, oldInstr, rowAt, instrAt, call⟩
        args := args
        fail := fail
        old := oldRow
        oldAt := rowAt
        original := oldInstr
        originalAt := instrAt
        onlyResult := ⟨ids, callee, one, instrShape⟩
        results := results
        allocated := grown
        allocations := allotment
        current := fn
        currentAt := fnAt
        replaced := putRow { oldRow with instrs := putInstr (.CallDirect results (UScalar.cast .U32 wid) args fail) }
        replacedAt := ?_
        replacedShape := by rw [(open_row openedRow).2, (open_row openedInstr).2]
        substBefore := initialSubst
        initialSubst := identity
        filtered := filtered
        substAfter := aliases
        projectionPass := ?_
        updated := finished
        aliases := finalAliases
        substitute := by simpa only [aliasEq] using substitution
        finish := rfl
      }⟩⟩
      · exact ⟨_, written_row openedRow, written_row openedInstr⟩
      · simpa only [idEq] using projection
  · cases Result.ok_injective run
    rfl

theorem CallIteration.of_flow {before after : Functions} {gi fi wid : Usize} {arity : U32} {sites : Sites}
    {i : Usize} (step : after = before ∨
      ∃ site, sites.val[i.val]? = some site ∧ Nonempty (CallEdit before after gi fi wid arity site.2.2)) :
    CallIteration before after gi fi wid arity := by
  rcases step with same | ⟨_, _, ⟨edit⟩⟩
  · exact .skip same
  · exact .replace edit

theorem CallIteration.other {before after : Functions} {gi fi wid : Usize} {arity : U32}
    (edit : CallIteration before after gi fi wid arity) {j : Nat} (other : j ≠ gi.val) :
    after.val[j]? = before.val[j]? := by
  cases edit with
  | skip same => rw [same]
  | replace edit =>
    rw [edit.finish, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne other.symm]
    exact edit.allocations.other j other

/-- The complete production scan can edit its caller but preserves every
other function in the table, including the original-signature wrapper. -/
theorem rewrite_calls_other {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {gi fi wid : Usize} {arity count : U32} {j : Nat} (other : j ≠ gi.val)
    (run : opt.sroa.rewrite_calls p facts gi fi wid arity = ok (count, q, updated)) :
    q.functions.val[j]? = p.functions.val[j]? := by
  simp only [opt.sroa.rewrite_calls] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sites, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨output, _, _⟩, rewritten, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  unfold opt.sroa.rewrite_calls_loop1 at rewritten
  refine loop_partial _ (fun (fs, _, _, _) => fs.val[j]? = p.functions.val[j]?)
    (fun (fs, _, _) => fs.val[j]? = p.functions.val[j]?) ?_ _ rfl _ rewritten
  rintro ⟨fs, fx, n, i⟩ prior
  constructor
  · rintro ⟨out, _, _⟩ stop
    have unchanged : out = fs := call_iteration stop
    exact unchanged ▸ prior
  · rintro ⟨fs', fx', n', i'⟩ advance
    exact ((CallIteration.of_flow (call_iteration advance)).other other).trans prior

/-- A finite sequence of single-call edits, none of them in the wrapper. -/
inductive CallChain (fi wid : Usize) (arity : U32) : Functions → Functions → Prop where
  | refl (fs : Functions) : CallChain fi wid arity fs fs
  | tail {a b c : Functions} {gi : Usize} : CallChain fi wid arity a b → CallIteration b c gi fi wid arity →
      gi.val ≠ fi.val → CallChain fi wid arity a c

theorem CallChain.trans {fi wid : Usize} {arity : U32} {a b c : Functions}
    (first : CallChain fi wid arity a b) (second : CallChain fi wid arity b c) : CallChain fi wid arity a c := by
  induction second with
  | refl => exact first
  | tail _ edit other ih => exact .tail ih edit other

/-- Every edit of a chain keeps the wrapper row. -/
theorem CallChain.wrapper {fi wid : Usize} {arity : U32} {a b : Functions} (chain : CallChain fi wid arity a b) :
    b.val[fi.val]? = a.val[fi.val]? := by
  induction chain with
  | refl => rfl
  | tail _ edit other ih => exact (edit.other (Ne.symm other)).trans ih

/-- Every use of the tuple in the function is an in-range projection. -/
def Recorded (g : ssa.SsaFunction) (t : ssa.ValId) (arity : U32) : Prop :=
  ∀ row ∈ g.blocks.val, BlockTupleUses row t arity

/-- A recorded site: the tuple of a call of `fi`, used only by in-range
projections. -/
def RecordedSite (g : ssa.SsaFunction) (fi : Usize) (arity : U32) (t : ssa.ValId) : Prop :=
  Recorded g t arity ∧ ∃ pos, Location g.blocks fi t pos

private theorem record_row {fi b : Usize} {arity : U32} {g : ssa.SsaFunction} {sites out : Sites} {i : Usize}
    (known : ∀ s ∈ sites.val, RecordedSite g fi arity s.2.2)
    (run : opt.sroa.rewrite_calls_loop0_loop0 fi arity sites g.id g.mod_atom g.fun_atom g.arity g.conv
      g.param_types g.ret_types g.blocks g.val_types b i = ok out) :
    ∀ s ∈ out.val, RecordedSite g fi arity s.2.2 := by
  unfold opt.sroa.rewrite_calls_loop0_loop0 at run
  refine loop_partial _ (fun (cur, _) => ∀ s ∈ cur.val, RecordedSite g fi arity s.2.2)
    (fun cur => ∀ s ∈ cur.val, RecordedSite g fi arity s.2.2) ?_ _ known _ run
  rintro ⟨cur, j⟩ prior
  constructor
  · intro final stop
    simp only [opt.sroa.rewrite_calls_loop0_loop0.body] at stop
    obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨next, j'⟩ advance
    simp only [opt.sroa.rewrite_calls_loop0_loop0.body] at advance
    obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
    split at advance
    · obtain ⟨recorded, record, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      rcases record_site_sound record with same | ⟨t, shape, location, uses⟩
      · rw [same]; exact prior
      · intro s member
        rw [shape] at member
        rcases List.mem_append.mp member with old | new
        · exact prior s old
        · rw [List.mem_singleton] at new
          subst new
          exact ⟨uses, _, location⟩
    · cases Result.ok_injective advance

/-- **Every recorded site's tuple is used only by in-range projections.** -/
theorem record_sites {fi : Usize} {arity : U32} {g : ssa.SsaFunction} {sites : Sites}
    (run : opt.sroa.rewrite_calls_loop0 fi arity (alloc.vec.Vec.new _) g 0#usize = ok sites) :
    ∀ s ∈ sites.val, RecordedSite g fi arity s.2.2 := by
  unfold opt.sroa.rewrite_calls_loop0 at run
  refine loop_partial _ (fun (cur, _) => ∀ s ∈ cur.val, RecordedSite g fi arity s.2.2)
    (fun cur => ∀ s ∈ cur.val, RecordedSite g fi arity s.2.2) ?_ _ (by simp) _ run
  rintro ⟨cur, b⟩ prior
  constructor
  · intro final stop
    simp only [opt.sroa.rewrite_calls_loop0.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases Result.ok_injective stop
      exact prior
  · rintro ⟨next, b'⟩ advance
    simp only [opt.sroa.rewrite_calls_loop0.body] at advance
    split at advance
    · obtain ⟨recorded, record, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      exact record_row prior record
    · cases Result.ok_injective advance

/-- One caller's scan: edits of the caller `gi` of tuples recorded in its
function `g` at the start of the scan. -/
inductive CallScan (fi wid : Usize) (arity : U32) (gi : Usize) (g : ssa.SsaFunction) :
    Functions → Functions → Prop where
  | refl (fs : Functions) : CallScan fi wid arity gi g fs fs
  | edit {a b c : Functions} {t : ssa.ValId} : CallScan fi wid arity gi g a b →
      CallEdit b c gi fi wid arity t → RecordedSite g fi arity t → CallScan fi wid arity gi g a c

theorem CallScan.chain {fi wid gi : Usize} {arity : U32} {g : ssa.SsaFunction} {a c : Functions}
    (scan : CallScan fi wid arity gi g a c) (other : gi.val ≠ fi.val) : CallChain fi wid arity a c := by
  induction scan with
  | refl => exact .refl _
  | edit _ edit _ ih => exact .tail ih (.replace edit) other

/-- **The call scan of one caller edits only recorded tuples.** -/
theorem rewrite_calls_scan {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {gi fi wid : Usize} {arity count : U32}
    (run : opt.sroa.rewrite_calls p facts gi fi wid arity = ok (count, q, updated)) :
    ∃ g, p.functions.val[gi.val]? = some g ∧ CallScan fi wid arity gi g p.functions q.functions := by
  simp only [opt.sroa.rewrite_calls] at run
  obtain ⟨g, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sites, recordedSites, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨output, _, _⟩, rewritten, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  have recorded := record_sites recordedSites
  refine ⟨g, read_row read, ?_⟩
  unfold opt.sroa.rewrite_calls_loop1 at rewritten
  refine loop_partial _ (fun (fs, _, _, _) => CallScan fi wid arity gi g p.functions fs)
    (fun (fs, _, _) => CallScan fi wid arity gi g p.functions fs) ?_ _ (.refl _) _ rewritten
  rintro ⟨fs, fx, n, i⟩ prior
  constructor
  · rintro ⟨out, _, _⟩ stop
    have unchanged : out = fs := call_iteration stop
    exact unchanged ▸ prior
  · rintro ⟨fs', fx', n', i'⟩ advance
    rcases call_iteration advance with same | ⟨site, at_, ⟨edit⟩⟩
    · exact same ▸ prior
    · exact .edit prior edit (recorded site (List.mem_of_getElem? at_))

/-- Caller scans, none of them of the wrapper, each from the caller's
function at its start. -/
inductive ScanChain (fi wid : Usize) (arity : U32) : Functions → Functions → Prop where
  | refl (fs : Functions) : ScanChain fi wid arity fs fs
  | scan {a b c : Functions} {gi : Usize} {g : ssa.SsaFunction} : ScanChain fi wid arity a b →
      b.val[gi.val]? = some g → CallScan fi wid arity gi g b c → gi.val ≠ fi.val → ScanChain fi wid arity a c

theorem ScanChain.trans {fi wid : Usize} {arity : U32} {a b c : Functions}
    (first : ScanChain fi wid arity a b) (second : ScanChain fi wid arity b c) : ScanChain fi wid arity a c := by
  induction second with
  | refl => exact first
  | scan _ at_ scan other ih => exact .scan ih at_ scan other

theorem ScanChain.chain {fi wid : Usize} {arity : U32} {a c : Functions}
    (scans : ScanChain fi wid arity a c) : CallChain fi wid arity a c := by
  induction scans with
  | refl => exact .refl _
  | scan _ _ scan other ih => exact ih.trans (scan.chain other)

theorem rewrite_calls_scans {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {gi fi wid : Usize} {arity count : U32} (other : gi.val ≠ fi.val)
    (run : opt.sroa.rewrite_calls p facts gi fi wid arity = ok (count, q, updated)) :
    ScanChain fi wid arity p.functions q.functions := by
  obtain ⟨g, at_, scan⟩ := rewrite_calls_scan run
  exact .scan (.refl _) at_ scan other

/-- The call scan changes only the function table. -/
theorem rewrite_calls_metadata {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {gi fi wid : Usize} {arity count : U32}
    (run : opt.sroa.rewrite_calls p facts gi fi wid arity = ok (count, q, updated)) :
    q = { p with functions := q.functions } := by
  simp only [opt.sroa.rewrite_calls] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨output, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  rfl

end BeamcProofs.Opt.Extracted.Sroa
