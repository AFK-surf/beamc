import BeamcProofs.Mach.SelectBlock

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok)
open BeamcProofs.Sim (LabelAt MState MachStep machLTS)
open BeamcProofs.Spec.Mach (Star)

/-- Recover the input to the actual block selector, including its emitted entry
    label, the production liveness row, and the layout-selected next block. -/
structure SelectedBlock (f : ssa.SsaFunction) (b : Usize) where
  block : ssa.SsaBlock
  before : mach.SelectionState
  entry : mach.Sel
  after : mach.SelectionState
  blockAt : f.blocks.val[b.val]? = some block
  label : entry.ops.val = before.ops.val ++ [.Label (UScalar.cast .U32 b)]
  run : mach.select_block entry b block = ok (after, .Ok ())

private theorem emit_selection_block_selected
    {prog : lower_rt.LowProgram} {f : ssa.SsaFunction} {nt : Slice Bool} {lv : lower_rt.Liveness}
    {before after : mach.SelectionState} {b : Usize} {next first last : U32} {numbering : Bool}
    (hot : before.in_cold = false)
    (run : mach.emit_selection_block prog f nt before lv b next first last =
      ok (after, .Ok numbering)) :
    ∃ row : SelectedBlock f b, row.before = before ∧ row.after = after := by
  unfold mach.emit_selection_block at run
  obtain ⟨ri, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [mach.Sel.from_parts, bind_ok, lift] at run
  obtain ⟨labelled, emitLabel, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨detail, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨block, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨state, r⟩, select, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, readAt⟩ := vidx_ok _ _ _ read
  have rowAt : f.blocks.val[b.val]? = some block := by
    rw [List.getElem?_eq_getElem inside, readAt]
  cases r with
  | Err err => cases Result.ok_injective run
  | Ok success =>
    cases success
    cases Result.ok_injective run
    have rows := (emit_hot_append hot emitLabel).1
    exact ⟨⟨block, before, { labelled with det := detail }, after, rowAt, rows, select⟩, rfl, rfl⟩

/-- Thread a predicate through the production emission order. The callback
    receives the actual ordered block, safepoint range, and selector result. -/
theorem emit_ordered_blocks_preserves
    {prog : lower_rt.LowProgram} {f : ssa.SsaFunction} {nt : Slice Bool}
    {lv : lower_rt.Liveness} {order : Slice Usize} {sp : Slice U32}
    {entry out : mach.SelectionState} {numbering : Bool}
    (I : mach.SelectionState → Usize → Prop)
    (initial : I entry 0#usize)
    (step : ∀ state next i i' b nextBlock first last success, I state i →
      i < order.len → Slice.index_usize order i = ok b →
      mach.next_layout_block order i = ok nextBlock →
      Slice.index_usize sp b = ok first →
      (∃ b', b + 1#usize = ok b' ∧ Slice.index_usize sp b' = ok last) →
      mach.emit_selection_block prog f nt state lv b nextBlock first last =
        ok (next, .Ok success) →
      i + 1#usize = ok i' → I next i')
    (run : mach.emit_ordered_blocks prog f nt entry lv order sp = ok (out, .Ok numbering)) :
    ∃ i, ¬ i < order.len ∧ I out i := by
  let body := fun (p : mach.SelectionState × Bool × Usize) =>
    mach.emit_ordered_blocks_loop.body prog f nt lv order sp p.1 p.2.1 p.2.2
  let Q := fun (p : mach.SelectionState × core.result.Result Bool BeamcCore.Opt.CompileError) =>
    p.2 = .Ok numbering → ∃ i, ¬ i < order.len ∧ I p.1 i
  change loop body (entry, true, 0#usize) = ok (out, .Ok numbering) at run
  refine loop_success body (fun p => I p.1 p.2.2) Q ?_ ?_ _ _ initial run rfl
  · rintro ⟨state, prior, i⟩ ⟨next, numbered, i'⟩ inv h
    simp only [body, mach.emit_ordered_blocks_loop.body] at h
    split at h
    · rename_i within
      obtain ⟨b, read, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨nextBlock, layout, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨first, firstAt, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨b', binc, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨last, lastAt, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨emitted, okBlock⟩, selected, h⟩ := (bind_eq_ok _ _ _).mp h
      cases okBlock with
      | Err err => cases Result.ok_injective h
      | Ok success =>
        obtain ⟨_, indexInc, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
        exact step state next i i' b nextBlock first last success inv within read layout
          firstAt ⟨b', binc, lastAt⟩ selected indexInc
    · cases Result.ok_injective h
  · rintro ⟨state, prior, i⟩ ⟨lastState, r⟩ inv h okFinal
    simp only [body, mach.emit_ordered_blocks_loop.body] at h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨next, okBlock⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases okBlock with
      | Err err =>
        cases Result.ok_injective h
        cases okFinal
      | Ok success =>
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
    · rename_i atEnd
      cases Result.ok_injective h
      exact ⟨i, atEnd, inv⟩

/-- Successful function-block selection exposes the exact filtered layout and
    successful ordered emission, retaining the inputs used to reassemble the
    final selector. A layout may omit blocks eliminated by production fusion. -/
theorem select_function_blocks_emission
    {s out : mach.Sel} {lv : lower_rt.Liveness} {sp : Slice U32} {safepoints : Usize}
    (run : mach.select_function_blocks s lv sp safepoints = ok (.Ok out)) :
    ∃ (order elisionFreeOrder : alloc.vec.Vec Usize) (initialMarks elided : alloc.vec.Vec Bool)
      (p : mach.Plan) (inputs : mach.SelectionInputs) (entry last : mach.SelectionState),
      mach.block_layout s.f s.leaf_skip s.elide_leaf = ok order ∧
      alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) s.f.blocks.len false =
        ok initialMarks ∧
      mach.select_function_blocks_loop0 s.plan s.leaf_skip sp s.f.id s.f.mod_atom s.f.fun_atom
        s.f.arity s.f.conv s.f.param_types s.f.ret_types s.f.blocks s.f.val_types order initialMarks
        0#usize = ok (p, elided) ∧
      mach.select_function_blocks_loop1 order elided (alloc.vec.Vec.with_capacity Usize order.len)
        0#usize = ok elisionFreeOrder ∧
      mach.Sel.into_parts { s with plan := p } = ok (inputs, entry) ∧
      mach.emit_ordered_blocks inputs.prog inputs.f inputs.nothrow entry lv elisionFreeOrder.deref sp =
        ok (last, .Ok true) ∧
      mach.Sel.from_parts inputs last = ok out ∧ out.ops = last.ops := by
  unfold mach.select_function_blocks at run
  obtain ⟨order, horder, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨initialMarks, hmarks, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨p, elided⟩, hplan, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨filtered, hfilter, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨inputs, entry⟩, hparts, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨last, result⟩, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
  cases result with
  | Err err =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
      (core.result.Result.Err err))) _ = _ at run
    rw [bind_ok] at run
    change Std.bind (ok err) _ = _ at run
    rw [bind_ok] at run
    cases Result.ok_injective run
  | Ok numbered =>
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue numbered)) _ = _ at run
    rw [bind_ok] at run
    cases numbered
    · simp only [Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
    · simp only [ite_true] at run
      obtain ⟨count, _, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [lift, bind_ok] at run
      split at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
      · obtain ⟨_, hfinal, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
        have ops : out.ops = last.ops := by
          cases Result.ok_injective hfinal
          rfl
        exact ⟨order, filtered, initialMarks, elided, p, inputs, entry, last, horder,
          hmarks, hplan, hfilter, hparts, hemit, hfinal, ops⟩

/-- A selected block and its entry address in the final emitted stream. -/
structure AlignedBlock (f : ssa.SsaFunction) (code : List mach.MachOp) (b : Usize) where
  selected : SelectedBlock f b
  prefixEq : ∃ suffix, code = selected.after.ops.val ++ suffix
  entryAt : LabelAt code (UScalar.cast .U32 b) selected.before.ops.val.length

theorem alignedBlock_append {f : ssa.SsaFunction} {code : List mach.MachOp} {b : Usize}
    (row : AlignedBlock f code b) (tail : List mach.MachOp) :
    Nonempty (AlignedBlock f (code ++ tail) b) := by
  obtain ⟨suffix, rows⟩ := row.prefixEq
  have pos : row.selected.before.ops.val.length < code.length :=
    BeamcProofs.Sim.getSome_lt row.entryAt
  exact ⟨⟨row.selected, ⟨suffix ++ tail, (congrArg (fun xs => xs ++ tail) rows).trans (List.append_assoc _ _ _)⟩,
    by rw [LabelAt, List.getElem?_append_left pos]; exact row.entryAt⟩⟩

/-- A local layout invariant tied to actual block emissions. The resulting
    stream still starts with the previous stream and this block's label. -/
def OrderedBlockStep
    (prog : lower_rt.LowProgram) (f : ssa.SsaFunction) (nt : Slice Bool)
    (lv : lower_rt.Liveness) (order : Slice Usize) (sp : Slice U32)
    (I : mach.SelectionState → Usize → Prop) : Prop :=
  ∀ state next i i' b nextBlock first last success, I state i →
      i < order.len → Slice.index_usize order i = ok b →
      mach.next_layout_block order i = ok nextBlock →
      Slice.index_usize sp b = ok first →
      (∃ b', b + 1#usize = ok b' ∧ Slice.index_usize sp b' = ok last) →
      mach.emit_selection_block prog f nt state lv b nextBlock first last = ok (next, .Ok success) →
      i + 1#usize = ok i' →
      I next i' ∧ next.in_cold = false ∧
        ∃ suffix, next.ops.val = state.ops.val ++ [.Label (UScalar.cast .U32 b)] ++ suffix

/-- Every row in the layout comes from a successful production block
    selection and retains its entry label in the complete hot stream. -/
theorem emit_ordered_blocks_aligned
    {prog : lower_rt.LowProgram} {f : ssa.SsaFunction} {nt : Slice Bool}
    {lv : lower_rt.Liveness} {order : Slice Usize} {sp : Slice U32}
    {entry out : mach.SelectionState} {numbering : Bool}
    (I : mach.SelectionState → Usize → Prop)
    (initial : I entry 0#usize) (hot : entry.in_cold = false)
    (step : OrderedBlockStep prog f nt lv order sp I)
    (run : mach.emit_ordered_blocks prog f nt entry lv order sp = ok (out, .Ok numbering)) :
    ∀ (j : Nat) (b : Usize), order.val[j]? = some b → Nonempty (AlignedBlock f out.ops.val b) := by
  let P := fun (state : mach.SelectionState) (i : Usize) =>
    I state i ∧ state.in_cold = false ∧
      ∀ (j : Nat) (b : Usize), j < i.val → order.val[j]? = some b → Nonempty (AlignedBlock f state.ops.val b)
  have start : P entry 0#usize := ⟨initial, hot, fun j _ bound _ => by scalar_tac⟩
  obtain ⟨atEnd, stop, _, _, rows⟩ := emit_ordered_blocks_preserves P start (by
    rintro state next i i' b nextBlock first last success ⟨inv, hot, previous⟩
      within index layout firstAt lastAt selected advance
    obtain ⟨nextInv, nextHot, tail, labelPrefix⟩ :=
      step state next i i' b nextBlock first last success inv within index layout firstAt lastAt
        selected advance
    refine ⟨nextInv, nextHot, ?_⟩
    have prefixEq : next.ops.val = state.ops.val ++ (.Label (UScalar.cast .U32 b) :: tail) := by
      simpa only [List.append_assoc, List.singleton_append] using labelPrefix
    have numeric := UScalar.add_equiv i 1#usize
    rw [advance] at numeric
    have increment : i'.val = i.val + 1 := by simpa using numeric.2.1
    intro j dst before atOrder
    by_cases prior : j < i.val
    · obtain ⟨known⟩ := previous j dst prior atOrder
      rw [prefixEq]
      exact alignedBlock_append known _
    · have here : j = i.val := by omega
      subst j
      obtain ⟨bound, read⟩ := sidx_ok _ _ _ index
      have same : dst = b := by
        rw [List.getElem?_eq_getElem bound] at atOrder
        exact (Option.some.inj atOrder).symm.trans read.symm
      subst dst
      obtain ⟨row, eqBefore, eqAfter⟩ := emit_selection_block_selected hot selected
      have atLabel : LabelAt next.ops.val (UScalar.cast .U32 b) state.ops.val.length := by
        rw [LabelAt, prefixEq]
        simp
      exact ⟨⟨row, ⟨[], by simp [eqAfter]⟩, by simpa only [eqBefore] using atLabel⟩⟩) run
  intro j b read
  have inside := BeamcProofs.Sim.getSome_lt read
  have before : j < atEnd.val := by scalar_tac
  exact rows j b before read

/-- A source CFG edge includes its actual block and an in-range target. The
    caller's edge relation may inspect source values to select either branch. -/
def SourceBlockEdge {State : Type} (f : ssa.SsaFunction)
    (edge : ssa.SsaBlock → State → Usize → State → Prop)
    (a b : Usize × State) : Prop :=
  ∃ block, f.blocks.val[a.1.val]? = some block ∧ b.1 < f.blocks.len ∧ edge block a.2 b.1 b.2

/-- Compose local block simulations along a source CFG path using the
    addresses established by the production emission loop. Emission order
    determines label addresses, while the source path determines execution
    order. Coverage is explicit because production layout can elide blocks. -/
theorem sel_function_blocks_refines
    {prog : lower_rt.LowProgram} {f : ssa.SsaFunction} {nt : Slice Bool}
    {lv : lower_rt.Liveness} {order : Slice Usize} {sp : Slice U32}
    {entry out : mach.SelectionState} {numbering : Bool}
    (I : mach.SelectionState → Usize → Prop)
    (initial : I entry 0#usize) (hot : entry.in_cold = false)
    (step : OrderedBlockStep prog f nt lv order sp I)
    (run : mach.emit_ordered_blocks prog f nt entry lv order sp = ok (out, .Ok numbering))
    (coverage : ∀ b, b < f.blocks.len → ∃ j : Nat, order.val[j]? = some b)
    (unique : ∀ pc pc' label, LabelAt out.ops.val label pc → LabelAt out.ops.val label pc' → pc = pc')
    {State : Type} (edge : ssa.SsaBlock → State → Usize → State → Prop)
    (R : Usize → State → MState → Prop)
    (localStep : ∀ (src dst : Usize × State) (row : AlignedBlock f out.ops.val src.1) (m : MState),
      dst.1 < f.blocks.len → edge row.selected.block src.2 dst.1 dst.2 →
      R src.1 src.2 m → m.pc = row.selected.before.ops.val.length →
      ∃ B, BlockRefinement row.selected.entry src.1 row.selected.block row.selected.after out.ops.val
        m B (fun _ next => R dst.1 dst.2 next ∧ LabelAt out.ops.val (UScalar.cast .U32 dst.1) next.pc))
    {first last : Usize × State} {m : MState}
    (start : R first.1 first.2 m ∧ LabelAt out.ops.val (UScalar.cast .U32 first.1) m.pc)
    (path : Relation.ReflTransGen (SourceBlockEdge f edge) first last) :
    (∀ b, b < f.blocks.len → Nonempty (AlignedBlock f out.ops.val b)) ∧
      ∃ m', Star (machLTS out.ops.val) m [] m' ∧ R last.1 last.2 m' ∧
        LabelAt out.ops.val (UScalar.cast .U32 last.1) m'.pc := by
  have allRows : ∀ b, b < f.blocks.len → Nonempty (AlignedBlock f out.ops.val b) := by
    intro b inside
    obtain ⟨j, read⟩ := coverage b inside
    exact emit_ordered_blocks_aligned I initial hot step run j b read
  refine ⟨allRows, ?_⟩
  induction path with
  | refl => exact ⟨m, .refl _, start⟩
  | @tail mid dst prev hop ih =>
    obtain ⟨before, trace, related, atSource⟩ := ih
    obtain ⟨srcBlock, read, dstInside, goes⟩ := hop
    have srcInside : mid.1 < f.blocks.len := by
      have bound := BeamcProofs.Sim.getSome_lt read
      scalar_tac
    obtain ⟨row⟩ := allRows mid.1 srcInside
    have sameBlock := Option.some.inj (row.selected.blockAt.symm.trans read)
    have reaches : edge row.selected.block mid.2 dst.1 dst.2 := sameBlock.symm ▸ goes
    have pc := unique _ _ _ atSource row.entryAt
    obtain ⟨B, localRefines⟩ := localStep mid dst row before dstInside reaches related pc
    obtain ⟨m', execution, endState⟩ :=
      sel_block_refines B _ localRefines row.selected.run
    exact ⟨m', trace.trans execution, endState⟩

/-- The production layout, fusion plan, and initial emission state used by
    successful function-block selection. -/
def FunctionBlockLayout (s : mach.Sel) (sp : Slice U32) (filtered : Slice Usize)
    (entry : mach.SelectionState) : Prop :=
  ∃ (order filteredVec : alloc.vec.Vec Usize) (initialMarks elided : alloc.vec.Vec Bool)
    (p : mach.Plan),
    mach.block_layout s.f s.leaf_skip s.elide_leaf = ok order ∧
    alloc.vec.Vec.resize core.clone.CloneBool (alloc.vec.Vec.new Bool) s.f.blocks.len false =
      ok initialMarks ∧
    mach.select_function_blocks_loop0 s.plan s.leaf_skip sp s.f.id s.f.mod_atom s.f.fun_atom
      s.f.arity s.f.conv s.f.param_types s.f.ret_types s.f.blocks s.f.val_types order initialMarks
      0#usize = ok (p, elided) ∧
    mach.select_function_blocks_loop1 order elided (alloc.vec.Vec.with_capacity Usize order.len)
      0#usize = ok filteredVec ∧
    mach.Sel.into_state { s with plan := p } = ok entry ∧ filteredVec.deref = filtered

/-- Compose a source CFG path directly in the code of a successful production
    function-block selection. The entry invariant and coverage are proved for
    the actual filtered order and initial selector state. -/
theorem select_function_blocks_refines
    {s out : mach.Sel} {lv : lower_rt.Liveness} {sp : Slice U32} {safepoints : Usize}
    (run : mach.select_function_blocks s lv sp safepoints = ok (.Ok out))
    (I : mach.SelectionState → Usize → Prop)
    (setup : ∀ filtered entry, FunctionBlockLayout s sp filtered entry →
      I entry 0#usize ∧ entry.in_cold = false ∧
      OrderedBlockStep s.prog s.f s.nothrow lv filtered sp I ∧
      (∀ b, b < s.f.blocks.len → ∃ j : Nat, filtered.val[j]? = some b))
    (unique : ∀ pc pc' label, LabelAt out.ops.val label pc → LabelAt out.ops.val label pc' → pc = pc')
    {State : Type} (edge : ssa.SsaBlock → State → Usize → State → Prop)
    (R : Usize → State → MState → Prop)
    (localStep : ∀ (src dst : Usize × State) (row : AlignedBlock s.f out.ops.val src.1) (m : MState),
      dst.1 < s.f.blocks.len → edge row.selected.block src.2 dst.1 dst.2 →
      R src.1 src.2 m → m.pc = row.selected.before.ops.val.length →
      ∃ B, BlockRefinement row.selected.entry src.1 row.selected.block row.selected.after out.ops.val
        m B (fun _ next => R dst.1 dst.2 next ∧ LabelAt out.ops.val (UScalar.cast .U32 dst.1) next.pc))
    {first last : Usize × State} {m : MState}
    (start : R first.1 first.2 m ∧ LabelAt out.ops.val (UScalar.cast .U32 first.1) m.pc)
    (path : Relation.ReflTransGen (SourceBlockEdge s.f edge) first last) :
    (∀ b, b < s.f.blocks.len → Nonempty (AlignedBlock s.f out.ops.val b)) ∧
      ∃ m', Star (machLTS out.ops.val) m [] m' ∧ R last.1 last.2 m' ∧
        LabelAt out.ops.val (UScalar.cast .U32 last.1) m'.pc := by
  obtain ⟨order, filtered, marks, elided, plan, inputs, entry, emitted, horder, hmarks, hplan,
    hfilter, hparts, hemit, _, ops⟩ := select_function_blocks_emission run
  have inputFields : inputs = ⟨s.prog, s.f, s.ri, s.nothrow⟩ :=
    congrArg Prod.fst (Result.ok_injective hparts).symm
  subst inputs
  have initialState : mach.Sel.into_state { s with plan := plan } = ok entry := by
    cases Result.ok_injective hparts
    rfl
  obtain ⟨initial, hot, step, coverage⟩ := setup filtered.deref entry
    ⟨order, filtered, marks, elided, plan, horder, hmarks, hplan, hfilter, initialState, rfl⟩
  rw [ops] at unique localStep start ⊢
  exact sel_function_blocks_refines I initial hot step hemit coverage unique edge R localStep start path

end BeamcProofs.Mach.SelectRefinement
