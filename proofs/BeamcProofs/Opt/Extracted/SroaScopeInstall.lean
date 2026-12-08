import BeamcProofs.Opt.Extracted.SroaScopeChain
/-
  Appending the worker and installing the wrapper keep the table
  scope-ready.

  The worker has the original's rows with some terminators turned into
  returns: the same definitions and instruction reads, and no more edges, so
  it keeps the original's readiness (`SameRows.scope_ready`). A converted
  return reads the operands of the tuple constructor defining the returned
  value, which comes before the return and reads them in scope
  (`AppliedOne.worker_term_scoped`). The wrapper defines its parameters, the
  call's results and the boxed tuple, as the values counted in order from
  zero; its call reads the parameters, its box reads the results, and its
  return reads the box (`TupleWrapper.scope_ready`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open Specret (Values Blocks Functions Instructions)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations verifierBlockDefinitions)
open MergeBlocksPreds (sideExit exitTargets armTargets blockTargets)
open SinkLayout (UniqueDefs Defines DefBefore Scoped BlockEdge Reach Dom)

/-- Two functions with the same rows, up to fewer edges. -/
structure SameRows (f g : ssa.SsaFunction) : Prop where
  length : g.blocks.val.length = f.blocks.val.length
  rows : ∀ (j : Nat) (rg : ssa.SsaBlock), g.blocks.val[j]? = some rg →
    ∃ rf, f.blocks.val[j]? = some rf ∧ rg.params = rf.params ∧ rg.instrs = rf.instrs
  edges : ∀ x y, BlockEdge g x y → BlockEdge f x y
  types : g.val_types = f.val_types

theorem SameRows.row {f g : ssa.SsaFunction} (same : SameRows f g) {j : Nat} {rf : ssa.SsaBlock}
    (at_ : f.blocks.val[j]? = some rf) : ∃ rg, g.blocks.val[j]? = some rg ∧ rg.params = rf.params ∧ rg.instrs = rf.instrs := by
  have inside : j < g.blocks.val.length := by rw [same.length]; exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨rg, atG⟩ : ∃ rg, g.blocks.val[j]? = some rg := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨rf', atF, params, instrs⟩ := same.rows j rg atG
  rw [at_] at atF
  cases Option.some.inj atF
  exact ⟨rg, atG, params, instrs⟩

theorem SameRows.defines {f g : ssa.SsaFunction} (same : SameRows f g) {v : ssa.ValId} {b : Nat} {p : Option Nat}
    (defines : Defines f v b p) : Defines g v b p := by
  cases p with
  | none =>
    obtain ⟨blk, at_, member⟩ := defines
    obtain ⟨rg, atG, params, _⟩ := same.row at_
    exact ⟨rg, atG, params ▸ member⟩
  | some k =>
    obtain ⟨blk, x, at_, atK, member⟩ := defines
    obtain ⟨rg, atG, _, instrs⟩ := same.row at_
    exact ⟨rg, x, atG, instrs ▸ atK, member⟩

theorem SameRows.def_before {f g : ssa.SsaFunction} (same : SameRows f g) {v : ssa.ValId} {b k : Nat}
    (before : DefBefore f v b k) : DefBefore g v b k := by
  obtain ⟨b', p, defines, order⟩ := before
  refine ⟨b', p, same.defines defines, ?_⟩
  rcases order with near | ⟨different, dominates⟩
  · exact .inl near
  · refine .inr ⟨different, ?_⟩
    rcases dominates with root | blocked
    · exact .inl root
    · exact .inr fun avoids => blocked (path_mono (fun _ _ step => ⟨same.edges _ _ step.1, step.2⟩) avoids)

theorem SameRows.small {f g : ssa.SsaFunction} (same : SameRows f g) (small : Small f) : Small g := by
  refine ⟨same.length ▸ small.1, fun rg member => ?_⟩
  obtain ⟨j, atG⟩ := List.getElem?_of_mem member
  obtain ⟨rf, atF, _, instrs⟩ := same.rows j rg atG
  rw [instrs]
  exact small.2 rf (List.mem_of_getElem? atF)

/-- **Same rows, fewer edges: unique definitions, value bounds and
instruction scope carry over.** -/
theorem SameRows.scope_ready {f g : ssa.SsaFunction} (same : SameRows f g)
    (ready : UniqueDefs f ∧ DefsBelow f ∧ Scoped f) : UniqueDefs g ∧ DefsBelow g ∧ Scoped g := by
  obtain ⟨unique, below, inScope⟩ := ready
  have defsEq : g.blocks.val.flatMap verifierBlockDefinitions = f.blocks.val.flatMap verifierBlockDefinitions := by
    apply flatMap_of_map
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_map]
    cases atG : g.blocks.val[j]? with
    | none =>
      have outside := List.getElem?_eq_none_iff.mp atG
      rw [List.getElem?_eq_none (by rw [← same.length]; exact outside)]
    | some rg =>
      obtain ⟨rf, atF, params, instrs⟩ := same.rows j rg atG
      rw [atF]
      simp [verifierBlockDefinitions, params, instrs]
  refine ⟨?_, ?_, ?_⟩
  · unfold UniqueDefs
    rw [defsEq]
    exact unique
  · intro rg member v defined
    obtain ⟨j, atG⟩ := List.getElem?_of_mem member
    obtain ⟨rf, atF, params, instrs⟩ := same.rows j rg atG
    rw [same.types]
    exact below rf (List.mem_of_getElem? atF) v (by simpa [verifierBlockDefinitions, params, instrs] using defined)
  · intro b rg atG reached k x us atK listed v member
    have reachedF : Reach f b := path_mono same.edges reached
    obtain ⟨rf, atF, _, instrs⟩ := same.rows b rg atG
    exact same.def_before (inScope b rf atF reachedF k x us (instrs ▸ atK) listed v member)

theorem armTargets_return (values : alloc.vec.Vec ssa.ValId) : armTargets (.Return values) = [] := by
  rw [MergeBlocksPreds.armTargets_eq (arms := alloc.vec.Vec.new _) rfl]
  rfl

variable {p q : ssa.SsaProgram} {fi : Usize} {arity : U32}

/-- The worker has the original's rows, up to returns. -/
theorem AppliedOne.worker_same (out : AppliedOne p q fi arity) : SameRows out.original out.worker := by
  have rows := out.worker_rows
  refine ⟨out.workerLength, fun j rg at_ => ?_, fun x y edge => ?_, by rw [out.workerHeader]⟩
  · obtain ⟨rf, atF, params, instrs, _⟩ := rows.rows j rg at_
    exact ⟨rf, atF, params, instrs⟩
  · obtain ⟨rg, atG, target⟩ := edge
    obtain ⟨rf, atF, _, instrs, term⟩ := rows.rows x rg atG
    refine ⟨rf, atF, ?_⟩
    unfold blockTargets exitTargets at target ⊢
    rw [instrs] at target
    rcases List.mem_append.mp target with exit | arm
    · exact List.mem_append_left _ exit
    · rcases term with same | ⟨values, isReturn⟩
      · rw [same] at arm
        exact List.mem_append_right _ arm
      · rw [isReturn, armTargets_return] at arm
        cases arm

/-- Pushing a vector onto an empty one gives the vector. -/
theorem push_all_new (args : alloc.vec.Vec ssa.ValId) :
    ∃ r, opt.ir.push_all args.deref (alloc.vec.Vec.new ssa.ValId) = ok r ∧ r.val = args.val := by
  obtain ⟨r, run, val⟩ := FullPassSound.Dce.push_all_suffix args.deref (alloc.vec.Vec.new _) 0#usize
    (by simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val])
  exact ⟨r, by unfold opt.ir.push_all; exact run, by simpa [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] using val⟩

/-- A definition before a site before a position is before the position. -/
theorem DefBefore.trans_site {g : ssa.SsaFunction} {e : ssa.ValId} {m km b k : Nat} (reached : Reach g b)
    (first : DefBefore g e m km) (second : (m = b ∧ km < k) ∨ (m ≠ b ∧ Dom g m b)) : DefBefore g e b k := by
  obtain ⟨b', p, defines, order⟩ := first
  refine ⟨b', p, defines, ?_⟩
  cases p with
  | none =>
    have order' : (b' = m ∧ 0 < km + 1) ∨ (b' ≠ m ∧ Dom g b' m) := by
      rcases order with ⟨same, _⟩ | far
      · exact .inl ⟨same, by omega⟩
      · exact .inr far
    have second' : (m = b ∧ km + 1 < k + 1) ∨ (m ≠ b ∧ Dom g m b) := by
      rcases second with ⟨same, lt⟩ | far
      · exact .inl ⟨same, by omega⟩
      · exact .inr far
    rcases order_trans reached order' second' with ⟨same, _⟩ | far
    · exact .inl ⟨same, fun _ none => by cases none⟩
    · exact .inr far
  | some kd =>
    have order' : (b' = m ∧ kd < km) ∨ (b' ≠ m ∧ Dom g b' m) := by
      rcases order with ⟨same, lt⟩ | far
      · exact .inl ⟨same, lt kd rfl⟩
      · exact .inr far
    rcases order_trans reached order' second with ⟨same, lt⟩ | far
    · exact .inl ⟨same, fun _ found => by cases found; exact lt⟩
    · exact .inr far

/-- **The worker keeps terminator reads in scope.** A converted return reads
the operands of the tuple constructor that defines the returned value, which
comes before the return and reads them in scope. -/
theorem AppliedOne.worker_term_scoped (out : AppliedOne p q fi arity) (ready : ScopeReady out.original) :
    TermScoped out.worker := by
  obtain ⟨unique, _, inScope, termScoped, small⟩ := ready
  have same := out.worker_same
  intro b rg atG reachedW us listed v member
  have reached : Reach out.original b := path_mono same.edges reachedW
  obtain ⟨rf, atF, _, instrs⟩ := same.rows b rg atG
  obtain ⟨edited, atE, ret⟩ := out.returnRows b rf atF
  rw [atG] at atE
  cases Option.some.inj atE
  rw [instrs]
  apply same.def_before
  cases ret with
  | retained _ => exact termScoped b _ atF reached us listed v member
  | @elements value values elems isReturn single lookup _ =>
    simp only [opt.ir.term_uses] at listed
    rw [FactOperands.append_uses listed] at member
    simp only [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] at member
    obtain ⟨us0, listed0, val0⟩ := push_all_new values
    have readsValue : DefBefore out.original value b rf.instrs.val.length :=
      termScoped b rf atF reached us0 (by rw [isReturn]; exact listed0) value (by rw [val0, single]; simp)
    obtain ⟨block, index, row, dst, stack, entry, rowAt, instrAt⟩ := tuple_elems_sound lookup
    obtain ⟨bb, ii, row', x, bVal, iVal, rowAt', instrAt', defined⟩ :=
      def_sites_sound out.candidate.definitionsAre value block index (by simpa [BeamcProofs.Ssa.deref_val] using entry)
    have bbIs : bb = block.val := by
      have := (List.getElem?_eq_some_iff.mp rowAt').1
      have := small.1
      rw [bVal, Nat.mod_eq_of_lt (by omega)]
    subst bbIs
    rw [rowAt] at rowAt'
    cases Option.some.inj rowAt'
    have iiIs : ii = index.val := by
      have := (List.getElem?_eq_some_iff.mp instrAt').1
      have := small.2 row (List.mem_of_getElem? rowAt)
      rw [iVal, Nat.mod_eq_of_lt (by omega)]
    subst iiIs
    rw [instrAt] at instrAt'
    cases Option.some.inj instrAt'
    simp only [verifierDestinations, List.mem_singleton] at defined
    subst defined
    have definesT : Defines out.original value block.val (some index.val) :=
      ⟨row, _, rowAt, instrAt, by simp [verifierDestinations]⟩
    obtain ⟨b', p, defines, order⟩ := readsValue
    obtain ⟨rfl, rfl⟩ := SinkLayout.Defines.unique unique defines definesT
    have orderT : (block.val = b ∧ index.val < rf.instrs.val.length) ∨ (block.val ≠ b ∧ Dom out.original block.val b) := by
      rcases order with ⟨same, lt⟩ | far
      · exact .inl ⟨same, lt _ rfl⟩
      · exact .inr far
    have reachedT : Reach out.original block.val := by
      rcases orderT with ⟨same, _⟩ | ⟨_, dom⟩
      · exact same ▸ reached
      · exact reach_of_dom reached dom
    obtain ⟨usT, listedT, valT⟩ := push_all_new elems
    have readsElem := inScope block.val row rowAt reachedT index.val _ usT instrAt
      (by simp only [opt.ir.instr_uses]; exact listedT) v (by rw [valT]; exact member)
    exact DefBefore.trans_site reached readsElem orderT

/-- **The installed wrapper is scope-ready**, given room for its values. -/
theorem TupleWrapper.scope_ready {original wrapper : ssa.SsaFunction} {wid : Usize}
    (code : TupleWrapper original wrapper wid arity) (room : wrapper.val_types.val.length ≤ 2 ^ 32) :
    ScopeReady wrapper := by
  let defs := code.params.val ++ code.results.val ++ [code.boxedId]
  have defsIs : wrapper.blocks.val.flatMap verifierBlockDefinitions = defs := by
    rw [code.blockShape]
    simp [verifierBlockDefinitions, code.instructionsShape, verifierDestinations, defs]
  have lengthIs : defs.length = wrapper.val_types.val.length := by
    rw [code.typesLength]
    simp [defs]
    omega
  have idAt : ∀ (k : Nat) (id : ssa.ValId), defs[k]? = some id → id.val = k := by
    intro k id at_
    rw [code.ids k id at_]
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact Nat.mod_eq_of_lt (by omega)
  have member : ∀ v, v ∈ defs → v.val < wrapper.val_types.val.length := by
    intro v inside
    obtain ⟨k, at_⟩ := List.getElem?_of_mem inside
    rw [idAt k v at_, ← lengthIs]
    exact (List.getElem?_eq_some_iff.mp at_).1
  have entry : wrapper.blocks.val[0]? = some ⟨0#u32, code.params, code.instructions, .Return code.ret⟩ := by
    rw [code.blockShape]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold UniqueDefs
    rw [defsIs]
    apply List.Nodup.of_map (fun v : ssa.ValId => v.val)
    have ranged : defs.map (fun v : ssa.ValId => v.val) = List.range defs.length := by
      apply List.ext_getElem?
      intro k
      simp only [List.getElem?_map]
      cases at_ : defs[k]? with
      | none =>
        have outside := List.getElem?_eq_none_iff.mp at_
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      | some id =>
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        rw [List.getElem?_range inside, Option.map_some, idAt k id at_]
    rw [ranged]
    exact List.nodup_range
  · intro row rowMember v defined
    exact member v (defsIs ▸ List.mem_flatMap.mpr ⟨row, rowMember, defined⟩)
  · intro b row at_ _ k x us atK listed v used
    rw [code.blockShape] at at_
    have b0 : b = 0 := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp at this
      omega
    subst b0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
    subst at_
    simp only [code.instructionsShape] at atK
    match k, atK with
    | 0, atK =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atK
      subst atK
      simp only [opt.ir.instr_uses] at listed
      rw [FactOperands.append_uses listed] at used
      simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] at used
      exact ⟨0, none, ⟨_, entry, used⟩, .inl ⟨rfl, fun _ none => by cases none⟩⟩
    | 1, atK =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at atK
      subst atK
      simp only [opt.ir.instr_uses] at listed
      cases Result.ok_injective listed
      simp [alloc.vec.Vec.new] at used
    | 2, atK =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at atK
      subst atK
      simp only [opt.ir.instr_uses] at listed
      rw [FactOperands.append_uses listed] at used
      simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val] at used
      refine ⟨0, some 0, ⟨_, .CallDirect code.results (UScalar.cast .U32 wid) code.params none, entry, ?_, ?_⟩,
        .inl ⟨rfl, fun _ found => by cases found; omega⟩⟩
      · simp [code.instructionsShape]
      · simpa [verifierDestinations] using used
    | k + 3, atK => simp at atK
  · intro b row at_ _ us listed v used
    rw [code.blockShape] at at_
    have b0 : b = 0 := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      simp at this
      omega
    subst b0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at at_
    subst at_
    simp only [opt.ir.term_uses] at listed
    rw [FactOperands.append_uses listed] at used
    simp [alloc.vec.Vec.new, BeamcProofs.Ssa.deref_val, code.retShape] at used
    subst used
    refine ⟨0, some 2, ⟨_, .MakeTuple code.boxedId code.results false, entry, ?_, by simp [verifierDestinations]⟩,
      .inl ⟨rfl, fun _ found => by cases found; simp [code.instructionsShape]⟩⟩
    simp [code.instructionsShape]
  · refine ⟨by rw [code.blockShape]; simp, fun row member => ?_⟩
    rw [code.blockShape] at member
    simp only [List.mem_singleton] at member
    subst member
    simp [code.instructionsShape]

/-- **The installed table is scope-ready**, given a scope-ready input and
room for the wrapper's values. -/
theorem AppliedOne.installed_scope_ready (out : AppliedOne p q fi arity) (ready : AllScopeReady p.functions)
    (room : Room q.functions) : AllScopeReady out.installed := by
  intro g member
  rcases out.installed_member member with rfl | inP | rfl
  · exact out.wrapperCode.scope_ready (room _ (List.mem_of_getElem? out.wrapperAt))
  · exact ready g inP
  · have originalReady := ready _ (List.mem_of_getElem? out.originalAt)
    obtain ⟨unique, below, inScope, _, small⟩ := id originalReady
    obtain ⟨unique', below', inScope'⟩ := out.worker_same.scope_ready ⟨unique, below, inScope⟩
    exact ⟨unique', below', inScope', out.worker_term_scoped originalReady, out.worker_same.small small⟩

/-- **One application keeps the table scope-ready.** -/
theorem AppliedOne.scope_ready (out : AppliedOne p q fi arity) (ready : AllScopeReady p.functions)
    (room : Room q.functions) : AllScopeReady q.functions :=
  out.calls_scope_ready (out.installed_scope_ready ready room) room

end BeamcProofs.Opt.Extracted.Sroa
