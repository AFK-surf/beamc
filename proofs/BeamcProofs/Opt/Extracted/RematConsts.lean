import BeamcProofs.Opt.Extracted.NativeTco

namespace BeamcProofs.Opt.Extracted.RematConsts

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok cast_usize push_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open Spec FullMachine FullSsa FullPassSound ProgramSimulation

/-- The literal and its destination tag are independent of which SSA
name holds the copy. These are the three forms admitted by production. -/
inductive Literal where
  | small (value : I64)
  | atom (value : U32)
  | nil

def Literal.instruction (literal : Literal) (dst : ssa.ValId) : ssa.SsaInstr :=
  match literal with
  | .small value => .ConstSmall dst value
  | .atom value => .ConstAtom dst value
  | .nil => .ConstNil dst

theorem eligible {instruction : ssa.SsaInstr} (test : opt.rewrite.is_remat_const instruction = ok true) :
    ∃ (literal : Literal) (dst : ssa.ValId), instruction = literal.instruction dst := by
  cases instruction <;> simp [opt.rewrite.is_remat_const] at test
  next dst value => exact ⟨.small value, dst, rfl⟩
  next dst value => exact ⟨.atom value, dst, rfl⟩
  next dst => exact ⟨.nil, dst, rfl⟩

private theorem Literal.clone (literal : Literal) (dst : ssa.ValId) :
    ssa.SsaInstr.Insts.CoreCloneClone.clone (literal.instruction dst) =
      ok (literal.instruction dst) := by
  cases literal <;> simp [Literal.instruction, ssa.SsaInstr.Insts.CoreCloneClone.clone,
    ssa.ValId.Insts.CoreCloneClone.clone, core.clone.impls.CloneI64.clone,
    core.clone.impls.CloneU32.clone, lift, bind_ok]

private abbrev CopyStep := ControlFlow
  (ssa.SsaFunction × alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec ssa.ValId × U32 × Usize)
  (U32 × ssa.SsaFunction × alloc.vec.Vec ssa.SsaInstr × alloc.vec.Vec ssa.ValId)

/-- A successful production copy of a selected constant appends a copy
with the same payload, a fresh SSA name and the original value type. -/
theorem copied_literal
    {cd : opt.rewrite.ConstDefs} {depth : Slice U32} {b : Usize} {afterCall : Bool}
    {uses : Slice ssa.ValId} {source target : ssa.SsaFunction}
    {out outAfter : alloc.vec.Vec ssa.SsaInstr} {table tableAfter : alloc.vec.Vec ssa.ValId}
    {made madeAfter : U32} {u next : Usize} {id dst : ssa.ValId} {literal : Literal}
    (atUse : uses.val[u.val]? = some id)
    (constant : cd.instr.val[id.val]? = some (some (literal.instruction dst)))
    (copied : madeAfter ≠ made)
    (run : opt.rewrite.copy_consts_loop0.body cd depth b afterCall uses source out table made u =
      ok (cont (target, outAfter, tableAfter, madeAfter, next))) :
    ∃ (fresh : ssa.ValId) (ty : ssa.ValType),
      fresh = UScalar.cast .U32 source.val_types.len ∧
      source.val_types.val[id.val]? = some ty ∧
      target = { source with val_types := target.val_types } ∧
      target.val_types.val = source.val_types.val ++ [ty] ∧
      outAfter.val = out.val ++ [literal.instruction fresh] ∧
      tableAfter.val[id.val]? = some fresh := by
  simp only [opt.rewrite.copy_consts_loop0.body] at run
  split at run
  · obtain ⟨found, indexed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inUses, selected⟩ := sidx_ok _ _ _ indexed
    have same : found = id := Option.some.inj
      ((show uses.val[u.val]? = some found by simp [List.getElem?_eq_getElem inUses, selected]).symm.trans atUse)
    rw [same] at run
    simp only [lift, bind_ok] at run
    obtain ⟨already, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases already <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
    · obtain ⟨wanted, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases wanted <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases Result.ok_injective run
        exact (copied rfl).elim
      · obtain ⟨candidate, readCandidate, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, candidateAt⟩ := vidx_ok _ _ _ readCandidate
        have located : cd.instr.val[(UScalar.cast .Usize id).val]? = some candidate := by
          simp [candidateAt]
        rw [cast_usize] at located
        have isConstant : candidate = some (literal.instruction dst) :=
          Option.some.inj (located.symm.trans constant)
        rw [isConstant] at run
        dsimp only at run
        simp only [bind_ok, literal.clone] at run
        obtain ⟨ty, typeAt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨types, pushedType, run⟩ := (bind_eq_ok _ _ _).mp run
        let fresh : ssa.ValId := UScalar.cast .U32 source.val_types.len
        have insertion : ∃ emitted, alloc.vec.Vec.push out (literal.instruction fresh) = ok emitted ∧
          (if table.len ≤ UScalar.cast .Usize id then
            do
              let size ← UScalar.cast .Usize id + 1#usize
              let expanded ← alloc.vec.Vec.resize ssa.ValId.Insts.CoreCloneClone table size 0#u32
              let filled ← opt.rewrite.copy_consts_loop0_loop0 expanded table.len
              let (_, put) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
                filled (UScalar.cast .Usize id)
              let count ← made + 1#u32
              let nextUse ← u + 1#usize
              (ok (cont ({ source with val_types := types }, emitted, put fresh, count, nextUse)) : Result CopyStep)
          else
            do
              let (_, put) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
                table (UScalar.cast .Usize id)
              let count ← made + 1#u32
              let nextUse ← u + 1#usize
              (ok (cont ({ source with val_types := types }, emitted, put fresh, count, nextUse)) : Result CopyStep)) =
            ok (cont (target, outAfter, tableAfter, madeAfter, next)) := by
          cases literal <;> simp only [Literal.instruction, bind_ok] at run ⊢ <;> exact (bind_eq_ok _ _ _).mp run
        obtain ⟨emitted, pushed, continuation⟩ := insertion
        obtain ⟨_, readType⟩ := vidx_ok _ _ _ typeAt
        have typed : source.val_types.val[id.val]? = some ty := by
          have atIndex : source.val_types.val[(UScalar.cast .Usize id).val]? = some ty := by
            simp [readType]
          simpa only [cast_usize] using atIndex
        have finish {ready : alloc.vec.Vec ssa.ValId}
            (run : (do
              let (_, put) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ssa.ValId)
                ready (UScalar.cast .Usize id)
              let count ← made + 1#u32
              let nextUse ← u + 1#usize
              (ok (cont ({ source with val_types := types }, emitted, put fresh, count, nextUse)) : Result CopyStep)) =
              ok (cont (target, outAfter, tableAfter, madeAfter, next))) :
            ∃ (fresh : ssa.ValId) (ty : ssa.ValType),
              fresh = UScalar.cast .U32 source.val_types.len ∧
              source.val_types.val[id.val]? = some ty ∧
              target = { source with val_types := target.val_types } ∧
              target.val_types.val = source.val_types.val ++ [ty] ∧
              outAfter.val = out.val ++ [literal.instruction fresh] ∧
              tableAfter.val[id.val]? = some fresh := by
          obtain ⟨⟨_, put⟩, opened, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨inTable, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases Result.ok_injective run
          refine ⟨fresh, ty, rfl, typed, rfl, push_ok _ _ _ pushedType, push_ok _ _ _ pushed, ?_⟩
          rw [alloc.vec.Vec.set_val_eq, ← cast_usize id, List.getElem?_set_self inTable]
        split at continuation
        · obtain ⟨_, _, continuation⟩ := (bind_eq_ok _ _ _).mp continuation
          obtain ⟨_, _, continuation⟩ := (bind_eq_ok _ _ _).mp continuation
          obtain ⟨_, _, continuation⟩ := (bind_eq_ok _ _ _).mp continuation
          exact finish continuation
        · exact finish continuation
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      exact (copied rfl).elim
  · cases Result.ok_injective run

def Literal.payload (literal : Literal) (ty : Option ssa.ValType) : Option FullVal :=
  match literal with
  | .atom symbol => some (.atom symbol.val)
  | .nil => some .nil
  | .small integer =>
    match ty with
    | some .Term => some (.int integer.val)
    | some .I64 => some (.i64 (Int64.ofInt integer.val))
    | some .Bool =>
      if integer.val = 0 then some (.bool false)
      else if integer.val = 1 then some (.bool true) else none
    | _ => none

/-- FullSsa lowers the constant forms through one pure move. Copying the
type as well as the bits matters for small integers and booleans. -/
theorem Literal.translation (literal : Literal) (f : ssa.SsaFunction) (base : Nat)
    (entry : List ssa.ValId) (link : CoreToFullSsa.Link) (id : ssa.ValId) :
    CoreToFullSsa.instr f base entry (literal.instruction id) link =
      (literal.payload f.val_types.val[id.val]?).map (fun value =>
        .prim ⟨.move, [.constant value], [CoreToFullSsa.slot entry id], none⟩) := by
  cases literal with
  | atom => rfl
  | nil => rfl
  | small integer =>
    change (do
      let value ← (Literal.small integer).payload f.val_types.val[id.val]?
      some (FullSsa.Block.prim ⟨.move, [.constant value], [CoreToFullSsa.slot entry id], none⟩)) = _
    cases (Literal.small integer).payload f.val_types.val[id.val]? <;> rfl

theorem Literal.copied_payload (literal : Literal) {source target : ssa.SsaFunction}
    {id fresh : ssa.ValId} {ty : ssa.ValType}
    (typed : source.val_types.val[id.val]? = some ty)
    (extended : target.val_types.val = source.val_types.val ++ [ty])
    (newIndex : fresh.val = source.val_types.val.length) :
    literal.payload target.val_types.val[fresh.val]? = literal.payload source.val_types.val[id.val]? := by
  rw [typed, extended, newIndex, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Executing a freshly emitted literal records the same value as the
original operand. The copy advances just the target PC and writes just
its fresh result slot. -/
theorem Literal.copy_step (literal : Literal) (runtime : Runtime World) (program : Program)
    (t : State World) {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    {id : ssa.ValId} {value : FullVal}
    (payload : literal.payload f.val_types.val[id.val]? = some value)
    (code : CoreToFullSsa.codeAt program t =
      CoreToFullSsa.instr f base entry (literal.instruction id) link) :
    step runtime program t = .next []
      (t.advance.withRegs (t.frame.regs.write (CoreToFullSsa.slot entry id) value)) := by
  rw [literal.translation, payload] at code
  change (match CoreToFullSsa.codeAt program t with
    | none => TracedStep.stuck
    | some block => exec runtime program t block) = _
  simp [code, exec, execPrim, Operand.read, Prim.eval, bindResults, State.withRegs, State.advance]

/-- Record the actual whole-function rematerialization scan, including
which CFG, definition table and call classification it used. -/
theorem production_scan {before after : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.remat_consts before = ok (count, after)) :
    ∃ graph loops defs webs,
      opt.cfg.build before = ok graph ∧ opt.cfg.natural_loops before graph = ok loops ∧
      opt.rewrite.const_defs before = ok defs ∧ lower_rt.bs_webs before = ok webs ∧
      opt.rewrite.remat_consts_loop before graph loops defs webs 0#u32 0#usize =
        ok (after.id, after.mod_atom, after.fun_atom, after.arity, after.conv, after.param_types,
          after.ret_types, after.blocks, after.val_types, count) := by
  simp only [opt.rewrite.remat_consts] at run
  obtain ⟨graph, graphRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨loops, loopsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨defs, defsRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨webs, websRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨id, modAtom, funAtom, arity, conv, params, results, rows, types, made⟩, scan, run⟩ :=
    (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run
  exact ⟨graph, loops, defs, webs, graphRun, loopsRun, defsRun, websRun, scan⟩

/-- A copy site marks a fresh literal whose old operand in the source
already evaluates to the stored payload. A local continuation certificate
states which registers remain live after the write. -/
structure CopySite (program : Program) (before after : State World)
    (related : State World → State World → Prop) where
  literal : Literal
  model : ssa.SsaFunction
  base : Nat
  entry : List ssa.ValId
  link : CoreToFullSsa.Link
  id : ssa.ValId
  value : FullVal
  payload : literal.payload model.val_types.val[id.val]? = some value
  original : Operand
  originalValue : original.read before.frame.regs = some value
  code : CoreToFullSsa.codeAt program after =
    CoreToFullSsa.instr model base entry (literal.instruction id) link
  landed : related before (after.advance.withRegs (after.frame.regs.write (CoreToFullSsa.slot entry id) value))

theorem CopySite.match {program source : Program} {runtime : Runtime World}
    {before after : State World} {related : State World → State World → Prop}
    (site : CopySite program before after related) :
    MatchStep (step runtime source) related before (step runtime program after) := by
  rw [site.literal.copy_step runtime program after site.payload site.code]
  exact ⟨[], before, .refl before, rfl, site.landed⟩

inductive Site (runtime : Runtime World) (source target : Program)
    (related : State World → State World → Prop) (s t : State World) : Prop where
  | retained : MatchStep (step runtime source) related s (step runtime target t) →
      Site runtime source target related s t
  | rematerialized : CopySite target s t related → Site runtime source target related s t

/-- With the copied and retained sites certified for the actual production
scan, fresh literal moves can stutter on the source while other instructions
use their ordinary simulation. -/
theorem semantic_refinement (runtime : Runtime World) {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.remat_consts input = ok (count, output))
    (source target : Program) (related : State World → State World → Prop)
    (s₀ t₀ : State World) (start : related s₀ t₀)
    (cover : ∀ graph loops defs webs,
      opt.cfg.build input = ok graph → opt.cfg.natural_loops input graph = ok loops →
      opt.rewrite.const_defs input = ok defs → lower_rt.bs_webs input = ok webs →
      opt.rewrite.remat_consts_loop input graph loops defs webs 0#u32 0#usize =
        ok (output.id, output.mod_atom, output.fun_atom, output.arity, output.conv, output.param_types,
          output.ret_types, output.blocks, output.val_types, count) →
      ∀ s t, PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t →
        related s t → Site runtime source target related s t) :
    ObservableTraceRefines (executionTraces runtime target t₀) (executionTraces runtime source s₀) ∧
    ∀ (fuel : Nat) (trace : Trace) (final : Final),
      TracedStep.run (step runtime target) fuel t₀ = (trace, some (.inl final)) →
      ∃ sourceFuel events, TracedStep.run (step runtime source) sourceFuel s₀ =
        (events, some (.inl final)) ∧ eraseInternalEvents events = eraseInternalEvents trace := by
  obtain ⟨graph, loops, defs, webs, built, nested, known, classified, scan⟩ := production_scan run
  have matched (s t) (reachable : PairedReachable (step runtime source) (step runtime target) s₀ t₀ s t)
      (agreement : related s t) : MatchStep (step runtime source) related s (step runtime target t) := by
    cases cover graph loops defs webs built nested known classified scan s t reachable agreement with
    | retained matched => exact matched
    | rematerialized site => exact site.match
  exact ⟨observable_trace_refines_paired runtime source target related s₀ t₀ start matched,
    fun _ _ _ finished => NativeTco.matched_final_run matched ⟨[], [], .refl _, .refl _, rfl⟩ start finished⟩

end BeamcProofs.Opt.Extracted.RematConsts
