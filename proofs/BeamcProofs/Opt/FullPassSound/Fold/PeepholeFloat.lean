import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeLinked
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules
import BeamcProofs.Opt.FullPassSound.Fold.PeepholeIntegerErasure

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec

inductive FloatConversion where
  | box | unbox | fromTerm

def FloatConversion.opcode : FloatConversion → ssa.PrimOp
  | .box => .FloatBox
  | .unbox => .FloatUnbox
  | .fromTerm => .FloatFromTerm

def FloatConversion.primitive : FloatConversion → Prim
  | .box => .floatBox
  | .unbox => .floatUnbox
  | .fromTerm => .floatFromTerm

def FloatConversion.unboxes : FloatConversion → Bool
  | .box => false
  | .unbox | .fromTerm => true

def FloatConversion.origin (conversion : FloatConversion) (id : ssa.ValId) : opt.fold.Origin :=
  if conversion.unboxes then .FloatBoxed id else .FloatUnboxed id

/-- The actual float round-trip branches replace one slot with the value
recorded by the preceding box or successful unbox. -/
theorem peephole_float_roundtrip {conversion : FloatConversion} {lits : Slice ssa.LitNode}
    {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {state state' : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {dsts args rewritten : alloc.vec.Vec ssa.ValId} {dst src known : ssa.ValId}
    {fail : Option ssa.BlockId}
    (ordinaryBox : conversion = .box → fail = none)
    (remap : opt.ir.instr_subst_uses (.Prim dsts conversion.opcode args fail) state.subst.deref =
      ok (.Prim dsts conversion.opcode rewritten fail))
    (oneDst : dsts.len = 1#usize) (oneArg : rewritten.len = 1#usize)
    (dstAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize = ok dst)
    (srcAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) rewritten 0#usize = ok src)
    (origin : opt.fold.origin state.origins.deref src = ok (conversion.origin known))
    (run : opt.fold.peephole_instr f facts fi lits (.Prim dsts conversion.opcode args fail) state out =
      ok (f', facts', state', out')) :
    opt.fold.subst_set state.subst dst known = ok state'.subst ∧ state'.origins = state.origins ∧
      out' = out ∧ f' = f ∧ facts' = facts := by
  have finish {substituted : alloc.vec.Vec ssa.ValId}
      (updated : opt.fold.subst_set state.subst dst known = ok substituted)
      (output : ok (f, facts, (⟨substituted, state.origins⟩ : opt.fold.PeepholeState), out) =
        ok (f', facts', state', out')) :
      opt.fold.subst_set state.subst dst known = ok state'.subst ∧ state'.origins = state.origins ∧
        out' = out ∧ f' = f ∧ facts' = facts := by
    cases Result.ok_injective output
    exact ⟨updated, rfl, rfl, rfl, rfl⟩
  simp only [opt.fold.peephole_instr, remap, bind_ok] at run
  cases conversion
  · obtain rfl := ordinaryBox rfl
    simp only [FloatConversion.opcode, FloatConversion.origin, FloatConversion.unboxes, Bool.false_eq_true, ↓reduceIte] at origin run
    simp only [oneDst, oneArg, ite_true, dstAt, srcAt, origin, bind_ok] at run
    simp only [bind_eq_ok] at run
    obtain ⟨⟨sf, fx, ins, code, aliases, origins, keep⟩, ⟨i, ⟨stored, rules, emitted⟩, body⟩, result⟩ := run
    cases Result.ok_injective emitted
    cases Result.ok_injective body
    exact finish rules result
  all_goals
    simp only [FloatConversion.opcode, FloatConversion.origin, FloatConversion.unboxes, ite_true] at origin run
    simp only [oneDst, oneArg, ite_true, dstAt, srcAt, origin, bind_ok] at run
    simp only [bind_eq_ok] at run
    obtain ⟨⟨sf, fx, ins, code, aliases, origins, keep⟩, ⟨i, ⟨stored, rules, emitted⟩, body⟩, result⟩ := run
    cases Result.ok_injective emitted
    cases Result.ok_injective body
    exact finish rules result

/-- A float conversion emits nothing only in the actual alias branch.
The recorded origin and the updated substitution come from that branch. -/
theorem peephole_erased_float_origin {conversion : FloatConversion} {lits : Slice ssa.LitNode}
    {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {state state' : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {dsts args rewritten : alloc.vec.Vec ssa.ValId} {fail : Option ssa.BlockId}
    (remap : opt.ir.instr_subst_uses (.Prim dsts conversion.opcode args fail) state.subst.deref =
      ok (.Prim dsts conversion.opcode rewritten fail))
    (ran : opt.fold.peephole_instr f facts fi lits (.Prim dsts conversion.opcode args fail) state out =
      ok (f', facts', state', out'))
    (empty : out'.val = out.val) :
    (conversion = .box → fail = none) ∧ dsts.len = 1#usize ∧ rewritten.len = 1#usize ∧
    ∃ dst src original,
      dsts.val[0]? = some dst ∧ rewritten.val[0]? = some src ∧
      opt.fold.origin state.origins.deref src = ok (conversion.origin original) ∧
      opt.fold.subst_set state.subst dst original = ok state'.subst := by
  have emitted {opcode : ssa.SsaInstr} {subst : alloc.vec.Vec ssa.ValId}
      {origins : alloc.vec.Vec opt.fold.Origin}
      (finishes : (do
        let next ← alloc.vec.Vec.push out opcode
        ok (f, facts, (⟨subst, origins⟩ : opt.fold.PeepholeState), next)) = ok (f', facts', state', out')) : False := by
    rw [bind_eq_ok] at finishes
    obtain ⟨next, pushed, result⟩ := finishes
    cases Result.ok_injective result
    rw [push_ok _ _ _ pushed] at empty
    have lengths := congrArg List.length empty
    simp at lengths
  simp only [opt.fold.peephole_instr, remap, bind_ok, bind_eq_ok] at ran
  obtain ⟨⟨fn, fx, instruction, output, subst, origins, keep⟩, choices, finishes⟩ := ran
  cases conversion
  · simp only [FloatConversion.opcode, FloatConversion.origin, FloatConversion.unboxes, Bool.false_eq_true, ↓reduceIte] at choices ⊢
    cases fail
    · simp only [bind_eq_ok] at choices
      obtain ⟨⟨nextSubst, nextOrigins, retain⟩, branch, formed⟩ := choices
      cases Result.ok_injective formed
      split at branch
      swap
      · cases Result.ok_injective branch
        exact (emitted finishes).elim
      rename_i oneDst
      split at branch
      swap
      · cases Result.ok_injective branch
        exact (emitted finishes).elim
      rename_i oneArg
      rw [bind_eq_ok] at branch
      obtain ⟨dst, readDst, branch⟩ := branch
      rw [bind_eq_ok] at branch
      obtain ⟨src, readSrc, branch⟩ := branch
      rw [bind_eq_ok] at branch
      obtain ⟨origin, readOrigin, branch⟩ := branch
      cases origin
      all_goals rw [bind_eq_ok] at branch
      all_goals obtain ⟨update, written, branch⟩ := branch
      all_goals cases Result.ok_injective branch
      all_goals first
        | exact (emitted finishes).elim
        | (cases Result.ok_injective finishes
           exact ⟨fun _ => rfl, oneDst, oneArg, dst, src, _, vector_index.mp readDst,
             vector_index.mp readSrc, readOrigin, written⟩)
    · simp only [bind_ok] at choices
      cases Result.ok_injective choices
      exact (emitted finishes).elim
  all_goals
    simp only [FloatConversion.opcode, FloatConversion.origin, FloatConversion.unboxes, ite_true] at choices ⊢
    rw [bind_eq_ok] at choices
    obtain ⟨chosen, branch, formed⟩ := choices
  case' unbox => rcases chosen with ⟨nextOpcode, nextSubst, nextOrigins, retain⟩
  case' fromTerm => rcases chosen with ⟨nextOpcode, nextSubst, retain⟩
  all_goals
    cases Result.ok_injective formed
    split at branch
    swap
    · cases Result.ok_injective branch; exact (emitted finishes).elim
    rename_i oneDst
    split at branch
    swap
    · cases Result.ok_injective branch; exact (emitted finishes).elim
    rename_i oneArg
    rw [bind_eq_ok] at branch
    obtain ⟨dst, readDst, branch⟩ := branch
    rw [bind_eq_ok] at branch
    obtain ⟨src, readSrc, branch⟩ := branch
    rw [bind_eq_ok] at branch
    obtain ⟨origin, readOrigin, branch⟩ := branch
    cases origin
    all_goals rw [bind_eq_ok] at branch
    all_goals obtain ⟨update, written, branch⟩ := branch
    all_goals try (rw [bind_eq_ok] at branch; obtain ⟨_, _, branch⟩ := branch)
    all_goals cases Result.ok_injective branch
    all_goals first
      | exact (emitted finishes).elim
      | (cases Result.ok_injective finishes
         exact ⟨fun impossible => FloatConversion.noConfusion impossible, oneDst, oneArg, dst, src, _,
           vector_index.mp readDst, vector_index.mp readSrc, readOrigin, written⟩)

/-- A real float literal recognized by the production origin table
replaces the unbox with a constant at the original slot. -/
theorem peephole_float_literal {lits : Slice ssa.LitNode}
    {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {state state' : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {op : ssa.PrimOp} {dsts args rewritten : alloc.vec.Vec ssa.ValId} {dst src : ssa.ValId}
    {fail : Option ssa.BlockId} {bits : U64}
    (readsBoxed : op = .FloatUnbox ∨ op = .FloatFromTerm)
    (remap : opt.ir.instr_subst_uses (.Prim dsts op args fail) state.subst.deref =
      ok (.Prim dsts op rewritten fail))
    (oneDst : dsts.len = 1#usize) (oneArg : rewritten.len = 1#usize)
    (dstAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize = ok dst)
    (srcAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) rewritten 0#usize = ok src)
    (origin : opt.fold.origin state.origins.deref src = ok (.FloatLit bits))
    (run : opt.fold.peephole_instr f facts fi lits (.Prim dsts op args fail) state out =
      ok (f', facts', state', out')) :
    out'.val = out.val ++ [.ConstFloatBits dst bits] ∧ state'.subst = state.subst ∧
      opt.fold.set_origin state.origins dst (.FloatConst bits) = ok state'.origins ∧
      f' = f ∧ facts' = facts := by
  rcases readsBoxed with rfl | rfl
  all_goals
    simp only [opt.fold.peephole_instr, remap, bind_ok, oneDst, oneArg, ite_true, dstAt, srcAt, origin] at run
    rw [bind_eq_ok] at run
    obtain ⟨⟨f1, fx1, ins2, out1, subst, o, keep⟩, hstep1, run⟩ := run
    rw [bind_eq_ok] at hstep1
    obtain ⟨⟨si, v, v1, b⟩, hstep2, hstep1⟩ := hstep1
    rw [bind_eq_ok] at hstep2
    obtain ⟨o2, ho2, hstep2⟩ := hstep2
    cases Result.ok_injective hstep2
    cases Result.ok_injective hstep1
    change Std.bind (alloc.vec.Vec.push out (.ConstFloatBits dst bits)) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨stored, wrote, output⟩ := run
    cases Result.ok_injective output
    exact ⟨push_ok _ _ _ wrote, rfl, ho2, rfl, rfl⟩

theorem float_roundtrip_values (runtime : Runtime World) (caller : Nat) (process : Process World)
    (bits : UInt64) :
    Prim.eval runtime caller process .floatBox [.f64 bits] = .values [.floatBits bits] process [] ∧
    Prim.eval runtime caller process .floatUnbox [.floatBits bits] = .values [.f64 bits] process [] :=
  ⟨rfl, rfl⟩

open FullMachine FullSsa Extracted
open CoreToFullSsa (instr operand slot blockPc)

variable {input output : ssa.SsaProgram} {fi : Usize} {initial final : opt.facts.Facts}
  {run : PeepholeExecution input output fi initial final}
  {source target : Program} {external : Exports} {coordinates : PeepholeCoordinates run}

/-- `opt/wf.rs` checks only the slot bounds of generic primitives. In
particular, an actual float literal replacement can target a declared
`.Term` slot, for which the reference bridge emits a boxed constant instead
of the raw value returned by the source primitive. This condition is
needed only at coordinates where the production sweep emits that rewrite. -/
def FloatLiteralResultsAreRaw (coordinates : PeepholeCoordinates run) : Prop :=
  ∀ {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {fail : Option ssa.BlockId} {dst : ssa.ValId} {bits : U64},
    run.original.blocks.val[row]? = some block →
    block.instrs.val[column]? = some (.Prim dsts op args fail) →
    (op = .FloatUnbox ∨ op = .FloatFromTerm) →
    dsts.val = [dst] →
    (coordinates.chunks row)[column]? = some [.ConstFloatBits dst bits] →
    run.original.val_types.val[dst.val]? = some .F64

private theorem lower_raw_float_constant {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {dst : ssa.ValId} {bits : U64}
    (typed : f.val_types.val[dst.val]? = some .F64) :
    instr f base entry (.ConstFloatBits dst bits) link =
      some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot entry dst], none⟩) := by
  change (match f.val_types.val[dst.val]? with
    | some .Term => some (Block.prim ⟨.move, [.constant (.floatBits (UInt64.ofNat bits.val))], [slot entry dst], none⟩)
    | some .F64 => some (Block.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [slot entry dst], none⟩)
    | _ => none) = _
  rw [typed]

/-- At the emitted target address, a checked literal rewrite loads the
original IEEE bits into the same raw result slot as the unbox. -/
theorem LinkedPeephole.raw_float_at (linked : LinkedPeephole run coordinates source target external)
    (typed : FloatLiteralResultsAreRaw coordinates)
    {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {fail : Option ssa.BlockId} {dst : ssa.ValId} {bits : U64}
    (found : run.original.blocks.val[row]? = some block)
    (instruction : block.instrs.val[column]? = some (.Prim dsts op args fail))
    (unbox : op = .FloatUnbox ∨ op = .FloatFromTerm)
    (oneDst : dsts.val = [dst])
    (piece : (coordinates.chunks row)[column]? = some [.ConstFloatBits dst bits]) :
    (target.blocks run.updated.mod_atom.val)[blockPc run.updated run.replacement.referenceBase row +
        coordinates.column row column]? =
      some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))],
        [slot linked.original.entry.params.val dst], none⟩) := by
  have oldType := typed found instruction unbox oneDst piece
  have extendedType : run.updated.val_types.val[dst.val]? = some .F64 := by
    obtain ⟨tail, types⟩ := run.function_frame.2.1
    rw [← types, List.getElem?_append_left (List.getElem?_eq_some_iff.mp oldType).1, oldType]
  obtain ⟨rewritten, compiled, same, loaded, lowers⟩ := linked.emitted_reference_code found piece
    (show [ssa.SsaInstr.ConstFloatBits dst bits][0]? = some (.ConstFloatBits dst bits) from rfl)
  change ok (ssa.SsaInstr.ConstFloatBits dst bits) = ok rewritten at same
  cases Result.ok_injective same
  rw [Nat.add_zero] at loaded
  rw [lower_raw_float_constant extendedType] at lowers
  exact loaded.trans lowers.symm

/-- Pair the actual source unbox and its literal replacement when the
source operand realizes the scan's recorded float literal. -/
theorem LinkedPeephole.float_literal_steps
    (linked : LinkedPeephole run coordinates source target external)
    (typed : FloatLiteralResultsAreRaw coordinates)
    {row column : Nat} {block : ssa.SsaBlock} {dsts args : alloc.vec.Vec ssa.ValId}
    {conversion : FloatConversion}
    (readsBoxed : conversion.unboxes = true)
    {fail : Option ssa.BlockId} {dst src : ssa.ValId} {bits : U64}
    (found : run.original.blocks.val[row]? = some block)
    (instruction : block.instrs.val[column]? = some (.Prim dsts conversion.opcode args fail))
    (oneDst : dsts.val = [dst]) (oneArg : args.val = [src])
    (piece : (coordinates.chunks row)[column]? = some [.ConstFloatBits dst bits])
    (runtime : Runtime World) (s t : State World)
    (sourceMod : s.currentModule = run.original.mod_atom.val)
    (targetMod : t.currentModule = run.updated.mod_atom.val)
    (sourcePosition : s.frame.point.pc = blockPc run.original run.replacement.referenceBase row + column)
    (targetPosition : t.frame.point.pc =
      blockPc run.updated run.replacement.referenceBase row + coordinates.column row column)
    (reads : (operand linked.original.entry.params.val src).read s.frame.regs =
      some (.floatBits (UInt64.ofNat bits.val))) :
    let result := FullVal.f64 (UInt64.ofNat bits.val)
    let register := slot linked.original.entry.params.val dst
    FullSsa.step runtime source s = .next [] (s.advance.withRegs (s.frame.regs.write register result)) ∧
      FullSsa.step runtime target t = .next [] (t.advance.withRegs (t.frame.regs.write register result)) := by
  obtain ⟨actual, atSource, compiled⟩ := linked.original.instruction_at found instruction
  have lowered : ∃ side, actual = .prim ⟨conversion.primitive, [operand linked.original.entry.params.val src],
      [slot linked.original.entry.params.val dst], side⟩ := by
    cases conversion
    case box => contradiction
    all_goals
      simp only [CoreToFullSsa.instr, CoreToFullSsa.prim, FloatConversion.opcode] at compiled
      obtain ⟨opcode, atOpcode, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      cases Option.some.inj atOpcode
      obtain ⟨side, _, compiled⟩ := Option.bind_eq_some_iff.mp compiled
      rw [oneArg, oneDst, List.map_singleton, List.map_singleton] at compiled
      exact ⟨side, (Option.some.inj compiled).symm⟩
  obtain ⟨side, rfl⟩ := lowered
  have atTarget := linked.raw_float_at typed found instruction (by cases conversion <;> first | contradiction | exact .inl rfl | exact .inr rfl) oneDst piece
  dsimp only
  constructor
  · rw [FullSsa.step, sourceMod, sourcePosition, atSource]
    change execPrim runtime s _ = _
    have arguments :
        [operand linked.original.entry.params.val src].mapM (Operand.read s.frame.regs) =
          some [.floatBits (UInt64.ofNat bits.val)] := by
      simp [reads]
    simp only [execPrim, arguments]
    cases conversion <;> first | contradiction | rfl
  · rw [FullSsa.step, targetMod, targetPosition, atTarget]
    rfl

end BeamcProofs.Opt.FullPassSound.Fold
