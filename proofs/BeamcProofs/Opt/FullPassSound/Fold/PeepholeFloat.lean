import BeamcProofs.Opt.FullPassSound.Fold.PeepholeSweep
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Spec

private def floatRoundTripOp (unbox : Bool) : ssa.PrimOp :=
  if unbox then .FloatUnbox else .FloatBox

private def floatRoundTripOrigin (unbox : Bool) (id : ssa.ValId) : opt.fold.Origin :=
  if unbox then .FloatBoxed id else .FloatUnboxed id

/-- The actual float round-trip branches replace one slot with the value
recorded by the preceding box or successful unbox. -/
theorem peephole_float_roundtrip {unbox : Bool} {lits : Slice ssa.LitNode}
    {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {state state' : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {dsts args rewritten : alloc.vec.Vec ssa.ValId} {dst src known : ssa.ValId}
    {fail : Option ssa.BlockId}
    (ordinaryBox : unbox = false → fail = none)
    (remap : opt.ir.instr_subst_uses (.Prim dsts (floatRoundTripOp unbox) args fail) state.subst.deref =
      ok (.Prim dsts (floatRoundTripOp unbox) rewritten fail))
    (oneDst : dsts.len = 1#usize) (oneArg : rewritten.len = 1#usize)
    (dstAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize = ok dst)
    (srcAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) rewritten 0#usize = ok src)
    (origin : opt.fold.origin state.origins.deref src = ok (floatRoundTripOrigin unbox known))
    (run : opt.fold.peephole_instr f facts fi lits (.Prim dsts (floatRoundTripOp unbox) args fail) state out =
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
  cases unbox
  · obtain rfl := ordinaryBox rfl
    simp only [floatRoundTripOp, floatRoundTripOrigin, Bool.false_eq_true, ↓reduceIte] at origin run
    simp only [oneDst, oneArg, ite_true, dstAt, srcAt, origin, bind_ok] at run
    simp only [bind_eq_ok] at run
    obtain ⟨⟨sf, fx, ins, code, aliases, origins, keep⟩, ⟨i, ⟨stored, rules, emitted⟩, body⟩, result⟩ := run
    cases Result.ok_injective emitted
    cases Result.ok_injective body
    exact finish rules result
  · simp only [floatRoundTripOp, floatRoundTripOrigin, ite_true] at origin run
    simp only [oneDst, oneArg, ite_true, dstAt, srcAt, origin, bind_ok] at run
    simp only [bind_eq_ok] at run
    obtain ⟨⟨sf, fx, ins, code, aliases, origins, keep⟩, ⟨i, ⟨stored, rules, emitted⟩, body⟩, result⟩ := run
    cases Result.ok_injective emitted
    cases Result.ok_injective body
    exact finish rules result

/-- A real float literal recognized by the production origin table
replaces the unbox with an exact raw constant at the original slot. -/
theorem peephole_float_literal {lits : Slice ssa.LitNode}
    {fi : Usize} {f f' : ssa.SsaFunction} {facts facts' : opt.facts.Facts}
    {state state' : opt.fold.PeepholeState} {out out' : alloc.vec.Vec ssa.SsaInstr}
    {dsts args rewritten : alloc.vec.Vec ssa.ValId} {dst src : ssa.ValId}
    {fail : Option ssa.BlockId} {bits : U64}
    (remap : opt.ir.instr_subst_uses (.Prim dsts .FloatUnbox args fail) state.subst.deref =
      ok (.Prim dsts .FloatUnbox rewritten fail))
    (oneDst : dsts.len = 1#usize) (oneArg : rewritten.len = 1#usize)
    (dstAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) dsts 0#usize = ok dst)
    (srcAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValId) rewritten 0#usize = ok src)
    (origin : opt.fold.origin state.origins.deref src = ok (.FloatLit bits))
    (run : opt.fold.peephole_instr f facts fi lits (.Prim dsts .FloatUnbox args fail) state out =
      ok (f', facts', state', out')) :
    out'.val = out.val ++ [.ConstFloatBits dst bits] ∧ state' = state ∧ f' = f ∧ facts' = facts := by
  simp only [opt.fold.peephole_instr, remap, bind_ok, oneDst, oneArg, ite_true, dstAt, srcAt, origin] at run
  change Std.bind (ok (f, facts, ssa.SsaInstr.ConstFloatBits dst bits, out,
    state.subst, state.origins, true)) _ = _ at run
  rw [bind_ok] at run
  change Std.bind (alloc.vec.Vec.push out (.ConstFloatBits dst bits)) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨stored, wrote, output⟩ := run
  cases Result.ok_injective output
  cases state
  exact ⟨push_ok _ _ _ wrote, rfl, rfl, rfl⟩

theorem float_roundtrip_values (runtime : Runtime World) (caller : Nat) (process : Process World)
    (bits : UInt64) :
    Prim.eval runtime caller process .floatBox [.f64 bits] = .values [.floatBits bits] process [] ∧
    Prim.eval runtime caller process .floatUnbox [.floatBits bits] = .values [.f64 bits] process [] :=
  ⟨rfl, rfl⟩

end BeamcProofs.Opt.FullPassSound.Fold
