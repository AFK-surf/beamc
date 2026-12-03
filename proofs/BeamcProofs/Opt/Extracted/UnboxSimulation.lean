import BeamcProofs.Opt.Extracted.UnboxLayout
import BeamcProofs.Opt.Extracted.DualAbiSimulation
import BeamcProofs.Opt.Extracted.SpecretRefinement

namespace BeamcProofs.Opt.Extracted.Unbox

open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open ProgramSimulation LiftCfgSimulation ForwardRewrite
open InstDceFull (readArguments writeArguments)
open Aeneas.Std BeamcCore.Opt

variable {World : Type}

/-- The unboxed representation carries every bit of the original float,
including the sign bit of zero. -/
theorem float_roundtrip (runtime : Runtime World) (caller : Nat) (process : Process World)
    (bits : UInt64) :
    Prim.floatUnbox.eval runtime caller process [.floatBits bits] = .values [.f64 bits] process ∧
    Prim.floatBox.eval runtime caller process [.f64 bits] = .values [.floatBits bits] process := ⟨rfl, rfl⟩

theorem box_projection (f : ssa.SsaFunction) (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {dsts args : Specret.Values} {boxed raw : ssa.ValId}
    (dst : dsts.val = [boxed]) (arg : args.val = [raw]) :
    CoreToFullSsa.instr f base entry (.Prim dsts .FloatBox args none) link =
      some (.prim ⟨.floatBox, [CoreToFullSsa.operand entry raw], [CoreToFullSsa.slot entry boxed], none⟩) := by
  simp only [CoreToFullSsa.instr, CoreToFullSsa.prim, dst, arg]
  rfl

theorem raw_literal_projection {f : ssa.SsaFunction} (base : Nat) (entry : List ssa.ValId)
    (link : CoreToFullSsa.Link) {raw : ssa.ValId} (bits : U64)
    (typed : f.val_types.val[raw.val]? = some .F64) :
    CoreToFullSsa.instr f base entry (.ConstFloatBits raw bits) link =
      some (.prim ⟨.move, [.constant (.f64 (UInt64.ofNat bits.val))], [CoreToFullSsa.slot entry raw], none⟩) := by
  change (match f.val_types.val[raw.val]? with
    | some .Term => _
    | some .F64 => _
    | _ => none) = _
  rw [typed]
  rfl

theorem float_box_step {runtime : Runtime World} {program : Program} {state : State World}
    {operand : Operand} {slot : Nat} {bits : UInt64}
    (code : CoreToFullSsa.codeAt program state = some (.prim ⟨.floatBox, [operand], [slot], none⟩))
    (read : operand.read state.frame.regs = some (.f64 bits)) :
    Specret.ReplayStep runtime program state (state.advance.withRegs (state.frame.regs.write slot (.floatBits bits))) :=
  DualAbi.conversion_step code read rfl rfl

theorem float_literal_step {runtime : Runtime World} {program : Program} {state : State World}
    {slot : Nat} (bits : UInt64)
    (code : CoreToFullSsa.codeAt program state = some (.prim ⟨.move, [.constant (.f64 bits)], [slot], none⟩)) :
    Specret.ReplayStep runtime program state (state.advance.withRegs (state.frame.regs.write slot (.f64 bits))) :=
  DualAbi.conversion_step code rfl rfl rfl

inductive ValueAgreement : FullVal → FullVal → Prop where
  | keep (value : FullVal) : ValueAgreement value value
  | raw (bits : UInt64) : ValueAgreement (.floatBits bits) (.f64 bits)

/-- The read obligation is indexed by the production decision. A selected
argument reads the raw shadow of the same boxed bits, an unchanged
position reads the same value. -/
theorem Argument.values {mask : Slice Bool} {shadow : Slice ssa.ValId} {position : Nat} {old new : ssa.ValId}
    (edit : Argument mask shadow position old new) (left right : FullVal)
    (boxed : (mask.val[position]? = some true →
        ∃ bits, left = .floatBits bits ∧ right = .f64 bits))
    (retained : mask.val[position]? ≠ some true → left = right) :
    ValueAgreement left right := by
  cases edit with
  | keep unmarked =>
    cases retained unmarked
    exact .keep _
  | raw marked _ =>
    obtain ⟨bits, rfl, rfl⟩ := boxed marked
    exact .raw bits

def edgeState (runtime : Runtime World) (state : State World) (edge : Edge) (bindings : List (Nat × FullVal)) :
    State World :=
  let next := (state.withRegs (writeArguments state.frame.regs bindings)).atPc edge.target
  let cost := if edge.target ≤ state.frame.point.pc then 1 else 0
  { next with process := { next.process with reds := (charge runtime.sliceReds state.process.reds cost).2 } }

/-- Read both sets of arguments before either side writes its phi
bindings, and retain each side's actual backward-edge charge. -/
theorem match_edges {runtime : Runtime World} {source target : Program}
    {related : State World → State World → Prop} {s t : State World}
    {sc tc : Operand} {sy sn ty tn : Edge} {choose : Bool}
    {left right : List (Nat × FullVal)}
    (sourceCode : CoreToFullSsa.codeAt source s = some (.control (.condBr sc sy sn)))
    (targetCode : CoreToFullSsa.codeAt target t = some (.control (.condBr tc ty tn)))
    (sourceChoice : sc.read s.frame.regs = some (.bool choose))
    (targetChoice : tc.read t.frame.regs = some (.bool choose))
    (sourceRead : readArguments s.frame.regs (if choose then sy else sn).arguments = some left)
    (targetRead : readArguments t.frame.regs (if choose then ty else tn).arguments = some right)
    (joined : related (edgeState runtime s (if choose then sy else sn) left)
      (edgeState runtime t (if choose then ty else tn) right)) :
    MatchStep (step runtime source) related s (step runtime target t) :=
  InlineSimulation.match_transfer
    (control_edge_step runtime source s sourceCode sourceChoice sourceRead)
    (control_edge_step runtime target t targetCode targetChoice targetRead) joined

end BeamcProofs.Opt.Extracted.Unbox
