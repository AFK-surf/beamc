import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftFloatRegs
import BeamcProofs.Top.LiftB0BifCaught
import BeamcProofs.Top.LiftExCaught
import BeamcProofs.Sim.BeamToSsa.LiftRelocFloat

/-! # Float arithmetic, lift side (M1 floats)

`fadd`/`fsub`/`fmul`/`fdiv` (98–101) and `fnegate` (102) read float registers, take the active
handler's edge (`exc_edge`; the decoder accepts only fail label `0`) and emit one checked float
primitive into a float register (`LiftLiteral.checkedFloat`). The site:

* the primitive returns: `LocalStepSite.fallibleValues` (the result is written, the next bytecode
  follows), on the plain primitive row when no handler is active and on the caught primitive row
  when one is;
* the primitive raises (`badarith`): `ContinuingSite.raiseSite`, unwinding as a raise
  (`RaiseTarget.saved`) or entering the handler landing (`RaiseTarget.current`), whose kind is the
  source handler's (`exc_edge_row_landing_of_edge`, EXC-EDGE-LANDING).

The float primitives do not read or change the process (`float_eval_reprocess`).
-/

namespace BeamcProofs.Top.LiftFloatSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFloatRegs
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open private floatArith evalIndependent from BeamcProofs.Spec.FullPrim

variable {World : Type}

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-! ### The float primitives are pure -/

/-- The same outcome with another process. -/
def reprocess (process : Process World) : PrimOutcome World → PrimOutcome World
  | .values results _ trace => .values results process trace
  | .failed exception _ trace => .failed exception process trace
  | .malformed => .malformed

private theorem floatArith_reprocess (k : FloatOp) (p q : Process World) (a b : UInt64) :
    floatArith k q a b = reprocess q (floatArith k p a b) := by
  unfold floatArith
  dsimp only
  split_ifs <;> simp [reprocess]

private theorem floatArith_shape (k : FloatOp) (p : Process World) (a b : UInt64) :
    (∀ results proc trace, floatArith k p a b = .values results proc trace →
      (∃ v, results = [v]) ∧ trace = []) ∧
    (∀ exc proc trace, floatArith k p a b = .failed exc proc trace → trace = []) := by
  unfold floatArith
  dsimp only
  split_ifs <;> simp <;> (intro results proc trace h1 _ h3; subst h1 h3; exact ⟨⟨_, rfl⟩, rfl⟩)

/-- The float primitives of a checked float row. -/
def PureFloat (op : Prim) : Prop :=
  (∃ k, op = .floatArith k) ∨ op = .floatNegate ∨ op = .floatFromTerm ∨ op = .floatBox

/-- The float primitives neither read nor change the process or the caller. -/
theorem float_eval_reprocess (runtime : Runtime World) (op : Prim)
    (float : PureFloat op) (args : List FullVal)
    (caller caller' : Nat) (p q : Process World) :
    op.eval runtime caller q args = reprocess q (op.eval runtime caller' p args) := by
  rcases float with ⟨k, rfl⟩ | rfl | rfl | rfl
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · simp [Prim.eval, evalIndependent, reprocess]
    · cases x <;> simp [Prim.eval, evalIndependent, reprocess]
    · cases x <;> cases y <;> simp [Prim.eval, evalIndependent, reprocess]
      exact floatArith_reprocess k p q _ _
    · cases x <;> cases y <;> simp [Prim.eval, evalIndependent, reprocess]
  · rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [Prim.eval, evalIndependent, reprocess]
    · cases x <;> simp [Prim.eval, evalIndependent, reprocess]
    · cases x <;> simp [Prim.eval, evalIndependent, reprocess]
  · rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [Prim.eval, evalIndependent, reprocess]
    · cases x <;> simp [Prim.eval, evalIndependent, reprocess]
      split <;> rfl
    · simp [Prim.eval, evalIndependent, reprocess]
  · rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [Prim.eval, evalIndependent, reprocess]
    · cases x <;> simp [Prim.eval, evalIndependent, reprocess]
    · simp [Prim.eval, evalIndependent, reprocess]

/-- A float primitive returns one value and no events, and raises with no events. -/
theorem float_outcome_shape (runtime : Runtime World) (op : Prim)
    (float : PureFloat op) (args : List FullVal)
    (caller : Nat) (p : Process World) :
    (∀ results proc trace, op.eval runtime caller p args = .values results proc trace →
      ∃ v, results = [v] ∧ trace = []) ∧
    (∀ exc proc trace, op.eval runtime caller p args = .failed exc proc trace → trace = []) := by
  rcases float with ⟨k, rfl⟩ | rfl | rfl | rfl
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · simp [Prim.eval, evalIndependent]
    · cases x <;> simp [Prim.eval, evalIndependent]
    · cases x <;> cases y <;> simp [Prim.eval, evalIndependent]
      exact floatArith_shape k p _ _
    · cases x <;> cases y <;> simp [Prim.eval, evalIndependent]
  · rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [Prim.eval, evalIndependent]
    · cases x <;> simp [Prim.eval, evalIndependent]
      intro results proc trace h1 _ h3
      subst h1 h3
      exact ⟨⟨_, rfl⟩, rfl⟩
    · cases x <;> simp [Prim.eval, evalIndependent]
  · rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [Prim.eval, evalIndependent]
    · cases x <;> simp [Prim.eval, evalIndependent]
      all_goals first
        | (intro results proc trace h1 _ h3; subst h1 h3; exact ⟨⟨_, rfl⟩, rfl⟩)
        | (split <;> simp <;> (intro results proc trace h1 _ h3; subst h1 h3; exact ⟨⟨_, rfl⟩, rfl⟩))
    · simp [Prim.eval, evalIndependent]
  · rcases args with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [Prim.eval, evalIndependent]
    · cases x <;> simp [Prim.eval, evalIndependent]
      all_goals (intro results proc trace h1 _ h3; subst h1 h3; exact ⟨⟨_, rfl⟩, rfl⟩)
    · simp [Prim.eval, evalIndependent]

/-! ### The lifter side -/

/-- `floatPrimWrite`, its parts: the primitive and the destination write. -/
theorem float_prim_write_parts {state after : FnLift} {input : LiftInput} {op : ssa.PrimOp}
    {ty : ssa.ValType} {args : alloc.vec.Vec ssa.ValId} {edge : Option ssa.BlockId}
    {dest : Result beam.BeamArg} {index : Usize}
    (run : LiftLiteral.floatPrimWrite state input op ty args edge dest index = ok (.Ok (), after)) :
    ∃ (d : ssa.ValId) (emitted : FnLift) (destination : beam.BeamArg),
      FnLift.prim1 state op args ty edge = ok (d, emitted) ∧ dest = ok destination ∧
      FnLift.write emitted input destination d index = ok (.Ok (), after) := by
  unfold LiftLiteral.floatPrimWrite at run
  obtain ⟨⟨d, emitted⟩, primRun, rest⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨destination, destRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  unfold LiftLiteral.writeOperand at rest
  obtain ⟨⟨⟩, final, writeRun, done⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact ⟨d, emitted, destination, primRun, destRun, writeRun⟩

/-- `checkedFloat`, its parts: the handler edge, the primitive and the destination write. -/
theorem checked_float_parts {state after : FnLift} {input : LiftInput} {op : ssa.PrimOp}
    {args : Slice ssa.ValId} {dest : Result beam.BeamArg} {index : Usize}
    (run : LiftLiteral.checkedFloat state input op args dest index = ok (.Ok (), after)) :
    ∃ (edge : Option ssa.BlockId) (edged : FnLift) (d : ssa.ValId) (emitted : FnLift)
      (destination : beam.BeamArg),
      FnLift.exc_edge state input index = ok (.Ok edge, edged) ∧
      FnLift.prim1 edged op (alloc.slice.Slice.into_vec args) .F64 edge = ok (d, emitted) ∧
      dest = ok destination ∧
      FnLift.write emitted input destination d index = ok (.Ok (), after) := by
  unfold LiftLiteral.checkedFloat at run
  obtain ⟨edge, edged, excRun, rest⟩ := LiftLiteral.lift_continue_success run
  simp only [lift, bind_ok] at rest
  unfold LiftLiteral.floatPrimWrite at rest
  obtain ⟨⟨d, emitted⟩, primRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  obtain ⟨destination, destRun, rest⟩ := (bind_eq_ok _ _ _).mp rest
  unfold LiftLiteral.writeOperand at rest
  obtain ⟨⟨⟩, final, writeRun, done⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact ⟨edge, edged, d, emitted, destination, excRun, primRun, destRun, writeRun⟩

/-- Reading a float register at a sized layout changes nothing and returns its binding. -/
theorem read_f_register_run {state after : FnLift} {input : LiftInput} {index : Usize} {r : U32}
    {id : ssa.ValId} (sized : LiftFrame.RegistersSized state) (range : FloatReg state r)
    (run : FnLift.read_f state input (.FReg r) index = ok (.Ok id, after)) :
    after = state ∧ state.regs.val[fslot state r]? = some (some id) := by
  obtain ⟨slot, ridRun, slotVal⟩ := rid_f sized range
  simp only [FnLift.read_f, ridRun, bind_ok] at run
  obtain ⟨r1, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨rfl, ?_⟩
  rw [← slotVal]
  exact LiftReadPrefix.reg_val_binding valRun

/-- Compaction keeps a primitive without an edge. -/
theorem set_instr_edge_prim_none {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {ids : Slice U32} {updated : ssa.SsaInstr}
    (step : ssa.verify.set_instr_edge (.Prim dsts op args none) ids = ok updated) :
    updated = .Prim dsts op args none := by
  simp only [ssa.verify.set_instr_edge] at step
  exact (Result.ok_injective step).symm

/-- Compaction renumbers a primitive's edge. -/
theorem set_instr_edge_prim_some {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {old : ssa.BlockId} {ids : Slice U32} {updated : ssa.SsaInstr}
    (step : ssa.verify.set_instr_edge (.Prim dsts op args (some old)) ids = ok updated) :
    ∃ new, updated = .Prim dsts op args (some new) := by
  simp only [ssa.verify.set_instr_edge, lift, bind_ok] at step
  obtain ⟨found, _, step⟩ := (bind_eq_ok _ _ _).mp step
  exact ⟨found, (Result.ok_injective step).symm⟩

/-- The float arithmetic row lowers to its reference primitive, plain or caught. -/
theorem lower_float_arith {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {dsts args : alloc.vec.Vec ssa.ValId} {k : ssa.FloatOp}
    {fail : Option ssa.BlockId} {body : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.FloatArith k) args fail)
      (CoreToFullSsa.programLink core funIndex) = some body) :
    ∃ top, LiftSsaExt.prim (.ofProgram core) (.FloatArith k) = some top ∧
      (fail = none → LiftSsaExt.PrimitiveBlock top (args.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) none body) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        body = .caughtPrimitive top (args.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  cases program with
  | reference old =>
    exfalso
    cases k <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    exact LiftSsaExt.float_prim_instr (link := CoreToFullSsa.programLink (funIndex := none) core) (.inl ⟨k, rfl⟩) lowered

/-- `lower_float_arith` in the form `float_prim_site` takes. -/
theorem lower_float_arith_of {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId} {k : ssa.FloatOp} {sop : Prim}
    (sameOp : LiftSsaExt.prim (.ofProgram core) (.FloatArith k) = some (.reference sop)) :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.FloatArith k) argsV fail)
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop) (argsV.val.map (CoreToFullSsa.operand entry))
        (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop) (argsV.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  intro dsts fail rowBody lowered
  obtain ⟨top, topOf, plain, caught⟩ := lower_float_arith lowered
  rw [sameOp] at topOf
  obtain rfl := (Option.some.inj topOf).symm
  exact ⟨plain, caught⟩

/-- Operands in float registers: no target prefix. -/
theorem no_reads {runtime : Runtime World} {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {s t : State World} (site : FramePlacement core s.frame t.frame) {operands : List FullSsa.Operand}
    {values : List FullVal} (read : operands.mapM (FullSsa.Operand.read t.frame.regs) = some values) :
    ∀ readRow, site.state.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      site.state.val_types.val <+: site.fn.val_types.val →
      site.state.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site site.state readRow ready ∧
        operands.mapM (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
  intro readRow rowAt _ _ _
  obtain rfl := Option.some.inj (rowAt.symm.trans site.prefixAt)
  exact ⟨t, [], LiftBranchTrace.Prefix.refl runtime program t, LiftReadPrefix.ReadDone.start site, read,
    fun _ _ => rfl⟩

/-- A reference program has no handler rows: the reference lowering has no `CatchValue` or
`GetException` row, and every row of a lifted function is lowered. -/
theorem reference_no_handler {core : ssa.SsaProgram} {external : Exports} {old : FullSsa.Program}
    {f : ssa.SsaFunction} {base : Nat}
    (run : LiftSsaExt.program core external funIndex = some (.reference old)) (member : f ∈ core.functions.val)
    (placed : CoreToFullSsa.ModuleFunctionAt core f base) {edge : ssa.BlockId}
    {handler : LiftSsaExt.ExceptionTarget} (caught : LiftSsaExt.exceptionTarget f base edge = some handler) :
    False := by
  have rows := LiftSsaExt.linked_rows_at run member placed
  have bad : ∀ (row : Nat) (source : ssa.SsaBlock), f.blocks.val[row]? = some source → ∀ ins rest,
      LiftSsaExt.afterReductionHeader source.instrs.val = ins :: rest →
      (∃ d a, ins = .Prim d .CatchValue a none ∨ ins = .Prim d .GetException a none) → False := by
    intro row source at' ins rest head ⟨d, a, shape⟩
    obtain ⟨_, _, _, _, _, lowered⟩ := rows row source at'
    have mem : ins ∈ source.instrs.val := by
      have : ins ∈ LiftSsaExt.afterReductionHeader source.instrs.val := by rw [head]; exact List.mem_cons_self ..
      exact (List.dropWhile_suffix _).subset this
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨actual, low, _⟩ := lowered i ins hi
    rcases shape with rfl | rfl <;>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at low
  unfold LiftSsaExt.exceptionTarget at caught
  obtain ⟨kind, hk, _⟩ := Option.bind_eq_some_iff.mp caught
  unfold LiftSsaExt.handlerAt at hk
  obtain ⟨source, at', hk⟩ := Option.bind_eq_some_iff.mp hk
  split at hk
  · exact bad _ _ at' _ _ (by assumption) ⟨_, _, .inl rfl⟩
  · exact bad _ _ at' _ _ (by assumption) ⟨_, _, .inr rfl⟩
  · split at hk
    · obtain ⟨landing, la, hk⟩ := Option.bind_eq_some_iff.mp hk
      split at hk
      · exact bad _ _ la _ _ (by assumption) ⟨_, _, .inr rfl⟩
      · cases hk
    · cases hk
  · cases hk

/-- How the `fconv` row lowers: plain, or caught (only in an extended program). -/
theorem lower_float_from_term_of {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction}
    {base : Nat} {entry : List ssa.ValId} {argsV : alloc.vec.Vec ssa.ValId}
    (noRef : ∀ old, program = .reference old → ∀ edge handler,
      LiftSsaExt.exceptionTarget f base edge = some handler → False) :
    ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts .FloatFromTerm argsV fail)
        (CoreToFullSsa.programLink core funIndex) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference .floatFromTerm)
        (argsV.val.map (CoreToFullSsa.operand entry)) (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.reference .floatFromTerm) (argsV.val.map (CoreToFullSsa.operand entry))
          (dsts.val.map (CoreToFullSsa.slot entry)) handler) := by
  intro dsts fail rowBody lowered
  cases program with
  | reference old =>
    refine ⟨fun hf => ?_, fun edge handler _ caught => (noRef old rfl edge handler caught).elim⟩
    subst hf
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim,
      CoreToFullSsa.Internal.continuation] at lowered
    subst lowered
    exact .reference _ _ _ _
  | extended tables code =>
    obtain ⟨top, topOf, plain, caught⟩ :=
      LiftSsaExt.float_prim_instr (link := CoreToFullSsa.programLink (funIndex := none) core) (.inr rfl) lowered
    have : top = .reference .floatFromTerm := by
      simp [LiftSsaExt.prim, CoreToFullSsa.prim] at topOf
      exact topOf.symm
    subst this
    exact ⟨plain, caught⟩

/-- `read_f` of an X/Y register: the term read, then `FloatUnbox` without an edge. -/
theorem read_f_register_source {st : FnLift} {input : LiftInput} {index : Usize} {a : beam.BeamArg}
    (reg : (∃ r, a = .XReg r) ∨ (∃ r, a = .YReg r) ∨ (∃ r y tp, a = .TypedReg r y tp)) :
    ∀ val after, FnLift.read_f st input a index = ok (.Ok val, after) →
      ∃ v mid, FnLift.read st input a index = ok (.Ok v, mid) ∧
        FnLift.prim1 mid .FloatUnbox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v])))
          .F64 none = ok (val, after) := by
  intro val after run
  rcases reg with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, y, tp, rfl⟩
  all_goals
    simp only [FnLift.read_f] at run
    obtain ⟨⟨res, mid⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases res with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok v =>
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := (Result.ok_injective cfRun).symm
      simp only [lift, bind_ok] at run
      obtain ⟨⟨vi, st2⟩, primRun, fin⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain rfl := core.result.Result.Ok.inj h1
      exact ⟨v, mid, readRun, primRun⟩

/-- A source step that moves on did not hit a `malformed` primitive. -/
theorem not_malformed_of_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s s' : State World} {events : Trace} {op : Prim} {srcs : List FullBeam.Src} {dsts : List Nat}
    {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op srcs dsts none)))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (step : LiftGuard.sourceStep runtime source s = .next events s') :
    op.eval runtime s.currentModule s.process values ≠ .malformed := by
  intro bad
  rw [LiftGuard.source_fetch_reference runtime source s fetched] at step
  simp [FullBeam.exec, read, bad] at step

/-! ### The site -/

/-- **A checked float primitive into a float register, at a frame placement.** The dispatch read the
operands (`readState`, the reads given by `reads` once the row is known) and ran `checkedFloat`; the
source runs `sop` on the same values. `lowerOf` is how the installed primitive row lowers. -/
theorem float_prim_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {skip : Usize} {after : FnLift}
    (dispatch : FnLift.lift_instr site.state site.lifted.input site.bytecode site.block = ok (.Ok skip, after))
    (skipZero : skip = 0#usize)
    {readState : FnLift} (mono : LiftReadPrefix.Mono site.current site.state readState)
    (growsRead : LiftEmissionGrowth.Grows site.state readState)
    (labelsR : readState.label_block = site.state.label_block)
    {op : ssa.PrimOp} {args : Slice ssa.ValId} {r : U32}
    (body : LiftLiteral.checkedFloat readState site.lifted.input op args (ok (.FReg r))
      site.bytecode = ok (.Ok (), after))
    (rRange : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    {sop : Prim}
    (lowerOf : ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) site.fn site.base site.entry.params.val
        (.Prim dsts op (alloc.slice.Slice.into_vec args) fail) (CoreToFullSsa.programLink core real.funTable) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference sop)
        ((alloc.slice.Slice.into_vec args).val.map (CoreToFullSsa.operand site.entry.params.val))
        (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget site.fn site.base edge = some handler →
        rowBody = .caughtPrimitive (.reference sop)
          ((alloc.slice.Slice.into_vec args).val.map (CoreToFullSsa.operand site.entry.params.val))
          (dsts.val.map (CoreToFullSsa.slot site.entry.params.val)) handler))
    (pure : PureFloat sop)
    {srcs : List FullBeam.Src} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec sop srcs [2049 + r.val] none)))
    (srcsRead : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (reads : ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val →
      readState.val_types.val <+: site.fn.val_types.val →
      readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∃ ready events, LiftBranchTrace.Prefix runtime program t ready events ∧
        LiftReadPrefix.ReadDone site readState readRow ready ∧
        ((alloc.slice.Slice.into_vec args).val.map (CoreToFullSsa.operand site.entry.params.val)).mapM
          (FullSsa.Operand.read ready.frame.regs) = some values ∧
        ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            t.frame.regs (CoreToFullSsa.slot site.entry.params.val a))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    (safe : sop.eval runtime s.currentModule s.process values ≠ .malformed)
    (argsRead : EdgeArgsRead) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  obtain ⟨edge, edged, dRes, emittedRes, destination, excRun, primRun, destRun, writeRun⟩ := checked_float_parts body
  obtain rfl := (Result.ok_injective destRun).symm
  -- the primitive, as `new_val` then one row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d, allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted, emitRun', primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective primRun)
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  -- growth through the dispatch
  have rowsFinal := LiftB0BifCaught.dispatch_rows_le site stopAt within dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have emittedFits : site.lifted.emitted.blocks.val.length < 2 ^ 32 - 1 := by
    have := fits
    rw [BeamcProofs.Ssa.none_val] at this
    simp [U32.max, U32.numBits] at this
    omega
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have excPost := LiftEmissionGrowth.Worker.exc_edge _ _ _ (heldOf readState) _ excRun
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ excPost.1 _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := by scalar_tac
                                    omega) _ writeRun
  have readyRows : readState.blocks.val.length < 2 ^ 32 := by
    have r0 := excPost.2.2
    have r1 := allocPost.2.2.2
    have r2 := emitPost.2.2
    have r3 := writePost.2.2
    simp only [LiftEmissionGrowth.rows] at r0 r1 r2 r3
    omega
  obtain ⟨edgedShape, typesLe, _, rowsKept, noneIff, -⟩ :=
    LiftReachableFrames.exception_edge_fields excRun readyRows
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  -- the value, the row and the write
  have allocFields : allocated = { edged with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; change edged.cur = _; rw [edgedShape]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks = edged.blocks := by rw [allocFields]
    rw [blocksEq, rowsKept _ _ rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emitShape, allocFields]; change edged.lay = _; rw [edgedShape]; exact layR
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emitShape, allocFields]; change edged.regs = _; rw [edgedShape]; exact regsR
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  have rRangeE : FloatReg emitted r := ⟨by rw [emittedLay]; exact rRange.inside⟩
  obtain ⟨writeShape, writeRegs⟩ := write_f_register sizedE rRangeE writeRun
  have edgedBelow : edged.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate edgedBelow
  -- the row the dispatch leaves
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++
      [.Prim dsts op (alloc.slice.Slice.into_vec args) edge] := instrsEq
  -- the row in the retained function
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts op (alloc.slice.Slice.into_vec args) edge) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have keptAfter := writePost.1
  have typesF : readState.val_types.val <+: site.fn.val_types.val :=
    keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  obtain ⟨ready, events, setup, done, targetRead, readKept⟩ := reads rowF rowAtF laterF typesF litsF
  obtain ⟨ids, updated, rowBody, step, keptPrim, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  -- the source and target primitives, and their outcome
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, site.sourceMod, site.functionMod, site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have writes : dsts.val.map (CoreToFullSsa.slot site.entry.params.val) =
      [CoreToFullSsa.slot site.entry.params.val d] := by rw [dstsVal]; rfl
  have targetAtPc : program.fetch ready.frame.point = some rowBody := by
    rw [done.point]; exact atCode
  have evalT : (LiftSsaExt.Primitive.reference sop).eval runtime ready.currentModule ready.process values =
      reprocess ready.process (sop.eval runtime s.currentModule s.process values) := by
    simp only [LiftSsaExt.Primitive.eval]
    exact float_eval_reprocess runtime sop pure values _ _ _ _
  have evalS : sop.eval runtime s.currentModule s.process values =
      reprocess s.process (sop.eval runtime s.currentModule s.process values) :=
    float_eval_reprocess runtime sop pure values _ _ _ _
  -- a value resumes at the next bytecode
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have writtenRegs : after.regs.val = readState.regs.val.set (fslot site.state r) (some d) := by
    rw [writeRegs, emittedRegs, regsR]; simp only [fslot, emittedLay]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _
    rw [emitShape, allocFields]; change edged.hstack = _; rw [edgedShape]; exact hstackR
  have targetPcA : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point, lenN]
    simp only
    congr 1
    omega
  have freshD : readState.val_types.val.length ≤ d.val := by
    rw [dVal]; exact typesLe
  have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
    LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
  have resume : ∀ value : FullVal, FrameSite core
      (s.advance.withRegs (s.frame.regs.write (2049 + r.val) value)).frame
      (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot site.entry.params.val d) value)).frame :=
    fun value => FramePlacement.prim_write_successor_f (value := value) site done
      stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
      rRange xNarrow yNarrow layoutA writtenRegs stackA freshD handlersReady
  have clearT : ready.frame.handlers = [] := by rw [done.handlersTarget.1]; exact site.handlers.2.1
  -- the handler stack decides the edge
  cases edge with
  | none =>
    have emptyStack : site.state.hstack.val = [] := by rw [← hstackR]; exact noneIff.mp rfl
    have sourceClear : s.frame.handlers = [] := by
      have h := site.handlers.1
      rw [uncaught, emptyStack] at h
      simpa using h
    obtain rfl := set_instr_edge_prim_none step
    have shape := (lowerOf _ _ _ lowered).1 rfl
    rw [writes] at shape
    rcases (show (∃ results trace, sop.eval runtime s.currentModule s.process values = .values results s.process trace) ∨
        (∃ exc trace, sop.eval runtime s.currentModule s.process values = .failed exc s.process trace) by
      revert evalS safe
      cases sop.eval runtime s.currentModule s.process values with
      | values results proc trace => intro _ evalS; exact .inl ⟨results, trace, evalS⟩
      | failed exc proc trace => intro _ evalS; exact .inr ⟨exc, trace, evalS⟩
      | malformed => intro safe _; exact absurd rfl safe) with
      ⟨results, trace, outcome⟩ | ⟨exc, trace, outcome⟩
    · obtain ⟨v, rfl, rfl⟩ := (float_outcome_shape runtime sop pure values _ _).1 _ _ _ outcome
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      exact ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl setup
        targetAtPc (.inl ⟨none, shape⟩) targetRead evalT rfl processReady (by simp [FullSsa.bindResults]) (resume v))⟩
    · obtain rfl := (float_outcome_shape runtime sop pure values _ _).2 _ _ _ outcome
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      exact ⟨none, .raiseSite (LiftBranchTrace.RaiseSource.primitive fetched srcsRead outcome)
        (LiftBranchTrace.RaiseTarget.saved setup sourceClear site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.primitive targetAtPc shape targetRead evalT))
          (fun _ _ active => by rw [sourceClear] at active; cases active)⟩
  | some old =>
    -- a handler is active
    obtain ⟨handler, outer, sourceHandler⟩ : ∃ handler outer, s.frame.handlers = handler :: outer := by
      cases hs : s.frame.handlers with
      | cons handler outer => exact ⟨handler, outer, rfl⟩
      | nil =>
        exfalso
        have h := site.handlers.1
        rw [uncaught, hs] at h
        have empty : site.state.hstack.val = [] := by
          simpa using (List.forall₂_nil_left_iff.mp h)
        exact absurd (noneIff.mpr (by rw [hstackR]; exact empty)) (by simp)
    obtain ⟨new, rfl⟩ := set_instr_edge_prim_some step
    have growsTail : LiftEmissionGrowth.Grows edged after := LiftEmissionGrowth.grows_of_keeps fun _ held => by
      have a := LiftEmissionGrowth.Worker.new_val _ _ held _ allocate
      have e := LiftEmissionGrowth.Worker.emit _ _ a.2.1 _ emitRun'
      exact (LiftEmissionGrowth.Worker.write _ _ _ _ _ e.1 (lt_of_lt_of_le a.1 (max_le_max (le_refl _) e.2.1))
        _ writeRun).1
    have primAtJ : site.original.instrs.val[rowF.instrs.val.length]? =
        some (.Prim dsts op (alloc.slice.Slice.into_vec args) (some old)) := by
      rw [← Nat.add_sub_cancel' grown]; exact primAt
    have excOp : ExcEdgeOp site (site.offset + (rowF.instrs.val.length - site.prefixRow.instrs.val.length)) :=
      ⟨readState, edged, after, site.bytecode, site.block, next, old, rowF.instrs.val.length, _, excRun,
        growsRead, hstackR, labelsR, readyActive, growsTail, emission, primAtJ, rfl, by rw [site.offsetEq]; omega⟩
    obtain ⟨target, caught, kindEq⟩ := exc_edge_row_landing_of_edge setting codeFits site excOp keptPrim
      (edge := new) rfl sourceHandler uncaught
    have rowEq := (lowerOf _ _ _ lowered).2 new target rfl caught
    rw [writes] at rowEq
    have caughtAt : program.fetch ready.frame.point = some (.caughtPrimitive (.reference sop)
        ((alloc.slice.Slice.into_vec args).val.map (CoreToFullSsa.operand site.entry.params.val))
        [CoreToFullSsa.slot site.entry.params.val d] target) := by
      rw [targetAtPc, rowEq]
    rcases (show (∃ results trace, sop.eval runtime s.currentModule s.process values = .values results s.process trace) ∨
        (∃ exc trace, sop.eval runtime s.currentModule s.process values = .failed exc s.process trace) by
      revert evalS safe
      cases sop.eval runtime s.currentModule s.process values with
      | values results proc trace => intro _ evalS; exact .inl ⟨results, trace, evalS⟩
      | failed exc proc trace => intro _ evalS; exact .inr ⟨exc, trace, evalS⟩
      | malformed => intro safe _; exact absurd rfl safe) with
      ⟨results, trace, outcome⟩ | ⟨exc, trace, outcome⟩
    · obtain ⟨v, rfl, rfl⟩ := (float_outcome_shape runtime sop pure values _ _).1 _ _ _ outcome
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      exact ⟨_, .placed site (.fallibleValues fetched srcsRead outcome rfl setup
        caughtAt (.inr ⟨target, rfl⟩) targetRead evalT rfl processReady (by simp [FullSsa.bindResults]) (resume v))⟩
    · obtain rfl := (float_outcome_shape runtime sop pure values _ _).2 _ _ _ outcome
      rw [outcome] at evalT
      simp only [reprocess] at evalT
      have othersA : ∀ j, j ≠ site.current.val → after.blocks.val[j]? = edged.blocks.val[j]? := by
        intro j other
        have blocksEq : allocated.blocks = edged.blocks := by rw [allocFields]
        rw [writeShape]; change emitted.blocks.val[j]? = _
        rw [emittedBlocks, List.getElem?_set_ne (Ne.symm other), blocksEq]
      have parts : LiftExCaught.CaughtRaise runtime program site exc handler :=
        ⟨ready, events, target, readState, edged, after, skip, old, new,
          rowF.instrs.val.length - site.prefixRow.instrs.val.length, dsts, alloc.slice.Slice.into_vec args, op,
          setup, LiftBranchTrace.RaiseInstruction.caught caughtAt targetRead evalT, kindEq,
          regsR, growsRead.params, growsRead.numbers, labelsR, hstackR,
          growsRead.rows.length_le, (List.getElem?_eq_some_iff.mp rowAtF).1, excRun, dispatch,
          growsTail.rows.length_le, othersA, .inr afterActive, primAt, keptPrim, caught,
          by rw [done.point]; show t.frame.point.modAtom = _; rw [site.targetPc],
          done.handlersTarget.1, done.handlersTarget.2, readyRows, growsRead.types, growsTail.types, readKept⟩
      exact ⟨none, .raiseSite (LiftBranchTrace.RaiseSource.primitive fetched srcsRead outcome)
        (LiftBranchTrace.RaiseTarget.current setup sourceHandler site.handlers.2.1
          (LiftBranchTrace.RaiseInstruction.caught caughtAt targetRead evalT) kindEq)
        (parts.lands_any argsRead setting codeFits sourceHandler uncaught stopAt within)⟩


/-! ### The opcodes -/

/-- **`fadd`/`fsub`/`fmul`/`fdiv` (98–101) at a frame placement.** -/
theorem float_binary_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    {kind : LiftLiteral.BinaryFloatOpcode} (opcode : ins.opcode = LiftLiteral.floatOpcode (.binary kind))
    {a b r : U32}
    (argL : Slice.index_usize ins.args.deref 1#usize = ok (.FReg a))
    (argR : Slice.index_usize ins.args.deref 2#usize = ok (.FReg b))
    (argD : Slice.index_usize ins.args.deref 3#usize = ok (.FReg r))
    (aRange : FloatReg site.state a) (bRange : FloatReg site.state b) (rRange : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    {fk : FloatOp}
    (sameOp : LiftSsaExt.prim (.ofProgram core) (.FloatArith (LiftLiteral.binaryFloatOp kind)) =
      some (.reference (.floatArith fk)))
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.floatArith fk)
      [.reg (2049 + a.val), .reg (2049 + b.val)] [2049 + r.val] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    (argsRead : EdgeArgsRead) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lowered, skipZero⟩ := LiftLiteral.float_dispatch_parts found opcode dispatch
  simp only [LiftLiteral.floatBody, argL, bind_ok] at lowered
  obtain ⟨left, st1, readL, rest⟩ := LiftLiteral.lift_continue_success lowered
  obtain ⟨rfl, bindL⟩ := read_f_register_run site.registerWidth aRange readL
  simp only [argR, bind_ok] at rest
  obtain ⟨right, st2, readR, body⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨rfl, bindR⟩ := read_f_register_run site.registerWidth bRange readR
  rw [argD] at body
  obtain ⟨x, sx, tx⟩ := read_f_agrees site.registers aRange bindL
  obtain ⟨y, sy, ty⟩ := read_f_agrees site.registers bRange bindR
  have srcsRead : [FullBeam.Src.reg (2049 + a.val), .reg (2049 + b.val)].mapM (FullBeam.Src.read s.frame.regs) =
      some [x, y] := by simp [FullBeam.Src.read, sx, sy]
  exact float_prim_site (argsRead := argsRead) setting codeFits site uncaught stopAt within dispatch skipZero
    (LiftReadPrefix.Mono.refl _ _) (LiftEmissionGrowth.grows_of_keeps fun _ held => held) rfl body rRange
    xNarrow yNarrow (lower_float_arith_of sameOp) (.inl ⟨fk, rfl⟩) fetched (values := [x, y]) srcsRead
    (no_reads site (by
      show ([left, right].map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read t.frame.regs) = _
      simp [CoreToFullSsa.operand, FullSsa.Operand.read, tx, ty]))
    nextPc process (not_malformed_of_step fetched srcsRead moves)

/-- **`fnegate` (102) at a frame placement.** -/
theorem float_negate_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.floatOpcode .negate)
    {a r : U32}
    (argL : Slice.index_usize ins.args.deref 1#usize = ok (.FReg a))
    (argD : Slice.index_usize ins.args.deref 2#usize = ok (.FReg r))
    (aRange : FloatReg site.state a) (rRange : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    (fetched : source.fetch s.frame.point = some (.reference (.exec .floatNegate
      [.reg (2049 + a.val)] [2049 + r.val] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    (argsRead : EdgeArgsRead) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lowered, skipZero⟩ := LiftLiteral.float_dispatch_parts found opcode dispatch
  simp only [LiftLiteral.floatBody, argL, bind_ok] at lowered
  obtain ⟨left, st1, readL, body⟩ := LiftLiteral.lift_continue_success lowered
  obtain ⟨rfl, bindL⟩ := read_f_register_run site.registerWidth aRange readL
  rw [argD] at body
  obtain ⟨x, sx, tx⟩ := read_f_agrees site.registers aRange bindL
  have srcsRead : [FullBeam.Src.reg (2049 + a.val)].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    simp [FullBeam.Src.read, sx]
  exact float_prim_site (argsRead := argsRead) setting codeFits site uncaught stopAt within dispatch skipZero
    (LiftReadPrefix.Mono.refl _ _) (LiftEmissionGrowth.grows_of_keeps fun _ held => held) rfl body rRange
    xNarrow yNarrow (lower_float_arith_of (by simp [LiftSsaExt.prim, CoreToFullSsa.prim])) (.inr (.inl rfl))
    fetched (values := [x]) srcsRead
    (no_reads site (by
      show ([left].map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read t.frame.regs) = _
      simp [CoreToFullSsa.operand, FullSsa.Operand.read, tx]))
    nextPc process (not_malformed_of_step fetched srcsRead moves)


/-- **`fconv` (97) at a frame placement.** The source term is read (a register, or a literal the
lifter materializes); `FloatFromTerm` converts it, raising `badarith` on a non-number. -/
theorem float_convert_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (codeFits : F0CodeFits real)
    (site : FramePlacement core s.frame t.frame)
    (uncaught : s.frame.caught = none)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.floatOpcode .convert)
    {srcArg : beam.BeamArg} {r : U32}
    (argS : Slice.index_usize ins.args.deref 0#usize = ok srcArg)
    (argD : Slice.index_usize ins.args.deref 1#usize = ok (.FReg r))
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : LiftReadPrefix.ArgInRange site.state srcArg)
    (rRange : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : site.context.src srcArg = some src) (value : src.read s.frame.regs = some x)
    (fetched : source.fetch s.frame.point = some (.reference (.exec .floatFromTerm [src] [2049 + r.val] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s')
    (argsRead : EdgeArgsRead) :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lowered, skipZero⟩ := LiftLiteral.float_dispatch_parts found opcode dispatch
  simp only [LiftLiteral.floatBody, argS, bind_ok] at lowered
  obtain ⟨v, readState, readRun, body⟩ := LiftLiteral.lift_continue_success lowered
  rw [argD] at body
  have growsRead : LiftEmissionGrowth.Grows site.state readState :=
    LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1
  have labelsR : readState.label_block = site.state.label_block :=
    congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun)
  have srcsRead : [src].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  exact float_prim_site (argsRead := argsRead) setting codeFits site uncaught stopAt within dispatch skipZero
    (LiftReadPrefix.read_mono readRun site.active) growsRead labelsR body rRange xNarrow yNarrow
    (lower_float_from_term_of fun old same _ _ caught => reference_no_handler (same ▸ projected)
      site.lifted.installed located caught)
    (.inr (.inr (.inl rfl))) fetched (values := [x]) srcsRead
    (fun readRow rowAt later typesP litsP => by
      let events : Trace := []
      obtain ⟨ready, run, done, operandRead, kept⟩ := LiftExCaught.read_prefix_kept site projected unique fits
        readRun decoded value inRange linked litsP rowAt later typesP
      refine ⟨ready, events, run, done, ?_, kept⟩
      show ([v].map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) = _
      simp [operandRead])
    nextPc process (not_malformed_of_step fetched srcsRead moves)


/-- **`fmove` from a float register to an X/Y register (96, `fstore`) at a frame placement.** The
lifter boxes the double (`FloatBox`, never failing, no edge) into the destination register. -/
theorem float_box_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.floatOpcode .move)
    {a : U32} {dst : LiftFrame.Register}
    (argS : Slice.index_usize ins.args.deref 0#usize = ok (.FReg a))
    (argD : Slice.index_usize ins.args.deref 1#usize = ok dst.operand)
    (aRange : FloatReg site.state a)
    (dstRange : dst.inRange site.state) (aliasFree : dst.unaliased site.state)
    (fetched : source.fetch s.frame.point = some (.reference (.exec .floatBox
      [.reg (2049 + a.val)] [dst.beamSlot] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lowered, skipZero⟩ := LiftLiteral.float_dispatch_parts found opcode dispatch
  have dstFlag : LiftLiteral.floatRegister dst.operand = false := by cases dst <;> rfl
  simp only [LiftLiteral.floatBody, LiftLiteral.lowerFMove, argS, argD, bind_ok, dstFlag] at lowered
  simp only [LiftLiteral.floatRegister, LiftLiteral.moveFloatValue] at lowered
  obtain ⟨vId, st1, readRun, body⟩ := LiftLiteral.lift_continue_success lowered
  obtain ⟨rfl, bindA⟩ := read_f_register_run site.registerWidth aRange readRun
  simp only [lift, bind_ok] at body
  obtain ⟨d, emitted, destination, primRun, destRun, writeRun⟩ := float_prim_write_parts body
  obtain rfl := (Result.ok_injective destRun).symm
  obtain ⟨x, sx, tx⟩ := read_f_agrees site.registers aRange bindA
  -- the primitive, as `new_val` then one row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d', allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted', emitRun', primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨hd, he⟩ := Prod.mk.inj (Result.ok_injective primRun)
  subst hd he
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  -- growth through the dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ (heldOf site.state) _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d'.val < max (2 ^ 32) _ by have : d'.val < 2 ^ 32 := by scalar_tac
                                     omega) _ writeRun
  have allocFields : allocated = { site.state with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; exact site.active
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = site.prefixRow := by
    have blocksEq : allocated.blocks = site.state.blocks := by rw [allocFields]
    rw [blocksEq, site.prefixAt] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted'.lay = site.state.lay := by
    rw [emitShape, allocFields]
  have emittedRegs : emitted'.regs = site.state.regs := by
    rw [emitShape, allocFields]
  have dstRangeE : dst.inRange emitted' := by
    cases dst <;> simpa only [LiftFrame.Register.inRange, emittedLay] using dstRange
  have sizedE : LiftFrame.RegistersSized emitted' := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  obtain ⟨writeShape, writeRegs⟩ := LiftF0Sites.write_register dstRangeE sizedE writeRun
  have stateBelow : site.state.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate stateBelow
  let nextRow : ssa.SsaBlock := { site.prefixRow with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted'.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted'.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = site.prefixRow.instrs.val ++
      [.Prim dsts .FloatBox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [vId]))) none] :=
    instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length + 0]? =
      some (.Prim dsts .FloatBox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [vId]))) none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_zero, ← complete]
    change (instrsN.val ++ suffix)[site.prefixRow.instrs.val.length]? = _
    rw [instrsVal]
    simp
  obtain ⟨ids, updated, rowBody, step, _, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  obtain rfl := set_instr_edge_prim_none step
  rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.floatBox,
      [CoreToFullSsa.operand site.entry.params.val vId], [CoreToFullSsa.slot site.entry.params.val d'], none⟩)
    (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.Internal.continuation, dstsVal]
        first | rfl | exact ⟨vId, rfl, rfl⟩)
    rfl] at lowered
  obtain rfl := (Option.some.inj lowered).symm
  have targetAtPc : program.fetch t.frame.point = some (.reference (.prim ⟨.floatBox,
      [CoreToFullSsa.operand site.entry.params.val vId], [CoreToFullSsa.slot site.entry.params.val d'], none⟩)) := by
    simpa only [Nat.add_zero] using atCode
  -- the outcome
  have pure : PureFloat .floatBox := .inr (.inr (.inr rfl))
  have targetRead : [CoreToFullSsa.operand site.entry.params.val vId].mapM (FullSsa.Operand.read t.frame.regs) =
      some [x] := by simp [CoreToFullSsa.operand, FullSsa.Operand.read, tx]
  have srcsRead : [FullBeam.Src.reg (2049 + a.val)].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    simp [FullBeam.Src.read, sx]
  have evalS := float_eval_reprocess runtime .floatBox pure [x] s.currentModule s.currentModule s.process s.process
  have evalT := float_eval_reprocess runtime .floatBox pure [x] t.currentModule s.currentModule s.process t.process
  cases outcome : Prim.floatBox.eval runtime s.currentModule s.process [x] with
  | malformed => exact absurd outcome (not_malformed_of_step fetched srcsRead moves)
  | failed exc proc trace =>
    exfalso
    cases x <;> simp [Prim.eval, evalIndependent] at outcome
  | values results proc trace =>
    have outcome' : Prim.floatBox.eval runtime s.currentModule s.process [x] = .values results s.process trace := by
      rw [evalS, outcome]; rfl
    rw [outcome] at evalT
    simp only [reprocess] at evalT
    obtain ⟨v, rfl, rfl⟩ := (float_outcome_shape runtime .floatBox pure [x] _ _).1 _ _ _ outcome'
    have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
    have liftSame : dst.liftSlot emitted' = dst.liftSlot site.state := by
      cases dst <;> simp only [LiftFrame.Register.liftSlot, emittedLay]
    have writtenRegs : after.regs.val = site.state.regs.val.set (dst.liftSlot site.state) (some d') := by
      rw [writeRegs, emittedRegs, liftSame]
    have stackA : after.hstack = site.state.hstack := by
      rw [writeShape]; change emitted'.hstack = _
      rw [emitShape, allocFields]
    have targetPcA : t.advance.frame.point =
        { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
      have lenN : nextRow.instrs.val.length = site.prefixRow.instrs.val.length + 1 := by
        change instrsN.val.length = _; rw [instrsVal]; simp
      show { t.frame.point with pc := t.frame.point.pc + 1 } = _
      rw [lenN]
      simp only
      congr 1
      omega
    have freshD : site.state.val_types.val.length ≤ d'.val := by rw [dVal]
    have resume := LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := v) site
      (LiftReadPrefix.ReadDone.start site) stopAt within dispatch nextIdx afterActive nextAt
      (by rw [nextIdx, skipZero]; exact nextPc) targetPcA dstRange aliasFree layoutA writtenRegs stackA freshD
      site.handlers
    exact ⟨_, .placed site (.fallibleValues fetched srcsRead outcome' rfl (LiftBranchTrace.Prefix.refl runtime program t)
      targetAtPc (.inl ⟨none, .reference _ _ _ _⟩) targetRead (by simpa [LiftSsaExt.Primitive.eval] using evalT)
      rfl process (by simp [FullSsa.bindResults]) resume)⟩


/-- **`fmove` into a float register from a term the lifter unboxes (96, `fload`) at a frame
placement.** The lifter reads the term (`read`, a register or a materialized literal) and unboxes it
(`FloatUnbox`, no edge) into the float register (`unboxed`: how `read_f` lowered this operand). The
source `floatLoad` is stuck on a non-float, so only a float term reaches the site. -/
theorem float_load_site
    {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {program : LiftSsaExt.Program} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source)
    (site : FramePlacement core s.frame t.frame)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop)
    (within : site.bytecode < stop)
    {ins : beam.BeamInstr} (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode = LiftLiteral.floatOpcode .move)
    {srcArg : beam.BeamArg} {r : U32}
    (argS : Slice.index_usize ins.args.deref 0#usize = ok srcArg)
    (argD : Slice.index_usize ins.args.deref 1#usize = ok (.FReg r))
    (srcNotF : LiftLiteral.floatRegister srcArg = false)
    (unboxed : ∀ val after, FnLift.read_f site.state site.lifted.input srcArg site.bytecode = ok (.Ok val, after) →
      ∃ v mid, FnLift.read site.state site.lifted.input srcArg site.bytecode = ok (.Ok v, mid) ∧
        FnLift.prim1 mid .FloatUnbox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v])))
          .F64 none = ok (val, after))
    (linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    (inRange : LiftReadPrefix.ArgInRange site.state srcArg)
    (rRange : FloatReg site.state r)
    (xNarrow : site.state.lay.nx.val ≤ 1024) (yNarrow : site.state.lay.ny.val ≤ 1025)
    {src : FullBeam.Src} {x : FullVal}
    (decoded : site.context.src srcArg = some src) (value : src.read s.frame.regs = some x)
    (fetched : source.fetch s.frame.point = some (.reference (.exec .floatLoad [src] [2049 + r.val] none)))
    (nextPc : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1))
    (process : { s.process with reds := 0 } = { t.process with reds := 0 })
    {s' : State World} {events : Trace} (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ width, ContinuingSite runtime source program core s t width := by
  have projected := setting.links
  have fits := site.lifted.rows
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located := LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨lowered, skipZero⟩ := LiftLiteral.float_dispatch_parts found opcode dispatch
  simp only [LiftLiteral.floatBody, LiftLiteral.lowerFMove, argS, argD, bind_ok, srcNotF] at lowered
  simp only [LiftLiteral.floatRegister, LiftLiteral.moveFloatValue] at lowered
  obtain ⟨val, st1, readFRun, rest⟩ := LiftLiteral.lift_continue_success lowered
  unfold LiftLiteral.writeOperand at rest
  obtain ⟨⟨⟩, final, writeRun, done0⟩ := LiftLiteral.lift_continue_success rest
  obtain ⟨_, hfa⟩ := Prod.mk.inj (Result.ok_injective done0)
  subst final
  obtain ⟨v, readState, readRun, primRun⟩ := unboxed _ _ readFRun
  -- the source value is a float
  have safe := not_malformed_of_step fetched (show [src].mapM (FullBeam.Src.read s.frame.regs) = some [x] by
    rw [List.mapM_cons, value]; rfl) moves
  obtain ⟨b, rfl⟩ : ∃ b, x = .floatBits b := by
    cases x
    case floatBits b => exact ⟨b, rfl⟩
    all_goals exact absurd (by simp [Prim.eval, evalIndependent]) safe
  -- the primitive, as `new_val` then one row
  unfold FnLift.prim1 at primRun
  obtain ⟨⟨d, allocated⟩, allocate, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨instruction, made, primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨emitted, emitRun', primRun⟩ := (bind_eq_ok _ _ _).mp primRun
  obtain ⟨hd, he⟩ := Prod.mk.inj (Result.ok_injective primRun)
  subst hd he
  obtain ⟨dsts, rfl, dstsVal⟩ := LiftControl.result_primitive_spec made
  have mono := LiftReadPrefix.read_mono readRun site.active
  obtain ⟨regsR, layR, curR, bendR, hstackR, litBaseR⟩ := mono.fields
  have readyActive : readState.cur = some site.current := curR.trans site.active
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ site.prefixAt
  -- growth through the dispatch
  obtain ⟨rowsFit, typesKept, litsKept, valuesFit⟩ := LiftB0Test.dispatch_bounds site fits stopAt within dispatch
  have wideOf : ∀ st : FnLift, LiftEmissionGrowth.Names (2 ^ 32) (LiftEmissionGrowth.count st) st.regs.val := by
    intro st _ v _
    have : v.val < 2 ^ 32 := by scalar_tac
    omega
  have heldOf : ∀ st : FnLift, LiftEmissionGrowth.Keeps (2 ^ 32) st st := fun st =>
    ⟨rfl, le_refl _, .refl _, ⟨wideOf st, rfl⟩, rfl, rfl, LiftEmissionGrowth.frozen_refl _, List.prefix_rfl,
      List.prefix_rfl⟩
  have allocPost := LiftEmissionGrowth.Worker.new_val _ _ (heldOf readState) _ allocate
  have emitPost := LiftEmissionGrowth.Worker.emit _ _ allocPost.2.1 _ emitRun'
  have writePost := LiftEmissionGrowth.Worker.write _ _ _ _ _ emitPost.1
    (show d.val < max (2 ^ 32) _ by have : d.val < 2 ^ 32 := by scalar_tac
                                    omega) _ writeRun
  have allocFields : allocated = { readState with val_types := allocated.val_types } :=
    LiftRegisters.value_allocation_shape allocate
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emitRun'
  have allocCur : allocated.cur = some site.current := by
    rw [allocFields]; exact readyActive
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsEq⟩ := emitRow
  have rowAEq : rowA = rowF := by
    have blocksEq : allocated.blocks = readState.blocks := by rw [allocFields]
    rw [blocksEq, rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  subst rowA
  have emittedLay : emitted.lay = site.state.lay := by
    rw [emitShape, allocFields]; exact layR
  have emittedRegs : emitted.regs = site.state.regs := by
    rw [emitShape, allocFields]; exact regsR
  have sizedE : LiftFrame.RegistersSized emitted := by
    have w := site.registerWidth
    unfold LiftFrame.RegistersSized at w ⊢
    rw [emittedRegs, emittedLay]; exact w
  have rRangeE : FloatReg emitted r := ⟨by rw [emittedLay]; exact rRange.inside⟩
  obtain ⟨writeShape, writeRegs⟩ := write_f_register sizedE rRangeE writeRun
  have readBelow : readState.val_types.val.length < 2 ^ 32 := by
    have c2 := emitPost.2.1
    have c3 := writePost.2.1
    have c1 := allocPost.2.2.1
    simp only [LiftEmissionGrowth.count] at c1 c2 c3
    omega
  obtain ⟨_, allocTypes, dVal⟩ := LiftReadPrefix.new_val_shape allocate readBelow
  let nextRow : ssa.SsaBlock := { rowF with instrs := instrsN }
  have nextAt : after.blocks.val[site.current.val]? = some nextRow := by
    have inside : site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [writeShape]
    change emitted.blocks.val[site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some site.current := by
    rw [writeShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  have instrsVal : instrsN.val = rowF.instrs.val ++
      [.Prim dsts .FloatUnbox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v]))) none] :=
    instrsEq
  obtain ⟨next, nextIdx, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  obtain ⟨final', atFinal, _, finalBody⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
  have grown := grownF.length_le
  have primAt : site.original.instrs.val[site.prefixRow.instrs.val.length +
      (rowF.instrs.val.length - site.prefixRow.instrs.val.length)]? =
      some (.Prim dsts .FloatUnbox (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [v]))) none) := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowF.instrs.val.length]? = _
    rw [instrsVal]
    simp
  have laterF : rowF.instrs.val <+: site.original.instrs.val :=
    (show rowF.instrs.val <+: nextRow.instrs.val by
      change rowF.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have keptAfter := writePost.1
  have typesF : readState.val_types.val <+: site.fn.val_types.val :=
    keptAfter.2.2.2.2.2.2.2.1.trans typesKept
  have litsF : readState.new_lits.val <+: site.lifted.emitted.new_lits.val :=
    keptAfter.2.2.2.2.2.2.2.2.trans litsKept
  let events : Trace := []
  obtain ⟨ready, setup, done, operandRead⟩ := LiftReadPrefix.read_prefix (runtime := runtime) site projected unique fits
    readRun decoded value inRange linked litsF rowAtF laterF typesF
  obtain ⟨ids, updated, rowBody, step, _, lowered, atCode⟩ :=
    LiftB0BifCaught.FramePlacement.installed_at site projected located fits primAt
  obtain rfl := set_instr_edge_prim_none step
  rw [LiftSsaExt.Program.lower_reference (body := .prim ⟨.floatUnbox,
      [CoreToFullSsa.operand site.entry.params.val v], [CoreToFullSsa.slot site.entry.params.val d], none⟩)
    (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.Internal.continuation, dstsVal]
        first | rfl | exact ⟨v, rfl, rfl⟩)
    rfl] at lowered
  obtain rfl := (Option.some.inj lowered).symm
  have targetAtPc : program.fetch ready.frame.point = some (.reference (.prim ⟨.floatUnbox,
      [CoreToFullSsa.operand site.entry.params.val v], [CoreToFullSsa.slot site.entry.params.val d], none⟩)) := by
    rw [done.point]; exact atCode
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [process, setup.process]
  have layoutA : after.lay = site.state.lay := by rw [writeShape]; exact emittedLay
  have writtenRegs : after.regs.val = readState.regs.val.set (fslot site.state r) (some d) := by
    rw [writeRegs, emittedRegs, regsR]; simp only [fslot, emittedLay]
  have stackA : after.hstack = site.state.hstack := by
    rw [writeShape]; change emitted.hstack = _
    rw [emitShape, allocFields]; exact hstackR
  have targetPcA : ready.advance.frame.point =
      { t.frame.point with pc := t.frame.point.pc + (nextRow.instrs.val.length - site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowF.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point, lenN]
    simp only
    congr 1
    omega
  have freshD : readState.val_types.val.length ≤ d.val := by rw [dVal]
  have handlersReady : FrameHandlersAgree site.context site.state s.frame ready.frame :=
    LiftB0MapSite.handlers_of_same site.handlers done.handlersTarget.1 done.handlersTarget.2
  have resume := FramePlacement.prim_write_successor_f (value := .f64 b) site done
    stopAt within dispatch nextIdx afterActive nextAt (by rw [nextIdx, skipZero]; exact nextPc) targetPcA
    rRange xNarrow yNarrow layoutA writtenRegs stackA freshD handlersReady
  exact ⟨_, .placed site (.fallibleValues fetched (by rw [List.mapM_cons, value]; rfl)
    (show Prim.floatLoad.eval runtime s.currentModule s.process [.floatBits b] = .values [.f64 b] s.process [] by
      simp [Prim.eval, evalIndependent])
    rfl setup targetAtPc (.inl ⟨none, .reference _ _ _ _⟩)
    (by simp [operandRead])
    (show (LiftSsaExt.Primitive.reference .floatUnbox).eval runtime ready.currentModule ready.process
        [.floatBits b] = .values [.f64 b] ready.process [] by
      simp [LiftSsaExt.Primitive.eval, Prim.eval, evalIndependent])
    rfl processReady (by simp [FullSsa.bindResults]) resume)⟩

end BeamcProofs.Top.LiftFloatSites
