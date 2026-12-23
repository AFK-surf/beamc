import BeamcProofs.Top.LiftOpcodeSites
import BeamcProofs.Top.LiftTestDecode
import BeamcProofs.Top.LiftB0TaggedTuple

/-! # Type tests, type guards and comparisons, by opcode (G4 `arith`)

`OpcodeSites .arith` for the reference type tests (`unary_test_opcodes`, `float_test_opcode`, `function_arity_opcode`,
`tagged_tuple_opcode`, `native_record_opcode`, `record_accessible_opcode`), the decoded type guards
(`type_guard_opcodes`) and the term comparisons (`comparison_opcodes`). The sites are those of
`LiftB0TypeTests`, `LiftB0TaggedTuple`, `LiftRecordFamily` and `LiftB0Arms`; here the operands come from the
decoded bytecode, for any operand the front end accepts.
-/

namespace BeamcProofs.Top.LiftTestOpcodes

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftTestDecode
open BeamcProofs.Top.LiftRecordFamilySites (failTarget_cases)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## What a test that runs gives -/

/-- A type test that is not stuck has an answer. -/
theorem check_of_moves {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {T : BeamcProofs.Spec.TypeTest} {srcs : List FullBeam.Src} {fail : Option Nat} {values : List FullVal}
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.typeTest T) srcs [] fail)))
    (read : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) : ∃ passes, T.check values = some passes := by
  cases h : T.check values with
  | some passes => exact ⟨passes, rfl⟩
  | none =>
    exact absurd (by simp [Prim.eval, h]) (LiftRecordFamily.not_malformed_of_step_at fetched read moves)

/-- A one-operand type test that is not stuck reads its operand and has an answer. -/
theorem unary_runs {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {T : BeamcProofs.Spec.TypeTest} {src : FullBeam.Src} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec (.typeTest T) [src] [] fail)))
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ x passes, src.read s.frame.regs = some x ∧ T.check [x] = some passes := by
  obtain ⟨x, read⟩ := LiftRecordFamilySites.read_one fetched moves
  obtain ⟨passes, checked⟩ := check_of_moves (values := [x]) fetched (by simp [read]) moves
  exact ⟨x, passes, read, checked⟩

/-- A two-operand primitive that is not stuck reads both operands. -/
theorem two_run {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World} {op : Prim}
    {a b : FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op [a, b] dsts fail)))
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ x y, a.read s.frame.regs = some x ∧ b.read s.frame.regs = some y ∧
      [a, b].mapM (FullBeam.Src.read s.frame.regs) = some [x, y] := by
  obtain ⟨xs, reads⟩ := exec_reads_run fetched moves
  cases hx : a.read s.frame.regs with
  | none => simp [hx] at reads
  | some x =>
    cases hy : b.read s.frame.regs with
    | none => simp [hx, hy] at reads
    | some y => exact ⟨x, y, rfl, rfl, by simp [hx, hy]⟩

theorem labelOf (label : U32) : BeamcCore.Lift.ssa.lift.label_of (.Label label) = ok label := by
  simp [BeamcCore.Lift.ssa.lift.label_of]

/-! ## Type tests -/

variable {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

open private lowerFrameAndTypes from BeamcProofs.Frontend.DecodeInstructions in
/-- A placed type test lowered through the frame and type-test group, to one instruction. -/
theorem placed_type_test (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    (family : instrFamily instruction = .arith) (tests : TypeTestOpcode op) :
    ∃ i, instruction = .reference i ∧ p.rest = [] ∧
      lowerFrameAndTypes p.site.context op p.ins.args.val = some i := by
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨f, l, e, low, restEq, _⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · obtain ⟨i, group, single⟩ := lower_type_group (by rw [opcode]; exact tests) low
    obtain ⟨rfl, rfl⟩ := List.cons.inj single
    rw [opcode] at group
    exact ⟨_, e, restEq, group⟩
  · exfalso
    have := guard_opcode decoded
    unfold TypeTestOpcode at tests
    omega
  · exfalso
    have := data_opcode decoded
    unfold TypeTestOpcode at tests
    omega

/-- **The unary type tests**: 45, 47, 49, 50, 51, 53, 55, 77, 114, 129, 186. -/
theorem unary_test_opcodes {op : Nat}
    (unary : op = 45 ∨ op = 47 ∨ op = 49 ∨ op = 50 ∨ op = 51 ∨ op = 53 ∨ op = 55 ∨ op = 77 ∨ op = 114 ∨
      op = 129 ∨ op = 186) : OpcodeSites .arith op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, rfl, single, group⟩ := placed_type_test p family (by unfold TypeTestOpcode; omega)
  obtain ⟨X, T, fail, src, sv, pc, test⟩ := lower_unary unary group
  obtain rfl := test.lowered
  obtain ⟨label, rfl, failPc⟩ := jumpTarget_label test.target
  obtain ⟨x, passes, read, checked⟩ := unary_runs p.fetched (ne_stuck_of_next moves)
  exact LiftB0TypeTests.type_test_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
    p.within p.found (UScalar.eq_of_val_eq (by rw [p.opcode]; exact test.opcode.symm)) test.args test.tested
    p.linked (p.inRange (by rw [test.args]; simp)) test.source read p.fetched checked (p.next single) edgeArgsRead
    p.setting p.shape.codeFits (labelOf label) failPc

/-- **`is_float`** (46): the test links to a reference primitive, not to the raw-Boolean row of the others. -/
theorem float_test_opcode : OpcodeSites .arith 46 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, rfl, single, group⟩ := placed_type_test p family (by unfold TypeTestOpcode; omega)
  obtain ⟨fail, src, sv, pc, args, source, target, rfl⟩ := lower_float_test group
  obtain ⟨label, rfl, failPc⟩ := jumpTarget_label target
  obtain ⟨x, passes, read, checked⟩ := unary_runs p.fetched (ne_stuck_of_next moves)
  exact LiftB0TypeTests.float_test_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
    p.within p.found (UScalar.eq_of_val_eq p.opcode) args p.linked (p.inRange (by rw [args]; simp)) source read
    p.fetched checked (p.next single) edgeArgsRead p.setting p.shape.codeFits (labelOf label) failPc

/-- **`is_function2`** (115). -/
theorem function_arity_opcode : OpcodeSites .arith 115 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, rfl, single, group⟩ := placed_type_test p family (by unfold TypeTestOpcode; omega)
  obtain ⟨fail, f, n, sf, sn, pc, args, fDec, nDec, target, rfl⟩ := lower_function_arity group
  obtain ⟨label, rfl, failPc⟩ := jumpTarget_label target
  obtain ⟨x, y, readF, readN, both⟩ := two_run p.fetched (ne_stuck_of_next moves)
  obtain ⟨passes, checked⟩ := check_of_moves p.fetched both (ne_stuck_of_next moves)
  exact LiftB0TypeTests.function_arity_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
    p.stopAt p.within p.found (UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)) args p.linked
    (p.inRange (by rw [args]; simp)) (p.inRange (by rw [args]; simp)) fDec nDec readF readN p.fetched checked
    (p.next single) edgeArgsRead p.setting p.shape.codeFits (labelOf label) failPc

/-- The arity of a decoded `is_tagged_tuple` fits in 32 bits. -/
theorem decoded_arity {core : ssa.SsaProgram} (real : RealLift core) {m : beam.BeamModule}
    (member : m ∈ real.beam.modules.val) {ins : beam.BeamInstr} (inCode : ins ∈ m.code.val)
    (op : ins.opcode.val = 159) (arity : U64) (found : ins.args.val[2]? = some (.Unsigned arity)) :
    arity.val ≤ U32.max := by
  obtain ⟨decoded, dv, checked⟩ := DecoderFacts.decoded_checked real member inCode
  have opcode : ins.opcode = 159#u16 := UScalar.eq_of_val_eq (by simpa using op)
  exact DecoderFacts.checked_fits (p := 2#usize) (q := beamc_core.beam.validate.NO_POSITION)
    (DecoderFacts.checked_narrowed checked) (by rw [opcode]; with_unfolding_all rfl) found

/-- **`is_tagged_tuple`** (159). -/
theorem tagged_tuple_opcode : OpcodeSites .arith 159 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, rfl, single, group⟩ := placed_type_test p family (by unfold TypeTestOpcode; omega)
  obtain ⟨fail, src, arity, tag, atom, sv, pc, args, srcDec, tagged, target, rfl⟩ := lower_tagged_tuple group
  obtain ⟨label, rfl, failPc⟩ := jumpTarget_label target
  obtain ⟨x, passes, read, checked⟩ := unary_runs p.fetched (ne_stuck_of_next moves)
  have small := decoded_arity real p.inModule p.inCode p.opcode arity (by rw [args]; rfl)
  rw [U32.max_eq] at small
  exact LiftB0TaggedTuple.is_tagged_tuple_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
    p.stopAt p.within p.found (UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)) args (by omega) p.linked
    (p.inRange (by rw [args]; simp)) srcDec read tagged p.fetched checked (p.next single) edgeArgsRead p.setting
    p.shape.codeFits (labelOf label) failPc

/-- **`is_native_record`** (187). -/
theorem native_record_opcode : OpcodeSites .arith 187 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, rfl, single, group⟩ := placed_type_test p family (by unfold TypeTestOpcode; omega)
  obtain ⟨fail, src, modArg, nameArg, modAtom, nameAtom, sv, pc, args, srcDec, modDec, nameDec, target, rfl⟩ :=
    lower_native_record group
  obtain ⟨label, rfl, failPc⟩ := jumpTarget_label target
  obtain ⟨x, passes, read, checked⟩ := unary_runs p.fetched (ne_stuck_of_next moves)
  exact LiftRecordFamily.native_record_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
    p.stopAt p.within p.found (UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)) args p.linked
    (p.inRange (by rw [args]; simp)) srcDec read (LiftRecordDecode.native_record_named p.linked modDec nameDec)
    p.fetched checked (p.next single) edgeArgsRead p.setting p.shape.codeFits (labelOf label) failPc

/-- **`is_record_accessible`** (190). -/
theorem record_accessible_opcode : OpcodeSites .arith 190 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨i, rfl, single, group⟩ := placed_type_test p family (by unfold TypeTestOpcode; omega)
  obtain ⟨fail, src, scope, scopeName, sv, pc, args, srcDec, named, target, same⟩ := lower_record_accessible group
  have fetched := p.fetched
  rw [same] at fetched
  obtain ⟨label, rfl, failPc⟩ := jumpTarget_label target
  obtain ⟨x, passes, read, checked⟩ := unary_runs fetched (ne_stuck_of_next moves)
  exact LiftRecordFamily.record_accessible_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows
    p.stopAt p.within p.found (UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)) args p.linked
    (p.inRange (by rw [args]; simp)) srcDec read
    (LiftRecordDecode.record_accessible_scope p.site.sameModule p.modAtom named)
    fetched checked (p.next single) edgeArgsRead p.setting p.shape.codeFits (labelOf label) failPc

/-! ## Type guards -/

/-- A type guard that continues reads its subject, on which it is defined. -/
theorem guard_runs {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s s' : State World}
    {events : Trace} {g : LiftGuard.SourceGuard} (fetched : source.fetch s.frame.point = some (.guard g))
    (moves : LiftGuard.sourceStep runtime source s = .next events s') :
    ∃ x, g.subject.read s.frame.regs = some x ∧ g.guard.defined x = true := by
  rw [LiftGuard.source_fetch_guard runtime source s fetched] at moves
  unfold LiftGuard.SourceGuard.step at moves
  split at moves
  · cases moves
  · rename_i x read
    split at moves
    · rename_i defined
      exact ⟨x, read, defined⟩
    · cases moves

/-- **The decoded type guards**: `is_atom` 48, `is_nil` 52, `is_nonempty_list` 56, `is_tuple` 57,
`test_arity` 58. -/
theorem type_guard_opcodes {op : Nat} (guards : op = 48 ∨ op = 52 ∨ op = 56 ∨ op = 57 ∨ op = 58) :
    OpcodeSites .arith op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨_, _, _, _, _, inside⟩ | ⟨g, rfl, decoded, single⟩ | ⟨_, _, decoded, _⟩
  · exfalso
    rw [opcode] at inside
    rcases guards with rfl | rfl | rfl | rfl | rfl <;> revert inside <;> decide
  · obtain ⟨guardOp, fail, subject, rest, args, arity, srcDec, target⟩ := guard_decoded decoded
    obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
    obtain ⟨pc, same, failPc⟩ : ∃ pc, some g.failure = some pc ∧ p.site.context.pc label.val = some pc := by
      rcases failCase with ⟨_, none⟩ | ⟨_, at_⟩
      · cases none
      · exact at_
    obtain rfl := Option.some.inj same
    obtain ⟨x, read, defined⟩ := guard_runs p.fetched moves
    exact LiftB0TypeTests.type_guard_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
      p.within (LiftGuard.decoded_type_guard_cast decoded) p.fetched p.found guardOp args arity p.linked
      (p.inRange (by rw [args]; simp)) srcDec read defined (p.next single) edgeArgsRead p.setting p.shape.codeFits
      (labelOf label) failPc
  · exfalso
    have := data_opcode decoded
    omega

/-! ## Comparisons -/

/-- An edge the lifter resolves targets a real label: `block_of_label` refuses label `0`. -/
theorem target_nonzero {st : FnLift} {input : LiftInput} {label : U32} {index : Usize} {r : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId} (run : FnLift.target st input label index = ok (.Ok (r, args))) :
    label ≠ 0#u32 := by
  unfold FnLift.target at run
  obtain ⟨b, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases b with
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ => exact block_of_label_nonzero blockRun

/-- **A lifted comparison has a real failure label.** Label `0` (no failure label) has no block, so the lifter
refuses the comparison. -/
theorem comparison_label_nonzero {s t : Frame} (site : FramePlacement core s t)
    {stop : Usize} (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    {ins : beam.BeamInstr} {kind : ssa.CmpOp} {label : U32} {a b : beam.BeamArg}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (opcode : ins.opcode.val = LiftCompare.comparisonOpcode kind)
    (args : ins.args.val = [.Label label, a, b]) : label ≠ 0#u32 := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rowsFit, _, _, valuesFit⟩ :=
    LiftB0Test.dispatch_bounds site site.lifted.rows stopAt within dispatch
  obtain ⟨_, _, failArg, lhsState, rhsState, _, _, cond, allocated, compare, emitted, label', _, _,
    failAt, readL, readR, fresh, _, emit, labelAt, branch, _⟩ :=
    LiftGuard.comparison_dispatch_parts found opcode dispatch
  obtain rfl := Result.ok_injective (failAt.symm.trans
    (LiftRecordFamilySites.arg_at (ins := ins) (k := 0#usize) (x := .Label label) (by simp [args])))
  obtain rfl := Result.ok_injective (labelAt.symm.trans (labelOf label))
  have first := LiftReadPrefix.read_mono readL site.active
  have lhsActive : lhsState.cur = some site.current := first.fields.2.2.1.trans site.active
  have second := LiftReadPrefix.read_mono readR lhsActive
  have rhsActive : rhsState.cur = some site.current := second.fields.2.2.1.trans lhsActive
  obtain ⟨lhsRow, lhsRowAt, _⟩ := first.row _ site.prefixAt
  obtain ⟨rhsRow, rhsRowAt, _⟩ := second.row _ lhsRowAt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, targeted, _⟩ :=
    LiftB0Test.compare_shape fresh emit branch valuesFit rowsFit rhsActive rhsRowAt
  exact target_nonzero targeted

/-- A comparison that is not stuck has an answer. -/
theorem comparison_runs {runtime : Runtime World} {source : LiftGuard.SourceProgram} {s : State World}
    {names : List String} {kind : ssa.CmpOp} {a b : FullBeam.Src} {fail : Option Nat} {x y : FullVal}
    (fetched : source.fetch s.frame.point =
      some (.reference (.exec (LiftCompare.comparisonPrim names kind) [a, b] [] fail)))
    (read : [a, b].mapM (FullBeam.Src.read s.frame.regs) = some [x, y])
    (moves : LiftGuard.sourceStep runtime source s ≠ .stuck) :
    ∃ passes, LiftCompare.comparisonResult names x y kind = some passes := by
  have defined := LiftRecordFamily.not_malformed_of_step_at fetched read moves
  cases h : LiftCompare.comparisonResult names x y kind with
  | some passes => exact ⟨passes, rfl⟩
  | none =>
    exfalso
    apply defined
    cases kind <;> simp only [LiftCompare.comparisonResult, reduceCtorEq] at h <;>
      simp [LiftCompare.comparisonPrim, Prim.eval, h]

/-- **The term comparisons**: `is_lt` 39, `is_ge` 40, `is_eq` 41, `is_ne` 42, `is_eq_exact` 43,
`is_ne_exact` 44. -/
theorem comparison_opcodes {op : Nat} (tests : 39 ≤ op ∧ op ≤ 44) : OpcodeSites .arith op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  have opcode := p.opcode
  rcases arith_lowered p.lowered family with ⟨f, l, rfl, low, restEq, _⟩ | ⟨_, _, decoded, _⟩ | ⟨_, _, decoded, _⟩
  · obtain ⟨kind, fail, a, b, sa, sb, fl, kindOp, args, aDec, bDec, target, single⟩ :=
      comparison_decoded (by rw [opcode]; exact tests) low
    obtain ⟨same, rfl⟩ := List.cons.inj single
    obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
    have nonzero := comparison_label_nonzero p.site p.stopAt p.within p.found kindOp args
    obtain ⟨pc, rfl, failPc⟩ : ∃ pc, fl = some pc ∧ p.site.context.pc label.val = some pc := by
      rcases failCase with ⟨zero, _⟩ | ⟨_, at_⟩
      · exact absurd zero nonzero
      · exact at_
    have fetched := p.fetched
    rw [same, p.linkNames] at fetched
    obtain ⟨x, y, readA, readB, both⟩ := two_run fetched (ne_stuck_of_next moves)
    obtain ⟨passes, decides⟩ := comparison_runs fetched both (ne_stuck_of_next moves)
    exact LiftB0Arms.comparison_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
      p.within p.found kindOp args p.linked (p.inRange (by rw [args]; simp)) (p.inRange (by rw [args]; simp))
      aDec bDec readA readB fetched decides (p.next restEq) edgeArgsRead p.setting p.shape.codeFits (labelOf label)
      failPc
  · exfalso
    have := guard_opcode decoded
    omega
  · exfalso
    have := data_opcode decoded
    omega

end BeamcProofs.Top.LiftTestOpcodes
