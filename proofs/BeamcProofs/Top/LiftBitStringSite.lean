import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitTests
import BeamcProofs.Top.LiftHop.BsMatchSites

/-! # `bs_match_string` (G4 `binary`, 132)

The source compares the next bits of the match context with bits of the module's string table
(`bsMatchBits`); the lifter copies the same bytes into `BsMatchString`, whose linked row is the raw-Boolean test
of the same bits. When they match, both sides advance the context alike; otherwise both keep the process and go
to the fail label. An operand that is no live context fails on both sides.
-/

namespace BeamcProofs.Top.LiftBitStringSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (bitstringOpcode oneValue)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftRecordFamilySites (failTarget_cases arg_at read_one)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private bitstringBody testBitString testStringBytes readBitOperand bitstring_dispatch_parts
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring
open private stringBytes from BeamcProofs.Frontend.DecodeInstructions
open private primitiveBlock continuation_none from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

set_option maxHeartbeats 2000000

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-! ## The bytes of the string table -/

/-- An in-range slice of a byte vector. -/
theorem byte_range {v : alloc.vec.Vec Std.U8} {a b : Std.Usize} {s : Slice Std.U8}
    (run : alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
      { start := a, «end» := b } = ok s) : s.val = (v.val.drop a.val).take (b.val - a.val) := by
  simp only [alloc.vec.Vec.index, Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index] at run
  have sliceVal : (alloc.vec.Vec.slice v).val = v.val := rfl
  split at run
  · rw [← Result.ok_injective run]
    simp [List.slice, sliceVal]
  · simp at run

/-- A 64-bit number within the length of a vector is unchanged as a `usize`. -/
theorem cast_within {α : Type} {w : U64} (v : alloc.vec.Vec α) (within : w.val ≤ v.val.length) :
    (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := v.property
  scalar_tac

/-- The bytes the lifter copies are the bytes the source reads, so both compare the same bits. -/
theorem string_bits {ctx : Frontend.Context} {m : beam.BeamModule} (sameModule : ctx.module = m)
    {bits off count : U64} {bytes : List UInt8} {chars : alloc.vec.Vec Std.U8}
    (source : stringBytes ctx off.val ((bits.val + 7) / 8) = some bytes)
    (counted : count.val = (bits.val + 7) / 8)
    (copied : chars.val = (m.strings.val.drop (UScalar.cast .Usize off : Std.Usize).val).take
      (UScalar.cast .Usize count : Std.Usize).val) :
    (⟨(BitSlice.ofBytes bytes).bits.take bits.val⟩ : BitSlice) = CoreToFullSsa.matchStringBits bits chars := by
  subst sameModule
  unfold stringBytes at source
  split at source
  · rename_i bound
    have bound' : off.val + (bits.val + 7) / 8 ≤ ctx.module.strings.val.length := by
      simpa using bound
    rw [cast_within ctx.module.strings (by omega), cast_within ctx.module.strings (by omega), counted] at copied
    unfold CoreToFullSsa.matchStringBits
    rw [copied, ← Option.some.inj source]
  · cases source

/-! ## The lifter's row -/

/-- The parts of `bs_match_string`: the context read, the copied bytes and the test. -/
theorem match_string_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : bitstringBody .matchString st input operands index = ok (.Ok (), after)) :
    ∃ (container bitsArg offArg failure : beam.BeamArg) (v : ssa.ValId) (ready : FnLift) (bits off count : U64)
      (chars : alloc.vec.Vec Std.U8) (label : U32),
      Slice.index_usize operands 1#usize = ok container ∧
      Slice.index_usize operands 2#usize = ok bitsArg ∧
      Slice.index_usize operands 3#usize = ok offArg ∧
      Slice.index_usize operands 0#usize = ok failure ∧
      FnLift.read st input container index = ok (.Ok v, ready) ∧
      BeamcCore.Lift.ssa.lift.uval bitsArg = ok bits ∧
      BeamcCore.Lift.ssa.lift.uval offArg = ok off ∧
      count.val = (bits.val + 7) / 8 ∧
      chars.val = (input.m.strings.val.drop (UScalar.cast .Usize off : Std.Usize).val).take
        (UScalar.cast .Usize count : Std.Usize).val ∧
      BeamcCore.Lift.ssa.lift.label_of failure = ok label ∧
      FnLift.test ready input (.BsMatchString bits chars) (oneValue v) label index = ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold testBitString at run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  obtain ⟨bitsArg, bAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bits, bitsVal, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨offArg, oAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨off, offVal, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨count, counted, run⟩ := (bind_eq_ok _ _ _).mp run
  have countVal : count.val = (bits.val + 7) / 8 := by
    change UScalar.div_ceil bits 8#u64 = ok count at counted
    have eight : (8#u64 : U64).val = 8 := by simp
    have spec := UScalar.div_ceil.spec bits 8#u64 (by simp)
    rw [counted] at spec
    simp only [WP.spec_ok, Nat.ceilDiv_eq_add_pred_div, eight] at spec
    omega
  simp only [testStringBytes] at run
  split at run
  · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective impossible)).1
  obtain ⟨available, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective impossible)).1
  obtain ⟨stop, limit, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨part, sliced, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨chars, copied, run⟩ := (bind_eq_ok _ _ _).mp run
  have charsVal : chars.val = part.val := by
    have spec := alloc.slice.Slice.to_vec_spec Aeneas.Std.core.clone.CloneU8 part (fun _ _ => rfl)
    rw [copied] at spec
    have same : part = chars.slice := by simpa only [WP.spec_ok] using spec
    rw [same]
    rfl
  have stopVal := LiftLiteral.usize_add_val limit
  rw [byte_range sliced, stopVal, Nat.add_sub_cancel_left] at charsVal
  unfold LiftLiteral.finishGuard at run
  obtain ⟨failure, fAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨label, labelAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨⟩, last, tested, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  exact ⟨container, bitsArg, offArg, failure, v, ready, bits, off, count, chars, label, cAt, bAt, oAt, fAt, readRun,
    bitsVal, offVal, countVal, charsVal, labelAt, tested⟩

/-- The `effect_of` of `bs_match_string` lists its failure label. -/
theorem match_string_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 132#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (failArg : ins.args.val[0]? = some a)
    (labelOf : BeamcCore.Lift.ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  refine LiftB0Arms.pushed_label a0At targetRun push ?_ failArg labelOf
  unfold FnLift.effect_of_loop45 at loopRun
  exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0Arms.use_step_edges (by
    dsimp only at h; unfold FnLift.effect_of_loop45.body at h; exact h)) loopRun

/-- The linked row of `BsMatchString`: the raw-Boolean test of the copied bits (`testPrim`). -/
theorem match_string_body {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {cond context : ssa.ValId} {bits : U64} {chars : alloc.vec.Vec Std.U8}
    {instruction : ssa.SsaInstr} {body : LiftSsaExt.Block}
    (made : ssa.lift.result_primitive cond (.BsMatchString bits chars) (oneValue context) none = ok instruction)
    (condType : f.val_types.val[cond.val]? = some .Bool)
    (lowered : program.lowerInstr (.ofProgram core) f base entry instruction
      (CoreToFullSsa.programLink (funIndex := funIndex) core) = some body) :
    LiftSsaExt.PrimitiveBlock (.test (.bsMatchBits (CoreToFullSsa.matchStringBits bits chars)) false)
      [CoreToFullSsa.operand entry context] [CoreToFullSsa.slot entry cond] none body := by
  obtain ⟨dsts, rfl, outputs⟩ := LiftControl.result_primitive_spec made
  cases program with
  | reference old =>
    simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    simp only [LiftSsaExt.Program.lowerInstr] at lowered
    simp [LiftSsaExt.instr, LiftSsaExt.callEdge, primitiveBlock, CoreToFullSsa.instr, CoreToFullSsa.prim,
      LiftSsaExt.testPrim, CoreToFullSsa.testPrim, LiftSsaExt.boolRep, outputs, condType, continuation_none,
      oneValue_val] at lowered
    subst lowered
    exact .extended _ _ _ _

/-! ## The two steps -/

/-- The source step of a test that may update the process: it advances on the returned process when the test
holds and jumps to the fail label, keeping the process, when it does not. -/
theorem match_source_step {World : Type} (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s : State World) {op : Prim} {src : FullBeam.Src} {failure : Nat} {v : FullVal} {b : Bool} {exc : Exception}
    {sourceProcess : Process World}
    (fetched : source.fetch s.frame.point = some (.reference (.exec op [src] [] (some failure))))
    (read : src.read s.frame.regs = some v)
    (eval : op.eval runtime s.currentModule s.process [v] =
      if b then .values [] sourceProcess else .failed exc s.process) :
    LiftGuard.sourceStep runtime source s =
      if b then .next [] { s.advance with process := sourceProcess } else jump runtime s failure := by
  have nilPrepend : ∀ x : TracedStep (State World), x.prepend [] = x := fun x => by cases x <;> rfl
  rw [LiftGuard.source_fetch_reference runtime source s fetched]
  cases b <;>
    simp [FullBeam.exec, read, eval, RegFile.writeMany, nilPrepend, State.withRegs, State.advance, State.atPc]

/-- **`bsMatchBits` against its raw-Boolean test**, on processes with the same heap, whatever the target's caller
and `reds`: either both take the bits and leave the same heap, or the source fails and the test answers `false`. -/
theorem match_bits_test {World : Type} (runtime : Runtime World) (caller : Nat) {sp tp : Process World}
    (heaps : sp.heap = tp.heap) (expected : BitSlice) (v : FullVal) :
    (∃ heap : FullHeap,
      Prim.eval runtime caller sp (.bsMatchBits expected) [v] = .values [] { sp with heap := heap } ∧
      ∀ (caller' reds : Nat), (LiftSsaExt.Primitive.test (.bsMatchBits expected) false).eval runtime caller'
        { tp with reds := reds } [v] = .values [.bool true] { tp with reds := reds, heap := heap } []) ∨
    (Prim.eval runtime caller sp (.bsMatchBits expected) [v] = .failed LiftBsMatch.badargError sp ∧
      ∀ (caller' reds : Nat), (LiftSsaExt.Primitive.test (.bsMatchBits expected) false).eval runtime caller'
        { tp with reds := reds } [v] = .values [.bool false] { tp with reds := reds } []) := by
  rcases LiftBsMatch.bsMatchBits_pair runtime caller caller heaps expected v with ⟨a, rest, run, _⟩ | ⟨run, _⟩
  · refine .inl ⟨sp.heap.set! a rest, run, fun caller' reds => ?_⟩
    rcases LiftBsMatch.bsMatchBits_pair runtime caller caller' (tp := { tp with reds := reds }) heaps expected v with
      ⟨a', rest', run', target⟩ | ⟨run', _⟩
    · rw [run] at run'
      have same : sp.heap.set! a rest = sp.heap.set! a' rest' := by
        simp only [PrimOutcome.values.injEq, Process.mk.injEq, eq_self, true_and, and_true] at run'
        exact run'
      have answer : (LiftSsaExt.Primitive.test (.bsMatchBits expected) false).eval runtime caller'
          { tp with reds := reds } [v] =
          .values [.bool true] { tp with reds := reds, heap := tp.heap.set! a' rest' } [] := by
        simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, target]
      rw [answer, same, heaps]
    · rw [run] at run'
      cases run'
  · refine .inr ⟨run, fun caller' reds => ?_⟩
    rcases LiftBsMatch.bsMatchBits_pair runtime caller caller' (tp := { tp with reds := reds }) heaps expected v with
      ⟨a', rest', run', _⟩ | ⟨_, target⟩
    · rw [run] at run'
      cases run'
    · simp [LiftSsaExt.Primitive.eval, FullSsa.ExtPrim.eval, target]

/-! ## The opcode -/

/-- **`bs_match_string`** (132). -/
theorem match_string_opcode : OpcodeSites .binary 132 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, ms, width, offset, bytes, sv, fl, args, source, src, target, single⟩ :=
    lower_match_string p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  have opcode : p.ins.opcode = 132#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .matchString) p.found
    (opcode.trans (by simp [bitstringOpcode])) dispatch
  obtain ⟨container, bitsArg, offArg, failure, v, ready, bits, off, count, chars, label', cAt, bAt, oAt, fAt,
    readRun, bitsRun, offRun, counted, copied, labelAt, tested⟩ := match_string_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 2#usize) (x := .Unsigned width) (by simp [args])).symm.trans bAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 3#usize) (x := .Unsigned offset) (by simp [args])).symm.trans oAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])).symm.trans fAt)
  have labelOf : BeamcCore.Lift.ssa.lift.label_of (.Label label) = ok label := by
    simp [BeamcCore.Lift.ssa.lift.label_of]
  obtain rfl := Result.ok_injective (labelOf.symm.trans labelAt)
  obtain rfl : width = bits := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at bitsRun
    exact Result.ok_injective bitsRun
  obtain rfl : offset = off := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at offRun
    exact Result.ok_injective offRun
  have nonzero := test_fail_nonzero tested
  obtain ⟨pc, rfl, failPc⟩ : ∃ pc, fl = some pc ∧ p.site.context.pc label.val = some pc := by
    rcases failCase with ⟨zero, _⟩ | ⟨_, at_⟩
    · exact absurd zero nonzero
    · exact at_
  obtain ⟨x, read⟩ := read_one p.fetched (ne_stuck_of_next moves)
  have fetched := p.fetched
  rw [string_bits (placement_module_pieces p.setting p.site).1 source counted copied] at fetched
  have close : ∀ (passes : Bool) (sp : Process World) (tp : Nat → Process World),
      Prim.eval runtime s.currentModule s.process (.bsMatchBits (CoreToFullSsa.matchStringBits width chars)) [x] =
        (if passes then .values [] sp else .failed LiftBsMatch.badargError s.process) →
      (∀ caller reds, (LiftSsaExt.Primitive.test (.bsMatchBits (CoreToFullSsa.matchStringBits width chars))
        false).eval runtime caller { t.process with reds := reds } [x] = .values [.bool passes] (tp reds) []) →
      (∀ reds, ({ s.process with reds := 0 } : Process World) = { t.process with reds := 0 } →
        ({ (if passes then sp else s.process) with reds := 0 } : Process World) = { tp reds with reds := 0 }) →
      ∃ span, ContinuingSite runtime folded lifted core s t span := by
    intro passes sp tp sourceEval targetEval processes
    exact LiftB0TypeTests.read_test_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.stopAt
      p.within p.found (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero readRun tested
      (fun st e0 ran => match_string_edges p.found opcode ran (by simp [args]) labelOf) p.linked
      (p.inRange (by rw [args]; simp)) src read (sourceProcess := sp) (targetProcess := tp)
      (fun _ _ made condType _ lowered => match_string_body made condType lowered) targetEval
      (match_source_step runtime folded s fetched read sourceEval) processes (p.next restEq) edgeArgsRead p.setting
      p.shape.codeFits failPc
  rcases match_bits_test runtime s.currentModule (LiftBitReadPrims.heap_of_same p.agree.process)
      (CoreToFullSsa.matchStringBits width chars) x with ⟨heap, sourceEval, targetEval⟩ | ⟨sourceEval, targetEval⟩
  · exact close true { s.process with heap := heap } (fun reds => { t.process with reds := reds, heap := heap })
      (by rw [sourceEval]; rfl) targetEval
      (fun _ same => by
        have moved := congrArg (fun q : Process World => { q with heap := heap }) same
        exact moved)
  · exact close false s.process (fun reds => { t.process with reds := reds })
      (by rw [sourceEval]; rfl) targetEval (fun _ same => same)

end BeamcProofs.Top.LiftBitStringSite
