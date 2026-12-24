import BeamcProofs.Top.LiftDataOpcodes
import BeamcProofs.Top.LiftErlangAtom
import BeamcProofs.Top.LiftB0BifCaught
import BeamcProofs.Top.LiftRecordFamily
import BeamcProofs.Top.LiftF0Import
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit

/-! # `erlang:'+'/2`, `'-'/2`, `'*'/2` without a failure edge (G4 `arith`, opcodes 11 and 125)

`arithmetic_outcome`: a placed `bif2` / `gc_bif2` of these three with failure label 0, in a frame with no
handler, continues at a continuing site or raises on both sides. `row_outcome` is the site of one fallible
row without an edge after any operand reads. A nonzero label, and label 0 under a handler, are not covered:
there the lifter emits the call of the BIF, not the arithmetic row (`LiftArithmeticEdge`).

* `arithmetic_decoded`, `bif2_decoded`: what the front end read.
* `operands_split`, `mfa_import`, `select_arithmetic`: what the lifter read, the same import by the same name
  (`LiftErlangAtom.placed_tables`).
-/

namespace BeamcProofs.Top.LiftArithmeticSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.LiftControl (arithmeticName arithmeticPrim arithmeticInstr arithmeticResult)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register RegistersAgree RegistersSized)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftDataSites
open BeamcProofs.Top.LiftDataOpcodes (placed_reference placed_dispatch)
open BeamcProofs.Top.LiftExecOutcome (ExecOutcome)
open BeamcProofs.Top.LiftFloatSites (reprocess)
open BeamcProofs.Top.LiftReadPrefix (Mono)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private lowerSingle arithmetic from BeamcProofs.Frontend.DecodeInstructions
open private named_bif_operands select_bif_arithmetic emit_bif_result from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private str_test from BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

set_option maxHeartbeats 2000000

/-! ## The front end -/

private theorem arithmetic_some {modName funName : String} {op : Prim}
    (found : arithmetic modName funName = some op) :
    modName = "erlang" ∧ ∃ kind, funName = arithmeticName kind ∧ op = arithmeticPrim kind := by
  unfold arithmetic at found
  split at found
  · cases found
  · rename_i same
    refine ⟨by simpa using same, ?_⟩
    split at found
    · exact ⟨.Add, rfl, (Option.some.inj found).symm⟩
    · exact ⟨.Sub, rfl, (Option.some.inj found).symm⟩
    · exact ⟨.Mul, rfl, (Option.some.inj found).symm⟩
    · cases found

/-- A two-argument BIF of the family `arith` is `erlang`'s `+`, `-` or `*`. -/
theorem arithmetic_decoded {ctx : Frontend.Context} {f : Option Nat} {index : U64} {a b c : beam.BeamArg}
    {i : FullBeam.Instr} (low : Frontend.lowerBif ctx f index [a, b] c = some i)
    (family : instrFamily (.reference i) = .arith) :
    ∃ kind m n sa sb d, ctx.import index.val = some (m, n, 2) ∧ ctx.link.names[m]? = some "erlang" ∧
      ctx.link.names[n]? = some (arithmeticName kind) ∧ ctx.src a = some sa ∧ ctx.src b = some sb ∧
      Frontend.register c = some d ∧ i = .exec (arithmeticPrim kind) [sa, sb] [d] f := by
  unfold Frontend.lowerBif at low
  obtain ⟨⟨m, n, arity⟩, imp, low⟩ := Option.bind_eq_some_iff.mp low
  dsimp only at low
  by_cases len : [a, b].length ≠ arity
  · rw [if_pos len] at low; cases low
  rw [if_neg len] at low
  obtain rfl : arity = 2 := (not_not.mp len).symm
  obtain ⟨modName, hm, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨funName, hn, low⟩ := Option.bind_eq_some_iff.mp low
  simp only [↓reduceIte] at low
  obtain ⟨srcs, hs, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨d, hd, low⟩ := Option.bind_eq_some_iff.mp low
  obtain rfl := Option.some.inj low
  obtain ⟨sa, sb, ha, hb, rfl⟩ : ∃ sa sb, ctx.src a = some sa ∧ ctx.src b = some sb ∧ srcs = [sa, sb] := by
    cases ha : ctx.src a with
    | none => simp [ha] at hs
    | some sa =>
      cases hb : ctx.src b with
      | none => simp [ha, hb] at hs
      | some sb =>
        simp [ha, hb] at hs
        exact ⟨sa, sb, rfl, rfl, hs.symm⟩
  cases found : arithmetic modName funName with
  | none =>
    rw [found] at family
    exact Family.noConfusion (show Family.bif = .arith from family)
  | some op =>
    obtain ⟨rfl, kind, rfl, rfl⟩ := arithmetic_some found
    exact ⟨kind, m, n, sa, sb, d, imp, hm, hn, ha, hb, hd, rfl⟩

/-- The arguments of `bif2` (11) and `gc_bif2` (125). -/
def bifArgs (gc : Bool) (fail live imported a b c : beam.BeamArg) : List beam.BeamArg :=
  if gc then [fail, live, imported, a, b, c] else [fail, imported, a, b, c]

/-- `bif2` (11) and `gc_bif2` (125). -/
theorem bif2_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (gc : Bool) (at_ : lowerSingle ctx pc (if gc then 125 else 11) args = some i) :
    ∃ fail live index a b c f, args = bifArgs gc fail live (.Unsigned index) a b c ∧
      ctx.failTarget fail = some f ∧ Frontend.lowerBif ctx f index [a, b] c = some i := by
  cases gc with
  | false =>
    match args, at_ with
    | [fail, u, a, b, c], at_ =>
      cases u with
      | Unsigned index =>
        obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
          Frontend.lowerBif ctx f index [a, b] c) = some i from at_)
        exact ⟨fail, .Nil, index, a, b, c, f, rfl, hf, at_⟩
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, u], at_ => cases u <;> cases at_
    | [_, u, _], at_ => cases u <;> cases at_
    | [_, u, _, _], at_ => cases u <;> cases at_
    | _ :: u :: _ :: _ :: _ :: _ :: _, at_ => cases u <;> cases at_
  | true =>
    match args, at_ with
    | [fail, l, u, a, b, c], at_ =>
      cases l with
      | Unsigned live =>
        cases u with
        | Unsigned index =>
          obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
            Frontend.lowerBif ctx f index [a, b] c) = some i from at_)
          exact ⟨fail, .Unsigned live, index, a, b, c, f, rfl, hf, at_⟩
        | _ => cases at_
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, l], at_ => cases l <;> cases at_
    | [_, l, u], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _, _], at_ => cases l <;> cases u <;> cases at_
    | _ :: l :: u :: _ :: _ :: _ :: _ :: _, at_ => cases l <;> cases u <;> cases at_

/-! ## The lifter -/

private theorem at_index {args : Slice beam.BeamArg} {i : Usize} {x y : beam.BeamArg}
    (run : Slice.index_usize args i = ok x) (found : args.val[i.val]? = some y) : x = y := by
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ run
  rw [List.getElem?_eq_getElem inside] at found
  exact Option.some.inj found

private theorem sub_is {a b c r : Usize} (le : b.val ≤ a.val) (value : a.val - b.val = c.val)
    (run : a - b = ok r) : r = c := by
  obtain ⟨z, sub, is⟩ := BeamcProofs.usub_ok a b le
  rw [sub] at run
  exact (Result.ok_injective run).symm.trans (UScalar.eq_of_val_eq (is.trans value))

private theorem add_is {a b c r : Usize} (value : a.val + b.val = c.val) (run : a + b = ok r) : r = c := by
  obtain ⟨z, sum, is⟩ := BeamcProofs.uadd_ok a b (by rw [value]; scalar_tac)
  rw [sum] at run
  exact (Result.ok_injective run).symm.trans (UScalar.eq_of_val_eq (is.trans value))

private theorem range_is {args out : Slice beam.BeamArg} {start stop : Usize}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg) args
      { start, «end» := stop } = ok out) : out.val = args.val.slice start.val stop.val := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index _ _ = ok out at run
  have bounds := run
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at bounds
  split at bounds
  · rename_i inside
    have spec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ inside.1 inside.2
    rw [run] at spec
    exact ((WP.spec_ok out).mp spec).1
  · simp at bounds

/-- The lifter's split of the arguments. -/
theorem operands_split {args operands : Slice beam.BeamArg} {failure bifArg dst : beam.BeamArg} (gc : Bool)
    {fail live imported a b c : beam.BeamArg} (shape : args.val = bifArgs gc fail live imported a b c)
    (run : named_bif_operands gc args = ok (failure, bifArg, operands, dst)) :
    failure = fail ∧ bifArg = imported ∧ operands.val = [a, b] ∧ dst = c := by
  unfold named_bif_operands at run
  obtain ⟨n, count, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨failure', at0, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bifArg', at1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨stop, sum, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨operands', range, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minus, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dst', atLast, run⟩ := (bind_eq_ok _ _ _).mp run
  have same := Result.ok_injective run
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  cases gc with
  | false =>
    simp only [bifArgs, Bool.false_eq_true, ↓reduceIte] at shape count at1 sum range
    have width : args.val.length = 5 := by rw [shape]; rfl
    have len : (Slice.len args).val = 5 := by simp [width]
    obtain rfl := sub_is (c := 2#usize) (by rw [len]; decide) (by rw [len]; rfl) count
    obtain rfl := add_is (c := 4#usize) rfl sum
    obtain rfl := sub_is (c := 4#usize) (by rw [len]; decide) (by rw [len]; rfl) minus
    refine ⟨at_index at0 (by rw [shape]; rfl), at_index at1 (by rw [shape]; rfl), ?_,
      at_index atLast (by rw [shape]; rfl)⟩
    rw [range_is range, shape]
    rfl
  | true =>
    simp only [bifArgs, ↓reduceIte] at shape count at1 sum range
    have width : args.val.length = 6 := by rw [shape]; rfl
    have len : (Slice.len args).val = 6 := by simp [width]
    obtain rfl := sub_is (c := 2#usize) (by rw [len]; decide) (by rw [len]; rfl) count
    obtain rfl := add_is (c := 5#usize) rfl sum
    obtain rfl := sub_is (c := 5#usize) (by rw [len]; decide) (by rw [len]; rfl) minus
    refine ⟨at_index at0 (by rw [shape]; rfl), at_index at1 (by rw [shape]; rfl), ?_,
      at_index atLast (by rw [shape]; rfl)⟩
    rw [range_is range, shape]
    rfl

private theorem bytes_plus : (toStr "+").val = beamc_core.utf8Bytes "+" := by
  first | rfl | decide +kernel
private theorem bytes_minus : (toStr "-").val = beamc_core.utf8Bytes "-" := by
  first | rfl | decide +kernel
private theorem bytes_star : (toStr "*").val = beamc_core.utf8Bytes "*" := by
  first | rfl | decide +kernel

/-- **The lifter's choice by name.** Without an edge, two arguments and the name `+`, `-` or `*` of the module
whose id is entry 0 of `extra` select the arithmetic row. -/
theorem select_arithmetic {state ready : FnLift} {input : LiftInput} {m f : U32} {args : alloc.vec.Vec ssa.ValId}
    {chosen : Option ssa.lift.ArithmeticOp} {kind : ssa.lift.ArithmeticOp} (two : args.val.length = 2)
    (erlang : input.extra.val[0]? = some m) (named : input.atoms.val[f.val]? = some (arithmeticName kind))
    (run : select_bif_arithmetic state input m f args none = ok (ready, chosen)) : chosen = some kind := by
  unfold select_bif_arithmetic at run
  have noEdge : core.option.Option.is_none (none : Option ssa.BlockId) = true := rfl
  have len : alloc.vec.Vec.len args = 2#usize := UScalar.eq_of_val_eq (by simp [two])
  have first : Array.index_usize input.extra BeamcCore.Lift.ssa.program.XA_ERLANG = ok m := by
    unfold BeamcCore.Lift.ssa.program.XA_ERLANG Array.index_usize
    rw [Std.Array.getElem?_Usize_eq, show (0#usize : Usize).val = 0 from rfl, erlang]
  simp only [noEdge, len, first, ↓reduceIte, bind_ok, lift] at run
  obtain ⟨atom, atomAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atomAt
  obtain ⟨text, deref, run⟩ := (bind_eq_ok _ _ _).mp run
  have nameIs : input.atoms.val[(UScalar.cast .Usize f).val] = arithmeticName kind := by
    have e : input.atoms.val[(UScalar.cast .Usize f).val]? = some (arithmeticName kind) := by
      rw [BeamcProofs.Ssa.cast_usize]; exact named
    rw [List.getElem?_eq_getElem inside] at e
    exact Option.some.inj e
  rw [nameIs] at deref
  have textVal : text.val = beamc_core.utf8Bytes (arithmeticName kind) := by
    unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at deref
    split at deref
    · obtain rfl := (Result.ok_injective deref).symm
      rw [Slice.from_val]
    · simp at deref
  rw [str_test textVal bytes_plus, bind_ok, str_test textVal bytes_minus, str_test textVal bytes_star] at run
  cases kind with
  | Add =>
    rw [show decide (arithmeticName .Add = "+") = true from rfl] at run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm
  | Sub =>
    rw [show decide (arithmeticName .Sub = "+") = false from rfl,
      show decide (arithmeticName .Sub = "-") = true from rfl] at run
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm
  | Mul =>
    rw [show decide (arithmeticName .Mul = "+") = false from rfl,
      show decide (arithmeticName .Mul = "-") = false from rfl,
      show decide (arithmeticName .Mul = "*") = true from rfl] at run
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- **An import read by the lifter is the front end's**: the two atoms `bif_mfa` returns are the ids the front end
resolves the entry to. -/
theorem mfa_import {s t : Frame} (setting : Setting runtime core real lifted folded)
    (site : FramePlacement core s t) {state : FnLift} {index : U64} {at' : Usize} {mg fg : U32} {m n k : Nat}
    (run : FnLift.bif_mfa state site.lifted.input (.Unsigned index) at' = ok (.Ok (mg, fg)))
    (imported : site.context.import index.val = some (m, n, k)) : mg.val = m ∧ fg.val = n := by
  simp only [Frontend.Context.import, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at imported
  obtain ⟨e, eAt, _, modIs, _, funIs, rfl, rfl, _⟩ := imported
  rw [site.sameModule] at eAt
  have castEq := LiftF0Import.cast_index (List.getElem?_eq_some_iff.mp eAt).1
  unfold FnLift.bif_mfa at run
  simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at run
  obtain ⟨im, imAt, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
  · obtain ⟨g, modAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨h, funAt, run⟩ := (bind_eq_ok _ _ _).mp run
    have same := Result.ok_injective run
    simp only [Aeneas.Std.core.result.Result.Ok.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨inside, imIs⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ imAt
    have found := List.getElem?_eq_getElem inside
    rw [← imIs, castEq, eAt] at found
    obtain rfl := Option.some.inj found
    have mapped {local' : U32} {id : U32}
        (at_ : alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice U32)
        site.lifted.input.mc.atom_map (UScalar.cast .Usize local') = ok id) :
        site.lifted.input.mc.atom_map.val[local'.val]? = some id := by
      obtain ⟨inside, idIs⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ at_
      have found := List.getElem?_eq_getElem inside
      rwa [← idIs, BeamcProofs.Ssa.cast_usize] at found
    have modLinked := LiftAtomSite.placement_atoms setting site (mapped modAt)
    have funLinked := LiftAtomSite.placement_atoms setting site (mapped funAt)
    exact ⟨Option.some.inj (modLinked.symm.trans modIs), Option.some.inj (funLinked.symm.trans funIs)⟩

/-! ## One fallible row without an edge -/

/-- The reads of a slice of operands (`LiftDataSites.operand_list` for a slice). -/
theorem operand_slice (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    {items : Slice beam.BeamArg} {srcs : List FullBeam.Src} {xs : List FullVal}
    {vs : alloc.vec.Vec ssa.ValId} {readState : FnLift}
    (read : FnLift.read_list p.site.state p.site.lifted.input items p.site.bytecode = ok (.Ok vs, readState))
    (inRange : ∀ a ∈ items.val, LiftReadPrefix.ArgInRange p.site.state a)
    (decoded : items.val.mapM p.site.context.src = some srcs)
    (values : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs) :
    OperandReads runtime lifted p.site readState vs.val xs True := by
  intro readRow rowAt later types lits
  obtain ⟨ready, run, done, got, _⟩ := LiftReadPrefix.read_prefix_list (runtime := runtime) p.site p.setting.links
    (uniqueIds core real) p.site.lifted.rows read decoded values inRange p.linked lits rowAt later types
  exact ⟨ready, run, done, got, trivial⟩

/-- **One fallible row without an edge** after the reads, bound to one destination, in a frame with no handler: the
source instruction and the row run the same primitive, so both continue or both raise into the callers. -/
theorem row_outcome (p : PlacedAt runtime core real lifted folded entry s t op instruction) (single : p.rest = [])
    {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok 0#usize, after))
    {readState allocated emitted : FnLift} (mono : Mono p.site.current p.site.state readState)
    {id : ssa.ValId} (fresh : FnLift.new_val readState .Term = ok (id, allocated))
    {row : ssa.SsaInstr} (emit : FnLift.emit allocated row = ok emitted) (noEdge : ssa.verify.instr_edge row = ok none)
    {b : beam.BeamArg} {d : Nat}
    (write : FnLift.write emitted p.site.lifted.input b id p.site.bytecode = ok (.Ok (), after))
    (decoded : Frontend.register b = some d) (member : b ∈ p.ins.args.val)
    {sop : Prim} {srcs : List FullBeam.Src} {values : List FullVal} {ids : List ssa.ValId}
    (same : instruction = .reference (.exec sop srcs [d] none))
    (lowers : ∀ body, p.site.fn.val_types.val[id.val]? = some .Term →
      lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val row
        (CoreToFullSsa.programLink core real.funTable) = some body →
      LiftSsaExt.PrimitiveBlock (.reference sop) (ids.map (CoreToFullSsa.operand p.site.entry.params.val))
        [CoreToFullSsa.slot p.site.entry.params.val id] none body)
    (readSource : srcs.mapM (FullBeam.Src.read s.frame.regs) = some values)
    {extra : Prop} (reads : OperandReads runtime lifted p.site readState ids values extra)
    (reproc : ∀ u v : Process World, sop.eval runtime s.currentModule v values =
      reprocess v (sop.eval runtime s.currentModule u values))
    (outcomes : (∀ results proc trace,
        sop.eval runtime s.currentModule s.process values = .values results proc trace →
        ∃ v, results = [v] ∧ trace = []) ∧
      (∀ exc proc trace, sop.eval runtime s.currentModule s.process values = .failed exc proc trace → trace = []))
    (clear : s.frame.handlers = []) (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ := destination p decoded member
  have kept := dispatch_kept p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
  obtain ⟨regsR, layR, curR, -, stackR, -⟩ := mono.fields
  obtain ⟨rowF, rowAtF, grownF⟩ := mono.row _ p.site.prefixAt
  -- the value, the row and the write
  have allocShape := LiftRegisters.value_allocation_shape fresh
  have allocTypes := LiftB0Tuple.new_val_types fresh
  obtain ⟨emitShape, emitRow⟩ := LiftLiteral.emit_fields emit
  have allocCur : allocated.cur = some p.site.current := by rw [allocShape]; exact curR.trans p.site.active
  rw [allocCur] at emitRow
  obtain ⟨rowA, instrsN, rowAAt, emittedBlocks, instrsVal⟩ := emitRow
  obtain rfl : rowA = rowF := by
    have blocksEq : allocated.blocks = readState.blocks := by rw [allocShape]
    rw [blocksEq, rowAtF] at rowAAt
    exact (Option.some.inj rowAAt).symm
  have emittedLay : emitted.lay = readState.lay := by rw [emitShape, allocShape]
  have emittedRegs : emitted.regs = readState.regs := by rw [emitShape, allocShape]
  have readSized : RegistersSized readState := sized_of_same p.site.registerWidth layR regsR
  obtain ⟨afterShape, written, _⟩ := write_named names (inRange_of_lay (emittedLay.trans layR) dstRange)
    (sized_of_same readSized emittedLay emittedRegs) write
  have afterTypes : after.val_types.val = readState.val_types.val ++ [.Term] := by
    rw [afterShape, emitShape]; exact allocTypes
  have types : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have idIs := (LiftReadPrefix.new_val_shape fresh (p.site.lifted.values_fit (types.trans kept.1))).2.2
  have typed : p.site.fn.val_types.val[id.val]? = some .Term := by
    obtain ⟨rest, complete⟩ := kept.1
    rw [← complete, afterTypes, idIs]
    simp
  have lits : after.new_lits = readState.new_lits := by rw [afterShape, emitShape, allocShape]
  -- the row the dispatch leaves, in the retained function
  let nextRow : ssa.SsaBlock := { rowA with instrs := instrsN }
  have nextAt : after.blocks.val[p.site.current.val]? = some nextRow := by
    have inside : p.site.current.val < allocated.blocks.val.length := (List.getElem?_eq_some_iff.mp rowAAt).1
    rw [afterShape]
    change emitted.blocks.val[p.site.current.val]? = _
    rw [emittedBlocks, List.getElem?_set_self inside]
  have afterActive : after.cur = some p.site.current := by
    rw [afterShape]; change emitted.cur = _; rw [emitShape]; exact allocCur
  obtain ⟨next, nextIdx, emission⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  obtain ⟨final, atFinal, _, finalBody⟩ := (p.site.lifted.emitsIn_retained emission).1 _ _ nextAt
  obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
  have laterF : rowA.instrs.val <+: p.site.original.instrs.val :=
    (show rowA.instrs.val <+: nextRow.instrs.val by
      change rowA.instrs.val <+: instrsN.val
      rw [instrsVal]; exact List.prefix_append _ _).trans finalBody
  have grown := grownF.length_le
  have inOriginal : p.site.original.instrs.val[p.site.prefixRow.instrs.val.length +
      (rowA.instrs.val.length - p.site.prefixRow.instrs.val.length)]? = some row := by
    obtain ⟨suffix, complete⟩ := finalBody
    rw [Nat.add_sub_cancel' grown, ← complete]
    change (instrsN.val ++ suffix)[rowA.instrs.val.length]? = _
    rw [instrsVal]
    simp
  obtain ⟨ready, setup, done, targetRead, _⟩ := reads rowA rowAtF laterF (types.trans kept.1)
    (by rw [← lits]; exact kept.2)
  have located := LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked
  obtain ⟨body, lowered, atCode⟩ :=
    p.site.fetch_data_instruction p.setting.links located p.site.lifted.rows inOriginal noEdge
  have shape := lowers body typed lowered
  have targetAt : lifted.fetch ready.frame.point = some body := by rw [done.point]; exact atCode
  -- the two primitives
  have fetched := p.fetched.trans (congrArg some same)
  have safe := LiftRecordFamily.not_malformed_of_step_at fetched readSource notStuck
  have sameModule : s.currentModule = ready.currentModule := by
    show s.frame.point.modAtom = ready.frame.point.modAtom
    rw [done.point, p.site.sourceMod, p.site.functionMod, p.site.targetPc]
  have processReady : { s.process with reds := 0 } = { ready.process with reds := 0 } := by
    rw [p.agree.process, setup.process]
  have evalT : (LiftSsaExt.Primitive.reference sop).eval runtime ready.currentModule ready.process values =
      reprocess ready.process (sop.eval runtime s.currentModule s.process values) := by
    simp only [LiftSsaExt.Primitive.eval]
    rw [← sameModule]; exact reproc _ _
  have evalS : sop.eval runtime s.currentModule s.process values =
      reprocess s.process (sop.eval runtime s.currentModule s.process values) := reproc _ _
  -- a value resumes at the next bytecode
  have handlersReady : FrameHandlersAgree p.site.context p.site.state s.frame ready.frame :=
    LiftB0Tuple.handlers_retarget p.site.handlers done.handlersTarget.1 done.handlersTarget.2
  have targetPcA : ready.advance.frame.point = { t.frame.point with
      pc := t.frame.point.pc + (nextRow.instrs.val.length - p.site.prefixRow.instrs.val.length) } := by
    have lenN : nextRow.instrs.val.length = rowA.instrs.val.length + 1 := by
      change instrsN.val.length = _; rw [instrsVal]; simp
    show { ready.frame.point with pc := ready.frame.point.pc + 1 } = _
    rw [done.point, lenN]
    simp only
    congr 1
    omega
  have resume : ∀ value : FullVal, FrameSite core
      (s.advance.withRegs (s.frame.regs.write dst.beamSlot value)).frame
      (ready.advance.withRegs (ready.frame.regs.write (CoreToFullSsa.slot p.site.entry.params.val id) value)).frame :=
    fun value => LiftPrimDispatchSites.FramePlacement.prim_write_successor (value := value) p.site done p.stopAt
      p.within dispatch nextIdx afterActive nextAt (by rw [nextIdx]; exact p.next single) targetPcA dstRange aliasFree
      (by rw [afterShape]; exact emittedLay.trans layR)
      (by rw [written, emittedRegs, liftSlot_of_lay (emittedLay.trans layR)])
      (by rw [afterShape]; change emitted.hstack = _; rw [emitShape, allocShape]; exact stackR)
      (le_of_eq idIs.symm) handlersReady
  rcases (show (∃ results trace,
        sop.eval runtime s.currentModule s.process values = .values results s.process trace) ∨
      (∃ exc trace, sop.eval runtime s.currentModule s.process values = .failed exc s.process trace) by
    revert evalS safe
    cases sop.eval runtime s.currentModule s.process values with
    | values results proc trace => intro _ evalS; exact .inl ⟨results, trace, evalS⟩
    | failed exc proc trace => intro _ evalS; exact .inr ⟨exc, trace, evalS⟩
    | malformed => intro safe _; exact absurd rfl safe) with
    ⟨results, trace, outcome⟩ | ⟨exc, trace, outcome⟩
  · obtain ⟨v, rfl, rfl⟩ := outcomes.1 _ _ _ outcome
    rw [outcome] at evalT
    simp only [reprocess] at evalT
    exact .ofValues fetched readSource outcome rfl ⟨_, .placed p.site (.fallibleValues fetched readSource outcome rfl
      setup targetAt (.inl ⟨none, shape⟩) targetRead evalT rfl processReady (by simp [FullSsa.bindResults])
      (resume v))⟩
  · obtain rfl := outcomes.2 _ _ _ outcome
    rw [outcome] at evalT
    simp only [reprocess] at evalT
    exact .raises (LiftBranchTrace.RaiseSource.primitive fetched readSource outcome)
      (LiftBranchTrace.RaiseTarget.saved setup clear p.site.handlers.2.1
        (LiftBranchTrace.RaiseInstruction.primitive targetAt shape targetRead evalT))

/-! ## The site -/

/-- **`erlang:'+'/2`, `'-'/2`, `'*'/2` without a failure edge** (`bif2` 11, `gc_bif2` 125): failure label 0 and no
handler in the frame. -/
theorem arithmetic_outcome (gc : Bool)
    (p : PlacedAt runtime core real lifted folded entry s t (if gc then 125 else 11) instruction)
    (family : instrFamily instruction = .arith) (zero : p.ins.args.val[0]? = some (.Label 0#u32))
    (clear : s.frame.handlers = []) (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by cases gc <;> decide)
  obtain ⟨fail, live, index, a, b, c, f, shape, failDec, low⟩ := bif2_decoded gc at_
  obtain rfl : fail = .Label 0#u32 := by
    rw [shape] at zero
    cases gc <;> exact Option.some.inj zero
  obtain rfl : none = f := Option.some.inj ((show p.site.context.failTarget (.Label 0#u32) = some none by
    simp [Frontend.Context.failTarget]).symm.trans failDec)
  rw [same] at family
  obtain ⟨kind, m, n, sa, sb, d, imported, modName, funName, aDec, bDec, dstDec, rfl⟩ :=
    arithmetic_decoded low family
  -- the dispatch
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  have opcode : p.ins.opcode = if gc then 125#u16 else 11#u16 :=
    LiftDataOpcodes.opcode_is p (by cases gc <;> rfl)
  have named : LiftLiteral.NamedBifOpcode p.ins.opcode := by
    rw [opcode]
    cases gc
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
  obtain ⟨rfl, failure, bifArg, operands, dst, split, body⟩ := LiftB0Bif.bif_dispatch p.found named dispatch
  have isGc : (p.ins.opcode = 124#u16 || p.ins.opcode = 125#u16 || p.ins.opcode = 152#u16) = gc := by
    rw [opcode]; cases gc <;> decide
  rw [isGc] at split
  obtain ⟨rfl, rfl, operandsVal, rfl⟩ := operands_split gc (by rw [LiftB0Tuple.deref_val]; exact shape) split
  obtain ⟨mg, fg, ids, ready, edged, edge, mfaRun, readRun, choice, emitRun⟩ := LiftB0Bif.lift_bif_parts body
  have mono : Mono p.site.current p.site.state ready := by
    have early := readRun
    unfold FnLift.read_list at early
    exact LiftReadPrefix.read_list_loop_mono p.site.state _ _ _ _ _ operands p.site.bytecode _ _ p.site.active early
  -- no edge
  have emptied : ready.hstack.val = [] := by
    have h := p.site.handlers.1
    rw [clear, p.uncaught, ← mono.fields.2.2.2.2.1] at h
    simpa using h
  obtain ⟨rfl, rfl⟩ : edge = none ∧ edged = ready := by
    rcases choice with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, run⟩
    · exact ⟨rfl, rfl⟩
    · exact LiftB0BifCaught.exc_edge_empty emptied (LiftB0BifCaught.fail_edge_zero run)
  unfold emit_bif_result at emitRun
  obtain ⟨⟨id, allocated⟩, fresh, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
  obtain ⟨⟨chosenState, chosen⟩, choose, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
  obtain ⟨row, made, emitRun⟩ := (bind_eq_ok _ _ _).mp emitRun
  obtain ⟨emitted, emit, write⟩ := (bind_eq_ok _ _ _).mp emitRun
  obtain rfl := LiftB0Bif.select_state choose
  -- the same import
  have wide : ids.val.length = 2 := by
    rw [LiftF0Rows.read_list_length _ _ _ _ _ readRun ids rfl, operandsVal]; rfl
  obtain ⟨lhs, rhs, order⟩ := List.length_eq_two.mp wide
  obtain ⟨rfl, rfl⟩ := mfa_import p.setting p.site mfaRun imported
  obtain ⟨names, nodup, erlang, erlangAt, erlangNamed⟩ := LiftErlangAtom.placed_tables p.setting p.site
  rw [names] at modName funName
  obtain rfl := (LiftErlangAtom.is_erlang nodup erlangNamed modName).mpr rfl
  obtain rfl := select_arithmetic wide erlangAt funName choose
  -- the operands
  have fetched := p.fetched.trans (congrArg some same)
  have stuck_of (none_ : [sa, sb].mapM (FullBeam.Src.read s.frame.regs) = none) : False := by
    refine notStuck ?_
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp only [FullBeam.exec, none_]
  obtain ⟨x, y, readSource⟩ : ∃ x y, [sa, sb].mapM (FullBeam.Src.read s.frame.regs) = some [x, y] := by
    cases hx : sa.read s.frame.regs with
    | none => exact (stuck_of (by simp [hx])).elim
    | some x =>
      cases hy : sb.read s.frame.regs with
      | none => exact (stuck_of (by simp [hx, hy])).elim
      | some y => exact ⟨x, y, by simp [hx, hy]⟩
  have inArgs : ∀ arg ∈ operands.val, arg ∈ p.ins.args.val := by
    intro arg member
    rw [operandsVal] at member
    rw [shape]
    cases gc <;> simp only [bifArgs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      at member ⊢ <;> tauto
  have reads := operand_slice (runtime := runtime) p readRun (fun arg member => p.inRange (inArgs arg member))
    (srcs := [sa, sb]) (by rw [operandsVal]; simp [aDec, bDec]) readSource
  have noEdge : ssa.verify.instr_edge row = ok none := by
    rw [LiftControl.arithmetic_emission made order]
    cases kind <;> simp [arithmeticInstr, ssa.verify.instr_edge]
  refine row_outcome p single dispatch mono fresh emit noEdge write dstDec ?_ same ?_ readSource reads ?_ ⟨?_, ?_⟩
    clear notStuck
  · rw [shape]
    cases gc <;> simp [bifArgs]
  · intro body typed lowered
    have projected := LiftControl.arithmetic_projection p.site.fn p.site.base p.site.entry.params.val
      (CoreToFullSsa.programLink core real.funTable) id lhs rhs _ _ ids kind row made order typed
    rw [LiftSsaExt.Program.lower_reference projected noEdge] at lowered
    obtain rfl := Option.some.inj lowered
    rw [order]
    exact .reference _ _ _ _
  · intro u v
    simp only [LiftControl.arithmeticPrim_eval, arithOutcome_eq_class]
    cases arithClass (arithmeticResult kind x y) <;> rfl
  · intro results proc trace ran
    simp only [LiftControl.arithmeticPrim_eval, arithOutcome_eq_class] at ran
    cases value : arithClass (arithmeticResult kind x y) with
    | ok v => rw [value] at ran; cases ran; exact ⟨v, rfl, rfl⟩
    | error e => rw [value] at ran; cases ran
  · intro exc proc trace ran
    simp only [LiftControl.arithmeticPrim_eval, arithOutcome_eq_class] at ran
    cases value : arithClass (arithmeticResult kind x y) with
    | ok v => rw [value] at ran; cases ran
    | error e => rw [value] at ran; cases ran; rfl

end BeamcProofs.Top.LiftArithmeticSite
