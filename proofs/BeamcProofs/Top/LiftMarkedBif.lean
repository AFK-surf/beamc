import BeamcProofs.Top.LiftBif1Decode
import BeamcProofs.Top.LiftTypedStep

/-! # The BIF calls that the type analysis can mark

`bif_operand_type` gives a call of an `erlang` BIF one operand register and the type that operand must have
(`Operand`). `marked_call` reads the same call on the source side: the fetched instruction calls the BIF of that
name, and the operand register is the source register at that position.

So `LiftTypedStep.MarkedReturns` needs one fact for each BIF name, `CallReturns`: the call does not fail on an operand
of the type. It holds for each name of `Operand` (`calls_return`). `bnot` is none of them: at the bignum limit it raises
`system_limit`, and the lifter keeps its edge. -/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftMarkedBif

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftPreparedFrames (GuardEffect)
open BeamcProofs.Sim.BeamToSsa.LiftSourceEnds (bifs not_bif)
open BeamcProofs.Sim.BeamToSsa.LiftTypeWrites (opcode_is)
open BeamcProofs.Top.LiftHopGeneric (RealLift RegisterBelow)
open BeamcProofs.Top.LiftTypedModule
open BeamcProofs.Top.LiftTypedRegs
open BeamcProofs.Top.LiftTypedRun
open BeamcProofs.Top.LiftTypedStep
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private lowerSingle arithmetic from BeamcProofs.Frontend.DecodeInstructions
open private str_test from BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

/-! ## The operand type the lifter records -/

/-- The calls with an operand type: the BIF's name, its arity, the operand's position and the type's bits. -/
def Operand (called : String) (arity pos : Nat) (ty : U16) : Prop :=
  (arity = 1 ∧ pos = 0 ∧
    ((called = "map_size" ∧ ty = 1#u16) ∨ (called = "tuple_size" ∧ ty = 2#u16) ∨
      ((called = "hd" ∨ called = "tl") ∧ ty = 12#u16) ∨
      ((called = "bit_size" ∨ called = "byte_size") ∧ ty = 16#u16) ∨
      ((called = "round" ∨ called = "trunc" ∨ called = "ceil" ∨ called = "floor") ∧ ty = 64#u16))) ∨
    (arity = 2 ∧ pos = 1 ∧ called = "is_map_key" ∧ ty = 1#u16)

private theorem bytes_erlang : (toStr "erlang").val = beamc_core.utf8Bytes "erlang" := by
  first | rfl | decide +kernel
private theorem bytes_map_size : (toStr "map_size").val = beamc_core.utf8Bytes "map_size" := by
  first | rfl | decide +kernel
private theorem bytes_tuple_size : (toStr "tuple_size").val = beamc_core.utf8Bytes "tuple_size" := by
  first | rfl | decide +kernel
private theorem bytes_hd : (toStr "hd").val = beamc_core.utf8Bytes "hd" := by first | rfl | decide +kernel
private theorem bytes_tl : (toStr "tl").val = beamc_core.utf8Bytes "tl" := by first | rfl | decide +kernel
private theorem bytes_bit_size : (toStr "bit_size").val = beamc_core.utf8Bytes "bit_size" := by
  first | rfl | decide +kernel
private theorem bytes_byte_size : (toStr "byte_size").val = beamc_core.utf8Bytes "byte_size" := by
  first | rfl | decide +kernel
private theorem bytes_round : (toStr "round").val = beamc_core.utf8Bytes "round" := by
  first | rfl | decide +kernel
private theorem bytes_trunc : (toStr "trunc").val = beamc_core.utf8Bytes "trunc" := by
  first | rfl | decide +kernel
private theorem bytes_ceil : (toStr "ceil").val = beamc_core.utf8Bytes "ceil" := by first | rfl | decide +kernel
private theorem bytes_floor : (toStr "floor").val = beamc_core.utf8Bytes "floor" := by
  first | rfl | decide +kernel
private theorem bytes_is_map_key : (toStr "is_map_key").val = beamc_core.utf8Bytes "is_map_key" := by
  first | rfl | decide +kernel

/-- One comparison of the BIF's name. -/
private theorem word_test {view word' : Str} {text word : String} (viewIs : view.val = beamc_core.utf8Bytes text)
    (wordIs : word'.val = beamc_core.utf8Bytes word) {α : Type} {a b : Result α} {out : α}
    (run : (do
      let same ← Str.Insts.CoreCmpPartialEqStr.eq view word'
      if same then a else b) = ok out) : (text = word ∧ a = ok out) ∨ (text ≠ word ∧ b = ok out) := by
  rw [str_test viewIs wordIs, bind_ok] at run
  by_cases same : text = word
  · rw [decide_eq_true same, if_pos rfl] at run
    exact .inl ⟨same, run⟩
  · rw [decide_eq_false same, if_neg Bool.false_ne_true] at run
    exact .inr ⟨same, run⟩

/-- The operand must be a register. -/
private theorem register_operand {self : FnLift} {args : Slice beam.BeamArg} {pos : Usize} {c ty : U16} {r : U32}
    (run : (do
      let arg ← Slice.index_usize args pos
      let named ← FnLift.rid self arg
      let flow ← core.option.Option.Insts.CoreOpsTry_traitTry.branch named
      match flow with
      | core.ops.control_flow.ControlFlow.Continue value => ok (some (value, c))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (U32 × U16) residual) =
      ok (some (r, ty))) :
    ∃ arg, args.val[pos.val]? = some arg ∧ FnLift.rid self arg = ok (some r) ∧ ty = c := by
  obtain ⟨arg, found, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨named, ridRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, argIs⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ found
  have at' : args.val[pos.val]? = some arg := by rw [argIs]; exact List.getElem?_eq_getElem inside
  cases named with
  | none =>
    rw [show core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option U32) = ok (.Break none) from rfl,
      bind_ok] at run
    have run : ok (none : Option (U32 × U16)) = ok (some (r, ty)) := run
    cases Result.ok_injective run
  | some value =>
    rw [show core.option.Option.Insts.CoreOpsTry_traitTry.branch (some value) = ok (.Continue value) from rfl,
      bind_ok] at run
    have run : ok (some (value, c)) = ok (some (r, ty)) := run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective run))
    exact ⟨arg, at', ridRun, rfl⟩

/-- **`bif_operand_type` records an operand only for the calls of `Operand`.** -/
theorem operand_type {self : FnLift} {input : LiftInput} {imported : beam.BeamArg} {args : Slice beam.BeamArg}
    {r : U32} {ty : U16} (run : FnLift.bif_operand_type self input imported args = ok (some (r, ty))) :
    ∃ (i : U64) (e : beam.ImportEntry) (called : String) (pos : Nat) (arg : beam.BeamArg),
      ssa.lift.uval imported = ok i ∧ input.m.imports.val[(UScalar.cast .Usize i).val]? = some e ∧
      input.m.atoms.val[e.mod_atom.val]? = some "erlang" ∧ input.m.atoms.val[e.fun_atom.val]? = some called ∧
      Operand called args.val.length pos ty ∧ args.val[pos]? = some arg ∧ FnLift.rid self arg = ok (some r) := by
  unfold FnLift.bif_operand_type at run
  obtain ⟨i, value, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨o, got, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
    BeamcProofs.Ssa.deref_val] at got
  cases o with
  | none =>
    rw [show core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : Option beam.ImportEntry) =
      ok (.Break none) from rfl, bind_ok] at run
    have run : ok (none : Option (U32 × U16)) = ok (some (r, ty)) := run
    cases Result.ok_injective run
  | some e =>
    have entryAt : input.m.imports.val[(UScalar.cast .Usize i).val]? = some e := Result.ok_injective got
    rw [show core.option.Option.Insts.CoreOpsTry_traitTry.branch (some e) = ok (.Continue e) from rfl,
      bind_ok] at run
    obtain ⟨modText, modAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨other, compared, run⟩ := (bind_eq_ok _ _ _).mp run
    have atomAt : ∀ {a : U32} {text : String},
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice String) input.m.atoms (UScalar.cast .Usize a) =
          ok text → input.m.atoms.val[a.val]? = some text := by
      intro a text found
      obtain ⟨inside, textIs⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ found
      have at' := List.getElem?_eq_getElem inside
      rw [← textIs, BeamcProofs.Ssa.cast_usize] at at'
      exact at'
    have modIs := atomAt modAt
    cases other with
    | true =>
      rw [if_pos rfl] at run
      cases Result.ok_injective run
    | false =>
      rw [if_neg Bool.false_ne_true] at run
      have erlang : modText = "erlang" := by
        have equal := Result.ok_injective compared
        rw [bytes_erlang] at equal
        have equal : beamc_core.utf8Bytes modText = beamc_core.utf8Bytes "erlang" := by simpa using equal
        exact BeamcProofs.Lift.AtomTable.utf8Bytes_inj equal
      rw [erlang] at modIs
      obtain ⟨called, funAt, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨view, viewOf, run⟩ := (bind_eq_ok _ _ _).mp run
      have viewIs : view.val = beamc_core.utf8Bytes called := by
        unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at viewOf
        split at viewOf
        · rw [← Result.ok_injective viewOf, Slice.from_val]
        · simp at viewOf
      have done : ∀ {pos : Usize} {c : U16}, Operand called args.val.length pos.val c →
          (∃ arg, args.val[pos.val]? = some arg ∧ FnLift.rid self arg = ok (some r) ∧ ty = c) →
          ∃ (i : U64) (e : beam.ImportEntry) (called : String) (pos : Nat) (arg : beam.BeamArg),
            ssa.lift.uval imported = ok i ∧ input.m.imports.val[(UScalar.cast .Usize i).val]? = some e ∧
            input.m.atoms.val[e.mod_atom.val]? = some "erlang" ∧ input.m.atoms.val[e.fun_atom.val]? = some called ∧
            Operand called args.val.length pos ty ∧ args.val[pos]? = some arg ∧
            FnLift.rid self arg = ok (some r) := by
        rintro pos c operand ⟨arg, found, named, tyIs⟩
        exact ⟨i, e, called, pos.val, arg, value, entryAt, modIs, atomAt funAt, by rw [tyIs]; exact operand, found,
          named⟩
      by_cases one : Slice.len args = 1#usize
      · rw [if_pos one] at run
        have width : args.val.length = 1 := by
          have := congrArg UScalar.val one
          simpa using this
        have unary : ∀ {c : U16}, ((called = "map_size" ∧ c = 1#u16) ∨ (called = "tuple_size" ∧ c = 2#u16) ∨
            ((called = "hd" ∨ called = "tl") ∧ c = 12#u16) ∨
            ((called = "bit_size" ∨ called = "byte_size") ∧ c = 16#u16) ∨
            ((called = "round" ∨ called = "trunc" ∨ called = "ceil" ∨ called = "floor") ∧ c = 64#u16)) →
            Operand called args.val.length (0#usize : Usize).val c :=
          fun row => .inl ⟨width, rfl, row⟩
        rcases word_test viewIs bytes_map_size run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_map] at run
          exact done (unary (.inl ⟨is, rfl⟩)) (register_operand run)
        rcases word_test viewIs bytes_tuple_size run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_tuple, bind_ok] at run
          exact done (unary (.inr (.inl ⟨is, rfl⟩))) (register_operand run)
        rcases word_test viewIs bytes_hd run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_cons, bind_ok] at run
          exact done (unary (.inr (.inr (.inl ⟨.inl is, rfl⟩)))) (register_operand run)
        rcases word_test viewIs bytes_tl run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_cons, bind_ok] at run
          exact done (unary (.inr (.inr (.inl ⟨.inr is, rfl⟩)))) (register_operand run)
        rcases word_test viewIs bytes_bit_size run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_bitstr, bind_ok] at run
          exact done (unary (.inr (.inr (.inr (.inl ⟨.inl is, rfl⟩))))) (register_operand run)
        rcases word_test viewIs bytes_byte_size run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_bitstr, bind_ok] at run
          exact done (unary (.inr (.inr (.inr (.inl ⟨.inr is, rfl⟩))))) (register_operand run)
        rcases word_test viewIs bytes_round run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_number, bind_ok] at run
          exact done (unary (.inr (.inr (.inr (.inr ⟨.inl is, rfl⟩))))) (register_operand run)
        rcases word_test viewIs bytes_trunc run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_number, bind_ok] at run
          exact done (unary (.inr (.inr (.inr (.inr ⟨.inr (.inl is), rfl⟩))))) (register_operand run)
        rcases word_test viewIs bytes_ceil run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_number, bind_ok] at run
          exact done (unary (.inr (.inr (.inr (.inr ⟨.inr (.inr (.inl is)), rfl⟩))))) (register_operand run)
        rcases word_test viewIs bytes_floor run with ⟨is, run⟩ | ⟨_, run⟩
        · rw [ty_number, bind_ok] at run
          exact done (unary (.inr (.inr (.inr (.inr ⟨.inr (.inr (.inr is)), rfl⟩))))) (register_operand run)
        cases Result.ok_injective run
      · rw [if_neg one] at run
        by_cases two : Slice.len args = 2#usize
        · rw [if_pos two] at run
          have width : args.val.length = 2 := by
            have := congrArg UScalar.val two
            simpa using this
          rcases word_test viewIs bytes_is_map_key run with ⟨is, run⟩ | ⟨_, run⟩
          · rw [ty_map] at run
            exact done (pos := 1#usize) (.inr ⟨width, rfl, is, rfl⟩) (register_operand run)
          · cases Result.ok_injective run
        · rw [if_neg two] at run
          cases Result.ok_injective run

theorem Operand.narrow {called : String} {arity pos : Nat} {ty : U16} (operand : Operand called arity pos ty) :
    arity = 1 ∨ arity = 2 := operand.imp (·.1) (·.1)

/-! ## The operand type in the effect row -/

/-- The position of the first operand: after the failure label, the live count of a `gc_bif` and the import. -/
def startOf (op : Nat) : Nat := if op = 124 ∨ op = 125 ∨ op = 152 then 3 else 2

/-- The operands of a call. -/
def operandsOf (op : Nat) (args : List beam.BeamArg) : List beam.BeamArg :=
  (args.drop (startOf op)).take (args.length - 1 - startOf op)

/-- The rows of the six BIF opcodes differ in the loop that reads the operands. -/
private theorem row_parts {Error : Type} {self : FnLift} {input : LiftInput} {args : alloc.vec.Vec beam.BeamArg}
    {start : Usize} {first : Eff} {loop : Eff → Usize → Result Eff} {e0 : Eff} (one : 1 ≤ start.val)
    (keeps : ∀ e k e', loop e k = ok e' → LiftBifFields.fieldsOf e' = LiftBifFields.fieldsOf e)
    (run : (do
      let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) args 0#usize
      let e1 ← FnLift.fail_arg self first ba
      let start ← ok start
      let i ← start - 1#usize
      let ba1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) args i
      let i1 := alloc.vec.Vec.len args
      let i2 ← i1 - 1#usize
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg) args
        { start, «end» := i2 }
      let o ← FnLift.bif_operand_type self input ba1 s
      let e2 ← loop { e1 with bif_type := o } start
      let i3 := alloc.vec.Vec.len args
      let i4 ← i3 - 1#usize
      let ba2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) args i4
      let e3 ← FnLift.def_arg self e2 ba2
      ok (core.result.Result.Ok e3 : core.result.Result Eff Error)) = ok (.Ok e0)) :
    ∃ (imported : beam.BeamArg) (operands : Slice beam.BeamArg), args.val[start.val - 1]? = some imported ∧
      operands.val = (args.val.drop start.val).take (args.val.length - 1 - start.val) ∧
      FnLift.bif_operand_type self input imported operands = ok e0.bif_type := by
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [bind_ok] at run
  obtain ⟨before, prior, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨imported, importAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, final, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨operands, range, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨o, typed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, looped, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  have rowIs := core.result.Result.Ok.inj (Result.ok_injective run)
  rw [rowIs] at defined
  have kept := (LiftBifFields.Worker.def_arg _ _ _ _ defined).trans (keeps _ _ _ looped)
  have typeIs : e0.bif_type = o := congrArg Prod.fst kept
  obtain ⟨z, zRun, zVal⟩ := BeamcProofs.usub_ok start 1#usize (by simpa using one)
  rw [prior] at zRun
  have beforeIs : before.val = start.val - 1 := by
    rw [Result.ok_injective zRun, zVal]
    rfl
  obtain ⟨inside, importedIs⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ importAt
  have importFound := List.getElem?_eq_getElem inside
  rw [← importedIs, beforeIs] at importFound
  have lenVal : (alloc.vec.Vec.len args).val = args.val.length := by simp
  obtain ⟨w, wRun, wVal⟩ := BeamcProofs.usub_ok (alloc.vec.Vec.len args) 1#usize (by
    rw [lenVal]
    show 1 ≤ args.val.length
    omega)
  rw [final] at wRun
  have lastIs : last.val = args.val.length - 1 := by
    rw [Result.ok_injective wRun, wVal, lenVal]
    rfl
  refine ⟨imported, operands, importFound, ?_, by rw [typeIs]; exact typed⟩
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at range
  have sliceVal : (alloc.vec.Vec.slice args).val = args.val := rfl
  split at range
  · rw [← Result.ok_injective range, ← lastIs]
    simp [List.slice, sliceVal]
  · simp at range

/-- **The recorded operand type is that of the call's import and operands.** -/
theorem effect_type {self : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isBif : ins.opcode.val ∈ bifs) {e0 : Eff}
    (run : FnLift.effect_of self input j = ok (.Ok e0)) :
    ∃ (imported : beam.BeamArg) (operands : Slice beam.BeamArg),
      ins.args.val[startOf ins.opcode.val - 1]? = some imported ∧
      operands.val = operandsOf ins.opcode.val ins.args.val ∧
      FnLift.bif_operand_type self input imported operands = ok e0.bif_type := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [bifs, List.mem_cons, List.not_mem_nil, or_false] at isBif
  rcases isBif with op | op | op | op | op | op
  · rw [opcode_is (op := 10#u16) op] at run ⊢
    reduce_at run
    exact row_parts (start := 2#usize) (loop := FnLift.effect_of_loop0 self ins.args) (by decide)
      (fun _ _ _ looped => LiftBifFields.Worker.effect_of_loop0 _ _ _ _ _ looped) run
  · rw [opcode_is (op := 11#u16) op] at run ⊢
    reduce_at run
    exact row_parts (start := 2#usize) (loop := FnLift.effect_of_loop1 self ins.args) (by decide)
      (fun _ _ _ looped => LiftBifFields.Worker.effect_of_loop1 _ _ _ _ _ looped) run
  · rw [opcode_is (op := 124#u16) op] at run ⊢
    reduce_at run
    exact row_parts (start := 3#usize) (loop := FnLift.effect_of_loop3 self ins.args) (by decide)
      (fun _ _ _ looped => LiftBifFields.Worker.effect_of_loop3 _ _ _ _ _ looped) run
  · rw [opcode_is (op := 125#u16) op] at run ⊢
    reduce_at run
    exact row_parts (start := 3#usize) (loop := FnLift.effect_of_loop4 self ins.args) (by decide)
      (fun _ _ _ looped => LiftBifFields.Worker.effect_of_loop4 _ _ _ _ _ looped) run
  · rw [opcode_is (op := 152#u16) op] at run ⊢
    reduce_at run
    exact row_parts (start := 3#usize) (loop := FnLift.effect_of_loop5 self ins.args) (by decide)
      (fun _ _ _ looped => LiftBifFields.Worker.effect_of_loop5 _ _ _ _ _ looped) run
  · rw [opcode_is (op := 185#u16) op] at run ⊢
    reduce_at run
    exact row_parts (start := 2#usize) (loop := FnLift.effect_of_loop2 self ins.args) (by decide)
      (fun _ _ _ looped => LiftBifFields.Worker.effect_of_loop2 _ _ _ _ _ looped) run

/-! ## The front end -/

/-- The primitive the decoder gives a BIF call. -/
def callPrim (arity : Nat) (modName funName : String) (m n : Nat) : Prim :=
  if arity = 2 then (arithmetic modName funName).getD (.callBif m n)
  else if (decide (arity = 1) && modName == "erlang" &&
      (funName == "bit_size" || funName == "byte_size" || funName == "tuple_size" || funName == "trunc" ||
        funName == "round" || funName == "ceil" || funName == "floor")) = true then .callSizeBif m n
  else .callBif m n

theorem call_decoded {ctx : Frontend.Context} {f : Option Nat} {index : U64} {args : List beam.BeamArg}
    {c : beam.BeamArg} {i : FullBeam.Instr} (low : Frontend.lowerBif ctx f index args c = some i) :
    ∃ m n modName funName srcs d, ctx.import index.val = some (m, n, args.length) ∧
      ctx.link.names[m]? = some modName ∧ ctx.link.names[n]? = some funName ∧ args.mapM ctx.src = some srcs ∧
      i = .exec (callPrim args.length modName funName m n) srcs [d] f := by
  unfold Frontend.lowerBif at low
  obtain ⟨⟨m, n, arity⟩, imp, low⟩ := Option.bind_eq_some_iff.mp low
  dsimp only at low
  by_cases len : args.length ≠ arity
  · rw [if_pos len] at low; cases low
  rw [if_neg len] at low
  have arityIs : arity = args.length := (not_not.mp len).symm
  rw [arityIs] at imp low
  obtain ⟨modName, hm, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨funName, hn, low⟩ := Option.bind_eq_some_iff.mp low
  have low : (args.mapM ctx.src).bind (fun srcs => (Frontend.register c).bind fun d =>
      some (FullBeam.Instr.exec (callPrim args.length modName funName m n) srcs [d] f)) = some i := low
  obtain ⟨srcs, hs, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨d, _, low⟩ := Option.bind_eq_some_iff.mp low
  exact ⟨m, n, modName, funName, srcs, d, imp, hm, hn, hs, (Option.some.inj low).symm⟩

/-- `gc_bif3` (152) and `bif3` (185) have three operands. -/
theorem bif3_width {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (gc : Bool) (at_ : lowerSingle ctx pc (if gc then 152 else 185) args = some i) :
    args.length = if gc then 7 else 6 := by
  cases gc with
  | false =>
    match args, at_ with
    | [_, _, _, _, _, _], _ => rfl
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, u], at_ => cases u <;> cases at_
    | [_, u, _], at_ => cases u <;> cases at_
    | [_, u, _, _], at_ => cases u <;> cases at_
    | [_, u, _, _, _], at_ => cases u <;> cases at_
    | _ :: u :: _ :: _ :: _ :: _ :: _ :: _, at_ => cases u <;> cases at_
  | true =>
    match args, at_ with
    | [_, _, _, _, _, _, _], _ => rfl
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, l], at_ => cases l <;> cases at_
    | [_, l, u], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _, _], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _, _, _], at_ => cases l <;> cases u <;> cases at_
    | _ :: l :: u :: _ :: _ :: _ :: _ :: _ :: _, at_ => cases l <;> cases u <;> cases at_

/-- **A decoded BIF call** has three operands or is the lowered call of the import before its operands. -/
theorem bif_decoded {ctx : Frontend.Context} {pc op : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (isBif : op ∈ bifs) (at_ : lowerSingle ctx pc op args = some i) :
    (operandsOf op args).length = 3 ∨ ∃ index c f, args[startOf op - 1]? = some (.Unsigned index) ∧
      Frontend.lowerBif ctx f index (operandsOf op args) c = some i := by
  simp only [bifs, List.mem_cons, List.not_mem_nil, or_false] at isBif
  rcases isBif with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨fail, live, index, a, c, f, shape, _, low⟩ := LiftBif1Decode.bif1_decoded false at_
    refine .inr ⟨index, c, f, ?_, ?_⟩
    · rw [shape]; rfl
    · rw [shape]; exact low
  · obtain ⟨fail, live, index, a, b, c, f, shape, _, low⟩ := LiftArithmeticSite.bif2_decoded false at_
    refine .inr ⟨index, c, f, ?_, ?_⟩
    · rw [shape]; rfl
    · rw [shape]; exact low
  · obtain ⟨fail, live, index, a, c, f, shape, _, low⟩ := LiftBif1Decode.bif1_decoded true at_
    refine .inr ⟨index, c, f, ?_, ?_⟩
    · rw [shape]; rfl
    · rw [shape]; exact low
  · obtain ⟨fail, live, index, a, b, c, f, shape, _, low⟩ := LiftArithmeticSite.bif2_decoded true at_
    refine .inr ⟨index, c, f, ?_, ?_⟩
    · rw [shape]; rfl
    · rw [shape]; exact low
  · have width : args.length = 7 := bif3_width true at_
    refine .inl ?_
    simp [operandsOf, startOf, width]
  · have width : args.length = 6 := bif3_width false at_
    refine .inl ?_
    simp [operandsOf, startOf, width]

/-! ## The call at a point of the source -/

variable {World : Type} {program : BeamcCore.Opt.ssa.SsaProgram} {real : RealLift program}

theorem callPrim_cases (arity : Nat) (modName funName : String) (m n : Nat) :
    callPrim arity modName funName m n = .callBif m n ∨ callPrim arity modName funName m n = .callSizeBif m n ∨
      callPrim arity modName funName m n = .add ∨ callPrim arity modName funName m n = .sub ∨
      callPrim arity modName funName m n = .mul := by
  unfold callPrim
  by_cases two : arity = 2
  · rw [if_pos two]
    cases found : arithmetic modName funName with
    | none => exact .inl rfl
    | some op =>
      have kind : op = .add ∨ op = .sub ∨ op = .mul := by
        unfold arithmetic at found
        split at found
        · cases found
        · split at found
          · exact .inl (Option.some.inj found).symm
          · exact .inr (.inl (Option.some.inj found).symm)
          · exact .inr (.inr (Option.some.inj found).symm)
          · cases found
      exact .inr (.inr kind)
  · rw [if_neg two]
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl

/-- The source tables leave a BIF call alone. -/
theorem image_call {point : Point} {arity : Nat} {modName funName : String} {m n : Nat} {srcs : List FullBeam.Src}
    {dsts : List Nat} {fail : Option Nat} :
    image real point (.reference (.exec (callPrim arity modName funName m n) srcs dsts fail)) =
      .reference (.exec (callPrim arity modName funName m n) srcs dsts fail) := by
  rcases callPrim_cases arity modName funName m n with is | is | is | is | is <;> rw [is] <;> rfl

theorem ModuleAt.link {mi : Nat} {m : beam.BeamModule} {ctx : Frontend.Context}
    {pieces : List (List LiftGuard.SourceInstruction)} (here : ModuleAt real mi m ctx pieces) :
    ctx.link = real.link := by
  have run := here.context
  unfold Frontend.moduleContext at run
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
  obtain ⟨_, _, same⟩ := run
  rw [← same]

/-- **The source side of a call with a recorded operand type**: the call of the BIF of that name, and the register
of the operand. -/
theorem marked_call {point : Point} {P : Place} {F : Analyses} {u : Usize} {e0 : GuardEffect} {r : U32} {ty : U16}
    {prim : Prim} {srcs : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat} (spot : Spot real point P)
    (fn : FnAt real P.mi P.m F) (covers : Covers F P.i) (here : u.val = P.i)
    (run : FnLift.effect_of F.layout F.input u = ok (.Ok e0)) (typeIs : e0.bif_type = some (r, ty))
    (fetched : real.folded.fetch point = some (.reference (.exec prim srcs dsts fail))) :
    ∃ called pos m n slot, real.link.names[m]? = some "erlang" ∧ real.link.names[n]? = some called ∧
      Operand called srcs.length pos ty ∧ prim = callPrim srcs.length "erlang" called m n ∧
      srcs[pos]? = some (.reg slot) ∧ slotOf F.base.lay r.val = some slot := by
  have atIndex := spot.code_in fn here
  have isBif : P.ins.opcode.val ∈ bifs := by
    by_contra quiet
    have indexed := LiftRegisters.indexed_of_getElem? F.input.m.code u P.ins atIndex
    have fields := LiftBifFields.Worker.effect_of F.layout F.input u indexed (not_bif quiet) _ run
    have none' : e0.bif_type = none := (Prod.mk.inj fields).1
    rw [none'] at typeIs
    cases typeIs
  have loop : P.ins.opcode.val ≠ 24 := fun same => absurd (by rw [same] at isBif; exact isBif) (by decide : 24 ∉ bifs)
  have match' : P.ins.opcode.val ≠ 182 := fun same =>
    absurd (by rw [same] at isBif; exact isBif) (by decide : 182 ∉ bifs)
  -- the row
  obtain ⟨p, found, same⟩ := spot.seen fetched
  obtain ⟨op, pIs, _⟩ := image_exec same
  obtain ⟨q, rowIs⟩ := List.length_eq_one_iff.mp (row_single spot.row loop match')
  have lowered := spot.row.lowered
  have qIs : q = .reference (.exec op srcs dsts fail) := by
    have inside := spot.inside
    rw [rowIs, List.length_singleton] at inside
    have first : P.k = 0 := by omega
    rw [rowIs, first] at found
    rw [← pIs]
    exact Option.some.inj found
  rw [rowIs, qIs] at lowered
  obtain ⟨l, low, _⟩ := LiftFloatFamilySites.float_lowered lowered
  obtain ⟨i, at_, shape⟩ := LiftDataOpcodes.single_lowered loop match' low
  have iIs : FullBeam.Instr.exec op srcs dsts fail = i := (List.cons.inj shape).1
  rw [← iIs] at at_
  -- the lifter's operands
  obtain ⟨imported, operands, importAt, operandsIs, typed⟩ := effect_type atIndex isBif run
  rw [typeIs] at typed
  obtain ⟨index', e, called, pos, arg, value, entryAt, modText, funText, operand, argAt, named⟩ :=
    operand_type typed
  rw [operandsIs] at operand argAt
  rcases bif_decoded isBif at_ with three | ⟨index, c, f, indexAt, call⟩
  · have := operand.narrow
    omega
  have importIs : imported = .Unsigned index := Option.some.inj (importAt.symm.trans indexAt)
  rw [importIs] at value
  have indexIs : index = index' := Result.ok_injective value
  rw [← indexIs] at entryAt
  obtain ⟨m, n, modName, funName, srcs', d, resolved, modAt, funAt, sources, callIs⟩ := call_decoded call
  injection callIs with opIs srcsIs _ _
  -- the same import
  simp only [Frontend.Context.import, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at resolved
  obtain ⟨e', entryAt', m', modIs, n', funIs, mIs, nIs, _⟩ := resolved
  rw [spot.module_in fn] at entryAt' modIs funIs
  have entryIs : e' = e := by
    rw [LiftF0Import.cast_index (List.getElem?_eq_some_iff.mp entryAt').1] at entryAt
    exact Option.some.inj (entryAt'.symm.trans entryAt)
  rw [entryIs] at modIs funIs
  rw [mIs] at modIs
  rw [nIs] at funIs
  obtain ⟨modText', modAt', modNamed⟩ := Frontend.atomId_resolves modIs
  obtain ⟨funText', funAt', funNamed⟩ := Frontend.atomId_resolves funIs
  have modNameIs : modName = "erlang" := by
    rw [Option.some.inj (modAt.symm.trans modNamed)]
    exact Option.some.inj (modAt'.symm.trans modText)
  have funNameIs : funName = called := by
    rw [Option.some.inj (funAt.symm.trans funNamed)]
    exact Option.some.inj (funAt'.symm.trans funText)
  rw [modNameIs] at modAt opIs
  rw [funNameIs] at funAt opIs
  rw [ModuleAt.link spot.module] at modAt funAt
  -- the operand's register
  rw [← srcsIs] at sources
  have rel := List.mapM_eq_some_iff_forall₂.mp sources
  have width : (operandsOf P.ins.opcode.val P.ins.args.val).length = srcs.length := rel.length_eq
  obtain ⟨src, srcAt, source⟩ := LiftHopGeneric.forall₂_getElem? rel argAt
  have member : arg ∈ P.ins.args.val :=
    List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_getElem? argAt))
  have below : RegisterBelow F.layout.lay arg := by
    rw [fn.passes.lay]
    exact fn.inside P.i P.ins covers.1 covers.2 spot.code arg member
  obtain ⟨slot, _, srcIs, slotIs⟩ := slot_of_rid named source below
  rw [srcIs] at srcAt
  rw [fn.passes.lay] at slotIs
  rw [width] at operand opIs
  refine ⟨called, pos, m, n, slot, modAt, funAt, operand, ?_, srcAt, slotIs⟩
  rw [pIs, opIs, image_call] at same
  injection same with same
  injection same with primIs _ _ _
  exact primIs.symm

/-! ## One fact for each name -/

/-- The call of the BIF `name` does not fail on an operand of the type the analysis asks for. -/
def CallReturns (runtime : Runtime World) (called : String) : Prop :=
  ∀ (m n pos : Nat) (ty : U16) (caller : Nat) (process : Process World) (values : List FullVal) (v : FullVal),
    runtime.atomNames[m]? = some "erlang" → runtime.atomNames[n]? = some called →
    Operand called values.length pos ty → values[pos]? = some v → (∀ k, ty.bv.getLsbD k = true → Kind k v) →
    ∀ exc process' trace, (callPrim values.length "erlang" called m n).eval runtime caller process values ≠
      .failed exc process' trace

/-- **A marked call returns**, from the fact for each name. -/
theorem marked_of_calls {runtime : Runtime World} (names : runtime.atomNames = real.link.names)
    (calls : ∀ called, CallReturns runtime called) : MarkedReturns runtime real := by
  intro point P F u _ e0 r ty prim srcs dsts fail spot fn covers here _ run _ typeIs fetched process regs values read
    kinds exc process' trace
  obtain ⟨called, pos, m, n, slot, modAt, funAt, operand, primIs, srcAt, slotIs⟩ :=
    marked_call spot fn covers here run typeIs fetched
  have rel := List.mapM_eq_some_iff_forall₂.mp read
  obtain ⟨v, valueAt, readV⟩ := LiftHopGeneric.forall₂_getElem? rel srcAt
  have width : srcs.length = values.length := rel.length_eq
  rw [width] at operand primIs
  rw [primIs]
  exact calls called m n pos ty point.modAtom process values v (by rw [names]; exact modAt)
    (by rw [names]; exact funAt) operand valueAt (fun k on => kinds k slot v on slotIs readV) exc process' trace

private theorem one_value {values : List FullVal} {v : FullVal} (one : values.length = 1)
    (found : values[0]? = some v) : values = [v] := by
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp one
  rw [Option.some.inj found]

private theorem map_of_kind {v : FullVal} (kind : Kind 0 v) : ∃ entries, v = .map entries := by
  cases v <;> first | exact ⟨_, rfl⟩ | (exfalso; simp [Kind] at kind)

private theorem number_of_kind {v : FullVal} (kind : Kind 6 v) :
    (∃ n, v = .int n) ∨ ∃ bits, v = .floatBits bits := by
  cases v <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (exfalso; simp [Kind] at kind)

private theorem size_returns {runtime : Runtime World} {m n caller : Nat} {process : Process World} {v : FullVal}
    (returns : oversized process [v] = false → ∃ size : Int,
      (Prim.callSizeBif m n).eval runtime caller process [v] = .values [.int size] process [])
    (exc : Exception) (process' : Process World) (trace : Trace) :
    (Prim.callSizeBif m n).eval runtime caller process [v] ≠ .failed exc process' trace := by
  intro failed
  cases large : oversized process [v] with
  | true =>
    rw [Prim.eval_callSizeBif, if_pos large] at failed
    cases failed
  | false =>
    obtain ⟨_, ran⟩ := returns large
    rw [ran] at failed
    cases failed

/-- **Every call that the analysis can mark returns** on an operand of its type. -/
theorem calls_return {runtime : Runtime World} (called : String) : CallReturns runtime called := by
  intro m n pos ty caller process values v modAt funAt operand found kinds
  rcases operand with ⟨one, posIs, row⟩ | ⟨two, posIs, is, tyIs⟩
  swap
  · -- `is_map_key`
    rw [posIs] at found
    rw [is] at funAt ⊢
    rw [tyIs] at kinds
    obtain ⟨entries, vIs⟩ := map_of_kind (kinds 0 (show (1#16 : BitVec 16).getLsbD 0 = true by decide))
    obtain ⟨key, w, valuesIs⟩ := List.length_eq_two.mp two
    rw [valuesIs] at found ⊢
    have wIs : w = .map entries := (Option.some.inj found).trans vIs
    rw [wIs]
    have table : pureTyped runtime.atomNames m n 2 = some .isMapKey := by
      unfold pureTyped
      rw [modAt, funAt]
      simp [pureTypedByName]
    intro exc process' trace failed
    rw [show ([key, .map entries] : List FullVal).length = 2 from rfl,
      show callPrim 2 "erlang" "is_map_key" m n = .callBif m n by
        first | simp [callPrim, arithmetic] | rfl,
      Prim.callBif_isMapKey table] at failed
    cases failed
  rw [posIs] at found
  have valuesIs := one_value one found
  rw [valuesIs, List.length_singleton]
  rcases row with ⟨is, tyIs⟩ | ⟨is, tyIs⟩ | ⟨is, tyIs⟩ | ⟨is, tyIs⟩ | ⟨is, tyIs⟩
  · -- `map_size`
    rw [is] at funAt ⊢
    rw [tyIs] at kinds
    obtain ⟨entries, vIs⟩ := map_of_kind (kinds 0 (show (1#16 : BitVec 16).getLsbD 0 = true by decide))
    rw [vIs]
    have table : pureTyped runtime.atomNames m n 1 = some .mapSize := by
      unfold pureTyped
      rw [modAt, funAt]
      simp [pureTypedByName]
    intro exc process' trace failed
    rw [show callPrim 1 "erlang" "map_size" m n = .callBif m n by simp [callPrim],
      Prim.callBif_mapSize table] at failed
    cases failed
  · -- `tuple_size`
    rw [is] at funAt ⊢
    rw [tyIs] at kinds
    have kind : Kind 1 v := kinds 1 (show (2#16 : BitVec 16).getLsbD 1 = true by decide)
    obtain ⟨elems, vIs⟩ : ∃ elems, v = .tuple elems := by
      cases v <;> first | exact ⟨_, rfl⟩ | (exfalso; simp [Kind] at kind)
    rw [vIs]
    have table : pureBif runtime.atomNames m n 1 = some .TupleSize := by
      unfold pureBif
      rw [modAt, funAt]
      simp [pureBifByName, pureUnaryByName]
    rw [show callPrim 1 "erlang" "tuple_size" m n = .callSizeBif m n by simp [callPrim]]
    exact size_returns fun fits => ⟨_, Prim.callSizeBif_tuple table fits caller⟩
  · -- `hd` and `tl`
    rw [tyIs] at kinds
    have kind : Kind 3 v := kinds 3 (show (12#16 : BitVec 16).getLsbD 3 = true by decide)
    obtain ⟨head, tail, vIs⟩ : ∃ head tail, v = .cons head tail := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp [Kind] at kind)
    rw [vIs]
    intro exc process' trace failed
    have plain : ∀ address, FullVal.matchCtx address ∉ [FullVal.cons head tail] := by simp
    rcases is with is | is
    all_goals
      rw [is] at funAt failed
      rw [show ∀ word, word = "hd" ∨ word = "tl" → callPrim 1 "erlang" word m n = .callBif m n by
        rintro word (rfl | rfl) <;> simp [callPrim]] at failed
    · have table : pureBif runtime.atomNames m n [FullVal.cons head tail].length = some .Hd := by
        unfold pureBif
        rw [modAt, funAt]
        simp [pureBifByName, pureUnaryByName]
      simp only [Prim.eval, Runtime.callBif_pure table, Runtime.bifArgs_of_no_ctx plain, inlineBifOutcome,
        hdOutcome] at failed
      cases failed
    · exact .inl rfl
    · have table : pureBif runtime.atomNames m n [FullVal.cons head tail].length = some .Tl := by
        unfold pureBif
        rw [modAt, funAt]
        simp [pureBifByName, pureUnaryByName]
      simp only [Prim.eval, Runtime.callBif_pure table, Runtime.bifArgs_of_no_ctx plain, inlineBifOutcome,
        tlOutcome] at failed
      cases failed
    · exact .inr rfl
  · -- `bit_size` and `byte_size`
    rw [tyIs] at kinds
    have kind : Kind 4 v := kinds 4 (show (16#16 : BitVec 16).getLsbD 4 = true by decide)
    obtain ⟨slice, vIs⟩ : ∃ slice, v = .bitstring slice := by
      cases v <;> first | exact ⟨_, rfl⟩ | (exfalso; simp [Kind] at kind)
    rw [vIs]
    have table : pureBif runtime.atomNames m n 1 = some .ByteSize ∨
        pureBif runtime.atomNames m n 1 = some .BitSize := by
      unfold pureBif
      rw [modAt, funAt]
      rcases is with is | is <;> rw [is] <;> simp [pureBifByName, pureUnaryByName]
    rw [show callPrim 1 "erlang" called m n = .callSizeBif m n by
      rcases is with is | is <;> rw [is] <;> simp [callPrim]]
    refine size_returns fun fits => ?_
    obtain ⟨size, ran⟩ := Prim.callSizeBif_bitstring (runtime := runtime) (process := process) (modAtom := m)
      (funAtom := n) table (slice := slice) rfl fits caller
    exact ⟨size, ran⟩
  · -- `round`, `trunc`, `ceil` and `floor`
    rw [tyIs] at kinds
    have number := number_of_kind (kinds 6 (show (64#16 : BitVec 16).getLsbD 6 = true by decide))
    rw [show callPrim 1 "erlang" called m n = .callSizeBif m n by
      rcases is with is | is | is | is <;> rw [is] <;> simp [callPrim]]
    refine size_returns fun fits => ?_
    have rounding : ∀ typed, pureTypedByName "erlang" called 1 = some typed →
        (typed = .round ∨ typed = .ceil ∨ typed = .floor) →
        ∃ size : Int, (Prim.callSizeBif m n).eval runtime caller process [v] = .values [.int size] process [] := by
      intro typed named rounds
      refine Prim.callSizeBif_rounding ?_ rounds number fits caller
      unfold pureTyped
      rw [modAt, funAt]
      exact named
    rcases is with is | is | is | is
    · exact rounding .round (by rw [is]; simp [pureTypedByName]) (.inl rfl)
    · refine Prim.callSizeBif_trunc ?_ number fits caller
      unfold pureBif
      rw [modAt, funAt, is]
      simp [pureBifByName, pureUnaryByName]
    · exact rounding .ceil (by rw [is]; simp [pureTypedByName]) (.inr (.inl rfl))
    · exact rounding .floor (by rw [is]; simp [pureTypedByName]) (.inr (.inr rfl))

/-- **A marked call returns.** -/
theorem marked_returns {runtime : Runtime World} (names : runtime.atomNames = real.link.names) :
    MarkedReturns runtime real := marked_of_calls names calls_return

/-- **Every state the folded source reaches from a clean entry at an exported function has typed registers**, for a
program of `ProgramShape` on a runtime with the link's atom names: `typed_reachable` with both premises proved. -/
theorem typed_of_shape {runtime : Runtime World} (shape : LiftFamilySites.ProgramShape real.beam)
    (names : runtime.atomNames = real.link.names) {entry s : State World} (clean : LiftCleanEntry.CleanEntry entry)
    {f a pc : Nat} (exported : real.folded.tables.exports entry.frame.point.modAtom f a = .function pc)
    (starts : entry.frame.point.pc = pc)
    (reached : BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable
      (resumeStep (LiftGuard.sourceStep runtime real.folded)) entry s) :
    BeamcProofs.Sim.BeamToSsa.LiftHeldRegs.StateHeld (Held real) s :=
  typed_reachable ⟨shape.toPlainBytecode, shape.ranges⟩ (marked_returns names) clean exported starts reached

end BeamcProofs.Top.LiftMarkedBif
