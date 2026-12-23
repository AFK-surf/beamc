import BeamcProofs.Top.LiftTotalSize
import BeamcProofs.Top.LiftErlangAtom

/-! # The BIF calls (G4 `bif`, opcodes 9, 10, 11, 124, 125, 152 and 185)

`call_site`: a placed `bif1`-`bif3` or `gc_bif1`-`gc_bif3` that the front end reads as `.callBif`, with any operands,
any failure label and any handler, is a continuing site (`LiftB0BifCaught.bif_site`). It has two premises:

* `BifImports`: the import that a BIF instruction names is a BIF, and not `erlang:apply`. The bytecode validator
  compares the arity alone, so a program could name one of its own exports there. OTP's loader refuses such a module
  (`import %d not a BIF`). `check_narrow` does not check it yet, so `ProgramShape` does not have it.
* `LiftTypedStep.MarkedReturns`: a call that the type analysis marks total returns
  (`LiftMarkedBif.marked_returns`).

`bif0_opcode`: a placed `bif0`, with no premise. The front end reads it as `erlang:self/0` or `node/0` only. The lifter
gives it no failure edge, and the source is stuck where the runtime raises (`Prim.callTotalBif`).
-/

namespace BeamcProofs.Top.LiftBifCallSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.LiftControl (arithmeticName arithmeticPrim)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftSourceEnds (bifs)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftDataSites
open BeamcProofs.Top.LiftDataOpcodes (placed_dispatch single_lowered)
open BeamcProofs.Top.LiftArithmeticSite (mfa_import)
open BeamcProofs.Top.LiftMarkedBif (callPrim callPrim_cases startOf)
open BeamcProofs.Top.LiftOpcodeOrigin (InstrOrigin Origin lowered_origin)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private lowerSingle arithmetic from BeamcProofs.Frontend.DecodeInstructions
open private named_bif_operands select_bif_arithmetic from BeamcProofs.Sim.BeamToSsa.LiftLiteral
open private str_test from BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags
open private at_index sub_is add_is range_is arithmetic_some bytes_plus bytes_minus bytes_star
  from BeamcProofs.Top.LiftArithmeticSite

set_option maxHeartbeats 2000000

/-! ## The front end -/

/-- **A source instruction of the family `bif`** is the first of its lowering, and comes from a BIF opcode. -/
theorem bif_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beam.BeamInstr}
    {first : LiftGuard.SourceInstruction} {rest : List LiftGuard.SourceInstruction}
    (lowered : LiftGuard.lowerSource ctx pc ins = some (first :: rest)) (family : instrFamily first = .bif) :
    ∃ f l, first = .reference f ∧ Frontend.lowerInstruction ctx pc ins = some (f :: l) ∧
      rest = l.map .reference ∧ ins.opcode.val ∈ [9, 10, 11, 124, 125, 152, 185] := by
  cases first with
  | reference f =>
    obtain ⟨l, low, rfl⟩ := LiftFloatFamilySites.float_lowered lowered
    refine ⟨f, l, rfl, low, rfl, ?_⟩
    have origin := lowered_origin low (first := f) rfl
    cases f with
    | exec op a w fl =>
      cases op
      all_goals first
        | (exfalso; cases family; done)
        | exact List.mem_cons_of_mem _ origin
        | exact List.mem_cons.mpr (.inl origin)
    | _ => cases family
  | _ => cases family

/-- The arguments of a BIF instruction with operands: `gc_bif1`-`gc_bif3` have a live count. -/
def bifRow (gc : Bool) (fail live imported c : beam.BeamArg) (operands : List beam.BeamArg) :
    List beam.BeamArg :=
  if gc then fail :: live :: imported :: (operands ++ [c]) else fail :: imported :: (operands ++ [c])

/-- `bif3` (185) and `gc_bif3` (152). -/
theorem bif3_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (gc : Bool) (at_ : lowerSingle ctx pc (if gc then 152 else 185) args = some i) :
    ∃ fail live index x y z c f, args = bifRow gc fail live (.Unsigned index) c [x, y, z] ∧
      ctx.failTarget fail = some f ∧ Frontend.lowerBif ctx f index [x, y, z] c = some i := by
  cases gc with
  | false =>
    match args, at_ with
    | [fail, u, x, y, z, c], at_ =>
      cases u with
      | Unsigned index =>
        obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
          Frontend.lowerBif ctx f index [x, y, z] c) = some i from at_)
        exact ⟨fail, .Nil, index, x, y, z, c, f, rfl, hf, at_⟩
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, u], at_ => cases u <;> cases at_
    | [_, u, _], at_ => cases u <;> cases at_
    | [_, u, _, _], at_ => cases u <;> cases at_
    | [_, u, _, _, _], at_ => cases u <;> cases at_
    | _ :: u :: _ :: _ :: _ :: _ :: _ :: _, at_ => cases u <;> cases at_
  | true =>
    match args, at_ with
    | [fail, l, u, x, y, z, c], at_ =>
      cases l with
      | Unsigned live =>
        cases u with
        | Unsigned index =>
          obtain ⟨f, hf, at_⟩ := Option.bind_eq_some_iff.mp (show (ctx.failTarget fail).bind (fun f =>
            Frontend.lowerBif ctx f index [x, y, z] c) = some i from at_)
          exact ⟨fail, .Unsigned live, index, x, y, z, c, f, rfl, hf, at_⟩
        | _ => cases at_
      | _ => cases at_
    | [], at_ => cases at_
    | [_], at_ => cases at_
    | [_, l], at_ => cases l <;> cases at_
    | [_, l, u], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _, _], at_ => cases l <;> cases u <;> cases at_
    | [_, l, u, _, _, _], at_ => cases l <;> cases u <;> cases at_
    | _ :: l :: u :: _ :: _ :: _ :: _ :: _ :: _, at_ => cases l <;> cases u <;> cases at_

/-- **A decoded BIF instruction with operands**: its arguments, and the call of its import. -/
theorem call_row {ctx : Frontend.Context} {pc op : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (range : op = 10 ∨ op = 11 ∨ op = 185 ∨ op = 124 ∨ op = 125 ∨ op = 152)
    (at_ : lowerSingle ctx pc op args = some i) :
    ∃ gc fail live index operands c f, args = bifRow gc fail live (.Unsigned index) c operands ∧
      gc = (op == 124 || op == 125 || op == 152) ∧ args[startOf op - 1]? = some (.Unsigned index) ∧
      (operands.length = 1 ∨ operands.length = 2 ∨ operands.length = 3) ∧ ctx.failTarget fail = some f ∧
      Frontend.lowerBif ctx f index operands c = some i := by
  rcases range with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨fail, live, index, a, c, f, shape, failDec, low⟩ := LiftBitSizeSite.bif1_decoded false at_
    subst shape
    exact ⟨false, fail, live, index, [a], c, f, rfl, rfl, rfl, .inl rfl, failDec, low⟩
  · obtain ⟨fail, live, index, a, b, c, f, shape, failDec, low⟩ := LiftArithmeticSite.bif2_decoded false at_
    subst shape
    exact ⟨false, fail, live, index, [a, b], c, f, rfl, rfl, rfl, .inr (.inl rfl), failDec, low⟩
  · obtain ⟨fail, live, index, x, y, z, c, f, shape, failDec, low⟩ := bif3_decoded false at_
    subst shape
    exact ⟨false, fail, live, index, [x, y, z], c, f, rfl, rfl, rfl, .inr (.inr rfl), failDec, low⟩
  · obtain ⟨fail, live, index, a, c, f, shape, failDec, low⟩ := LiftBitSizeSite.bif1_decoded true at_
    subst shape
    exact ⟨true, fail, live, index, [a], c, f, rfl, rfl, rfl, .inl rfl, failDec, low⟩
  · obtain ⟨fail, live, index, a, b, c, f, shape, failDec, low⟩ := LiftArithmeticSite.bif2_decoded true at_
    subst shape
    exact ⟨true, fail, live, index, [a, b], c, f, rfl, rfl, rfl, .inr (.inl rfl), failDec, low⟩
  · obtain ⟨fail, live, index, x, y, z, c, f, shape, failDec, low⟩ := bif3_decoded true at_
    subst shape
    exact ⟨true, fail, live, index, [x, y, z], c, f, rfl, rfl, rfl, .inr (.inr rfl), failDec, low⟩

/-- **A BIF instruction of the family `bif`** decodes to `.callBif`; with two operands it is not `erlang`'s `+`, `-` or
`*`. -/
theorem call_decoded {ctx : Frontend.Context} {f : Option Nat} {index : U64} {args : List beam.BeamArg}
    {c : beam.BeamArg} {i : FullBeam.Instr} (low : Frontend.lowerBif ctx f index args c = some i)
    (family : instrFamily (.reference i) = .bif) :
    ∃ m n modName funName srcs d, ctx.import index.val = some (m, n, args.length) ∧
      ctx.link.names[m]? = some modName ∧ ctx.link.names[n]? = some funName ∧ args.mapM ctx.src = some srcs ∧
      Frontend.register c = some d ∧ i = .exec (.callBif m n) srcs [d] f ∧
      (args.length = 2 → arithmetic modName funName = none) := by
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
  obtain ⟨d, hd, low⟩ := Option.bind_eq_some_iff.mp low
  have iIs := (Option.some.inj low).symm
  rw [iIs] at family
  have family : primFamily (callPrim args.length modName funName m n) = .bif := family
  have call : callPrim args.length modName funName m n = .callBif m n := by
    rcases callPrim_cases args.length modName funName m n with is | is | is | is | is
    · exact is
    all_goals (rw [is] at family; cases family)
  refine ⟨m, n, modName, funName, srcs, d, imp, hm, hn, hs, hd, by rw [iIs, call], fun two => ?_⟩
  unfold LiftMarkedBif.callPrim at call
  rw [if_pos two] at call
  cases found : arithmetic modName funName with
  | none => rfl
  | some op =>
    rw [found] at call
    have opIs : op = .callBif m n := call
    obtain ⟨-, kind, -, same⟩ := arithmetic_some found
    rw [opIs] at same
    cases kind <;> cases same

/-- The decoder's `+`, `-` and `*` are the lifter's. -/
theorem not_arithmetic {funName : String} (other : arithmetic "erlang" funName = none)
    (kind : ssa.lift.ArithmeticOp) : funName ≠ arithmeticName kind := by
  intro same
  rw [same] at other
  have found : arithmetic "erlang" (arithmeticName kind) = some (arithmeticPrim kind) := by
    cases kind <;> first | rfl | decide +kernel | simp [arithmetic, arithmeticName, arithmeticPrim]
  rw [found] at other
  cases other

/-! ## The lifter -/

private theorem found_at {args row : List beam.BeamArg} {i : Nat} {y : beam.BeamArg} (shape : args = row)
    (found : row[i]? = some y) : args[i]? = some y := by
  rw [shape]
  exact found

private theorem last_at (operands : List beam.BeamArg) (c : beam.BeamArg) :
    (operands ++ [c])[operands.length]? = some c := by simp

private theorem first_take (operands : List beam.BeamArg) (c : beam.BeamArg) :
    (operands ++ [c]).take operands.length = operands := by simp

/-- The lifter's split of the arguments, for `k` operands. -/
private theorem row_split {args values : Slice beam.BeamArg} {failure bifArg dst : beam.BeamArg} (gc : Bool)
    {fail live imported c : beam.BeamArg} {operands : List beam.BeamArg} {k stop : Usize}
    (shape : args.val = bifRow gc fail live imported c operands) (many : operands.length = k.val)
    (stopIs : stop.val = k.val + if gc then 3 else 2)
    (run : named_bif_operands gc args = ok (failure, bifArg, values, dst)) :
    failure = fail ∧ bifArg = imported ∧ values.val = operands ∧ dst = c := by
  unfold named_bif_operands at run
  obtain ⟨n, count, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨failure', at0, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨bifArg', at1, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨stop', sum, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨values', range, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minus, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dst', atLast, run⟩ := (bind_eq_ok _ _ _).mp run
  have same := Result.ok_injective run
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same
  cases gc with
  | false =>
    simp only [bifRow, Bool.false_eq_true, ↓reduceIte] at shape count at1 sum range stopIs
    have width : args.val.length = k.val + 3 := by
      rw [shape]
      simp only [List.length_cons, List.length_append, List.length_nil, many] <;> omega
    have len : (Slice.len args).val = k.val + 3 := by simp [width]
    have nIs := sub_is (c := k) (by show 3 ≤ (Slice.len args).val; omega)
      (by show (Slice.len args).val - 3 = k.val; omega) count
    rw [nIs] at sum
    have stopEq := add_is (c := stop) (by show 2 + k.val = stop.val; omega) sum
    have lastEq := sub_is (c := stop) (by show 1 ≤ (Slice.len args).val; omega)
      (by show (Slice.len args).val - 1 = stop.val; omega) minus
    rw [stopEq] at range
    rw [lastEq] at atLast
    have stopAt : stop.val = operands.length + 2 := by omega
    refine ⟨at_index at0 (found_at shape rfl), at_index at1 (found_at shape rfl), ?_,
      at_index atLast (found_at shape ?_)⟩
    · rw [range_is range, shape, stopAt]
      show (operands ++ [c]).take (operands.length + 2 - 2) = operands
      rw [Nat.add_sub_cancel]
      exact first_take operands c
    · rw [stopAt]
      exact last_at operands c
  | true =>
    simp only [bifRow, ↓reduceIte] at shape count at1 sum range stopIs
    have width : args.val.length = k.val + 4 := by
      rw [shape]
      simp only [List.length_cons, List.length_append, List.length_nil, many] <;> omega
    have len : (Slice.len args).val = k.val + 4 := by simp [width]
    have nIs := sub_is (c := k) (by show 4 ≤ (Slice.len args).val; omega)
      (by show (Slice.len args).val - 4 = k.val; omega) count
    rw [nIs] at sum
    have stopEq := add_is (c := stop) (by show 3 + k.val = stop.val; omega) sum
    have lastEq := sub_is (c := stop) (by show 1 ≤ (Slice.len args).val; omega)
      (by show (Slice.len args).val - 1 = stop.val; omega) minus
    rw [stopEq] at range
    rw [lastEq] at atLast
    have stopAt : stop.val = operands.length + 3 := by omega
    refine ⟨at_index at0 (found_at shape rfl), at_index at1 (found_at shape rfl), ?_,
      at_index atLast (found_at shape ?_)⟩
    · rw [range_is range, shape, stopAt]
      show (operands ++ [c]).take (operands.length + 3 - 3) = operands
      rw [Nat.add_sub_cancel]
      exact first_take operands c
    · rw [stopAt]
      exact last_at operands c

/-- **The lifter's split of the arguments.** -/
theorem operands_split {args values : Slice beam.BeamArg} {failure bifArg dst : beam.BeamArg} (gc : Bool)
    {fail live imported c : beam.BeamArg} {operands : List beam.BeamArg}
    (shape : args.val = bifRow gc fail live imported c operands)
    (many : operands.length = 1 ∨ operands.length = 2 ∨ operands.length = 3)
    (run : named_bif_operands gc args = ok (failure, bifArg, values, dst)) :
    failure = fail ∧ bifArg = imported ∧ values.val = operands ∧ dst = c := by
  cases gc with
  | false =>
    rcases many with one | two | three
    · exact row_split false (k := 1#usize) (stop := 3#usize) shape one rfl run
    · exact row_split false (k := 2#usize) (stop := 4#usize) shape two rfl run
    · exact row_split false (k := 3#usize) (stop := 5#usize) shape three rfl run
  | true =>
    rcases many with one | two | three
    · exact row_split true (k := 1#usize) (stop := 4#usize) shape one rfl run
    · exact row_split true (k := 2#usize) (stop := 5#usize) shape two rfl run
    · exact row_split true (k := 3#usize) (stop := 6#usize) shape three rfl run

/-- The lifter's test for `gc_bif1`-`gc_bif3`. -/
theorem gc_flag {o : U16} {op : Nat} (is : o.val = op) :
    (o = 124#u16 || o = 125#u16 || o = 152#u16) = (op == 124 || op == 125 || op == 152) := by
  have each : ∀ c : U16, decide (o = c) = (op == c.val) := by
    intro c
    rw [← is]
    by_cases same : o = c
    · simp [same]
    · have other : o.val ≠ c.val := fun e => same (UScalar.eq_of_val_eq e)
      simp [same, other]
  have all : (o = 124#u16 || o = 125#u16 || o = 152#u16) =
      (op == (124#u16 : U16).val || op == (125#u16 : U16).val || op == (152#u16 : U16).val) := by
    rw [each 124#u16, each 125#u16, each 152#u16]
  exact all

/-- **The lifter makes no arithmetic choice** for a call that is not of `erlang`'s `+`, `-` or `*`. -/
theorem select_call {state ready : FnLift} {input : LiftInput} {m f erlang : U32} {args : alloc.vec.Vec ssa.ValId}
    {edge : Option ssa.BlockId} {chosen : Option ssa.lift.ArithmeticOp} {funText : String}
    (erlangAt : input.extra.val[0]? = some erlang) (named : input.atoms.val[f.val]? = some funText)
    (other : args.val.length = 2 → m = erlang → ∀ kind, funText ≠ arithmeticName kind)
    (run : select_bif_arithmetic state input m f args edge = ok (ready, chosen)) : chosen = none := by
  cases edge with
  | some old => exact LiftB0Bif.select_with_edge run
  | none =>
    unfold select_bif_arithmetic at run
    have noEdge : core.option.Option.is_none (none : Option ssa.BlockId) = true := rfl
    rw [if_pos noEdge] at run
    by_cases two : alloc.vec.Vec.len args = 2#usize
    swap
    · rw [if_neg two] at run
      exact (Prod.mk.inj (Result.ok_injective run)).2.symm
    have wide : args.val.length = 2 := by
      have value := congrArg UScalar.val two
      simpa using value
    have first : Array.index_usize input.extra BeamcCore.Lift.ssa.program.XA_ERLANG = ok erlang := by
      unfold BeamcCore.Lift.ssa.program.XA_ERLANG Array.index_usize
      rw [Std.Array.getElem?_Usize_eq, show (0#usize : Usize).val = 0 from rfl, erlangAt]
    rw [if_pos two, first, bind_ok] at run
    by_cases same : m = erlang
    swap
    · rw [if_neg same] at run
      exact (Prod.mk.inj (Result.ok_injective run)).2.symm
    rw [if_pos same] at run
    simp only [bind_ok, lift] at run
    obtain ⟨atom, atomAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, atomIs⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atomAt
    obtain ⟨text, deref, run⟩ := (bind_eq_ok _ _ _).mp run
    have nameIs : atom = funText := by
      have e : input.atoms.val[(UScalar.cast .Usize f).val]? = some funText := by
        rw [BeamcProofs.Ssa.cast_usize]; exact named
      rw [List.getElem?_eq_getElem inside, ← atomIs] at e
      exact Option.some.inj e
    rw [nameIs] at deref
    have textVal : text.val = beamc_core.utf8Bytes funText := by
      unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at deref
      split at deref
      · rw [← Result.ok_injective deref, Slice.from_val]
      · simp at deref
    have kinds := other wide same
    have plus : decide (funText = "+") = false := decide_eq_false (kinds .Add)
    have minus : decide (funText = "-") = false := decide_eq_false (kinds .Sub)
    have star : decide (funText = "*") = false := decide_eq_false (kinds .Mul)
    simp only [str_test textVal bytes_plus, str_test textVal bytes_minus, str_test textVal bytes_star, plus, minus,
      star, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    exact (Prod.mk.inj (Result.ok_injective run)).2.symm

/-! ## The import -/

/-- **The import named by a BIF instruction with operands is a BIF**, and not `erlang:apply`. -/
def BifImports (prog : BeamcCore.Lift.beam.BeamProgram) : Prop :=
  ∀ m ∈ prog.modules.val, ∀ ins ∈ m.code.val, ins.opcode.val ∈ bifs →
    ∀ (index : U64) (e : beam.ImportEntry) (modText funText : String),
      ins.args.val[startOf ins.opcode.val - 1]? = some (.Unsigned index) → m.imports.val[index.val]? = some e →
      m.atoms.val[e.mod_atom.val]? = some modText → m.atoms.val[e.fun_atom.val]? = some funText →
      ∃ modView funView, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref modText = ok modView ∧
        alloc.string.String.Insts.CoreOpsDerefDerefStr.deref funText = ok funView ∧
        BeamcCore.Lift.ssa.bifs.resolves_to_bif modView funView e.arity = ok true ∧
        ¬ (modText = "erlang" ∧ funText = "apply")

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- **The linked program calls the import of a placed BIF instruction as a builtin.** -/
theorem import_builtin (imports : BifImports real.beam)
    (p : PlacedAt runtime core real lifted folded entry s t op instruction) (isBif : op ∈ bifs) {index : U64}
    {m n k : Nat} {modText funText : String}
    (importAt : p.ins.args.val[startOf op - 1]? = some (.Unsigned index))
    (imported : p.site.context.import index.val = some (m, n, k))
    (modName : p.site.context.link.names[m]? = some modText)
    (funName : p.site.context.link.names[n]? = some funText) :
    lifted.tables.exports m n k = .builtin ∧ ¬ (modText = "erlang" ∧ funText = "apply") := by
  simp only [Frontend.Context.import, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at imported
  obtain ⟨e, eAt, m', modIs, n', funIs, mIs, nIs, kIs⟩ := imported
  rw [p.site.sameModule] at eAt modIs funIs
  obtain ⟨modText', modAt, modNamed⟩ := Frontend.atomId_resolves modIs
  obtain ⟨funText', funAt, funNamed⟩ := Frontend.atomId_resolves funIs
  rw [mIs] at modNamed
  rw [nIs] at funNamed
  rw [Option.some.inj (modNamed.symm.trans modName)] at modAt
  rw [Option.some.inj (funNamed.symm.trans funName)] at funAt
  obtain ⟨modView, funView, modBytes, funBytes, resolves, notApply⟩ :=
    imports _ (placement_module_mem p.setting p.site) p.ins (List.mem_of_getElem? p.found)
      (by rw [p.opcode]; exact isBif) index e modText funText (by rw [p.opcode]; exact importAt) eAt modAt funAt
  have contextNames : p.site.context.link.names = real.link.names := p.linkNames.trans real.linkNames.symm
  rw [contextNames] at modName funName
  have builtin := LiftBifTable.exports_builtin p.setting p.bifs modName funName modBytes funBytes resolves notApply
  rw [kIs] at builtin
  exact ⟨builtin, notApply⟩

/-! ## The site -/

/-- **G4 for a BIF call with operands**: every placed instruction of the family `bif` but `bif0` that is not stuck is a
continuing site. -/
theorem call_site (imports : BifImports real.beam) (marked : LiftTypedStep.MarkedReturns runtime real)
    (p : PlacedAt runtime core real lifted folded entry s t op instruction) (operandCall : op ≠ 9)
    (family : instrFamily instruction = .bif) (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ∃ width, ContinuingSite runtime folded lifted core s t width := by
  obtain ⟨i, rest, same, low, restEq, inside⟩ := bif_lowered p.lowered family
  rw [p.opcode] at inside
  have range : op = 10 ∨ op = 11 ∨ op = 185 ∨ op = 124 ∨ op = 125 ∨ op = 152 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    omega
  have isBif : op ∈ bifs := by
    simp only [bifs, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have opcode := p.opcode
  obtain ⟨i', at_, shape⟩ := single_lowered (by omega) (by omega) low
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  have single : p.rest = [] := restEq
  rw [p.opcode] at at_
  obtain ⟨gc, fail, live, index, operands, c, f, shape, gcIs, importAt, many, failDec, low⟩ := call_row range at_
  obtain ⟨m, n, modText, funText, srcs, d, imported, modName, funName, srcsDec, dstDec, rfl, notArith⟩ :=
    call_decoded low (by rw [← same]; exact family)
  obtain ⟨label, rfl, failCase⟩ := LiftRecordFamilySites.failTarget_cases failDec
  have failIn : .Label label ∈ p.ins.args.val := by
    rw [shape]; cases gc <;> simp [bifRow]
  -- the lifter's operands
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  have namedOp : LiftLiteral.NamedBifOpcode p.ins.opcode := by
    unfold LiftLiteral.NamedBifOpcode
    rcases range with is | is | is | is | is | is
    · exact .inl (UScalar.eq_of_val_eq (opcode.trans is))
    · exact .inr (.inl (UScalar.eq_of_val_eq (opcode.trans is)))
    · exact .inr (.inr (.inl (UScalar.eq_of_val_eq (opcode.trans is))))
    · exact .inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (opcode.trans is)))))
    · exact .inr (.inr (.inr (.inr (.inl (UScalar.eq_of_val_eq (opcode.trans is))))))
    · exact .inr (.inr (.inr (.inr (.inr (UScalar.eq_of_val_eq (opcode.trans is))))))
  obtain ⟨_, failure, bifArg, items, dst, split, _⟩ := LiftB0Bif.bif_dispatch p.found namedOp dispatch
  have split' := split
  rw [gc_flag opcode, ← gcIs] at split'
  obtain ⟨rfl, rfl, itemsVal, rfl⟩ :=
    operands_split gc (by rw [LiftB0Tuple.deref_val]; exact shape) many split'
  have inArgs : ∀ arg ∈ items.val, arg ∈ p.ins.args.val := by
    intro arg member
    rw [itemsVal] at member
    rw [shape]
    cases gc <;> simp [bifRow, member]
  obtain ⟨reg, dstNames, rfl, dstRange, aliasFree⟩ := destination p dstDec (by
    rw [shape]; cases gc <;> simp [bifRow])
  -- the operands' values
  have fetched := p.fetched.trans (congrArg some same)
  obtain ⟨values, srcsRead⟩ := LiftExecOutcome.exec_reads_run fetched notStuck
  have decodedRel := List.mapM_eq_some_iff_forall₂.mp srcsDec
  have readRel := List.mapM_eq_some_iff_forall₂.mp srcsRead
  have sources : ∀ (i : Nat) (arg : beam.BeamArg), items.val[i]? = some arg →
      ∃ src v, p.site.context.src arg = some src ∧ src.read s.frame.regs = some v ∧ values[i]? = some v := by
    intro i arg argAt
    rw [itemsVal] at argAt
    obtain ⟨src, srcAt, decoded⟩ := LiftHopGeneric.forall₂_getElem? decodedRel argAt
    obtain ⟨v, valueAt, read⟩ := LiftHopGeneric.forall₂_getElem? readRel srcAt
    exact ⟨src, v, decoded, read, valueAt⟩
  have valuesLen : values.length = operands.length := (decodedRel.length_eq.trans readRel.length_eq).symm
  have width : values.length = items.val.length := by rw [itemsVal]; exact valuesLen
  -- the call
  obtain ⟨builtin, notApply⟩ := import_builtin imports p isBif importAt imported modName funName
  rw [← valuesLen] at builtin
  have mfa : ∀ mg fg, FnLift.bif_mfa p.site.state p.site.lifted.input (.Unsigned index) p.site.bytecode =
      ok (.Ok (mg, fg)) → mg.val = m ∧ fg.val = n := fun _ _ run => mfa_import p.setting p.site run imported
  have plain : ∀ st ready chosen (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (mg fg : U32),
      args.val.length = items.val.length → mg.val = m → fg.val = n →
      select_bif_arithmetic st p.site.lifted.input mg fg args edge = ok (ready, chosen) → chosen = none := by
    intro st ready chosen args edge mg fg long mIs fIs run
    obtain ⟨names, nodup, erlang, erlangAt, erlangNamed⟩ := LiftErlangAtom.placed_tables p.setting p.site
    have modAt := modName
    have funAt := funName
    rw [names, ← mIs] at modAt
    rw [names, ← fIs] at funAt
    refine select_call erlangAt funAt (fun two isErlang => ?_) run
    have text := (LiftErlangAtom.is_erlang nodup erlangNamed modAt).mp isErlang
    have none' := notArith (by rw [← itemsVal, ← long]; exact two)
    rw [text] at none'
    exact not_arithmetic none'
  have notApplied : runtime.isApply m n values.length = false := by
    have contextNames : p.site.context.link.names = real.link.names := p.linkNames.trans real.linkNames.symm
    rw [contextNames] at modName funName
    exact Runtime.isApply_false_of_names p.setting.atoms.names (fun ⟨erl, app, _⟩ =>
      notApply ⟨Option.some.inj (modName.symm.trans erl), Option.some.inj (funName.symm.trans app)⟩)
  rcases invoked : runtime.bifCall s.process s.currentModule m n values with ⟨outcome, world, trace⟩
  refine LiftB0BifCaught.bif_site edgeArgsRead p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within p.found
    namedOp dstNames split p.linked (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree fetched
    ⟨?_, ?_⟩ sources srcsRead width mfa plain (p.next single) builtin notApplied ?_ p.agree.process invoked ?_
  · intro zero
    rcases failCase with ⟨_, is⟩ | ⟨nonzero, _⟩
    · exact is
    · exact absurd zero nonzero
  · intro nonzero
    rcases failCase with ⟨zero, _⟩ | ⟨_, found⟩
    · exact absurd zero nonzero
    · exact found
  · intro _
    exact LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found (by omega)
      (by omega) failIn
  · -- a marked call returns
    intro e row total exc raised
    rw [raised] at invoked
    refine LiftTotalSize.placed_marked p marked (by omega) (by omega) same srcsRead row total exc
      { s.process with world } trace ?_
    simp only [Prim.eval, Runtime.callBif_of_bifStep invoked]

/-! ## `bif0` -/

theorem bif0_decoded {ctx : Frontend.Context} {pc : Nat} {args : List beam.BeamArg} {i : FullBeam.Instr}
    (at_ : lowerSingle ctx pc 9 args = some i) :
    ∃ index c, args = [.Unsigned index, c] ∧ Frontend.lowerBif0 ctx index c = some i := by
  match args, at_ with
  | [u, c], at_ =>
    cases u with
    | Unsigned index => exact ⟨index, c, rfl, at_⟩
    | _ => cases at_
  | [], at_ => cases at_
  | [u], at_ => cases u <;> cases at_
  | u :: _ :: _ :: _, at_ => cases u <;> cases at_

/-- `bif0` calls `erlang:self/0` or `erlang:node/0`. -/
theorem bif0_fields {ctx : Frontend.Context} {index : U64} {c : beam.BeamArg} {i : FullBeam.Instr}
    (low : Frontend.lowerBif0 ctx index c = some i) :
    ∃ m n callee d, ctx.import index.val = some (m, n, 0) ∧ ctx.link.names[m]? = some "erlang" ∧
      ctx.link.names[n]? = some callee ∧ (callee = "self" ∨ callee = "node") ∧ Frontend.register c = some d ∧
      i = .exec (.callTotalBif m n) [] [d] none := by
  unfold Frontend.lowerBif0 at low
  obtain ⟨⟨m, n, arity⟩, imp, low⟩ := Option.bind_eq_some_iff.mp low
  dsimp only at low
  obtain ⟨modName, hm, low⟩ := Option.bind_eq_some_iff.mp low
  obtain ⟨funName, hn, low⟩ := Option.bind_eq_some_iff.mp low
  split at low
  · rename_i named
    obtain ⟨d, hd, last⟩ := Option.bind_eq_some_iff.mp low
    obtain ⟨rfl, rfl, called⟩ := named
    exact ⟨m, n, funName, d, imp, hm, hn, called, hd, (Option.some.inj last).symm⟩
  · cases low

/-- **G4 for `bif0`** (9). -/
theorem bif0_opcode : OpcodeRuns .bif 9 := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨i, rest, same, low, restEq, -⟩ := bif_lowered p.lowered family
  have opcode := p.opcode
  obtain ⟨i', at_, shape⟩ := single_lowered (by omega) (by omega) low
  obtain ⟨rfl, rfl⟩ := List.cons.inj shape
  have single : p.rest = [] := restEq
  rw [opcode] at at_
  obtain ⟨index, c, args, decoded⟩ := bif0_decoded at_
  obtain ⟨m, n, callee, d, imported, modName, funName, called, dstDec, rfl⟩ := bif0_fields decoded
  obtain ⟨reg, dstNames, rfl, dstRange, aliasFree⟩ := destination p dstDec (by rw [args]; simp)
  have fetched := p.fetched.trans (congrArg some same)
  have contextNames : p.site.context.link.names = real.link.names := p.linkNames.trans real.linkNames.symm
  rw [contextNames] at modName funName
  -- the call returns: the source is not stuck
  have returns : (Prim.callTotalBif m n).eval runtime s.currentModule s.process [] ≠ .malformed := by
    intro malformed
    refine notStuck ?_
    have srcs : ([] : List FullBeam.Src).mapM (FullBeam.Src.read s.frame.regs) = some [] := rfl
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp only [FullBeam.exec, srcs, malformed]
  obtain ⟨value, returned, -⟩ := Prim.callTotalBif_returned returns
  rcases invoked : runtime.bifCall s.process s.currentModule m n [] with ⟨outcome, world, trace⟩
  rw [invoked] at returned
  obtain rfl : outcome = .returned value := returned
  -- the linked program calls a builtin
  have row : LiftBifSearch.rowFound ("erlang", callee, 0) = true := by
    rcases called with rfl | rfl <;> decide +kernel
  obtain ⟨-, -, notApply, _, _, arity, modBytes, funBytes, arityIs, isBif⟩ := LiftBifSearch.rowFound_spec row
  have builtin := LiftBifTable.exports_builtin p.setting p.bifs modName funName modBytes funBytes isBif notApply
  rw [arityIs] at builtin
  exact LiftB0BifCaught.bif0_site p.setting p.site p.stopAt p.within p.found (UScalar.eq_of_val_eq opcode) dstNames
    (by rw [args]; rfl) (by rw [args]; rfl) dstRange aliasFree fetched
    (fun _ _ run => mfa_import p.setting p.site run imported) (p.next single) builtin invoked

end BeamcProofs.Top.LiftBifCallSite
