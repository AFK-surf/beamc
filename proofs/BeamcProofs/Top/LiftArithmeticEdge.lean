import BeamcProofs.Top.LiftArithmeticSite
import BeamcProofs.Top.LiftBifTable

/-! # `erlang:'+'/2`, `'-'/2`, `'*'/2` with a failure edge (G4 `arith`, opcodes 11 and 125)

With a failure edge the lifter emits the call of the BIF, not the arithmetic row. The decoder reads the
instruction as `.add`, `.sub` or `.mul`, which runs as that call does (`runs_as_call`, `Runtime.callBif_arith`), so
the sites are those of a BIF call: the label's trampoline (`bif_trampoline_site`) for a nonzero label, the caught
call (`bif_caught_site`) for label 0 under a handler. `arithmetic_opcode` closes the two opcodes.

* `call_not_total`: the type analysis never marks these calls total, so the edge is there.
* `call_builtin`: the linked program calls them as builtins (`R-RT-BIFTABLE`).
-/

namespace BeamcProofs.Top.LiftArithmeticEdge

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.LiftControl (arithmeticName arithmeticPrim)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftDataSites
open BeamcProofs.Top.LiftDataOpcodes (placed_reference placed_dispatch)
open BeamcProofs.Top.LiftArithmeticSite
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open private str_test from BeamcProofs.Sim.BeamToSsa.LiftBinaryFlags

set_option maxHeartbeats 2000000

/-! ## The analysis does not mark the call total -/

private theorem bytes_is_map_key : (toStr "is_map_key").val = beamc_core.utf8Bytes "is_map_key" := by
  first | rfl | decide +kernel

/-- `bif_operand_type` gives a two-argument call an operand type only for `is_map_key`. -/
theorem operand_type_none {self : FnLift} {input : LiftInput} {index : U64} {args : Slice beam.BeamArg}
    {o : Option (U32 × U16)} {e : beam.ImportEntry} {text : String}
    (entryAt : input.m.imports.val[(UScalar.cast .Usize index).val]? = some e)
    (named : input.m.atoms.val[e.fun_atom.val]? = some text) (other : text ≠ "is_map_key")
    (two : args.val.length = 2)
    (run : FnLift.bif_operand_type self input (.Unsigned index) args = ok o) : o = none := by
  unfold FnLift.bif_operand_type at run
  simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok, lift] at run
  obtain ⟨o', got, run⟩ := (bind_eq_ok _ _ _).mp run
  have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice beam.ImportEntry)
      (alloc.vec.Vec.deref input.m.imports) (UScalar.cast .Usize index) = ok (some e) := by
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, BeamcProofs.Ssa.deref_val]
    rw [entryAt]
  obtain rfl : o' = some e := Result.ok_injective (got.symm.trans look)
  rw [show core.option.Option.Insts.CoreOpsTry_traitTry.branch (some e) = ok (.Continue e) from rfl,
    bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨foreign, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases foreign with
  | true =>
    rw [if_pos rfl] at run
    exact (Result.ok_injective run).symm
  | false =>
    rw [if_neg Bool.false_ne_true] at run
    obtain ⟨found, foundAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨view, viewOf, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, foundIs⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ foundAt
    have foundEq : found = text := by
      have at_ := List.getElem?_eq_getElem inside
      rw [← foundIs, BeamcProofs.Ssa.cast_usize, named] at at_
      exact (Option.some.inj at_).symm
    rw [foundEq] at viewOf
    have viewVal : view.val = beamc_core.utf8Bytes text := by
      unfold alloc.string.String.as_str alloc.string.String.Insts.CoreOpsDerefDerefStr.deref at viewOf
      split at viewOf
      · rw [← Result.ok_injective viewOf, Slice.from_val]
      · simp at viewOf
    have len : Slice.len args = 2#usize := UScalar.eq_of_val_eq (by simp [two])
    have notOne : ¬ Slice.len args = 1#usize := by rw [len]; scalar_tac
    rw [if_neg notOne, if_pos len] at run
    rw [str_test viewVal bytes_is_map_key, bind_ok, decide_eq_false other] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    exact (Result.ok_injective run).symm

private theorem vec_range_length {v : alloc.vec.Vec beam.BeamArg} {a b : Usize} {s : Slice beam.BeamArg}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg) v
      { start := a, «end» := b } = ok s) : s.val.length = b.val - a.val := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index] at run
  have sliceVal : (alloc.vec.Vec.slice v).val = v.val := rfl
  split at run
  · rename_i bounds
    have bound : b.val ≤ v.val.length := by
      have := bounds.2
      simpa [Slice.length, sliceVal] using this
    have value : s.val = (v.val.drop a.val).take (b.val - a.val) := by
      rw [← Result.ok_injective run]
      simp [List.slice, sliceVal]
    rw [value, List.length_take, List.length_drop]
    omega
  · simp at run

/-- The operand type `effect_of` computes for a two-argument call: the import is the argument before `start`, the
operands run from `start` to the last argument. -/
private theorem effect_type_none {self : FnLift} {input : LiftInput} {args : alloc.vec.Vec beam.BeamArg}
    {start before last : Usize} {imported : beam.BeamArg} {operands : Slice beam.BeamArg}
    {o : Option (U32 × U16)} {index : U64} {e : beam.ImportEntry} {text : String}
    (prior : start - 1#usize = ok before)
    (importAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) args before = ok imported)
    (final : alloc.vec.Vec.len args - 1#usize = ok last)
    (range : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice beam.BeamArg) args
      { start := start, «end» := last } = ok operands)
    (typed : FnLift.bif_operand_type self input imported operands = ok o)
    (one : 1 ≤ start.val) (width : args.val.length = start.val + 3)
    (named : args.val[start.val - 1]? = some (.Unsigned index))
    (entryAt : input.m.imports.val[(UScalar.cast .Usize index).val]? = some e)
    (textAt : input.m.atoms.val[e.fun_atom.val]? = some text) (other : text ≠ "is_map_key") : o = none := by
  obtain ⟨z, zRun, zVal⟩ := BeamcProofs.usub_ok start 1#usize (by simpa using one)
  rw [prior] at zRun
  obtain rfl := Result.ok_injective zRun
  have lenVal : (alloc.vec.Vec.len args).val = start.val + 3 := by simp [width]
  obtain ⟨w, wRun, wVal⟩ := BeamcProofs.usub_ok (alloc.vec.Vec.len args) 1#usize (by rw [lenVal]; simp)
  rw [final] at wRun
  obtain rfl := Result.ok_injective wRun
  have beforeIs : before.val = start.val - 1 := by simpa using zVal
  have lastIs : last.val = start.val + 2 := by
    rw [lenVal] at wVal
    simpa using wVal
  obtain ⟨inside, importedIs⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ importAt
  have at_ := List.getElem?_eq_getElem inside
  rw [← importedIs, beforeIs, named] at at_
  obtain rfl := Option.some.inj at_
  exact operand_type_none entryAt textAt other (by rw [vec_range_length range, lastIs]; omega) typed

/-- **`effect_of` of a two-argument BIF call that is not `is_map_key` records no operand type.** -/
theorem effect_untyped {self : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} (gc : Bool)
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = if gc then 125#u16 else 11#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of self input j = ok (.Ok e0))
    {fail live a b c : beam.BeamArg} {index : U64} (shape : ins.args.val = bifArgs gc fail live (.Unsigned index) a b c)
    {e : beam.ImportEntry} {text : String}
    (entryAt : input.m.imports.val[(UScalar.cast .Usize index).val]? = some e)
    (textAt : input.m.atoms.val[e.fun_atom.val]? = some text) (other : text ≠ "is_map_key") :
    e0.bif_type = none := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases gc with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at opcode
    simp only [bifArgs, Bool.false_eq_true, ↓reduceIte] at shape
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨start, startIs, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, prior, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, importAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, final, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, range, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, typed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    reduce_at startIs
    obtain rfl := Result.ok_injective startIs
    have untyped : o = none := effect_type_none prior importAt final range typed (by simp) (by rw [shape]; simp)
      (by rw [shape]; simp) entryAt textAt other
    have kept := (LiftBifFields.Worker.def_arg _ _ _ _ defined).trans
      (LiftBifFields.Worker.effect_of_loop1 _ _ _ _ _ looped)
    exact (congrArg Prod.fst kept).trans untyped
  | true =>
    simp only [↓reduceIte] at opcode
    simp only [bifArgs, ↓reduceIte] at shape
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨start, startIs, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, prior, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, importAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, final, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, range, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, typed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    reduce_at startIs
    obtain rfl := Result.ok_injective startIs
    have untyped : o = none := effect_type_none prior importAt final range typed (by simp) (by rw [shape]; simp)
      (by rw [shape]; simp) entryAt textAt other
    have kept := (LiftBifFields.Worker.def_arg _ _ _ _ defined).trans
      (LiftBifFields.Worker.effect_of_loop4 _ _ _ _ _ looped)
    exact (congrArg Prod.fst kept).trans untyped

/-! ## The call -/

theorem arithmeticName_ne (kind : ssa.lift.ArithmeticOp) :
    arithmeticName kind ≠ "is_map_key" ∧ arithmeticName kind ≠ "apply" := by
  cases kind <;> simp [arithmeticName]

/-- The I64 operation of an arithmetic BIF. -/
def operation : ssa.lift.ArithmeticOp → I64Op
  | .Add => .add
  | .Sub => .sub
  | .Mul => .mul

/-- **The decoded primitive runs as the call of the BIF**: the same value or exception, no event, the process
unchanged. -/
theorem runs_as_call {World : Type} {runtime : Runtime World} {caller m n : Nat} {process : Process World}
    {kind : ssa.lift.ArithmeticOp} (x y : FullVal) (modName : runtime.atomNames[m]? = some "erlang")
    (funName : runtime.atomNames[n]? = some (arithmeticName kind)) :
    (arithmeticPrim kind).eval runtime caller process [x, y] =
      (Prim.callBif m n).eval runtime caller process [x, y] := by
  have named : pureArith runtime.atomNames m n [x, y].length = some (operation kind) := by
    unfold pureArith
    rw [modName, funName]
    cases kind <;> simp [pureArithByName, arithmeticName, operation]
  have call := Runtime.callBif_arith (process := process) (callerMod := caller) named
  rw [show arithmeticPrim kind = (operation kind).boxedPrim by cases kind <;> rfl, Prim.eval_boxedPrim_eq_arithBif]
  simp only [Prim.eval, call]

private theorem row_found (kind : ssa.lift.ArithmeticOp) :
    LiftBifSearch.rowFound ("erlang", arithmeticName kind, 2) = true := by
  cases kind <;> decide +kernel

/-- **The linked program calls `erlang`'s `+`, `-` and `*` as builtins.** -/
theorem call_builtin {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (bifs : LiftVisibleExports.OtpBifTableN real.link real.link.names) {m n : Nat} {kind : ssa.lift.ArithmeticOp}
    (modName : real.link.names[m]? = some "erlang") (funName : real.link.names[n]? = some (arithmeticName kind)) :
    lifted.tables.exports m n 2 = .builtin := by
  obtain ⟨-, -, -, _, _, arity, modBytes, funBytes, arityIs, isBif⟩ := LiftBifSearch.rowFound_spec (row_found kind)
  have builtin := LiftBifTable.exports_builtin setting bifs modName funName modBytes funBytes isBif
    (fun both => (arithmeticName_ne kind).2 both.2)
  rw [arityIs] at builtin
  exact builtin

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- The import entry the front end resolved, as the lifter reads it. -/
theorem import_entry {s t : Frame} (site : FramePlacement core s t) {index : U64} {m n k : Nat} {text : String}
    (imported : site.context.import index.val = some (m, n, k)) (named : site.context.link.names[n]? = some text) :
    ∃ e, site.lifted.input.m.imports.val[(UScalar.cast .Usize index).val]? = some e ∧
      site.lifted.input.m.atoms.val[e.fun_atom.val]? = some text := by
  simp only [Frontend.Context.import, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at imported
  obtain ⟨e, eAt, _, _, _, funIs, rfl, rfl, _⟩ := imported
  rw [site.sameModule] at eAt funIs
  obtain ⟨found, foundAt, foundNamed⟩ := Frontend.atomId_resolves funIs
  obtain rfl := Option.some.inj (foundNamed.symm.trans named)
  refine ⟨e, ?_, foundAt⟩
  rw [LiftF0Import.cast_index (List.getElem?_eq_some_iff.mp eAt).1]
  exact eAt

/-- **The analysis never marks a placed two-argument BIF call total** unless it is `is_map_key`. -/
theorem call_not_total (gc : Bool)
    (p : PlacedAt runtime core real lifted folded entry s t (if gc then 125 else 11) instruction)
    {fail live a b c : beam.BeamArg} {index : U64} {m n k : Nat} {text : String}
    (shape : p.ins.args.val = bifArgs gc fail live (.Unsigned index) a b c)
    (imported : p.site.context.import index.val = some (m, n, k))
    (named : p.site.context.link.names[n]? = some text) (other : text ≠ "is_map_key") :
    ∀ e, FnLift.eff p.site.state p.site.bytecode = ok e → e.bif_total = false := by
  intro e read
  obtain ⟨st0, entered⟩ := placementEntered core p.site
  obtain ⟨fin, layout, _, _, same, rows, _⟩ :=
    LiftEdgeProduction.site_analysis p.site
      (p.site.bstart_width (p.shape.codeFits _ (placement_module_mem p.setting p.site))) entered p.stopAt
      (show p.site.bytecode.val ≤ p.stop.val by
        have : p.site.bytecode.val < p.stop.val := p.within
        omega)
  have effFin : FnLift.eff fin p.site.bytecode = FnLift.eff p.site.state p.site.bytecode := by
    have start : p.site.state.fi.start = fin.fi.start := congrArg (fun x => x.1) same
    have effs : p.site.state.effs = fin.effs := congrArg (fun x => x.2.1) same
    unfold FnLift.eff
    rw [start, effs]
  obtain ⟨e0, run0, _, _, _, _, _, typeIs, unmarked⟩ := rows p.site.bytecode e (effFin.trans read)
  obtain ⟨entry', entryAt, textAt⟩ := import_entry p.site imported named
  exact unmarked (typeIs.trans (effect_untyped gc p.found
    (LiftDataOpcodes.opcode_is p (by cases gc <;> rfl)) run0 shape entryAt textAt other))

/-! ## The opcodes -/

/-- **Opcodes 11 and 125 in the family `arith`**: `+`, `-` and `*` with any failure operand, under any handler. -/
theorem arithmetic_opcode (gc : Bool) : OpcodeSites .arith (if gc then 125 else 11) := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  have notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck := by
    rw [moves]; intro h; cases h
  obtain ⟨i, same, single, at_⟩ := placed_reference p family (by cases gc <;> decide)
  obtain ⟨fail, live, index, a, b, c, f, shape, failDec, low⟩ := bif2_decoded gc at_
  obtain ⟨kind, m, n, sa, sb, d, imported, modName, funName, aDec, bDec, dstDec, rfl⟩ :=
    arithmetic_decoded low (by rw [← same]; exact family)
  obtain ⟨label, rfl⟩ : ∃ label, fail = .Label label := by
    cases fail with
    | Label label => exact ⟨label, rfl⟩
    | _ => simp [Frontend.Context.failTarget] at failDec
  have failAt : p.ins.args.val[0]? = some (.Label label) := by
    rw [shape]; cases gc <;> rfl
  by_cases clear : label = 0#u32 ∧ s.frame.handlers = []
  · obtain ⟨rfl, clear⟩ := clear
    exact (arithmetic_outcome gc p family failAt clear notStuck).continuing
  -- the lifter's operands
  obtain ⟨skip, after, dispatch⟩ := placed_dispatch p
  have opcode : p.ins.opcode = if gc then 125#u16 else 11#u16 :=
    LiftDataOpcodes.opcode_is p (by cases gc <;> rfl)
  have namedOp : LiftLiteral.NamedBifOpcode p.ins.opcode := by
    rw [opcode]
    cases gc
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
  obtain ⟨_, failure, bifArg, operands, dst, split, _⟩ := LiftB0Bif.bif_dispatch p.found namedOp dispatch
  have split' := split
  have isGc : (p.ins.opcode = 124#u16 || p.ins.opcode = 125#u16 || p.ins.opcode = 152#u16) = gc := by
    rw [opcode]; cases gc <;> decide
  rw [isGc] at split'
  obtain ⟨rfl, rfl, operandsVal, rfl⟩ := operands_split gc (by rw [LiftB0Tuple.deref_val]; exact shape) split'
  have inArgs : ∀ arg ∈ operands.val, arg ∈ p.ins.args.val := by
    intro arg member
    rw [operandsVal] at member
    rw [shape]
    cases gc <;> simp only [bifArgs, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      at member ⊢ <;> tauto
  obtain ⟨reg, dstNames, rfl, dstRange, aliasFree⟩ := destination p dstDec (by
    rw [shape]; cases gc <;> simp [bifArgs])
  -- the operands' values
  have fetched := p.fetched.trans (congrArg some same)
  have stuck_of (none_ : [sa, sb].mapM (FullBeam.Src.read s.frame.regs) = none) : False := by
    refine notStuck ?_
    rw [LiftGuard.source_fetch_reference runtime folded s fetched]
    simp only [FullBeam.exec, none_]
  obtain ⟨x, y, hx, hy⟩ : ∃ x y, sa.read s.frame.regs = some x ∧ sb.read s.frame.regs = some y := by
    cases hx : sa.read s.frame.regs with
    | none => exact (stuck_of (by simp [hx])).elim
    | some x =>
      cases hy : sb.read s.frame.regs with
      | none => exact (stuck_of (by simp [hx, hy])).elim
      | some y => exact ⟨x, y, rfl, rfl⟩
  have srcsRead : [sa, sb].mapM (FullBeam.Src.read s.frame.regs) = some [x, y] := by simp [hx, hy]
  have sources : ∀ (i : Nat) (arg : beam.BeamArg), operands.val[i]? = some arg →
      ∃ src v, p.site.context.src arg = some src ∧ src.read s.frame.regs = some v ∧ [x, y][i]? = some v := by
    intro i arg at'
    rw [operandsVal] at at'
    match i, at' with
    | 0, at' =>
      obtain rfl := Option.some.inj at'
      exact ⟨sa, x, aDec, hx, rfl⟩
    | 1, at' =>
      obtain rfl := Option.some.inj at'
      exact ⟨sb, y, bDec, hy, rfl⟩
    | i + 2, at' => simp at at'
  have width : [x, y].length = operands.val.length := by rw [operandsVal]; rfl
  -- the call
  have contextNames : p.site.context.link.names = real.link.names := p.linkNames.trans real.linkNames.symm
  have partialCall := call_not_total gc p shape imported funName (arithmeticName_ne kind).1
  rw [contextNames] at modName funName
  have runs : (arithmeticPrim kind).eval runtime s.currentModule s.process [x, y] =
      (Prim.callBif m n).eval runtime s.currentModule s.process [x, y] :=
    runs_as_call x y (by rw [p.setting.atoms.names]; exact modName) (by rw [p.setting.atoms.names]; exact funName)
  have mfa : ∀ mg fg, FnLift.bif_mfa p.site.state p.site.lifted.input (.Unsigned index) p.site.bytecode =
      ok (.Ok (mg, fg)) → mg.val = m ∧ fg.val = n := fun _ _ run => mfa_import p.setting p.site run imported
  by_cases zero : label = 0#u32
  · -- under a handler: the caught call
    subst zero
    obtain rfl : none = f := Option.some.inj ((show p.site.context.failTarget (.Label 0#u32) = some none by
      simp [Frontend.Context.failTarget]).symm.trans failDec)
    cases handlers : s.frame.handlers with
    | nil => exact (clear ⟨rfl, handlers⟩).elim
    | cons handler outer =>
      rcases invoked : runtime.bifCall s.process s.currentModule m n [x, y] with ⟨outcome, world, trace⟩
      exact ⟨none, LiftB0BifCaught.bif_caught_site p.setting p.shape.codeFits p.site p.uncaught p.stopAt p.within
        p.found namedOp dstNames split p.linked (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree
        fetched sources srcsRead runs width mfa partialCall (p.next single)
        (call_builtin p.setting p.bifs modName funName)
        (Runtime.isApply_false_of_names p.setting.atoms.names (fun ⟨_, app, _⟩ =>
          (arithmeticName_ne kind).2 (Option.some.inj (funName.symm.trans app))))
        handlers invoked⟩
  · -- a label: its trampoline
    obtain ⟨pc, rfl, failPc⟩ : ∃ pc, f = some pc ∧ p.site.context.pc label.val = some pc := by
      have nonzero : label.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp only [Frontend.Context.failTarget, nonzero, ↓reduceIte, Option.map_eq_some_iff] at failDec
      obtain ⟨pc, at', rfl⟩ := failDec
      exact ⟨pc, rfl, at'⟩
    exact ⟨_, .placed p.site (LiftB0BifTrampoline.bif_trampoline_site edgeArgsRead p.setting p.shape.codeFits p.site
      p.stopAt p.within p.found namedOp dstNames split zero p.linked
      (fun arg member => p.inRange (inArgs arg member)) dstRange aliasFree fetched failPc sources srcsRead runs width
      mfa partialCall (p.next single)
      (LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
        (by rw [p.opcode]; cases gc <;> decide) (by rw [p.opcode]; cases gc <;> decide)
        (List.mem_of_getElem? failAt))
      p.agree.process)⟩

end BeamcProofs.Top.LiftArithmeticEdge
