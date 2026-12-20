import BeamcProofs.Sim.BeamToSsa.LiftRelocData

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok cast_usize)
open BeamcProofs.Opt.Extracted

private theorem prepared_cons_bounds {state : FnLift} {input : LiftInput}
    (children : LiftLiteralArena.ChildrenWithin input.lits.val)
    {cur head tail : U32} (inside : cur.val < input.lits.val.length)
    (fetched : FnLift.literal_cons state input cur = ok (some (head, tail))) :
    head.val < input.lits.val.length ∧ tail.val < input.lits.val.length := by
  have fits : (UScalar.cast .Usize cur).val < input.lits.val.length := by
    simpa only [cast_usize] using inside
  have inSlice : UScalar.cast .Usize cur < Slice.len input.lits := by simpa using fits
  let node := input.lits.val[(UScalar.cast .Usize cur).val]
  have lookup : FnLift.lit state input cur = ok node := by
    simp only [FnLift.lit, lift, bind_ok, inSlice, ite_true, Slice.index_usize,
      Slice.getElem?_Usize_eq, List.getElem?_eq_getElem fits, node]
    rfl
  have member : node ∈ input.lits.val := List.getElem_mem fits
  unfold FnLift.literal_cons at fetched
  rw [lookup, bind_ok] at fetched
  generalize node = stored at fetched member
  cases stored
  case Cons =>
    have shape := Result.ok_injective fetched
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj shape)
    exact ⟨children _ member _ (by simp [LiftLiteralArena.literalChildren]),
      children _ member _ (by simp [LiftLiteralArena.literalChildren])⟩
  all_goals cases Result.ok_injective fetched

/-- Bit syntax flag decoding preserves the flags read from a closed prepared
pool, including when the flag operand is a literal reference to a list. -/
theorem prepared_bs_flags_relocated {base : U32} {state moved : FnLift} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc) (sameAtoms : input.atoms = shiftedInput.atoms)
    (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    {operand : beam.BeamArg} {pos : Usize} {flags movedFlags : U32}
    (run : FnLift.bs_flags state input operand pos = ok (.Ok flags))
    (movedRun : FnLift.bs_flags moved shiftedInput operand pos = ok (.Ok movedFlags)) : movedFlags = flags := by
  obtain ⟨_, prefixEq⟩ := pool.suffix
  exact bitstring_flags_relocated sameContext sameAtoms prefixEq
    (fun key root found => pool.baseEq ▸ prepared key root found) (fun _ _ _ => prepared_cons_bounds pool.children) run movedRun

private def readBitOperand (state : FnLift) (input : LiftInput) (args : Slice beam.BeamArg)
    (slot index : Usize) : LiftResult ssa.ValId := do
  let arg ← Slice.index_usize args slot
  FnLift.read state input arg index

private theorem read_bit_operand_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (args : Slice beam.BeamArg) (slot index : Usize) :
    RelocatingStep base delta (fun s => readBitOperand s input args slot index)
      (fun s => readBitOperand s shiftedInput args slot index) :=
  relocating_bind (Slice.index_usize args slot) fun arg => relocating_read sameContext prepared arg index

private def emitBitPrimitive (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (dest : Option Usize) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId)
    (index : Usize) : LiftResult Unit :=
  match dest with
  | some slot => primitiveWrite state input operands slot op args edge index
  | none => do
    let after ← FnLift.prim0 state op args edge
    ok (.Ok (), after)

private theorem emit_bit_primitive_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (operands : Slice beam.BeamArg) (dest : Option Usize) (op : ssa.PrimOp)
    (args : alloc.vec.Vec ssa.ValId) (edge : Option ssa.BlockId) (index : Usize) :
    RelocatingStep base delta (fun s => emitBitPrimitive s input operands dest op args edge index)
      (fun s => emitBitPrimitive s shiftedInput operands dest op args edge index) := by
  cases dest with
  | some slot => exact primitive_write_relocates operands slot op args edge index
  | none =>
    exact relocating_state (left := fun s => FnLift.prim0 s op args edge)
      (right := fun s => FnLift.prim0 s op args edge) prim0_relocated (done_step_relocates ())

/-- Whether a size operand is a literal default size reads only the module's atom table (and
its error, the module's name): it does not depend on the lift state, and relocation keeps the
module. -/
private theorem default_size_flag_eq {input shiftedInput : LiftInput} (sameCode : input.m = shiftedInput.m)
    (state moved : FnLift) (arg : beam.BeamArg) (default : Option Str) (index : Usize) :
    FnLift.bs_default_size_flag state input arg default index =
      FnLift.bs_default_size_flag moved shiftedInput arg default index := by
  unfold FnLift.bs_default_size_flag FnLift.atom_name FnLift.err
  rw [sameCode]

private theorem atom_name_eq {input shiftedInput : LiftInput} (sameCode : input.m = shiftedInput.m)
    (state moved : FnLift) (arg : beam.BeamArg) :
    FnLift.atom_name state input arg = FnLift.atom_name moved shiftedInput arg := by
  unfold FnLift.atom_name
  rw [sameCode]

private theorem default_size_flag_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (default : Option Str) (index : Usize) :
    RelocatingStep base delta
      (fun s => checkedStep (FnLift.bs_default_size_flag s input arg default index) s)
      (fun s => checkedStep (FnLift.bs_default_size_flag s shiftedInput arg default index) s) := by
  apply relocating_checked
  intro source shifted _ _ _ run movedRun
  rw [← default_size_flag_eq sameCode source shifted arg default index, run] at movedRun
  exact core.result.Result.Ok.inj (Result.ok_injective movedRun).symm

private def bitFieldEnd (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : ssa.BsKind) (unitArg : Option Usize) (flagArg : Usize) (dest : Option Usize)
    (sizeFlag : Option U32) (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    LiftResult Unit := do
  let failure ← Slice.index_usize operands 0#usize
  continueLift (FnLift.fail_edge state input failure index) fun edge ready => do
    let unit ← match unitArg with
      | none => ok 0#u32
      | some slot => do
        let arg ← Slice.index_usize operands slot
        let unit ← BeamcCore.Lift.ssa.lift.uval arg
        ok (UScalar.cast .U32 unit)
    let flag ← Slice.index_usize operands flagArg
    continueLift (checkedStep (FnLift.bs_flags ready input flag index) ready) fun flags ready => do
      let flags ← match sizeFlag with
        | none => ok flags
        | some sizeFlag => ok (flags ||| sizeFlag)
      let op := if dest.isSome then ssa.PrimOp.BsGet kind unit flags else .BsSkip kind unit flags
      emitBitPrimitive ready input operands dest op args edge index

private theorem bit_field_end_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (kind : ssa.BsKind) (unitArg : Option Usize)
    (flagArg : Usize) (dest : Option Usize) (sizeFlag : Option U32)
    (args : alloc.vec.Vec ssa.ValId) (index : Usize) :
    RelocatingStep base delta
      (fun s => bitFieldEnd s input operands kind unitArg flagArg dest sizeFlag args index)
      (fun s => bitFieldEnd s shiftedInput operands kind unitArg flagArg dest sizeFlag args index) := by
  unfold bitFieldEnd
  apply relocating_bind; intro failure
  apply relocating_continue (relocating_fail sameCode failure index); intro edge
  apply relocating_bind; intro unit
  apply relocating_bind; intro flag
  apply relocating_continue (relocating_checked fun {source _ _ _} _ decoded movedDecoded =>
    prepared_bs_flags_relocated sameContext sameAtoms pool (prepared source) decoded movedDecoded)
  intro flags source shifted _ _ _ _ paired run movedRun
  obtain ⟨full, combined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨movedFull, movedCombined, movedRun⟩ := (bind_eq_ok _ _ _).mp movedRun
  have fullEq : movedFull = full := by
    cases sizeFlag <;> exact Result.ok_injective (movedCombined.symm.trans combined)
  subst movedFull
  let op := if dest.isSome then ssa.PrimOp.BsGet kind unit full else .BsSkip kind unit full
  exact emit_bit_primitive_relocates operands dest op args edge index paired run movedRun

/-- A fixed-width field once its size operand is read: the default-size flag first (`lift.rs`,
`bs_default_size_flag`: only `skip_bits2`'s literal `all` sets it, any other literal `all` /
`undefined` is a compile error), then the context and the size. -/
private def fixedBitBody (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : ssa.BsKind) (get : Bool) (sizeArg : beam.BeamArg) (index : Usize) : LiftResult Unit :=
  continueLift (checkedStep (FnLift.bs_default_size_flag state input sizeArg
      (if get then none else some (toStr "all")) index) state) fun sizeFlag ready =>
    continueLift (readBitOperand ready input operands 1#usize index) fun ctx ready =>
      continueLift (FnLift.read ready input sizeArg index) fun size ready =>
        bitFieldEnd ready input operands kind (some (if get then 4#usize else 3#usize))
          (if get then 5#usize else 4#usize) (if get then some 6#usize else none) (some sizeFlag)
          (twoValues ctx size) index

private def fixedBitField (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : ssa.BsKind) (get : Bool) (index : Usize) : LiftResult Unit := do
  let sizeArg ← Slice.index_usize operands (if get then 3#usize else 2#usize)
  fixedBitBody state input operands kind get sizeArg index

private theorem fixed_bit_body_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (kind : ssa.BsKind) (get : Bool) (sizeArg : beam.BeamArg)
    (index : Usize) :
    RelocatingStep base delta (fun s => fixedBitBody s input operands kind get sizeArg index)
      (fun s => fixedBitBody s shiftedInput operands kind get sizeArg index) := by
  unfold fixedBitBody
  apply relocating_continue (default_size_flag_relocates sameCode sizeArg _ index)
  intro sizeFlag
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 1#usize index)
  intro ctx
  apply relocating_continue (relocating_read sameContext prepared sizeArg index)
  intro size
  exact bit_field_end_relocates sameCode sameContext sameAtoms pool prepared operands kind _ _ _
    (some sizeFlag) (twoValues ctx size) index

private theorem fixed_bit_field_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (kind : ssa.BsKind) (get : Bool) (index : Usize) :
    RelocatingStep base delta (fun s => fixedBitField s input operands kind get index)
      (fun s => fixedBitField s shiftedInput operands kind get index) := by
  unfold fixedBitField
  apply relocating_bind; intro sizeArg
  exact fixed_bit_body_relocates sameCode sameContext sameAtoms pool prepared operands kind get sizeArg index

private theorem bit_test_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (op : ssa.PrimOp) (args : alloc.vec.Vec ssa.ValId)
    (label : U32) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.test s input op args label index)
      (fun s => FnLift.test s shiftedInput op args label index) := by
  intro _ _ _ _ ⟨⟩ ⟨⟩ paired run movedRun
  obtain ⟨⟨_, _⟩, prim, branch⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedPrim, movedBranch⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, aligned⟩ := prim1_relocated paired prim movedPrim
  exact ⟨rfl, branch_on_relocated aligned sameCode branch movedBranch⟩

private theorem relocating_ite {base delta : U32} (condition : Prop) [Decidable condition]
    {yes movedYes no movedNo : FnLift → LiftResult α}
    (taken : RelocatingStep base delta yes movedYes)
    (skipped : RelocatingStep base delta no movedNo) :
    RelocatingStep base delta (fun s => if condition then yes s else no s)
      (fun s => if condition then movedYes s else movedNo s) := by
  by_cases test : condition
  · simpa only [ite_eq_left test] using taken
  · simpa only [ite_eq_right test] using skipped

/-- `bs_get_binary2` with the literal size `all` (`lift_bs_get_binary_all`): a unit test when
the unit is above one, then the rest of the binary (`BsGetTail`). -/
private def binaryAll (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit :=
  continueLift (readBitOperand state input operands 1#usize index) fun ctx ready => do
    let unitArg ← Slice.index_usize operands 4#usize
    let unit ← BeamcCore.Lift.ssa.lift.uval unitArg
    if UScalar.cast .U32 unit > 1#u32 then do
      let failArg ← Slice.index_usize operands 0#usize
      let label ← BeamcCore.Lift.ssa.lift.label_of failArg
      continueLift (FnLift.test ready input (.BsTestUnit (UScalar.cast .U32 unit)) (oneValue ctx) label index)
        fun _ ready => primitiveWrite ready input operands 6#usize .BsGetTail (oneValue ctx) none index
    else
      primitiveWrite ready input operands 6#usize .BsGetTail (oneValue ctx) none index

private theorem binary_all_eq (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) :
    FnLift.lift_bs_get_binary_all state input operands index = binaryAll state input operands index := by
  unfold FnLift.lift_bs_get_binary_all
  simp only [binaryAll, readBitOperand, primitiveWrite, writeResult, writeOperand, continueLift,
    oneValue, Std.bind_assoc, lift, bind_ok]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

private theorem binary_all_model_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => binaryAll s input operands index)
      (fun s => binaryAll s shiftedInput operands index) := by
  unfold binaryAll
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 1#usize index)
  intro ctx
  apply relocating_bind; intro unitArg
  apply relocating_bind; intro unit
  apply relocating_ite
  · apply relocating_bind; intro failArg
    apply relocating_bind; intro label
    exact relocating_continue (bit_test_relocates sameCode _ (oneValue ctx) label index)
      (fun _ => primitive_write_relocates operands 6#usize _ _ none index)
  · exact primitive_write_relocates operands 6#usize _ _ none index

private theorem binary_all_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.lift_bs_get_binary_all s input operands index)
      (fun s => FnLift.lift_bs_get_binary_all s shiftedInput operands index) := by
  intro _ _ _ _ _ _ paired run movedRun
  dsimp only at run movedRun
  rw [binary_all_eq] at run movedRun
  exact binary_all_model_relocates sameCode sameContext prepared operands index paired run movedRun

/-- `bs_get_binary2`: the literal size `all` takes the rest of the binary, any other size is a
fixed-width field (whose literal `undefined` is a compile error). -/
private def binaryBitField (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit := do
  let sizeArg ← Slice.index_usize operands 3#usize
  let sizeName ← FnLift.atom_name state input sizeArg
  let all ← Str.Insts.CoreCmpPartialEqStr.eq sizeName (toStr "all")
  if all then
    continueLift (FnLift.lift_bs_get_binary_all state input operands index) fun _ done => ok (.Ok (), done)
  else
    fixedBitBody state input operands .Binary true sizeArg index

private theorem binary_bit_field_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => binaryBitField s input operands index)
      (fun s => binaryBitField s shiftedInput operands index) := by
  intro source shifted _ _ _ _ paired run movedRun
  dsimp only at run movedRun
  unfold binaryBitField at run movedRun
  obtain ⟨sizeArg, sized, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [sized, bind_ok] at movedRun
  obtain ⟨sizeName, named, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [← atom_name_eq sameCode source shifted sizeArg, named, bind_ok] at movedRun
  obtain ⟨all, compared, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [compared, bind_ok] at movedRun
  by_cases literalAll : all = true
  · rw [if_pos literalAll] at run movedRun
    exact relocating_continue (binary_all_relocates sameCode sameContext prepared operands index)
      (fun _ => done_step_relocates ()) paired run movedRun
  · rw [if_neg literalAll] at run movedRun
    exact fixed_bit_body_relocates sameCode sameContext sameAtoms pool prepared operands .Binary true sizeArg
      index paired run movedRun

private def utfBitField (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (kind : ssa.BsKind) (get : Bool) (index : Usize) : LiftResult Unit :=
  continueLift (readBitOperand state input operands 1#usize index) fun ctx ready =>
    bitFieldEnd ready input operands kind none 3#usize (if get then some 4#usize else none) none (oneValue ctx) index

private theorem utf_bit_field_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (kind : ssa.BsKind) (get : Bool) (index : Usize) :
    RelocatingStep base delta (fun s => utfBitField s input operands kind get index)
      (fun s => utfBitField s shiftedInput operands kind get index) := by
  unfold utfBitField
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 1#usize index)
  intro ctx
  exact bit_field_end_relocates sameCode sameContext sameAtoms pool prepared operands kind none 3#usize _
    none (oneValue ctx) index

private def startWithValue (state : FnLift) (input : LiftInput) (failure dest : beam.BeamArg)
    (value : ssa.ValId) (index : Usize) : LiftResult Unit :=
  let emitWith (edge : Option ssa.BlockId) (next : FnLift) : LiftResult Unit := do
    let (dst, ready) ← FnLift.prim1 next .BsStartMatch (oneValue value) .Term edge
    writeOperand ready input dest dst index
  match failure with
  | .Label _ => continueLift (FnLift.fail_edge state input failure index) emitWith
  | .LiteralInt _ | .BigInt _ | .Atom _ | .XReg _ | .YReg _ | .FReg _ | .LiteralRef _
  | .FloatBits _ | .List _ | .AllocList _ | .TypedReg _ _ _ | .Unsigned _ | .Nil | .Char _ =>
    emitWith none state

private theorem start_with_value_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (failure dest : beam.BeamArg) (value : ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => startWithValue s input failure dest value index)
      (fun s => startWithValue s shiftedInput failure dest value index) := by
  have emitPair (edge : Option ssa.BlockId) :
      RelocatingStep base delta (fun s => do
        let (dst, ready) ← FnLift.prim1 s .BsStartMatch (oneValue value) .Term edge
        writeOperand ready input dest dst index)
        (fun s => do
          let (dst, ready) ← FnLift.prim1 s .BsStartMatch (oneValue value) .Term edge
          writeOperand ready shiftedInput dest dst index) :=
    relocating_fresh (fresh := fun s => FnLift.prim1 s .BsStartMatch (oneValue value) .Term edge)
      prim1_relocated (fun dst => write_operand_relocates dest dst index)
  cases failure
  case Label label =>
    intro _ _ _ _ _ _ paired run movedRun
    exact relocating_continue (relocating_fail sameCode (.Label label) index) emitPair paired run movedRun
  all_goals
    intro _ _ _ _ _ _ paired run movedRun
    exact emitPair none paired run movedRun

private def startBitOperands (operands : Slice beam.BeamArg) (withLive : Bool) :
    Result (beam.BeamArg × beam.BeamArg × beam.BeamArg) := do
  let failure ← Slice.index_usize operands 0#usize
  let source ← Slice.index_usize operands (if withLive then 2#usize else 1#usize)
  let dest ← Slice.index_usize operands 3#usize
  ok (failure, source, dest)

private def startBitMatch (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (withLive : Bool) (index : Usize) : LiftResult Unit := do
  let (failure, source, dest) ← startBitOperands operands withLive
  continueLift (FnLift.read state input source index) fun value ready =>
    startWithValue ready input failure dest value index

private theorem start_bit_match_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (withLive : Bool) (index : Usize) :
    RelocatingStep base delta (fun s => startBitMatch s input operands withLive index)
      (fun s => startBitMatch s shiftedInput operands withLive index) := by
  unfold startBitMatch
  apply relocating_bind; rintro ⟨failure, source, dest⟩
  apply relocating_continue (relocating_read sameContext prepared source index); intro value
  exact start_with_value_relocates sameCode failure dest value index

private def getBitPosition (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (tail : Bool) (index : Usize) : LiftResult Unit :=
  continueLift (readBitOperand state input operands 0#usize index) fun ctx ready =>
    let op := if tail then ssa.PrimOp.BsGetTail else .BsGetPosition
    primitiveWrite ready input operands 1#usize op (oneValue ctx) none index

private theorem get_bit_position_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (tail : Bool) (index : Usize) :
    RelocatingStep base delta (fun s => getBitPosition s input operands tail index)
      (fun s => getBitPosition s shiftedInput operands tail index) := by
  unfold getBitPosition
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 0#usize index)
  intro ctx
  exact primitive_write_relocates operands 1#usize _ (oneValue ctx) none index

private def setBitPosition (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit :=
  continueLift (readBitOperand state input operands 0#usize index) fun ctx ready =>
    continueLift (readBitOperand ready input operands 1#usize index) fun pos ready =>
      emitBitPrimitive ready input operands none .BsSetPosition (twoValues ctx pos) none index

private theorem set_bit_position_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => setBitPosition s input operands index)
      (fun s => setBitPosition s shiftedInput operands index) := by
  unfold setBitPosition
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 0#usize index)
  intro ctx
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 1#usize index)
  intro pos
  exact emit_bit_primitive_relocates operands none .BsSetPosition (twoValues ctx pos) none index

private theorem finish_bit_test_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : Slice beam.BeamArg)
    (op : ssa.PrimOp) (ctx : ssa.ValId) (index : Usize) :
    RelocatingStep base delta (fun s => finishGuard s input operands index op (oneValue ctx))
      (fun s => finishGuard s shiftedInput operands index op (oneValue ctx)) := by
  intro _ _ _ _ ⟨⟩ ⟨⟩ paired run movedRun
  exact ⟨rfl, finish_guard_relocated paired sameCode run movedRun⟩

private def testBitSize (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (unit : Bool) (index : Usize) : LiftResult Unit :=
  continueLift (readBitOperand state input operands 1#usize index) fun ctx ready => do
    let countArg ← Slice.index_usize operands 2#usize
    let count ← BeamcCore.Lift.ssa.lift.uval countArg
    let op := if unit then ssa.PrimOp.BsTestUnit (UScalar.cast .U32 count) else .BsTestTail count
    finishGuard ready input operands index op (oneValue ctx)

private theorem test_bit_size_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (unit : Bool) (index : Usize) :
    RelocatingStep base delta (fun s => testBitSize s input operands unit index)
      (fun s => testBitSize s shiftedInput operands unit index) := by
  unfold testBitSize
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 1#usize index)
  intro ctx
  apply relocating_bind; intro countArg
  apply relocating_bind; intro count
  exact finish_bit_test_relocates sameCode operands _ ctx index

private def testStringBytes (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (ctx : ssa.ValId) (bits : U64) (off nbytes : Usize) (index : Usize) : LiftResult Unit := do
  let length := alloc.vec.Vec.len input.m.strings
  if off > length then do
    let error ← FnLift.err state input (toStr "bs_match_string outside the string table") index
    ok (.Err error, state)
  else
    let available ← length - off
    if nbytes > available then do
      let error ← FnLift.err state input (toStr "bs_match_string outside the string table") index
      ok (.Err error, state)
    else
      let stop ← off + nbytes
      let source ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        input.m.strings { start := off, «end» := stop }
      let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 source
      finishGuard state input operands index (.BsMatchString bits bytes) (oneValue ctx)

private theorem test_string_bytes_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : Slice beam.BeamArg)
    (ctx : ssa.ValId) (bits : U64) (off nbytes : Usize) (index : Usize) :
    RelocatingStep base delta (fun s => testStringBytes s input operands ctx bits off nbytes index)
      (fun s => testStringBytes s shiftedInput operands ctx bits off nbytes index) := by
  intro _ _ _ _ _ _ paired run movedRun
  have strings := congrArg beam.BeamModule.strings sameCode
  simp only [testStringBytes, ← strings] at run movedRun
  by_cases offset : off > alloc.vec.Vec.len input.m.strings
  · simp only [ite_eq_left offset] at run
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective impossible)).1
  · simp only [ite_eq_right offset] at run movedRun
    obtain ⟨available, subtracted, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [subtracted, bind_ok] at movedRun
    by_cases size : nbytes > available
    · simp only [ite_eq_left size] at run
      obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
      cases (Prod.mk.inj (Result.ok_injective impossible)).1
    · simp only [ite_eq_right size] at run movedRun
      obtain ⟨_, limit, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [limit, bind_ok] at movedRun
      obtain ⟨_, slice, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [slice, bind_ok] at movedRun
      obtain ⟨bytes, copied, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [copied, bind_ok] at movedRun
      exact finish_bit_test_relocates sameCode operands (.BsMatchString bits bytes) ctx index paired run movedRun

private def testBitString (state : FnLift) (input : LiftInput) (operands : Slice beam.BeamArg)
    (index : Usize) : LiftResult Unit :=
  continueLift (readBitOperand state input operands 1#usize index) fun ctx ready => do
    let bitsArg ← Slice.index_usize operands 2#usize
    let bits ← BeamcCore.Lift.ssa.lift.uval bitsArg
    let offsetArg ← Slice.index_usize operands 3#usize
    let off ← BeamcCore.Lift.ssa.lift.uval offsetArg
    let nbytes ← core.num.U64.div_ceil bits 8#u64
    testStringBytes ready input operands ctx bits (UScalar.cast .Usize off) (UScalar.cast .Usize nbytes) index

private theorem test_bit_string_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => testBitString s input operands index)
      (fun s => testBitString s shiftedInput operands index) := by
  unfold testBitString
  apply relocating_continue (read_bit_operand_relocates sameContext prepared operands 1#usize index)
  intro ctx
  apply relocating_bind; intro bitsArg
  apply relocating_bind; intro bits
  apply relocating_bind; intro offsetArg
  apply relocating_bind; intro off
  apply relocating_bind; intro nbytes
  exact test_string_bytes_relocates sameCode operands ctx bits (UScalar.cast .Usize off) (UScalar.cast .Usize nbytes) index

inductive FixedBitKind where
  | integer
  | float
  | binary

private def fixedBsKind : FixedBitKind → ssa.BsKind
  | .integer => .Integer
  | .float => .Float
  | .binary => .Binary

inductive UtfBitKind where
  | utf8
  | utf16
  | utf32

private def utfBsKind : UtfBitKind → ssa.BsKind
  | .utf8 => .Utf8
  | .utf16 => .Utf16
  | .utf32 => .Utf32

/-- The bitstring dispatcher cases that do not iterate over commands or segments. -/
inductive BitstringOpcode where
  | start (withLive : Bool)
  | getPosition (tail : Bool)
  | setPosition
  | testSize (unit : Bool)
  | matchString
  | getFixed (kind : FixedBitKind)
  | skipBits
  | utf (get : Bool) (kind : UtfBitKind)

def bitstringOpcode : BitstringOpcode → U16
  | .start withLive => if withLive then 170#u16 else 166#u16
  | .getPosition tail => if tail then 165#u16 else 167#u16
  | .setPosition => 168#u16
  | .testSize unit => if unit then 131#u16 else 121#u16
  | .matchString => 132#u16
  | .getFixed .integer => 117#u16
  | .getFixed .float => 118#u16
  | .getFixed .binary => 119#u16
  | .skipBits => 120#u16
  | .utf get .utf8 => if get then 138#u16 else 139#u16
  | .utf get .utf16 => if get then 140#u16 else 141#u16
  | .utf get .utf32 => if get then 142#u16 else 143#u16

private def bitstringBody (kind : BitstringOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) : LiftResult Unit :=
  match kind with
  | .start withLive => startBitMatch state input operands withLive index
  | .getPosition tail => getBitPosition state input operands tail index
  | .setPosition => setBitPosition state input operands index
  | .testSize unit => testBitSize state input operands unit index
  | .matchString => testBitString state input operands index
  | .getFixed .binary => binaryBitField state input operands index
  | .getFixed kind => fixedBitField state input operands (fixedBsKind kind) true index
  | .skipBits => fixedBitField state input operands .Integer false index
  | .utf get kind => utfBitField state input operands (utfBsKind kind) get index

private theorem bitstring_body_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (operands : Slice beam.BeamArg) (index : Usize) (kind : BitstringOpcode) :
    RelocatingStep base delta (fun s => bitstringBody kind s input operands index)
      (fun s => bitstringBody kind s shiftedInput operands index) := by
  cases kind with
  | start withLive => exact start_bit_match_relocates sameCode sameContext prepared operands withLive index
  | getPosition tail => exact get_bit_position_relocates sameContext prepared operands tail index
  | setPosition => exact set_bit_position_relocates sameContext prepared operands index
  | testSize unit => exact test_bit_size_relocates sameCode sameContext prepared operands unit index
  | matchString => exact test_bit_string_relocates sameCode sameContext prepared operands index
  | getFixed kind =>
    cases kind with
    | binary => exact binary_bit_field_relocates sameCode sameContext sameAtoms pool prepared operands index
    | integer =>
      exact fixed_bit_field_relocates sameCode sameContext sameAtoms pool prepared operands .Integer true index
    | float =>
      exact fixed_bit_field_relocates sameCode sameContext sameAtoms pool prepared operands .Float true index
  | skipBits =>
    exact fixed_bit_field_relocates sameCode sameContext sameAtoms pool prepared operands .Integer false index
  | utf get kind =>
    exact utf_bit_field_relocates sameCode sameContext sameAtoms pool prepared operands (utfBsKind kind) get index

set_option maxHeartbeats 800000 in
private theorem bitstring_family_eq (kind : BitstringOpcode) (state : FnLift) (input : LiftInput)
    (operands : Slice beam.BeamArg) (index : Usize) :
    FnLift.lift_bitstring state input operands (bitstringOpcode kind) index =
      bitstringBody kind state input operands index := by
  cases kind <;> (try cases ‹Bool›) <;> (try cases ‹FixedBitKind›) <;> (try cases ‹UtfBitKind›)
  all_goals
    simp only [bitstringOpcode, Bool.false_eq_true, ite_false, ite_true]
    unfold FnLift.lift_bitstring
    beamc_lift_reduce_head
    try change Std.bind (ok (_ : ssa.BsKind)) _ = _
    simp only [bitstringBody, fixedBsKind, utfBsKind, startBitMatch, startBitOperands, startWithValue,
      getBitPosition, setBitPosition, testBitSize, testBitString, testStringBytes, fixedBitField, utfBitField,
      binaryBitField, fixedBitBody,
      readBitOperand, bitFieldEnd, emitBitPrimitive, primitiveWrite, writeResult, writeOperand, finishGuard,
      continueLift, checkedStep, uncurry_apply_pair, oneValue, twoValues, Option.isSome, Bool.false_eq_true, ite_true, ite_false,
      Std.bind_assoc, lift, bind_ok,
      BeamcCore.Lift.beam.opcodes.OP_BS_START_MATCH3, BeamcCore.Lift.beam.opcodes.OP_BS_GET_POSITION,
      ite_eq_right (by decide : (170#u16) ≠ 166#u16), ite_eq_right (by decide : (165#u16) ≠ 167#u16)]
    -- `bs_get_binary2` picks its kind with a `match` on the opcode under the size test: the
    -- arms for the other opcodes split off with an impossible opcode equation.
    repeat' first
      | rfl
      | contradiction
      | (exfalso; revert ‹_ = _›; decide)
      | simp only [bind_ok]
      | (apply bind_cont_congr; intro value)
      | split


set_option maxHeartbeats 500000 in
private theorem bitstring_dispatch_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {kind : BitstringOpcode} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = bitstringOpcode kind)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    bitstringBody kind state input ins.args.deref index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_bitstring state input ins.args.deref (bitstringOpcode kind) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    cases kind <;> (try cases ‹Bool›) <;> (try cases ‹FixedBitKind›) <;> (try cases ‹UtfBitKind›)
    all_goals
      rw [FnLift.lift_instr, indexed, bind_ok, opcode]
      dsimp only [bitstringOpcode, Bool.false_eq_true, ite_true, ite_false]
      beamc_lift_reduce_head
      unfold continueLift
      repeat' first
        | rfl
        | (apply bind_cont_congr; intro value)
        | split
  rw [dispatch, bitstring_family_eq] at run
  obtain ⟨⟨⟩, _, lowered, finished⟩ := lift_continue_success run
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨lowered, (core.result.Result.Ok.inj width).symm⟩

/-- Pairs the real bitstring instructions with fixed operand layouts. The
prepared arena bounds cover flag lists, and matching failure paths keep
the same label arguments and register writes. -/
theorem bitstring_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {kind : BitstringOpcode}
    {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = bitstringOpcode kind)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨lowered, rfl⟩ := bitstring_dispatch_parts found opcode run
  obtain ⟨movedLowered, rfl⟩ := bitstring_dispatch_parts (sameCode ▸ found) opcode movedRun
  exact ⟨rfl, (bitstring_body_relocates sameCode sameContext sameAtoms pool prepared ins.args.deref index kind
    paired lowered movedLowered).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
