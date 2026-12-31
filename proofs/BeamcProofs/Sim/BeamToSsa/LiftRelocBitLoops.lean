import BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

namespace BeamcProofs.Sim.BeamToSsa.LiftLiteral

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Escape (loop_success)

private theorem atom_name_eq (state moved : FnLift) {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) :
    FnLift.atom_name state input arg = FnLift.atom_name moved shiftedInput arg := by
  cases arg <;> simp only [FnLift.atom_name, sameCode]

private theorem unsigned_operand_eq (state moved : FnLift) {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (index : Usize) :
    FnLift.uarg state input arg index = FnLift.uarg moved shiftedInput arg index := by
  cases arg <;> simp only [FnLift.uarg, FnLift.err, sameCode]

private theorem unsigned32_operand_eq (state moved : FnLift) {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (index : Usize) :
    FnLift.uarg32 state input arg index = FnLift.uarg32 moved shiftedInput arg index := by
  unfold FnLift.uarg32
  rw [unsigned_operand_eq state moved sameCode arg index]
  simp only [FnLift.err, sameCode]

/-- Whether a size operand is the literal `all` / `undefined` reads only the module's atom
table: it does not depend on the lift state, and relocation keeps the module. -/
private theorem default_size_flag_eq {input shiftedInput : LiftInput} (sameCode : input.m = shiftedInput.m)
    (state moved : FnLift) (arg : beam.BeamArg) (default : Option Str) (index : Usize) :
    FnLift.bs_default_size_flag state input arg default index =
      FnLift.bs_default_size_flag moved shiftedInput arg default index := by
  unfold FnLift.bs_default_size_flag FnLift.atom_name FnLift.err
  rw [sameCode]

private def offsetArg (args : Slice beam.BeamArg) (start offset : Usize) : Result beam.BeamArg := do
  let slot ← start + offset
  Slice.index_usize args slot

-- The builder traverses six operands per segment and accumulates separate descriptor and SSA value vectors.
private abbrev SegmentArgs := alloc.vec.Vec ssa.ValId
private abbrev SegmentResult := Result (core.result.Result ssa.BsSegment CompileError × FnLift × SegmentArgs)

private def continueSegment (first : LiftResult α) (args : SegmentArgs)
    (next : α → FnLift → SegmentResult) : SegmentResult := do
  let (result, state) ← first
  let flow ← core.result.Result.Insts.CoreOpsTry.branch result
  match flow with
  | .Continue value => next value state
  | .Break residual =>
    let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      ssa.BsSegment (core.convert.FromSame CompileError) residual
    ok (error, state, args)

private theorem continue_segment_success {first : LiftResult α} {args movedArgs : SegmentArgs}
    {next : α → FnLift → SegmentResult} {segment : ssa.BsSegment} {after : FnLift}
    (run : continueSegment first args next = ok (.Ok segment, after, movedArgs)) :
    ∃ value ready, first = ok (.Ok value, ready) ∧ next value ready = ok (.Ok segment, after, movedArgs) := by
  unfold continueSegment at run
  obtain ⟨⟨status, ready⟩, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases status with
  | Ok value =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    exact ⟨value, ready, read, run⟩
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

private def segmentKind (tagText : Str) : Result (Option ssa.BsKind) := do
  let integer ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "integer")
  if integer then ok (some .Integer)
  else
    let binary ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "binary")
    if binary then ok (some .Binary)
    else
      let real ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "float")
      if real then ok (some .Float)
      else
        let string ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "string")
        if string then ok (some .String)
        else
          let utf8 ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "utf8")
          if utf8 then ok (some .Utf8)
          else
            let utf16 ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "utf16")
            if utf16 then ok (some .Utf16)
            else
              let utf32 ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "utf32")
              if utf32 then ok (some .Utf32)
              else
                let append ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "append")
                if append then ok (some .Append)
                else
                  let privateAppend ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "private_append")
                  if privateAppend then ok (some .PrivateAppend)
                  else ok none

private def segmentBytes (state : FnLift) (input : LiftInput) (desc : ssa.BsSegment)
    (off len : Usize) (args : SegmentArgs) (index : Usize) : SegmentResult := do
  if off > input.m.strings.len then
    let error ← FnLift.err state input (toStr "bs_create_bin string outside the string table") index
    ok (.Err error, state, args)
  else
    let available ← input.m.strings.len - off
    if len > available then
      let error ← FnLift.err state input (toStr "bs_create_bin string outside the string table") index
      ok (.Err error, state, args)
    else
      let stop ← off + len
      let source ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        input.m.strings { start := off, «end» := stop }
      let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 source
      ok (.Ok { desc with bytes }, state, args)

private theorem segment_bytes_relocated {base delta : U32} {state moved after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {desc left right : ssa.BsSegment} {off len index : Usize}
    {args leftArgs rightArgs : SegmentArgs} (sameCode : input.m = shiftedInput.m)
    (paired : RelatedStates base delta state moved)
    (run : segmentBytes state input desc off len args index = ok (.Ok left, after, leftArgs))
    (movedRun : segmentBytes moved shiftedInput desc off len args index = ok (.Ok right, movedAfter, rightArgs)) :
    right = left ∧ rightArgs = leftArgs ∧ RelatedStates base delta after movedAfter := by
  have strings := congrArg beam.BeamModule.strings sameCode
  simp only [segmentBytes, ← strings] at run movedRun
  by_cases offBad : off > input.m.strings.len
  · simp only [ite_eq_left offBad] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  · simp only [ite_eq_right offBad] at run movedRun
    obtain ⟨available, width, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [width, bind_ok] at movedRun
    by_cases lenBad : len > available
    · simp only [ite_eq_left lenBad] at run
      obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
      cases (Prod.mk.inj (Result.ok_injective bad)).1
    · simp only [ite_eq_right lenBad] at run movedRun
      obtain ⟨_, limit, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [limit, bind_ok] at movedRun
      obtain ⟨_, sliced, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [sliced, bind_ok] at movedRun
      obtain ⟨_, copied, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [copied, bind_ok] at movedRun
      cases Result.ok_injective run
      cases Result.ok_injective movedRun
      exact ⟨rfl, rfl, paired⟩

-- `sizeSlot` is the slot of operand 5: `ok slot` when the size flag already read it, else `k + 5`.
private def readSegmentString (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (desc : ssa.BsSegment) (sizeSlot : Result Usize) (args : SegmentArgs) (index : Usize) :
    SegmentResult := do
  let offArg ← offsetArg entries k 4#usize
  continueSegment (checkedStep (FnLift.uarg state input offArg index) state) args fun off _ => do
    let lenSlot ← sizeSlot
    let lenArg ← Slice.index_usize entries lenSlot
    continueSegment (checkedStep (FnLift.uarg state input lenArg index) state) args fun len _ =>
      segmentBytes state input desc (UScalar.cast .Usize off) (UScalar.cast .Usize len) args index

private def readSegmentValues (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (desc : ssa.BsSegment) (sizeSlot : Result Usize) (args : SegmentArgs) (index : Usize) :
    SegmentResult := do
  let valueArg ← offsetArg entries k 4#usize
  continueSegment (FnLift.read state input valueArg index) args fun value ready => do
    let args ← alloc.vec.Vec.push args value
    let slot ← sizeSlot
    let sizeArg ← Slice.index_usize entries slot
    continueSegment (FnLift.read ready input sizeArg index) args fun size ready => do
      let args ← alloc.vec.Vec.push args size
      ok (.Ok desc, ready, args)

private def readSegmentKind (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (kind : ssa.BsKind) (unit : U64) (flags : U32) (sizeSlot : Result Usize) (args : SegmentArgs)
    (index : Usize) : SegmentResult := do
  let desc : ssa.BsSegment := { kind, unit := UScalar.cast .U32 unit, flags, bytes := alloc.vec.Vec.new U8 }
  let isString ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .String
  if isString then readSegmentString state input entries k desc sizeSlot args index
  else readSegmentValues state input entries k desc sizeSlot args index

/-- The default size OTP 29.1.2 gives a segment kind (`lift.rs`, `bs_create_bin`): `all` for a
binary, `undefined` for UTF, none for the others. -/
private def segmentDefault (kind : ssa.BsKind) : Result (Option Str) := do
  let binary ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Binary
  if binary then ok (some (toStr "all")) else do
    let utf8 ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Utf8
    if utf8 then ok (some (toStr "undefined")) else do
      let utf16 ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Utf16
      if utf16 then ok (some (toStr "undefined")) else do
        let utf32 ← BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind.eq kind .Utf32
        if utf32 then ok (some (toStr "undefined")) else ok none

private def readSegment (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (kind : ssa.BsKind) (args : SegmentArgs) (index : Usize) : SegmentResult := do
  let unitArg ← offsetArg entries k 2#usize
  continueSegment (checkedStep (FnLift.uarg state input unitArg index) state) args fun unit _ => do
    let flagArg ← offsetArg entries k 3#usize
    continueSegment (checkedStep (FnLift.bs_flags state input flagArg index) state) args fun flags _ => do
      -- Every kind but a string or an appended-to binary also takes the default-size flag of operand 5.
      let notString ← core.cmp.PartialEq.ne.trait_default
        BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind kind .String
      if notString then do
        let notAppend ← core.cmp.PartialEq.ne.trait_default
          BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind kind .Append
        if notAppend then do
          let notPrivate ← core.cmp.PartialEq.ne.trait_default
            BeamcCore.Lift.ssa.BsKind.Insts.CoreCmpPartialEqBsKind kind .PrivateAppend
          if notPrivate then do
            let default ← segmentDefault kind
            let sizeSlot ← k + 5#usize
            let sizeArg ← Slice.index_usize entries sizeSlot
            continueSegment (checkedStep (FnLift.bs_default_size_flag state input sizeArg default index) state)
              args fun sizeFlag _ =>
                readSegmentKind state input entries k kind unit (flags ||| sizeFlag) (ok sizeSlot) args index
          else readSegmentKind state input entries k kind unit flags (k + 5#usize) args index
        else readSegmentKind state input entries k kind unit flags (k + 5#usize) args index
      else readSegmentKind state input entries k kind unit flags (k + 5#usize) args index

private def liftSegment (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (args : SegmentArgs) (index : Usize) : SegmentResult := do
  let tag ← Slice.index_usize entries k
  let tagName ← FnLift.atom_name state input tag
  let kind ← segmentKind tagName
  match kind with
  | some kind => readSegment state input entries k kind args index
  | none =>
    let error ← FnLift.err state input (toStr "unknown bs_create_bin segment type") index
    ok (.Err error, state, args)

private theorem bind_if (condition : Prop) [Decidable condition] (left right : Result α)
    (next : α → Result β) :
    Std.bind (if condition then left else right) next =
      (if condition then Std.bind left next else Std.bind right next) := by
  split <;> rfl

set_option maxHeartbeats 900000 in
private theorem lift_segment_eq (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (args : SegmentArgs) (index : Usize) :
    FnLift.lift_bs_segment state input entries k args index = liftSegment state input entries k args index := by
  simp only [FnLift.lift_bs_segment, liftSegment, segmentKind, readSegment, offsetArg, readSegmentKind,
    readSegmentString, readSegmentValues, segmentBytes, segmentDefault, continueSegment, checkedStep, Std.bind_assoc, bind_if, lift, bind_ok, uncurry_apply_pair]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | (apply ite_congr rfl <;> intro choice)
    | split

private theorem checked_step_value {status : Result (core.result.Result α CompileError)}
    {state ready : FnLift} {value : α} (run : checkedStep status state = ok (.Ok value, ready)) :
    status = ok (.Ok value) := by
  obtain ⟨_, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [(Prod.mk.inj (Result.ok_injective run)).1] at read
  exact read

private theorem read_segment_string_relocated {base delta : U32} {state moved after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {k index : Usize}
    {desc left right : ssa.BsSegment} {sizeSlot : Result Usize} {args leftArgs rightArgs : SegmentArgs}
    (sameCode : input.m = shiftedInput.m) (paired : RelatedStates base delta state moved)
    (run : readSegmentString state input entries k desc sizeSlot args index = ok (.Ok left, after, leftArgs))
    (movedRun : readSegmentString moved shiftedInput entries k desc sizeSlot args index =
      ok (.Ok right, movedAfter, rightArgs)) :
    right = left ∧ rightArgs = leftArgs ∧ RelatedStates base delta after movedAfter := by
  unfold readSegmentString at run movedRun
  obtain ⟨_, offAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [offAt, bind_ok] at movedRun
  obtain ⟨off, _, loaded, run⟩ := continue_segment_success run
  obtain ⟨movedOff, _, movedLoaded, movedRun⟩ := continue_segment_success movedRun
  have first := checked_step_value loaded
  have other := checked_step_value movedLoaded
  rw [← unsigned_operand_eq state moved sameCode] at other
  have offEq := core.result.Result.Ok.inj (Result.ok_injective (other.symm.trans first))
  subst movedOff
  obtain ⟨_, slotAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [slotAt, bind_ok] at movedRun
  obtain ⟨_, lenAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [lenAt, bind_ok] at movedRun
  obtain ⟨len, _, loaded, run⟩ := continue_segment_success run
  obtain ⟨movedLen, _, movedLoaded, movedRun⟩ := continue_segment_success movedRun
  have first := checked_step_value loaded
  have other := checked_step_value movedLoaded
  rw [← unsigned_operand_eq state moved sameCode] at other
  have lenEq := core.result.Result.Ok.inj (Result.ok_injective (other.symm.trans first))
  subst movedLen
  exact segment_bytes_relocated sameCode paired run movedRun

private theorem read_segment_values_relocated {base delta : U32} {state moved after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {k index : Usize}
    {desc left right : ssa.BsSegment} {sizeSlot : Result Usize} {args leftArgs rightArgs : SegmentArgs}
    (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (paired : RelatedStates base delta state moved)
    (run : readSegmentValues state input entries k desc sizeSlot args index = ok (.Ok left, after, leftArgs))
    (movedRun : readSegmentValues moved shiftedInput entries k desc sizeSlot args index =
      ok (.Ok right, movedAfter, rightArgs)) :
    right = left ∧ rightArgs = leftArgs ∧ RelatedStates base delta after movedAfter := by
  unfold readSegmentValues at run movedRun
  obtain ⟨_, valueAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [valueAt, bind_ok] at movedRun
  obtain ⟨_, _, loaded, run⟩ := continue_segment_success run
  obtain ⟨_, _, movedLoaded, movedRun⟩ := continue_segment_success movedRun
  obtain ⟨rfl, paired⟩ := read_relocated paired sameContext (prepared _) loaded movedLoaded
  obtain ⟨_, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [appended, bind_ok] at movedRun
  obtain ⟨_, slotAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [slotAt, bind_ok] at movedRun
  obtain ⟨_, sizeAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [sizeAt, bind_ok] at movedRun
  obtain ⟨_, _, loaded, run⟩ := continue_segment_success run
  obtain ⟨_, _, movedLoaded, movedRun⟩ := continue_segment_success movedRun
  obtain ⟨rfl, paired⟩ := read_relocated paired sameContext (prepared _) loaded movedLoaded
  obtain ⟨packed, appended, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [appended, bind_ok] at movedRun
  have first := Result.ok_injective run
  have other := Result.ok_injective movedRun
  simp only [Prod.mk.injEq] at first other
  obtain ⟨leftEq, rfl, rfl⟩ := first
  obtain ⟨rightEq, rfl, rfl⟩ := other
  exact ⟨core.result.Result.Ok.inj (rightEq.symm.trans leftEq), rfl, paired⟩

private theorem read_segment_kind_relocated {base delta : U32} {state moved after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {k index : Usize} {kind : ssa.BsKind}
    {unit : U64} {flags : U32} {sizeSlot : Result Usize}
    {left right : ssa.BsSegment} {args leftArgs rightArgs : SegmentArgs}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (paired : RelatedStates base delta state moved)
    (run : readSegmentKind state input entries k kind unit flags sizeSlot args index = ok (.Ok left, after, leftArgs))
    (movedRun : readSegmentKind moved shiftedInput entries k kind unit flags sizeSlot args index =
      ok (.Ok right, movedAfter, rightArgs)) :
    right = left ∧ rightArgs = leftArgs ∧ RelatedStates base delta after movedAfter := by
  unfold readSegmentKind at run movedRun
  obtain ⟨isString, checked, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [checked, bind_ok] at movedRun
  cases isString
  · exact read_segment_values_relocated sameContext prepared paired run movedRun
  · exact read_segment_string_relocated sameCode paired run movedRun

private theorem one_segment_relocated {base delta : U32} {state moved after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {k index : Usize}
    {left right : ssa.BsSegment} {args leftArgs rightArgs : SegmentArgs}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (paired : RelatedStates base delta state moved)
    (run : FnLift.lift_bs_segment state input entries k args index = ok (.Ok left, after, leftArgs))
    (movedRun : FnLift.lift_bs_segment moved shiftedInput entries k args index = ok (.Ok right, movedAfter, rightArgs)) :
    right = left ∧ rightArgs = leftArgs ∧ RelatedStates base delta after movedAfter := by
  rw [lift_segment_eq] at run movedRun
  unfold liftSegment at run movedRun
  obtain ⟨tag, tagAt, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [tagAt, bind_ok, ← atom_name_eq state moved sameCode] at movedRun
  obtain ⟨_, foundName, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [foundName, bind_ok] at movedRun
  obtain ⟨kind, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [classified, bind_ok] at movedRun
  cases kind with
  | none =>
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective impossible)).1
  | some kind =>
    change readSegment state input entries k kind args index = _ at run
    change readSegment moved shiftedInput entries k kind args index = _ at movedRun
    unfold readSegment at run movedRun
    obtain ⟨_, unitAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [unitAt, bind_ok] at movedRun
    obtain ⟨unit, _, decoded, run⟩ := continue_segment_success run
    obtain ⟨movedUnit, _, movedDecoded, movedRun⟩ := continue_segment_success movedRun
    have first := checked_step_value decoded
    have other := checked_step_value movedDecoded
    rw [← unsigned_operand_eq state moved sameCode] at other
    have unitEq := core.result.Result.Ok.inj (Result.ok_injective (other.symm.trans first))
    subst movedUnit
    obtain ⟨_, flagAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [flagAt, bind_ok] at movedRun
    obtain ⟨flags, _, decoded, run⟩ := continue_segment_success run
    obtain ⟨movedFlags, _, movedDecoded, movedRun⟩ := continue_segment_success movedRun
    have flagsEq := prepared_bs_flags_relocated sameContext sameAtoms pool (prepared _)
      (checked_step_value decoded) (checked_step_value movedDecoded)
    subst movedFlags
    have plain := @read_segment_kind_relocated base delta state moved after movedAfter input shiftedInput
      entries k index kind unit flags (k + 5#usize) left right args leftArgs rightArgs
      sameCode sameContext prepared paired
    obtain ⟨notString, c1, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [c1, bind_ok] at movedRun
    cases notString
    · rw [if_neg Bool.false_ne_true] at run movedRun
      exact plain run movedRun
    rw [if_pos rfl] at run movedRun
    obtain ⟨notAppend, c2, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [c2, bind_ok] at movedRun
    cases notAppend
    · rw [if_neg Bool.false_ne_true] at run movedRun
      exact plain run movedRun
    rw [if_pos rfl] at run movedRun
    obtain ⟨notPrivate, c3, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [c3, bind_ok] at movedRun
    cases notPrivate
    · rw [if_neg Bool.false_ne_true] at run movedRun
      exact plain run movedRun
    rw [if_pos rfl] at run movedRun
    obtain ⟨default, defaulted, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [defaulted, bind_ok] at movedRun
    obtain ⟨sizeSlot, slotAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [slotAt, bind_ok] at movedRun
    obtain ⟨sizeArg, sizeAt, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [sizeAt, bind_ok] at movedRun
    obtain ⟨sizeFlag, _, decoded, run⟩ := continue_segment_success run
    obtain ⟨movedSizeFlag, _, movedDecoded, movedRun⟩ := continue_segment_success movedRun
    have flagFirst := checked_step_value decoded
    have flagOther := checked_step_value movedDecoded
    rw [← default_size_flag_eq sameCode state moved sizeArg default index] at flagOther
    have sizeFlagEq := core.result.Result.Ok.inj (Result.ok_injective (flagOther.symm.trans flagFirst))
    subst movedSizeFlag
    exact read_segment_kind_relocated sameCode sameContext prepared paired run movedRun

private abbrev SegmentList := alloc.vec.Vec ssa.BsSegment
private abbrev SegmentCursor := FnLift × SegmentList × SegmentArgs × Usize
private abbrev SegmentOutput := core.result.Result (SegmentList × SegmentArgs) CompileError × FnLift

private def segmentLoopBody (input : LiftInput) (entries : Slice beam.BeamArg) (index : Usize)
    (state : SegmentCursor) : Result (ControlFlow SegmentCursor SegmentOutput) :=
  FnLift.lift_bs_segments_loop.body input.atoms input.extra input.m input.mc input.lits entries index
    state.1 state.2.1 state.2.2.1 state.2.2.2

private theorem segment_loop_step {input : LiftInput} {entries : Slice beam.BeamArg} {index k : Usize}
    {state : FnLift} {segments : SegmentList} {args : SegmentArgs}
    {flow : ControlFlow SegmentCursor SegmentOutput} (inside : k < entries.len)
    (step : segmentLoopBody input entries index (state, segments, args, k) = ok flow) :
    (∃ out newArgs seg pushed next,
      FnLift.lift_bs_segment state input entries k args index = ok (.Ok seg, out, newArgs) ∧
      alloc.vec.Vec.push segments seg = ok pushed ∧ k + 6#usize = ok next ∧
      flow = .cont (out, pushed, newArgs, next)) ∨
    ∃ error out, flow = .done (.Err error, out) := by
  simp only [segmentLoopBody, FnLift.lift_bs_segments_loop.body, ite_eq_left inside] at step
  obtain ⟨⟨result, ready, movedArgs⟩, ran, step⟩ := (bind_eq_ok _ _ _).mp step
  cases result with
  | Ok seg =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    obtain ⟨pushed, appended, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨next, advanced, step⟩ := (bind_eq_ok _ _ _).mp step
    exact .inl ⟨ready, movedArgs, seg, pushed, next, ran, appended, advanced, (Result.ok_injective step).symm⟩
  | Err error =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
    change Std.bind (Std.bind (ok (core.convert.FromSame.from error))
      (fun err => ok (core.result.Result.Err err))) (fun err => ok (.done (err, ready))) = ok flow at step
    simp only [bind_ok] at step
    exact .inr ⟨_, ready, (Result.ok_injective step).symm⟩

private theorem segment_loop_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {entries : Slice beam.BeamArg} {index : Usize}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (paired : RelatedStates base delta source shifted) (initial : SegmentList)
    {left right : SegmentList × SegmentArgs}
    (run : loop (segmentLoopBody input entries index) (source, initial, alloc.vec.Vec.new ssa.ValId, 0#usize) =
      ok (.Ok left, after))
    (movedRun : loop (segmentLoopBody shiftedInput entries index)
      (shifted, initial, alloc.vec.Vec.new ssa.ValId, 0#usize) = ok (.Ok right, movedAfter)) :
    right = left ∧ RelatedStates base delta after movedAfter := by
  let finish := fun result : SegmentOutput => ∀ out, result.1 = .Ok out →
    right = out ∧ RelatedStates base delta result.2 movedAfter
  let inv := fun cur : SegmentCursor => ∃ moved, RelatedStates base delta cur.1 moved ∧
    loop (segmentLoopBody shiftedInput entries index) (moved, cur.2) = ok (.Ok right, movedAfter)
  refine loop_success _ inv finish ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run _ rfl
  · rintro ⟨state, segments, args, k⟩ next ⟨moved, paired, other⟩ step
    change segmentLoopBody input entries index (state, segments, args, k) = _ at step
    by_cases inside : k < entries.len
    · rcases segment_loop_step inside step with ⟨_, _, _, _, _, one, push, advance, shape⟩ | ⟨_, _, bad⟩
      · rw [loop.eq_1] at other
        obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
        rcases segment_loop_step inside movedStep with
          ⟨_, movedArgs, movedSeg, movedPushed, movedNext, second, movedPush, movedAdvance, movedShape⟩ |
          ⟨_, _, failed⟩
        · obtain ⟨segEq, argsEq, stepped⟩ :=
            one_segment_relocated sameCode sameContext sameAtoms pool prepared paired one second
          subst movedSeg
          subst movedArgs
          have pushEq := Result.ok_injective (movedPush.symm.trans push)
          have advanceEq := Result.ok_injective (movedAdvance.symm.trans advance)
          subst movedPushed
          subst movedNext
          cases shape
          rw [movedShape] at other
          exact ⟨_, stepped, other⟩
        · rw [failed] at other
          cases Result.ok_injective other
      · cases bad
    · simp only [segmentLoopBody, FnLift.lift_bs_segments_loop.body, ite_eq_right inside] at step
      cases Result.ok_injective step
  · rintro ⟨state, segments, args, k⟩ output ⟨moved, paired, other⟩ step value success
    change segmentLoopBody input entries index (state, segments, args, k) = _ at step
    by_cases inside : k < entries.len
    · rcases segment_loop_step inside step with ⟨_, _, _, _, _, _, _, _, advanced⟩ | ⟨_, _, bad⟩
      · cases advanced
      · cases bad
        cases success
    · simp only [segmentLoopBody, FnLift.lift_bs_segments_loop.body, ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have shape : segmentLoopBody shiftedInput entries index (moved, segments, args, k) =
          ok (.done (.Ok (segments, args), moved)) := by
        simp only [segmentLoopBody, FnLift.lift_bs_segments_loop.body, ite_eq_right inside]
      change loop (segmentLoopBody shiftedInput entries index) (moved, segments, args, k) = _ at other
      rw [loop.eq_1, shape, bind_ok] at other
      obtain ⟨rightEq, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
      exact ⟨(core.result.Result.Ok.inj rightEq).symm.trans (core.result.Result.Ok.inj success), paired⟩

private theorem segment_list_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (entries : Slice beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.lift_bs_segments s input entries index)
      (fun s => FnLift.lift_bs_segments s shiftedInput entries index) := by
  intro _ _ _ _ _ _ paired run movedRun
  unfold FnLift.lift_bs_segments at run movedRun
  obtain ⟨capacity, size, run⟩ := (bind_eq_ok _ _ _).mp run
  change Std.bind (Slice.len entries / 6#usize) _ = _ at movedRun
  rw [size, bind_ok] at movedRun
  exact segment_loop_relocated sameCode sameContext sameAtoms pool prepared paired
    (alloc.vec.Vec.with_capacity ssa.BsSegment capacity) run movedRun

private theorem checked_unsigned32_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => checkedStep (FnLift.uarg32 s input arg index) s)
      (fun s => checkedStep (FnLift.uarg32 s shiftedInput arg index) s) :=
  checked_eq_relocates (fun {_ _} _ => unsigned32_operand_eq _ _ sameCode arg index)

private def finishCreate (state : FnLift) (input : LiftInput) (operands : alloc.vec.Vec beam.BeamArg)
    (segments : SegmentList) (args : SegmentArgs) (index : Usize) : LiftResult Unit := do
  let failure ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) operands 0#usize
  continueLift (FnLift.fail_edge state input failure index) fun edge ready => do
    let unitArg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) operands 3#usize
    continueLift (checkedStep (FnLift.uarg32 ready input unitArg index) ready) fun unit ready => do
      let (dst, allocated) ← FnLift.new_val ready .Term
      let ins ← ssa.lift.bitstring_create_instr dst args edge unit segments
      let next ← FnLift.emit allocated ins
      let dest ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) operands 4#usize
      FnLift.write next input dest dst index

private theorem finish_create_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (operands : alloc.vec.Vec beam.BeamArg)
    (segments : SegmentList) (args : SegmentArgs) (index : Usize) :
    RelocatingStep base delta (fun s => finishCreate s input operands segments args index)
      (fun s => finishCreate s shiftedInput operands segments args index) := by
  unfold finishCreate
  apply relocating_bind; intro failure
  apply relocating_continue (relocating_fail sameCode failure index); intro edge
  apply relocating_bind; intro unitArg
  apply relocating_continue (checked_unsigned32_relocates sameCode unitArg index); intro unit
  apply relocating_fresh (fresh := fun s => FnLift.new_val s .Term) new_value_relocated
  intro dst
  simp only [ssa.lift.bitstring_create_instr, ssa.lift.result_primitive, Std.bind_assoc]
  apply relocating_bind; intro destinations
  simp only [bind_ok]
  apply relocating_state
  · intro _ _ _ _ paired run movedRun
    exact emit_relocated paired (by rfl) run movedRun
  apply relocating_bind; intro dest
  exact relocating_write dest dst index

private def createBitstring (state : FnLift) (input : LiftInput) (index : Usize) : LiftResult Unit := do
  let ins ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code index
  let entryArg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 5#usize
  let entries ← BeamcCore.Lift.ssa.lift.list_of entryArg
  let remainder ← entries.len % 6#usize
  if remainder != 0#usize then do
    let error ← FnLift.err state input (toStr "malformed bs_create_bin segment list") index
    ok (.Err error, state)
  else
    continueLift (FnLift.lift_bs_segments state input entries index) fun (segments, args) ready =>
      finishCreate ready input ins.args segments args index

private theorem create_bitstring_eq (state : FnLift) (input : LiftInput) (index : Usize) :
    FnLift.lift_bs_create state input index = createBitstring state input index := by
  simp only [FnLift.lift_bs_create, createBitstring, finishCreate, continueLift, checkedStep, Std.bind_assoc,
    lift, bind_ok, uncurry_apply_pair]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

/-- The production builder emits the same segment descriptors and argument
list, then uses the same failure edge and destination register. -/
theorem create_bitstring_relocated {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.lift_bs_create s input index)
      (fun s => FnLift.lift_bs_create s shiftedInput index) := by
  simp only [create_bitstring_eq, createBitstring, ← sameCode]
  apply relocating_bind; intro ins
  apply relocating_bind; intro entryArg
  apply relocating_bind; intro entries
  apply relocating_bind
  intro remainder _ _ _ _ _ _ paired run movedRun
  by_cases malformed : (remainder != 0#usize) = true
  · simp only [ite_eq_left malformed] at run
    obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective impossible)).1
  · simp only [ite_eq_right malformed] at run movedRun
    exact relocating_continue (segment_list_relocates sameCode sameContext sameAtoms pool prepared entries index)
      (fun (segments, args) => finish_create_relocates sameCode ins.args segments args index) paired run movedRun

-- The matcher traverses commands of varying width. The command continuation advances the cursor only on success.
private theorem checked_unsigned_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (index : Usize) :
    RelocatingStep base delta (fun s => checkedStep (FnLift.uarg s input arg index) s)
      (fun s => checkedStep (FnLift.uarg s shiftedInput arg index) s) :=
  checked_eq_relocates (fun {_ _} _ => unsigned_operand_eq _ _ sameCode arg index)

private theorem test_command_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (op : ssa.PrimOp) (args : SegmentArgs) (label : U32) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.test s input op args label index)
      (fun s => FnLift.test s shiftedInput op args label index) := by
  intro _ _ _ _ ⟨⟩ ⟨⟩ paired run movedRun
  obtain ⟨⟨_, _⟩, prim, branch⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨_, _⟩, movedPrim, movedBranch⟩ := (bind_eq_ok _ _ _).mp movedRun
  obtain ⟨rfl, aligned⟩ := prim1_relocated paired prim movedPrim
  exact ⟨rfl, branch_on_relocated aligned sameCode branch movedBranch⟩

private def ensureBits (state : FnLift) (input : LiftInput) (size : beam.BeamArg) (unit : Option U32)
    (ctx : ssa.ValId) (label : U32) (index : Usize) (next : FnLift → LiftResult α) : LiftResult α := do
  let overflow ← BeamcCore.Lift.ssa.lift.unsigned_overflow size
  if overflow then
    let (zero, ready) ← FnLift.const_small state 0#i64
    continueLift (FnLift.test ready input (.Cmp .NeExact) (twoValues zero zero) label index) (fun _ => next)
  else
    continueLift (checkedStep (FnLift.uarg state input size index) state) fun bits ready =>
      let op := match unit with
        | some unit => ssa.PrimOp.BsEnsureAtLeast bits unit
        | none => .BsEnsureExactly bits
      continueLift (FnLift.test ready input op (oneValue ctx) label index) (fun _ => next)

private theorem ensure_bits_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (size : beam.BeamArg) (unit : Option U32)
    (ctx : ssa.ValId) (label : U32) (index : Usize) {next movedNext : FnLift → LiftResult α}
    (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun s => ensureBits s input size unit ctx label index next)
      (fun s => ensureBits s shiftedInput size unit ctx label index movedNext) := by
  unfold ensureBits
  apply relocating_bind; intro overflow
  cases overflow
  · apply relocating_continue (checked_unsigned_relocates sameCode size index); intro bits
    let op := match unit with
      | some unit => ssa.PrimOp.BsEnsureAtLeast bits unit
      | none => .BsEnsureExactly bits
    intro _ _ _ _ _ _ paired run movedRun
    exact relocating_continue (test_command_relocates sameCode op (oneValue ctx) label index)
      (fun _ => rest) paired run movedRun
  · apply relocating_fresh (fresh := fun s => FnLift.const_small s 0#i64) small_constant_relocated
    intro zero
    exact relocating_continue (test_command_relocates sameCode (.Cmp .NeExact) (twoValues zero zero) label index)
      (fun _ => rest)

private def runEnsure (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (k : Usize)
    (atLeast : Bool) (ctx : ssa.ValId) (label : U32) (index : Usize) (next : FnLift → LiftResult α) :
    LiftResult α := do
  let size ← offsetArg entries k 1#usize
  if atLeast then do
    let unitArg ← offsetArg entries k 2#usize
    continueLift (checkedStep (FnLift.uarg32 state input unitArg index) state) fun unit ready =>
      ensureBits ready input size (some unit) ctx label index next
  else
    ensureBits state input size none ctx label index next

private theorem run_ensure_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (entries : Slice beam.BeamArg) (k : Usize)
    (atLeast : Bool) (ctx : ssa.ValId) (label : U32) (index : Usize) {next movedNext : FnLift → LiftResult α}
    (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun s => runEnsure s input entries k atLeast ctx label index next)
      (fun s => runEnsure s shiftedInput entries k atLeast ctx label index movedNext) := by
  unfold runEnsure
  apply relocating_bind; intro size
  cases atLeast
  · exact ensure_bits_relocates sameCode size none ctx label index rest
  · apply relocating_bind; intro unitArg
    apply relocating_continue (checked_unsigned32_relocates sameCode unitArg index); intro unit
    exact ensure_bits_relocates sameCode size (some unit) ctx label index rest

private def commandWrite (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (k slot : Usize)
    (op : ssa.PrimOp) (args : SegmentArgs) (index : Usize) (next : FnLift → LiftResult α) : LiftResult α :=
  continueLift (FnLift.exc_edge state input index) fun edge state => do
    let (dst, ready) ← FnLift.prim1 state op args .Term edge
    let dest ← offsetArg entries k slot
    continueLift (FnLift.write ready input dest dst index) (fun _ => next)

private theorem command_write_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m)
    (entries : Slice beam.BeamArg) (k slot : Usize) (op : ssa.PrimOp) (args : SegmentArgs) (index : Usize)
    {next movedNext : FnLift → LiftResult α} (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun s => commandWrite s input entries k slot op args index next)
      (fun s => commandWrite s shiftedInput entries k slot op args index movedNext) := by
  unfold commandWrite
  apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
    (right := fun s => FnLift.exc_edge s shiftedInput index)
  · intro _ _ _ _ _ _ paired run movedRun
    exact exception_edge_relocated paired sameCode run movedRun
  intro edge
  apply relocating_fresh (fresh := fun s => FnLift.prim1 s op args .Term edge) prim1_relocated; intro dst
  apply relocating_bind; intro dest
  exact relocating_continue (relocating_write dest dst index) (fun _ => rest)

private theorem relocating_size_flag {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (default : Option Str) (index : Usize) :
    RelocatingStep base delta
      (fun s => checkedStep (FnLift.bs_default_size_flag s input arg default index) s)
      (fun s => checkedStep (FnLift.bs_default_size_flag s shiftedInput arg default index) s) := by
  apply relocating_checked
  intro source shifted _ _ _ run movedRun
  rw [← default_size_flag_eq sameCode source shifted arg default index, run] at movedRun
  exact core.result.Result.Ok.inj (Result.ok_injective movedRun).symm

private def runGet (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (k : Usize)
    (kind : ssa.BsKind) (ctx : ssa.ValId) (index : Usize) (next : FnLift → LiftResult α) : LiftResult α := do
  let sizeSlot ← k + 3#usize
  let sizeArg ← Slice.index_usize entries sizeSlot
  continueLift (checkedStep (FnLift.bs_default_size_flag state input sizeArg none index) state)
    fun sizeFlag state => do
      let flagArg ← offsetArg entries k 2#usize
      continueLift (checkedStep (FnLift.bs_flags state input flagArg index) state) fun flags state => do
        let readArg ← Slice.index_usize entries sizeSlot
        continueLift (FnLift.read state input readArg index) fun size ready => do
          let unitArg ← offsetArg entries k 4#usize
          continueLift (checkedStep (FnLift.uarg32 ready input unitArg index) ready) fun unit ready =>
            commandWrite ready input entries k 5#usize (.BsGet kind unit (flags ||| sizeFlag))
              (twoValues ctx size) index next

private theorem run_get_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (entries : Slice beam.BeamArg) (k : Usize) (kind : ssa.BsKind) (ctx : ssa.ValId) (index : Usize)
    {next movedNext : FnLift → LiftResult α} (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun s => runGet s input entries k kind ctx index next)
      (fun s => runGet s shiftedInput entries k kind ctx index movedNext) := by
  unfold runGet
  apply relocating_bind; intro sizeSlot
  apply relocating_bind; intro sizeArg
  apply relocating_continue (relocating_size_flag sameCode sizeArg none index)
  intro sizeFlag
  apply relocating_bind; intro flagArg
  apply relocating_continue (relocating_checked fun {source _ _ _} _ decoded movedDecoded =>
    prepared_bs_flags_relocated sameContext sameAtoms pool (prepared source) decoded movedDecoded)
  intro flags
  exact (relocating_bind (Slice.index_usize entries sizeSlot) fun readArg =>
          relocating_continue (relocating_read sameContext prepared readArg index) fun size =>
            relocating_bind (offsetArg entries k 4#usize) fun unitArg =>
              relocating_continue (checked_unsigned32_relocates sameCode unitArg index) fun unit =>
                command_write_relocates sameCode entries k 5#usize
                  (.BsGet kind unit (flags ||| sizeFlag))
                  (twoValues ctx size) index rest)

private def runEqual (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg) (k : Usize)
    (ctx : ssa.ValId) (label : U32) (index : Usize) (next : FnLift → LiftResult α) : LiftResult α := do
  let bitsArg ← offsetArg entries k 2#usize
  continueLift (checkedStep (FnLift.uarg state input bitsArg index) state) fun bits ready =>
    if bits > 64#u64 then do
      let error ← FnLift.err ready input (toStr "bs_match =:= wider than 64 bits") index
      ok (.Err error, ready)
    else do
      let valueArg ← offsetArg entries k 3#usize
      continueLift (checkedStep (FnLift.uarg ready input valueArg index) ready) fun value ready =>
        continueLift (FnLift.test ready input (.BsEqual (UScalar.cast .U32 bits) value) (oneValue ctx) label index)
          (fun _ => next)

private theorem run_equal_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (entries : Slice beam.BeamArg) (k : Usize)
    (ctx : ssa.ValId) (label : U32) (index : Usize) {next movedNext : FnLift → LiftResult α}
    (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun s => runEqual s input entries k ctx label index next)
      (fun s => runEqual s shiftedInput entries k ctx label index movedNext) := by
  unfold runEqual
  apply relocating_bind; intro bitsArg
  apply relocating_continue (checked_unsigned_relocates sameCode bitsArg index)
  intro bits _ _ _ _ _ _ paired run movedRun
  by_cases overflow : bits > 64#u64
  · simp only [ite_eq_left overflow] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  · simp only [ite_eq_right overflow] at run movedRun
    exact (relocating_bind (offsetArg entries k 3#usize) fun valueArg =>
      relocating_continue (checked_unsigned_relocates sameCode valueArg index) fun value =>
        relocating_continue (test_command_relocates sameCode (.BsEqual (UScalar.cast .U32 bits) value)
          (oneValue ctx) label index) fun _ => rest) paired run movedRun

private inductive CommandKind where
  | ensureLeast
  | ensureExactly
  | integer
  | binary
  | skip
  | tail
  | equal

private def commandKind (tagText : Str) : Result CommandKind := do
  let least ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "ensure_at_least")
  if least then ok .ensureLeast
  else
    let exactly ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "ensure_exactly")
    if exactly then ok .ensureExactly
    else
      let integer ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "integer")
      if integer then ok .integer
      else
        let binary ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "binary")
        if binary then ok .binary
        else
          let skip ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "skip")
          if skip then ok .skip
          else
            let tail ← Str.Insts.CoreCmpPartialEqStr.eq tagText (toStr "get_tail")
            if tail then ok .tail
            else ok .equal

private def commandAction (kind : CommandKind) (state : FnLift) (input : LiftInput)
    (entries : Slice beam.BeamArg) (k : Usize) (ctx : ssa.ValId) (label : U32) (index : Usize)
    (next : FnLift → LiftResult α) : LiftResult α :=
  match kind with
  | .ensureLeast => runEnsure state input entries k true ctx label index next
  | .ensureExactly => runEnsure state input entries k false ctx label index next
  | .integer => runGet state input entries k .Integer ctx index next
  | .binary => runGet state input entries k .Binary ctx index next
  | .skip => do
    let sizeSlot ← k + 1#usize
    let flagArg ← Slice.index_usize entries sizeSlot
    continueLift (checkedStep (FnLift.bs_default_size_flag state input flagArg none index) state)
      fun sizeFlag state => do
        let sizeArg ← Slice.index_usize entries sizeSlot
        continueLift (FnLift.read state input sizeArg index) fun size ready =>
          continueLift (FnLift.exc_edge ready input index) fun edge ready => do
            let after ← FnLift.prim0 ready (.BsSkip .Integer 1#u32 sizeFlag) (twoValues ctx size) edge
            next after
  | .tail => commandWrite state input entries k 3#usize .BsGetTail (oneValue ctx) index next
  | .equal => runEqual state input entries k ctx label index next

private theorem command_action_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (entries : Slice beam.BeamArg) (k : Usize) (ctx : ssa.ValId) (label : U32) (index : Usize)
    (kind : CommandKind) {next movedNext : FnLift → LiftResult α} (rest : RelocatingStep base delta next movedNext) :
    RelocatingStep base delta (fun s => commandAction kind s input entries k ctx label index next)
      (fun s => commandAction kind s shiftedInput entries k ctx label index movedNext) := by
  cases kind with
  | ensureLeast => exact run_ensure_relocates sameCode entries k true ctx label index rest
  | ensureExactly => exact run_ensure_relocates sameCode entries k false ctx label index rest
  | integer => exact run_get_relocates sameCode sameContext sameAtoms pool prepared entries k .Integer ctx index rest
  | binary => exact run_get_relocates sameCode sameContext sameAtoms pool prepared entries k .Binary ctx index rest
  | skip =>
    apply relocating_bind; intro sizeSlot
    apply relocating_bind; intro flagArg
    apply relocating_continue (relocating_size_flag sameCode flagArg none index); intro sizeFlag
    apply relocating_bind; intro sizeArg
    apply relocating_continue (relocating_read sameContext prepared sizeArg index); intro size
    apply relocating_continue (left := fun s => FnLift.exc_edge s input index)
      (right := fun s => FnLift.exc_edge s shiftedInput index)
    · intro _ _ _ _ _ _ paired run movedRun
      exact exception_edge_relocated paired sameCode run movedRun
    intro edge
    exact relocating_state
      (left := fun s => FnLift.prim0 s (.BsSkip .Integer 1#u32 sizeFlag) (twoValues ctx size) edge)
      (right := fun s => FnLift.prim0 s (.BsSkip .Integer 1#u32 sizeFlag) (twoValues ctx size) edge)
      prim0_relocated rest
  | tail => exact command_write_relocates sameCode entries k 3#usize .BsGetTail (oneValue ctx) index rest
  | equal => exact run_equal_relocates sameCode entries k ctx label index rest


private theorem command_length_eq (state moved : FnLift) {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (arg : beam.BeamArg) (index : Usize) :
    FnLift.bs_cmd_len state input arg index = FnLift.bs_cmd_len moved shiftedInput arg index := by
  simp only [FnLift.bs_cmd_len, FnLift.err, sameCode, atom_name_eq state moved sameCode arg]

private def advanceCommand (k len : Usize) (state : FnLift) : LiftResult Usize := do
  let width ← len + 1#usize
  let next ← k + width
  ok (.Ok next, state)

private def runCommand (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (ctx : ssa.ValId) (label : U32) (index : Usize) : LiftResult Usize := do
  let tag ← Slice.index_usize entries k
  continueLift (checkedStep (FnLift.bs_cmd_len state input tag index) state) fun len ready => do
    let limit ← k + len
    if limit >= entries.len then do
      let error ← FnLift.err ready input (toStr "truncated bs_match command") index
      ok (.Err error, ready)
    else do
      let tagText ← FnLift.atom_name ready input tag
      let kind ← commandKind tagText
      commandAction kind ready input entries k ctx label index (advanceCommand k len)

set_option maxHeartbeats 900000 in
private theorem run_command_eq (state : FnLift) (input : LiftInput) (entries : Slice beam.BeamArg)
    (k : Usize) (ctx : ssa.ValId) (label : U32) (index : Usize) :
    FnLift.lift_bs_match_command state input entries k ctx label index =
      runCommand state input entries k ctx label index := by
  simp only [FnLift.lift_bs_match_command, runCommand, commandKind, commandAction, runEnsure, ensureBits,
    runGet, commandWrite, runEqual, offsetArg, continueLift, checkedStep, oneValue, twoValues, advanceCommand,
    Std.bind_assoc, bind_if, lift, bind_ok, uncurry_apply_pair]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | (apply ite_congr rfl <;> intro choice <;> try simp only [choice, ite_true, ite_false])
    | split

private theorem run_command_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (entries : Slice beam.BeamArg) (k : Usize) (ctx : ssa.ValId) (label : U32) (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.lift_bs_match_command s input entries k ctx label index)
      (fun s => FnLift.lift_bs_match_command s shiftedInput entries k ctx label index) := by
  simp only [run_command_eq, runCommand]
  apply relocating_bind; intro tag
  apply relocating_continue (checked_eq_relocates (fun {_ _} _ => command_length_eq _ _ sameCode tag index))
  intro len
  apply relocating_bind
  intro limit _ _ _ _ _ _ paired run movedRun
  by_cases truncated : limit ≥ entries.len
  · simp only [ite_eq_left truncated] at run
    obtain ⟨_, _, bad⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective bad)).1
  · simp only [ite_eq_right truncated] at run movedRun
    rename_i source shifted _ _ _ _
    rw [← atom_name_eq source shifted sameCode tag] at movedRun
    exact (relocating_bind (FnLift.atom_name source input tag) fun tagText =>
      relocating_bind (commandKind tagText) fun kind =>
        command_action_relocates sameCode sameContext sameAtoms pool prepared entries k ctx label index kind
          (relocating_bind (len + 1#usize) fun width =>
            relocating_bind (k + width) fun next => done_step_relocates next)) paired run movedRun

private abbrev MatchCursor := FnLift × Usize
private abbrev MatchOutput := core.result.Result Unit CompileError × FnLift

private def matchLoopBody (input : LiftInput) (entries : Slice beam.BeamArg) (ctx : ssa.ValId)
    (label : U32) (index : Usize) (state : MatchCursor) : Result (ControlFlow MatchCursor MatchOutput) :=
  FnLift.lift_bs_match_loop.body input.atoms input.extra input.m.name input.m.atoms input.m.exports
    input.m.imports input.m.funs input.m.literals input.m.records input.m.lines input.m.type_chunk
    input.m.code input.m.max_opcode input.m.label_count input.m.function_count input.m.locals input.m.strings
    input.m.line_files input.m.meta_chunk input.m.attr_chunk input.m.cinf_chunk input.m.on_load input.m.nifs
    input.m.code_format input.mc input.lits index label ctx entries state.1 state.2

private theorem match_loop_step {input : LiftInput} {entries : Slice beam.BeamArg} {ctx : ssa.ValId}
    {label : U32} {index k : Usize} {state : FnLift} {flow : ControlFlow MatchCursor MatchOutput}
    (inside : k < entries.len) (step : matchLoopBody input entries ctx label index (state, k) = ok flow) :
    (∃ out next, FnLift.lift_bs_match_command state input entries k ctx label index = ok (.Ok next, out) ∧
      flow = .cont (out, next)) ∨ ∃ error out, flow = .done (.Err error, out) := by
  simp only [matchLoopBody, FnLift.lift_bs_match_loop.body, ite_eq_left inside] at step
  obtain ⟨⟨result, ready⟩, ran, step⟩ := (bind_eq_ok _ _ _).mp step
  cases result with
  | Ok next =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
    exact .inl ⟨ready, next, ran, (Result.ok_injective step).symm⟩
  | Err error =>
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
    change Std.bind (Std.bind (ok (core.convert.FromSame.from error))
      (fun err => ok (core.result.Result.Err err))) (fun err => ok (.done (err, ready))) = ok flow at step
    simp only [bind_ok] at step
    exact .inr ⟨_, ready, (Result.ok_injective step).symm⟩

private theorem match_loop_relocates {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (entries : Slice beam.BeamArg) (ctx : ssa.ValId) (label : U32) (index : Usize) :
    RelocatingStep base delta
      (fun s => loop (matchLoopBody input entries ctx label index) (s, 0#usize))
      (fun s => loop (matchLoopBody shiftedInput entries ctx label index) (s, 0#usize)) := by
  intro source shifted after movedAfter left right paired run movedRun
  let finish := fun result : MatchOutput => ∀ out, result.1 = .Ok out →
    right = out ∧ RelatedStates base delta result.2 movedAfter
  let inv := fun cur : MatchCursor => ∃ moved, RelatedStates base delta cur.1 moved ∧
    loop (matchLoopBody shiftedInput entries ctx label index) (moved, cur.2) = ok (.Ok right, movedAfter)
  refine loop_success _ inv finish ?_ ?_ _ _ ⟨shifted, paired, movedRun⟩ run left rfl
  · rintro ⟨state, k⟩ next ⟨moved, related, other⟩ step
    change matchLoopBody input entries ctx label index (state, k) = _ at step
    by_cases inside : k < entries.len
    · rcases match_loop_step inside step with ⟨_, _, one, shape⟩ | ⟨_, _, bad⟩
      · rw [loop.eq_1] at other
        obtain ⟨flow, movedStep, other⟩ := (bind_eq_ok _ _ _).mp other
        rcases match_loop_step inside movedStep with ⟨_, movedNext, two, movedShape⟩ | ⟨_, _, failed⟩
        · obtain ⟨nextEq, stepped⟩ :=
            run_command_relocates sameCode sameContext sameAtoms pool prepared entries k ctx label index related one two
          subst movedNext
          cases shape
          rw [movedShape] at other
          exact ⟨_, stepped, other⟩
        · rw [failed] at other
          cases Result.ok_injective other
      · cases bad
    · simp only [matchLoopBody, FnLift.lift_bs_match_loop.body, ite_eq_right inside] at step
      cases Result.ok_injective step
  · rintro ⟨state, k⟩ output ⟨moved, related, other⟩ step value success
    change matchLoopBody input entries ctx label index (state, k) = _ at step
    by_cases inside : k < entries.len
    · rcases match_loop_step inside step with ⟨_, _, _, advanced⟩ | ⟨_, _, bad⟩
      · cases advanced
      · cases bad
        cases success
    · simp only [matchLoopBody, FnLift.lift_bs_match_loop.body, ite_eq_right inside] at step
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have shape : matchLoopBody shiftedInput entries ctx label index (moved, k) = ok (.done (.Ok (), moved)) := by
        simp only [matchLoopBody, FnLift.lift_bs_match_loop.body, ite_eq_right inside]
      change loop (matchLoopBody shiftedInput entries ctx label index) (moved, k) = _ at other
      rw [loop.eq_1, shape, bind_ok] at other
      obtain ⟨rightEq, rfl⟩ := Prod.mk.inj (Result.ok_injective other)
      exact ⟨(core.result.Result.Ok.inj rightEq).symm.trans (core.result.Result.Ok.inj success), related⟩

private def matchBitstring (state : FnLift) (input : LiftInput) (index : Usize) : LiftResult Unit := do
  let ins ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr) input.m.code index
  let labelArg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 0#usize
  let label ← BeamcCore.Lift.ssa.lift.label_of labelArg
  let ctxArg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 1#usize
  continueLift (FnLift.read state input ctxArg index) fun ctx ready => do
    let commandArg ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamArg) ins.args 2#usize
    let commands ← BeamcCore.Lift.ssa.lift.list_of commandArg
    loop (matchLoopBody input commands ctx label index) (ready, 0#usize)

private theorem match_bitstring_eq (state : FnLift) (input : LiftInput) (index : Usize) :
    FnLift.lift_bs_match state input index = matchBitstring state input index := by
  simp only [FnLift.lift_bs_match, matchBitstring, continueLift, FnLift.lift_bs_match_loop]
  repeat' first
    | rfl
    | (apply bind_cont_congr; intro value)
    | split

/-- Every successful production match command advances the same cursor,
with paired state updates through the command list. -/
theorem match_bitstring_relocated {base delta : U32} {input shiftedInput : LiftInput}
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (index : Usize) :
    RelocatingStep base delta (fun s => FnLift.lift_bs_match s input index)
      (fun s => FnLift.lift_bs_match s shiftedInput index) := by
  simp only [match_bitstring_eq, matchBitstring, ← sameCode]
  apply relocating_bind; intro ins
  apply relocating_bind; intro labelArg
  apply relocating_bind; intro label
  apply relocating_bind; intro ctxArg
  apply relocating_continue (relocating_read sameContext prepared ctxArg index); intro ctx
  apply relocating_bind; intro commandArg
  apply relocating_bind; intro commands
  exact match_loop_relocates sameCode sameContext sameAtoms pool prepared commands ctx label index

private def bitLoop (create : Bool) (state : FnLift) (input : LiftInput) (index : Usize) : LiftResult Unit :=
  if create then FnLift.lift_bs_create state input index else FnLift.lift_bs_match state input index

def bitLoopOpcode (create : Bool) : U16 :=
  if create then 177#u16 else 182#u16

set_option maxHeartbeats 500000 in
private theorem bit_loop_dispatch_parts {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr}
    {create : Bool} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = bitLoopOpcode create)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    bitLoop create state input index = ok (.Ok (), after) ∧ skip = 0#usize := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins found
  have dispatch : FnLift.lift_instr state input index block =
      continueLift (FnLift.lift_bitstring state input ins.args.deref (bitLoopOpcode create) index)
        (fun _ next => ok (.Ok 0#usize, next)) := by
    cases create <;>
      rw [FnLift.lift_instr, indexed, bind_ok, opcode] <;>
      dsimp only [bitLoopOpcode, Bool.false_eq_true, ite_true, ite_false] <;>
      beamc_lift_reduce_head <;>
      unfold continueLift
    all_goals repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  have body : FnLift.lift_bitstring state input ins.args.deref (bitLoopOpcode create) index =
      continueLift (bitLoop create state input index) (fun _ next => ok (.Ok (), next)) := by
    cases create <;> simp only [bitLoopOpcode, bitLoop, Bool.false_eq_true, ite_true, ite_false, FnLift.lift_bitstring] <;>
      beamc_lift_reduce_head <;> unfold continueLift
    all_goals repeat' first
      | rfl
      | (apply bind_cont_congr; intro value)
      | split
  rw [dispatch, body] at run
  obtain ⟨⟨⟩, _, lowered, done⟩ := lift_continue_success run
  obtain ⟨⟨⟩, _, emitted, returned⟩ := lift_continue_success lowered
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
  obtain ⟨width, rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  exact ⟨emitted, (core.result.Result.Ok.inj width).symm⟩

/-- The actual BS_CREATE_BIN and BS_MATCH dispatches preserve the skip width
and relocate every emitted literal reference along the list traversal. -/
theorem bit_loop_dispatch_relocated {base delta : U32} {source shifted after movedAfter : FnLift}
    {input shiftedInput : LiftInput} {ins : beam.BeamInstr} {create : Bool} {index block skip movedSkip : Usize}
    (paired : RelatedStates base delta source shifted)
    (sameCode : input.m = shiftedInput.m) (sameContext : input.mc = shiftedInput.mc)
    (sameAtoms : input.atoms = shiftedInput.atoms) (pool : DataPoolRelocation input shiftedInput base)
    (prepared : ∀ state key root, FnLift.lit_root state input key = ok root → root.val < base.val)
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = bitLoopOpcode create)
    (run : FnLift.lift_instr source input index block = ok (.Ok skip, after))
    (movedRun : FnLift.lift_instr shifted shiftedInput index block = ok (.Ok movedSkip, movedAfter)) :
    movedSkip = skip ∧ RelatedStates base delta after movedAfter := by
  obtain ⟨emitted, rfl⟩ := bit_loop_dispatch_parts found opcode run
  obtain ⟨movedEmitted, rfl⟩ := bit_loop_dispatch_parts (sameCode ▸ found) opcode movedRun
  cases create
  · exact ⟨rfl, (match_bitstring_relocated sameCode sameContext sameAtoms pool prepared index
      paired emitted movedEmitted).2⟩
  · exact ⟨rfl, (create_bitstring_relocated sameCode sameContext sameAtoms pool prepared index
      paired emitted movedEmitted).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftLiteral
