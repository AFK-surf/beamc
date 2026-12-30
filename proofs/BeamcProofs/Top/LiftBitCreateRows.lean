import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitCreatePairs

/-! # The linked row of a `bs_create_bin`

`CoreToFullSsa.createBinWithUtf` turns the row's segments and operands into the target's: a string reads nothing, a
UTF segment drops its size, every other segment keeps a value and a size. The steps of that walk
(`with_utf_string`, `with_utf_point`, `with_utf_sized`), what `LiftSsaExt.primitiveWithOperands` makes of it
(`create_operands`), and the row itself on each kind of failure edge (`rows_create_bin`). The walk refuses a
string of 2³² bytes or more, or one that is no multiple of its unit: then the row has no translation
(`create_row_translated`).
-/

namespace BeamcProofs.Top.LiftBitCreateRows

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (createBinSegment utfBinSegment createBinWithUtf)
open BeamcProofs.Sim.BeamToSsa

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt

set_option maxHeartbeats 2000000

/-! ## The steps of the walk -/

variable {α : Type}

theorem with_utf_string {d : ssa.BsSegment} (kind : d.kind = .String) (ds : List ssa.BsSegment) (args : List α) :
    createBinWithUtf (d :: ds) args = (createBinSegment d).bind fun op =>
      (createBinWithUtf ds args).bind fun r => some (op :: r.1, r.2) := by
  obtain ⟨k, unit, flags, bytes⟩ := d
  obtain rfl : k = .String := kind
  have step : createBinWithUtf (⟨.String, unit, flags, bytes⟩ :: ds) args =
      ((createBinSegment ⟨.String, unit, flags, bytes⟩).map fun op => (op, ([] : List α), args)).bind fun r =>
        (createBinWithUtf ds r.2.2).bind fun q => some (r.1 :: q.1, r.2.1 ++ q.2) := rfl
  rw [step]
  cases createBinSegment ⟨.String, unit, flags, bytes⟩ <;> rfl

theorem with_utf_point {d : ssa.BsSegment} {op : BinSegment} (utf : utfBinSegment d = some op)
    (ds : List ssa.BsSegment) (x y : α) (args : List α) :
    createBinWithUtf (d :: ds) (x :: y :: args) =
      (createBinWithUtf ds args).bind fun r => some (op :: r.1, x :: r.2) := by
  obtain ⟨k, unit, flags, bytes⟩ := d
  cases k <;> first
    | exact nomatch (show (none : Option BinSegment) = some op from utf)
    | (obtain rfl := Option.some.inj utf
       rfl)

theorem with_utf_sized {d : ssa.BsSegment} {op : BinSegment} (kind : d.kind ≠ .String)
    (notUtf : utfBinSegment d = none) (made : createBinSegment d = some op)
    (ds : List ssa.BsSegment) (x y : α) (args : List α) :
    createBinWithUtf (d :: ds) (x :: y :: args) =
      (createBinWithUtf ds args).bind fun r => some (op :: r.1, x :: y :: r.2) := by
  obtain ⟨k, unit, flags, bytes⟩ := d
  cases k <;> first
    | exact absurd rfl kind
    | (simp [utfBinSegment] at notUtf; done)
    | (obtain rfl := Option.some.inj made
       rfl)

/-- A segment other than a string needs two operands. -/
theorem with_utf_short {d : ssa.BsSegment} (kind : d.kind ≠ .String) (ds : List ssa.BsSegment) {args : List α}
    (short : args.length < 2) : createBinWithUtf (d :: ds) args = none := by
  obtain ⟨k, unit, flags, bytes⟩ := d
  match args, short with
  | [], _ => cases k <;> first | exact absurd rfl kind | rfl
  | [x], _ => cases k <;> first | exact absurd rfl kind | rfl
  | _ :: _ :: _, short => exact absurd short (by simp)

/-- A UTF segment has no ordinary translation. -/
theorem utf_no_segment {d : ssa.BsSegment} {op : BinSegment} (utf : utfBinSegment d = some op) :
    createBinSegment d = none := by
  obtain ⟨k, unit, flags, bytes⟩ := d
  cases k <;> first | rfl | exact nomatch (show (none : Option BinSegment) = some op from utf)

/-- Without a UTF segment the walk keeps every operand and gives the ordinary translation. -/
theorem with_utf_plain : ∀ (ds : List ssa.BsSegment) (args : List α) {bin tsegs : List BinSegment} {tops : List α},
    ds.mapM createBinSegment = some bin → createBinWithUtf ds args = some (tsegs, tops) →
    bin = tsegs ∧ args = tops
  | [], args, bin, tsegs, tops, plain, split => by
    cases args with
    | nil =>
      rw [createBinWithUtf] at split
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj split)
      simp only [List.mapM_nil] at plain
      exact ⟨(Option.some.inj plain).symm, rfl⟩
    | cons x rest => rw [createBinWithUtf] at split; cases split
  | d :: ds, args, bin, tsegs, tops, plain, split => by
    rw [List.mapM_cons] at plain
    obtain ⟨op, made, plain⟩ := Option.bind_eq_some_iff.mp plain
    obtain ⟨suffix, rest, plain⟩ := Option.bind_eq_some_iff.mp plain
    obtain rfl := Option.some.inj plain
    by_cases kind : d.kind = .String
    · rw [with_utf_string kind, made, Option.bind_some] at split
      obtain ⟨⟨tail, operands⟩, tailSplit, e⟩ := Option.bind_eq_some_iff.mp split
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨rfl, rfl⟩ := with_utf_plain ds args rest tailSplit
      exact ⟨rfl, rfl⟩
    · match args with
      | [] => rw [with_utf_short kind ds (by simp)] at split; cases split
      | [x] => rw [with_utf_short kind ds (by simp)] at split; cases split
      | x :: y :: more =>
        have notUtf : utfBinSegment d = none := by
          cases utf : utfBinSegment d with
          | none => rfl
          | some other => rw [utf_no_segment utf] at made; cases made
        rw [with_utf_sized kind notUtf made] at split
        obtain ⟨⟨tail, operands⟩, tailSplit, e⟩ := Option.bind_eq_some_iff.mp split
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨rfl, rfl⟩ := with_utf_plain ds more rest tailSplit
        exact ⟨rfl, rfl⟩

/-! ## The translated primitive -/

theorem prim_create (names : CoreToFullSsa.ExtCtx) (unit : U32) (ds : alloc.vec.Vec ssa.BsSegment) :
    LiftSsaExt.prim names (.BsCreateBin unit ds) =
      (ds.val.mapM createBinSegment).map fun bin => .reference (.bsCreateBin bin) := rfl

/-- The walk's result is the row's primitive and operands. -/
theorem create_operands (names : CoreToFullSsa.ExtCtx) (unit : U32) {ds : alloc.vec.Vec ssa.BsSegment}
    {ops : List FullSsa.Operand} {tsegs : List BinSegment} {tops : List FullSsa.Operand}
    (split : createBinWithUtf ds.val ops = some (tsegs, tops)) :
    LiftSsaExt.primitiveWithOperands names (.BsCreateBin unit ds) ops =
      some (.reference (.bsCreateBin tsegs), tops) := by
  unfold LiftSsaExt.primitiveWithOperands
  rw [prim_create]
  cases plain : ds.val.mapM createBinSegment with
  | none => simp [split]
  | some bin =>
    obtain ⟨rfl, rfl⟩ := with_utf_plain ds.val ops plain split
    rfl

/-- No walk and no ordinary translation: the row's primitive has no translation. -/
theorem create_operands_none (names : CoreToFullSsa.ExtCtx) (unit : U32) {ds : alloc.vec.Vec ssa.BsSegment}
    {ops : List FullSsa.Operand} (split : createBinWithUtf ds.val ops = none)
    (plain : ds.val.mapM createBinSegment = none) :
    LiftSsaExt.primitiveWithOperands names (.BsCreateBin unit ds) ops = none := by
  unfold LiftSsaExt.primitiveWithOperands
  rw [prim_create, plain]
  simp [split]

/-! ## The row -/

variable {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
  {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable}

/-- A linked `BsCreateBin` row has a translated primitive. -/
theorem create_row_translated {unit : U32} {ds : alloc.vec.Vec ssa.BsSegment} {args dsts : alloc.vec.Vec ssa.ValId}
    {fail : Option ssa.BlockId} {rowBody : LiftSsaExt.Block}
    (lowered : program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsCreateBin unit ds) args fail)
      (CoreToFullSsa.programLink core link) = some rowBody)
    (none_ : ∀ names, LiftSsaExt.primitiveWithOperands names (.BsCreateBin unit ds)
      (args.val.map (CoreToFullSsa.operand entry)) = none) : False := by
  cases program with
  | reference old =>
    cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
  | extended tables code =>
    cases fail <;> simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
      CoreToFullSsa.prim, none_] at lowered

/-- The `BsCreateBin` row lowers to its walk: without an edge the ordinary row, on an edge to a handler landing the
caught row, on a plain label edge the row with that failure block. -/
theorem rows_create_bin {unit : U32} {ds : alloc.vec.Vec ssa.BsSegment} {args : alloc.vec.Vec ssa.ValId}
    {tsegs : List BinSegment} {tops : List FullSsa.Operand}
    (split : createBinWithUtf ds.val (args.val.map (CoreToFullSsa.operand entry)) = some (tsegs, tops)) :
    (∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId) (rowBody : LiftSsaExt.Block),
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsCreateBin unit ds) args fail)
        (CoreToFullSsa.programLink core link) = some rowBody →
      (fail = none → LiftSsaExt.PrimitiveBlock (.reference (.bsCreateBin tsegs)) tops
        (dsts.val.map (CoreToFullSsa.slot entry)) none rowBody) ∧
      (∀ edge handler, fail = some edge → LiftSsaExt.exceptionTarget f base edge = some handler →
        rowBody = .caughtPrimitive (.reference (.bsCreateBin tsegs)) tops
          (dsts.val.map (CoreToFullSsa.slot entry)) handler)) ∧
    (∀ (dsts : alloc.vec.Vec ssa.ValId) (new : U32) (row : ssa.SsaBlock) (rowBody : LiftSsaExt.Block),
      f.blocks.val[new.val]? = some row → row.params.val = [] → LiftSsaExt.exceptionTarget f base new = none →
      program.lowerInstr (.ofProgram core) f base entry (.Prim dsts (.BsCreateBin unit ds) args (some new))
        (CoreToFullSsa.programLink core link) = some rowBody →
      rowBody = .reference (.prim ⟨.bsCreateBin tsegs, tops, dsts.val.map (CoreToFullSsa.slot entry),
        some (CoreToFullSsa.blockPc f base new.val)⟩)) := by
  have translated := fun names => create_operands names unit split
  refine ⟨fun dsts fail rowBody lowered => ?_, fun dsts new row rowBody found empty plain lowered => ?_⟩
  · cases program with
    | reference old =>
      exfalso
      cases fail <;> simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp only [LiftSsaExt.Program.lowerInstr] at lowered
      refine ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩
      · subst hf
        simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, translated,
          CoreToFullSsa.Internal.continuation, primitiveBlock] at lowered
        subst lowered
        exact .reference _ _ _ _
      · subst hf
        cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
        | none =>
          simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, translated,
            hc] at lowered
        | some a =>
          simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim, translated,
            hc] at lowered
          subst lowered
          simp [primitiveBlock, caught]
  · have next := LiftSsaExt.continuation_some (base := base) found empty
    cases program with
    | reference old =>
      simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim] at lowered
    | extended tables code =>
      simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim, translated,
        primitiveBlock, LiftSsaExt.callEdge, next, plain] at lowered
      exact lowered.symm

end BeamcProofs.Top.LiftBitCreateRows
