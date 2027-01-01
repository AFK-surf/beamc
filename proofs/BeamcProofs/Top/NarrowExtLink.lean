import BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink
import BeamcProofs.Sim.BeamToSsa.LiftProjectExt
import BeamcProofs.Sim.BeamToSsa.LiftBifFailure
import BeamcProofs.Top.LiftBitCreateRows
import Batteries.Tactic.OpenPrivate

/-!
# Handler-tolerant lift link (`NarrowExtLink`)

`LiftF0ExtLink.f0_ext_link_nif` assumes `noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none`
throughout a function, which keeps `General.ext_of_run` tied to handler-free F0 rows.

This module generalizes the row-by-row pairing between `CoreToFullSsa.programExt` and
`LiftSsaExt.program` to `NarrowInstr` / `NarrowTerm` / `NarrowFunction`, which additionally admit:
* `GetException` landing rows (`.landing .tryHandler`),
* `ReRaise` rows with no edge or with an exception edge into a handler block,
* calls with an exception edge into a handler block (`.caughtCall`),
* `Raise tag reason` terminators for any `tag` in `CoreToFullSsa.exceptionClass` (`throw`, `error`,
  `exit`).

It drops the unused `LiftVertical.Representable` conjunct and has zero dependency on
`LiftF0Rows` / `LiftF0Block` (`admitted_not_push`, `admitted_not_handler`).
-/

namespace BeamcProofs.Top.NarrowExtLink

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (RefInstr RefTerm RefTermExt RefFunctionExt RefInstrNif
  RefFunctionNif NifStartQuery CmpRow ConsRow TestRow MapRow RefTermNif SwitchTerm)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink (R query_pair cmp_pair cons_pair
  test_pair map_pair forall₂_append forall₂_flatten foldl_append_toList instr_edge_of_ref)
open private block moduleCode extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open CoreToFullSsa.Internal (placeFunctions moduleLayout)

variable {funIndex : Option CoreToFullSsa.FunIndexTable}

/-- A `CallBif` whose failure edge targets a parameterless non-handler block (`bifFailure`). -/
def BifFailRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .CallBif _ _ _ _ (some e) =>
    CoreToFullSsa.handlerAt f e = none ∧
      ∃ b, f.blocks.val[e.val]? = some b ∧ b.params.val = []
  | _ => False

/-- The seven receive primitives accepted with no exception edge, plus `RecvRemove`. -/
def RecvPrimRow : ssa.SsaInstr → Prop
  | .RecvRemove
  | .Prim _ .RecvNext _ none
  | .Prim _ .RecvTimeout _ none
  | .Prim _ .CheckTimeout _ none
  | .Prim _ .RecvMarkerReserve _ none
  | .Prim _ .RecvMarkerBind _ none
  | .Prim _ .RecvMarkerUse _ none
  | .Prim _ .RecvMarkerClear _ none => True
  | _ => False

/-- A `RecvPeek` whose destination and flag have types `Term` and `Bool`. -/
def RecvPeekRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .RecvPeek msg flag =>
    f.val_types.val[msg.val]? = some .Term ∧ f.val_types.val[flag.val]? = some .Bool
  | _ => False

/-- A float instruction accepted in the narrow certified build (`ConstFloatBits`, `FloatBox`,
`FloatUnbox`, `FloatFromTerm`, and `FloatArith` for `Add`/`Sub`/`Mul`/`Div`/`Neg`). -/
def FloatRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .ConstFloatBits dst _ =>
    f.val_types.val[dst.val]? = some .F64 ∨ f.val_types.val[dst.val]? = some .Term
  | .Prim _ .FloatBox _ none
  | .Prim _ .FloatUnbox _ none => True
  | .Prim _ .FloatFromTerm _ fail
  | .Prim _ (.FloatArith .Add) _ fail
  | .Prim _ (.FloatArith .Sub) _ fail
  | .Prim _ (.FloatArith .Mul) _ fail
  | .Prim _ (.FloatArith .Div) _ fail
  | .Prim _ (.FloatArith .Neg) _ fail =>
    fail = none ∨ ∃ e row, fail = some e ∧ f.blocks.val[e.val]? = some row ∧ row.params.val = []
  | _ => False

/-- A `bs_match` family instruction accepted in the narrow certified build (`BsMatchPrimOk`). -/
def BsMatchRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim _ .BsStartMatch _ fail
  | .Prim _ .BsGetTail _ fail
  | .Prim _ .BsGetPosition _ fail
  | .Prim _ .BsSetPosition _ fail =>
    fail = none ∨ ∃ e row, fail = some e ∧ f.blocks.val[e.val]? = some row ∧ row.params.val = []
  | .Prim _ (.BsGet kind _ flags) _ fail =>
    (kind = .Integer ∨ (kind = .Float ∧ (flags &&& 256#u32) = 0#u32) ∨
      kind = .Binary ∨ kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧
    (fail = none ∨ ∃ e row, fail = some e ∧ f.blocks.val[e.val]? = some row ∧ row.params.val = [])
  | .Prim _ (.BsSkip kind _ _) _ fail =>
    (kind = .Integer ∨ kind = .Utf8 ∨ kind = .Utf16 ∨ kind = .Utf32) ∧
    (fail = none ∨ ∃ e row, fail = some e ∧ f.blocks.val[e.val]? = some row ∧ row.params.val = [])
  | .Prim dsts (.BsEnsureAtLeast _ _) _ none
  | .Prim dsts (.BsEnsureExactly _) _ none
  | .Prim dsts (.BsEqual _ _) _ none =>
    ∃ dst, dsts.val = [dst] ∧ f.val_types.val[dst.val]? = some .Bool
  | _ => False

/-- Tail primitive rows admitted by `Narrow.TailPrimOk`: `BsInitWritable` (no edge) and
`MapPutAssoc`/`MapPutExact` carrying a failure edge to a parameterless block. -/
def TailPrimRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .Prim _ .BsInitWritable _ none => True
  | .Prim _ .MapPutAssoc _ (some e)
  | .Prim _ .MapPutExact _ (some e)
  | .Prim _ (.UpdateRecord _ _ _) _ (some e) =>
    ∃ row, f.blocks.val[e.val]? = some row ∧ row.params.val = []
  | .Prim _ .RawRaise _ none => True
  | .Prim _ .RawRaise _ (some e) =>
    ∃ row, f.blocks.val[e.val]? = some row ∧ row.params.val = []
  | _ => False

/-- A `RecvWait` whose timeout operand and block are either both absent or both present with a
parameterless timeout block. -/
def RecvWaitRow (f : ssa.SsaFunction) : ssa.SsaInstr → Prop
  | .RecvWait none none => True
  | .RecvWait (some _) (some timedOut) =>
    ∃ row, f.blocks.val[timedOut.val]? = some row ∧ row.params.val = []
  | _ => False

/-- `RecvWait` appears only as the last instruction of a block body. -/
def WaitOnlyAtEnd : List ssa.SsaInstr → Prop
  | [] => True
  | [_] => True
  | i :: r :: rs => (∀ tm tb, i ≠ .RecvWait tm tb) ∧ WaitOnlyAtEnd (r :: rs)

/-- `RecvWait` appears only as the last instruction of a block whose terminator is a valid `Jump`. -/
def RecvWaitOk (f : ssa.SsaFunction) (b : ssa.SsaBlock) : Prop :=
  WaitOnlyAtEnd b.instrs.val ∧
  ∀ i ∈ b.instrs.val, ∀ tm tb, i = .RecvWait tm tb →
    ∃ dst args row, b.term = .Jump dst args ∧ f.blocks.val[dst.val]? = some row ∧
      row.params.val.length = args.val.length

/-- A production instruction accepted by both `CoreToFullSsa.instrExt` and `LiftSsaExt.instr`,
without requiring the function to be handler-free. -/
def NarrowInstr (link : CoreToFullSsa.Link) (f : ssa.SsaFunction) (i : ssa.SsaInstr) : Prop :=
  (RefInstr link f i ∧ ∀ e, ssa.verify.instr_edge i = Result.ok (some e) →
    CoreToFullSsa.handlerAt f e = none) ∨
  NifStartQuery f i ∨
  CmpRow f i ∨
  ConsRow i ∨
  TestRow f i ∨
  (∃ dsts, i = .Prim dsts .GetException (alloc.vec.Vec.new ssa.ValId) none) ∨
  (∃ dsts args fail, i = .Prim dsts .ReRaise args fail ∧
    (fail = none ∨ ∃ e row, fail = some e ∧ f.blocks.val[e.val]? = some row ∧
      row.params.val = [] ∧ (CoreToFullSsa.handlerAt f e).isSome)) ∨
  (∃ ordinary e, CoreToFullSsa.callEdge i = some (ordinary, e) ∧
    (CoreToFullSsa.handlerAt f e).isSome ∧
    ∀ base entry, ∃ call, CoreToFullSsa.instr f base entry ordinary link = some (.control call)) ∨
  MapRow f i ∨
  BifFailRow f i ∨
  (∃ dsts unit segs args, i = .Prim dsts (.BsCreateBin unit segs) args none ∧
    ∀ ops : List FullSsa.Operand, ops.length = args.val.length →
      ∃ tsegs tops, CoreToFullSsa.createBinWithUtf segs.val ops = some (tsegs, tops)) ∨
  RecvPrimRow i ∨
  RecvPeekRow f i ∨
  RecvWaitRow f i ∨
  FloatRow f i ∨
  BsMatchRow f i ∨
  TailPrimRow f i

/-- A terminator accepted by both `CoreToFullSsa.termBlockExt` and `LiftSsaExt.termBlock`. -/
def NarrowTerm (link : CoreToFullSsa.Link) (f : ssa.SsaFunction) (t : ssa.SsaTerm) : Prop :=
  RefTermNif link f t ∨
  (∃ tag reason cls, t = .Raise tag reason ∧ CoreToFullSsa.exceptionClass tag = some cls)

/-- A function whose blocks consist solely of `NarrowInstr` rows and `NarrowTerm` terminators. -/
def NarrowFunction (link : CoreToFullSsa.Link) (f : ssa.SsaFunction) : Prop :=
  f.blocks.val ≠ [] ∧
    ∀ b ∈ f.blocks.val,
      (∀ i ∈ b.instrs.val, NarrowInstr link f i) ∧ RecvWaitOk f b ∧ NarrowTerm link f b.term

/-- Every `RefInstrNif` row in a handler-free function is a `NarrowInstr`. -/
theorem narrowInstr_of_refInstrNif {link : CoreToFullSsa.Link} {f : ssa.SsaFunction}
    {i : ssa.SsaInstr} (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none)
    (ok : RefInstrNif link f i) : NarrowInstr link f i := by
  rcases ok with ref | q | c | co | t | mp | bf
  · exact .inl ⟨ref, fun e _ => noHandler e⟩
  · exact .inr (.inl q)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl co)))
  · exact .inr (.inr (.inr (.inr (.inl t))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl mp))))))))
  · cases i with
    | CallBif dst m n args exc =>
      cases exc with
      | none => exact bf.elim
      | some e => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨noHandler e, bf⟩)))))))))
    | _ => exact bf.elim

/-- Every `RefFunctionNif` function (necessarily handler-free) is a `NarrowFunction`. -/
theorem narrowFunction_of_refFunctionNif {link : CoreToFullSsa.Link} {f : ssa.SsaFunction}
    (ok : RefFunctionNif link f) : NarrowFunction link f := by
  obtain ⟨nonempty, rows⟩ := ok
  have noHandler := CoreToFullSsa.noHandler_of_nif_rows (fun b member => (rows b member).1)
  have noWait : ∀ b ∈ f.blocks.val, RecvWaitOk f b := by
    intro b hb
    have noneHere : ∀ i ∈ b.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb := by
      intro i hi tm tb heq
      subst heq
      rcases (rows b hb).1 _ hi with ref | q | c | co | t | mp | bf
      all_goals try exact ref.elim
      all_goals try exact q.elim
      all_goals try exact c.elim
      all_goals try exact co.elim
      all_goals try exact t.elim
      all_goals try exact mp.elim
      all_goals try exact bf.elim
    have onlyEnd : ∀ is : List ssa.SsaInstr, (∀ i ∈ is, ∀ tm tb, i ≠ .RecvWait tm tb) →
        WaitOnlyAtEnd is := by
      intro is
      induction is with
      | nil => intro _; trivial
      | cons x xs ih =>
        intro h
        cases xs with
        | nil => trivial
        | cons y ys =>
          exact ⟨h x List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩
    exact ⟨onlyEnd b.instrs.val noneHere, fun i hi tm tb heq => absurd heq (noneHere i hi tm tb)⟩
  exact ⟨nonempty, fun b member =>
    ⟨fun i hi => narrowInstr_of_refInstrNif noHandler ((rows b member).1 i hi),
     noWait b member, .inl (rows b member).2⟩⟩

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa in
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- A `RefInstr` whose failure edge (if any) is not a handler block pairs identically across
`instrExt` and `LiftSsaExt.instr`. -/
theorem ref_pair_of_edge {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {i : ssa.SsaInstr} (ref : RefInstr link f i) :
    ∃ r, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some (R r) := by
  obtain ⟨r, run⟩ := Option.isSome_iff_exists.mp
    (CoreToFullSsa.instr_isSome (base := base) (entry := entry) ref)
  have noEdge : ssa.verify.instr_edge i = Result.ok none := instr_edge_of_ref ref
  have callNone : CoreToFullSsa.callEdge i = none := by
    cases i <;> simp_all [ssa.verify.instr_edge, CoreToFullSsa.callEdge]
  have rawNone : CoreToFullSsa.rawFailure i = none :=
    Result.ok_injective ((CoreToFullSsa.rawFailure_eq i).symm.trans noEdge)
  refine ⟨r, ?_, LiftSsaExt.instr_reference run noEdge⟩
  cases r with
  | prim body =>
    simp [CoreToFullSsa.instrExt, callNone, run, rawNone, CoreToFullSsa.primitiveBlock,
      CoreToFullSsa.lowerPrimitive]
  | control old => simp [CoreToFullSsa.instrExt, callNone, run]
  | ext body => exact absurd run CoreToFullSsa.instr_not_ext

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa in
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- Both `instrExt` and `LiftSsaExt.instr` succeed on a `NarrowInstr`. -/
theorem narrow_instr_some {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} (resume : Option FullSsa.Edge)
    {i : ssa.SsaInstr} (ok : NarrowInstr link f i)
    (waitOk : ∀ tm tb, i = .RecvWait tm tb → resume.isSome) :
    (CoreToFullSsa.instrExt names f base entry i link resume).isSome ∧
      (LiftSsaExt.instr names f base entry i link).isSome := by
  rcases ok with ⟨ref, _⟩ | query | cmp | cons | test | ⟨dsts, rfl⟩ |
      ⟨dsts, args, fail, rfl, failOk⟩ | ⟨ordinary, e, isCall, isHandler, hasCall⟩ | mp | bf |
      ⟨dsts, unit, segs, args, rfl, valid⟩ | rp | pk | wt | flt | bsm | tl
  · obtain ⟨r, hr, gr⟩ := ref_pair_of_edge (names := names) (base := base) (entry := entry)
      (resume := resume) ref
    exact ⟨by rw [hr]; rfl, by rw [gr]; rfl⟩
  · obtain ⟨r, hr, gr⟩ := query_pair (names := names) (base := base) (entry := entry)
      (resume := resume) query
    exact ⟨by rw [hr]; rfl, by rw [gr]; rfl⟩
  · cases i with
    | Prim dsts op args fail =>
      cases op <;> cases fail <;> simp only [CmpRow] at cmp
      obtain ⟨r, l, hr, gr, _⟩ := cmp_pair cmp
      exact ⟨by rw [hr]; rfl, by rw [gr]; rfl⟩
    | _ => simp only [CmpRow] at cmp
  · obtain ⟨r, l, hr, gr, _⟩ := cons_pair cons
    exact ⟨by rw [hr]; rfl, by rw [gr]; rfl⟩
  · obtain ⟨r, l, hr, gr, _⟩ := test_pair test
    exact ⟨by rw [hr]; rfl, by rw [gr]; rfl⟩
  · constructor
    · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim]
    · simp [LiftSsaExt.landing_instruction .tryHandler dsts]
  · rcases failOk with rfl | ⟨e, row, rfl, found, empty, isHandler⟩
    · constructor
      · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr,
          CoreToFullSsa.prim, CoreToFullSsa.rawFailure, CoreToFullSsa.primitiveBlock,
          CoreToFullSsa.lowerPrimitive, continuation]
      · have h := LiftSsaExt.instr_reference (names := names) (f := f) (base := base)
          (entry := entry) (link := link) (i := .Prim dsts .ReRaise args none)
          (old := .prim ⟨.reRaise, args.val.map (CoreToFullSsa.operand entry),
            dsts.val.map (CoreToFullSsa.slot entry), none⟩)
          (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, continuation]) (by rfl)
        rw [h]; rfl
    · obtain ⟨hk, hka⟩ := Option.isSome_iff_exists.mp isHandler
      have ht : CoreToFullSsa.exceptionTarget f base e =
          some ⟨CoreToFullSsa.blockPc f base e.val, hk⟩ := by
        simp [CoreToFullSsa.exceptionTarget, hka]
      have next : continuation f base (some e) = some (some (CoreToFullSsa.blockPc f base e.val)) := by
        simp [continuation, found, empty]
      constructor
      · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr,
          CoreToFullSsa.prim, CoreToFullSsa.rawFailure, CoreToFullSsa.primitiveBlock, next, ht]
      · have h := LiftSsaExt.runtime_raise_instruction (names := names) (link := link)
          (entry := entry) (dsts := dsts) (args := args) false found empty ht
        simp [show (if false then ssa.PrimOp.RawRaise else ssa.PrimOp.ReRaise) = .ReRaise from rfl] at h
        rw [h]; rfl
  · obtain ⟨hk, hka⟩ := Option.isSome_iff_exists.mp isHandler
    have ht : CoreToFullSsa.exceptionTarget f base e =
        some ⟨CoreToFullSsa.blockPc f base e.val, hk⟩ := by
      simp [CoreToFullSsa.exceptionTarget, hka]
    obtain ⟨call, hcall⟩ := hasCall base entry
    constructor
    · simp [CoreToFullSsa.instrExt, isCall, ht, hcall]
    · simp [LiftSsaExt.instr, isCall, ht, hcall]
  · cases i with
    | Prim dsts op args exc =>
      cases op <;> cases exc <;> try exact mp.elim
      case MapPutAssoc.none =>
        simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
          CoreToFullSsa.instr, CoreToFullSsa.prim, continuation, CoreToFullSsa.rawFailure,
          LiftSsaExt.rawFailure, CoreToFullSsa.primitiveBlock, primitiveBlock]
      case MapPutExact.none =>
        simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
          CoreToFullSsa.instr, CoreToFullSsa.prim, continuation, CoreToFullSsa.rawFailure,
          LiftSsaExt.rawFailure, CoreToFullSsa.primitiveBlock, primitiveBlock]
      case UpdateRecord.none size idxs inplace =>
        simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
          CoreToFullSsa.instr, CoreToFullSsa.prim, continuation, CoreToFullSsa.rawFailure,
          LiftSsaExt.rawFailure, CoreToFullSsa.primitiveBlock, primitiveBlock]
      case MapGetElements.some e =>
        obtain ⟨b, found, empty⟩ := mp
        have next := LiftSsaExt.continuation_some (base := base) found empty
        have hraw : CoreToFullSsa.rawFailure (.Prim dsts .MapGetElements args (some e)) = some e := rfl
        have hraw' : LiftSsaExt.rawFailure (.Prim dsts .MapGetElements args (some e)) = some e := rfl
        have hce : CoreToFullSsa.callEdge (.Prim dsts .MapGetElements args (some e)) = none := rfl
        have hce' : LiftSsaExt.callEdge (.Prim dsts .MapGetElements args (some e)) = none := rfl
        simp only [CoreToFullSsa.instrExt, LiftSsaExt.instr, hce, hce', CoreToFullSsa.instr,
          CoreToFullSsa.prim, next, hraw, hraw', CoreToFullSsa.primitiveBlock,
          primitiveBlock]
        cases hH : CoreToFullSsa.exceptionTarget f base e <;> simp [hH]
    | _ => exact mp.elim
  · cases i with
    | CallBif dst m n args exc =>
      cases exc with
      | none => exact bf.elim
      | some e =>
        obtain ⟨noH, b, found, empty⟩ := bf
        have notH : CoreToFullSsa.exceptionTarget f base e = none := by
          simp [CoreToFullSsa.exceptionTarget, noH]
        constructor
        · rw [LiftBifFailure.instrExt_callBif_failure notH found empty]; rfl
        · rw [LiftBifFailure.instr_callBif_failure notH found empty]; rfl
    | _ => exact bf.elim
  · obtain ⟨tsegs, tops, hsplit⟩ := valid (args.val.map (CoreToFullSsa.operand entry)) (by simp)
    have hprim : ∀ ctx, CoreToFullSsa.primitiveWithOperands ctx (.BsCreateBin unit segs)
        (args.val.map (CoreToFullSsa.operand entry)) = some (.reference (.bsCreateBin tsegs), tops) := by
      intro ctx
      cases plain : segs.val.mapM CoreToFullSsa.createBinSegment with
      | none =>
        simp [CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.prim,
          plain, hsplit]
      | some bin =>
        obtain ⟨rfl, rfl⟩ := LiftBitCreateRows.with_utf_plain segs.val _ plain hsplit
        simp [CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.prim, plain]
    have hprimL : LiftSsaExt.primitiveWithOperands names (.BsCreateBin unit segs)
        (args.val.map (CoreToFullSsa.operand entry)) = some (.reference (.bsCreateBin tsegs), tops) :=
      LiftBitCreateRows.create_operands names unit hsplit
    constructor
    · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
        hprim, CoreToFullSsa.rawFailure, CoreToFullSsa.primitiveBlock,
        CoreToFullSsa.lowerPrimitive, continuation]
    · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
        hprimL, LiftSsaExt.rawFailure, primitiveBlock, continuation]
  · cases i with
    | RecvRemove =>
      constructor
      · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr,
          CoreToFullSsa.rawFailure, CoreToFullSsa.primitiveBlock, CoreToFullSsa.lowerPrimitive]
      · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
          LiftSsaExt.rawFailure, primitiveBlock]
    | Prim dsts op args fail =>
      cases op <;> cases fail <;> try exact rp.elim
      all_goals
        constructor
        · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr,
            CoreToFullSsa.prim, CoreToFullSsa.primExt, CoreToFullSsa.primitiveWithOperands,
            CoreToFullSsa.rawFailure, CoreToFullSsa.primitiveBlock,
            CoreToFullSsa.lowerPrimitive, continuation]
        · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
            CoreToFullSsa.prim, LiftSsaExt.prim, LiftSsaExt.primitiveWithOperands,
            LiftSsaExt.rawFailure, primitiveBlock, continuation]
    | _ => exact rp.elim
  · cases i with
    | RecvPeek msg flag =>
      obtain ⟨hmsg, hflag⟩ := pk
      constructor
      · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, hmsg, hflag]
      · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, hmsg, hflag]
    | _ => exact pk.elim
  · cases i with
    | RecvWait tm tb =>
      obtain ⟨next, hnext⟩ := Option.isSome_iff_exists.mp (waitOk tm tb rfl)
      cases tm <;> cases tb <;> try exact wt.elim
      · constructor
        · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, hnext]
        · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr]
      · rename_i dur timedOut
        obtain ⟨row, hrow, hparams⟩ := wt
        have hedge : CoreToFullSsa.edge f base entry timedOut [] =
            some ⟨CoreToFullSsa.blockPc f base timedOut.val, []⟩ := by
          simp [CoreToFullSsa.edge, hrow, hparams]
        constructor
        · simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, hedge, hnext]
        · simp [LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr, hedge]
    | _ => exact wt.elim
  · cases i with
    | ConstFloatBits dst bits =>
      have hi : ∃ row, CoreToFullSsa.instr f base entry (.ConstFloatBits dst bits) link = some row := by
        simp only [CoreToFullSsa.instr]
        change ∃ row, (match f.val_types.val[dst.val]? with
          | some .Term => some _
          | some .F64 => some _
          | _ => none) = some row
        rcases flt with ht | ht <;> rw [ht] <;> exact ⟨_, rfl⟩
      obtain ⟨row, hrow⟩ := hi
      constructor <;>
        simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
          hrow, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
          CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive] <;>
        cases row <;> rfl
    | Prim dsts op args fail =>
      cases op <;> try exact flt.elim
      case FloatBox =>
        cases fail <;> try exact flt.elim
        constructor <;>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt,
            CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
      case FloatUnbox =>
        cases fail <;> try exact flt.elim
        constructor <;>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt,
            CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
      case FloatFromTerm =>
        rcases flt with rfl | ⟨e, row, rfl, hrow, hparams⟩
        · constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt,
              CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
        · have hedge : continuation f base (some e) = some (some (CoreToFullSsa.blockPc f base e.val)) := by
            simp [continuation, hrow, hparams]
          constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt,
              CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, hedge]
      case FloatArith fo =>
        cases fo <;> try exact flt.elim
        all_goals
          rcases flt with rfl | ⟨e, row, rfl, hrow, hparams⟩
          · constructor <;>
              simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
                CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt, LiftSsaExt.prim,
                CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
                CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
                CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
          · have hedge : continuation f base (some e) = some (some (CoreToFullSsa.blockPc f base e.val)) := by
              simp [continuation, hrow, hparams]
            constructor <;>
              simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
                CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt, LiftSsaExt.prim,
                CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
                CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
                CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, hedge]
    | _ => exact flt.elim
  · cases i with
    | Prim dsts op args fail =>
      cases op <;> try exact bsm.elim
      case BsStartMatch | BsGetTail | BsGetPosition | BsSetPosition =>
        rcases bsm with rfl | ⟨e, row, rfl, hrow, hparams⟩
        · constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt,
              CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
        · have hedge : continuation f base (some e) = some (some (CoreToFullSsa.blockPc f base e.val)) := by
            simp [continuation, hrow, hparams]
          constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt,
              CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, hedge]
      case BsGet kind unit flags =>
        rcases bsm with ⟨hk, hfail⟩
        have hprimExt : (CoreToFullSsa.primExt names (ssa.PrimOp.BsGet kind unit flags)).isSome := by
          rcases hk with rfl | ⟨rfl, hfl⟩ | rfl | rfl | rfl | rfl
          · simp [CoreToFullSsa.primExt, CoreToFullSsa.prim, CoreToFullSsa.getInteger]
          · have htb : flags.val.testBit 8 = false := by
              have h0 : (flags.val &&& 256) = 0 := by
                have := congrArg UScalar.val hfl
                simpa [UScalar.val_and] using this
              have hb : (flags.val &&& 256).testBit 8 = false := by rw [h0]; rfl
              rw [Nat.testBit_and] at hb
              have h256 : (256 : Nat).testBit 8 = true := by decide
              simpa [h256] using hb
            simp [CoreToFullSsa.primExt, CoreToFullSsa.prim, CoreToFullSsa.getFloat, htb]
          all_goals simp [CoreToFullSsa.primExt, CoreToFullSsa.prim]
        have hprimLift : (LiftSsaExt.prim names (ssa.PrimOp.BsGet kind unit flags)).isSome := by
          rcases hk with rfl | ⟨rfl, hfl⟩ | rfl | rfl | rfl | rfl
          · rfl
          · have htb : flags.val.testBit 8 = false := by
              have h0 : (flags.val &&& 256) = 0 := by
                have := congrArg UScalar.val hfl
                simpa [UScalar.val_and] using this
              have hb : (flags.val &&& 256).testBit 8 = false := by rw [h0]; rfl
              rw [Nat.testBit_and] at hb
              have h256 : (256 : Nat).testBit 8 = true := by decide
              simpa [h256] using hb
            simp [LiftSsaExt.prim, CoreToFullSsa.prim, CoreToFullSsa.getFloat, htb]
          all_goals simp [LiftSsaExt.prim, CoreToFullSsa.prim]
        obtain ⟨pe, hpe⟩ := Option.isSome_iff_exists.mp hprimExt
        obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.mp hprimLift
        rcases hfail with rfl | ⟨e, row, rfl, hrow, hparams⟩
        · constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, hpe, hpl,
              CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
              CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
        · have hedge : continuation f base (some e) = some (some (CoreToFullSsa.blockPc f base e.val)) := by
            simp [continuation, hrow, hparams]
          constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, hpe, hpl,
              CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
              CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, hedge]
      case BsSkip kind unit flags =>
        rcases bsm with ⟨hk, hfail⟩
        have hprimExt : (CoreToFullSsa.primExt names (ssa.PrimOp.BsSkip kind unit flags)).isSome := by
          rcases hk with rfl | rfl | rfl | rfl <;> simp [CoreToFullSsa.primExt, CoreToFullSsa.prim]
        have hprimLift : (LiftSsaExt.prim names (ssa.PrimOp.BsSkip kind unit flags)).isSome := by
          rcases hk with rfl | rfl | rfl | rfl <;> simp [LiftSsaExt.prim, CoreToFullSsa.prim]
        obtain ⟨pe, hpe⟩ := Option.isSome_iff_exists.mp hprimExt
        obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.mp hprimLift
        rcases hfail with rfl | ⟨e, row, rfl, hrow, hparams⟩
        · constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, hpe, hpl,
              CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
              CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
        · have hedge : continuation f base (some e) = some (some (CoreToFullSsa.blockPc f base e.val)) := by
            simp [continuation, hrow, hparams]
          constructor <;>
            simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
              CoreToFullSsa.instr, CoreToFullSsa.prim, hpe, hpl,
              CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
              CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
              CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, hedge]
      case BsEnsureAtLeast bits unit =>
        cases fail <;> try exact bsm.elim
        obtain ⟨dst, hdst, hty⟩ := bsm
        constructor <;>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt, LiftSsaExt.prim,
            CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
            CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive,
            CoreToFullSsa.boolRep, hdst, hty, continuation]
      case BsEnsureExactly bits =>
        cases fail <;> try exact bsm.elim
        obtain ⟨dst, hdst, hty⟩ := bsm
        constructor <;>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt, LiftSsaExt.prim,
            CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
            CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive,
            CoreToFullSsa.boolRep, hdst, hty, continuation]
      case BsEqual bits value =>
        cases fail <;> try exact bsm.elim
        obtain ⟨dst, hdst, hty⟩ := bsm
        constructor <;>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt, LiftSsaExt.prim,
            CoreToFullSsa.testPrim, CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
            CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive,
            CoreToFullSsa.boolRep, hdst, hty, continuation]
    | _ => exact bsm.elim
  · cases i with
    | Prim dsts op args fail =>
      cases op <;> try exact tl.elim
      case BsInitWritable =>
        cases fail <;> try exact tl.elim
        constructor <;>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.primExt, LiftSsaExt.prim,
            CoreToFullSsa.primitiveWithOperands, LiftSsaExt.primitiveWithOperands,
            CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, CoreToFullSsa.lowerPrimitive, continuation]
      case MapPutAssoc =>
        cases fail with
        | none => exact tl.elim
        | some e =>
          obtain ⟨row, hrow, hparams⟩ := tl
          have next := LiftSsaExt.continuation_some (base := base) hrow hparams
          simp only [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, next, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock]
          cases hH : CoreToFullSsa.exceptionTarget f base e <;> simp [hH]
      case MapPutExact =>
        cases fail with
        | none => exact tl.elim
        | some e =>
          obtain ⟨row, hrow, hparams⟩ := tl
          have next := LiftSsaExt.continuation_some (base := base) hrow hparams
          simp only [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, next, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock]
          cases hH : CoreToFullSsa.exceptionTarget f base e <;> simp [hH]
      case UpdateRecord size idxs inplace =>
        cases fail with
        | none => exact tl.elim
        | some e =>
          obtain ⟨row, hrow, hparams⟩ := tl
          have next := LiftSsaExt.continuation_some (base := base) hrow hparams
          simp only [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, next, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock]
          cases hH : CoreToFullSsa.exceptionTarget f base e <;> simp [hH]
      case RawRaise =>
        cases fail with
        | none =>
          simp [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock, continuation]
        | some e =>
          obtain ⟨row, hrow, hparams⟩ := tl
          have next := LiftSsaExt.continuation_some (base := base) hrow hparams
          simp only [CoreToFullSsa.instrExt, LiftSsaExt.instr, CoreToFullSsa.callEdge, LiftSsaExt.callEdge,
            CoreToFullSsa.instr, CoreToFullSsa.prim, next, CoreToFullSsa.rawFailure, LiftSsaExt.rawFailure,
            CoreToFullSsa.primitiveBlock, primitiveBlock]
          cases hH : CoreToFullSsa.exceptionTarget f base e <;> simp [hH]
    | _ => exact tl.elim

/-- Both `bodyExt` and `mapM LiftSsaExt.instr` succeed on a list of `NarrowInstr` rows. -/
theorem narrow_body_some {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} (resume : Option FullSsa.Edge) :
    ∀ (is : List ssa.SsaInstr),
      (∀ i ∈ is, NarrowInstr link f i) →
      WaitOnlyAtEnd is →
      ((∃ i ∈ is, ∃ tm tb, i = .RecvWait tm tb) → resume.isSome) →
      (CoreToFullSsa.bodyExt names f base entry link resume is).isSome ∧
        (is.mapM (fun i => LiftSsaExt.instr names f base entry i link)).isSome
  | [], _, _, _ => ⟨by simp [CoreToFullSsa.bodyExt], rfl⟩
  | i :: rest, ok, onlyEnd, waitRes => by
    have hwaitRest : WaitOnlyAtEnd rest := by
      cases rest with
      | nil => trivial
      | cons r rs => exact onlyEnd.2
    obtain ⟨hrows, grows⟩ := narrow_body_some (names := names) (base := base)
      (entry := entry) resume rest (fun j hj => ok j (List.mem_cons_of_mem _ hj)) hwaitRest
      (fun ⟨j, hj, tm, tb, heq⟩ => waitRes ⟨j, List.mem_cons_of_mem _ hj, tm, tb, heq⟩)
    have hwaitHead : ∀ tm tb, i = .RecvWait tm tb → (if rest.isEmpty then resume else none).isSome := by
      intro tm tb heq
      cases rest with
      | nil => exact waitRes ⟨i, List.mem_cons_self, tm, tb, heq⟩
      | cons r rs => exact absurd heq (onlyEnd.1 tm tb)
    obtain ⟨hr, gr⟩ := narrow_instr_some (names := names) (base := base) (entry := entry)
      (if rest.isEmpty then resume else none) (ok i List.mem_cons_self) hwaitHead
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨l, gr⟩ := Option.isSome_iff_exists.mp gr
    obtain ⟨rows, hrows⟩ := Option.isSome_iff_exists.mp hrows
    obtain ⟨ls, grows⟩ := Option.isSome_iff_exists.mp grows
    constructor
    · unfold CoreToFullSsa.bodyExt; rw [hr, hrows]; rfl
    · rw [List.mapM_cons, gr, grows]; rfl

/-- Both `termBlockExt` and `LiftSsaExt.termBlock` succeed on a `NarrowTerm`. -/
theorem narrow_termBlock_some {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {t : ssa.SsaTerm} (pc : Nat) (ok : NarrowTerm link f t) :
    (CoreToFullSsa.termBlockExt f base entry t link pc).isSome ∧
      (LiftSsaExt.termBlock f base entry t link).isSome := by
  rcases ok with nif | ⟨tag, reason, cls, rfl, hcls⟩
  · rcases nif with (ref | ⟨reason, rfl⟩) | sw
    · obtain ⟨t', run⟩ := Option.isSome_iff_exists.mp
        (CoreToFullSsa.term_isSome (base := base) (entry := entry) (localEntry := fun _ => none)
          (link := link) ref)
      exact ⟨by simp [CoreToFullSsa.termBlockExt_of_term run],
        by simp [LiftSsaExt.termBlock_reference (LiftSsaExt.term_reference run)]⟩
    · constructor
      · simp [CoreToFullSsa.termBlockExt_raise CoreToFullSsa.exceptionClass_error]
      · simp [LiftSsaExt.termBlock, CoreToFullSsa.liftTerm_eq, CoreToFullSsa.termExt,
          CoreToFullSsa.exceptionClass_error]
    · cases t <;> simp only [SwitchTerm] at sw
      rename_i value kind cs target args
      obtain ⟨_, caseOk, b, atB, arB⟩ := sw
      obtain ⟨lowered, hl⟩ := CoreToFullSsa.mapM_isSome
        (g := fun c : ssa.SwitchCase => (CoreToFullSsa.edge f base entry c.target c.args.val).map
          (CoreToFullSsa.switchKey c.key, ·))
        (xs := cs.val) (fun c m => by
          obtain ⟨b', h1, h2⟩ := caseOk c m
          simp [CoreToFullSsa.edge, h1, h2])
      obtain ⟨fb, hfb⟩ : ∃ e, CoreToFullSsa.edge f base entry target args.val = some e :=
        Option.isSome_iff_exists.mp (by simp [CoreToFullSsa.edge, atB, arB])
      exact ⟨by simp [CoreToFullSsa.termBlockExt, hl, hfb],
        by simp [LiftSsaExt.termBlock, hl, hfb]⟩
  · constructor
    · simp [CoreToFullSsa.termBlockExt_raise hcls]
    · simp [LiftSsaExt.termBlock, CoreToFullSsa.liftTerm_eq, CoreToFullSsa.termExt, hcls]

/-- Both `blockExt` and `LiftSsaExt.block` succeed on a block of `NarrowInstr` rows ending in a
`NarrowTerm`. -/
theorem narrow_block_some {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {b : ssa.SsaBlock} (index : Nat)
    (instrs : ∀ ins ∈ b.instrs.val, NarrowInstr link f ins)
    (waitOk : RecvWaitOk f b) (last : NarrowTerm link f b.term) :
    (CoreToFullSsa.blockExt names f base entry link b index).isSome ∧
      (block names f base entry link b).isSome := by
  obtain ⟨hb, glb⟩ := narrow_body_some (names := names) (base := base) (entry := entry)
    (link := link) (CoreToFullSsa.resumeEdge f base entry b.term) b.instrs.val instrs waitOk.1
    (fun ⟨i, hi, tm, tb, heq⟩ => by
      obtain ⟨dst, args, row, hterm, hrow, hparams⟩ := waitOk.2 i hi tm tb heq
      simp [CoreToFullSsa.resumeEdge, hterm, CoreToFullSsa.edge, hrow, hparams])
  obtain ⟨ht, glt⟩ := narrow_termBlock_some (base := base) (entry := entry)
    (CoreToFullSsa.blockPc f base index + b.instrs.val.length) last
  obtain ⟨body, bodyExtRun⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨lbody, liftRun⟩ := Option.isSome_iff_exists.mp glb
  obtain ⟨tail, tailExt⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨ltail, tailLift⟩ := Option.isSome_iff_exists.mp glt
  exact ⟨by simp [CoreToFullSsa.blockExt, bodyExtRun, tailExt],
    by simp [block, liftRun, tailLift]⟩

theorem narrow_zipIdx_some {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} :
    ∀ (xs : List ssa.SsaBlock) (n : Nat),
      (∀ b ∈ xs, (∀ ins ∈ b.instrs.val, NarrowInstr link f ins) ∧ RecvWaitOk f b ∧
        NarrowTerm link f b.term) →
      ((xs.zipIdx n).mapM
          (fun bi => CoreToFullSsa.blockExt names f base entry link bi.1 bi.2)).isSome ∧
        (xs.mapM (block names f base entry link)).isSome
  | [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, n, rows => by
    obtain ⟨hr, gr⟩ := narrow_block_some (names := names) (base := base)
      (entry := entry) n (rows x List.mem_cons_self).1 (rows x List.mem_cons_self).2.1
      (rows x List.mem_cons_self).2.2
    obtain ⟨hrs, grs⟩ := narrow_zipIdx_some (names := names) (base := base)
      (entry := entry) xs (n + 1) (fun b hb => rows b (List.mem_cons_of_mem _ hb))
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨l, gr⟩ := Option.isSome_iff_exists.mp gr
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hrs
    obtain ⟨ls, grs⟩ := Option.isSome_iff_exists.mp grs
    exact ⟨by simp [List.zipIdx_cons, List.mapM_cons, hr, hrs],
      by simp [List.mapM_cons, gr, grs]⟩

/-- Both `functionExt` and `LiftSsaExt.function` succeed on a `NarrowFunction`. -/
theorem narrow_function_some {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} (ok : NarrowFunction link f) :
    (CoreToFullSsa.functionExt names f base link).isSome ∧
      (LiftSsaExt.function names f base link).isSome := by
  obtain ⟨nonempty, rows⟩ := ok
  cases hentry : f.blocks.val with
  | nil => exact absurd hentry nonempty
  | cons entry rest =>
    obtain ⟨hrs, grs⟩ := narrow_zipIdx_some (names := names) (base := base)
      (entry := entry.params.val) (link := link) f.blocks.val 0 rows
    rw [hentry] at hrs grs
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp hrs
    obtain ⟨ls, grs⟩ := Option.isSome_iff_exists.mp grs
    constructor
    · unfold CoreToFullSsa.functionExt; rw [hentry]; simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]; rw [hrs]; rfl
    · unfold LiftSsaExt.function; rw [hentry]; simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]; rw [grs]; rfl

/-- Both `moduleCodeExt` and `LiftSsaExt.moduleCode` succeed when every function is a
`NarrowFunction`. -/
theorem narrow_module_some {core : ssa.SsaProgram} {m : Nat}
    (ok : ∀ f ∈ core.functions.val, NarrowFunction (CoreToFullSsa.programLink core funIndex) f) :
    (CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m).isSome ∧
      (moduleCode core m funIndex).isSome := by
  have each : ∀ fb ∈ moduleLayout core m,
      (CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex)).isSome ∧
      (LiftSsaExt.function (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex)).isSome := by
    intro fb member
    obtain ⟨g, b⟩ := fb
    have inFiltered := CoreToFullSsa.placeFunctions_mem (fs := core.functions.val.filter
      (fun f => f.mod_atom.val == m)) (pc := 0) member
    exact narrow_function_some (ok g (List.mem_filter.mp inFiltered).1)
  have allM : ∀ (fbs : List (ssa.SsaFunction × Nat)),
      (∀ fb ∈ fbs,
        (CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2
          (CoreToFullSsa.programLink core funIndex)).isSome ∧
        (LiftSsaExt.function (.ofProgram core) fb.1 fb.2
          (CoreToFullSsa.programLink core funIndex)).isSome) →
      (fbs.mapM (fun fb => CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex))).isSome ∧
      (fbs.mapM (fun fb => LiftSsaExt.function (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex))).isSome := by
    intro fbs
    induction fbs with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons fb fbs ih =>
      intro all
      obtain ⟨hc, gc⟩ := all fb List.mem_cons_self
      obtain ⟨hcs, gcs⟩ := ih (fun z hz => all z (List.mem_cons_of_mem _ hz))
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨lc, gc⟩ := Option.isSome_iff_exists.mp gc
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hcs
      obtain ⟨lcs, gcs⟩ := Option.isSome_iff_exists.mp gcs
      exact ⟨by simp [List.mapM_cons, hc, hcs], by simp [List.mapM_cons, gc, gcs]⟩
  obtain ⟨hcs, gcs⟩ := allM _ each
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hcs
  obtain ⟨lcs, gcs⟩ := Option.isSome_iff_exists.mp gcs
  constructor
  · simp [CoreToFullSsa.moduleCodeExt, hcs]
  · unfold moduleCode
    simp only [Option.bind_eq_bind]
    rw [show (fun (x : ssa.SsaFunction × Nat) => LiftSsaExt.function (.ofProgram core) x.1 x.2
        (CoreToFullSsa.programLink core funIndex)) =
      (fun fb => LiftSsaExt.function (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex)) from rfl]
    simp [gcs]

/-- **Handler-tolerant lift link**: for any program of `NarrowFunction`s, both
`CoreToFullSsa.programExt` and `LiftSsaExt.program` succeed and the projection of the lifted
program equals `programExt`'s program (`LIFT-LINK`, `OPT-IN-LINK`, `LIFT-PROJECT` without
`noHandler`, `Representable`, or `LiftF0Rows`). -/
theorem narrow_ext_link {core : ssa.SsaProgram} {external : Exports}
    (ok : ∀ f ∈ core.functions.val, NarrowFunction (CoreToFullSsa.programLink core funIndex) f) :
    ∃ input lifted, CoreToFullSsa.programExt core external funIndex = some input ∧
      LiftSsaExt.program core external funIndex = some lifted ∧
      LiftVertical.project lifted = input := by
  let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
  have allM : ∀ (ms : List Nat),
      (ms.mapM (CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex))).isSome ∧
      (ms.mapM (fun m => moduleCode core m funIndex)).isSome := by
    intro ms
    induction ms with
    | nil => exact ⟨rfl, rfl⟩
    | cons m ms ih =>
      obtain ⟨hc, gc⟩ := narrow_module_some (m := m) ok
      obtain ⟨hcs, gcs⟩ := ih
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
      obtain ⟨lc, gc⟩ := Option.isSome_iff_exists.mp gc
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hcs
      obtain ⟨lcs, gcs⟩ := Option.isSome_iff_exists.mp gcs
      exact ⟨by simp [List.mapM_cons, hc, hcs], by simp [List.mapM_cons, gc, gcs]⟩
  obtain ⟨hrows, grows⟩ := allM modules
  obtain ⟨rows, hrows⟩ := Option.isSome_iff_exists.mp hrows
  obtain ⟨lrows, grows⟩ := Option.isSome_iff_exists.mp grows
  let link := CoreToFullSsa.programLink core funIndex
  let input : FullSsa.Program := {
    blocks := fun m => (rows.lookup m).getD #[]
    atomTable := core.atom_table.val
    funs := link.funs
    exports := fun m n a =>
      match link.exportId m n a with
      | some id => ((CoreToFullSsa.Internal.findEntry (moduleLayout core m) id).map
          Export.function).getD .undefined
      | none => external m n a }
  have full : CoreToFullSsa.programExt core external funIndex = some input := by
    simp only [CoreToFullSsa.programExt, Option.bind_eq_bind]
    rw [hrows]; rfl
  obtain ⟨lifted, linked⟩ : ∃ lifted, LiftSsaExt.program core external funIndex = some lifted := by
    cases accepted : CoreToFullSsa.program core external funIndex with
    | some std => exact ⟨.reference std, by simp [LiftSsaExt.program, accepted]⟩
    | none =>
      refine ⟨.extended { input with blocks := fun _ => #[] }
        (fun m => (lrows.lookup m).getD #[]), ?_⟩
      unfold LiftSsaExt.program
      rw [accepted]
      unfold extendedProgram
      simp only [Option.bind_eq_bind]
      rw [grows]; rfl
  exact ⟨input, lifted, full, linked, LiftProjectExt.liftProject_ext linked full⟩

end BeamcProofs.Top.NarrowExtLink
