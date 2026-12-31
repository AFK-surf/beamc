import BeamcProofs.Sim.BeamToSsa.LiftVertical
import BeamcProofs.Sim.BeamToSsa.LiftBifFailure
import BeamcProofs.Opt.Extracted.CoreToFullSsaF0Ext
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtLift
import BeamcProofs.Opt.Extracted.CoreToFullSsaTable

/-!
**The lift link of F0 rows with the `func_info` raise** (`REFERENCE-F0-RAISE`, E1). For a program
whose functions are F0 rows `programExt` accepts (`RefFunctionExt`), the lifter's linked program
exists, every row it fetches is representable, and its projection is `programExt`'s program:
`LIFT-LINK`, G1 and `LIFT-PROJECT` at once (`f0_ext_link`). Inside `CoreToFullSsa.program`'s domain
the linked program is `.reference std` (`LiftVertical.linked_reference_project`). Outside it (a
`func_info` raise survives compaction) the extended linker installs, row for row, `.reference` of
`programExt`'s rows: the lift-side raise row is `throwException error reason []`, as `termExt`'s
(`CoreToFullSsa.liftTerm_eq`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink

open Aeneas Aeneas.Std BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (RefInstr RefTerm RefTermExt RefFunctionExt RefInstrNif
  RefFunctionNif NifStartQuery CmpRow ConsRow TestOp TestRow MapRow RefTermNif SwitchTerm)
open private block moduleCode extendedProgram from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open CoreToFullSsa.Internal (placeFunctions moduleLayout)

variable {funIndex : Option CoreToFullSsa.FunIndexTable}

abbrev R : FullSsa.Block → LiftSsaExt.Block := LiftSsaExt.Block.reference

/-- A row `RefInstr` accepts has no exception edge. -/
theorem instr_edge_of_ref {link : CoreToFullSsa.Link} {f : ssa.SsaFunction} {i : ssa.SsaInstr}
    (ok : RefInstr link f i) : ssa.verify.instr_edge i = Result.ok none := by
  cases i <;> try simp_all [RefInstr, ssa.verify.instr_edge]
  all_goals (rename_i e; cases e <;> simp_all [RefInstr, ssa.verify.instr_edge])

/-- Two `mapM`s whose results agree pointwise up to `.reference`. -/
theorem mapM_reference {γ : Type} {ys : List γ} {g : γ → Option LiftSsaExt.Block}
    {h : γ → Option FullSsa.Block}
    (each : ∀ y ∈ ys, ∃ r, h y = some r ∧ g y = some (R r)) :
    ∃ rs, ys.mapM h = some rs ∧ ys.mapM g = some (rs.map R) := by
  induction ys with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons y ys ih =>
    obtain ⟨r, hr, gr⟩ := each y List.mem_cons_self
    obtain ⟨rs, hrs, grs⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    exact ⟨r :: rs, by simp [List.mapM_cons, hr, hrs], by simp [List.mapM_cons, gr, grs]⟩

/-- **The NifStart link** (`OPT_IN_LINK_OPEN` NifStart): a stub's query row is `instrExt`'s
`nifStart` row, and the lifter's linker installs its `.reference`. -/
theorem query_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {i : ssa.SsaInstr} (query : NifStartQuery f i) :
    ∃ r, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some (R r) := by
  cases i with
  | Prim dsts op args fail =>
    cases op <;> cases fail <;> simp only [NifStartQuery] at query
    obtain ⟨⟨m, fn, a, isArgs⟩, rep⟩ := query
    obtain ⟨boxed, rep⟩ := Option.isSome_iff_exists.mp rep
    exact ⟨_, CoreToFullSsa.instrExt_nifStart_query isArgs rep, LiftSsaExt.instr_nifStart_query isArgs rep⟩
  | _ => simp only [NifStartQuery] at query

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa in
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- **A comparison row** (`Prim [cond] (Cmp k) args none`, `is_eq_exact` and its family): `instrExt`'s
extended primitive and the lift's `.primitive` lower to the same `FullSsa` row at every program point
(`LiftVertical.lowerBlock`, `CoreToFullSsa.lowerPrimitive`). -/
theorem cmp_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {dsts args : alloc.vec.Vec ssa.ValId} {k : ssa.CmpOp}
    (unboxed : CoreToFullSsa.boxedFor f dsts.val = false) :
    ∃ r l, CoreToFullSsa.instrExt names f base entry (.Prim dsts (.Cmp k) args none) link resume = some r ∧
      LiftSsaExt.instr names f base entry (.Prim dsts (.Cmp k) args none) link = some l ∧
      ∀ pc, LiftVertical.lowerBlock l pc = some r := by
  simp only [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
    CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.primitiveBlock,
    LiftSsaExt.instr, LiftSsaExt.callEdge, LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim,
    Option.bind_eq_bind, Option.bind_some, exists_and_left, unboxed]
  cases hc : continuation f base none with
  | none => simp [continuation] at hc
  | some a =>
    simp [unboxed, primitiveBlock, LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive,
      CoreToFullSsa.toExt]

/-- A lift row and the `FullSsa` row it lowers to at every program point (`LiftVertical.lowerBlock`). -/
def Lo (l : LiftSsaExt.Block) (r : FullSsa.Block) : Prop := ∀ pc, LiftVertical.lowerBlock l pc = some r

theorem lo_reference (r : FullSsa.Block) : Lo (R r) r := fun _ => rfl

/-- **A list cell row** (`MakeCons`): both sides install the extended `makeCons` primitive. -/
theorem cons_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {i : ssa.SsaInstr} (cons : ConsRow i) :
    ∃ r l, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some l ∧ Lo l r := by
  cases i with
  | MakeCons dst head tail => exact ⟨_, _, CoreToFullSsa.instrExt_makeCons, rfl, fun _ => rfl⟩
  | _ => simp only [ConsRow] at cons

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa in
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- **A test row** (`TestRow`): a type test, `TestArity` or `IsTaggedTuple` into one `Bool`. The
reference `isFloat`, the extended guards and the `Prim.typeTest` rows each lower to the same row. -/
theorem test_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    {i : ssa.SsaInstr} (row : TestRow f i) :
    ∃ r l, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some l ∧ Lo l r := by
  cases i with
  | Prim dsts op args fail =>
    cases fail <;> simp only [TestRow] at row
    obtain ⟨test, raw⟩ := row
    obtain ⟨d, one, typed⟩ : ∃ d, dsts.val = [d] ∧ f.val_types.val[d.val]? = some .Bool := by
      generalize dsts.val = ds at raw ⊢
      match ds, raw with
      | [], raw => simp [CoreToFullSsa.boolRep] at raw
      | _ :: _ :: _, raw => simp [CoreToFullSsa.boolRep] at raw
      | [d], raw =>
        refine ⟨d, rfl, ?_⟩
        simp only [CoreToFullSsa.boolRep] at raw
        split at raw <;> simp_all
    cases op <;> simp only [TestOp] at test
    case TypeTest t =>
      cases t <;>
        simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
          CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.testPrim,
          CoreToFullSsa.primitiveBlock, CoreToFullSsa.boolRep, CoreToFullSsa.boxedFor,
          CoreToFullSsa.rawFailure, continuation, LiftSsaExt.instr, LiftSsaExt.callEdge,
          LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, primitiveBlock, one, typed, Lo,
          LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt]
    all_goals
      simp [CoreToFullSsa.instrExt, CoreToFullSsa.callEdge, CoreToFullSsa.instr, CoreToFullSsa.prim,
        CoreToFullSsa.primitiveWithOperands, CoreToFullSsa.primExt, CoreToFullSsa.testPrim,
        CoreToFullSsa.primitiveBlock, CoreToFullSsa.boolRep, CoreToFullSsa.boxedFor,
        continuation, LiftSsaExt.instr, LiftSsaExt.callEdge,
        LiftSsaExt.primitiveWithOperands, LiftSsaExt.prim, primitiveBlock, one, typed, Lo,
        LiftVertical.lowerBlock, CoreToFullSsa.lowerPrimitive, CoreToFullSsa.toExt]
  | _ => simp only [TestRow] at row

open private continuation from BeamcProofs.Opt.Extracted.CoreToFullSsa in
open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt in
/-- **A map row** (`MapRow`): both sides install the reference primitive. The failure continuation
of `get_map_elements` is the target block's pc, since no F0 block is an exception landing. -/
theorem map_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {resume : Option FullSsa.Edge}
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none) {i : ssa.SsaInstr} (row : MapRow f i) :
    ∃ r l, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some l ∧ Lo l r := by
  have put : ∀ {dsts args : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {r : FullSsa.Block},
      CoreToFullSsa.instr f base entry (.Prim dsts op args none) link = some r →
      ∃ r l, CoreToFullSsa.instrExt names f base entry (.Prim dsts op args none) link resume = some r ∧
        LiftSsaExt.instr names f base entry (.Prim dsts op args none) link = some l ∧ Lo l r :=
    fun {_ _ _ r} run => ⟨r, R r, CoreToFullSsa.instrExt_of_instr noHandler run,
      LiftSsaExt.instr_reference run rfl, lo_reference r⟩
  cases i with
  | Prim dsts op args exc =>
    cases op <;> cases exc <;> try exact row.elim
    case MapPutAssoc.none =>
      exact put (r := .prim ⟨.putMapAssoc, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), none⟩)
        (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, continuation])
    case MapPutExact.none =>
      exact put (r := .prim ⟨.putMapExact, args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), none⟩)
        (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, continuation])
    case UpdateRecord.none size idxs inplace =>
      exact put (r := .prim ⟨.updateRecord size.val (idxs.val.map (·.val)), args.val.map (CoreToFullSsa.operand entry),
        dsts.val.map (CoreToFullSsa.slot entry), none⟩)
        (by simp [CoreToFullSsa.instr, CoreToFullSsa.prim, continuation])
    case MapGetElements.some e =>
      obtain ⟨b, found, empty⟩ := row
      have next := LiftSsaExt.continuation_some (base := base) found empty
      have plain := CoreToFullSsa.exceptionTarget_none (base := base) noHandler e
      have run : CoreToFullSsa.instr f base entry (.Prim dsts .MapGetElements args (some e)) link =
          some (.prim ⟨.getMapElements, args.val.map (CoreToFullSsa.operand entry),
            dsts.val.map (CoreToFullSsa.slot entry), some (CoreToFullSsa.blockPc f base e.val)⟩) := by
        simp [CoreToFullSsa.instr, CoreToFullSsa.prim, next]
      refine ⟨_, R _, CoreToFullSsa.instrExt_of_instr noHandler run, ?_, lo_reference _⟩
      simp [LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim, primitiveBlock,
        LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain]
  | _ => exact row.elim

theorem forall₂_append {α β : Type} {P : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β},
      List.Forall₂ P a b → List.Forall₂ P c d → List.Forall₂ P (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons x y, h => .cons x (forall₂_append y h)

theorem forall₂_flatten {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List (List α)} {ys : List (List β)},
      List.Forall₂ (List.Forall₂ P) xs ys → List.Forall₂ P xs.flatten ys.flatten
  | _, _, .nil => .nil
  | _, _, .cons x y => forall₂_append x (forall₂_flatten y)

theorem forall₂_getElem {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys →
      ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), P xs[i] ys[i]
  | _, _, .cons x _, 0, _, _ => x
  | _, _, .cons _ y, i + 1, h1, h2 => forall₂_getElem y i (by simpa using h1) (by simpa using h2)

/-- One row `RefInstrNif` accepts: `instrExt`'s row and the lift's row lowering to it. -/
theorem instr_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} (resume : Option FullSsa.Edge)
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none) {i : ssa.SsaInstr} (ok : RefInstrNif link f i) :
    ∃ r l, CoreToFullSsa.instrExt names f base entry i link resume = some r ∧
      LiftSsaExt.instr names f base entry i link = some l ∧ Lo l r := by
  rcases ok with ref | query | cmp | cons | test | map | bf
  · obtain ⟨r, run⟩ := Option.isSome_iff_exists.mp
      (CoreToFullSsa.instr_isSome (base := base) (entry := entry) ref)
    exact ⟨r, R r, CoreToFullSsa.instrExt_of_instr noHandler run,
      LiftSsaExt.instr_reference run (instr_edge_of_ref ref), lo_reference r⟩
  · obtain ⟨r, hr, gr⟩ := query_pair (names := names) (base := base) (entry := entry) (resume := resume) query
    exact ⟨r, R r, hr, gr, lo_reference r⟩
  · cases i with
    | Prim dsts op args fail =>
      cases op <;> cases fail <;> simp only [CmpRow] at cmp
      exact cmp_pair cmp
    | _ => simp only [CmpRow] at cmp
  · exact cons_pair cons
  · exact test_pair test
  · exact map_pair noHandler map
  · cases i with
    | CallBif dst m n args exc =>
      cases exc with
      | none => exact bf.elim
      | some e =>
        obtain ⟨b, found, empty⟩ := bf
        have notH := CoreToFullSsa.exceptionTarget_none (base := base) noHandler e
        exact ⟨_, R _, LiftBifFailure.instrExt_callBif_failure notH found empty,
          LiftBifFailure.instr_callBif_failure notH found empty, lo_reference _⟩
    | _ => exact bf.elim

/-- A block body of rows `RefInstrNif` accepts: `bodyExt`'s rows, and lift rows lowering to them. -/
theorem body_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none) (resume : Option FullSsa.Edge) :
    ∀ (is : List ssa.SsaInstr), (∀ i ∈ is, RefInstrNif link f i) →
      ∃ rows ls, CoreToFullSsa.bodyExt names f base entry link resume is = some rows ∧
        is.mapM (fun i => LiftSsaExt.instr names f base entry i link) = some ls ∧ List.Forall₂ Lo ls rows
  | [], _ => ⟨[], [], by simp [CoreToFullSsa.bodyExt], rfl, .nil⟩
  | i :: rest, ok => by
    obtain ⟨rows, ls, hrows, grows, lo⟩ := body_pair (names := names) (base := base) (entry := entry) noHandler
      resume rest (fun j hj => ok j (List.mem_cons_of_mem _ hj))
    obtain ⟨r, l, hr, gr, lr⟩ := instr_pair (names := names) (base := base) (entry := entry)
      (if rest.isEmpty then resume else none) noHandler (ok i List.mem_cons_self)
    refine ⟨r :: rows, l :: ls, ?_, by simp [List.mapM_cons, gr, grows], .cons lr lo⟩
    unfold CoreToFullSsa.bodyExt
    rw [hr, hrows]
    rfl

private theorem mapM_some_len {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM g = some r → r.length = l.length
  | [], r, h => by
    simp at h
    subst h
    rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ga : g a with
    | none => simp [ga] at h
    | some b =>
      cases gl : l.mapM g with
      | none => simp [ga, gl] at h
      | some bs =>
        simp [ga, gl] at h
        subst h
        simp [mapM_some_len gl]

/-- The terminator row: the same `FullSsa` row on both sides (`.reference` on the lift side), or
for a switch of at least two cases the lift's `.select`, which lowers to the extended `select` at
every pc (`lowerSelect_many`). -/
theorem termBlock_pair {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : CoreToFullSsa.Link} {t : ssa.SsaTerm} (pc : Nat) (ok : RefTermNif link f t) :
    ∃ tail ltail, CoreToFullSsa.termBlockExt f base entry t link pc = some tail ∧
      LiftSsaExt.termBlock f base entry t link = some ltail ∧ Lo ltail tail := by
  rcases ok with (ref | ⟨reason, rfl⟩) | sw
  · obtain ⟨t', run⟩ := Option.isSome_iff_exists.mp
      (CoreToFullSsa.term_isSome (base := base) (entry := entry) (localEntry := fun _ => none)
        (link := link) ref)
    exact ⟨_, _, CoreToFullSsa.termBlockExt_of_term run,
      LiftSsaExt.termBlock_reference (LiftSsaExt.term_reference run), lo_reference _⟩
  · refine ⟨_, R _, CoreToFullSsa.termBlockExt_raise CoreToFullSsa.exceptionClass_error, ?_, lo_reference _⟩
    simp [LiftSsaExt.termBlock, CoreToFullSsa.liftTerm_eq, CoreToFullSsa.termExt,
      CoreToFullSsa.exceptionClass_error]
  · cases t <;> simp only [SwitchTerm] at sw
    rename_i value kind cs target args
    obtain ⟨two, caseOk, b, atB, arB⟩ := sw
    obtain ⟨lowered, hl⟩ := CoreToFullSsa.mapM_isSome
      (g := fun c : ssa.SwitchCase => (CoreToFullSsa.edge f base entry c.target c.args.val).map
        (CoreToFullSsa.switchKey c.key, ·))
      (xs := cs.val) (fun c m => by
        obtain ⟨b', h1, h2⟩ := caseOk c m
        simp [CoreToFullSsa.edge, h1, h2])
    obtain ⟨fb, hfb⟩ : ∃ e, CoreToFullSsa.edge f base entry target args.val = some e :=
      Option.isSome_iff_exists.mp (by simp [CoreToFullSsa.edge, atB, arB])
    have len : 2 ≤ lowered.length := by rw [mapM_some_len hl]; exact two
    refine ⟨CoreToFullSsa.lowerSelect (CoreToFullSsa.selectKind kind) (CoreToFullSsa.operand entry value)
      lowered fb pc, .select kind (CoreToFullSsa.operand entry value) lowered fb, ?_, ?_, ?_⟩
    · simp only [CoreToFullSsa.termBlockExt, hl, hfb]
      rfl
    · simp only [LiftSsaExt.termBlock, hl, hfb]
      rfl
    · intro pc'
      simp only [LiftVertical.lowerBlock, CoreToFullSsa.operand,
        CoreToFullSsa.lowerSelect_many pc' len, CoreToFullSsa.lowerSelect_many pc len]

/-- A block: `blockExt`'s rows, and lift rows lowering to them. -/
theorem block_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link} {b : ssa.SsaBlock} (index : Nat)
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none)
    (instrs : ∀ ins ∈ b.instrs.val, RefInstrNif link f ins) (last : RefTermNif link f b.term) :
    ∃ rows ls, CoreToFullSsa.blockExt names f base entry link b index = some rows ∧
      block names f base entry link b = some ls ∧ List.Forall₂ Lo ls rows := by
  obtain ⟨body, lbody, bodyExtRun, liftRun, lo⟩ := body_pair (names := names) (base := base)
    (entry := entry) (link := link) noHandler (CoreToFullSsa.resumeEdge f base entry b.term) b.instrs.val instrs
  obtain ⟨tail, ltail, tailExt, tailLift, tailLo⟩ := termBlock_pair (base := base) (entry := entry)
    (CoreToFullSsa.blockPc f base index + b.instrs.val.length) last
  refine ⟨body ++ [tail], lbody ++ [ltail], ?_, ?_, forall₂_append lo (.cons tailLo .nil)⟩
  · simp [CoreToFullSsa.blockExt, bodyExtRun, tailExt]
  · simp [block, liftRun, tailLift]

theorem zipIdx_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : CoreToFullSsa.Link}
    (noHandler : ∀ e, CoreToFullSsa.handlerAt f e = none) :
    ∀ (xs : List ssa.SsaBlock) (n : Nat),
      (∀ b ∈ xs, (∀ ins ∈ b.instrs.val, RefInstrNif link f ins) ∧ RefTermNif link f b.term) →
      ∃ rs ls, (xs.zipIdx n).mapM (fun bi => CoreToFullSsa.blockExt names f base entry link bi.1 bi.2) = some rs ∧
        xs.mapM (block names f base entry link) = some ls ∧ List.Forall₂ (List.Forall₂ Lo) ls rs
  | [], _, _ => ⟨[], [], rfl, rfl, .nil⟩
  | x :: xs, n, rows => by
    obtain ⟨r, l, hr, gr, lr⟩ := block_pair (names := names) (base := base) (entry := entry) n noHandler
      (rows x List.mem_cons_self).1 (rows x List.mem_cons_self).2
    obtain ⟨rs, ls, hrs, grs, lo⟩ := zipIdx_pair (names := names) (base := base) (entry := entry) noHandler
      xs (n + 1) (fun b hb => rows b (List.mem_cons_of_mem _ hb))
    exact ⟨r :: rs, l :: ls, by simp [List.zipIdx_cons, List.mapM_cons, hr, hrs],
      by simp [List.mapM_cons, gr, grs], .cons lr lo⟩

/-- A function: `functionExt`'s code, and lift code lowering to it row by row. -/
theorem function_pair {names : CoreToFullSsa.ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {link : CoreToFullSsa.Link} (ok : RefFunctionNif link f) :
    ∃ code lcode, CoreToFullSsa.functionExt names f base link = some code ∧
      LiftSsaExt.function names f base link = some lcode ∧ List.Forall₂ Lo lcode.toList code.toList := by
  obtain ⟨nonempty, rows⟩ := ok
  have noHandler := CoreToFullSsa.noHandler_of_nif_rows (fun b member => (rows b member).1)
  cases hentry : f.blocks.val with
  | nil => exact absurd hentry nonempty
  | cons entry rest =>
    obtain ⟨rs, ls, hrs, grs, lo⟩ := zipIdx_pair (names := names) (base := base) (entry := entry.params.val)
      (link := link) noHandler f.blocks.val 0 rows
    rw [hentry] at hrs grs
    refine ⟨rs.flatten.toArray, ls.flatten.toArray, ?_, ?_, by simpa using forall₂_flatten lo⟩
    · unfold CoreToFullSsa.functionExt
      rw [hentry]
      simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
      rw [hrs]
      rfl
    · unfold LiftSsaExt.function
      rw [hentry]
      simp only [List.head?_cons, Option.bind_eq_bind, Option.bind_some]
      rw [grs]
      rfl

theorem foldl_append_toList {α : Type} :
    ∀ (ms : List (Array α)) (acc : Array α),
      (ms.foldl (· ++ ·) acc).toList = acc.toList ++ (ms.map Array.toList).flatten
  | [], acc => by simp
  | m :: ms, acc => by
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
    rw [foldl_append_toList ms (acc ++ m)]
    simp

/-- A module: `moduleCodeExt`'s rows, and lift rows lowering to them. -/
theorem module_pair {core : ssa.SsaProgram} {m : Nat}
    (ok : ∀ f ∈ core.functions.val, RefFunctionNif (CoreToFullSsa.programLink core funIndex) f) :
    ∃ code lcode, CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex) m = some (m, code) ∧
      moduleCode core m funIndex = some (m, lcode) ∧ List.Forall₂ Lo lcode.toList code.toList := by
  have each : ∀ fb ∈ moduleLayout core m, ∃ c lc,
      CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some c ∧
      LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some lc ∧
      List.Forall₂ Lo lc.toList c.toList := by
    intro fb member
    obtain ⟨g, b⟩ := fb
    have inFiltered := CoreToFullSsa.placeFunctions_mem (fs := core.functions.val.filter
      (fun f => f.mod_atom.val == m)) (pc := 0) member
    exact function_pair (ok g (List.mem_filter.mp inFiltered).1)
  have pairs : ∀ (fbs : List (ssa.SsaFunction × Nat)), (∀ fb ∈ fbs, ∃ c lc,
      CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some c ∧
      LiftSsaExt.function (.ofProgram core) fb.1 fb.2 (CoreToFullSsa.programLink core funIndex) = some lc ∧
      List.Forall₂ Lo lc.toList c.toList) →
      ∃ cs lcs, fbs.mapM (fun fb => CoreToFullSsa.functionExt (.ofProgram core) fb.1 fb.2
          (CoreToFullSsa.programLink core funIndex)) = some cs ∧
        fbs.mapM (fun fb => LiftSsaExt.function (.ofProgram core) fb.1 fb.2
          (CoreToFullSsa.programLink core funIndex)) = some lcs ∧
        List.Forall₂ (fun (l : Array LiftSsaExt.Block) (c : Array FullSsa.Block) =>
          List.Forall₂ Lo l.toList c.toList) lcs cs := by
    intro fbs
    induction fbs with
    | nil => intro _; exact ⟨[], [], rfl, rfl, .nil⟩
    | cons fb fbs ih =>
      intro all
      obtain ⟨c, lc, hc, gc, lo⟩ := all fb List.mem_cons_self
      obtain ⟨cs, lcs, hcs, gcs, los⟩ := ih (fun z hz => all z (List.mem_cons_of_mem _ hz))
      exact ⟨c :: cs, lc :: lcs, by simp [List.mapM_cons, hc, hcs], by simp [List.mapM_cons, gc, gcs],
        .cons lo los⟩
  obtain ⟨cs, lcs, hcs, gcs, los⟩ := pairs _ each
  have flat : List.Forall₂ (List.Forall₂ Lo) (lcs.map Array.toList) (cs.map Array.toList) := by
    clear hcs gcs
    induction los with
    | nil => exact .nil
    | cons x _ ih => exact .cons x ih
  refine ⟨cs.foldl (· ++ ·) #[], lcs.foldl (· ++ ·) #[], ?_, ?_, ?_⟩
  · simp [CoreToFullSsa.moduleCodeExt, hcs]
  · unfold moduleCode
    simp only [Option.bind_eq_bind]
    rw [show (fun (x : ssa.SsaFunction × Nat) => LiftSsaExt.function (.ofProgram core) x.1 x.2
        (CoreToFullSsa.programLink core funIndex)) = (fun fb => LiftSsaExt.function (.ofProgram core) fb.1 fb.2
        (CoreToFullSsa.programLink core funIndex)) from rfl]
    simp [gcs]
  · rw [foldl_append_toList, foldl_append_toList]
    simpa using forall₂_flatten flat

/-- Module rows paired by key: the lift rows of a module lower to its `FullSsa` rows. -/
def ModLo (l : Nat × Array LiftSsaExt.Block) (r : Nat × Array FullSsa.Block) : Prop :=
  l.1 = r.1 ∧ List.Forall₂ Lo l.2.toList r.2.toList

theorem lookup_lo :
    ∀ {lrows : List (Nat × Array LiftSsaExt.Block)} {rows : List (Nat × Array FullSsa.Block)},
      List.Forall₂ ModLo lrows rows → ∀ m,
        List.Forall₂ Lo ((lrows.lookup m).getD #[]).toList ((rows.lookup m).getD #[]).toList
  | _, _, .nil, _ => by simp [List.lookup]
  | l :: _, r :: _, .cons ⟨key, lo⟩ rest, m => by
    by_cases same : m = r.1
    · subst same
      simpa [List.lookup, key] using lo
    · have other : ¬ m = l.1 := key ▸ same
      simp [List.lookup, beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr other, lookup_lo rest m]

/-- **`REFERENCE-F0-RAISE`, the link.** For F0 rows `programExt` accepts: the lifter's linked
program exists, is representable, and projects to `programExt`'s program (`LIFT-LINK`, G1,
`LIFT-PROJECT`). -/
theorem f0_ext_link_nif {core : ssa.SsaProgram} {external : Exports}
    (ok : ∀ f ∈ core.functions.val, RefFunctionNif (CoreToFullSsa.programLink core funIndex) f) :
    ∃ input lifted, CoreToFullSsa.programExt core external funIndex = some input ∧
      LiftSsaExt.program core external funIndex = some lifted ∧ LiftVertical.Representable lifted ∧
      LiftVertical.project lifted = input := by
  cases accepted : CoreToFullSsa.program core external funIndex with
  | some std =>
    obtain ⟨lifted, linked, covered, projected⟩ := LiftVertical.linked_reference_project accepted
    exact ⟨std, lifted, CoreToFullSsa.programExt_of_program_with accepted, linked, covered, projected⟩
  | none =>
    let modules := (core.functions.val.map (·.mod_atom.val)).eraseDups
    have pairs : ∀ (ms : List Nat), ∃ rows lrows,
        ms.mapM (CoreToFullSsa.moduleCodeExt core (CoreToFullSsa.programLink core funIndex)) = some rows ∧
        ms.mapM (fun m => moduleCode core m funIndex) = some lrows ∧ List.Forall₂ ModLo lrows rows := by
      intro ms
      induction ms with
      | nil => exact ⟨[], [], rfl, rfl, .nil⟩
      | cons m ms ih =>
        obtain ⟨code, lcode, hc, gc, lo⟩ := module_pair (m := m) ok
        obtain ⟨rows, lrows, hrows, grows, los⟩ := ih
        exact ⟨(m, code) :: rows, (m, lcode) :: lrows, by simp [List.mapM_cons, hc, hrows],
          by simp [List.mapM_cons, gc, grows], .cons ⟨rfl, lo⟩ los⟩
    obtain ⟨rows, lrows, hrows, grows, los⟩ := pairs modules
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
    let tables : FullSsa.Program := { input with blocks := fun _ => #[] }
    let liftRows : Nat → Array LiftSsaExt.Block := fun m => (lrows.lookup m).getD #[]
    have hb : (fun m => (liftRows m).mapIdx (LiftVertical.projectRow (liftRows m))) =
        input.blocks := by
      funext m
      have lo := lookup_lo los m
      change ((lrows.lookup m).getD #[]).mapIdx _ = (rows.lookup m).getD #[]
      have size := lo.length_eq
      simp only [Array.length_toList] at size
      apply Array.ext
      · simpa using size
      · intro i h1 h2
        simp only [Array.getElem_mapIdx, LiftVertical.projectRow, LiftVertical.rowOf]
        have each := forall₂_getElem lo i (by simpa using (by simpa using h1 : i < _))
          (by simpa using h2)
        simp only [Array.getElem_toList] at each
        rw [each i]
        rfl
    refine ⟨input, .extended tables liftRows, ?_, ?_, ?_, ?_⟩
    · simp only [CoreToFullSsa.programExt, Option.bind_eq_bind]
      rw [hrows]
      rfl
    · unfold LiftSsaExt.program
      rw [accepted]
      unfold extendedProgram
      simp only [Option.bind_eq_bind]
      rw [grows]
      rfl
    · intro point row fetched
      change ((lrows.lookup point.modAtom).getD #[])[point.pc]? = some row at fetched
      have lo := lookup_lo los point.modAtom
      obtain ⟨inside, eq⟩ := Array.getElem?_eq_some_iff.mp fetched
      have size := lo.length_eq
      simp only [Array.length_toList] at size
      have each := forall₂_getElem lo point.pc (by simpa using inside) (by simp only [Array.length_toList]; omega)
      simp only [Array.getElem_toList, eq] at each
      rw [each point.pc]
      rfl
    · show ({ tables with blocks := fun m => (liftRows m).mapIdx (LiftVertical.projectRow (liftRows m)) } :
          FullSsa.Program) = input
      rw [hb]

/-- `f0_ext_link_nif` for functions without NifStart queries. -/
theorem f0_ext_link {core : ssa.SsaProgram} {external : Exports}
    (ok : ∀ f ∈ core.functions.val, RefFunctionExt (CoreToFullSsa.programLink core funIndex) f) :
    ∃ input lifted, CoreToFullSsa.programExt core external funIndex = some input ∧
      LiftSsaExt.program core external funIndex = some lifted ∧ LiftVertical.Representable lifted ∧
      LiftVertical.project lifted = input :=
  f0_ext_link_nif (fun f member => (ok f member).nif)

end BeamcProofs.Sim.BeamToSsa.LiftF0ExtLink
