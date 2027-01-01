import BeamcProofs.Top.NarrowExtLink
import BeamcProofs.Sim.BeamToSsa.LiftNarrowCompact
import BeamcProofs.Top.LiftMakeFunRows
import BeamcProofs.Top.NarrowFacts

/-!
# Bridging `NarrowEmit` / `NarrowTermOut` / `HandlerEdgesOk` to `NarrowExtLink.NarrowFunction`

This module is the exact narrow analogue of `LiftHopGeneric.refFunctionNif_of_rows`
(`Top/LiftHopF0Reference.lean:128`).  It allows `GetException`, `ReRaise` (with or without a
handler edge), calls/arithmetic with an exception edge into a handler block, and `Raise` for all
three production exception classes (`1`, `2`, `3`).
-/

namespace BeamcProofs.Top.NarrowHandlerEdge

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.NarrowExtLink

/-- Instructions whose exception edge `NarrowHandlerEdge.narrowFunction_of_rows` requires to
target a `try` handler block (`CoreToFullSsa.handlerAt`). `CallBif` may carry either a `try`
handler edge (discharged as `caughtCall`) or a non-handler guard-BIF failure trampoline
(discharged as `BifFailRow`); other `Prim` instructions (such as `MapGetElements`,
`RecordGetElements`, `BsCreateBin`, `MapPut*`) may also carry user failure-label edges from
`trampoline`. -/
def IsTryEdgeInstr : ssa.SsaInstr → Prop
  | .CallDirect _ _ _ _ | .CallFun _ _ _ _ | .CallApply _ _ _ _ _
  | .Prim _ .ReRaise _ _ => True
  | _ => False

/-- Every exception edge carried by a `try`-edge instruction in `f` points to a handler block that
`CoreToFullSsa.handlerAt` recognizes (and whose parameter list is empty, needed for `ReRaise`). -/
def HandlerEdgesOk (f : ssa.SsaFunction) : Prop :=
  ∀ b ∈ f.blocks.val, ∀ ins ∈ b.instrs.val, ∀ e : ssa.BlockId,
    IsTryEdgeInstr ins →
    ssa.verify.instr_edge ins = ok (some e) →
      (CoreToFullSsa.handlerAt f e).isSome ∧
        ∃ row, f.blocks.val[e.val]? = some row ∧ row.params.val = []

private theorem createBinWithUtf_of_row_ok {α : Type} :
    ∀ (segs : List ssa.BsSegment) (ops : List α),
      (∀ s ∈ segs, s.kind = .String →
        s.bytes.val.length < 2 ^ 32 ∧ (s.bytes.val.length * 8) % max 1 s.unit.val = 0) →
      ops.length = (segs.filter (fun s => match s.kind with | .String => false | _ => true)).length * 2 →
      ∃ tsegs tops, CoreToFullSsa.createBinWithUtf segs ops = some (tsegs, tops)
  | [], [], _, _ => ⟨[], [], rfl⟩
  | [], _ :: _, _, hlen => by simp at hlen
  | s :: rest, ops, hstr, hlen => by
    have hstrRest := fun x hx => hstr x (List.mem_cons_of_mem _ hx)
    by_cases hk : s.kind = .String
    · have ⟨h1, h2⟩ := hstr s List.mem_cons_self hk
      have hlen' : ops.length =
          (rest.filter (fun x => match x.kind with | .String => false | _ => true)).length * 2 := by
        simpa [hk] using hlen
      obtain ⟨tsegs, tops, htail⟩ := createBinWithUtf_of_row_ok rest ops hstrRest hlen'
      have hseg : ∃ op, CoreToFullSsa.createBinSegment s = some op := by
        obtain ⟨k, u, f, bs⟩ := s
        simp only at hk h1 h2
        subst hk
        exact ⟨.string (bs.val.map fun byte => UInt8.ofNat byte.val), by
          simp [CoreToFullSsa.createBinSegment, h2]; exact h1⟩
      obtain ⟨op, hop⟩ := hseg
      exact ⟨op :: tsegs, tops, by simp [LiftBitCreateRows.with_utf_string hk, hop, htail]⟩
    · have hnon : (match s.kind with | .String => false | _ => true) = true := by
        cases hsk : s.kind <;> simp_all
      have hlen' : ops.length =
          ((rest.filter (fun x => match x.kind with | .String => false | _ => true)).length + 1) * 2 := by
        rw [List.filter_cons, ite_eq_left hnon, List.length_cons] at hlen
        exact hlen
      cases ops with
      | nil => simp only [List.length_nil] at hlen'; omega
      | cons x ops1 =>
        cases ops1 with
        | nil => simp only [List.length_cons, List.length_nil] at hlen'; omega
        | cons y more =>
          have hmore : more.length =
              (rest.filter (fun s => match s.kind with | .String => false | _ => true)).length * 2 := by
            simp only [List.length_cons] at hlen'; omega
          obtain ⟨tsegs, tops, htail⟩ := createBinWithUtf_of_row_ok rest more hstrRest hmore
          cases hutf : CoreToFullSsa.utfBinSegment s with
          | some op =>
            exact ⟨op :: tsegs, x :: tops, by simp [LiftBitCreateRows.with_utf_point hutf, htail]⟩
          | none =>
            have hseg : ∃ op, CoreToFullSsa.createBinSegment s = some op := by
              obtain ⟨k, u, f, bs⟩ := s
              cases k <;> simp_all [CoreToFullSsa.utfBinSegment, CoreToFullSsa.createBinSegment]
            obtain ⟨op, hop⟩ := hseg
            exact ⟨op :: tsegs, x :: y :: tops,
              by simp [LiftBitCreateRows.with_utf_sized hk hutf hop, htail]⟩

private theorem vec_eq_new_of_val_nil {α} {v : alloc.vec.Vec α} (h : v.val = []) :
    v = alloc.vec.Vec.new α := by
  apply alloc.vec.Vec.ext
  simpa [alloc.vec.Vec.new] using h

private theorem call_control_of_ref {link : CoreToFullSsa.Link} {f : ssa.SsaFunction}
    {ordinary : ssa.SsaInstr} (ref : CoreToFullSsa.RefInstr link f ordinary)
    (isCall : match ordinary with
      | .CallDirect _ _ _ none | .CallFun _ _ _ none | .CallBif _ _ _ _ none | .CallApply _ _ _ _ none => True
      | _ => False)
    (base : Nat) (entry : List ssa.ValId) :
    ∃ call, CoreToFullSsa.instr f base entry ordinary link = some (.control call) := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (CoreToFullSsa.instr_isSome (base := base) (entry := entry) ref)
  cases ordinary <;> (try cases isCall)
  case CallDirect dst id args exc =>
    cases exc with | some _ => cases isCall | none =>
    simp only [CoreToFullSsa.instr] at hr ⊢
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact ⟨c, Option.map_eq_some_iff.mpr ⟨c, hc, rfl⟩⟩
  case CallFun dst fn args exc =>
    cases exc with | some _ => cases isCall | none =>
    simp only [CoreToFullSsa.instr]
    exact ⟨_, rfl⟩
  case CallBif dst m n args exc =>
    cases exc with | some _ => cases isCall | none =>
    simp only [CoreToFullSsa.instr]
    exact ⟨_, rfl⟩
  case CallApply dst m n args exc =>
    cases exc with | some _ => cases isCall | none =>
    simp only [CoreToFullSsa.instr]
    exact ⟨_, rfl⟩

/-- A verified function whose rows satisfy `NarrowEmit` / `NarrowTermOut` and whose exception
edges satisfy `HandlerEdgesOk` is accepted by `NarrowExtLink.NarrowFunction`. -/
theorem narrowFunction_of_rows {link : CoreToFullSsa.Link} {f : ssa.SsaFunction}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (rows : ∀ b ∈ f.blocks.val,
      (∀ ins ∈ b.instrs.val, LiftNarrowCompact.NarrowEmit (fun _ _ => True) (fun _ _ => True) ins) ∧
        LiftNarrowCompact.NarrowTermOut (fun _ _ => True) b.term)
    (handlers : HandlerEdgesOk f)
    (noArithExc : ∀ b ∈ f.blocks.val,
      (∀ d l r e, ssa.SsaInstr.Add d l r (some e) ∉ b.instrs.val) ∧
      (∀ d l r e, ssa.SsaInstr.Sub d l r (some e) ∉ b.instrs.val) ∧
      (∀ d l r e, ssa.SsaInstr.Mul d l r (some e) ∉ b.instrs.val))
    (direct : ∀ b ∈ f.blocks.val, ∀ c args, b.term = .TailCallDirect c args →
      CoreToFullSsa.DirectTailOk link f c args.val)
    (calls : ∀ b ∈ f.blocks.val, ∀ dsts c args,
      ssa.SsaInstr.CallDirect dsts c args none ∈ b.instrs.val →
      CoreToFullSsa.DirectCallOk link f c args.val)
    (callsExc : ∀ b ∈ f.blocks.val, ∀ dsts c args e,
      ssa.SsaInstr.CallDirect dsts c args (some e) ∈ b.instrs.val →
      CoreToFullSsa.DirectCallOk link f c args.val)
    (makeFuns : ∀ b ∈ f.blocks.val, ∀ d id free,
      ssa.SsaInstr.MakeFun d id free ∈ b.instrs.val →
      CoreToFullSsa.RefInstr link f (.MakeFun d id free))
    (typed : ∀ b ∈ f.blocks.val, ∀ d n, ssa.SsaInstr.ConstSmall d n ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term)
    (literals : ∀ b ∈ f.blocks.val, ∀ d id, ssa.SsaInstr.ConstLiteral d id ∈ b.instrs.val →
      f.val_types.val[d.val]? = some .Term ∧ (link.literal id.val).isSome)
    (prims : ∀ b ∈ f.blocks.val, ∀ d op args exc,
      ssa.SsaInstr.Prim d op args exc ∈ b.instrs.val →
        CoreToFullSsa.NifStartQuery f (.Prim d op args exc) ∨
          ((∃ k, op = .Cmp k) ∧ exc = none) ∨
          CoreToFullSsa.TestRow f (.Prim d op args exc) ∨
          CoreToFullSsa.MapOp op exc ∨
          (exc = none ∧ op = .GetException ∧ args.val = [] ∧ d.val.length = 3) ∨
          (op = .ReRaise ∧ d.val = [] ∧ args.val.length = 2) ∨
          (exc = none ∧ ∃ u segs, op = .BsCreateBin u segs ∧ Narrow.BsCreateBinRowOk segs.val args.val.length) ∨
          Narrow.RecvPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∨
          Narrow.FloatPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∨
          Narrow.BsMatchPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc ∨
          Narrow.TailPrimOk (alloc.vec.Vec.deref f.val_types) op d args exc)
    (cmps : ∀ b ∈ f.blocks.val, ∀ dsts k args,
      ssa.SsaInstr.Prim dsts (.Cmp k) args none ∈ b.instrs.val →
      ∃ d, dsts.val = [d] ∧ f.val_types.val[d.val]? = some .Bool)
    (switches : ∀ b ∈ f.blocks.val, ∀ v k cases d args, b.term = .Switch v k cases d args →
      2 ≤ cases.val.length)
    (recvOk : ∀ b ∈ f.blocks.val,
      WaitOnlyAtEnd b.instrs.val ∧
      (∀ msg flag, ssa.SsaInstr.RecvPeek msg flag ∈ b.instrs.val →
        f.val_types.val[msg.val]? = some .Term ∧ f.val_types.val[flag.val]? = some .Bool) ∧
      (∀ tm tb, ssa.SsaInstr.RecvWait tm tb ∈ b.instrs.val →
        ((tm = none ∧ tb = none) ∨ ∃ d t, tm = some d ∧ tb = some t) ∧
        ∃ dst args, b.term = .Jump dst args) ∧
      (∀ d bits, ssa.SsaInstr.ConstFloatBits d bits ∈ b.instrs.val →
        f.val_types.val[d.val]? = some .F64)) :
    NarrowFunction link f := by
  obtain ⟨⟨nonempty, _⟩, blocksOk⟩ := BeamcProofs.Ssa.verify_struct f verified
  have waitOkOf : ∀ b ∈ f.blocks.val, RecvWaitOk f b := by
    intro b member
    refine ⟨(recvOk b member).1, fun ins inside tm tb heq => ?_⟩
    subst heq
    obtain ⟨_, dst, args, hterm⟩ := (recvOk b member).2.2.1 tm tb inside
    obtain ⟨k, atK⟩ := List.getElem?_of_mem member
    have kIn := (List.getElem?_eq_some_iff.mp atK).1
    have termOk := (blocksOk k kIn).1
    rw [(List.getElem?_eq_some_iff.mp atK).2, hterm] at termOk
    obtain ⟨ht, arity, _⟩ := termOk
    exact ⟨dst, args, _, hterm, List.getElem?_eq_getElem ht, arity⟩
  refine ⟨List.ne_nil_of_length_pos nonempty, fun b member => ⟨?_, waitOkOf b member, ?_⟩⟩
  · intro ins inside
    have emit := (rows b member).1 ins inside
    cases ins
    case Prim d op args exc =>
      rcases prims b member d op args exc inside with
        query | ⟨⟨k, rfl⟩, rfl⟩ | test | map | ⟨rfl, rfl, hargs, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, u, segs, rfl, hok⟩ | hrecv | hflt | hbsm | htl
      · exact .inr (.inl query)
      · obtain ⟨dd, hd, ty⟩ := cmps b member d k args inside
        exact .inr (.inr (.inl (by simp [CoreToFullSsa.CmpRow, CoreToFullSsa.boxedFor, hd, ty])))
      · exact .inr (.inr (.inr (.inr (.inl test))))
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (CoreToFullSsa.MapRow.of_op map fun e he => ?_)))))))))
        obtain ⟨k, atK⟩ := List.getElem?_of_mem member
        have kIn := (List.getElem?_eq_some_iff.mp atK).1
        obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
        have hb := (List.getElem?_eq_some_iff.mp atK).2
        have ok : BeamcProofs.Ssa.ExcOK f (.Prim d op args exc) := by
          have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
          simp only [hb, atJ] at h
          exact h
        obtain ⟨ht, empty⟩ := ok e he
        exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨d, by rw [vec_eq_new_of_val_nil hargs]⟩)))))
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, args, exc, rfl, ?_⟩))))))
        cases exc with
        | none => exact .inl rfl
        | some e =>
          obtain ⟨hH, row, hrow, hparams⟩ := handlers b member _ inside e trivial rfl
          exact .inr ⟨e, row, rfl, hrow, hparams, hH⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, u, segs, args, rfl, fun ops hops =>
          createBinWithUtf_of_row_ok segs.val ops hok.1 (hops.trans hok.2)⟩))))))))))
      · rcases hrecv with ⟨rfl, h⟩
        rcases h with ⟨h | h, _⟩ | ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;>
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp [RecvPrimRow]))))))))))))
      · have hfailOk : ∀ e, exc = some e → ∃ row, f.blocks.val[e.val]? = some row ∧ row.params.val = [] := by
          intro e he
          obtain ⟨k, atK⟩ := List.getElem?_of_mem member
          have kIn := (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
          have hb := (List.getElem?_eq_some_iff.mp atK).2
          have ok : BeamcProofs.Ssa.ExcOK f (.Prim d op args exc) := by
            have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
            simp only [hb, atJ] at h
            exact h
          obtain ⟨ht, empty⟩ := ok e he
          exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))))))))
        rcases hflt with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl | rfl | rfl | rfl, _⟩
        · trivial
        · trivial
        · cases exc with
          | none => exact .inl rfl
          | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩
        · cases exc with
          | none => exact .inl rfl
          | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩
        all_goals
          cases exc with
          | none => exact .inl rfl
          | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩
      · have hfailOk : ∀ e, exc = some e → ∃ row, f.blocks.val[e.val]? = some row ∧ row.params.val = [] := by
          intro e he
          obtain ⟨k, atK⟩ := List.getElem?_of_mem member
          have kIn := (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
          have hb := (List.getElem?_eq_some_iff.mp atK).2
          have ok : BeamcProofs.Ssa.ExcOK f (.Prim d op args exc) := by
            have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
            simp only [hb, atJ] at h
            exact h
          obtain ⟨ht, empty⟩ := ok e he
          exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
        refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))))
        rcases hbsm with ⟨rfl | rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
          ⟨kind, unit, flags, rfl, hk, _⟩ | ⟨kind, unit, flags, rfl, hk, _⟩ |
          ⟨hbool, rfl, dst, hdst, hty⟩
        · cases exc with
          | none => exact .inl rfl
          | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩
        · cases exc with
          | none => exact .inl rfl
          | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩
        · exact .inl rfl
        · exact .inl rfl
        · exact ⟨hk, by
            cases exc with
            | none => exact .inl rfl
            | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩⟩
        · exact ⟨hk, by
            cases exc with
            | none => exact .inl rfl
            | some e => exact .inr ⟨e, _, rfl, (hfailOk e rfl).choose_spec.1, (hfailOk e rfl).choose_spec.2⟩⟩
        · rcases hbool with ⟨bits, unit, rfl⟩ | ⟨bits, rfl⟩ | ⟨bits, value, rfl, _⟩ <;>
            exact ⟨dst, hdst, by simpa [alloc.vec.Vec.deref] using hty⟩
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ?_)))))))))))))))
        rcases htl with ⟨rfl, rfl, _⟩ | ⟨rfl | rfl | ⟨size, idxs, inplace, rfl⟩, e, rfl⟩ | ⟨rfl, _⟩
        · trivial
        · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
          have kIn := (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
          have hb := (List.getElem?_eq_some_iff.mp atK).2
          have ok : BeamcProofs.Ssa.ExcOK f (.Prim d .MapPutAssoc args (some e)) := by
            have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
            simp only [hb, atJ] at h
            exact h
          obtain ⟨ht, empty⟩ := ok e rfl
          exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
        · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
          have kIn := (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
          have hb := (List.getElem?_eq_some_iff.mp atK).2
          have ok : BeamcProofs.Ssa.ExcOK f (.Prim d .MapPutExact args (some e)) := by
            have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
            simp only [hb, atJ] at h
            exact h
          obtain ⟨ht, empty⟩ := ok e rfl
          exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
        · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
          have kIn := (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
          have hb := (List.getElem?_eq_some_iff.mp atK).2
          have ok : BeamcProofs.Ssa.ExcOK f (.Prim d (.UpdateRecord size idxs inplace) args (some e)) := by
            have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
            simp only [hb, atJ] at h
            exact h
          obtain ⟨ht, empty⟩ := ok e rfl
          exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
        · cases exc with
          | none => trivial
          | some e =>
            obtain ⟨k, atK⟩ := List.getElem?_of_mem member
            have kIn := (List.getElem?_eq_some_iff.mp atK).1
            obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
            have hb := (List.getElem?_eq_some_iff.mp atK).2
            have ok : BeamcProofs.Ssa.ExcOK f (.Prim d .RawRaise args (some e)) := by
              have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
              simp only [hb, atJ] at h
              exact h
            obtain ⟨ht, empty⟩ := ok e rfl
            exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
    case ConstFloatBits d bits =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (.inl ((recvOk b member).2.2.2 d bits inside))))))))))))))))
    case MakeCons d head tail => exact .inr (.inr (.inr (.inl trivial)))
    case RecvRemove =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by simp [RecvPrimRow]))))))))))))
    case RecvPeek msg flag =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ((recvOk b member).2.1 msg flag inside)))))))))))))
    case RecvWait tm tb =>
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_)))))))))))))
      rcases (recvOk b member).2.2.1 tm tb inside with ⟨⟨rfl, rfl⟩ | ⟨dur, timedOut, rfl, rfl⟩, _⟩
      · trivial
      · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
        have kIn := (List.getElem?_eq_some_iff.mp atK).1
        obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
        have hb := (List.getElem?_eq_some_iff.mp atK).2
        have ok : BeamcProofs.Ssa.ExcOK f (.RecvWait (some dur) (some timedOut)) := by
          have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
          simp only [hb, atJ] at h
          exact h
        obtain ⟨ht, empty⟩ := ok timedOut rfl
        exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
    case ConstSmall d n => exact .inl ⟨typed b member d n inside, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
    case ConstLiteral d id => exact .inl ⟨literals b member d id inside, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
    case MakeFun d id free => exact .inl ⟨makeFuns b member d id free inside, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
    case CallDirect dsts c args exc =>
      cases exc with
      | none => exact .inl ⟨⟨emit.1, calls b member dsts c args inside⟩, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e =>
        obtain ⟨hH, _⟩ := handlers b member _ inside e trivial rfl
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.CallDirect dsts c args none, e, rfl, hH,
          call_control_of_ref ⟨emit.1, callsExc b member dsts c args e inside⟩ trivial⟩)))))))
    case CallFun d fn args exc =>
      cases exc with
      | none => exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e =>
        obtain ⟨hH, _⟩ := handlers b member _ inside e trivial rfl
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.CallFun d fn args none, e, rfl, hH,
          call_control_of_ref (ordinary := .CallFun d fn args none) trivial trivial⟩)))))))
    case CallBif d m n args exc =>
      cases exc with
      | none => exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e =>
        by_cases hH : (CoreToFullSsa.handlerAt f e).isSome
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.CallBif d m n args none, e, rfl, hH,
            call_control_of_ref (ordinary := .CallBif d m n args none) trivial trivial⟩)))))))
        · have noH : CoreToFullSsa.handlerAt f e = none := by
            cases h : CoreToFullSsa.handlerAt f e <;> simp_all
          refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨noH, ?_⟩)))))))))
          obtain ⟨k, atK⟩ := List.getElem?_of_mem member
          have kIn := (List.getElem?_eq_some_iff.mp atK).1
          obtain ⟨j, jIn, atJ⟩ := List.getElem_of_mem inside
          have hb := (List.getElem?_eq_some_iff.mp atK).2
          have ok : BeamcProofs.Ssa.ExcOK f (.CallBif d m n args (some e)) := by
            have h := (blocksOk k kIn).2 j (by rw [hb]; exact jIn)
            simp only [hb, atJ] at h
            exact h
          obtain ⟨ht, empty⟩ := ok e rfl
          exact ⟨_, List.getElem?_eq_getElem ht, empty⟩
    case CallApply d m n args exc =>
      cases exc with
      | none => exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e =>
        obtain ⟨hH, _⟩ := handlers b member _ inside e trivial rfl
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨.CallApply d m n args none, e, rfl, hH,
          call_control_of_ref (ordinary := .CallApply d m n args none) trivial trivial⟩)))))))
    case Add d l r exc =>
      cases exc with
      | none => exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e => exact absurd inside ((noArithExc b member).1 d l r e)
    case Sub d l r exc =>
      cases exc with
      | none => exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e => exact absurd inside ((noArithExc b member).2.1 d l r e)
    case Mul d l r exc =>
      cases exc with
      | none => exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
      | some e => exact absurd inside ((noArithExc b member).2.2 d l r e)
    all_goals
      try simp only [LiftNarrowCompact.NarrowEmit] at emit
      try exact False.elim emit
      try exact .inl ⟨trivial, fun _ h => by simp [ssa.verify.instr_edge] at h⟩
  · obtain ⟨k, atK⟩ := List.getElem?_of_mem member
    have inside := (List.getElem?_eq_some_iff.mp atK).1
    have termOk := (blocksOk k inside).1
    rw [(List.getElem?_eq_some_iff.mp atK).2] at termOk
    have out := (rows b member).2
    have nd := direct b member
    have two := switches b member
    generalize b.term = t at out termOk nd two
    cases t <;> simp only [LiftNarrowCompact.NarrowTermOut] at out
    case Switch v kind cs d da =>
      obtain ⟨cok, ⟨htd, arityd, _⟩⟩ := termOk
      refine .inl (.inr ⟨two v kind cs d da rfl, fun c m => ?_, _, List.getElem?_eq_getElem htd, arityd⟩)
      obtain ⟨ht, arity, _⟩ := cok c m
      exact ⟨_, List.getElem?_eq_getElem ht, arity⟩
    case Raise cls reason =>
      by_cases h1 : cls = 1#u64
      · exact .inr ⟨cls, reason, .throw, rfl, by simp [CoreToFullSsa.exceptionClass, h1]⟩
      by_cases h2 : cls = 2#u64
      · exact .inr ⟨cls, reason, .error, rfl, by simp [CoreToFullSsa.exceptionClass, h2]⟩
      have h3 : cls = 3#u64 := out.resolve_left h1 |>.resolve_left h2
      exact .inr ⟨cls, reason, .exit, rfl, by simp [CoreToFullSsa.exceptionClass, h3]⟩
    all_goals refine .inl (.inl ?_)
    all_goals simp only [CoreToFullSsa.RefTermExt, CoreToFullSsa.RefTerm, reduceCtorEq, exists_false,
      or_false, true_or, false_or]
    case Jump target args =>
      obtain ⟨ht, arity, _⟩ := termOk
      exact ⟨_, List.getElem?_eq_getElem ht, arity⟩
    case Branch cond yes ys no ns =>
      obtain ⟨_, ⟨ht, arity, _⟩, ⟨ht', arity', _⟩⟩ := termOk
      exact ⟨⟨_, List.getElem?_eq_getElem ht, arity⟩, ⟨_, List.getElem?_eq_getElem ht', arity'⟩⟩
    case TailCallDirect c args => exact nd c args rfl

end BeamcProofs.Top.NarrowHandlerEdge
