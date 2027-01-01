import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.SegEnds
import BeamcProofs.CertCheck.TailFirst
import BeamcProofs.RouteB.E2.Framed

/-! # The steps a `Jcc` call pushes, and its cut edge (EMPTY-STEPS, SEGPROD, P4)

`segprod::jcc` pushes nothing (a folded check), a `Branch`, or a cold stub's `Float` and `Gc`; when the
branch's label, or the label the stub jumps back to, is a cut, it then pushes the `End Edge` to that cut
as the call's last step and returns `Done` (`jcc_shape`). So an `End` among a `Jcc` call's steps is that
edge (`jcc_end`), the walk's event before it is the call's `Branch` or `Gc`, and the machine at the cut's
`Label` is at the walk position `EdgeAt` (`edgeAt_of`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.JccSteps

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.RouteB.E2 (branch_cases residual_err push_edge_ok_end)

/-- The kinds of a producer's steps. -/
def kinds (p : mach_verify.segprod.Prod) : List StepKind := p.steps.val.map (fun s => s.kind)

theorem kinds_length (p : mach_verify.segprod.Prod) : (kinds p).length = p.steps.val.length := by
  simp [kinds]

theorem map_set_eq {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  by_cases e : i = n
  · subst e; simp
  · simp [List.getElem_set_ne e]

theorem set_same {α : Type} (l : List α) (i : Nat) (x : α) (h : l[i]? = some x) : l.set i x = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  by_cases e : i = n
  · subst e
    rw [List.getElem?_eq_getElem h2] at h
    simpa using (Option.some.inj h).symm
  · simp [List.getElem_set_ne e]

theorem set_mid {α : Type} (l : List α) (a b x : α) :
    (l ++ [a, b]).set l.length x = l ++ [x, b] := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

/-- `p'` is `p` with steps of kinds `ks` appended (links set anywhere), no end recorded. -/
structure Adds (p p' : mach_verify.segprod.Prod) (ks : List StepKind) : Prop where
  eqk : kinds p' = kinds p ++ ks
  rest : Rest p p'
  ends : p'.ends = p.ends

theorem Adds.refl (p : mach_verify.segprod.Prod) : Adds p p [] := ⟨by simp, Rest.refl p, rfl⟩

theorem Adds.trans {p p1 p2 : mach_verify.segprod.Prod} {ks ks' : List StepKind}
    (a : Adds p p1 ks) (b : Adds p1 p2 ks') : Adds p p2 (ks ++ ks') :=
  ⟨by rw [b.eqk, a.eqk, List.append_assoc], a.rest.trans b.rest, b.ends.trans a.ends⟩

theorem Adds.length {p p' : mach_verify.segprod.Prod} {ks : List StepKind} (a : Adds p p' ks) :
    p'.steps.val.length = p.steps.val.length + ks.length := by
  rw [← kinds_length, a.eqk, List.length_append, kinds_length]

theorem adds_push {p p' : mach_verify.segprod.Prod} {kind : StepKind}
    {writes : alloc.vec.Vec opt_verify.seg.Write} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_step p kind writes = ok (r, p')) :
    ((∀ x, r ≠ .Ok x) ∧ p' = p) ∨
      (∃ i : U32, r = .Ok i ∧ i.val = p.steps.val.length ∧ Adds p p' [kind]) := by
  rcases SegprodTrace.push_step_ok h with ⟨hr, e⟩ | ⟨i, hr, hi, hs, hrest, he⟩
  · exact .inl ⟨fun x hx => by (rw [hr] at hx; cases hx), e⟩
  · exact .inr ⟨i, hr, hi, by simp [JccSteps.kinds, hs, fresh], hrest, he⟩

theorem adds_link {p p' : mach_verify.segprod.Prod} {first prev i first' : U32}
    (h : mach_verify.segprod.link p first prev i = ok (p', first')) : Adds p p' [] := by
  obtain ⟨-, hrest, he, h0, h1⟩ := SegprodTrace.link_ok h
  refine ⟨?_, hrest, he⟩
  rw [List.append_nil]
  by_cases c : prev = opt_verify.seg.NONE
  · simp only [JccSteps.kinds, h0 c]
  · obtain ⟨hlt, hs⟩ := h1 c
    simp only [JccSteps.kinds, hs, map_set_eq]
    apply set_same
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    rfl

theorem adds_clobbers {p p1 : mach_verify.segprod.Prod} {first prev first1 prev1 : U32}
    {keep : Slice U32} {r : core.result.Result Unit U16}
    (h : mach_verify.segprod.push_rt_clobbers p first prev keep = ok (r, p1, first1, prev1)) :
    ((∀ x, r ≠ .Ok x) ∧ p1 = p) ∨ (r = .Ok () ∧ Adds p p1 [.Float]) := by
  unfold mach_verify.segprod.push_rt_clobbers at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨r0, p0⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · dsimp only at h
    obtain ⟨⟨p2, f2⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, -⟩ := e
    rcases adds_push hps with ⟨n, -⟩ | ⟨i, -, -, a⟩
    · exact absurd rfl (n v)
    · exact .inr ⟨rfl, a.trans (adds_link hl)⟩
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -, -⟩ := e
    rcases adds_push hps with ⟨-, e⟩ | ⟨i, hi, -⟩
    · exact .inl ⟨fun x hx => (by cases hx), e⟩
    · cases hi

/-- `push_edge` leaves the producer as it was, or appends one `End` and records its edge. -/
theorem edge_push {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (r, p')) {v : U32} (hr : r = .Ok v) :
    v.val = p.steps.val.length ∧ kinds p' = kinds p ++ [.End] ∧ Rest p p' ∧
      p'.ends.val = p.ends.val ++ [(v, .Edge block (alloc.vec.Vec.new U32))] := by
  subst hr
  rcases SegprodTrace.push_end_ok (push_edge_ok_end h) with ⟨n, -⟩ | ⟨i, hi, hv, hs, hrest, he⟩
  · exact absurd rfl (n v)
  · cases hi
    exact ⟨hv, by simp [kinds, hs, fresh], hrest, he⟩

theorem cut_of_congr {p p' : mach_verify.segprod.Prod} (h : p'.cut_of = p.cut_of) (l : U32) :
    mach_verify.segprod.cut_of p' l = mach_verify.segprod.cut_of p l := by
  unfold mach_verify.segprod.cut_of
  simp only [h]

theorem edge_offset_congr {p p' : mach_verify.segprod.Prod} (h : p'.frame = p.frame)
    (mf : BeamcCore.Mach.mach.PhysMachFunction) (b : U32) :
    mach_verify.segprod.edge_offset p' mf b = mach_verify.segprod.edge_offset p mf b := by
  unfold mach_verify.segprod.edge_offset
  simp only [h]

/-- No `End` among the steps added. -/
def NoEnd (p p' : mach_verify.segprod.Prod) : Prop :=
  ∃ ks, kinds p' = kinds p ++ ks ∧ opt_verify.seg.StepKind.End ∉ ks

theorem Adds.noEnd {p p' : mach_verify.segprod.Prod} {ks : List StepKind} (a : Adds p p' ks)
    (h : opt_verify.seg.StepKind.End ∉ ks) : NoEnd p p' := ⟨ks, a.eqk, h⟩

/-- The call returned no `Step`: the walk pushes nothing after it. -/
def NoStep (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∀ k ws, r ≠ .Ok (.Step k ws)

theorem noStep_err (c : U16) : NoStep (.Err c) := fun _ _ h => by cases h

/-- The steps are `ks` and the `End Edge` to the cut at `l'`, recorded at its own index; the call is at the stack
offset the cut's segment starts at (`ERR_FRAME`). -/
def EndEdge (p p' : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (s : I64) (l' : U32)
    (ks : List StepKind) : Prop :=
  ∃ e v : U32,
    (kinds p' = kinds p ++ (ks ++ [.End]) ∧ mach_verify.segprod.edge_offset p mf e = ok s) ∧
    mach_verify.segprod.cut_of p l' = ok e ∧ e ≠ opt_verify.seg.NONE ∧
    v.val = p.steps.val.length + ks.length ∧
    p'.ends.val = p.ends.val ++ [(v, .Edge e (alloc.vec.Vec.new U32))]

/-- The kinds before the edge: a stub's `Float, Gc`. -/
def StubKinds (ks : List StepKind) : Prop := ∃ sp roots lv room, ks = [.Float, .Gc sp roots lv room]

/-- What a stub's call leaves when it pushes no edge: `Float, Gc`, or on an error a prefix of them. -/
def StubPart (p p' : mach_verify.segprod.Prod) (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  ∃ ks, kinds p' = kinds p ++ ks ∧ (StubKinds ks ∨ ((∃ c, r = .Err c) ∧ (ks = [] ∨ ks = [.Float])))

/-- The kinds before the edge: the call's `Branch`, optionally followed by the `handler_jcc` `Float` clobber. -/
def BranchKinds (ks : List StepKind) : Prop :=
  ∃ c t e, ks = [.Branch c t e] ∨ ks = [.Branch c t e, .Float]

theorem edge_after {p p1 p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {l' c v : U32} {s : I64} {ks : List StepKind} (a : Adds p p1 ks)
    (hc : mach_verify.segprod.cut_of p1 l' = ok c) (hne : c ≠ opt_verify.seg.NONE)
    (h : mach_verify.segprod.push_edge p1 mf c s = ok (.Ok v, p')) :
    EndEdge p p' mf s l' ks := by
  obtain ⟨hv, hk, -, he⟩ := edge_push h rfl
  obtain ⟨o, ho, rfl⟩ := BeamcProofs.RouteB.E2.push_edge_offset h
  exact ⟨c, v, ⟨by rw [hk, a.eqk, List.append_assoc], by rw [← edge_offset_congr a.rest.frame]; exact ho⟩,
    by rw [← cut_of_congr a.rest.isCut]; exact hc, hne, by rw [hv, a.length], by rw [he, a.ends]⟩

theorem EndEdge.link {p p1 p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {s : I64}
    {l' : U32} {ks : List StepKind}
    (h : EndEdge p p1 mf s l' ks) (a : Adds p1 p' []) : EndEdge p p' mf s l' ks := by
  obtain ⟨e, v, ⟨h1, h1'⟩, h2, h3, h4, h5⟩ := h
  exact ⟨e, v, ⟨by rw [a.eqk, List.append_nil]; exact h1, h1'⟩, h2, h3, h4, by rw [a.ends, h5]⟩

/-- `push_edge` that fails leaves the producer as it was. -/
theorem edge_err {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {c : U16} {first prev : U32}
    (h : mach_verify.segprod.push_edge p mf block s = ok (.Err c, p')) : p' = p := by
  obtain ⟨-, hp⟩ := good_push_edge (good_refl p first prev) h
  rcases hp with ⟨-, e⟩ | ⟨e, he, -⟩
  · exact e
  · cases he

theorem edge_err_ne_zero {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {block : U32} {s : I64} {c : U16}
    (h : mach_verify.segprod.push_edge p mf block s = ok (.Err c, p')) : c ≠ 0#u16 := by
  unfold mach_verify.segprod.push_edge at h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · have e := (Prod.mk.inj (Result.ok_injective h)).1
    cases e; simp [mach_verify.segprod.ERR_FRAME]
  · unfold mach_verify.segprod.push_end at h
    obtain ⟨⟨r, p1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases push_step_ok hr with ⟨rfl, rfl⟩ | ⟨val, rfl, -⟩
    · rw [hr] at h
      simp only [Std.bind_ok] at h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
      dsimp only at hcf
      cases Result.ok_injective hcf
      dsimp only at h
      obtain ⟨r1, hr1, h⟩ := (bind_eq_ok _ _ _).mp h
      have hr1e : r1 = .Err mach_verify.segprod.ERR_SEGMENT_SIZE := by
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr1
        dsimp only at hr1
        obtain ⟨_, hr1', hr1⟩ := (bind_eq_ok _ _ _).mp hr1
        cases Result.ok_injective hr1'
        exact (Result.ok_injective hr1).symm
      subst hr1e
      have e := (Prod.mk.inj (Result.ok_injective h)).1
      cases e; simp [mach_verify.segprod.ERR_SEGMENT_SIZE]
    · rw [hr] at h
      simp only [Std.bind_ok] at h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      unfold core.result.Result.Insts.CoreOpsTry.branch at hcf
      dsimp only at hcf
      cases Result.ok_injective hcf
      dsimp only at h
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := (Prod.mk.inj (Result.ok_injective h)).1
      cases e

set_option maxHeartbeats 1000000 in
/-- **The tail of `jcc`'s stub arm**: `Float`, `Gc`, then the edge to a cut `stub.back` or a `Goto`. -/
theorem stub_shape {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {pos : Std.Usize} {stub : mach_verify.segprod.Stub} {first prev : Std.U32}
    {s1 : Slice Std.U32} {roots kept : alloc.vec.Vec opt_verify.seg.Loc}
    {ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {s : Std.I64}
    {sub : alloc.vec.Vec mach_verify.segprod.Task}
    {rr : core.result.Result mach_verify.segprod.Op U16} {p' ar' first' prev' sub'}
    (h : (do
            let (r, p1, first1, prev1) ←
              mach_verify.segprod.push_rt_clobbers p first prev s1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let room ← mach_verify.segprod.heap_room p1 mf pos stub
              let (r1, p2) ←
                mach_verify.segprod.push_step p1 (opt_verify.seg.StepKind.Gc
                  stub.sp roots kept room)
                  (alloc.vec.Vec.new opt_verify.seg.Write)
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (p3, first2) ←
                  mach_verify.segprod.link p2 first1 prev1 val
                let c ← mach_verify.segprod.cut_of p3 stub.back
                if c != opt_verify.seg.NONE
                then
                  let (r2, p4) ← mach_verify.segprod.push_edge p3 mf c s
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let (p5, first3) ←
                      mach_verify.segprod.link p4 first2 val val1
                    ok (core.result.Result.Ok mach_verify.segprod.Op.Done, p5,
                      ar1, first3, val, sub)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r3 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                        residual
                    ok (r3, p4, ar1, first2, val, sub)
                else
                  let «at» ← mach_verify.segprod.label_at p3 stub.back
                  if «at» = mach_verify.segprod.NOPOS
                  then
                    ok (core.result.Result.Err
                      mach_verify.segprod.ERR_MISSING_LABEL, p3, ar1, first2,
                      val, sub)
                  else
                    ok (core.result.Result.Ok (mach_verify.segprod.Op.Goto
                      «at»), p3, ar1, first2, val, sub)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                    residual
                ok (r2, p2, ar1, first1, prev1, sub)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  mach_verify.segprod.Op (core.convert.FromSame Std.U16)
                  residual
              ok (r1, p1, ar1, first1, prev1, sub)) =
        ok (rr, p', ar', first', prev', sub')) :
    (NoEnd p p' ∧ NoStep rr ∧ StubPart p p' rr) ∨
      (rr = .Ok .Done ∧ ∃ ks, StubKinds ks ∧ EndEdge p p' mf s stub.back ks) := by
  obtain ⟨⟨r, p1, f1, q1⟩, hpr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases branch_cases hcf with ⟨v, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · have a1 : Adds p p1 [.Float] := by
      rcases adds_clobbers hpr with ⟨n, -⟩ | ⟨-, a⟩
      · exact absurd rfl (n v)
      · exact a
    dsimp only at h
    obtain ⟨room, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨r1, p2⟩, hps, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
    rcases branch_cases hcf1 with ⟨g, rfl, rfl⟩ | ⟨c1, rfl, rfl⟩
    · dsimp only at h
      obtain ⟨⟨p3, f3⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
      have a3 : Adds p p3 [.Float, .Gc stub.sp roots kept room] := by
        rcases adds_push hps with ⟨n, -⟩ | ⟨i, -, -, a⟩
        · exact absurd rfl (n g)
        · exact (a1.trans a).trans (adds_link hl)
      obtain ⟨c, hc, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      by_cases hcut : (c != opt_verify.seg.NONE) = true
      · rw [if_pos hcut] at h
        obtain ⟨⟨r2, p4⟩, hpe, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf2, hcf2, h⟩ := (bind_eq_ok _ _ _).mp h
        rcases branch_cases hcf2 with ⟨e, rfl, rfl⟩ | ⟨c2, rfl, rfl⟩
        · dsimp only at h
          obtain ⟨⟨p5, f5⟩, hl2, h⟩ := (bind_eq_ok _ _ _).mp h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          exact .inr ⟨rfl, [.Float, .Gc stub.sp roots kept room],
            ⟨stub.sp, roots, kept, room, rfl⟩,
            (edge_after a3 hc (by simpa using hcut) hpe).link (adds_link hl2)⟩
        · dsimp only at h
          obtain ⟨r3, hr, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨c', rfl⟩ := residual_err hr
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          have e4 := edge_err (first := first) (prev := prev) hpe
          subst e4
          exact .inl ⟨a3.noEnd (by simp), noStep_err _, _, a3.eqk, .inl ⟨_, _, _, _, rfl⟩⟩
      · rw [if_neg hcut] at h
        obtain ⟨a, -, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        all_goals
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          exact .inl ⟨a3.noEnd (by simp), fun _ _ h => (by cases h), _, a3.eqk, .inl ⟨_, _, _, _, rfl⟩⟩
    · dsimp only at h
      obtain ⟨r2, hr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨c', rfl⟩ := residual_err hr
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      rcases adds_push hps with ⟨-, e⟩ | ⟨i, hi, -⟩
      · rw [e]; exact .inl ⟨a1.noEnd (by simp), noStep_err _, _, a1.eqk, .inr ⟨⟨_, rfl⟩, .inr rfl⟩⟩
      · cases hi
  · dsimp only at h
    obtain ⟨r1, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨c', rfl⟩ := residual_err hr
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    rcases adds_clobbers hpr with ⟨-, e⟩ | ⟨hx, -⟩
    · rw [e]; exact .inl ⟨(Adds.refl p).noEnd (by simp), noStep_err _, _, (Adds.refl p).eqk,
        .inr ⟨⟨_, rfl⟩, .inl rfl⟩⟩
    · cases hx

/-- What a `Jcc` call's steps are: no `End`, or the edge to the cut the branch or its stub leads to,
after the call's `Branch` or its stub's `Float, Gc`. -/
def JccShape (p p' : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction) (s : I64) (label : U32)
    (r : core.result.Result mach_verify.segprod.Op U16) : Prop :=
  (NoEnd p p' ∧ NoStep r ∧
    ((∃ sb, mach_verify.segprod.stub_at p mf label = ok (some sb)) → StubPart p p' r) ∧
    (mach_verify.segprod.stub_at p mf label = ok none →
      ∃ ks, kinds p' = kinds p ++ ks ∧
        (ks = [] ∨ (∃ c t e, ks = [.Branch c t e]) ∨
          (∃ err c t e, r = .Err err ∧ err ≠ 0#u16 ∧ ks = [.Branch c t e, .Float])))) ∨
  (r = .Ok .Done ∧ ∃ l' ks, EndEdge p p' mf s l' ks ∧
    ((mach_verify.segprod.stub_at p mf label = ok none ∧ l' = label ∧ BranchKinds ks) ∨
      ∃ sb, mach_verify.segprod.stub_at p mf label = ok (some sb) ∧ l' = sb.back ∧ StubKinds ks))

set_option maxHeartbeats 3000000 in
/-- **`jcc`'s steps.** -/
theorem jcc_shape {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {ar ar' : XA} {pos : Usize} {s : I64} {cond : beamc_core.mach.Cond} {label : U32}
    {onPath : alloc.vec.Vec U32} {first prev first' prev' : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {r : core.result.Result mach_verify.segprod.Op U16}
    (h : mach_verify.segprod.jcc p mf ar pos s cond label onPath first prev sub =
      ok (r, p', ar', first', prev', sub')) : JccShape p p' mf s label r := by
  -- every exit that returns the producer it was given
  have same : ∀ {x : core.result.Result mach_verify.segprod.Op U16} {a f q t}, NoStep x →
      ((∃ sb, mach_verify.segprod.stub_at p mf label = ok (some sb)) → ∃ c, x = .Err c) →
      (ok (x, p, a, f, q, t) : Result (core.result.Result mach_verify.segprod.Op U16 ×
        mach_verify.segprod.Prod × XA × U32 × U32 × alloc.vec.Vec mach_verify.segprod.Task)) =
        ok (r, p', ar', first', prev', sub') → JccShape p p' mf s label r := by
    intro x a f q t ns hs he
    have e := Result.ok_injective he
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact .inl ⟨(Adds.refl p).noEnd (by simp), ns, fun h => ⟨_, (Adds.refl p).eqk, .inr ⟨hs h, .inl rfl⟩⟩,
      fun _ => ⟨_, (Adds.refl p).eqk, .inl rfl⟩⟩
  unfold mach_verify.segprod.jcc at h
  obtain ⟨o, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | some stub =>
    have fin : ((NoEnd p p' ∧ NoStep r ∧ StubPart p p' r) ∨
        (r = .Ok .Done ∧ ∃ ks, StubKinds ks ∧ EndEdge p p' mf s stub.back ks)) →
        JccShape p p' mf s label r := by
      rintro (h | ⟨hr, ks, hk, he⟩)
      · exact .inl ⟨h.1, h.2.1, fun _ => h.2.2, fun h0 => by
          rw [hst] at h0
          cases Result.ok_injective h0⟩
      · exact .inr ⟨hr, stub.back, ks, he, .inr ⟨stub, hst, rfl, hk⟩⟩
    dsimp only at h
    by_cases hn : stub.sp = opt_verify.seg.NONE
    · by_cases hc : stub.collects = true
      · rw [if_pos hc, if_pos hn] at h
        exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
      · rw [if_neg hc] at h
        obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
          | true =>
            simp only [↓reduceIte] at h
            rw [if_pos hn] at h
            obtain ⟨⟨rr, kept⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
            exact fin (stub_shape h)
    · by_cases hc : stub.collects = true
      · rw [if_pos hc, if_neg hn] at h
        obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
        try dsimp only at h
        split at h
        · exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
        · obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
            cases b1 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
            | true =>
              simp only [↓reduceIte] at h
              try rw [if_neg hn] at h
              obtain ⟨⟨rr, kept⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
              obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
              exact fin (stub_shape h)
      · rw [if_neg hc] at h
        obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
          cases b1 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h
          | true =>
            simp only [↓reduceIte] at h
            rw [if_neg hn] at h
            obtain ⟨⟨rr, kept⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨⟨roots, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨keep, -, h⟩ := (bind_eq_ok _ _ _).mp h
            exact fin (stub_shape h)
  | none =>
    have ns : ¬ ∃ sb, mach_verify.segprod.stub_at p mf label = ok (some sb) := by
      rintro ⟨_, h⟩
      rw [hst] at h
      cases Result.ok_injective h
    simp only at h
    obtain ⟨tp, -, h2⟩ := (bind_eq_ok _ _ _).mp h
    clear h
    by_cases c : tp = mach_verify.segprod.NOPOS
    · rw [if_pos c] at h2
      exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h2
    rw [if_neg c] at h2
    obtain ⟨x, hp1, h3⟩ := (bind_eq_ok _ _ _).mp h2
    clear h2
    have e1 : x.1 = p := by
      obtain ⟨p1, mf1, fold⟩ := x
      by_cases c1 : pos > 0#usize
      · rw [if_pos c1] at hp1
        obtain ⟨b, -, hp2⟩ := (bind_eq_ok _ _ _).mp hp1
        by_cases c2 : b = true
        · rw [if_pos c2] at hp2
          obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp2
          obtain ⟨mo, -, hp4⟩ := (bind_eq_ok _ _ _).mp hp3
          obtain ⟨⟨p2, b1⟩, hmo, hp5⟩ := (bind_eq_ok _ _ _).mp hp4
          have e := ok_fst hp5
          subst e
          cases mo <;> simp only at hmo <;>
            first
              | exact (ok_fst hmo).symm
              | (obtain ⟨_, -, hmo'⟩ := (bind_eq_ok _ _ _).mp hmo; exact (ok_fst hmo').symm)
        · rw [if_neg c2] at hp2
          exact (ok_fst hp2).symm
      · rw [if_neg c1] at hp1
        exact (ok_fst hp1).symm
    have em : x.2.1 = mf := by
      obtain ⟨p1, mf1, fold⟩ := x
      by_cases c1 : pos > 0#usize
      · rw [if_pos c1] at hp1
        obtain ⟨b, -, hp2⟩ := (bind_eq_ok _ _ _).mp hp1
        by_cases c2 : b = true
        · rw [if_pos c2] at hp2
          obtain ⟨_, -, hp3⟩ := (bind_eq_ok _ _ _).mp hp2
          obtain ⟨mo, -, hp4⟩ := (bind_eq_ok _ _ _).mp hp3
          obtain ⟨⟨p2, b1⟩, -, hp5⟩ := (bind_eq_ok _ _ _).mp hp4
          exact (congrArg (fun z => z.2.1) (Result.ok_injective hp5)).symm
        · rw [if_neg c2] at hp2
          exact (congrArg (fun z => z.2.1) (Result.ok_injective hp2)).symm
      · rw [if_neg c1] at hp1
        exact (congrArg (fun z => z.2.1) (Result.ok_injective hp1)).symm
    obtain ⟨p1, mf1, fold⟩ := x
    simp only at e1 em
    have e1' : p = p1 := e1.symm
    subst e1'
    have em' : mf = mf1 := em.symm
    subst em'
    clear hp1
    simp only [uncurry_eq] at h3
    by_cases hf : fold = true
    · rw [if_pos hf] at h3
      obtain ⟨i, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
      exact same (fun _ _ h => by cases h) (fun h => (ns h).elim) h4
    rw [if_neg hf] at h3
    obtain ⟨exc, -, h4⟩ := (bind_eq_ok _ _ _).mp h3
    obtain ⟨n, -, h5⟩ := (bind_eq_ok _ _ _).mp h4
    obtain ⟨⟨fl, ar1⟩, -, h6⟩ := (bind_eq_ok _ _ _).mp h5
    simp only [uncurry_eq] at h6
    obtain ⟨ci, -, h7⟩ := (bind_eq_ok _ _ _).mp h6
    obtain ⟨⟨cn, ar2⟩, -, h8⟩ := (bind_eq_ok _ _ _).mp h7
    simp only [uncurry_eq] at h8
    obtain ⟨⟨r0, p2⟩, hp2, h9⟩ := (bind_eq_ok _ _ _).mp h8
    simp only [uncurry_eq] at h9
    clear h3 h4 h5 h6 h7 h8
    obtain ⟨cf, hcf, h10⟩ := (bind_eq_ok _ _ _).mp h9
    clear h9
    rcases branch_cases hcf with ⟨b, rfl, rfl⟩ | ⟨c1, rfl, rfl⟩
    swap
    · dsimp only at h10
      obtain ⟨r1, hr, h11⟩ := (bind_eq_ok _ _ _).mp h10
      obtain ⟨c', rfl⟩ := residual_err hr
      have e2 : p2 = p := by
        rcases adds_push hp2 with ⟨-, e⟩ | ⟨i, hi, -⟩
        · exact e
        · cases hi
      subst e2
      exact same (noStep_err _) (fun _ => ⟨_, rfl⟩) h11
    obtain ⟨hb, a2⟩ : b.val = p.steps.val.length ∧
        Adds p p2 [.Branch cn opt_verify.seg.NONE opt_verify.seg.NONE] := by
      rcases adds_push hp2 with ⟨n, -⟩ | ⟨i, hi, hv, a⟩
      · exact absurd rfl (n b)
      · cases hi; exact ⟨hv, a⟩
    dsimp only at h10
    obtain ⟨p3, hp3, h11⟩ := (bind_eq_ok _ _ _).mp h10
    have a23 : Adds p2 p3 [] := by
      split at hp3
      · obtain ⟨v, -, hp3'⟩ := (bind_eq_ok _ _ _).mp hp3
        rw [← Result.ok_injective hp3']
        exact ⟨by simp [JccSteps.kinds], ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      · rw [← Result.ok_injective hp3]
        exact Adds.refl p2
    obtain ⟨⟨p4, f4⟩, hp4, h12⟩ := (bind_eq_ok _ _ _).mp h11
    simp only [uncurry_eq] at h12
    have a4 : Adds p p4 [.Branch cn opt_verify.seg.NONE opt_verify.seg.NONE] :=
      (a2.trans a23).trans (adds_link hp4)
    obtain ⟨bc, hbc, h13⟩ := (bind_eq_ok _ _ _).mp h12
    clear h10 h11 h12
    by_cases hcut : (bc != opt_verify.seg.NONE) = true
    swap
    · rw [if_neg hcut] at h13
      obtain ⟨v, -, h14⟩ := (bind_eq_ok _ _ _).mp h13
      obtain ⟨sub1, -, h15⟩ := (bind_eq_ok _ _ _).mp h14
      obtain ⟨i1, -, h16⟩ := (bind_eq_ok _ _ _).mp h15
      obtain ⟨sub2, -, h17⟩ := (bind_eq_ok _ _ _).mp h16
      have e := Result.ok_injective h17
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -⟩ := e
      exact .inl ⟨a4.noEnd (by simp), fun _ _ h => (by cases h), fun h => (ns h).elim,
        fun _ => ⟨_, a4.eqk, .inr (.inl ⟨_, _, _, rfl⟩)⟩⟩
    rw [if_pos hcut] at h13
    obtain ⟨⟨mf2, hj⟩, hmf2, h14⟩ := (bind_eq_ok _ _ _).mp h13
    have hmf2eq : mf2 = mf := by
      split at hmf2
      · obtain ⟨_, -, hmf2⟩ := (bind_eq_ok _ _ _).mp hmf2
        obtain ⟨mo, -, hmf2⟩ := (bind_eq_ok _ _ _).mp hmf2
        obtain ⟨_, -, hmf2⟩ := (bind_eq_ok _ _ _).mp hmf2
        exact (Prod.mk.inj (Result.ok_injective hmf2)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective hmf2)).1.symm
    subst mf2
    simp only [uncurry_apply_pair] at h14
    by_cases hhj : hj = true
    · rw [if_pos hhj] at h14
      obtain ⟨_, -, h14⟩ := (bind_eq_ok _ _ _).mp h14
      obtain ⟨_, -, h14⟩ := (bind_eq_ok _ _ _).mp h14
      obtain ⟨⟨r1, p5⟩, hp5, h14⟩ := (bind_eq_ok _ _ _).mp h14
      simp only [uncurry_apply_pair] at h14
      rcases adds_push hp5 with ⟨hr1, rfl⟩ | ⟨val1, hr1, hv1, a5⟩
      · cases r1 with
        | Ok i => exact absurd rfl (hr1 i)
        | Err er =>
          obtain ⟨cf1, hcf1, h15⟩ := (bind_eq_ok _ _ _).mp h14
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          cases Result.ok_injective hcf1
          dsimp only at h15
          obtain ⟨r2, hr2, h16⟩ := (bind_eq_ok _ _ _).mp h15
          obtain ⟨c', rfl⟩ := residual_err hr2
          have e := Result.ok_injective h16
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          exact .inl ⟨a4.noEnd (by simp), noStep_err _, fun h => (ns h).elim,
            fun _ => ⟨_, a4.eqk, .inr (.inl ⟨_, _, _, rfl⟩)⟩⟩
      · subst hr1
        rw [show core.result.Result.Insts.CoreOpsTry.branch
          (core.result.Result.Ok val1 : core.result.Result U32 U16) =
          ok (core.ops.control_flow.ControlFlow.Continue val1) from rfl] at h14
        simp only [Std.bind_ok] at h14
        obtain ⟨⟨r2, p6⟩, hp6, h14⟩ := (bind_eq_ok _ _ _).mp h14
        simp only [uncurry_apply_pair] at h14
        obtain ⟨cf2, hcf2, h15⟩ := (bind_eq_ok _ _ _).mp h14
        rcases branch_cases hcf2 with ⟨val2, rfl, rfl⟩ | ⟨c2, rfl, rfl⟩
        swap
        · dsimp only at h15
          obtain ⟨r3, hr3, h16⟩ := (bind_eq_ok _ _ _).mp h15
          have hr3e : r3 = .Err c2 := by
            unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr3
            dsimp only at hr3
            obtain ⟨_, hr3', hr3⟩ := (bind_eq_ok _ _ _).mp hr3
            cases Result.ok_injective hr3'
            exact (Result.ok_injective hr3).symm
          subst hr3e
          have e := Result.ok_injective h16
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, -⟩ := e
          have e5 := edge_err (first := first) (prev := prev) hp6
          subst e5
          exact .inl ⟨(a4.trans a5).noEnd (by simp), noStep_err _, fun h => (ns h).elim,
            fun _ => ⟨_, (a4.trans a5).eqk, .inr (.inr ⟨_, _, _, _, rfl, edge_err_ne_zero hp6, rfl⟩)⟩⟩
        dsimp only at h15
        obtain ⟨e', v', ⟨k6, o6⟩, hc6, hne6, hv6, he6⟩ :=
          edge_after (a4.trans a5) (by rw [← cut_of_congr a5.rest.isCut] at hbc; exact hbc) (by simpa using hcut) hp6
        obtain ⟨i2, hi2, h16⟩ := (bind_eq_ok _ _ _).mp h15
        obtain ⟨⟨ssc, backc⟩, hmc, h16⟩ := (bind_eq_ok _ _ _).mp h16
        obtain ⟨i3, hi3, h16⟩ := (bind_eq_ok _ _ _).mp h16
        obtain ⟨⟨ss1, back1⟩, hm1, h16⟩ := (bind_eq_ok _ _ _).mp h16
        obtain ⟨sk, hsk, h16⟩ := (bind_eq_ok _ _ _).mp h16
        obtain ⟨_, -, h16⟩ := (bind_eq_ok _ _ _).mp h16
        obtain ⟨_, -, h16⟩ := (bind_eq_ok _ _ _).mp h16
        obtain ⟨_, -, h16⟩ := (bind_eq_ok _ _ _).mp h16
        have ee := Result.ok_injective h16
        simp only [Prod.mk.injEq] at ee
        obtain ⟨rfl, rfl, -⟩ := ee
        have hi3v : i3.val = b.val := by
          simp only [lift] at hi3
          rw [← Result.ok_injective hi3]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have hib : i3.val = (kinds p).length := by rw [kinds_length, hi3v, hb]
        obtain ⟨hltc, hssc, hsetc⟩ := index_mut_elem hmc
        obtain ⟨hlt1, hss1, hset1⟩ := index_mut_elem hm1
        have hkc : kinds { p6 with steps := backc { ssc with next := val2 } } = kinds p6 := by
          show ((backc { ssc with next := val2 }).val.map (fun s => s.kind)) = _
          rw [hsetc, map_set_eq]
          show (kinds p6).set i2.val ssc.kind = kinds p6
          apply List.ext_getElem?
          intro k
          by_cases hk : k = i2.val
          · subst hk
            rw [List.getElem?_set_self (by rw [kinds_length]; exact hltc)]
            unfold JccSteps.kinds
            rw [List.getElem?_map, List.getElem?_eq_getElem hltc, hssc]
            rfl
          · rw [List.getElem?_set_ne (Ne.symm hk)]
        have hkb : ss1.kind = .Branch cn opt_verify.seg.NONE opt_verify.seg.NONE := by
          have h1 : (kinds { p6 with steps := backc { ssc with next := val2 } })[i3.val]? = some ss1.kind := by
            unfold JccSteps.kinds; rw [List.getElem?_map, List.getElem?_eq_getElem hlt1, hss1]; rfl
          rw [hkc, k6, hib] at h1
          simpa using h1.symm
        rw [hkb] at hsk
        have hsk' := Result.ok_injective hsk
        refine .inr ⟨rfl, label, [sk, .Float], ⟨e', v', ⟨?_, o6⟩, hc6, hne6, by simpa using hv6, he6⟩,
          .inl ⟨hst, rfl, cn, val1, opt_verify.seg.NONE, .inr (by rw [← hsk'])⟩⟩
        show ((back1 { ss1 with kind := sk }).val.map (fun s => s.kind)) = _
        rw [hset1, map_set_eq]
        show (kinds { p6 with steps := backc { ssc with next := val2 } }).set i3.val sk = _
        rw [hkc, k6, hib]
        simp [List.set_append]
    · rw [if_neg hhj] at h14
      obtain ⟨⟨r1, p5⟩, hp5, h14⟩ := (bind_eq_ok _ _ _).mp h14
      simp only [uncurry_eq] at h14
      obtain ⟨cf1, hcf1, h15⟩ := (bind_eq_ok _ _ _).mp h14
      rcases branch_cases hcf1 with ⟨e, rfl, rfl⟩ | ⟨c2, rfl, rfl⟩
      swap
      · dsimp only at h15
        obtain ⟨r2, hr, h16⟩ := (bind_eq_ok _ _ _).mp h15
        obtain ⟨c', rfl⟩ := residual_err hr
        have e := Result.ok_injective h16
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        have e4 := edge_err (first := first) (prev := prev) hp5
        subst e4
        exact .inl ⟨a4.noEnd (by simp), noStep_err _, fun h => (ns h).elim,
          fun _ => ⟨_, a4.eqk, .inr (.inl ⟨_, _, _, rfl⟩)⟩⟩
      dsimp only at h15
      obtain ⟨e', v', ⟨k5, o5⟩, hc5, hne5, hv5, he5⟩ :=
        edge_after a4 hbc (by simpa using hcut) hp5
      obtain ⟨i1, hi1, h16⟩ := (bind_eq_ok _ _ _).mp h15
      have hi1v : i1.val = b.val := by
        simp only [lift] at hi1
        rw [← Result.ok_injective hi1]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      obtain ⟨⟨ss, back⟩, hidx, h17⟩ := (bind_eq_ok _ _ _).mp h16
      simp only [uncurry_eq] at h17
      obtain ⟨sk, hsk, h18⟩ := (bind_eq_ok _ _ _).mp h17
      obtain ⟨i2, -, h19⟩ := (bind_eq_ok _ _ _).mp h18
      obtain ⟨v, -, h20⟩ := (bind_eq_ok _ _ _).mp h19
      obtain ⟨sub1, -, h21⟩ := (bind_eq_ok _ _ _).mp h20
      have ee := Result.ok_injective h21
      simp only [Prod.mk.injEq] at ee
      obtain ⟨rfl, rfl, -⟩ := ee
      obtain ⟨hlt, hss, hset⟩ := index_mut_elem hidx
      have hib : i1.val = (kinds p).length := by rw [kinds_length, hi1v, hb]
      have hkb : ss.kind = .Branch cn opt_verify.seg.NONE opt_verify.seg.NONE := by
        have h1 : (kinds p5)[i1.val]? = some ss.kind := by
          unfold JccSteps.kinds
          rw [List.getElem?_map, List.getElem?_eq_getElem hlt, hss]
          rfl
        rw [k5, hib] at h1
        simpa using h1.symm
      rw [hkb] at hsk
      have hsk' := Result.ok_injective hsk
      refine .inr ⟨rfl, label, [sk], ⟨e', v', ⟨?_, o5⟩, hc5, hne5, by simpa using hv5, he5⟩,
        .inl ⟨hst, rfl, cn, e, opt_verify.seg.NONE, .inl (by rw [← hsk'])⟩⟩
      show ((back { ss with kind := sk }).val.map (fun s => s.kind)) = _
      rw [hset, map_set_eq]
      show (kinds p5).set i1.val sk = _
      rw [k5, hib]
      exact set_mid _ _ _ _

/-- `jcc_shape` of a `Jcc` call. -/
theorem call_shape {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {cond : beamc_core.mach.Cond} {l : U32}
    (ho : c.op = .Jcc cond l) : JccShape c.pB c.pA mf c.sp l c.r := by
  have h := c.eq
  rw [ho] at h
  rcases one_op_jcc_split h with ⟨hp, -, -, -, -, -, -, -, hr⟩ | ⟨hp, -, -, -, -, -, -, h2, hrp, hrh, _, _, hr⟩ | ⟨h, -, -⟩
  · -- a folded arithmetic check pushes nothing
    rw [hp]
    refine .inl ⟨(Adds.refl _).noEnd (by simp), past_check_noStep hr, fun ⟨sb, hs⟩ => ?_,
      fun _ => ⟨_, (Adds.refl _).eqk, .inl rfl⟩⟩
    rcases past_check_cases hr with ⟨hb, -⟩ | ⟨-, he⟩
    · cases noStub_of_prop hb hs
    · exact ⟨_, (Adds.refl _).eqk, .inr ⟨⟨_, he⟩, .inl rfl⟩⟩
  · -- an absorbed handler-call check pushes nothing
    rw [hp]
    refine .inl ⟨(Adds.refl _).noEnd (by simp), (by rw [hr]; exact nofun),
      fun ⟨sb, hs⟩ => ?_, fun _ => ⟨_, (Adds.refl _).eqk, .inl rfl⟩⟩
    obtain ⟨-, h1, -, hjcc, -, hnst⟩ := resolver_handler_call_spec hrh
    rw [show c.pB.resolver_pos.val + 2 = c.pos.val by omega, c.atOp, ho] at hjcc
    cases Option.some.inj hjcc
    rw [hnst] at hs
    cases Result.ok_injective hs
  · exact jcc_shape h

/-- **An `End` a `Jcc` call pushed is its cut edge**: the call returned `Done`, the edge is its last
step and its one end, it leads to the cut at the branch's label (or a cold stub's `back`), and the step
before it is the call's `Branch` (or its `Float` clobber, or the stub's `Gc`); the call is at the offset
the cut's segment starts at. -/
theorem jcc_end {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) {cond : beamc_core.mach.Cond} {l : U32}
    (ho : c.op = .Jcc cond l) {j : Nat} {b : SymStep} (lo : c.pB.steps.val.length ≤ j)
    (hb : c.pA.steps.val[j]? = some b) (hk : b.kind = .End) :
    c.r = .Ok .Done ∧ ∃ l' ks e v,
      ((mach_verify.segprod.stub_at c.pB mf l = ok none ∧ l' = l ∧ BranchKinds ks) ∨
        ∃ sb, mach_verify.segprod.stub_at c.pB mf l = ok (some sb) ∧ l' = sb.back ∧ StubKinds ks) ∧
      kinds c.pA = kinds c.pB ++ (ks ++ [.End]) ∧
      j = c.pB.steps.val.length + ks.length ∧ j + 1 = c.pA.steps.val.length ∧
      mach_verify.segprod.cut_of c.pB l' = ok e ∧
      (e ≠ opt_verify.seg.NONE ∧ mach_verify.segprod.edge_offset c.pB mf e = ok c.sp) ∧ v.val = j ∧
      c.pA.ends.val = c.pB.ends.val ++ [(v, .Edge e (alloc.vec.Vec.new U32))] := by
  have sh := call_shape c ho
  have hkj : (kinds c.pA)[j]? = some .End := by
    unfold JccSteps.kinds
    rw [List.getElem?_map, hb, Option.map_some, hk]
  have lo' : (kinds c.pB).length ≤ j := by rw [kinds_length]; exact lo
  rcases sh with ⟨⟨ks, k1, n1⟩, -⟩ | ⟨hr, l', ks, ⟨e, v, ⟨k1, ho⟩, hc, hne, hv, hend⟩, hl⟩
  · rw [k1, List.getElem?_append_right lo'] at hkj
    exact absurd (List.mem_of_getElem? hkj) n1
  · have nk : opt_verify.seg.StepKind.End ∉ ks := by
      rcases hl with ⟨-, -, _, _, _, rfl | rfl⟩ | ⟨_, -, -, _, _, _, _, rfl⟩ <;> simp
    have hj : j = c.pB.steps.val.length + ks.length := by
      rw [k1, List.getElem?_append_right lo', kinds_length] at hkj
      by_cases hlt : j - c.pB.steps.val.length < ks.length
      · rw [List.getElem?_append_left hlt] at hkj
        exact absurd (List.mem_of_getElem? hkj) nk
      · have := (List.getElem?_eq_some_iff.mp hkj).1
        simp only [List.length_append, List.length_singleton] at this
        omega
    have hlen : c.pA.steps.val.length = c.pB.steps.val.length + ks.length + 1 := by
      have h := congrArg List.length k1
      simp only [kinds_length, List.length_append, List.length_singleton] at h
      omega
    exact ⟨hr, l', ks, e, v, hl, k1, hj, by omega, hc, ⟨hne, ho⟩, by omega, hend⟩

/-- The producer's own `End` step of a call in the segment's table. -/
theorem inCall_end {W : CutWalk.SegCalls} {ci : Usize} {steps : List SymStep}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    {j : Nat} {a : SymStep} (ha : steps[j]? = some a) (hk : a.kind = .End)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) :
    c.pB.steps.val.length ≤ j ∧ ∃ b, c.pA.steps.val[j]? = some b ∧ b.kind = .End := by
  obtain ⟨c', hc', o, -⟩ := I.get j a ha
  rw [hc] at hc'
  cases hc'
  cases o with
  | stepped hs _ _ _ =>
    -- `jcc` returns no `Step`
    rcases call_shape c ho with ⟨-, n, -⟩ | ⟨hr, -⟩
    · exact absurd hs (n _ _)
    · rw [hr] at hs; cases hs
  | inCall lo hb same _ =>
    refine ⟨lo, _, hb, ?_⟩
    have s := same.1
    rw [hk] at s
    exact SegprodTrace.kind_of_skel s.symm (fun _ _ _ h => by cases h)

/-- **`EdgeStep` from the segment**: the walk at an `End` step of a `Jcc` call is at its cut edge. -/
theorem edgeStep_of {W : CutWalk.SegCalls} {ci : Usize} {steps : List SymStep}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    {j : Nat} {a : SymStep} (ha : steps[j]? = some a) (hk : a.kind = .End)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci j = some c)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) : CutWalk.EdgeStep W c j := by
  obtain ⟨lo, b, hb, hbk⟩ := inCall_end I ha hk hc ho
  exact ⟨(jcc_end c ho lo hb hbk).1, ⟨cond, l, ho⟩, b, hb, hbk⟩

/-- **The supplier of `EdgeAt`** (`TgtPc` after the event of a `Jcc` whose taken branch, or whose cold
stub's way back, is a cut): the walk is at the call's `End` and the machine at the `Label` the branch
(or the stub) leads to. `hpc`, the machine's half, is a named premise (RULES TAIL-RESOLVER-POS,
EDGE-AT-PC; LV, with EMPTY-STEPS). -/
theorem edgeAt_of {World : Type} {W : CutWalk.SegCalls} {ci : Usize} {steps : List SymStep}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 steps W.arF (W.C ci))
    {σt : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {a : SymStep} (ha : steps[y.2.2.1.step.val]? = some a) (hk : a.kind = .End)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l)
    (hpc : ∀ l', CutWalk.EdgeLabel W c l l' → σt.m.pc = SegprodTrace.labelAt c.pB l') :
    CutWalk.EdgeAt W c σt c.sp y := by
  obtain ⟨lo, b, hb, hbk⟩ := inCall_end I ha hk hc ho
  obtain ⟨hr, l', _, _, _, hl, -⟩ := jcc_end c ho lo hb hbk
  have hl' : CutWalk.EdgeLabel W c l l' := by
    rcases hl with ⟨h1, h2, -⟩ | ⟨sb, h1, h2, -⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨sb, h1, h2⟩
  exact ⟨.inl ⟨hr, ⟨cond, l, ho⟩, b, hb, hbk⟩, rfl, cond, l, l', ho, hl', hpc l' hl'⟩

/-- **What the walk reads at a `Jcc`'s cut edge**: `end_of` gives the `Edge` to the cut the producer
has at the edge's label, a cut of the function. -/
theorem edgeStep_end {W : CutWalk.SegCalls} {ci : Usize} {s : opt_verify.seg.Segment}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (en : SegprodTrace.EndsInv (W.C ci) s.steps.val s.ends.val)
    {j : U32} {a : SymStep} (ha : s.steps.val[j.val]? = some a) (hk : a.kind = .End)
    {c : SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci j.val = some c)
    {cond : beamc_core.mach.Cond} {l : U32} (ho : c.op = .Jcc cond l) :
    ∃ l' e, CutWalk.EdgeLabel W c l l' ∧ mach_verify.segprod.cut_of W.p0 l' = ok e ∧
      e ≠ opt_verify.seg.NONE ∧
      certcheck_mach.end_of s j = ok (some (.Edge e (alloc.vec.Vec.new U32))) := by
  obtain ⟨lo, b, hb, hbk⟩ := inCall_end I ha hk hc ho
  obtain ⟨-, l', _, e, v, hl, -, -, -, hcut, ⟨hne, -⟩, hv, hend⟩ := jcc_end c ho lo hb hbk
  have ev : v = j := UScalar.eq_of_val_eq hv
  subst ev
  refine ⟨l', e, ?_, ?_, hne, SegEnds.end_of_call en hc hend⟩
  · rcases hl with ⟨h1, h2, -⟩ | ⟨sb, h1, h2, -⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨sb, h1, h2⟩
  · rw [← cut_of_congr (I.lp _ _ hc).2.isCut]; exact hcut

end BeamcProofs.CertCheck.JccSteps
