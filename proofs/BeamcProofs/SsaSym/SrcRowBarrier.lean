import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.SsaSym.SrcRowPair

/-!
# A src row that pairs a barrier, decomposed (EVENT-STEP's src side; LV)

`src_row_next` (rule 8) decomposes the rows that consume no barrier pair. `src_row_barrier` is its
counterpart for a row that does (rule 6's step): a `Raising` or `Effect` instruction whose
`barrier_key` the walk paired with the next target barrier (`pair_barrier`), its definitions bound to
the barrier's results (`Binds`).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

local macro "bad_if " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (cases $hc:ident : $c
             case true => exact absurd (iteB_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteB_f $hc:ident $h:ident))

local macro "bad_ifp " c:term " as " hc:ident " in " h:ident : tactic =>
  `(tactic| (by_cases $hc:ident : $c
             · exact absurd (iteP_t $hc:ident $h:ident) (fun e => by have e' := Result.ok_injective e; simp at e')
             replace $h:ident := iteP_f $hc:ident $h:ident))

/-- **`ps'` is `ps` with the values `vs` bound to the nodes `rs`**, in order. -/
def Binds (ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (vs : List ssa.ValId)
    (rs : List U32) : Prop :=
  envOf ps' = (vs.zip rs).foldl (fun e p => e.set p.1.val p.2.val) (envOf ps) ∧
    ps' = { ps with env := ps'.env }

/-- What a paired row binds: the barrier's results to its definitions, each being its definition's own leaf
(SRC-ROW-AT-DST; `arp`: the arena at the pair, before the exception check). -/
structure BarBinds (ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (defs : List ssa.ValId) (r : List U32) (arp ar3 ar' : ssa_sym.sym.Arena) : Prop where
  binds : Binds ps1 ps' defs r
  arena : ar' = ar3
  leaf : ∀ (j : Nat) d x, defs[j]? = some d → r[j]? = some x → arp.nodes.val[x.val]? = some (.Val d)

/-- The node `n` is the leaf of `v`, when the checker says so. -/
theorem is_val_of_true {ar : ssa_sym.sym.Arena} {n : U32} {v : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.is_val_of ar n v = ok true) :
    ar.nodes.val[n.val]? = some (.Val v) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.is_val_of at h
  obtain ⟨m, hm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have g := BeamcProofs.CertCheck.ArenaFacts.get_ok hm
  cases m
  case Val u =>
    have e : u = v := of_decide_eq_true (Result.ok_injective h)
    rw [g, e]
  all_goals exact absurd (Result.ok_injective h) (by simp)

/-- **Each result of a paired row is its destination's leaf** (`results_are_dsts`; SRC-ROW-AT-DST). -/
theorem results_are_dsts_at {ar : ssa_sym.sym.Arena} {defs : Slice (ssa.ValId × U32)} {res : Slice U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts ar defs res = ok true) (j : Nat) {d : ssa.ValId}
    {r : U32} (hd : (defs.val.map (·.1))[j]? = some d) (hr : res.val[j]? = some r) :
    ar.nodes.val[r.val]? = some (.Val d) := by
  have hj : j < (Slice.len defs).val := by
    have := (List.getElem?_eq_some_iff.mp hd).1
    simpa [Slice.len] using this
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts
    BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun s : Bool × Usize => s.1 = true → j < s.2.val → ar.nodes.val[r.val]? = some (.Val d))
    (fun b => b = true → ar.nodes.val[r.val]? = some (.Val d)) (fun s s' hI hs => ?_) (fun s b hI hs => ?_) _ _
    (fun _ h0 => absurd h0 (by simp)) h rfl
  · rcases s with ⟨ok1, i⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts_loop.body ar defs res ok1 i =
      ok (cont s') at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts_loop.body at hs
    by_cases hlt : i < Slice.len defs
    swap
    · exact absurd (Result.ok_injective (iteP_f hlt hs)) (by simp)
    replace hs := iteP_t hlt hs
    cases ok1
    · exact absurd (Result.ok_injective (iteB_f rfl hs)) (by simp)
    replace hs := iteB_t rfl hs
    bindv hs as x with hx
    bindv hs as ⟨vi, c⟩ with hv
    bindv hs as b2 with hb2
    bindv hs as i2 with hi2
    cases Result.ok_injective hs
    intro ht hji
    have ht : b2 = true := ht
    subst ht
    have hs2 := UScalar.add_equiv i 1#usize
    rw [hi2] at hs2
    simp at hs2
    have hji : j < i2.val := hji
    by_cases old : j < i.val
    · exact hI rfl old
    have i0 : i.val = j := by omega
    obtain ⟨h1, e1⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
    obtain ⟨h2, e2⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
    have ex : x = r := by
      have := List.getElem?_eq_getElem h1
      rw [← e1, i0, hr] at this
      exact (Option.some.inj this).symm
    have ev : vi = d := by
      have h3 : (defs.val.map (·.1))[i.val]? = some vi := by
        rw [List.getElem?_map, List.getElem?_eq_getElem h2, ← e2]
        rfl
      rw [i0, hd] at h3
      exact (Option.some.inj h3).symm
    rw [← ex, ← ev]
    exact is_val_of_true hb2
  · rcases s with ⟨ok1, i⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts_loop.body ar defs res ok1 i =
      ok (done b) at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.results_are_dsts_loop.body at hs
    intro hb
    by_cases hlt : i < Slice.len defs
    · replace hs := iteP_t hlt hs
      cases ok1
      · have e := Result.ok_injective (iteB_f rfl hs)
        simp only [ControlFlow.done.injEq] at e
        rw [← e] at hb
        cases hb
      replace hs := iteB_t rfl hs
      bindv hs as x with hx
      bindv hs as ⟨vi, c⟩ with hv
      bindv hs as b2 with hb2
      bindv hs as i2 with hi2
      exact absurd (Result.ok_injective hs) (by simp)
    · have e := Result.ok_injective (iteP_f hlt hs)
      simp only [ControlFlow.done.injEq] at e
      refine hI (e.trans hb) ?_
      have : ¬ i.val < (Slice.len defs).val := hlt
      show j < i.val
      omega

/-- **What the exception check did on a row that goes on** (U1): `exc_decide` answered `VALID`
for the row's edge: no edge and nothing read, or the path's decision that the call did not raise. -/
def ExcNext (px : BeamcCore.Opt.certfmt.PathExt) (s3 : ssa_sym.ssa.InstrSym)
    (r : alloc.vec.Vec U32) (ar3 : ssa_sym.sym.Arena) (ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w1 : U64)
    (ar4 : ssa_sym.sym.Arena) (ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w2 : U64) : Prop :=
  ∃ handler,
    BeamcCore.CertCheck.certcheck_mach.path_check.exit_block s3.exit = ok handler ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref handler false w1 =
      ok (BeamcCore.CertCheck.opt_verify.VALID, ar4, ps2, w2)

/-- The check moves only the decision cursor, and its arena did not overflow. -/
theorem ExcNext.shape {px : BeamcCore.Opt.certfmt.PathExt} {s3 : ssa_sym.ssa.InstrSym}
    {r : alloc.vec.Vec U32}
    {ar3 ar4 : ssa_sym.sym.Arena} {ps1 ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w1 w2 : U64}
    (h : ExcNext px s3 r ar3 ps1 w1 ar4 ps2 w2) (nov : ar3.overflow = false) :
    (∃ n, ps2 = { ps1 with next_dec := n }) ∧ ar4.overflow = false := by
  obtain ⟨handler, -, h⟩ := h
  exact ⟨exc_decide_shape h, (exc_decide_facts h).2.2 rfl nov⟩

/-- **What a `Next` row that consumed a pair did.** -/
def BarNext (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ ∃ key ps1 ar3 r w1 ps2 ar4,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧ s3.defs.val.length = r.val.length ∧
    ExcNext px s3 r ar3 ps1 w1 ar4 ps2 w' ∧
    BarBinds ps2 ps' (s3.defs.val.map (·.1)) r.val ar3 ar4 ar'

/-- What a branch-only `Prim` (`prim_bo_row`) that went on (`RowOut.Next`) did. -/
def BarPrimBo (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ ∃ key ps1 ar3 r w1 handler,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.exit_block s3.exit = ok handler ∧
    ((BeamcCore.CertCheck.certcheck_mach.path_check.is_prim_branch_only key.1 handler = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.prim_bo_row ar3 ps1 px s3.defs.deref r.deref handler false w1 =
        ok (.Next, ar', ps', w')) ∨
     (BeamcCore.CertCheck.certcheck_mach.path_check.is_bs_start_branch_only key.1 handler = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.bs_start_bo_row ar3 ps1 px s3.defs.deref r.deref handler false w1 =
        ok (.Next, ar', ps', w')))

theorem barNextOrBo_of {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {ins : ssa.SsaInstr}
    {s0 s3 : ssa_sym.ssa.InstrSym} {ar2 ar' : ssa_sym.sym.Arena} (es : ReadAs ins s0 s3)
    (h : BarNext f px ps w ins s3 ar2 ar' ps' w' ∨ BarPrimBo f px ps w ins s3 ar2 ar' ps' w') :
    BarNext f px ps w ins s0 ar2 ar' ps' w' ∨ BarPrimBo f px ps w ins s0 ar2 ar' ps' w' := by
  obtain ⟨k0, d0, f0, x0⟩ := s0
  obtain ⟨k3, d3, f3, x3⟩ := s3
  rcases h with ⟨hk, h⟩ | ⟨hk, h⟩
  · have hk' := es.effect hk
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact .inl ⟨hk', h⟩
  · have hk' := es.effect hk
    obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
    exact .inr ⟨hk', h⟩

theorem barNext_of {f : ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w w' : U64} {ins : ssa.SsaInstr}
    {s0 s3 : ssa_sym.ssa.InstrSym} {ar2 ar' : ssa_sym.sym.Arena} (es : ReadAs ins s0 s3)
    (h : BarNext f px ps w ins s3 ar2 ar' ps' w') : BarNext f px ps w ins s0 ar2 ar' ps' w' := by
  obtain ⟨k0, d0, f0, x0⟩ := s0
  obtain ⟨k3, d3, f3, x3⟩ := s3
  obtain ⟨hk, h⟩ := h
  have hk' := es.effect hk
  obtain ⟨rfl, rfl, rfl⟩ : d3 = d0 ∧ f3 = f0 ∧ x3 = x0 := ⟨es.1, es.2.1, es.2.2.1⟩
  exact ⟨hk', h⟩

/-- A binding loop binds in order. -/
theorem binds_of_loop {vs : List ssa.ValId} {rs : List U32}
    (body : BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize →
      Result (ControlFlow (BeamcCore.CertCheck.certcheck_mach.path_check.P × Usize)
        BeamcCore.CertCheck.certcheck_mach.path_check.P))
    (hb : ∀ st rr, body st = ok rr → match rr with
      | .cont st' => ∃ (h1 : st.2.val < vs.length) (h2 : st.2.val < rs.length),
          st'.2.val = st.2.val + 1 ∧
          envOf st'.1 = (envOf st.1).set (vs[st.2.val]).val (rs[st.2.val]).val ∧
          st'.1 = { st.1 with env := st'.1.env }
      | .done p => p = st.1 ∧ vs.length ≤ st.2.val)
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} (h : loop body (ps, 0#usize) = ok ps') :
    Binds ps ps' vs rs := by
  refine BeamcProofs.Opt.Escape.loop_success body
    (fun st => Binds ps st.1 (vs.take st.2.val) (rs.take st.2.val)) (fun p => Binds ps p vs rs)
    (fun st st' hI hs => ?_) (fun st p hI hs => ?_) _ _ ?_ h
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hb _ _ hs
    refine ⟨?_, ?_⟩
    · rw [h4, hI.1, h3, List.take_succ_eq_append_getElem h1, List.take_succ_eq_append_getElem h2,
        List.zip_append (by simp; omega), List.foldl_append]
      rfl
    · rw [h5, hI.2]
  · obtain ⟨rfl, h1⟩ := hb _ _ hs
    refine ⟨?_, hI.2⟩
    rw [hI.1, List.take_of_length_le h1]
    by_cases hr : rs.length ≤ st.2.val
    · rw [List.take_of_length_le hr]
    · congr 1
      rw [List.zip_eq_zip_take_min (l₁ := vs) (l₂ := rs),
        List.zip_eq_zip_take_min (l₁ := vs) (l₂ := rs.take st.2.val), List.length_take, List.take_take]
      have e1 : min vs.length rs.length = vs.length := by omega
      have e2 : min vs.length (min st.2.val rs.length) = vs.length := by omega
      have e3 : min vs.length st.2.val = vs.length := by omega
      rw [e1, e2, e3]
  · exact ⟨by simp, rfl⟩

theorem row_loop0_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) r.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop0.body at hs
  by_cases hlt : d1 < alloc.vec.Vec.len defs
  · replace hs := iteP_t hlt hs
    bindv hs as a with ha
    bindv hs as ⟨vi, c⟩ with hbb
    bindv hs as i2 with hi2
    bindv hs as ⟨z, back⟩ with hm
    bindv hs as d2 with hd2
    cases Result.ok_injective hs
    obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ha
    obtain ⟨hd, hvi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbb
    have hs2 := UScalar.add_equiv d1 1#usize
    rw [hd2] at hs2; simp at hs2
    refine ⟨by simpa using hd, hr, hs2.2.1, ?_, rfl⟩
    simp only [List.getElem_map]
    rw [← hvi]
    exact envOf_index_mut _ hi2 hm
  · replace hs := iteP_f hlt hs
    cases Result.ok_injective hs
    exact ⟨rfl, by simp only [List.length_map]; have h' : ¬ (d1.val < defs.val.length) := hlt; omega⟩

theorem row_loop1_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) r.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop1.body at hs
  by_cases hlt : d1 < alloc.vec.Vec.len defs
  · replace hs := iteP_t hlt hs
    bindv hs as a with ha
    bindv hs as ⟨vi, c⟩ with hbb
    bindv hs as i2 with hi2
    bindv hs as ⟨z, back⟩ with hm
    bindv hs as d2 with hd2
    cases Result.ok_injective hs
    obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ha
    obtain ⟨hd, hvi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbb
    have hs2 := UScalar.add_equiv d1 1#usize
    rw [hd2] at hs2; simp at hs2
    refine ⟨by simpa using hd, hr, hs2.2.1, ?_, rfl⟩
    simp only [List.getElem_map]
    rw [← hvi]
    exact envOf_index_mut _ hi2 hm
  · replace hs := iteP_f hlt hs
    cases Result.ok_injective hs
    exact ⟨rfl, by simp only [List.length_map]; have h' : ¬ (d1.val < defs.val.length) := hlt; omega⟩

/-- The row tail, when it consumes a pair. -/
theorem srcTail_barrier {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {ins : ssa.SsaInstr}
    {args : alloc.vec.Vec U32} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_pair ≠ ps.next_pair) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (BarNext f px ps w ins s3 ar2 ar' ps' w' ∨ BarPrimBo f px ps w ins s3 ar2 ar' ps' w') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  refine ⟨by rw [hb2, hb2f], s0, ar2, hq, hov, barNextOrBo_of es ?_⟩
  split at h
  · -- Pure
    exfalso
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as b3 with hb3
    cases b3
    · replace h := iteB_f rfl h
      bindv h as ⟨vi, i1⟩ with hx
      bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
      bindv h as i2 with hi2
      bindv h as ⟨z, back⟩ with hm
      obtain ⟨-, rfl, -⟩ := ok_next h
      exact pair rfl
    · replace h := iteB_t rfl h
      bindv h as b4 with hb4
      cases b4
      · replace h := iteB_f rfl h
        exact absurd h (fun e => by have e' := Result.ok_injective e; simp at e')
      · replace h := iteB_t rfl h
        bad_if (alloc.vec.Vec.len args != 2#usize) as hlen2 in h
        bindv h as i2 with hi2
        bad_ifp i2 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne2 in h
        bindv h as i3 with hi3
        bad_ifp i3 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne3 in h
        bindv h as ⟨i4, ar3⟩ with hin
        bindv h as ⟨vi, u0⟩ with hx
        bindv h as i5 with hi5
        bindv h as ⟨z, back⟩ with hm
        obtain ⟨-, rfl, -⟩ := ok_next h
        exact pair rfl
  · -- Fallible
    exfalso
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h
    bindv h as ⟨o, ps1⟩ with hnd
    rcases o with _ | d
    · exact absurd h bad_ne
    bindv h as ⟨just, ar3, w1⟩ with hj
    bad_if ar3.overflow as hov3 in h
    cases just
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as dv with hdv
    replace h := iteB_f (c := false) rfl h
    bindv h as ⟨vi, i1⟩ with hx
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨-, rfl, -⟩ := ok_next h
    obtain ⟨n, rfl⟩ := next_dec_shape hnd
    exact pair rfl
  · -- Raising
    rename_i hk
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bindv h as b4bo with hb4bo
    cases b4bo
    case true => exact .inr ⟨.inl hk, key, ps1, ar3, r, w1, handler, ho, hp, hov3, hh, Or.inl ⟨hb4bo, iteB_t rfl h⟩⟩
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true => exact .inr ⟨.inl hk, key, ps1, ar3, r, w1, handler, ho, hp, hov3, hh, Or.inr ⟨hb5bo, iteB_t rfl h⟩⟩
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    obtain rfl : ex = BeamcCore.CertCheck.opt_verify.VALID := by simpa using hvalid
    bindv h as ps2 with hl
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    have hlen : s3.defs.val.length = r.val.length := by
      simp only [bne_eq_false_iff_eq] at hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
    exact .inl ⟨.inl hk, key, ps1, _, r, _, _, _, ho, hp, hov3, hlen, ⟨_, hh, hex⟩,
      row_loop0_binds hl, rfl,
      fun j _ _ hd hr => results_are_dsts_at hb3 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd)
        (by rw [BeamcProofs.Ssa.deref_val]; exact hr)⟩
  · -- Effect
    rename_i hk
    bindv h as bt0 with hbt0
    cases bt0
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as handler with hh
    bindv h as bt with hbt
    bad_if bt as hbtf in h
    bindv h as o with ho
    rcases o with _ | key
    · exact absurd h bad_ne
    bindv h as ⟨paired, ar3, ps1, w1⟩ with hp
    bad_if ar3.overflow as hov3 in h
    rcases paired with _ | r
    · exact absurd h bad_ne
    bindv h as b4bo with hb4bo
    cases b4bo
    case true => exact .inr ⟨.inr hk, key, ps1, ar3, r, w1, handler, ho, hp, hov3, hh, Or.inl ⟨hb4bo, iteB_t rfl h⟩⟩
    replace h := iteB_f rfl h
    bindv h as b5bo with hb5bo
    cases b5bo
    case true => exact .inr ⟨.inr hk, key, ps1, ar3, r, w1, handler, ho, hp, hov3, hh, Or.inr ⟨hb5bo, iteB_t rfl h⟩⟩
    replace h := iteB_f rfl h
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as ⟨ex, ar4, ps1x, w2⟩ with hex
    by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
    · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
    replace h := iteP_f hraised h
    bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in h
    obtain rfl : ex = BeamcCore.CertCheck.opt_verify.VALID := by simpa using hvalid
    bindv h as ps2 with hl
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    have hlen : s3.defs.val.length = r.val.length := by
      simp only [bne_eq_false_iff_eq] at hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
    exact .inl ⟨.inr hk, key, ps1, _, r, _, _, _, ho, hp, hov3, hlen, ⟨_, hh, hex⟩,
      row_loop1_binds hl, rfl,
      fun j _ _ hd hr => results_are_dsts_at hb3 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd)
        (by rw [BeamcProofs.Ssa.deref_val]; exact hr)⟩
  · -- Marker
    exfalso
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact pair rfl
  · exact absurd h bad_ne

/-- **`src_row` when it consumes a barrier pair**, either through `srcTail_barrier` or through
`call_bif_apply_row` (a handler-free `CallBif` paired with a `B_CALL_APPLY` barrier). -/
theorem src_row_barrier_or_bifApply {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_pair ≠ ps.next_pair) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      ((BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
        BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
        (BarNext f px ps w ins s3 ar2 ar' ps' w' ∨ BarPrimBo f px ps w ins s3 ar2 ar' ps' w')) ∨
       (∃ dst m fn bargs exc b2, ins = .CallBif dst m fn bargs exc ∧
        ps.bars.val[ps.next_bar.val]? = some b2 ∧
        b2.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.exit_block exc = ok BeamcCore.CertCheck.ssa_sym.sym.NONE ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row ar1 f px ps dst m fn
          bargs.deref args.deref ins false w = ok (.Next, ar', ps', w'))) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row at h
  obtain ⟨blk, hb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨ins, hi, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨uses, hu, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  obtain ⟨⟨args, ar1⟩, hs, h4⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h3
  cases hov1 : ar1.overflow
  case true => exact absurd (iteB_t hov1 h4) bad_ne
  have h5 := iteB_f hov1 h4
  obtain ⟨b1, hb1, h6⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h5
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h6) bad_ne
  have h7 := iteB_f hb1f h6
  obtain ⟨lt1, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
  obtain ⟨lt2, hins⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
  refine ⟨_, ins, uses, args, ar1, List.getElem?_eq_getElem lt1,
    by rw [hins]; exact List.getElem?_eq_getElem lt2, hu, hs, hov1, by rw [hb1, hb1f], ?_⟩
  clear h h1 h2 h3 h4 h5 h6 hi hins hu hs hb1
  cases ins
  case CallBif x0 x1 x2 x3 x4 =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h7
    by_cases hlt : ps.next_bar < ps.bars.len
    · rw [if_pos hlt] at h7
      obtain ⟨b2, hb2, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
      by_cases hop : b2.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY
      · rw [if_pos hop] at h8
        obtain ⟨i1, hi1, h9⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h8
        by_cases he : i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE
        · rw [if_pos he] at h9
          subst he
          obtain ⟨ltb, hb2'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb2
          exact Or.inr ⟨x0, x1, x2, x3, x4, b2, rfl,
            by rw [hb2']; exact List.getElem?_eq_getElem ltb, hop, hi1, h9⟩
        · rw [if_neg he] at h9
          obtain ⟨hk, hhk, h10⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h9
          cases hkb : hk
          · exact absurd (iteB_f hkb h10) bad_ne
          · exact Or.inl (srcTail_barrier (iteB_t hkb h10) pair)
      · rw [if_neg hop] at h8
        obtain ⟨hk, hhk, h10⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h8
        cases hkb : hk
        · exact absurd (iteB_f hkb h10) bad_ne
        · exact Or.inl (srcTail_barrier (iteB_t hkb h10) pair)
    · rw [if_neg hlt] at h7
      obtain ⟨hk, hhk, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
      cases hkb : hk
      · exact absurd (iteB_f hkb h8) bad_ne
      · exact Or.inl (srcTail_barrier (iteB_t hkb h8) pair)
  all_goals exact Or.inl (srcTail_barrier h7 pair)

/-- **`src_row` when it consumes a barrier pair** (excluding a `B_CALL_APPLY` barrier paired with a handler-free
`CallBif`). -/
theorem src_row_barrier {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_pair ≠ ps.next_pair)
    (hno : ∀ b2, ps.bars.val[ps.next_bar.val]? = some b2 →
      b2.op ≠ BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (BarNext f px ps w ins s3 ar2 ar' ps' w' ∨ BarPrimBo f px ps w ins s3 ar2 ar' ps' w') := by
  obtain ⟨blk, ins, uses, args, ar1, hb, hi, hu, hs, hov, hnn, hbr⟩ := src_row_barrier_or_bifApply h pair
  rcases hbr with hmain | ⟨-, -, -, -, -, b2, -, hb2, hop, -⟩
  · exact ⟨blk, ins, uses, args, ar1, hb, hi, hu, hs, hov, hnn, hmain⟩
  · exact absurd hop (hno b2 hb2)

/-- **Facts of `call_bif_apply_row` returning `Next`**: it pairs `px.pairs[ps.next_pair]` with `ps.bars[ps.next_bar]`,
advances `next_bar` and `next_pair` by 1, checks `b.op = B_CALL_APPLY` and `b.imm = []`, and leaves `ps.bars` unchanged. -/
theorem call_bif_apply_row_next_meta {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : U32}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {args : Slice U32}
    {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins takes w = ok (.Next, ar', ps', w')) :
    ∃ ts ss b,
      px.pairs.val[ps.next_pair.val]? = some (ts, ss) ∧
      ps.bars.val[ps.next_bar.val]? = some b ∧
      ts = b.step ∧ ss = ps.step ∧
      b.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY ∧
      b.imm.val = [] ∧
      b.args.val.length = bargs.val.length + 2 ∧
      ps'.bars = ps.bars ∧
      ps'.next_bar.val = ps.next_bar.val + 1 ∧
      ps'.next_pair.val = ps.next_pair.val + 1 := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnb] at h
  obtain ⟨⟨ts, ss⟩, hpair, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, hbar, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨imm_empty, himm_e, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hts : (ts != b.step) = true
  · rw [if_pos hts] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hts] at h
  by_cases hss : (ss != ps.step) = true
  · rw [if_pos hss] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hss] at h
  by_cases hop : (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) = true
  · rw [if_pos hop] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hop] at h
  by_cases himm : imm_empty = true
  swap
  · rw [if_neg himm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos himm] at h
  obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlen : (b.args.len != i3) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hlen] at h
  obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m_want, ar1⟩, hm_imm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f_want, ar2⟩, hf_imm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  by_cases hov2 : ar2.overflow = true
  · rw [if_pos hov2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov2] at h
  obtain ⟨m_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨f_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hm : (m_got != m_want) = true
  · rw [if_pos hm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hm] at h
  by_cases hf : (f_got != f_want) = true
  · rw [if_pos hf] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hf] at h
  obtain ⟨⟨ar3, work1, ok1⟩, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  by_cases hok1 : ok1 = true
  swap
  · rw [if_neg hok1] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hok1] at h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨res, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨s, ar4⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar4.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else if (s.defs.len != res.len) = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else do
      let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
      if b2 = true then do
        let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
        let i11 ← lift (UScalar.cast .Usize dst)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
          { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
      else
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
  by_cases hov4 : ar4.overflow
  · rw [if_pos hov4] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov4] at h
  by_cases hdl : (s.defs.len != res.len) = true
  · rw [if_pos hdl] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hdl] at h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb2 : b2 = true
  swap
  · rw [if_neg hb2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hb2] at h
  obtain ⟨i10, hi10, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i11, hi11, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, hmut, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl, -⟩ := e
  obtain ⟨ltp, hp'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpair
  obtain ⟨ltb, hb'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar
  have h6v : i6.val = ps.next_bar.val + 1 := by
    have := UScalar.add_equiv ps.next_bar 1#usize; rw [hi6] at this; simp at this; simpa using this.2.1
  have h7v : i7.val = ps.next_pair.val + 1 := by
    have := UScalar.add_equiv ps.next_pair 1#usize; rw [hi7] at this; simp at this; simpa using this.2.1
  have hi3v : i3.val = bargs.val.length + 2 := by
    have := UScalar.add_equiv (Slice.len bargs) 2#usize; rw [hi3] at this; simp at this; simpa using this.2.1
  have hlen' : b.args.val.length = bargs.val.length + 2 := by
    have h0 : b.args.len = i3 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hlen; exact hlen
    have h1 : b.args.val.length = i3.val := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val h0
    omega
  refine ⟨ts, ss, b, by rw [hp']; exact List.getElem?_eq_getElem ltp,
    by rw [hb']; exact List.getElem?_eq_getElem ltb,
    by simp only [bne_iff_ne, ne_eq, not_not] at hts; exact hts,
    by simp only [bne_iff_ne, ne_eq, not_not] at hss; exact hss,
    by simp only [bne_iff_ne, ne_eq, not_not] at hop; exact hop,
    by rw [himm] at himm_e; simpa [alloc.vec.Vec.is_empty] using Result.ok_injective himm_e, hlen', rfl, h6v, h7v⟩

/-- **Full decomposition of `call_bif_apply_row` returning `Next`**: exposes the barrier, arenas,
`instr_sym` result, destination binding, and `res[0]` leaf check. -/
theorem call_bif_apply_row_next_full {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : U32}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {args : Slice U32}
    {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins takes w = ok (.Next, ar', ps', w')) :
    ∃ ts ss b res s ar3,
      px.pairs.val[ps.next_pair.val]? = some (ts, ss) ∧
      ps.bars.val[ps.next_bar.val]? = some b ∧
      ts = b.step ∧ ss = ps.step ∧
      b.op = BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY ∧
      b.imm.val = [] ∧
      b.args.val.length = bargs.val.length + 2 ∧
      res = b.results ∧
      res.val.length = s.defs.val.length ∧
      (∃ ar1 ar2 w1,
        BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize =
          ok (ar3, w1, true) ∧
        ar2.overflow = false ∧
        (∃ i4 m_want i5 f_want,
          BeamcCore.CertCheck.ssa_sym.sym.Arena.imm ar i4 = ok (m_want, ar1) ∧
          BeamcCore.CertCheck.ssa_sym.sym.Arena.imm ar1 i5 = ok (f_want, ar2))) ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args = ok (s, ar') ∧
      ar'.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar' s.defs.deref res.deref takes = ok true ∧
      ps'.bars = ps.bars ∧
      ps'.decided = ps.decided ∧
      ps'.next_bar.val = ps.next_bar.val + 1 ∧
      ps'.next_pair.val = ps.next_pair.val + 1 ∧
      (∀ r0, res.val[0]? = some r0 → envOf ps' = (envOf ps).set dst.val r0.val) ∧
      ps' = { ps with env := ps'.env, next_bar := ps'.next_bar, next_pair := ps'.next_pair } := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnb] at h
  obtain ⟨⟨ts, ss⟩, hpair, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, hbar, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨imm_empty, himm_e, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hts : (ts != b.step) = true
  · rw [if_pos hts] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hts] at h
  by_cases hss : (ss != ps.step) = true
  · rw [if_pos hss] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hss] at h
  by_cases hop : (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) = true
  · rw [if_pos hop] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hop] at h
  by_cases himm : imm_empty = true
  swap
  · rw [if_neg himm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos himm] at h
  obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlen : (b.args.len != i3) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hlen] at h
  obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m_want, ar1⟩, hm_imm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f_want, ar2⟩, hf_imm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  by_cases hov2 : ar2.overflow = true
  · rw [if_pos hov2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov2] at h
  obtain ⟨m_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨f_got, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hm : (m_got != m_want) = true
  · rw [if_pos hm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hm] at h
  by_cases hf : (f_got != f_want) = true
  · rw [if_pos hf] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hf] at h
  obtain ⟨⟨ar3, work1, ok1⟩, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  by_cases hok1 : ok1 = true
  swap
  · rw [if_neg hok1] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hok1] at h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨res, hres, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, hi6, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i7, hi7, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨s, ar4⟩, hsym, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar4.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else if (s.defs.len != res.len) = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else do
      let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
      if b2 = true then do
        let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
        let i11 ← lift (UScalar.cast .Usize dst)
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
          { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
      else
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
  by_cases hov4 : ar4.overflow
  · rw [if_pos hov4] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov4] at h
  by_cases hdl : (s.defs.len != res.len) = true
  · rw [if_pos hdl] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hdl] at h
  obtain ⟨b2, hb2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hb2t : b2 = true
  swap
  · rw [if_neg hb2t] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hb2t] at h
  subst hb2t
  obtain ⟨i10, hi10, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i11, hi11, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨_, back⟩, hmut, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl, -⟩ := e
  obtain ⟨ltp, hp'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hpair
  obtain ⟨ltb, hb'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar
  obtain ⟨ltb1, hb1'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb1
  have hbeq : b1 = b := hb1'.trans hb'.symm
  subst b1
  have hres_eq : res = b.results := by
    have hcl : alloc.vec.CloneVec.clone core.clone.CloneU32 b.results = ok b.results := by
      obtain ⟨s, copied, same⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.clone_spec (s := b.results.slice) (clone := core.clone.CloneU32.clone) (fun x _ => rfl))
      subst s
      unfold alloc.vec.CloneVec.clone
      change Std.bind (Slice.clone core.clone.CloneU32.clone b.results.slice) _ = _
      rw [copied, Std.bind_ok]
    rw [← hb'] at hres
    rw [hcl] at hres
    exact (Result.ok_injective hres).symm
  have h6v : i6.val = ps.next_bar.val + 1 := by
    have := UScalar.add_equiv ps.next_bar 1#usize; rw [hi6] at this; simp at this; simpa using this.2.1
  have h7v : i7.val = ps.next_pair.val + 1 := by
    have := UScalar.add_equiv ps.next_pair 1#usize; rw [hi7] at this; simp at this; simpa using this.2.1
  have hi3v : i3.val = bargs.val.length + 2 := by
    have := UScalar.add_equiv (Slice.len bargs) 2#usize; rw [hi3] at this; simp at this; simpa using this.2.1
  have hlen' : b.args.val.length = bargs.val.length + 2 := by
    have h0 : b.args.len = i3 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hlen; exact hlen
    have h1 : b.args.val.length = i3.val := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val h0
    omega
  have hres_len : res.val.length = s.defs.val.length := by
    have h0 : s.defs.len = res.len := by
      simp only [bne_iff_ne, ne_eq, not_not] at hdl; exact hdl
    have h1 : s.defs.val.length = res.val.length := by simpa [alloc.vec.Vec.len] using congrArg UScalar.val h0
    omega
  refine ⟨ts, ss, b, res, s, ar3, by rw [hp']; exact List.getElem?_eq_getElem ltp,
    by rw [hb']; exact List.getElem?_eq_getElem ltb,
    by simp only [bne_iff_ne, ne_eq, not_not] at hts; exact hts,
    by simp only [bne_iff_ne, ne_eq, not_not] at hss; exact hss,
    by simp only [bne_iff_ne, ne_eq, not_not] at hop; exact hop,
    by rw [himm] at himm_e; simpa [alloc.vec.Vec.is_empty] using Result.ok_injective himm_e, hlen', hres_eq, hres_len,
    ⟨ar1, ar2, work1, by simpa [hok1] using hloop, by simpa using hov2,
      ⟨_, _, _, _, hm_imm, hf_imm⟩⟩,
    hsym, by simpa using hov4, hb2, rfl, rfl, h6v, h7v, ?_, rfl⟩
  intro r0 hr0
  obtain ⟨lt0, hi10'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi10
  have heq0 : r0 = i10 := by
    have e0 : res.val[0]? = some res.val[(0#usize).val] := List.getElem?_eq_getElem lt0
    rw [hr0] at e0
    exact (Option.some.inj e0).trans hi10'.symm
  subst heq0
  exact envOf_index_mut _ hi11 hmut

/-- The atom encodings checked for `b.args[0]` and `b.args[1]` by `call_bif_apply_row`. -/
theorem call_bif_apply_row_atoms {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {dst : BeamcCore.Opt.ssa.ValId} {mod_atom fun_atom : U32}
    {bargs : Slice BeamcCore.Opt.ssa.ValId} {args : Slice U32}
    {ins : ssa.SsaInstr} {takes : Bool} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row
      ar f px ps dst mod_atom fun_atom bargs args ins takes w = ok (.Next, ar', ps', w')) :
    ∃ b i4 m_want ar1 i5 f_want ar2,
      ps.bars.val[ps.next_bar.val]? = some b ∧
      BeamcCore.CertCheck.abi.encode_atom mod_atom = ok i4 ∧
      BeamcCore.CertCheck.ssa_sym.sym.Arena.imm ar i4 = ok (m_want, ar1) ∧
      BeamcCore.CertCheck.abi.encode_atom fun_atom = ok i5 ∧
      BeamcCore.CertCheck.ssa_sym.sym.Arena.imm ar1 i5 = ok (f_want, ar2) ∧
      b.args.val[0]? = some m_want ∧
      b.args.val[1]? = some f_want ∧
      ar2.overflow = false ∧
      ∃ ar3 work1 s,
        BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize =
          ok (ar3, work1, true) ∧
        BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args = ok (s, ar') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row at h
  by_cases hnp : ps.next_pair ≥ px.pairs.len
  · rw [if_pos hnp] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnp] at h
  by_cases hnb : ps.next_bar ≥ ps.bars.len
  · rw [if_pos hnb] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hnb] at h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b, hbar, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨imm_empty, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hts : (ts != b.step) = true
  · rw [if_pos hts] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hts] at h
  by_cases hss : (ss != ps.step) = true
  · rw [if_pos hss] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hss] at h
  by_cases hop : (b.op != BeamcCore.CertCheck.certcheck_mach.path_check.B_CALL_APPLY) = true
  · rw [if_pos hop] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hop] at h
  by_cases himm : imm_empty = true
  swap
  · rw [if_neg himm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos himm] at h
  obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlen : (b.args.len != i3) = true
  · rw [if_pos hlen] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hlen] at h
  obtain ⟨i4, hi4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨m_want, ar1⟩, hm_imm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i5, hi5, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨f_want, ar2⟩, hf_imm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ar2.overflow = true then
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE, ar2, ps, w)
    else do
      let m_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 0#usize
      let f_got ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) b.args 1#usize
      if (m_got != m_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else if (f_got != f_want) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC, ar2, ps, w)
      else do
        let (ar3, work1, ok1) ← BeamcCore.CertCheck.certcheck_mach.path_check.call_bif_apply_row_loop
          ar2 f ps.env ps.readable ps.lits ps.lit_at ps.lits_ep ps.bars ps.next_bar ps.next_pair
          ps.next_dec ps.step ps.epoch ps.bifs ps.mem ps.heap ps.heap0 ps.room ps.bar_res ps.decided
          ps.term_res ps.gc_epochs ps.stack_lo ps.stack_hi ps.alive ps.moved ps.past ps.seed ps.lit_tuples ps.src_projs ps.src_proj_words bargs w b.epoch true 0#usize
        if ok1 = true then do
          let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
          let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
          let i6 ← ps.next_bar + 1#usize
          let i7 ← ps.next_pair + 1#usize
          let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
          if ar4.overflow = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else if (s.defs.len != res.len) = true then
            ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
              ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
          else do
            let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
            if b2 = true then do
              let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
              let i11 ← lift (UScalar.cast .Usize dst)
              let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
                { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
            else
              ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
                ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar3, ps, work1)) = _ := h
  by_cases hov2 : ar2.overflow = true
  · rw [if_pos hov2] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hov2] at h
  obtain ⟨m_got, hm_got, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨f_got, hf_got, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hm : (m_got != m_want) = true
  · rw [if_pos hm] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hm] at h
  by_cases hf : (f_got != f_want) = true
  · rw [if_pos hf] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_neg hf] at h
  obtain ⟨⟨ar3, work1, ok1⟩, hloop, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have h : (if ok1 = true then do
      let b1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamcCore.CertCheck.certcheck_mach.path_check.Bar) ps.bars ps.next_bar
      let res ← alloc.vec.CloneVec.clone core.clone.CloneU32 b1.results
      let i6 ← ps.next_bar + 1#usize
      let i7 ← ps.next_pair + 1#usize
      let (s, ar4) ← BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar3 f ins args
      if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
    else
      ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
        ar3, ps, work1)) = _ := h
  by_cases hok1 : ok1 = true
  swap
  · rw [if_neg hok1] at h
    exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
  rw [if_pos hok1] at h
  obtain ⟨b1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨res, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i7, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨s, ar4⟩, hsym, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have har_eq : ar4 = ar' := by
    have h : (if ar4.overflow = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.opt_verify.REJECT_SIZE,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else if (s.defs.len != res.len) = true then
        ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
          ar4, { ps with next_bar := i6, next_pair := i7 }, work1)
      else do
        let b2 ← BeamcCore.CertCheck.certcheck_mach.path_check.results_named ar4 s.defs.deref res.deref takes
        if b2 = true then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) res 0#usize
          let i11 ← lift (UScalar.cast .Usize dst)
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) ps.env i11
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Next, ar4,
            { ps with env := back i10, next_bar := i6, next_pair := i7 }, work1)
        else
          ok (BeamcCore.CertCheck.certcheck_mach.path_check.RowOut.Bad BeamcCore.CertCheck.certcheck.CC_SYNC,
            ar4, { ps with next_bar := i6, next_pair := i7 }, work1)) = _ := h
    by_cases hov4 : ar4.overflow
    · rw [if_pos hov4] at h
      exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hov4] at h
    by_cases hdl : (s.defs.len != res.len) = true
    · rw [if_pos hdl] at h
      exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_neg hdl] at h
    obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases hb2t : b2 = true
    swap
    · rw [if_neg hb2t] at h
      exact absurd (Result.ok_injective h) (by simp only [Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true])
    rw [if_pos hb2t] at h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, _⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    exact (Prod.mk.inj (Prod.mk.inj (Result.ok_injective h)).2).1
  subst har_eq
  obtain ⟨ltb, hb'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar
  obtain ⟨lt0, hm'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hm_got
  obtain ⟨lt1, hf'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hf_got
  simp only [bne_iff_ne, ne_eq, not_not] at hm hf
  exact ⟨b, i4, m_want, ar1, i5, f_want, ar2,
    by rw [hb']; exact List.getElem?_eq_getElem ltb, hi4, hm_imm, hi5, hf_imm,
    by rw [← hm, hm']; exact List.getElem?_eq_getElem lt0,
    by rw [← hf, hf']; exact List.getElem?_eq_getElem lt1,
    by simpa using hov2,
    ar3, work1, s, by simpa [hok1] using hloop, hsym⟩

end BeamcProofs.SsaSym.Ext
