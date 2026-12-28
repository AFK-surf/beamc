import BeamcProofs.CertCheck.ArenaFacts
import BeamcProofs.SsaSym.SrcRowPair

/-!
# A src row that pairs a barrier, decomposed (EVENT-STEP's src side; LV)

`src_row_next` (rule 8) decomposes the rows that consume no barrier pair. `src_row_barrier` is its
counterpart for a row that does (rule 6's step): a `Raising` or `Effect` instruction whose
`barrier_key` the walk paired with the next target barrier (`pair_barrier`), its definitions bound to
the barrier's results (`Binds`), or, for a `Send`, to the message's own node.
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
(SRC-ROW-AT-DST; `arp`: the arena at the pair, before the exception check); a `Send`'s to its message, whose type is the definition's (SEND-TYPE). -/
inductive BarBinds (f : ssa.SsaFunction) (ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (ins : ssa.SsaInstr) (defs : List ssa.ValId) (r : List U32) (arp ar3 ar' : ssa_sym.sym.Arena) : Prop
  | results : (∀ a b c d, ins ≠ .Send a b c d) → Binds ps1 ps' defs r → ar' = ar3 →
      (∀ (j : Nat) d x, defs[j]? = some d → r[j]? = some x → arp.nodes.val[x.val]? = some (.Val d)) → BarBinds f ps1 ps' ins defs r arp ar3 ar'
  | send {dst dest msg reds v} : ins = .Send dst dest msg reds →
      BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar3 f ps1 msg = ok (v, ar') →
      ar'.overflow = false → v ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
      envOf ps' = (envOf ps1).set dst.val v.val → ps' = { ps1 with env := ps'.env } →
      (valType f msg).map valTypeCode = (valType f dst).map valTypeCode →
      BarBinds f ps1 ps' ins defs r arp ar3 ar'

/-- The two values have one type, when the checker says so (SEND-TYPE). -/
theorem same_val_type_true {f : ssa.SsaFunction} {a b : ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.same_val_type f a b = ok true) :
    (valType f b).map valTypeCode = (valType f a).map valTypeCode := by
  have get : ∀ {x : ssa.ValId} {i : Usize} {t : ssa.ValType}, lift (UScalar.cast .Usize (show U32 from x)) = ok i →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.ValType) f.val_types i = ok t →
      valType f x = some t := by
    intro x i t hi ht
    obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ht
    unfold valType
    rw [← cast_usize_val hi]
    exact List.getElem?_eq_getElem inside
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.same_val_type at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨j, hj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases h1 : i < alloc.vec.Vec.len f.val_types
  swap
  · exact absurd (Result.ok_injective (iteP_f h1 h)) (by simp)
  replace h := iteP_t h1 h
  by_cases h2 : j < alloc.vec.Vec.len f.val_types
  swap
  · exact absurd (Result.ok_injective (iteP_f h2 h)) (by simp)
  replace h := iteP_t h2 h
  obtain ⟨t, ht, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨t1, ht1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rw [vteq] at h
  have e := of_decide_eq_true (Result.ok_injective h)
  rw [get hi ht, get hj ht1, Option.map_some, Option.map_some, e]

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

/-- **What the exception check did on a row that goes on** (U1): nothing (a `Send`), or `exc_decide` answered `VALID`
for the row's edge: no edge and nothing read, or the path's decision that the call did not raise. -/
def ExcNext (px : BeamcCore.Opt.certfmt.PathExt) (ins : ssa.SsaInstr) (s3 : ssa_sym.ssa.InstrSym)
    (r : alloc.vec.Vec U32) (ar3 : ssa_sym.sym.Arena) (ps1 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w1 : U64)
    (ar4 : ssa_sym.sym.Arena) (ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w2 : U64) : Prop :=
  ((∃ a b c d, ins = .Send a b c d) ∧ ar4 = ar3 ∧ ps2 = ps1 ∧ w2 = w1) ∨ ∃ handler,
    BeamcCore.CertCheck.certcheck_mach.path_check.exit_block s3.exit = ok handler ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref handler false w1 =
      ok (BeamcCore.CertCheck.opt_verify.VALID, ar4, ps2, w2)

/-- The check moves only the decision cursor, and its arena did not overflow. -/
theorem ExcNext.shape {px : BeamcCore.Opt.certfmt.PathExt} {ins : ssa.SsaInstr} {s3 : ssa_sym.ssa.InstrSym}
    {r : alloc.vec.Vec U32}
    {ar3 ar4 : ssa_sym.sym.Arena} {ps1 ps2 : BeamcCore.CertCheck.certcheck_mach.path_check.P} {w1 w2 : U64}
    (h : ExcNext px ins s3 r ar3 ps1 w1 ar4 ps2 w2) (nov : ar3.overflow = false) :
    (∃ n, ps2 = { ps1 with next_dec := n }) ∧ ar4.overflow = false := by
  rcases h with ⟨-, rfl, rfl, -⟩ | ⟨handler, -, h⟩
  · exact ⟨⟨ps2.next_dec, rfl⟩, nov⟩
  · exact ⟨exc_decide_shape h, (exc_decide_facts h).2.2 rfl nov⟩

/-- **What a `Next` row that consumed a pair did.** -/
def BarNext (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ ∃ key ps1 ar3 r w1 ps2 ar4,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧ s3.defs.val.length = r.val.length ∧
    ExcNext px ins s3 r ar3 ps1 w1 ar4 ps2 w' ∧
    BarBinds f ps2 ps' ins (s3.defs.val.map (·.1)) r.val ar3 ar4 ar'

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
    {args : alloc.vec.Vec U32} {w w' : U64} (ns : ∀ a b c d, ins ≠ .Send a b c d)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_pair ≠ ps.next_pair) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      BarNext f px ps w ins s3 ar2 ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTail at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  refine ⟨by rw [hb2, hb2f], s0, ar2, hq, hov, barNext_of es ?_⟩
  split at h
  · -- Pure
    exfalso
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as ⟨vi, i1⟩ with hx
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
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
    exact ⟨.inl hk, key, ps1, _, r, _, _, _, ho, hp, hov3, hlen, .inr ⟨_, hh, hex⟩,
      .results ns (row_loop0_binds hl) rfl
      fun j _ _ hd hr => results_are_dsts_at hb3 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd)
        (by rw [BeamcProofs.Ssa.deref_val]; exact hr)⟩
  · -- Effect
    rename_i hk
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
    exact ⟨.inr hk, key, ps1, _, r, _, _, _, ho, hp, hov3, hlen, .inr ⟨_, hh, hex⟩,
      .results ns (row_loop1_binds hl) rfl
      fun j _ _ hd hr => results_are_dsts_at hb3 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd)
        (by rw [BeamcProofs.Ssa.deref_val]; exact hr)⟩
  · -- Marker
    exfalso
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact pair rfl
  · exact absurd h bad_ne

/-- The `Send` row tail, when it consumes a pair. -/
theorem srcTailSend_barrier {ar1 ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {args : alloc.vec.Vec U32} {w w' : U64} {dst dest msg : ssa.ValId} {reds : Bool} {ins : ssa.SsaInstr}
    (hins : ins = .Send dst dest msg reds)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend ar1 f px ps ins dst msg args false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_pair ≠ ps.next_pair) :
    BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      BarNext f px ps w ins s3 ar2 ar' ps' w' := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.srcTailSend at h
  bindv h as b2 with hb2
  bad_if b2 as hb2f in h
  bindv h as ⟨s0, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  kindv h as s0, s3 with es
  refine ⟨by rw [hb2, hb2f], s0, ar2, hq, hov, barNext_of es ?_⟩
  split at h
  · -- Pure
    exfalso
    replace h := iteB_f (c := false) rfl h
    bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h
    bindv h as ⟨vi, i1⟩ with hx
    bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h
    bindv h as i2 with hi2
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    have hlen : s3.defs.val.length = r.val.length := by
      simp only [bne_eq_false_iff_eq] at hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
    exact ⟨.inl hk, key, ps1, _, r, _, _, _, ho, hp, hov3, hlen, .inl ⟨⟨_, _, _, _, hins⟩, rfl, rfl, rfl⟩,
      .send hins hv hov4 hvn (envOf_index_mut _ hi2 hm) rfl (same_val_type_true hb3)⟩
  · -- Effect
    rename_i hk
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
    bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in h
    bindv h as ⟨v, ar4⟩ with hv
    bad_if ar4.overflow as hov4 in h
    bad_ifp v = BeamcCore.CertCheck.ssa_sym.sym.NONE as hvn in h
    bindv h as b3 with hb3
    cases b3
    · exact absurd (iteB_f rfl h) bad_ne
    replace h := iteB_t rfl h
    bindv h as i2 with hi2
    bindv h as ⟨z, back⟩ with hm
    obtain ⟨rfl, rfl, rfl⟩ := ok_next h
    have hlen : s3.defs.val.length = r.val.length := by
      simp only [bne_eq_false_iff_eq] at hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
    exact ⟨.inr hk, key, ps1, _, r, _, _, _, ho, hp, hov3, hlen, .inl ⟨⟨_, _, _, _, hins⟩, rfl, rfl, rfl⟩,
      .send hins hv hov4 hvn (envOf_index_mut _ hi2 hm) rfl (same_val_type_true hb3)⟩
  · -- Marker
    exfalso
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact pair rfl
  · exact absurd h bad_ne

private theorem row_loop61_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) r.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop61.body at hs
  by_cases hlt : d1 < alloc.vec.Vec.len defs
  · replace hs := iteP_t hlt hs
    bindv hs as a with ha
    bindv hs as ⟨vi, c⟩ with hbb
    bindv hs as i2 with hi2
    bindv hs as ⟨z, back⟩ with hm
    dsimp only at hs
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

private theorem row_loop63_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) r.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop63.body at hs
  by_cases hlt : d1 < alloc.vec.Vec.len defs
  · replace hs := iteP_t hlt hs
    bindv hs as a with ha
    bindv hs as ⟨vi, c⟩ with hbb
    bindv hs as i2 with hi2
    bindv hs as ⟨z, back⟩ with hm
    dsimp only at hs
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

private theorem src_row_loop60_bar {v : alloc.vec.Vec (ssa.ValId × U32)} {res : alloc.vec.Vec U32}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60 ps v res d = ok ps') :
    ps'.next_bar = ps.next_bar :=
  loop_keeps_field _ (fun p => p.next_bar) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60.body v res p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len v
    · replace hs := iteP_t hlt hs
      bindv hs as i1 with hi1
      bindv hs as i2 with hi2
      bindv hs as ⟨vi, x⟩ with hvi
      bindv hs as i3 with hi3
      bindv hs as ⟨z, back⟩ with hm
      dsimp only at hs
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

private theorem src_row_loop62_bar {v : alloc.vec.Vec (ssa.ValId × U32)} {res : alloc.vec.Vec U32}
    {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {d : Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62 ps v res d = ok ps') :
    ps'.next_bar = ps.next_bar :=
  loop_keeps_field _ (fun p => p.next_bar) (fun st rr hs => by
    rcases st with ⟨p1, d1⟩
    change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62.body v res p1 d1 = ok rr at hs
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62.body at hs
    by_cases hlt : d1 < alloc.vec.Vec.len v
    · replace hs := iteP_t hlt hs
      bindv hs as i1 with hi1
      bindv hs as i2 with hi2
      bindv hs as ⟨vi, x⟩ with hvi
      bindv hs as i3 with hi3
      bindv hs as ⟨z, back⟩ with hm
      dsimp only at hs
      cases Result.ok_injective hs
      rfl
    · replace hs := iteP_f hlt hs
      cases Result.ok_injective hs
      rfl) _ _ h

private theorem row_loop60_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) (r.val.drop 1) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop60.body at hs
  by_cases hlt : d1 < alloc.vec.Vec.len defs
  · replace hs := iteP_t hlt hs
    bindv hs as i1 with hi1
    bindv hs as a with ha
    bindv hs as ⟨vi, c⟩ with hbb
    bindv hs as i2 with hi2
    bindv hs as ⟨z, back⟩ with hm
    dsimp only at hs
    cases Result.ok_injective hs
    have hs1 := UScalar.add_equiv d1 1#usize
    rw [hi1] at hs1; simp at hs1
    obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ha
    obtain ⟨hd, hvi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbb
    refine ⟨by simpa using hd, by rw [List.length_drop]; dsimp only at *; omega, hs1.2.1, ?_, rfl⟩
    simp only [List.getElem_map, List.getElem_drop]
    rw [← hvi, show r.val[1 + d1.val]'(by rw [show 1 + d1.val = i1.val by omega]; exact hr) = r.val[i1.val]'hr by
      congr 1; omega]
    exact envOf_index_mut _ hi2 hm
  · replace hs := iteP_f hlt hs
    cases Result.ok_injective hs
    exact ⟨rfl, by simp only [List.length_map]; have h' : ¬ (d1.val < defs.val.length) := hlt; omega⟩

private theorem row_loop62_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) (r.val.drop 1) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop62.body at hs
  by_cases hlt : d1 < alloc.vec.Vec.len defs
  · replace hs := iteP_t hlt hs
    bindv hs as i1 with hi1
    bindv hs as a with ha
    bindv hs as ⟨vi, c⟩ with hbb
    bindv hs as i2 with hi2
    bindv hs as ⟨z, back⟩ with hm
    dsimp only at hs
    cases Result.ok_injective hs
    have hs1 := UScalar.add_equiv d1 1#usize
    rw [hi1] at hs1; simp at hs1
    obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ha
    obtain ⟨hd, hvi⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbb
    refine ⟨by simpa using hd, by rw [List.length_drop]; dsimp only at *; omega, hs1.2.1, ?_, rfl⟩
    simp only [List.getElem_map, List.getElem_drop]
    rw [← hvi, show r.val[1 + d1.val]'(by rw [show 1 + d1.val = i1.val by omega]; exact hr) = r.val[i1.val]'hr by
      congr 1; omega]
    exact envOf_index_mut _ hi2 hm
  · replace hs := iteP_f hlt hs
    cases Result.ok_injective hs
    exact ⟨rfl, by simp only [List.length_map]; have h' : ¬ (d1.val < defs.val.length) := hlt; omega⟩

/-- **What a `Next` row for `MapGetElements` (with a failure edge) that consumed a pair did.** -/
def PrimBarNext (f : ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (ps : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w : U64) (ins : ssa.SsaInstr)
    (s3 : ssa_sym.ssa.InstrSym) (ar2 ar' : ssa_sym.sym.Arena)
    (ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P) (w' : U64) : Prop :=
  (∃ ds pa e, ins = .Prim ds .MapGetElements pa (some e)) ∧
  (s3.kind = .Raising ∨ s3.kind = .Effect) ∧ ∃ key ps1 ar3 r w1 ps2 ar4 flag,
    BeamcCore.CertCheck.certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) ∧
    ar3.overflow = false ∧ r.val.length = s3.defs.val.length + 1 ∧
    r.val[0]? = some flag ∧
    BeamcCore.CertCheck.certcheck_mach.path_check.prim_branch_decide ar3 ps1 px flag false w1 =
      ok (BeamcCore.CertCheck.opt_verify.VALID, ar4, ps2, w') ∧
    (∃ nd, ps2 = { ps1 with next_dec := nd }) ∧
    Binds ps2 ps' (s3.defs.val.map (·.1)) (r.val.drop 1) ∧
    (∀ (j : Nat) d x, (s3.defs.val.map (·.1))[j]? = some d → r.val[j + 1]? = some x →
      ar3.nodes.val[x.val]? = some (.Val d)) ∧
    ps'.next_pair.val = ps1.next_pair.val ∧ ps'.next_bar.val = ps1.next_bar.val ∧ ar' = ar4

/-- **`src_row` when it consumes a barrier pair**, decomposed. -/
theorem src_row_barrier {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P} {b k : Usize} {w w' : U64}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_pair ≠ ps.next_pair) :
    ∃ blk ins uses args ar1,
      f.blocks.val[b.val]? = some blk ∧ blk.instrs.val[k.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.syms ar f ps uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.has_none args.deref = ok false ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧ ∃ s3 ar2,
      BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (BarNext f px ps w ins s3 ar2 ar' ps' w' ∨ PrimBarNext f px ps w ins s3 ar2 ar' ps' w') := by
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
    obtain ⟨hk, hhk, h8⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h7
    cases hkb : hk
    · exact absurd (iteB_f hkb h8) bad_ne
    · obtain ⟨hbu, s3, ar2, hq, hov, hb⟩ := srcTail_barrier (by intros; simp) (iteB_t hkb h8) pair
      exact ⟨hbu, s3, ar2, hq, hov, .inl hb⟩
  case Send =>
    obtain ⟨hbu, s3, ar2, hq, hov, hb⟩ := srcTailSend_barrier rfl h7 pair
    exact ⟨hbu, s3, ar2, hq, hov, .inl hb⟩
  case Prim x0 x1 x2 x3 =>
    bindv h7 as b2 with hb2
    bad_if b2 as hb2f in h7
    bindv h7 as ⟨s0, ar2⟩ with hq
    bad_if ar2.overflow as hov in h7
    kindv h7 as s0, s3 with es
    refine ⟨by rw [hb2, hb2f], s0, ar2, hq, hov, ?_⟩
    split at h7
    · exfalso
      replace h7 := iteB_f (c := false) rfl h7
      bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h7
      bindv h7 as ⟨vi, i1⟩ with hx
      bad_ifp i1 = BeamcCore.CertCheck.ssa_sym.sym.NONE as hne in h7
      bindv h7 as i2 with hi2
      bindv h7 as ⟨z, back⟩ with hm
      obtain ⟨-, rfl, -⟩ := ok_next h7
      exact pair rfl
    · exfalso
      bad_if (alloc.vec.Vec.len s3.defs != 1#usize) as hlen in h7
      bad_ifp s3.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE as hfn in h7
      bindv h7 as ⟨o, ps1⟩ with hnd
      rcases o with _ | d
      · exact absurd h7 bad_ne
      bindv h7 as ⟨just, ar3, w1⟩ with hj
      bad_if ar3.overflow as hov3 in h7
      cases just
      · exact absurd (iteB_f rfl h7) bad_ne
      replace h7 := iteB_t rfl h7
      bindv h7 as dv with hdv
      replace h7 := iteB_f (c := false) rfl h7
      bindv h7 as ⟨vi, i1⟩ with hx
      bindv h7 as i2 with hi2
      bindv h7 as ⟨z, back⟩ with hm
      obtain ⟨-, rfl, -⟩ := ok_next h7
      obtain ⟨n, rfl⟩ := next_dec_shape hnd
      exact pair rfl
    · rename_i hk
      bindv h7 as handler with hh
      bindv h7 as bt with hbt
      bad_if bt as hbtf in h7
      bindv h7 as o with ho
      rcases o with _ | key
      · exact absurd h7 bad_ne
      bindv h7 as ⟨paired, ar3, ps1, w1⟩ with hp
      bad_if ar3.overflow as hov3 in h7
      rcases paired with _ | r
      · exact absurd h7 bad_ne
      change Std.bind _ _ = _ at h7
      rw [BeamcProofs.Ssa.bind_eq_ok] at h7
      obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h7
      clear h7
      have hps2 : ps2 = ps1 ∧ work2 = w1 := by
        split at hb4 <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at hb4; exact ⟨hb4.1.symm, hb4.2.1.symm⟩)
        split at hb4 <;> (simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hb4; exact ⟨hb4.1.symm, hb4.2.1.symm⟩)
      obtain ⟨rfl, rfl⟩ := hps2
      cases b4
      · left
        bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
        bindv hb as b3 with hb3
        cases b3
        · exact absurd (iteB_f rfl hb) bad_ne
        replace hb := iteB_t rfl hb
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        obtain rfl : ex = BeamcCore.CertCheck.opt_verify.VALID := by simpa [bne] using hvalid
        bindv hb as ps2' with hl
        obtain ⟨rfl, rfl, rfl⟩ := ok_next hb
        have hlen : s3.defs.val.length = r.val.length := by
          simp only [bne_eq_false_iff_eq] at hlr
          simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
        have hdefs : s3.defs = s0.defs := es.1
        refine ⟨es.effect (.inl hk), key, ps2, ar3, r, work2, ps1x, ar4, ho, hp, hov3, by rw [← hdefs]; exact hlen,
          .inr ⟨handler, by rw [← es.2.2.1]; exact hh, hex⟩, ?_⟩
        rw [← hdefs]
        exact .results (by intros; simp) (row_loop61_binds hl) rfl
          (fun j _ _ hd hr => results_are_dsts_at hb3 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd)
            (by rw [BeamcProofs.Ssa.deref_val]; exact hr))
      · right
        have hMg : x1 = .MapGetElements ∧ ∃ e, x3 = some e := by
          split at hb4 <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at hb4; cases hb4.2.2)
          split at hb4
          · simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hb4; cases hb4.2.2
          · exact ⟨rfl, _, rfl⟩
        obtain ⟨rfl, e, rfl⟩ := hMg
        bindv hb as i2 with hi2
        bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
        bindv hb as s5 with hs5
        bindv hb as b5 with hb5
        cases b5
        · exact absurd (iteB_f rfl hb) bad_ne
        replace hb := iteB_t rfl hb
        bindv hb as i3 with hi3
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · replace hb := iteP_t hraised hb
          bindv hb as ps3c with hcl
          exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        obtain rfl : ex = BeamcCore.CertCheck.opt_verify.VALID := by simpa [bne] using hvalid
        bindv hb as ps2' with hl
        obtain ⟨rfl, rfl, rfl⟩ := ok_next hb
        have h0 : r.val[0]? = some i3 := by
          obtain ⟨lt0, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
          rw [List.getElem?_eq_getElem (by simpa using lt0)]
          exact congrArg some hget.symm
        have hlen : r.val.length = s0.defs.val.length + 1 := by
          simp only [bne_eq_false_iff_eq] at hlr
          have hrv : r.val.length = i2.val := by simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
          have hi2v : i2.val = s3.defs.val.length + 1 := by
            have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
            rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
          rw [← es.1]; omega
        obtain ⟨nd, hnd⟩ := prim_branch_decide_shape hpd
        have hlp := src_row_loop60_pair hl
        have hdst : ∀ (j : Nat) d x, (s3.defs.val.map (·.1))[j]? = some d → r.val[j + 1]? = some x →
            ar3.nodes.val[x.val]? = some (.Val d) := by
          intro j d x hd hx
          have hsub : s5.val[j]? = some x := by
            have := slice_range_from_val hs5
            rw [this, List.getElem?_drop, show (1#usize : Std.Usize).val + j = j + 1 by simp [Nat.add_comm]]
            exact hx
          exact results_are_dsts_at hb5 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd) hsub
        refine ⟨⟨x0, x2, e, rfl⟩, es.effect (.inl hk), key, ps2, ar3, r, work2, ps1x, ar4, i3, ho, hp, hov3, hlen, h0, hpd,
          ⟨nd, hnd⟩, by rw [← es.1]; exact row_loop60_binds hl, by rw [← es.1]; exact hdst, ?_, ?_, ?_⟩
        · rw [hlp, hnd]
        · rw [src_row_loop60_bar hl, hnd]
        · rfl
    · rename_i hk
      bindv h7 as handler with hh
      bindv h7 as bt with hbt
      bad_if bt as hbtf in h7
      bindv h7 as o with ho
      rcases o with _ | key
      · exact absurd h7 bad_ne
      bindv h7 as ⟨paired, ar3, ps1, w1⟩ with hp
      bad_if ar3.overflow as hov3 in h7
      rcases paired with _ | r
      · exact absurd h7 bad_ne
      change Std.bind _ _ = _ at h7
      rw [BeamcProofs.Ssa.bind_eq_ok] at h7
      obtain ⟨⟨ps2, work2, b4⟩, hb4, hb⟩ := h7
      clear h7
      have hps2 : ps2 = ps1 ∧ work2 = w1 := by
        split at hb4 <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at hb4; exact ⟨hb4.1.symm, hb4.2.1.symm⟩)
        split at hb4 <;> (simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hb4; exact ⟨hb4.1.symm, hb4.2.1.symm⟩)
      obtain ⟨rfl, rfl⟩ := hps2
      cases b4
      · left
        bad_if (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) as hlr in hb
        bindv hb as b3 with hb3
        cases b3
        · exact absurd (iteB_f rfl hb) bad_ne
        replace hb := iteB_t rfl hb
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hex
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · exact absurd ((exc_decide_facts hex).1 hraised) (by simp)
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        obtain rfl : ex = BeamcCore.CertCheck.opt_verify.VALID := by simpa [bne] using hvalid
        bindv hb as ps2' with hl
        obtain ⟨rfl, rfl, rfl⟩ := ok_next hb
        have hlen : s3.defs.val.length = r.val.length := by
          simp only [bne_eq_false_iff_eq] at hlr
          simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
        have hdefs : s3.defs = s0.defs := es.1
        refine ⟨es.effect (.inr hk), key, ps2, ar3, r, work2, ps1x, ar4, ho, hp, hov3, by rw [← hdefs]; exact hlen,
          .inr ⟨handler, by rw [← es.2.2.1]; exact hh, hex⟩, ?_⟩
        rw [← hdefs]
        exact .results (by intros; simp) (row_loop63_binds hl) rfl
          (fun j _ _ hd hr => results_are_dsts_at hb3 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd)
            (by rw [BeamcProofs.Ssa.deref_val]; exact hr))
      · right
        have hMg : x1 = .MapGetElements ∧ ∃ e, x3 = some e := by
          split at hb4 <;> try (simp only [Result.ok.injEq, Prod.mk.injEq] at hb4; cases hb4.2.2)
          split at hb4
          · simp only [Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hb4; cases hb4.2.2
          · exact ⟨rfl, _, rfl⟩
        obtain ⟨rfl, e, rfl⟩ := hMg
        bindv hb as i2 with hi2
        bad_if (alloc.vec.Vec.len r != i2) as hlr in hb
        bindv hb as s5 with hs5
        bindv hb as b5 with hb5
        cases b5
        · exact absurd (iteB_f rfl hb) bad_ne
        replace hb := iteB_t rfl hb
        bindv hb as i3 with hi3
        bindv hb as ⟨ex, ar4, ps1x, w2⟩ with hpd
        by_cases hraised : ex = BeamcCore.CertCheck.certcheck_mach.path_check.EXC_RAISED
        · replace hb := iteP_t hraised hb
          bindv hb as ps3c with hcl
          exact absurd hb (fun e => by have e' := Result.ok_injective e; simp at e')
        replace hb := iteP_f hraised hb
        bad_if (ex != BeamcCore.CertCheck.opt_verify.VALID) as hvalid in hb
        obtain rfl : ex = BeamcCore.CertCheck.opt_verify.VALID := by simpa [bne] using hvalid
        bindv hb as ps2' with hl
        obtain ⟨rfl, rfl, rfl⟩ := ok_next hb
        have h0 : r.val[0]? = some i3 := by
          obtain ⟨lt0, hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
          rw [List.getElem?_eq_getElem (by simpa using lt0)]
          exact congrArg some hget.symm
        have hlen : r.val.length = s0.defs.val.length + 1 := by
          simp only [bne_eq_false_iff_eq] at hlr
          have hrv : r.val.length = i2.val := by simpa [alloc.vec.Vec.len] using congrArg (·.val) hlr
          have hi2v : i2.val = s3.defs.val.length + 1 := by
            have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
            rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
          rw [← es.1]; omega
        obtain ⟨nd, hnd⟩ := prim_branch_decide_shape hpd
        have hlp := src_row_loop62_pair hl
        have hdst : ∀ (j : Nat) d x, (s3.defs.val.map (·.1))[j]? = some d → r.val[j + 1]? = some x →
            ar3.nodes.val[x.val]? = some (.Val d) := by
          intro j d x hd hx
          have hsub : s5.val[j]? = some x := by
            have := slice_range_from_val hs5
            rw [this, List.getElem?_drop, show (1#usize : Std.Usize).val + j = j + 1 by simp [Nat.add_comm]]
            exact hx
          exact results_are_dsts_at hb5 j (by rw [BeamcProofs.Ssa.deref_val]; exact hd) hsub
        refine ⟨⟨x0, x2, e, rfl⟩, es.effect (.inr hk), key, ps2, ar3, r, work2, ps1x, ar4, i3, ho, hp, hov3, hlen, h0, hpd,
          ⟨nd, hnd⟩, by rw [← es.1]; exact row_loop62_binds hl, by rw [← es.1]; exact hdst, ?_, ?_, ?_⟩
        · rw [hlp, hnd]
        · rw [src_row_loop62_bar hl, hnd]
        · rfl
    · exfalso
      replace h7 := iteB_f (c := false) rfl h7
      obtain ⟨-, rfl, -⟩ := ok_next h7
      exact pair rfl
    · exact absurd h7 bad_ne
  all_goals
    obtain ⟨hbu, s3, ar2, hq, hov, hb⟩ := srcTail_barrier (by intros; simp) h7 pair
    exact ⟨hbu, s3, ar2, hq, hov, .inl hb⟩

end BeamcProofs.SsaSym.Ext
