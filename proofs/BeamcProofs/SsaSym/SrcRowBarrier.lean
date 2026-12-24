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

/-- What a paired row binds: the barrier's results to its definitions; a `Send`'s to its message. -/
inductive BarBinds (f : ssa.SsaFunction) (ps1 ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P)
    (ins : ssa.SsaInstr) (defs : List ssa.ValId) (r : List U32) (ar3 ar' : ssa_sym.sym.Arena) : Prop
  | results : (∀ a b c d, ins ≠ .Send a b c d) → Binds ps1 ps' defs r → ar' = ar3 → BarBinds f ps1 ps' ins defs r ar3 ar'
  | send {dst dest msg reds v} : ins = .Send dst dest msg reds →
      BeamcCore.CertCheck.certcheck_mach.path_check.src_val ar3 f ps1 msg = ok (v, ar') →
      ar'.overflow = false → v ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE →
      envOf ps' = (envOf ps1).set dst.val v.val → ps' = { ps1 with env := ps'.env } →
      BarBinds f ps1 ps' ins defs r ar3 ar'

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
    BarBinds f ps2 ps' ins (s3.defs.val.map (·.1)) r.val ar4 ar'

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

theorem row_loop3_binds {ps ps' : BeamcCore.CertCheck.certcheck_mach.path_check.P}
    {defs : alloc.vec.Vec (ssa.ValId × U32)} {r : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop3 ps defs r 0#usize = ok ps') :
    Binds ps ps' (defs.val.map (·.1)) r.val := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop3 at h
  refine binds_of_loop _ (fun st rr hs => ?_) h
  rcases st with ⟨p1, d1⟩
  change BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop3.body defs r p1 d1 = ok rr at hs
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.src_row_loop3.body at hs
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
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  refine ⟨by rw [hb2, hb2f], s3, ar2, hq, hov, ?_⟩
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
      .results ns (row_loop1_binds hl) rfl⟩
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
      .results ns (row_loop3_binds hl) rfl⟩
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
  bindv h as ⟨s3, ar2⟩ with hq
  bad_if ar2.overflow as hov in h
  refine ⟨by rw [hb2, hb2f], s3, ar2, hq, hov, ?_⟩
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
      .send hins hv hov4 hvn (envOf_index_mut _ hi2 hm) rfl⟩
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
      .send hins hv hov4 hvn (envOf_index_mut _ hi2 hm) rfl⟩
  · -- Marker
    exfalso
    replace h := iteB_f (c := false) rfl h
    obtain ⟨-, rfl, -⟩ := ok_next h
    exact pair rfl
  · exact absurd h bad_ne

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
      BarNext f px ps w ins s3 ar2 ar' ps' w' := by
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
    · exact srcTail_barrier (by intros; simp) (iteB_t hkb h8) pair
  case Send => exact srcTailSend_barrier rfl h7 pair
  all_goals exact srcTail_barrier (by intros; simp) h7 pair

end BeamcProofs.SsaSym.Ext
