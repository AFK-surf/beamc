import BeamcProofs.CertCheck.StartNodes
import BeamcProofs.CertCheck.CutStartOb

/-!
# The start's terms are `Term`-typed value leaves (START-SIDE; LV)

`start_term` pushes the leaf of a location read in the `Term` lane (`BootEntry.start_term_spec`), and nothing else
in the preamble changes `st.terms`. So `CutInv.ViewFacts`' second half holds at the path's start, for every cut:
`terms_tgtAt`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.StartTerms

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.RegFile (Sorted reg_set_spec reg_get_spec)
open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows)
open BeamcProofs.CertCheck.AddReach (grows_trans')
open BeamcProofs.CertCheck.StartNodes (Named inj3 inj4 start_loc_named val_expr_leaf exp_mono Exp rowSound_exp
  loc_node_later start_facts_later)
open BeamcProofs.CertCheck.CutWalk (StartRun CutCtx TgtAt paired_results_grow)

/-- Every node in `st.terms` is the leaf of a `Term`-typed value (in an arena without overflow). -/
def TermLeaves (f : BeamcCore.Opt.ssa.SsaFunction) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) : Prop :=
  ar.overflow = false → ∀ t ∈ st.terms.val, ∃ u, ar.nodes.val[t.val]? = some (.Val u) ∧
    f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term

theorem ovf_down {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (g : Grows ar ar') (no : ar'.overflow = false) :
    ar.overflow = false := by
  cases ho : ar.overflow
  · rfl
  · rw [g.2 ho] at no; cases no

theorem TermLeaves.mono {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} (g : Grows ar ar') (e : st'.terms = st.terms) (h : TermLeaves f ar st) :
    TermLeaves f ar' st' := by
  intro no t ht
  rw [e] at ht
  obtain ⟨u, hu, ty⟩ := h (ovf_down g no) t ht
  exact ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hu, ty⟩

/-- One contract location keeps `TermLeaves`. -/
theorem start_loc_terms {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {e : BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning} {st st' : certcheck_mach.MState} {alive : Slice U32}
    {work work' : U64} {code : U8} (srt : Sorted st.regs.val) (hs : TermLeaves f ar st)
    (h : certcheck_mach.path_check.start_loc ar f e st alive work = ok (code, ar', st', work')) :
    TermLeaves f ar' st' := by
  obtain ⟨l, mng⟩ := e
  unfold certcheck_mach.path_check.start_loc at h
  try dsimp only at h
  obtain ⟨⟨v, ar1⟩, hmn, h⟩ := (bind_eq_ok _ _ _).mp h
  have g1 : Grows ar ar1 := by
    unfold certcheck_mach.path_check.meaning_node at hmn
    cases mng with
    | Val lane ve => exact (val_expr_leaf hmn).1
    | EntryWord reg =>
      dsimp only at hmn
      obtain ⟨c8, -, hmn⟩ := (bind_eq_ok _ _ _).mp hmn
      exact intern_grows hmn
  change (if v = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hv : v = ssa_sym.sym.NONE
  · rw [ite_eq_left hv] at h
    obtain ⟨-, rfl, rfl, -⟩ := inj4 h
    exact hs.mono g1 rfl
  rw [ite_eq_right hv] at h
  obtain ⟨lits0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨ar2, work1, w⟩, hwx, h⟩ := (bind_eq_ok _ _ _).mp h
  have g2 : Grows ar1 ar2 := by
    cases mng with
    | Val lane ve =>
      try dsimp only at hwx
      change Std.bind (certcheck_word.wexpand _ _ _ _ _ _) _ = _ at hwx
      obtain ⟨⟨w1, ar3, work2⟩, hwe, hwx⟩ := (bind_eq_ok _ _ _).mp hwx
      change ok _ = ok _ at hwx
      obtain ⟨rfl, rfl, rfl⟩ := inj3 hwx
      exact (BeamcProofs.RouteB.Cut.Wexpand.wexpand_sound_of (Good := Exp)
        (fun _ _ _ _ g x => exp_mono g x) (rowSound_exp _ _ _) hwe).1
    | EntryWord reg =>
      change ok _ = ok _ at hwx
      obtain ⟨rfl, rfl, rfl⟩ := inj3 hwx
      exact grows_refl _
  have g12 := grows_trans' g1 g2
  change (if w = ssa_sym.sym.NONE then _ else _) = _ at h
  by_cases hw : w = ssa_sym.sym.NONE
  · rw [ite_eq_left hw] at h
    obtain ⟨-, rfl, rfl, -⟩ := inj4 h
    exact hs.mono g12 rfl
  rw [ite_eq_right hw] at h
  obtain ⟨⟨ar4, st4⟩, hst, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨g4, frm4, terms4⟩ := BeamcProofs.CertCheck.BootEntry.start_term_spec hst
  have hr4 : st4.regs = st.regs := by rw [frm4]
  have old : TermLeaves f ar4 st4 := by
    intro no t ht
    rcases terms4 t ht with ht | ⟨lane, u, -, ty, hn⟩
    · exact hs.mono (st' := st) (grows_trans' g12 g4) rfl no t ht
    · exact ⟨u, hn no, ty⟩
  have memCase : ∀ {o : Option (U32 × U8)} {ar5 : BeamcCore.Opt.ssa_sym.sym.Arena},
      certcheck_mach.path_check.loc_node ar4 l = ok (o, ar5) →
      (match o with
        | none => ok (certcheck.CC_FORMAT, ar5, st4, work1)
        | some p => (do
          let v1 ← alloc.vec.Vec.push st4.mem (p.1, p.2, w)
          ok (opt_verify.VALID, ar5, { st4 with mem := v1 }, work1))) = ok (code, ar', st', work') →
      TermLeaves f ar' st' := by
    intro o ar5 hln h
    obtain ⟨g5, -⟩ := loc_node_later hln
    cases o with
    | none =>
      obtain ⟨-, rfl, rfl, -⟩ := inj4 h
      exact old.mono g5 rfl
    | some p =>
      dsimp only at h
      obtain ⟨v1, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨-, rfl, rfl, -⟩ := inj4 h
      exact old.mono g5 rfl
  cases l with
  | Reg r =>
    try dsimp only at h
    obtain ⟨st1, hset, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨-, rfl, rfl, -⟩ := inj4 h
    obtain ⟨-, frm, -⟩ := reg_set_spec (by rw [hr4]; exact srt) hset
    exact old.mono (grows_refl _) (by rw [frm])
  | Slot off =>
    try dsimp only at h
    obtain ⟨⟨o, ar5⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
    exact memCase hln h
  | CtxWord off =>
    try dsimp only at h
    obtain ⟨⟨o, ar5⟩, hln, h⟩ := (bind_eq_ok _ _ _).mp h
    exact memCase hln h

/-- The start-contract loop keeps `TermLeaves`. -/
theorem path_loop0_terms {f : BeamcCore.Opt.ssa.SsaFunction} {k : BeamcCore.Opt.certfmt.ContractExt}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {work st0 alive0 code i3 res} (h0 : Named ar0 st0)
    (t0 : TermLeaves f ar0 st0)
    (h : certcheck_mach.path_check.path_loop0 ar0 f work k st0 alive0 code i3 = ok res) :
    Named res.1 res.2.2.2.2.2.2.2.2.2.1 ∧ TermLeaves f res.1 res.2.2.2.2.2.2.2.2.2.1 := by
  unfold certcheck_mach.path_check.path_loop0 at h
  refine loop_success _ (fun x => Named x.1 x.2.2.1 ∧ TermLeaves f x.1 x.2.2.1)
    (fun y => Named y.1 y.2.2.2.2.2.2.2.2.2.1 ∧ TermLeaves f y.1 y.2.2.2.2.2.2.2.2.2.1) ?_ ?_ _ _
    ⟨h0, t0⟩ h
  · rintro ⟨ar1, w1, st1, c1, j⟩ x' ⟨inv, tl⟩ step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨code2, ar2, st2, w2⟩, hsl, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨j2, -, step⟩ := (bind_eq_ok _ _ _).mp step
        have e := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact ⟨(start_loc_named inv hsl).2.2, start_loc_terms inv.1 tl hsl⟩
      · simp at step
    · simp at step
  · rintro ⟨ar1, w1, st1, c1, j⟩ y inv step
    unfold certcheck_mach.path_check.path_loop0.body at step
    try dsimp only at step
    split at step
    · split at step
      · obtain ⟨p, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, -, step⟩ := (bind_eq_ok _ _ _).mp step
        simp at step
      · have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact inv
    · have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e; exact inv

/-- The preamble's terms. -/
theorem terms_startRun {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {work work1 : U64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {env : alloc.vec.Vec U32} {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) : TermLeaves f ar st := by
  obtain ⟨hkc, hic, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf,
    hnew, -, -, ⟨alive0, arA, -, _, -, hloop⟩, hheap, hv11, hst, hl0, -, -, -, -, hfacts⟩ := h
  unfold certcheck_mach.MState.new at hnew
  obtain rfl := Result.ok_injective hnew
  obtain ⟨nm, tl⟩ := path_loop0_terms (f := f) (by
    refine ⟨by simp [Sorted, alloc.vec.Vec.new], fun r x hx => ?_, fun t ht => ?_, fun e he => ?_⟩
    · obtain ⟨e, he, -⟩ := hx; simp [alloc.vec.Vec.new] at he
    · simp [alloc.vec.Vec.new] at ht
    · simp [alloc.vec.Vec.new] at he) (by
    intro _ t ht
    simp [alloc.vec.Vec.new] at ht) hloop
  dsimp only at nm tl
  -- the heap register's read keeps the terms
  have heap : Grows ar2 ar3 ∧ st2.terms = st1.terms := by
    split at hheap
    · obtain ⟨⟨x, a, s⟩, hg, hheap⟩ := (bind_eq_ok _ _ _).mp hheap
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      obtain ⟨-, hc⟩ := reg_get_spec (st := { st1 with mem_facts := alloc.vec.Vec.len st1.mem }) nm.1 hg
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨hf, -, frm2, -⟩
      · exact ⟨grows_refl _, rfl⟩
      · have gf := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
        exact ⟨⟨gf.1, gf.2.1⟩, by rw [frm2]⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hheap)
      exact ⟨grows_refl _, rfl⟩
  unfold certcheck_word.Lits.new at hl0
  obtain rfl := Result.ok_injective hl0
  obtain ⟨gF, -⟩ := start_facts_later (by simp [alloc.vec.Vec.new]) hfacts
  subst hst
  exact tl.mono (grows_trans' heap.1 gF) heap.2

/-- **The terms at a path's start** are the leaves of `Term`-typed values. -/
theorem terms_tgtAt {World : Type} {X : CutCtx World} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : U64} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 0 y psT lits) (no : y.1.overflow = false) :
    ∀ t ∈ y.2.1.terms.val, ∃ u, y.1.nodes.val[t.val]? = some (.Val u) ∧
      X.f.val_types.val[u.val]? = some BeamcCore.Opt.ssa.ValType.Term := by
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, al, bar_cont, smf_allow, hsr, -, hpr, -, hsm, -, hbc, hsmf, hw⟩ := ht
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.CutWalk.WalkRun.zero hw rfl
  have hm := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  rw [show stM.terms = st.terms by unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hm; rw [hm]]
  exact (terms_startRun hsr).mono (st' := st) (paired_results_grow hpr) rfl no

end BeamcProofs.CertCheck.StartTerms
