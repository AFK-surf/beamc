import BeamcProofs.RouteB.Checker.OkStepSrc
import BeamcProofs.Opt.Preserve.DceTermUses
import BeamcProofs.Opt.Extracted.CoreToFullSsaExtSelect

/-! # Rule 8, the `Switch` edge (P2)

`src_term` on a block ending in a `Switch` relates the edge `src_switch` picks: the selector's
symbol, `is_tuple`'s decision for a `TupleArity` switch (U2, `switch_tuple_ok`), one decided `OP_CMP`
(`OP_TEST_ARITY`) per case up to the picked one (`switch_loop`), and the
picked edge's arguments. The lowered select row (ext `select`, `requireExact` or
`requireComparison neExact`, all `execEdge (selectDestination …)` by `exec_lowerSelect`) takes that
edge: the selector's value matches key `j ≤ a` exactly at `j = a` (`select_matches`). Forward in `Ok`
(`ok_src_switch`): `Ok ar ps` before, `Ok ar' ps''` after.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym BeamcProofs.SsaSym.Ext
open BeamcProofs.Spec BeamcProofs.Spec.FullMachine BeamcProofs.Spec.FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)

variable {S : Nat → Prop}

/-- `src_term` on a `Switch` block: the terminator's uses symbolised (no `NONE`), then
`src_switch`. -/
theorem src_term_switch {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P} {b : Std.Usize} {arm : Std.U32}
    {w w' : Std.U64} {tb : Std.U32} {ea : alloc.vec.Vec Std.U32} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {val : BeamcCore.Opt.ssa.ValId} {kind : BeamcCore.Opt.ssa.SwitchKind}
    {cases : alloc.vec.Vec BeamcCore.Opt.ssa.SwitchCase} {dflt : BeamcCore.Opt.ssa.BlockId}
    {dargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Edge tb ea, ar', ps', w'))
    (hb : f.blocks.val[b.val]? = some blk) (hsw : blk.term = .Switch val kind cases dflt dargs) :
    ∃ uses ops ar1,
      ssa.verify.term_uses blk.term (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses ∧
      certcheck_mach.path_check.syms ar f ps uses.deref = ok (ops, ar1) ∧ ar1.overflow = false ∧
      certcheck_mach.path_check.src_switch ar1 f px ps val kind cases.deref dflt dargs.deref arm w =
        ok (.Edge tb ea, ar', ps', w') := by
  unfold certcheck_mach.path_check.src_term at h
  obtain ⟨sb, hsb, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨lt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  have eb : f.blocks.val[b.val] = blk := by
    rw [List.getElem?_eq_getElem lt] at hb; exact Option.some.inj hb
  obtain ⟨uses, hu, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  obtain ⟨⟨ops, ar1⟩, hs, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  cases hov : ar1.overflow
  case true => exact absurd (iteB_t hov h3) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h4 := iteB_f hov h3
  obtain ⟨b1, hb1, h5⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h4
  cases hb1f : b1
  case true => exact absurd (iteB_t hb1f h5) (fun e => by have e' := Result.ok_injective e; simp at e')
  have h6 := iteB_f hb1f h5
  rw [eb] at h6 hu
  rw [hsw] at h6
  exact ⟨uses, ops, ar1, hu, hs, hov, h6⟩

/-- Every use of a reached `Switch` terminator is defined before it. -/
theorem switch_dom {f : BeamcCore.Opt.ssa.SsaFunction} {b : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {val : BeamcCore.Opt.ssa.ValId} {kind : BeamcCore.Opt.ssa.SwitchKind}
    {cases : alloc.vec.Vec BeamcCore.Opt.ssa.SwitchCase} {dflt : BeamcCore.Opt.ssa.BlockId}
    {dargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b, blk.instrs.val.length))
    (hb : f.blocks.val[b]? = some blk) (hsw : blk.term = .Switch val kind cases dflt dargs)
    (hu : ssa.verify.term_uses blk.term (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses) :
    ∀ u ∈ val :: (cases.val.flatMap (fun c => c.args.val) ++ dargs.val),
      DefDominates f u (b, blk.instrs.val.length) := by
  change BeamcCore.Opt.ssa.verify.term_uses _ _ = _ at hu
  have e := BeamcProofs.Opt.Preserve.verify_term_uses_eq hu
  obtain ⟨us, hus, eus⟩ := BeamcProofs.Opt.Preserve.opt_term_uses_ok blk.term
    (by rw [← e]; exact uses.property)
  intro u hu'
  refine pterm b blk hb reach us hus u ?_
  rw [eus, hsw]
  simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierTerminatorUses] using hu'

/-- A lowered select whose selector reads nothing is stuck. -/
theorem exec_lowerSelect_stuck (runtime : Runtime World) (p : Program) (s : State World)
    (kind : SelectKind) (value : Operand) (cases : List (FullVal × Edge)) (fallback : Edge)
    (read : value.read s.frame.regs = none) :
    exec runtime p s (lowerSelect kind value cases fallback s.frame.point.pc) = .stuck := by
  unfold lowerSelect
  split
  · simp [Operand.read] at read
  · split
    · split
      · simp [exec, execPrim, read]
      · split
        · simp [exec, execPrim, read]
        · simp [exec, execExt, read]
    · simp [exec, execExt, read]
  · simp [exec, execExt, read]

/-- The lanes of an edge's argument symbols are its target's parameter lanes. -/
theorem edge_arg_lanes {f : BeamcCore.Opt.ssa.SsaFunction} {A : Arena}
    {targs : List BeamcCore.Opt.ssa.ValId} {syms : List Nat} {tb : BeamcCore.Opt.ssa.BlockId}
    {tblk : BeamcCore.Opt.ssa.SsaBlock}
    (lanes : ArgLanes f A targs syms) (eok : BeamcProofs.Ssa.EdgeOK f tb targs)
    (ht : f.blocks.val[tb.val]? = some tblk) (hl : syms.length = targs.length) :
    ∀ q (hq : q < syms.length) p, tblk.params.val[q]? = some p →
      (laneOf f A syms[q]).map valTypeCode = (valType f p).map valTypeCode := by
  intro q hq p hp
  have := edge_one_lanes (syms := syms) (ops := targs) (args := targs) (start := 0) lanes
    (fun q hq => by simp [List.getElem?_eq_getElem hq]) eok ht q (by rw [take_all hl]; exact hq) p hp
  simpa only [take_all hl] using this

open BeamcProofs.Opt.Extracted.SinkLayout (UniqueDefs) in
/-- **Rule 8, the `Switch` edge** (`src_term = Edge t a` on a `Switch`, then `bind_params`),
forward in `Ok`: one step of the lowered select row to row 0 of block `t`, the parameters bound to
the edge's symbols, `Ok ar ps` before and `Ok ar' ps''` after. -/
theorem src_switch_sound (runtime : Runtime World) (code : Program) (names : ExtCtx)
    {f : BeamcCore.Opt.ssa.SsaFunction} {base m : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : Link} {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {arm : Std.U32}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' ps'' : certcheck_mach.path_check.P}
    {w w' : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32} {E : Env} {s : State World}
    {blk : BeamcCore.Opt.ssa.SsaBlock}
    {val : BeamcCore.Opt.ssa.ValId} {kind : BeamcCore.Opt.ssa.SwitchKind}
    {cases : alloc.vec.Vec BeamcCore.Opt.ssa.SwitchCase} {dflt : BeamcCore.Opt.ssa.BlockId}
    {dargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (rows : RowsAt names code m f base entry link b.val)
    (hb : f.blocks.val[b.val]? = some blk) (hsw : blk.term = .Switch val kind cases dflt dargs)
    (hterm : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Edge t a, ar', ps', w'))
    (bind : certcheck_mach.path_check.bind_params f ps' t a.deref = ok (true, ps''))
    (at_ : s.currentModule = m ∧ s.frame.point.pc = blockPc f base b.val + blk.instrs.val.length)
    (env : EnvDenote (absArena ar) E f entry ps s.frame.regs (b.val, blk.instrs.val.length))
    (nov : ar'.overflow = false) (bound : (absArena ar').length + 4 < NONE)
    (uniq : UniqueDefs f) (pterm : BeamcProofs.Opt.Extracted.Sroa.PTermScoped f)
    (reach : BeamcProofs.Opt.Extracted.Sroa.PReach f (b.val, blk.instrs.val.length))
    (envT : EnvTyped f E) (dsafe : DstSafe f) (struct : BeamcProofs.Ssa.StructOK f)
    (jframe : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (jframeF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE →
      absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false)
    (justOk : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f E ar q → Ok S f E ar' q)
    (justOkF : ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (false, ar', w') →
      ar'.overflow = false → KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f E ar q → Ok S f E ar' q)
    (just : JustifiesFails E (Ok S f E)) (swr : SwRangeOk S f E) (fin : FinUnder S ar') (okA : Ok S f E ar ps)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step runtime code) s) (rf : RawFlow f) :
    ∃ s' tr, BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' ∧
      eraseInternalEvents tr = [] ∧
      s'.currentModule = m ∧ s'.frame.point.pc = blockPc f base t.val ∧
      EnvDenote (absArena ar') E f entry ps'' s'.frame.regs (t.val, 0) ∧ (absArena ar').WF ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach f (t.val, 0) ∧ Ok S f E ar' ps'' ∧ ProcKeep s s' := by
  obtain ⟨uses, ops, ar1, hu, hs, nov1, hsw1⟩ := src_term_switch hterm hb hsw
  have hnone : certcheck_mach.path_check.has_none a.deref = ok false := by
    obtain ⟨_, -, -, _, _, _, _, _, _, _, _, _, _, _, _, hn, -⟩ :=
      src_switch_edge hsw1
    exact hn
  have dom := switch_dom pterm reach hb hsw hu
  have wf : (absArena ar).WF := okA.2.1.1
  have g01 : SGrow f ar ar1 := by
    unfold certcheck_mach.path_check.syms at hs
    exact syms_loop_grow ar _ _ _ _ _ (SGrow.refl f ar) hs
  have ok1 : (absArena ar1).length < NONE → Ok S f E ar1 ps := fun bd => by
    obtain ⟨p01, ns01, w01⟩ := g01 nov1 bd
    exact Ok.grow (SrcGrowW.of_abs p01 ns01) (w01 wf).1 (by simp [absArena] at bd; omega) okA
      (w01 wf).2 envT
  have lanes1 : (absArena ar1).length < NONE → ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat),
      (envOf ps)[v.val]? = some i → i ≠ NONE →
      i < (absArena ar1).length ∧
        (laneOf f (absArena ar1) i).map valTypeCode = (valType f v).map valTypeCode :=
    fun bd v i hv hn => by
      obtain ⟨p01, -, -⟩ := g01 nov1 bd
      have ilt := (env.1 v i hv hn).1
      exact ⟨Nat.lt_of_lt_of_le ilt p01.length_le, by rw [laneOf_prefix p01 ilt]; exact env.2.2.2.1 v i hv hn⟩
  obtain ⟨okE, wfE, pre1E, ⟨n, dvd, en⟩, a0, vsym, arv, av, alen, hsv, novv, vne, preVE, facts, targs, arL,
    hsel, wfL, pVL, novL, hea⟩ := ok_src_switch hsw1 nov bound lanes1 envT dsafe jframe jframeF justOk justOkF just swr fin ok1
  subst en
  simp only [BeamcProofs.Ssa.deref_val] at facts hsel alen
  have bound1 : (absArena ar1).length < NONE := by have := pre1E.length_le; omega
  obtain ⟨p01, -, -⟩ := g01 nov1 bound1
  have env1 := envDenote_prefix env p01
  have bV : (absArena arv).length < NONE := by have := preVE.length_le; omega
  have vne' : vsym.val ≠ NONE := fun e => vne (UScalar.eq_of_val_eq (by rw [e, none_val]))
  obtain ⟨p1V, -, vden⟩ := src_val_sound hsv novv bV env1 (dom val (by simp)) vne' rf
    (rf.term blk (List.mem_of_getElem? hb) val (by rw [hsw]; simp [termReads]))
  -- the lowered select row
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨hrl, -, back⟩ := blockExt_rows hbe
  obtain ⟨row, hrow⟩ : ∃ row, rws[blk.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : termBlockExt f base entry blk.term link
      (blockPc f base b.val + blk.instrs.val.length) = some row := by
    rcases back _ row hrow with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  rw [hsw] at htb
  simp only [termBlockExt, Option.bind_eq_bind] at htb
  obtain ⟨lowered, hlow, htb⟩ := Option.bind_eq_some_iff.mp htb
  obtain ⟨fallback, hfb, htb⟩ := Option.bind_eq_some_iff.mp htb
  simp only [Option.pure_def, Option.some.injEq] at htb
  subst htb
  have hat := hcode _ _ hrow
  rw [← at_.2] at hat
  have hstep : FullSsa.step runtime code s = exec runtime code s
      (lowerSelect (selectKind kind) (operand entry val) lowered fallback s.frame.point.pc) :=
    step_at (by rw [at_.1]; exact hat)
  -- the selector's value
  have nost := safeFrom_now safe
  obtain ⟨vval, hvval⟩ : ∃ vval, s.frame.regs (slot entry val) = some vval := by
    cases hv : s.frame.regs (slot entry val) with
    | none =>
      exfalso; apply nost; rw [hstep]
      exact exec_lowerSelect_stuck runtime code s _ _ _ _ (by simp [operand, Operand.read, hv])
    | some v => exact ⟨v, rfl⟩
  have read : (operand entry val).read s.frame.regs = some vval := by
    simp [operand, Operand.read, hvval]
  rw [exec_lowerSelect runtime code s _ _ _ _ vval read] at hstep
  have dv : denote (absArena arv) E vsym.val = some vval := by rw [vden, hvval]
  obtain ⟨ndec, facts⟩ := facts vval dv
  -- the select picks case `a0` (or the fallback), or in the contiguous-`Small` range case
  -- picks the first matching case `j'` whose `(target, args)` equals `cases[a0]`
  obtain ⟨llen, lget⟩ := mapM_get hlow
  have tok : BeamcProofs.Ssa.TermOK f blk.term := by
    have hbl : b.val < f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb).1
    have eb : f.blocks.val[b.val] = blk := by
      rw [List.getElem?_eq_getElem hbl] at hb; exact Option.some.inj hb
    have := (struct.2 b.val hbl).1
    rwa [eb] at this
  rw [hsw] at tok
  obtain ⟨tcases, tdflt⟩ := tok
  have pick_edge : ∃ e, edge f base entry t targs.val = some e ∧
      selectDestination (selectKind kind) vval lowered fallback = e ∧
      (∀ u ∈ targs.val, DefDominates f u (b.val, blk.instrs.val.length)) ∧
      BeamcProofs.Ssa.EdgeOK f t targs.val ∧ EdgeArgs blk.term t targs.val ∧
      t.val ∈ BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets blk.term := by
    rw [hsw, BeamcProofs.Opt.Extracted.MergeBlocksPreds.armTargets]
    rcases facts with facts | ⟨ha0, j', hj', hm, hnone, htgt, hargs_eq⟩
    · have sel := select_matches (selectKind kind) vval fallback lowered a0.val (fun j hj hja => by
        have hc : j < cases.val.length := by omega
        obtain ⟨e', -, heq⟩ := Option.map_eq_some_iff.mp (lget j hc hj)
        rw [← heq]
        exact facts j hja hc)
      rw [sel]
      rcases hsel with ⟨hlt, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
      · have hl2 : a0.val < lowered.length := by omega
        obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp (lget a0.val hlt hl2)
        refine ⟨e', by simpa [BeamcProofs.Ssa.deref_val] using he', by rw [dif_pos hl2, ← heq], ?_, ?_, ?_, ?_⟩
        · intro u hu'
          refine dom u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨_, List.getElem_mem hlt, by simpa [BeamcProofs.Ssa.deref_val] using hu'⟩)))
        · simpa [BeamcProofs.Ssa.deref_val] using tcases _ (List.getElem_mem hlt)
        · exact .inr ⟨_, List.getElem_mem hlt, rfl, by simp [BeamcProofs.Ssa.deref_val]⟩
        · simp only [BeamcProofs.Ssa.termTargets, List.map_append, List.map_map, List.mem_append]
          exact .inl (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
      · refine ⟨fallback, by simpa [BeamcProofs.Ssa.deref_val] using hfb, by rw [dif_neg (by omega)], ?_, ?_, ?_, ?_⟩
        · intro u hu'
          exact dom u (List.mem_cons_of_mem _ (List.mem_append_right _
            (by simpa [BeamcProofs.Ssa.deref_val] using hu')))
        · simpa [BeamcProofs.Ssa.deref_val] using tdflt
        · exact .inl ⟨rfl, by simp [BeamcProofs.Ssa.deref_val]⟩
        · simp [BeamcProofs.Ssa.termTargets]
    · have sel := select_matches (selectKind kind) vval fallback lowered j' (fun j hj hja => by
        have hc : j < cases.val.length := by omega
        obtain ⟨e', -, heq⟩ := Option.map_eq_some_iff.mp (lget j hc hj)
        rw [← heq]
        by_cases heq_j : j = j'
        · subst heq_j; simp [hm]
        · have hlt_j : j < j' := by omega
          simp [hnone j hlt_j, heq_j])
      rw [sel]
      have hl_j : j' < lowered.length := by omega
      obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp (lget j' hj' hl_j)
      rcases hsel with ⟨hlt, rfl, rfl⟩ | ⟨hge, rfl, rfl⟩
      · have he_t : edge f base entry (cases.val[a0.val]'hlt).target (alloc.vec.Vec.deref (cases.val[a0.val]'hlt).args).val = some e' := by
          rw [← htgt, ← hargs_eq]; simpa [BeamcProofs.Ssa.deref_val] using he'
        refine ⟨e', by simpa [BeamcProofs.Ssa.deref_val] using he_t, by rw [dif_pos hl_j, ← heq], ?_, ?_, ?_, ?_⟩
        · intro u hu'
          refine dom u (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨_, List.getElem_mem hlt, by simpa [BeamcProofs.Ssa.deref_val] using hu'⟩)))
        · simpa [BeamcProofs.Ssa.deref_val] using tcases _ (List.getElem_mem hlt)
        · exact .inr ⟨_, List.getElem_mem hlt, rfl, by simp [BeamcProofs.Ssa.deref_val]⟩
        · simp only [BeamcProofs.Ssa.termTargets, List.map_append, List.map_map, List.mem_append]
          exact .inl (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
      · omega
  obtain ⟨e, he, hse, domT, eok, hargs, harm⟩ := pick_edge
  rw [hse] at hstep
  -- the edge's arguments
  have envL : EnvDenote (absArena arL) E f entry {ps with next_dec := n, decided := dvd} s.frame.regs
      (b.val, blk.instrs.val.length) :=
    envDenote_keep (envDenote_prefix env1 (p1V.trans pVL)) rfl rfl
  obtain ⟨pLE, -, -, hrel⟩ := syms_regis hea nov (by omega) hnone envL domT wfL rf
  have alanes := syms_lanes hea nov (by omega) hnone (fun v j hv ne => (envL.1 v j hv ne).1) envL.2.2.2.1
    (fun ins d n hr => dsafe ins [] d _ (.inl (const_recipe hr [])))
  obtain ⟨-, alen', alanes⟩ := alanes
  rw [execEdge_regs runtime s he] at hstep
  rw [hstep] at nost
  cases hvals : targs.val.mapM (fun u => s.frame.regs (slot entry u)) with
  | none => rw [hvals] at nost; exact absurd rfl nost
  | some vals =>
  cases htb : f.blocks.val[t.val]? with
  | none => rw [hvals, htb] at nost; exact absurd rfl nost
  | some tb =>
  rw [hvals, htb] at hstep
  obtain ⟨tr, s', hj', er, pc', regs', md', pk⟩ := jump_ok runtime
    (s.withRegs (((tb.params.val.map (slot entry)).zip vals).foldl
      (fun regs (dv : Nat × FullVal) => match dv with | (d, v) => regs.write d v) s.frame.regs))
    (blockPc f base t.val)
  have hres : BeamcProofs.Top.resumeStep (FullSsa.step runtime code) s = .next tr s' :=
    BeamcProofs.Top.resumeStep_next (by rw [hstep]; exact hj')
  obtain ⟨tblk, ht, hpl, br, bl, bla, -, bothers, bparams⟩ := bind_params_spec bind
  obtain rfl : tblk = tb := Option.some.inj (ht.symm.trans htb)
  have tmem : tblk ∈ f.blocks.val := List.mem_of_getElem? ht
  have nd : tblk.params.val.Nodup := by
    have sub : List.Sublist (BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions tblk)
        (f.blocks.val.flatMap BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions) := by
      unfold List.flatMap
      exact List.sublist_flatten_of_mem (List.mem_map_of_mem tmem)
    have := uniq.sublist sub
    unfold BeamcProofs.Opt.FullPassSound.Gvn.verifierBlockDefinitions at this
    exact (List.nodup_append.mp this).1
  obtain ⟨vl, vget⟩ := mapM_get hvals
  have ul : targs.val.length = a.val.length := by
    simpa [BeamcProofs.Ssa.deref_val] using hrel.length_eq
  have ndS : (tblk.params.val.map (slot entry)).Nodup :=
    nd.map (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry)
  have hlenS : (tblk.params.val.map (slot entry)).length = vals.length := by
    simp [vl, ul, hpl, BeamcProofs.Ssa.deref_val]
  obtain ⟨fw1, fw2⟩ := foldl_write s.frame.regs hlenS ndS
  have pedge : BeamcProofs.Opt.Extracted.Sroa.PosEdge f (b.val, blk.instrs.val.length) (t.val, 0) :=
    ⟨blk, hb, Or.inr (Or.inr ⟨rfl, harm, rfl, (List.getElem?_eq_some_iff.mp ht).1⟩)⟩
  refine ⟨s', tr, hres, er, by rw [md']; exact at_.1, pc', ?_, wfE,
    Relation.ReflTransGen.tail reach pedge, Ok.lits (q := { ps with next_dec := n, decided := dvd }) bl bla
      (Ok.dec (q := ps) rfl rfl ndec okE),
    ⟨pk.world, pk.mailbox, pk.pid, pk.stack, pk.handlers, pk.caught⟩⟩
  rw [regs']
  refine envDenote_edge envL pLE pedge ht uniq ?_ ?_ br ?_
  · intro wv hw
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
    have hq2 : q < a.val.length := by
      have := hpl; simp only [BeamcProofs.Ssa.deref_val] at this; omega
    have hq3 : q < vals.length := by rw [vl, ul]; exact hq2
    have hqu : q < targs.val.length := by rw [ul]; exact hq2
    have rq := vget q hqu hq3
    have dr := (List.forall₂_iff_get.mp hrel).2 q (by simpa [BeamcProofs.Ssa.deref_val] using hqu)
      (by simpa using hq2)
    simp only [List.get_eq_getElem, List.getElem_map, BeamcProofs.Ssa.deref_val] at dr
    obtain ⟨_, dq⟩ := dr.some rq
    have ilt := denote_lt dq
    have rawq : RawId f targs.val[q] ↔ RawId f tblk.params.val[q] :=
      rf.edge blk (List.mem_of_getElem? hb) t targs.val tblk hargs ht q _ _
        (List.getElem?_eq_getElem hqu) (List.getElem?_eq_getElem hq)
    refine ⟨(a.val[q]'hq2).val, ?_, fun h => by omega, ilt, ?_, ?_⟩
    · have := bparams nd q hq (by simpa [BeamcProofs.Ssa.deref_val] using hq2)
      simpa [BeamcProofs.Ssa.deref_val] using this
    · have := fw1 q (by simpa using hq) hq3
      simp only [List.getElem_map] at this
      exact Eq.mpr (congrArg (RegIs E _ _) (this.trans rq.symm)) (dr.congr rawq)
    · have gl := edge_arg_lanes alanes eok ht (by simpa using alen') q (by simpa using hq2) _
        (List.getElem?_eq_getElem hq)
      simpa using gl
  · intro wv hw
    refine ⟨bothers wv hw, ?_⟩
    apply fw2
    intro mm
    obtain ⟨x, hx, hxs⟩ := List.mem_map.mp mm
    exact hw (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot_injective entry hxs ▸ hx)
  · intro wv hw
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hw
    have hq3 : q < vals.length := by rw [← hlenS]; simpa using hq
    have := fw1 q (by simpa using hq) hq3
    simp only [List.getElem_map] at this
    exact ⟨_, this⟩

end BeamcProofs.RouteB.Cut.Word
