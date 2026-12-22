import BeamcProofs.CertCheck.EndReady
import BeamcProofs.CertCheck.LeftAt

/-!
# The source at a path's exit (CUT-P-ENDS; LV)

At the target step that raises the walk's `End`, with the source in the function (no tail BIF waits, `LeftAt`), the
source runs with no observable event to the terminator the accepted src walk ends at (`EndReady.end_ready`), and:

* `src_exit`: the walk's exit `ts` is what `exit_ok` compares with the segment's end, and its nodes say what the
  terminator does there (`SrcWalk.src_exit_rows`, `TermSound`);
* `src_return`: at a `Return` end the source's step returns the values its nodes denote.

`ExitWords.exit_ok_sound` then says that the machine's words represent those values.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane NONE denoteAll)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet absTermSym)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The row of a terminator that is no `Switch`. -/
theorem term_row {names : BeamcProofs.Opt.Extracted.CoreToFullSsa.ExtCtx} {code : FullSsa.Program} {m : Nat}
    {f : BeamcCore.Opt.ssa.SsaFunction} {base : Nat} {entry : List BeamcCore.Opt.ssa.ValId}
    {link : BeamcProofs.Opt.Extracted.CoreToFullSsa.Link} {b : Nat} {blk : BeamcCore.Opt.ssa.SsaBlock}
    (rows : BeamcProofs.SsaSym.Ext.RowsAt names code m f base entry link b) (hb : f.blocks.val[b]? = some blk)
    (nsw : ∀ v k c t a, blk.term ≠ .Switch v k c t a) :
    ∃ t, BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt f base entry blk.term link = some t ∧
      (code.blocks m)[BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base b + blk.instrs.val.length]? =
        some (.control t) := by
  obtain ⟨blk', rws, hb', hbe, hcode⟩ := rows
  rw [hb] at hb'
  cases hb'
  obtain ⟨hrl, -, back⟩ := BeamcProofs.Opt.Extracted.CoreToFullSsa.blockExt_rows hbe
  obtain ⟨row, hrow⟩ : ∃ row, rws[blk.instrs.val.length]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have htb : BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt f base entry blk.term link
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc f base b + blk.instrs.val.length) = some row := by
    rcases back _ row hrow with ⟨i, hi, -⟩ | ⟨-, htb⟩
    · simp at hi
    · exact htb
  have h : (BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt f base entry blk.term link).map
      FullSsa.Block.control = some row := by
    unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.termBlockExt at htb
    split at htb
    · next h => exact absurd h (nsw _ _ _ _ _)
    · exact htb
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨t, ht, hcode _ _ hrow⟩

/-- The accepted src walk's last arena extends the one at each of its rows. -/
theorem src_sync_fr {X : CutCtx World} {pi ci : Std.Usize} {arS0 arS arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64} {b0 b k : Nat}
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS) {hpc : pi.val < X.cert.cut.paths.val.length}
    {hpx : pi.val < X.cert.paths.val.length} {fo : certcheck_mach.path_check.SrcOut}
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE)) (nb : ∀ e, fo ≠ .Bad e) : Fr arS arE := by
  obtain ⟨_, _, ⟨he, -, -, rfl, -⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ := sy
  · exact src_walk_empty_fr hwalk he
  have hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [] := by
    intro he
    rw [he] at hbk; simp at hbk
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  have rest := rtg_to_last chB chE last
  rcases hpos with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, chR, rfl⟩
  · exact row_fr rest last nb (arS, psS, wB, 0#usize, none) b rfl hbk (.inl rfl)
  · exact row_fr rest last nb (arS, psS, wS, kk, none) b rfl hbk
      (.inr ⟨sb, bu, fr, ⟨rfl, hbk, hbu, hsb, ⟨arm, harm, hfr⟩, chR, rfl⟩⟩)

/-- **The source at the exit of an accepted path.** `ps1` is the src walk's state at its end, whose words `exit_ok`
reads. -/
theorem src_exit (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP (CutEnvV X entryCsr pin (ma pi) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi) (ma pi) vn npin psT.lits (y.1, y.2.1))
    (al : AliveIn y.1 psT y.2.1.epoch) {rv : Std.U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val rv)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {ts : ssa_sym.ssa.TermSym} {arS0 arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpx : pi.val < X.cert.paths.val.length)
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (.Exit ts, arE, psE, wE)) :
    ∃ (Es : Env) (arT : BeamcCore.Opt.ssa_sym.sym.Arena) (σ1 : State World) (tr : BeamcProofs.Spec.Trace)
      (t : FullSsa.Term),
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      ValLinkV arE arE vn Es ∧ VnIn arE vn ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 ∧
      Fr arT arE ∧ ArOK arE ∧
      FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      BeamcProofs.SsaSym.TermSound X.runtime X.code σ1 X.f X.base X.entry (absArena arT) Es (absTermSym ts) t := by
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, -, eps, reach, safe⟩ | hleft
  swap
  · exact absurd hleft (srcPart_noLeft nl hs)
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) rfl al (List.prefix_refl _) hlit
  obtain ⟨b', sb, bu, z, σ1, tr, hbu, hsb, ⟨hk, nbif, arm, arT, ps', w', hterm, frT⟩, finE, st1, er1, at1, pk1⟩ :=
    end_ready R gcG hA ht hs hpc hpx hwalk hsg hi coh fa termL side aliveLt sy hnp hmod hpcσ env S link eps
      reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  subst hbu
  obtain ⟨uses, ops, -, -, -, -, hts, -, hsh⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb nbif
  have hrt := BeamcProofs.SsaSym.Ext.exit_shape hts hsh
  have rows := S.rows _ (List.getElem?_eq_some_iff.mp hsb).1
  obtain ⟨t, low, row⟩ := term_row rows hsb (by
    intro v k c t a h
    rw [h] at hrt
    rcases hrt with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> cases h)
  have finT := arOK_down frT finE
  have finZ := arOK_down (termFr _ _ _ _ _ _ _ _ _ _ _ hterm) finT
  have env1 := at1.env
  have reach1 := at1.reach
  rw [hk] at env1 reach1
  have frS := src_sync_fr sy hwalk (fun _ h => by cases h)
  obtain ⟨linkE, vinE⟩ := ValLinkV.grow
    (BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 (by have := finE.2.1; omega))) vin link
  refine ⟨Es, arT, σ1, tr, t, envT, hlit, hnames, linkE, vinE, st1, er1, pk1, frT, finE, ?_, at1.safe,
    BeamcProofs.SsaSym.Ext.src_exit_rows X.runtime X.code X.names rows hsb low hterm env1
      (finZ.2.2 _ (List.prefix_refl _)).2.1 (by have := finT.2.1; omega)
      S.pterm reach1 nbif⟩
  exact BeamcProofs.SsaSym.Ext.step_at (by rw [at1.md, at1.pc, hk]; exact row)

theorem forall₂_denoteAll {ar : BeamcProofs.SsaSym.Arena} {E : Env} : ∀ {l : List Nat} {vals : List FullVal},
    denoteAll ar E l = some vals → List.Forall₂ (fun s v => BeamcProofs.SsaSym.denote ar E s = some v) l vals
  | [], _, h => by
    simp only [denoteAll, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact .nil
  | a :: l, _, h => by
    simp only [denoteAll, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    exact .cons hv (forall₂_denoteAll hvs)

/-- **At a `Return` end the source returns.** Its step gives back `vals`, what the walk's exit nodes `vs` denote where
`exit_ok` reads them. -/
theorem src_return {X : CutCtx World} {arT arE : BeamcCore.Opt.ssa_sym.sym.Arena} (fr : Fr arT arE) (fin : ArOK arE)
    {Es : Env} {σ1 : State World} {t : FullSsa.Term}
    (hstep : FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1) {vs : alloc.vec.Vec Std.U32}
    (sound : BeamcProofs.SsaSym.TermSound X.runtime X.code σ1 X.f X.base X.entry (absArena arT) Es
      (absTermSym (.Return vs)) t) :
    ∃ vals, List.Forall₂ (fun s v => BeamcProofs.SsaSym.denote (absArena arE) Es s = some v)
        (vs.val.map (·.val)) vals ∧
      FullSsa.step X.runtime X.code σ1 = returnValues σ1 vals := by
  have ns := BeamcProofs.SsaSym.Ext.safeFrom_now safe
  unfold BeamcProofs.SsaSym.TermSound at sound
  simp only [absTermSym] at sound
  cases hd : denoteAll (absArena arT) Es (vs.val.map (·.val)) with
  | none => rw [hd] at sound; exact absurd (hstep.trans sound) ns
  | some vals =>
    rw [hd] at sound
    refine ⟨vals, ?_, hstep.trans sound⟩
    have pre := fr.2 fin.1 (by have := fin.2.1; omega)
    refine (forall₂_denoteAll hd).imp fun s v h => ?_
    exact (BeamcProofs.SsaSym.denote_prefix Es pre s (BeamcProofs.SsaSym.Ext.denote_lt h)).trans h

end BeamcProofs.CertCheck.CutWalk
