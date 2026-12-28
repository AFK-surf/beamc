import BeamcProofs.CertCheck.EndReady
import BeamcProofs.CertCheck.LeftAt
import BeamcProofs.SsaSym.Typed

/-!
# The source at a path's exit (CUT-P-ENDS; LV)

At the target step that raises the walk's `End`, with the source in the function (no tail BIF waits, `LeftAt`), the
source runs with no observable event to the terminator the accepted src walk ends at (`EndReady.end_ready`), and:

* `src_end`: what both an exit and a raise say of the source there (`SrcAtEnd`);
* `src_exit`: the walk's exit `ts` is what `exit_ok` compares with the segment's end, and its nodes say what the
  terminator does there (`SrcWalk.src_exit_rows`, `TermSound`);
* `src_return`: at a `Return` end the source's step returns the values its nodes denote;
* `src_raise`: at a `Raise` end the terminator throws, with the value the reason node denotes, a term.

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
  obtain ⟨_, _, ⟨he, -, -, rfl, -⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ | ov := sy
  rotate_right
  · obtain ⟨_, _, -, -, -, har, -⟩ := src_over_end ov hwalk nb
    exact har ▸ Fr.refl arS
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

/-- Each node denotes, if anything, a value of its operand's type. -/
def NodesTyped (f : BeamcCore.Opt.ssa.SsaFunction) (Es : Env) (A : BeamcProofs.SsaSym.Arena)
    (us : List BeamcCore.Opt.ssa.ValId) (ss : List Nat) : Prop :=
  List.Forall₂ (fun u s => ∀ t v, BeamcProofs.SsaSym.TyIs f u t → BeamcProofs.SsaSym.denote A Es s = some v →
    BeamcProofs.SsaSym.LaneValue t v) us ss

/-- **What the exit's nodes are**: the terminator the walk ended at is the `Return`, the direct `TailCall` or the
`Unreachable` that `ts` says, and each operand's node denotes a value of the operand's type. `Q`: what else is known
of the terminator (`src_exit`: it is the row the source stands at). -/
def ExitTyped (f : BeamcCore.Opt.ssa.SsaFunction) (Es : Env) (A : BeamcProofs.SsaSym.Arena)
    (Q : BeamcCore.Opt.ssa.SsaTerm → Prop) (ts : ssa_sym.ssa.TermSym) : Prop :=
  ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock), f.blocks.val[b]? = some sb ∧ Q sb.term ∧
    ((∃ us ss, sb.term = .Return us ∧ ts = .Return ss ∧ NodesTyped f Es A us.val (ss.val.map (·.val))) ∨
      (∃ c us ss, sb.term = .TailCallDirect c us ∧ ts = .TailCall c ss ∧
        NodesTyped f Es A us.val (ss.val.map (·.val))) ∨
      sb.term = .Unreachable ∧ ts = .Unreachable)

theorem valTypeCode_inj {t t' : BeamcCore.Opt.ssa.ValType}
    (h : BeamcProofs.SsaSym.valTypeCode t = BeamcProofs.SsaSym.valTypeCode t') : t = t' := by
  cases t <;> cases t' <;> first | rfl | exact absurd h (by decide)

/-- An accepted `Exit`'s nodes are typed (`syms_lanes`, `denote_laneValue`). -/
theorem exitTyped_of {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize}
    {arm : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {ts : ssa_sym.ssa.TermSym} {Es : Env} {blk : BeamcCore.Opt.ssa.SsaBlock} (hb : f.blocks.val[b.val]? = some blk)
    (term : certcheck_mach.path_check.src_term ar f px ps b arm w = ok (.Exit ts, ar', ps', w'))
    {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile} {pos : Nat × Nat}
    (env : BeamcProofs.SsaSym.Ext.EnvDenote (absArena ar) Es f entry ps regs pos)
    (bound : (absArena ar').length < NONE) (nbif : ¬ BeamcProofs.SsaSym.Ext.LeftTerm blk.term) (envT : EnvTyped f Es)
    (tyA : BeamcProofs.SsaSym.TypedOps f (absArena ar')) {Q : BeamcCore.Opt.ssa.SsaTerm → Prop} (q : Q blk.term) :
    ExitTyped f Es (absArena ar') Q ts := by
  obtain ⟨uses, ops, hu, hs, nov1, hn, hts, -, hsh⟩ := BeamcProofs.SsaSym.Ext.src_term_exit term hb nbif
  have hrt := BeamcProofs.SsaSym.Ext.exit_shape hts hsh
  have huses := BeamcProofs.SsaSym.Ext.term_uses_rt hrt hu
  obtain ⟨-, hlen, lanes⟩ := BeamcProofs.SsaSym.Ext.syms_lanes hs nov1 bound hn
    (fun v j hv ne => (env.1 v j hv ne).1) env.2.2.2.1
    (fun ins d n hr => BeamcProofs.SsaSym.Ext.dstSafe f ins [] d _ (.inl (BeamcProofs.SsaSym.Ext.const_recipe hr [])))
  have ed : (alloc.vec.Vec.deref uses).val = uses.val := by simp [alloc.vec.Vec.deref]
  have eo : (alloc.vec.Vec.deref ops).val = ops.val := by simp [alloc.vec.Vec.deref]
  rw [ed, huses] at hlen lanes
  have teq := BeamcProofs.SsaSym.Ext.term_sym_eq hts
  rw [eo] at teq
  have typed : ∀ us : List BeamcCore.Opt.ssa.ValId, BeamcProofs.SsaSym.termOperands blk.term = us →
      NodesTyped f Es (absArena ar') us (BeamcProofs.SsaSym.take (ops.val.map (·.val)) 0 us.length) := by
    rintro us rfl
    unfold NodesTyped BeamcProofs.SsaSym.take
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun j h1 h2 t v ht hv => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, Nat.zero_add] at ht hv
    have hl := lanes j _ (List.getElem?_eq_getElem h1)
    unfold BeamcProofs.SsaSym.TyIs at ht
    unfold BeamcProofs.SsaSym.valType at hl
    rw [ht] at hl
    cases hln : BeamcProofs.SsaSym.laneOf f (absArena ar') (BeamcProofs.SsaSym.arg (ops.val.map (·.val)) j) with
    | none => rw [hln] at hl; simp at hl
    | some t' =>
      rw [hln] at hl
      obtain rfl := valTypeCode_inj (by simpa using hl)
      exact BeamcProofs.SsaSym.denote_laneValue envT tyA _ _ _ hln hv
  refine ⟨b.val, blk, hb, q, ?_⟩
  rcases hrt with ⟨us, h⟩ | ⟨c, us, h⟩ | h <;> rw [h] at teq typed
  · have ty := typed us.val rfl
    simp only [BeamcProofs.SsaSym.termSym] at teq
    cases ts <;> simp only [absTermSym, reduceCtorEq, BeamcProofs.SsaSym.TermSym.ret.injEq] at teq
    rename_i ss
    exact .inl ⟨us, ss, h, rfl, by rw [teq]; exact ty⟩
  · have ty := typed us.val rfl
    simp only [BeamcProofs.SsaSym.termSym] at teq
    cases ts <;> simp only [absTermSym, reduceCtorEq, BeamcProofs.SsaSym.TermSym.tailCall.injEq] at teq
    rename_i c' ss
    obtain rfl : c' = c := UScalar.eq_of_val_eq teq.1
    exact .inr (.inl ⟨c', us, ss, h, rfl, by rw [teq.2]; exact ty⟩)
  · simp only [BeamcProofs.SsaSym.termSym] at teq
    cases ts <;> simp only [absTermSym, reduceCtorEq] at teq
    exact .inr (.inr ⟨h, rfl⟩)

/-- **The source where its walk leaves the function**, with `fo` (an exit or a raise): it has run from `σs` to `σ1`,
its block's terminator, the lowered `t`. `arT` is the arena that terminator was read in, `arE` the walk's last. -/
structure SrcAtEnd (X : CutCtx World) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal))
    (px : BeamcCore.Opt.certfmt.PathExt) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psE : certcheck_mach.path_check.P)
    (fo : certcheck_mach.path_check.SrcOut) (Es : Env) (arT : BeamcCore.Opt.ssa_sym.sym.Arena) (σs σ1 : State World)
    (tr : BeamcProofs.Spec.Trace) (bu : Std.Usize) (sb : BeamcCore.Opt.ssa.SsaBlock) (t : FullSsa.Term) : Prop where
  envT : EnvTyped X.f Es
  lit : Es.literal = X.link.literal
  names : X.SrcNames Es
  link : ValLinkV arE arE vn Es
  vin : VnIn arE vn
  noDead : ∀ i u t v, arE.nodes.val[i]? = some (.Val u) → vn i = some (t, v) →
    BeamcProofs.RouteB.Cut.Word.DeadRaw arE Es i t v →
    (BeamcProofs.SsaSym.Ext.envOf psE)[u.val]? ≠ some i ∧ psE.readable.val[u.val]? ≠ some true
  run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1
  er : BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = []
  pk : BeamcProofs.SsaSym.Ext.ProcKeep σs σ1
  fr : Fr arT arE
  fin : ArOK X.linked arE
  block : X.f.blocks.val[bu.val]? = some sb
  nbif : ¬ BeamcProofs.SsaSym.Ext.LeftTerm sb.term
  md : σ1.currentModule = X.m
  low : BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt X.f X.base X.entry sb.term X.link = some t
  row : (X.code.blocks σ1.currentModule)[σ1.frame.point.pc]? = some (.control t)
  safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1
  stat : Statics X Es
  reach : BeamcProofs.Opt.Extracted.Sroa.PReach X.f (bu.val, sb.instrs.val.length)
  typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arT)
  term : ∃ ar ps arm w ps' w', certcheck_mach.path_check.src_term ar X.f px ps bu arm w = ok (fo, arT, ps', w') ∧
    BeamcProofs.SsaSym.Ext.EnvDenote (absArena ar) Es X.f X.entry ps σ1.frame.regs
      (bu.val, sb.instrs.val.length) ∧ (absArena ar).WF

/-- **The source at the end of an accepted path that leaves the function.** -/
theorem src_end (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1))
    (al : AliveIn y.1 psT y.2.1.epoch) {rv : Std.U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val rv)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {fo : certcheck_mach.path_check.SrcOut} (nb : ∀ e, fo ≠ .Bad e) (nedge : ∀ t a, fo ≠ .Edge t a)
    {arS0 arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpx : pi.val < X.cert.paths.val.length)
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE)) :
    ∃ Es arT σ1 tr bu sb t, SrcAtEnd X vn X.cert.paths.val[pi.val] arE psE fo Es arT σs σ1 tr bu sb t := by
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
    ⟨link, vin⟩, hnd, -, eps, reach, safe⟩ | hleft
  swap
  · exact absurd hleft (srcPart_noLeft nl hs)
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) rfl al (List.prefix_refl _) hlit hnames
  obtain ⟨b', sb, bu, z, σ1, tr, hbu, hsb, ⟨hk, nbif, arm, arT, ps', w', hterm, frT, hpsE_env, hpsE_read⟩, finE, st1, er1, at1, pk1, hreadSub⟩ :=
    end_ready R gcG hA ht nb nedge hs hpc hpx hwalk hsg hi coh fa termL side aliveLt sy hnp hmod hpcσ env S link eps
      reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
  subst hbu
  have rows := S.rows _ (List.getElem?_eq_some_iff.mp hsb).1
  obtain ⟨t, low, row⟩ := term_row rows hsb (by
    intro v k c t a h
    cases fo with
    | Bad e => exact nb e rfl
    | Edge t a => exact nedge t a rfl
    | Raise c r =>
      obtain ⟨_, _, _, h', -⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb
      rw [h] at h'
      cases h'
    | Exit ts =>
      obtain ⟨uses, ops, -, -, -, -, hts, -, hsh⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb nbif
      have hrt := BeamcProofs.SsaSym.Ext.exit_shape hts hsh
      rw [h] at hrt
      rcases hrt with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> cases h)
  have finT := arOK_down frT finE
  have finZ := arOK_down (termFr _ _ _ _ _ _ _ _ _ _ _ hterm) finT
  have env1 := at1.env
  have reach1 := at1.reach
  rw [hk] at env1 reach1
  have frS := src_sync_fr sy hwalk nb
  obtain ⟨linkE, vinE⟩ := ValLinkV.grow
    (BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 (by have := finE.2.1; omega))) vin link
  have hps_eq : psE.env = z.2.1.env ∧ psE.readable = z.2.1.readable := by
    have hpt : ps' = z.2.1 := by
      cases fo with
      | Bad e => exact absurd rfl (nb e)
      | Edge t a => exact absurd rfl (nedge t a)
      | Raise c r =>
        obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := BeamcProofs.SsaSym.Ext.src_term_raise hterm hsb
        exact h
      | Exit ts =>
        obtain ⟨_, _, -, -, -, -, -, h, -⟩ := BeamcProofs.SsaSym.Ext.src_term_exit hterm hsb nbif
        exact h
    exact ⟨hpsE_env.symm.trans (congrArg (·.env) hpt), hpsE_read.symm.trans (congrArg (·.readable) hpt)⟩
  have hndE : ∀ i u t v, arE.nodes.val[i]? = some (.Val u) → vn i = some (t, v) →
      BeamcProofs.RouteB.Cut.Word.DeadRaw arE Es i t v →
      (BeamcProofs.SsaSym.Ext.envOf psE)[u.val]? ≠ some i ∧ psE.readable.val[u.val]? ≠ some true := by
    intro i u t v hu hv hd
    have hi : i < arS.nodes.val.length := vin i _ hv
    have pre := BeamcProofs.SsaSym.Ext.ext_prefix (frS.2 finE.1 (by have := finE.2.1; omega))
    have hd0 : BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v := by
      obtain ⟨ht', hw', ⟨u', hu', hnl⟩ | ⟨k', hk', hfn⟩⟩ := hd
      · have hpx' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
        rw [hpx'] at hu'
        exact ⟨ht', hw', .inl ⟨u', Option.some.inj hu' ▸ List.getElem?_eq_getElem hi, hnl⟩⟩
      · have hpx' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
        rw [hpx'] at hk'
        exact ⟨ht', hw', .inr ⟨k', Option.some.inj hk' ▸ List.getElem?_eq_getElem hi, hfn⟩⟩
    have h0 := (hnd i t v hd0 hv).2 u (by
      have hpx' := BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hi)
      rw [hpx'] at hu
      exact Option.some.inj hu ▸ List.getElem?_eq_getElem hi)
    simp only [BeamcProofs.SsaSym.Ext.envOf, hps_eq.1, hps_eq.2]
    refine ⟨fun he => ?_, fun hr => h0.2 (hreadSub u.val hr)⟩
    have hne : i ≠ BeamcProofs.SsaSym.NONE := by
      have : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
      have hlen : (absArena arE).length = arE.nodes.val.length := List.length_map _
      have hle := pre.length_le
      have hfin := finE.2.1
      omega
    have hiz : i < z.1.nodes.val.length := by
      have h := (env1.1 u i he hne).1
      simpa [absArena] using h
    have preTE := BeamcProofs.SsaSym.Ext.ext_prefix (frT.2 finE.1 (by have := finE.2.1; omega))
    have preZT := BeamcProofs.SsaSym.Ext.ext_prefix ((termFr _ _ _ _ _ _ _ _ _ _ _ hterm).2 finT.1 (by have := finT.2.1; omega))
    have preZE := preZT.trans preTE
    have hreg := (env1.1 u i he hne).2
    obtain ⟨x, hx⟩ := env1.2.2.2.2 u i he hne
    obtain ⟨y, hy⟩ := BeamcProofs.SsaSym.Ext.RegIs.some hreg hx
    exact deadRaw_not_denote (by
      obtain ⟨ht', hw', ⟨u', hu', hnl⟩ | ⟨k', hk', hfn⟩⟩ := hd
      · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? preZE (List.getElem?_eq_getElem hiz)
        rw [this] at hu'
        exact ⟨ht', hw', .inl ⟨u', Option.some.inj hu' ▸ List.getElem?_eq_getElem hiz, hnl⟩⟩
      · have := BeamcProofs.CertCheck.AddSound.prefix_getElem? preZE (List.getElem?_eq_getElem hiz)
        rw [this] at hk'
        exact ⟨ht', hw', .inr ⟨k', Option.some.inj hk' ▸ List.getElem?_eq_getElem hiz, hfn⟩⟩) hy
  exact ⟨Es, arT, σ1, tr, bu, sb, t,
    { envT := envT, lit := hlit, names := hnames, link := linkE, vin := vinE, noDead := hndE, run := st1, er := er1, pk := pk1,
      fr := frT, fin := finE, block := hsb, nbif := nbif, md := at1.md, low := low,
      row := by rw [at1.md, at1.pc, hk]; exact row
      safe := at1.safe, stat := S, reach := reach1,
      typed := (PathGrows.endFacts_down frT (end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk)).2.2.1,
      term := ⟨_, _, _, _, _, _, hterm, env1, (finZ.2.2 _ (List.prefix_refl _)).2.1.1⟩ }⟩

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
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits (y.1, y.2.1))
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
      (∀ i u t v, arE.nodes.val[i]? = some (.Val u) → vn i = some (t, v) →
        BeamcProofs.RouteB.Cut.Word.DeadRaw arE Es i t v →
        (BeamcProofs.SsaSym.Ext.envOf psE)[u.val]? ≠ some i ∧ psE.readable.val[u.val]? ≠ some true) ∧
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 ∧
      Fr arT arE ∧ ArOK X.linked arE ∧
      FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      BeamcProofs.SsaSym.TermSound X.runtime X.code σ1 X.f X.base X.entry (absArena arT) Es (absTermSym ts) t ∧
      ExitTyped X.f Es (absArena arT) (fun s => σ1.currentModule = X.m ∧
        BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt X.f X.base X.entry s X.link = some t) ts := by
  obtain ⟨Es, arT, σ1, tr, bu, sb, t, A⟩ := src_end R gcG hA ht hpc hsg hi coh al src nl fa lk lf termL stat
    (fun _ h => by cases h) (fun _ _ h => by cases h) hs hpx hwalk
  obtain ⟨arZ, ps, arm, w, ps', w', hterm, env1, wfZ⟩ := A.term
  have bd : (absArena arT).length < NONE := by have := (arOK_down A.fr A.fin).2.1; omega
  exact ⟨Es, arT, σ1, tr, t, A.envT, A.lit, A.names, A.link, A.vin, A.noDead, A.run, A.er, A.pk, A.fr, A.fin,
    BeamcProofs.SsaSym.Ext.step_at A.row, A.safe,
    BeamcProofs.SsaSym.Ext.src_exit_rows X.runtime X.code X.names
      (A.stat.rows _ (List.getElem?_eq_some_iff.mp A.block).1) A.block A.low hterm env1 wfZ bd A.stat.pterm A.reach
      A.nbif A.stat.raw, exitTyped_of A.block hterm env1 bd A.nbif A.envT A.typed ⟨A.md, A.low⟩⟩

/-- **The source at the raise of an accepted path.** Its terminator throws the class the code `cl` names, with the value
the walk's reason node denotes and no stacktrace. -/
theorem src_raise {X : CutCtx World} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {px : BeamcCore.Opt.certfmt.PathExt} {arE arT : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psE : certcheck_mach.path_check.P} {cl : Std.U64} {r : Std.U32}
    {Es : Env} {σs σ1 : State World} {tr : BeamcProofs.Spec.Trace} {bu : Std.Usize}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {t : FullSsa.Term}
    (A : SrcAtEnd X vn px arE psE (.Raise cl r) Es arT σs σ1 tr bu sb t) {sigs : BeamcProofs.SsaSym.Sigs}
    (wf : BeamcProofs.SsaSym.WfTyped sigs X.f) :
    ∃ (cls : ExcClass) (o : FullSsa.Operand) (x : FullVal),
      BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionClass cl = some cls ∧
      (X.code.blocks σ1.currentModule)[σ1.frame.point.pc]? =
        some (.control (.throwException cls o (.constant .nil))) ∧
      o.read σ1.frame.regs = some x ∧ BeamcProofs.SsaSym.denote (absArena arT) Es r.val = some x ∧
      valLane x = .Term := by
  obtain ⟨arZ, ps, arm, w, ps', w', hterm, env1, wfZ⟩ := A.term
  have bd : (absArena arT).length < NONE := by have := (arOK_down A.fr A.fin).2.1; omega
  obtain ⟨-, reason, cls, hrt, hcls, rfl, den, -, -⟩ := BeamcProofs.SsaSym.Ext.src_raise_sound A.block A.low hterm env1
    wfZ bd A.stat.pterm A.reach A.stat.raw
  have hrow := BeamcProofs.SsaSym.Ext.step_at (runtime := X.runtime) A.row
  -- the reason is defined, or the source would be stuck
  obtain ⟨x, hx⟩ : ∃ x, (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry reason).read σ1.frame.regs =
      some x := by
    cases h : (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand X.entry reason).read σ1.frame.regs with
    | some x => exact ⟨x, rfl⟩
    | none =>
      refine absurd (hrow.trans ?_) (BeamcProofs.SsaSym.Ext.safeFrom_now A.safe)
      simp [FullSsa.exec, FullSsa.execTerm, h]
  have hd : BeamcProofs.SsaSym.denote (absArena arT) Es r.val = some x := den.trans hx
  refine ⟨cls, _, x, hcls, A.row, hx, hd, ?_⟩
  -- the reason's node is of the operand's lane, a term
  obtain ⟨reason', uses, ops, hrt', hu, hsy, nov1, hn, hops, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_term_raise hterm A.block
  rw [hrt] at hrt'
  cases hrt'
  have huses : uses.val = [reason] := by
    rw [hrt] at hu
    change BeamcCore.Opt.ssa.verify.term_uses _ _ = _ at hu
    unfold BeamcCore.Opt.ssa.verify.term_uses at hu
    simpa [alloc.vec.Vec.new] using BeamcProofs.Ssa.push_ok _ _ _ hu
  obtain ⟨-, -, lanes⟩ := BeamcProofs.SsaSym.Ext.syms_lanes hsy nov1 bd hn
    (fun v j hv ne => (env1.1 v j hv ne).1) env1.2.2.2.1
    (fun ins d n hr => BeamcProofs.SsaSym.Ext.dstSafe X.f ins [] d _ (.inl (BeamcProofs.SsaSym.Ext.const_recipe hr [])))
  have ed : (alloc.vec.Vec.deref uses).val = uses.val := by simp [alloc.vec.Vec.deref]
  rw [ed, huses, hops] at lanes
  have ty : BeamcProofs.SsaSym.TyIs X.f reason .Term := by
    have h := (wf.2 bu.val sb A.block).2
    rw [hrt] at h
    exact h
  have hl := lanes 0 reason rfl
  unfold BeamcProofs.SsaSym.TyIs at ty
  unfold BeamcProofs.SsaSym.valType at hl
  rw [ty] at hl
  have ea : BeamcProofs.SsaSym.arg ([r].map (·.val)) 0 = r.val := rfl
  rw [ea] at hl
  cases hln : BeamcProofs.SsaSym.laneOf X.f (absArena arT) r.val with
  | none => rw [hln] at hl; simp at hl
  | some t' =>
    rw [hln] at hl
    obtain rfl := valTypeCode_inj (by simpa using hl)
    exact (BeamcProofs.SsaSym.denote_laneValue A.envT A.typed _ _ _ hln hd).1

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

/-- **At a `Return` end the source returns.** Its step gives back `vals`, what the walk's exit nodes `vs` denote. -/
theorem src_return {X : CutCtx World} {arT : BeamcCore.Opt.ssa_sym.sym.Arena} {Es : Env} {σ1 : State World}
    {t : FullSsa.Term} (hstep : FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t)
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1) {vs : alloc.vec.Vec Std.U32}
    (sound : BeamcProofs.SsaSym.TermSound X.runtime X.code σ1 X.f X.base X.entry (absArena arT) Es
      (absTermSym (.Return vs)) t) :
    ∃ vals, List.Forall₂ (fun s v => BeamcProofs.SsaSym.denote (absArena arT) Es s = some v)
        (vs.val.map (·.val)) vals ∧
      FullSsa.step X.runtime X.code σ1 = returnValues σ1 vals := by
  have ns := BeamcProofs.SsaSym.Ext.safeFrom_now safe
  unfold BeamcProofs.SsaSym.TermSound at sound
  simp only [absTermSym] at sound
  cases hd : denoteAll (absArena arT) Es (vs.val.map (·.val)) with
  | none => rw [hd] at sound; exact absurd (hstep.trans sound) ns
  | some vals =>
    rw [hd] at sound
    exact ⟨vals, forall₂_denoteAll hd, hstep.trans sound⟩

end BeamcProofs.CertCheck.CutWalk
