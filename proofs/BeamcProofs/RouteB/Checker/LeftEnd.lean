import BeamcProofs.CertCheck.LeftStep
import BeamcProofs.CertCheck.SegEnds
import BeamcProofs.RouteB.Checker.EmptyEnd

/-!
# After a tail BIF a path ends in its return (TAIL-BIF-LAST; LV)

While the source waits at a tail BIF's row (`LeftAll`) the target has only its frame's exit left: `left_ret`, the next
piece end of every listed path is a `.ret`. The whole program lists the pieces that start there only so (`lefts`).
What excludes each other ending of a piece:

* **a call, a runtime call**: a paired barrier, and the tail BIF's was the last one the accepted run records
  (`left_total`: the accepted source walk ends at its terminator with every pair consumed; `left_noBarrier`);
* **another cut, a raise, a tail call**: the last step's segment end, which the acceptance checks against the source
  walk's exit, a `Return` (`left_tgtEnd`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegEnds

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace (uncurry_eq)

/-- **`end_of` answers only at a step with an entry.** -/
theorem end_of_mem {s : opt_verify.seg.Segment} {j : U32} {e : opt_verify.seg.SegEnd}
    (h : certcheck_mach.end_of s j = ok (some e)) : ∃ e1, (j, e1) ∈ s.ends.val := by
  by_contra no
  have hlen : (alloc.vec.Vec.len s.ends).val = s.ends.val.length := by simp
  have main : ∀ (n : Nat) (i : Usize), s.ends.val.length - i.val = n →
      loop (fun (x : Option opt_verify.seg.SegEnd × Usize) =>
        certcheck_mach.end_of_loop.body s j x.1 x.2) (none, i) = ok none := by
    intro n
    induction n with
    | zero =>
      intro i hn
      rw [loop.eq_1]
      have hge : ¬ i < alloc.vec.Vec.len s.ends := by
        intro hc
        have : i.val < (alloc.vec.Vec.len s.ends).val := hc
        omega
      have hb : certcheck_mach.end_of_loop.body s j none i = ok (done none) := by
        unfold certcheck_mach.end_of_loop.body
        try simp only
        rw [if_neg hge]
      simp only [hb, bind_ok]
    | succ n ih =>
      intro i hn
      have hi : i.val < s.ends.val.length := by omega
      have hlt : i < alloc.vec.Vec.len s.ends := by
        show i.val < (alloc.vec.Vec.len s.ends).val
        omega
      obtain ⟨i', hi', hv⟩ := next_index (n := alloc.vec.Vec.len s.ends) hlt
      have hb : certcheck_mach.end_of_loop.body s j none i = ok (cont (none, i')) := by
        unfold certcheck_mach.end_of_loop.body
        try simp only
        obtain ⟨⟨y1, y2⟩, hy⟩ : ∃ y, s.ends.val[i.val] = y := ⟨_, rfl⟩
        have hget := (vec_get s.ends i hi).trans (congrArg Result.ok hy)
        rw [if_pos hlt, hget, bind_ok]
        have hne : y1 ≠ j := fun h1 => no ⟨y2, h1 ▸ hy ▸ List.getElem_mem hi⟩
        simp only [uncurry_eq, if_neg hne, bind_ok, hi']
      rw [loop.eq_1]
      simp only [hb, bind_ok]
      exact ih i' (by omega)
  have := (main _ 0#usize rfl).symm.trans h
  simp at this

end BeamcProofs.CertCheck.SegEnds

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutEndLabel (avoid_elim)
open BeamcProofs.RouteB.Checker.Walk (WState Iter iter_running)
open BeamcProofs.SsaSym.Ext (Log absTermSym src_term_left src_term_pair)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The segment end of a `Return` exit -/

/-- `exit_ok` pairs the source's `Return` with the segment end `Return` only. -/
theorem exit_ok_return {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {rs : alloc.vec.Vec Std.U32} {e : opt_verify.seg.SegEnd} {w w' : Std.U64}
    (h : certcheck_mach.path_check.exit_ok ar ps (.Return rs) e w = ok (opt_verify.VALID, ar', w')) :
    ∃ vs, e = .Return vs := by
  have ne : certcheck.CC_END ≠ opt_verify.VALID := BeamcProofs.CertCheck.PathRank.valid_ne_end.symm
  unfold certcheck_mach.path_check.exit_ok at h
  cases e with
  | Return vs => exact ⟨vs, rfl⟩
  | _ => (simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, Result.ok.injEq,
      Prod.mk.injEq] at h; exact absurd h.1 ne)

/-- A `Return` end (every constructor listed, so `simp` reduces it). -/
@[simp] def segRet : opt_verify.seg.SegEnd → Bool
  | .Edge _ _ => false
  | .Return _ => true
  | .TailCall _ _ _ => false
  | .Raise _ _ => false
  | .Unreachable => false

@[simp] def isRet : Option opt_verify.seg.SegEnd → Bool
  | some e => segRet e
  | none => false

/-- `resolve_end` gives a `Return` end only from a `Return` end. -/
theorem resolveEnd_return {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st1 : certcheck_mach.MState}
    {e : opt_verify.seg.SegEnd} {vs : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.resolve_end ar st e = ok (some (.Return vs), ar1, st1)) : ∃ v0, e = .Return v0 := by
  cases e
  case Return v0 => exact ⟨v0, rfl⟩
  all_goals
    refine (avoid_elim (bad := fun y : Option opt_verify.seg.SegEnd × BeamcCore.Opt.ssa_sym.sym.Arena ×
        certcheck_mach.MState => isRet y.1 = true) ?_ h rfl).elim
    unfold certcheck_mach.resolve_end
    avoid_tac

/-! ## The tail BIF's barrier is the accepted run's last -/

variable {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}

/-- **A path with a tail BIF ends in a `Return`, and its barrier is the last of the run's `n`.** -/
theorem left_end {c n : Nat} (hA : Accepted X pi ci ar0 w0) (L : LeftAt X c pi ci ar0 w0 n) :
    (∃ vs, TgtEnd X pi ci ar0 w0 (.Return vs)) ∧
      ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → psS0.next_bar.val = psS0.next_pair.val →
        psS0.bars.val.length = n := by
  obtain ⟨arS0, psS0, wS0, hs', b2, sb2, arZ, psZ, hb2, hbif, sy2, hn, hne⟩ := L
  obtain ⟨hpc, hpx, _, _, _, fo, arE, psE, wE, e, hs, hwalk, hte, hep, -⟩ := src_walk_end hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
  obtain ⟨_, _, _, _, _, fo', arE', psE', wE', hs2, hwalk', hbad, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs2
  rw [hwalk] at hwalk'
  simp only [Result.ok.injEq, Prod.mk.injEq] at hwalk'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hwalk'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨hbarE, -⟩ := hall nb
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb (hne hpc)
  obtain ⟨x2, sb, bu, fr, z2, c2, r2, -, rfl, hk⟩ := row_of_sync sy2 hpc hpx (hne hpc) chE last nb
  obtain rfl : sb2 = sb := Option.some.inj (hb2.symm.trans r2.hsb)
  obtain ⟨arm, ts, ar', ps1, w', hst, -, e2, e3, e4, -⟩ := walk_end_tail (rtg_to_last c2 chE last) last nb r2 hk hbif
  simp only at e2 e3 e4
  subst e4
  have hsb : X.f.blocks.val[bu.val]? = some sb2 := by rw [r2.hbu]; exact r2.hsb
  obtain ⟨_, _, _, _, _, r, hpb, -, hts, -⟩ := src_term_left hst hsb hbif
  have hp1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
  refine ⟨?_, fun arS psS wS hsS h0 => ?_⟩
  · obtain ⟨rs, rfl⟩ : ∃ rs, ts = .Return rs := by
      cases ts <;> simp only [absTermSym, reduceCtorEq, BeamcProofs.SsaSym.TermSym.ret.injEq] at hts
      exact ⟨_, rfl⟩
    obtain ⟨_, _, hex, -⟩ := hep
    obtain ⟨vs, rfl⟩ := exit_ok_return hex
    exact ⟨vs, hte⟩
  · obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hsS
    obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs (.inl sy2) h0 (fun hpc he => absurd he (hne hpc))
    obtain ⟨hq2, lg⟩ : ps1.next_bar.val = z2.2.1.next_bar.val + 1 ∧ Log ps1 = Log z2.2.1 := by
      rcases src_term_pair hst hsb (fun e h => by cases h) with h | ⟨-, b, c, -⟩
      · have := congrArg UScalar.val (kept_pair h)
        omega
      · exact ⟨b, congrArg (·.1.1) c⟩
    have hb : psE.bars = psS.bars := e3.trans (congrArg (·.1) (lg.trans logZ))
    have h1 : psE.next_bar.val = psE.bars.val.length := by rw [hbarE]; rfl
    rw [e2] at h1
    rw [← hb]
    omega

/-- **The walk from a running state to a later one.** -/
theorem walkRun_from {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {cfg : SmfCtx} {x0 y : WState}
    {ps0 ps : certcheck_mach.path_check.P} {q0 q : SmfState} {i : Nat} (h0 : x0.2.2.2.2 = true)
    (w : WalkRun s ch cfg x0 ps0 q0 i y ps q)
    (hy : y.2.2.2.2 = true) : ∀ (j : Nat) (y' : WState) (ps' : certcheck_mach.path_check.P) (q' : SmfState),
      WalkRun s ch cfg x0 ps0 q0 (i + j) y' ps' q' → y'.2.2.2.2 = true →
      Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s ch cfg) (y, ps, q) (y', ps', q') := by
  intro j
  induction j with
  | zero =>
    intro y' ps' q' w' hy'
    obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 _ _ _ _ _ _ _ w w' hy hy'
    exact .refl
  | succ j ih =>
    intro y' ps' q' w' hy'
    rcases WalkRun.succ_inv h0 w' with
      ⟨z, hz, hi⟩ | ⟨z, ar, st, cur, ev, p, qu, hz, hi, ar2, st2, st3, cur2, ht, hsmf, rfl⟩
    · exact (ih z ps' q' hz (iter_running hi)).tail (.iter hi)
    · exact ((ih z p qu hz (iter_running hi)).tail (.iter hi)).tail (.event ht hsmf)

/-- **After a tail BIF's barrier the run makes no other.** -/
theorem left_noBarrier (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {c : Nat} (hA : Accepted X pi ci ar0 w0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length) {i j : Nat}
    {y y' : WState} {psT psT' : certcheck_mach.path_check.P} {lits lits' : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (L : LeftAt X c pi ci ar0 w0 psT.bars.val.length) (ht' : TgtAt X pi ci ar0 w0 (i + j) y' psT' lits')
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y'
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT' cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : False := by
  have hpx : pi.val < X.cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := ht; exact hpx
  obtain ⟨x0, ps0, q0, qy, qy', h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hpx hsg ht ht'
  obtain ⟨C, hC⟩ := bars_grow R (walkRun_from h0 w hy j y' psT' qy' w' (iter_running hi))
  replace hC : psT'.bars.val = psT.bars.val ++ C := hC
  obtain ⟨arS0, psS0, wS0, hs, -⟩ := id L
  obtain ⟨-, -, -, hnb, ⟨_, hbar⟩, -⟩ := barrier_epochs R gcG ht' (iter_running hi) hs hpc hsg hi hte
  have h1 := (List.getElem?_eq_some_iff.mp hbar).1
  rw [(left_end hA L).2 _ _ _ hs hnb, hC, List.length_append] at h1
  omega

end BeamcProofs.CertCheck.CutWalk

namespace BeamcProofs.RouteB.Checker.LeftEnd

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArmsReach (ArmRun)
open BeamcProofs.CertCheck.CallMove (tgtAt_prev)
open BeamcProofs.CertCheck.CutShape (barrierAt choiceAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.EmptyCall (SegsOk)
open BeamcProofs.RouteB.Checker.EmptyEnd
open BeamcProofs.RouteB.Checker.WalkPos
open BeamcProofs.Spec FullMachine

variable {World : Type} {P : WProg World}

/-- **The step kind at a `Return` entry.** -/
theorem kind_ret {s : opt_verify.seg.Segment} {st : U32} (hs : s.ends.val.Pairwise (fun a b => a.1.val < b.1.val))
    {a : opt_verify.seg.SymStep} (ha : s.steps.val[st.val]? = some a) (hE : a.kind = .End) {vs : alloc.vec.Vec U32}
    (he : certcheck_mach.end_of s st = ok (some (.Return vs))) : kindOfStep s st.val = .ret := by
  obtain ⟨e1, hm⟩ := BeamcProofs.CertCheck.SegEnds.end_of_mem he
  unfold kindOfStep
  rw [ha]
  simp only [hE]
  cases hf : s.ends.val.reverse.find? (fun x => x.1.val = st.val) with
  | none =>
    have := List.find?_eq_none.mp hf (st, e1) (List.mem_reverse.mpr hm)
    simp at this
  | some x =>
    obtain ⟨v, e⟩ := x
    have hv : v = st := UScalar.eq_of_val_eq (by simpa using List.find?_some hf)
    subst hv
    have h := BeamcProofs.CertCheck.SegEnds.end_of_entry (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)) hs
    rw [he] at h
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    rfl

/-- **A listed path's step kind** is its segment's at the step of the path's trace. -/
theorem kind_at {g : Nat} (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g) {c' : Nat}
    (hsg : c' < (P.X g).segs.val.length) (cst : p.shape.startCut = c') {t : List (Nat × Nat)} {arms : List U32}
    (harm : ArmRun (P.X g).segs.val[c'] 0 arms t) (chp : ∀ j, p.choice j = choiceAt t j) {m : Nat}
    (hmp : m < p.shape.len) (hml : m < t.length) :
    P.kind g p m = kindOfStep (P.X g).segs.val[c'] (t[m]).1 := by
  obtain ⟨⟨a1, r1⟩, hl1, hc1⟩ := tr.1 g p hp
  have hseg : (P.X g).segs.val[c'] = P.seg g p := by
    have h := segs p hp
    rw [cst, List.getElem?_eq_getElem hsg] at h
    exact Option.some.inj h
  have hm1 : m < (P.trace g p).length := by omega
  have same := armRun_det_fst r1 (hseg ▸ harm) m hm1 hml fun j h1 h2 _ => by
    have h3 : choiceAt t j = choiceAt (P.trace g p) j := by rw [← chp j, hc1 j]
    simpa [choiceAt, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using h3.symm
  unfold WProg.kind kindOfTrace
  rw [List.getElem?_eq_getElem hm1]
  simp only [Option.map_some, Option.getD_some]
  rw [hseg, ← same]

/-- A plain step is no paired barrier. -/
theorem barrierAt_plain {s : opt_verify.seg.Segment} {n : Nat} (h : kindOfStep s n = .plain) :
    barrierAt s n = false := by
  unfold kindOfStep at h
  cases hs : s.steps.val[n]? with
  | none => unfold barrierAt; rw [hs]
  | some stp =>
    rw [barrierAt_of hs]
    rw [hs] at h
    cases hk : stp.kind with
    | Barrier b r1 r2 v =>
      simp only [hk] at h
      split at h
      · cases h
      · split at h
        · next h2 => simp [h2]
        · cases h
    | _ => rfl

/-- **At a plain step of a listed path that goes on the source stays.** -/
theorem src_plain {g : Nat} (F : FnFacts P g) (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g)
    {i : Nat} (hl : i + 1 < p.shape.len) (hk : P.kind g p i = .plain) : p.shape.src i = false := by
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have hit : i < t.length := by omega
  have k := kind_at tr segs hp hsg (by rw [hpe]; rfl) harm (fun j => by rw [hpe]; rfl) (by omega) hit
  have e : p.shape.src i = BeamcProofs.CertCheck.CutShape.srcAt (P.X g).segs.val[c'] t
      (CutPathsOf.movesOf (P.X g).f (P.X g).segs.val[c'] t (P.X g).cert.cut.paths.val[xp]) i := by rw [hpe]; rfl
  rw [e]
  unfold BeamcProofs.CertCheck.CutShape.srcAt
  rw [List.getElem?_eq_getElem hit]
  simp only [Option.map_some, Option.getD_some, barrierAt_plain (k.symm.trans hk), Bool.false_or, Bool.and_eq_false_imp,
    decide_eq_true_eq]
  intro h
  omega

set_option maxHeartbeats 1000000 in
/-- **While the source waits at a tail BIF, the next piece end of a listed path is a return.** -/
theorem left_ret (R0 : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {g : Nat} (F : FnFacts P g) (T : TableOf P g)
    (tr : P.TraceOk) (segs : SegsOk P g) {p : CPath} (hp : p ∈ P.paths g) {c : Nat} {π : Nat → Nat} {i : Nat}
    (hx : Extends p c π i) (hL : LeftAll (P.X g) c π i) : P.kind g p (nextEnd P g p i) = .ret := by
  obtain ⟨xp, c', hxp, hsg, t, hpo, harm, hpe⟩ := (F.paths p).mp hp
  have lenp : p.shape.len = t.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = choiceAt t j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c' := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := F.acc xp c' hsg hpo
  subst hpi hci
  obtain ⟨hc0, hlt, hch⟩ := hx
  have ct : PathTrace (P.X g) pi ci t := ⟨hxp, hsg, harm⟩
  have hit : i < t.length := by omega
  obtain ⟨y, psT, lits, ht, hy, -, -⟩ := tgtAt_facts hA ct i hit
  have L := hL pi ci ar0 w0 t (cst.symm.trans hc0) hA ct hit (fun j hj => by rw [← chp]; exact hch j hj)
    y psT lits ht hy
  obtain ⟨m, hm⟩ : ∃ m, m = nextEnd P g p i := ⟨_, rfl⟩
  have hspec := nextEnd_spec P g p (s := i) (by omega)
  rw [← hm] at hspec ⊢
  have him : i ≤ m := by rcases hspec with h | h <;> omega
  have hml : m < t.length := by rcases hspec with h | h <;> omega
  have hkind : P.kind g p m = kindOfStep (P.X g).segs.val[ci.val] (t[m]).1 := kind_at tr segs hp hsg cst harm chp
    (by omega) hml
  rw [hkind]
  by_cases hlast : m + 1 = t.length
  · -- the path's last step
    obtain ⟨⟨vs, arE, stE, _, _, _, w1, ar3, st, stM, env, rd, lits0, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, n, curE, stp, psE, qE, -, -, -, -, -, -, -, -, -, hw⟩, -⟩ := left_end hA L
    have c0 : BeamcProofs.CertCheck.CutWalk.CurRun (P.X g).segs.val[ci.val]
        (alloc.vec.Vec.deref ((P.X g).cert.cut.paths.val[pi.val]).g_arms)
        { step := 0#u32, choice := 0#u32 } t := by
      unfold BeamcProofs.CertCheck.CutWalk.CurRun
      simpa using harm
    obtain ⟨hgl, e0, heo, _, _, _, _, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.walk_end hw rfl c0
    obtain ⟨v0, rfl⟩ := resolveEnd_return hres
    have htm : t[m]? = some (curE.step.val, 0) := by
      rw [← hgl, List.getLast?_eq_getElem?]
      congr 1; omega
    have htm1 : (t[m]).1 = curE.step.val := by
      rw [List.getElem?_eq_getElem hml] at htm
      exact congrArg Prod.fst (Option.some.inj htm)
    obtain ⟨a, ha, hE⟩ := armRun_last harm m _ _ hlast htm
    have I := T.inv ci hsg
    have hkE : a.kind = .End := by
      rcases hE with h | h
      · exact h
      · refine absurd ((BeamcProofs.CertCheck.SegprodTrace.step_fails_none I ha).trans ?_) h
        simp only [opt_verify.seg.NONE, ssa_sym.sym.NONE]
    rw [htm1]
    exact kind_ret (F.ends ci hsg).sorted ha hkE heo
  · -- an earlier step is a paired barrier's: there is none
    exfalso
    have hnp : P.kind g p m ≠ .plain := by
      rcases hspec with h | h
      · exact h.2.2.1
      · omega
    obtain ⟨y', psT', lits', ht', hr', -, -⟩ := tgtAt_facts hA ct (m + 1) (by omega)
    obtain ⟨ym, psM, litsM, htm, hrm, -, -, stepM⟩ := tgtAt_prev hA ct (by omega) hxp hsg ht' hr'
    obtain ⟨⟨n, ch⟩, hn⟩ : ∃ x, t[m]? = some x := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨⟨n', ch'⟩, hn'⟩ : ∃ x, t[m + 1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨a, ha, hnx⟩ := BeamcProofs.RouteB.Checker.EmptyInner.armRun_succ harm hn hn'
    have hnE : a.kind ≠ .End := by
      rcases hnx with ⟨h, -, -⟩ | ⟨_, _, _, h, -⟩
      · exact h
      · rw [h]; simp
    have hn1 : (t[m]).1 = n := by
      rw [List.getElem?_eq_getElem hml] at hn
      exact congrArg Prod.fst (Option.some.inj hn)
    have hba : barrierAt (P.X g).segs.val[ci.val] n = true := by
      rw [barrierAt_of ha]
      rw [hkind, hn1] at hnp
      unfold kindOfStep at hnp
      rw [ha] at hnp
      cases hk : a.kind with
      | Barrier b r1 r2 v =>
        simp only [hk] at hnp ⊢
        have hb : b ≠ mach_verify.segprod.B_BIFCMP := by
          rintro rfl
          rw [if_neg (by
            unfold mach_verify.segprod.B_BIFCMP certcheck_mach.path_check.B_CALL_DIRECT; decide),
            if_pos rfl] at hnp
          exact hnp rfl
        simpa [bne_iff_ne] using hb
      | End => exact absurd hk hnE
      | _ => simp [hk] at hnp
    have atM : ∀ {z : BeamcProofs.RouteB.Checker.Walk.WState}, BeamcProofs.RouteB.Checker.Walk.Iter
        (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) ym z →
        (z.2.2.2.2 = false → ∀ k, z.2.2.2.1 ≠ .Bad k) →
        barrierAt (P.X g).segs.val[ci.val] ym.2.2.1.step.val = true := by
      intro z hi nb
      have hc := cursor_at ct htm hrm hsg hi nb
      rw [hn] at hc
      rw [← Option.some.inj hc]
      exact hba
    rcases stepM with ⟨hi, -⟩ | ⟨ar, st, cur, ev, ar2, st2, cur2, hi, hte, -⟩
    · have nb : y'.2.2.2.2 = false → ∀ k, y'.2.2.2.1 ≠ .Bad k := fun h => by rw [hr'] at h; cases h
      have := ((iter_barrier_iff hi nb).mp (atM hi nb)).1
      rw [hr'] at this
      cases this
    · have nb := nobad_of_event ct htm hxp hsg hi hte
      obtain ⟨-, _, _, _, _, rfl⟩ := (iter_barrier_iff hi fun _ => nb).mp (atM hi fun _ => nb)
      obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by omega⟩
      exact left_noBarrier R0 gcG hA hxp hsg ht hy L htm hi hte

end BeamcProofs.RouteB.Checker.LeftEnd
