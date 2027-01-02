import BeamcProofs.RouteB.Checker.RunPos
import BeamcProofs.RouteB.Checker.MacroEnds
import BeamcProofs.CertCheck.NoTrap
import BeamcProofs.CertCheck.SrcToNext

/-!
# The walk's position at a boundary of a followed run (DEAD-NO-TRAP, wiring; LV)

`NoTrapRun.no_trap_run` asks at every boundary for a walk position (`AtWalk`) or an op of the propagation code
(`AtProp`). This file reads them off the relation a followed run has there (`CutWholeRuns.Followed`):

* `tgtAt_facts`: an accepted path has at every step of its trace a running walk state, whose arena is well formed
  and has one node per value, both from the path's end arena (`EndFacts`);
* `onWalk_or_prop`: where the whole program's `Inv` holds on a listed piece, the per-function `InvBody` holds at such
  a walk state (`OnWalk`), or the target is in a propagation code (`unw`);
* `atB_run` / `atB_followed`: so at every boundary up to a running position `n`; `pos_followed`: where the machine is
  at every position up to `n` (`RunPos.Pos`, for MACRO-FACTS);
* `noTrap_followed`: no state of a followed run is at a `Trap`, up to a running position `n`.

The relation is read after the boundary's empty steps, at `(k, E k)`: before them it can still be the arriving path's,
whose current step is the cut `Label` the machine is at (`moved`, EMPTY-STEPS).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Checker.WalkPos

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.PathGrows
open BeamcProofs.RouteB.Checker.WalkStateAt
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutPathsOf
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.NoTrapRun
open BeamcProofs.RouteB.Checker.WalkReach (AbsorbedAt)
open BeamcProofs.RouteB.Checker.RunPos (OnProp Pos run_pos)
open BeamcProofs.SsaSym (Env EnvTyped)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Top (Traj InLen)

variable {World : Type}

/-! ## One function -/

-- `kcrawl` resolves its lemmas where it is used
open BeamcProofs.RouteB.Checker.ArenaFrame BeamcProofs.RouteB.Checker.JustifiesFrame
  BeamcProofs.RouteB.Checker.SrcFrame in
set_option maxHeartbeats 1000000 in
/-- **An accepted path has a running walk state at every step of its trace**, whose arena is well formed, has one node
per value, has register read leaves at role registers only and names linked literals only. -/
theorem tgtAt_factsL {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) :
    ∀ i, i < tr.length → ∃ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧
      Facts y.1 ∧ ValUniq y.1 ∧ BeamcProofs.CertCheck.RegsIn.LeavesIn
        (fun r => ∃ q ∈ (alloc.vec.Vec.deref X.abi.reg_roles).val, q.val = r) y.1 ∧
      BeamcProofs.RouteB.Cut.Word.LitsIn X.linked y.1 := by
  obtain ⟨hpc, hpx, arS0, psS0, wS0, fo, arE, psE, wE, hstart, hsrc, -, -, hE, hL⟩ := src_walk_of_acceptedL hA
  obtain ⟨_, _, hseg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, trs, sp, ar4s, st2s, ps0, ar5, st3, ps, cur, tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, ⟨smf0, hsmf0, hloop⟩, -, hh1, -, -, -, e6, -⟩ := hstart
  subst e6
  obtain ⟨hpc', hs', r⟩ := ht
  obtain ⟨n, stp, e, qE, -, hw⟩ := path_loop1_walk hloop
  have c0 : CurRun X.segs.val[ci.val]
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]).g_arms)
      { step := 0#u32, choice := 0#u32 } tr := by
    unfold CurRun
    simpa using r
  have hlen := walk_length hw rfl c0
  have j0 := @gt_reg_get
  have g : Fr ar5 arS0 := by
    refine gt_apply (f := fun x => x.1) hh1 ?_
    clear * - j0
    kcrawl
  have h5 := endFacts_down (g.trans (gt_src_walk _ hsrc)) hE
  have l5 := hL.of_prefix (prefix_down (g.trans (gt_src_walk _ hsrc)) hE)
  intro i hi
  obtain ⟨y, psi, qi, w1', hr, gy⟩ := walk_at hw (fun _ k hk => by cases hk) i (by omega)
  exact ⟨y, psi, lits, ⟨hpc, hpx, hseg, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, qi, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hsmf0, w1'⟩,
    hr, facts_back' (a := (y.1, y.2.1)) (b := (ar5, st3)) gy h5.1, h5.2.2.2.1.of_prefix gy.1,
    l5.of_prefix gy.1, h5.2.2.2.2.1.of_prefix gy.1⟩

/-- `tgtAt_factsL` without the leaves and the literals. -/
theorem tgtAt_facts {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hA : Accepted X pi ci ar0 w0) (ht : PathTrace X pi ci tr) :
    ∀ i, i < tr.length → ∃ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧
      Facts y.1 ∧ ValUniq y.1 := fun i hi =>
  let ⟨y, psT, lits, h1, h2, h3, h4, _⟩ := tgtAt_factsL hA ht i hi
  ⟨y, psT, lits, h1, h2, h3, h4⟩

/-- **What the walk's position is read with in function `g`**: `cutCtxOf`'s identities, the listed paths, their
acceptance (`CutCtxOf.acc_cutCtxOf`), the producer's call table (`CutCalls.CallsOf`) and the static facts of
`no_trap_call`. -/
structure FnFacts (P : WProg World) (g : Nat) : Prop where
  func : (P.X g).func = g
  prog : (P.X g).prog = P.prog
  code : P.prog.funcs[g]? = some (P.W g).mf.ops.val
  paths : PathsOf (P.X g) (P.paths g)
  acc : ∀ x ci, ci < (P.X g).segs.val.length → PathOfCut (P.X g).cert.cut x ci →
    ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
      pi.val = x ∧ ci'.val = ci ∧ Accepted (P.X g) pi ci' ar0 w0
  ends : ∀ (ci : Std.Usize) (h : ci.val < (P.X g).segs.val.length),
    BeamcProofs.CertCheck.SegprodTrace.EndsInv ((P.W g).C ci) (P.X g).segs.val[ci.val].steps.val
      (P.X g).segs.val[ci.val].ends.val
  cutLabel : ∀ (ci : Std.Usize), ci.val < (P.X g).segs.val.length → ∀ (j : Nat)
    (c : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (l : Std.U32),
    (P.W g).C ci j = some c → c.op = .Label l →
      ∃ e, e < (P.X g).cert.cut.cuts.val.length ∧ c.pos.val = cutPc (P.X g) e
  /-- A label the producer has a cut for is bound at the cut. -/
  edgeCut : ∀ (ci : Std.Usize), ci.val < (P.X g).segs.val.length → ∀ (j : Nat)
    (c : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (l cc : Std.U32),
    (P.W g).C ci j = some c → mach_verify.segprod.cut_of c.pB l = ok cc → cc ≠ opt_verify.seg.NONE →
      ∃ e, e < (P.X g).cert.cut.cuts.val.length ∧
        BeamcProofs.CertCheck.SegprodTrace.labelAt c.pB l = cutPc (P.X g) e
  /-- The producer's position of such a label is the position of its `Label`. -/
  edgePc : ∀ (ci : Std.Usize), ci.val < (P.X g).segs.val.length → ∀ (j : Nat)
    (c : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (l cc : Std.U32) (k : Nat),
    (P.W g).C ci j = some c → mach_verify.segprod.cut_of c.pB l = ok cc → cc ≠ opt_verify.seg.NONE →
      (P.W g).mf.ops.val[k]? = some (.Label l) → BeamcProofs.CertCheck.SegprodTrace.labelAt c.pB l = k
  /-- The certificate's cut with the number the producer has for a label is at that label. -/
  cutOf : ∀ (ci : Std.Usize), ci.val < (P.X g).segs.val.length → ∀ (j : Nat)
    (c : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (l cc r : Std.U32),
    (P.W g).C ci j = some c → mach_verify.segprod.cut_of c.pB l = ok cc → cc ≠ opt_verify.seg.NONE →
      opt_verify.cut.find_cut (alloc.vec.Vec.deref (P.X g).cert.cut.cuts) cc = ok r → r ≠ opt_verify.cut.NONE →
      BeamcProofs.CertCheck.SegprodTrace.labelAt c.pB l = cutPc (P.X g) r.val
  /-- The certificate's cut found by a number has that number. -/
  cutNum : ∀ (b r : Std.U32), opt_verify.cut.find_cut (alloc.vec.Vec.deref (P.X g).cert.cut.cuts) b = ok r →
    r ≠ opt_verify.cut.NONE → ∃ t, (P.X g).cert.cut.cuts.val[r.val]? = some (b, t)
  /-- A cut not at op 0 is at a `Label` the producer has a cut for. -/
  cutAt : ∀ e, e < (P.X g).cert.cut.cuts.val.length → cutPc (P.X g) e ≠ 0 →
    ∃ l, (P.W g).mf.ops.val[cutPc (P.X g) e]? = some (.Label l) ∧
      BeamcProofs.CertCheck.SegprodTrace.IsCut (P.W g).p0 l
  /-- The first step's call is reached from the cut, at the stack offset its segment starts at, and is not the cut's
  own `Label`. -/
  start : ∀ (ci : Std.Usize), ci.val < (P.X g).segs.val.length →
    ∃ (b : Std.I64) (c0 : BeamcProofs.CertCheck.SegprodTrace.Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
      BeamcProofs.CertCheck.CutFrame.CutOff (P.X g) (P.W g) ci.val b ∧ (P.W g).C ci 0 = some c0 ∧
      BeamcProofs.CertCheck.SegprodTrace.Absorb (P.W g).mf (P.W g).sigs (P.W g).atoms (P.W g).p0
        (cutPc (P.X g) ci.val, b) c0.entry ∧ ∀ l, c0.op = .Label l → c0.pos.val ≠ cutPc (P.X g) ci.val
  link : (P.X g).LinkOk
  lits : (P.X g).LitFacts
  stat : ∀ Es : Env, EnvTyped (P.X g).f Es → Es.literal = (P.X g).link.literal →
    (P.X g).SrcNames Es → Statics (P.X g) Es

/-- The prophecies are read by none of them. -/
theorem FnFacts.withProph {P : WProg World} {g : Nat} (h : FnFacts P g) (cm ma pw) :
    FnFacts (withProph P cm ma pw) g :=
  ⟨h.func, h.prog, h.code, h.paths, h.acc, h.ends, h.cutLabel, h.edgeCut, h.edgePc, h.cutOf, h.cutNum,
    h.cutAt, h.start,
    h.link, h.lits, h.stat⟩

/-! ## The whole program -/

variable {P : WProg World} {mabi : MachEv.Abi}

/-- **The walk's position at `x`**: some activation of `g` has walked an accepted path from its cut `ci` to the
running walk state `y`, where the invariant's body holds of the machine at `x`. -/
def OnWalk (R : WRun P mabi) (g : Nat) (pin : EntryPin) (ci : Std.Usize)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (x : Nat × Nat) : Prop :=
  g < P.nfun ∧ ∃ (k0 : Nat) (eC : Nat → BitVec 64) (pi : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (tr : List (Nat × Nat)) (i : Nat) (psT : certcheck_mach.path_check.P)
    (lits : certcheck_word.Lits) (σs : State World),
    R.Trav g ci.val k0 i x ∧ Accepted (P.X g) pi ci ar0 w0 ∧ PathTrace (P.X g) pi ci tr ∧ i < tr.length ∧
    TgtAt (P.X g) pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ Facts y.1 ∧
    InvBody (P.X g) eC pin ci.val (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st x.1) pi ci ar0 w0 y psT

/-- `OnWalk` with the source's state `σs`. -/
def OnWalkAt (R : WRun P mabi) (g : Nat) (pin : EntryPin) (ci : Std.Usize)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (x : Nat × Nat) (σs : State World) : Prop :=
  g < P.nfun ∧ ∃ (k0 : Nat) (eC : Nat → BitVec 64) (pi : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (w0 : Std.U64) (tr : List (Nat × Nat)) (i : Nat) (psT : certcheck_mach.path_check.P)
    (lits : certcheck_word.Lits),
    R.Trav g ci.val k0 i x ∧ Accepted (P.X g) pi ci ar0 w0 ∧ PathTrace (P.X g) pi ci tr ∧ i < tr.length ∧
    TgtAt (P.X g) pi ci ar0 w0 i y psT lits ∧ y.2.2.2.2 = true ∧ Facts y.1 ∧
    InvBody (P.X g) eC pin ci.val (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs (R.T.st x.1) pi ci ar0 w0 y psT

theorem OnWalkAt.on {R : WRun P mabi} {g : Nat} {pin : EntryPin} {ci : Std.Usize}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {x : Nat × Nat} {σs : State World} (h : OnWalkAt R g pin ci y x σs) :
    OnWalk R g pin ci y x := by
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, h⟩ := h
  exact ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, h⟩

/-- **`Inv` along a listed path** puts the machine at a walk position. -/
theorem onWalk_of {R : WRun P mabi} (fn : ∀ g, g < P.nfun → FnFacts P g) {g : Nat} (hg : g < P.nfun) {p : CPath}
    (hp : p ∈ P.paths g) {m : Nat} (hm : m < p.shape.len) {π : Nat → Nat} (hch : ∀ j < m, p.choice j = π j)
    {σs : State World} {x : Nat × Nat} {k0 : Nat} {eC : Nat → BitVec 64} {pin : EntryPin}
    (trav : R.Trav g p.shape.startCut k0 m x)
    (hinv : BeamcProofs.CertCheck.CutWalk.Inv (P.X g) eC pin (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
      p.shape.startCut π m σs (R.T.st x.1)) : ∃ g pin ci y, OnWalkAt R g pin ci y x σs := by
  obtain ⟨xp, c, hxp, hsg, tr, hpo, harm, hpe⟩ := ((fn g hg).paths p).mp hp
  have lenp : p.shape.len = tr.length := by rw [hpe]; rfl
  have chp : ∀ j, p.choice j = BeamcProofs.CertCheck.CutShape.choiceAt tr j := fun j => by rw [hpe]; rfl
  have cst : p.shape.startCut = c := by rw [hpe]; rfl
  obtain ⟨pi, ci, ar0, w0, hpi, hci, hA⟩ := (fn g hg).acc xp c hsg hpo
  subst hpi hci
  have ht : PathTrace (P.X g) pi ci tr := ⟨hxp, hsg, harm⟩
  have hlt : m < tr.length := by omega
  obtain ⟨y, psT, lits, hT, hr, fa, vu⟩ := tgtAt_facts hA ht _ hlt
  rw [cst] at hinv trav
  exact ⟨g, pin, ci, y, hg, k0, eC, pi, ar0, w0, tr, m, psT, lits, trav, hA, ht, hlt, hT, hr, fa,
    (hinv pi ci ar0 w0 tr rfl hA ht hlt (fun j hj => (chp j).symm.trans (hch j hj)) y psT lits hT fa vu hr).1⟩

/-- **Where the whole program's `Inv` holds on a listed piece** the machine is at a walk position, or in a
propagation code. At a walk position the stack relation holds too, of the same source state: `Stack`, or `StackL`
where the source waits at its last row. -/
theorem onWalk_or_prop_stack {R : WRun P mabi} {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    {n : Nat} {π : Nat → Nat} {i : Nat} {σs : State World} {x : Nat × Nat}
    (hI : (wholeChecked P mabi R Stack).Inv n π i σs x)
    (hex : ∃ p ∈ (wholeChecked P mabi R Stack).paths, Extends p n π i) :
    ((∃ g pin ci y, OnWalkAt R g pin ci y x σs) ∧
        ∃ ks, Stack ks σs (R.T.st x.1) ∨ StackL P mabi Stack ks σs (R.T.st x.1)) ∨
      ∃ L j σ, j < L ∧ P.unw L j σ (R.T.st x.1) ∧ R.UnwPos L j x.1 := by
  obtain ⟨q, hq, hqc, hqi, hqπ⟩ := hex
  have hch : ∀ {p : CPath} {s : Nat} (qch : ∀ j < i, q.choice j = p.choice (s + j)) (hqπ : ∀ j < i, q.choice j = π j),
      ∀ j < s + i, p.choice j = splice p s π j := by
    intro p s qch hqπ j hj
    unfold splice
    split
    · rfl
    · have h1 := qch (j - s) (by omega)
      have h2 := hqπ (j - s) (by omega)
      rw [← h2, h1]
      congr 1
      omega
  rcases List.mem_append.mp hq with hq | hq
  rotate_left
  rcases List.mem_append.mp hq with hq | hq
  swap
  · -- the source waits at a tail BIF
    obtain ⟨g, hg, p, hp, s, hs, -, -, b, k, -, rfl⟩ := mem_leftPaths.mp hq
    have hn : n = wc (.left g p.shape.startCut (chOf p s) b) := hqc.symm
    subst hn
    have slt := start_lt P hs (len g p hp) (lastNoCall g p hp)
    have hse : nextEnd P g p s < p.shape.len := by
      rcases nextEnd_cases P g p (s := s) (by omega) with ⟨-, a, -⟩ | h <;> omega
    have hqi' : i < nextEnd P g p s + 1 - s := hqi
    obtain ⟨k0, eC, pin, ks, trav, -, hinv, stk, -⟩ := (left_inv_iff P mabi R Stack g p s b π i σs x).mp hI
    exact .inl ⟨onWalk_of fn hg hp (by omega)
      (hch (fun j hj => if_neg (by omega)) fun j hj => hqπ j hj) trav hinv, ks, .inr stk.1⟩
  · obtain ⟨L, hL, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨k0, -, rfl⟩ := List.mem_map.mp hq
    have hn : n = wc (.unwind L) := hqc.symm
    subst hn
    have h : P.unw L i σs (R.T.st x.1) ∧ R.UnwPos L i x.1 ∧ UnwStacked P mabi R Stack σs x.1 := by
      simpa [wholeChecked, WInv, dec_wc] using hI
    exact .inr ⟨L, i, σs, hqi, h.1, h.2.1⟩
  left
  obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
  have hg := List.mem_range.mp hg
  have slt := start_lt P hs (len g p hp) (lastNoCall g p hp)
  obtain ⟨ql, qse, qel, qst, -, qch⟩ := piece_spec P hq slt
  obtain rfl : n = startOf g p s := hqc.symm.trans qst
  obtain ⟨k0, eC, pin, ks, trav, -, hinv, stk, -⟩ := (whole_inv_iff P mabi R Stack g p s π i σs x).mp hI
  exact ⟨onWalk_of fn hg hp (by omega) (hch (fun j hj => qch j (by omega)) fun j hj => hqπ j (by omega)) trav hinv,
    ks, .inl stk.1⟩

/-- `onWalk_or_prop_stack` without the stack. -/
theorem onWalk_or_prop {R : WRun P mabi} {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    {n : Nat} {π : Nat → Nat} {i : Nat} {σs : State World} {x : Nat × Nat}
    (hI : (wholeChecked P mabi R Stack).Inv n π i σs x)
    (hex : ∃ p ∈ (wholeChecked P mabi R Stack).paths, Extends p n π i) :
    (∃ g pin ci y, OnWalk R g pin ci y x) ∨
      ∃ L j σ, j < L ∧ P.unw L j σ (R.T.st x.1) ∧ R.UnwPos L j x.1 :=
  (onWalk_or_prop_stack fn len lastNoCall hI hex).imp_left fun ⟨⟨g, pin, ci, y, h⟩, _⟩ => ⟨g, pin, ci, y, h.on⟩

/-- **Past the empty steps of a boundary** of a running state the relation still holds. -/
theorem rel_full {R : WRun P mabi} {C : Checked (semW P mabi R)}
    (ob : CutDepth.ObligationsD C (wdepthT R) (oweW P)) {k : Nat} (run : (R.T.st k).outcome = .running)
    (hin : InLen R.T.len k) : ∀ d e, e + d = R.E k → ∀ {x : Idx} {σ : State World}, RelI C x σ (k, e) →
      ∃ x' σ', RelI C x' σ' (k, R.E k) := by
  intro d
  induction d with
  | zero =>
    intro e he x σ hx
    obtain rfl : e = R.E k := by omega
    exact ⟨x, σ, hx⟩
  | succ d ih =>
    intro e he x σ hx
    obtain ⟨_, _, σ1, x1, -, hx1, -, -⟩ :=
      hop_path (t' := (k, e + 1)) (ev := []) ob hx (.inl ⟨by show e < R.E k; omega, rfl, rfl, run, hin⟩)
    exact ih (e + 1) (by omega) hx1

/-- **An `OnWalk` boundary is an `AtWalk`** of `NoTrapRun`. -/
theorem atWalk_of {R : WRun P mabi} (fn : ∀ g, g < P.nfun → FnFacts P g) {n k : Nat}
    (absorbed : ∀ g, g < P.nfun → ∀ i, i < n → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    {g : Nat} {pin : EntryPin} {ci : Std.Usize} {y : BeamcProofs.RouteB.Checker.Walk.WState} {e : Nat}
    (h : OnWalk R g pin ci y (k, e))
    (moved : ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (R.T.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l)
    (notEdge : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (R.T.st k) d y)
    (tail : ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (R.T.st k) d y →
      k < n → B P R.T.st (k + 1))
    (hnd : ∀ i, i < n → AtHandlerResolver P (R.T.st i) → (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (∀ m, i < m → m < i + 9 → m ≤ n → NoTrap P (R.T.st m)) ∧ (i + 8 < n → HandlerJump P (R.T.st (i + 8))))
    (htr : ∀ i, i < n → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0) :
    AtWalk P R.T.st n k := by
  obtain ⟨hg, k0, eC, pi, ar0, w0, tr, i, psT, lits, σs, -, hA, ht, -, hT, hr, fa, hb⟩ := h
  have F := fn g hg
  have hpcT : TgtPc (P.X g) (P.W g) pin ci (R.T.st k) y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  have hs : ci.val < (P.X g).segs.val.length := hpcT.2.1
  exact ⟨⟨g, pin, ci, y, hg, F.func, F.prog, F.code, hpcT, absorbed g hg,
    no_trap_call ⟨fun _ => 0, fun _ => 0, none, none, none⟩ CutStepGlue.gcGrows hA hT hr hb fa (F.ends ci) F.link
      F.lits F.stat,
    fun c l hc hl => F.cutLabel ci hs _ c l hc hl, moved, notEdge, tail, hnd, htr⟩⟩

/-- **At every boundary of a run the whole-program instance follows**, up to a running position `n`: a walk position,
or an op of a propagation code. Named premises: `absorbed`, `tail` (MACRO-FACTS), `moved` and `notEdge`
(EMPTY-STEPS). After an op of a propagation code there is a boundary by the relation (`WRun.UnwPos`). -/
theorem atB_run {R : WRun P mabi} {Stack : List (Kont World) → State World → MachEv.State World → Prop}
    (ob : CutDepth.ObligationsD (wholeChecked P mabi R Stack) (wdepthT R) (oweW P))
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    {n : Nat} (rel : ∀ k, k ≤ n → B P R.T.st k → ∃ x σ, RelI (wholeChecked P mabi R Stack) x σ (k, 0))
    (run : ∀ k, k ≤ n → (R.T.st k).outcome = .running)
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    (hRB : ∀ k, R.B k → B P R.T.st k) (hin : InLen R.T.len n)
    (absorbed : ∀ g, g < P.nfun → ∀ i, i < n → ¬ B P R.T.st (i + 1) → AbsorbedAt P R.T.st g i)
    (moved : ∀ k, k ≤ n → B P R.T.st k → ∀ g pin ci y, OnWalk R g pin ci y (k, R.E k) →
      ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (R.T.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l)
    (notEdge : ∀ k, k ≤ n → B P R.T.st k → ∀ g pin ci y, OnWalk R g pin ci y (k, R.E k) →
      ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (R.T.st k) d y)
    (tail : ∀ k, k < n → B P R.T.st k → ∀ g pin ci y, OnWalk R g pin ci y (k, R.E k) →
      ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (R.T.st k) d y → B P R.T.st (k + 1))
    (hnd : ∀ i, i < n → AtHandlerResolver P (R.T.st i) → (R.T.st (i + 1)).m.regs P.arch.retReg = 0 →
      (∀ m, i < m → m < i + 9 → m ≤ n → NoTrap P (R.T.st m)) ∧ (i + 8 < n → HandlerJump P (R.T.st (i + 8))))
    (htr : ∀ i, i < n → WalkReach.TrampolineJump P (R.T.st i) →
      ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (R.T.st i0) ∧ (R.T.st (i0 + 1)).m.regs P.arch.retReg = 0) :
    ∀ k, k ≤ n → B P R.T.st k →
      AtWalk P R.T.st n k ∨ (OnProp P (R.T.st k) ∧ (k < n → B P R.T.st (k + 1))) := by
  intro k hk hb
  obtain ⟨x, σ, hx⟩ := rel k hk hb
  obtain ⟨x', σ', hx'⟩ := rel_full ob (run k hk) (hin.le hk) (R.E k) 0 (Nat.zero_add _) hx
  have key : ∀ {c : Nat} {π : Nat → Nat} {i : Nat},
      (wholeChecked P mabi R Stack).Inv c π i σ' (k, R.E k) →
      (∃ p ∈ (wholeChecked P mabi R Stack).paths, Extends p c π i) →
      AtWalk P R.T.st n k ∨ (OnProp P (R.T.st k) ∧ (k < n → B P R.T.st (k + 1))) := by
    intro c π i hI hex
    rcases onWalk_or_prop fn len lastNoCall hI hex with ⟨g, pin, ci, y, h⟩ | ⟨L, j, σ1, hj, hu, hp⟩
    · exact .inl (atWalk_of fn absorbed h (moved k hk hb g pin ci y h) (notEdge k hk hb g pin ci y h)
        (fun c d hc ht hlt => tail k hlt hb g pin ci y h c d hc ht) hnd htr)
    · refine .inr ⟨?_, fun hlt => hRB _ ((hp.2 0 (by omega) fun m e => Nat.lt_of_lt_of_le hlt (hin m e)).1)⟩
      obtain ⟨_, ops, pcs, hj, -, -, hf, hcode, hp, -⟩ := unw _ _ _ _ hu
      exact ⟨ops, pcs, _, hj, hf, hcode, hp⟩
  cases x' with
  | exit =>
    have h : WExit P mabi R σ' (k, R.E k) := hx'
    exact absurd (run k hk) h.1
  | atCut c =>
    obtain ⟨hI, hex⟩ := ob.start c σ' _ hx'
    exact key (hI _) hex
  | inPath c π i => exact key hx'.1 hx'.2

variable {s0 : MachEv.State World} {σ0 : State World}

/-- **What a followed run owes at its boundaries up to `n`** (named premises of `atB_followed`). -/
structure BoundaryOwes {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) (n : Nat) : Prop where
  /-- MACRO-FACTS (`WalkReach.absorbedAt_of`). -/
  absorbed : ∀ g, g < P.nfun → ∀ i, i < n → ¬ B P τ.st (i + 1) → AbsorbedAt P τ.st g i
  /-- EMPTY-STEPS. -/
  moved : ∀ k, k ≤ n → B P τ.st k → ∀ g pin ci y,
    OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
    ∀ c, (P.W g).C ci y.2.2.1.step.val = some c → (τ.st k).m.pc = c.pos.val → ∀ l, c.op ≠ .Label l
  /-- EMPTY-STEPS: past the last empty step the walk has no `Jcc`'s cut edge left to take. -/
  notEdge : ∀ k, k ≤ n → B P τ.st k → ∀ g pin ci y,
    OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
    ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → ¬ EdgeAt (P.W g) c (τ.st k) d y
  /-- MACRO-FACTS. -/
  tail : ∀ k, k < n → B P τ.st k → ∀ g pin ci y,
    OnWalk (runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) g pin ci y (k, F.E k) →
    ∀ c d, (P.W g).C ci y.2.2.1.step.val = some c → TailAt (P.W g) c (τ.st k) d y → B P τ.st (k + 1)
  /-- Raised `try/catch` `ApplyMfa` handler check + cold trampoline window. -/
  hnd : ∀ i, i < n → AtHandlerResolver P (τ.st i) → (τ.st (i + 1)).m.regs P.arch.retReg = 0 →
    (∀ m, i < m → m < i + 9 → m ≤ n → NoTrap P (τ.st m)) ∧ (i + 8 < n → HandlerJump P (τ.st (i + 8)))
  /-- Taken cold trampoline jump `q + 2` of `resolver_handler_call_at` came from `AtHandlerResolver` at `i - 2`. -/
  htr : ∀ i, i < n → WalkReach.TrampolineJump P (τ.st i) →
    ∃ i0, i0 + 2 = i ∧ AtHandlerResolver P (τ.st i0) ∧ (τ.st (i0 + 1)).m.regs P.arch.retReg = 0

/-- A run's state that steps is running. -/
theorem running_of_step {τ : Traj (edgeW P mabi) s0} {k : Nat} (h : InLen τ.len (k + 1)) :
    (τ.st k).outcome = .running := by
  have key : ∀ {a : MachEv.State World} {e b}, edgeW P mabi a e b → a.outcome = .running := by
    intro a e b h
    cases h <;> assumption
  exact key (τ.step k h)

/-- Position `0` is a boundary of a followed run. -/
theorem b_zero {τ : Traj (edgeW P mabi) s0} {F : Followed P mabi σ0 τ} (hF : MacroFacts.FollowedAt F) :
    B P τ.st 0 := by
  have h := (F.cutB (0, 0) F.cut0).1
  rw [hF.bounds] at h
  exact h

/-- **`atB_run` of a followed run.** -/
theorem atB_followed {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) (hF : MacroFacts.FollowedAt F)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (h : BoundaryOwes F n) :
    ∀ k, k ≤ n → B P τ.st k → AtWalk P τ.st n k ∨ (OnProp P (τ.st k) ∧ (k < n → B P τ.st (k + 1))) := by
  have runs : ∀ k, k ≤ n → (τ.st k).outcome = .running := by
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact running_of_step (hin.le h)
    · exact run
  intro k hk hb
  rcases atB_run (P := withProph P F.cm F.ma F.pw)
    (R := runOn P mabi τ F.cm F.ma F.pw F.B F.Cut F.E F.U) (Stack := F.Stack) F.obl.obl
    (fun g hg => (fn g hg).withProph _ _ _) len lastNoCall
    (fun k hk hb => by
      obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ :=
        F.boundaries.settled k (show F.B k by rw [hF.bounds]; exact hb) (hin.le hk)
      exact ⟨x, σ, hx⟩)
    runs unw (fun k hk => by
      have hk' : F.B k := hk
      rw [hF.bounds] at hk'
      exact hk') hin h.absorbed h.moved h.notEdge h.tail h.hnd h.htr k hk hb with hw | hp
  · exact .inl ⟨hw.walk⟩
  · exact .inr hp

/-- **Where a followed run is at every position up to a running one.** -/
theorem pos_followed {τ : Traj (edgeW P mabi) s0} (F : Followed P mabi σ0 τ) (hF : MacroFacts.FollowedAt F)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (h : BoundaryOwes F n) :
    ∀ j, j ≤ n → Pos P τ.st j :=
  run_pos (b_zero hF) (atB_followed F hF fn len lastNoCall unw hin run h)

/-- **DEAD-NO-TRAP of a followed run**, up to a running position `n`. `stub`: T6. -/
theorem noTrap_followed {τ : Traj (edgeW P mabi) s0}
    (F : Followed P mabi σ0 τ) (hF : MacroFacts.FollowedAt F) (hP : MacroWindow.ProducerOf P)
    (fn : ∀ g, g < P.nfun → FnFacts P g)
    (len : ∀ g p, p ∈ P.paths g → 0 < p.shape.len)
    (lastNoCall : ∀ g p, p ∈ P.paths g →
      (P.kind g p (p.shape.len - 1) ≠ .call ∧ P.kind g p (p.shape.len - 1) ≠ .rtcall))
    (unw : ∀ L j σs σt, P.unw L j σs σt → CutUnwind.unwW P mabi L j σs σt)
    {n : Nat} (hin : InLen τ.len n) (run : (τ.st n).outcome = .running) (h : BoundaryOwes F n)
    (stub : ∀ j, j ≤ n → InStub P τ.st j → NoTrap P (τ.st j)) :
    ∀ j, j ≤ n → NoTrap P (τ.st j) :=
  no_trap_run (b_zero hF)
    (fun k hk hb => (atB_followed F hF fn len lastNoCall unw hin run h k hk hb).imp_right
      fun ⟨⟨_, _, _, hj, hf, hc, hp⟩, hn⟩ => ⟨noTrap_of_prop hf hc hj hp, hn⟩)
    stub (fun j hj hw => noTrap_window hP (hin.le hj) hw)

end BeamcProofs.RouteB.Checker.WalkPos
