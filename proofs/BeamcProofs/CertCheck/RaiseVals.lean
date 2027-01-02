import BeamcProofs.CertCheck.RaiseHomes
import BeamcProofs.CertCheck.RetVals
import BeamcProofs.CertCheck.SrcOff

/-!
# The class and the reason at a path's raise (CUT-P-ENDS, UNW-BOUNDARY; LV)

Where the machine stands at a `CallRt Raise` with the source in the function (no tail BIF waits), the source runs
silently to its `Raise` and throws the class and the reason that the machine's second and third argument registers hold
(`raise_vals`):

* `raise_end_at`: the walk's end there is the `Raise` of the two registers' words the producer read in that call;
* `sub_reg`: such a word is, in the end checks' valuation, the word its register holds;
* `walk_raise`: the source walk ends in a raise too, and `raise_ok` accepted the pair: the class word is the class's
  code, the reason word represents the reason (`ExitWords.raise_ok_sound`), and `csr_raise_ok` accepted the callee-saved
  registers' homes, which hold the entry words so (`RaiseHomes.homes_end`).

The consumer is `StepW`'s `.raise` clause (`UnwindArm.raise_arm`: `hcls0`, `hcls`, `hrea`, `hsrc`; the homes:
`RaiseClause.RaiseAt`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RaiseVals

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (intern_grows intern_node)
open BeamcProofs.CertCheck.Coh (good_mono)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.RetAt
open BeamcProofs.CertCheck.SegprodSound (in_reg_w ne_none_of_lt)
open BeamcProofs.CertCheck.SegprodTrace hiding Grows
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.LiveWalk (grows_trans ovf_of_grows)
open BeamcProofs.CertCheck.SubstBound (inArena_sstep subst_lt)
open BeamcProofs.CertCheck.SubstState (SStep substS)
open BeamcProofs.CertCheck.Walk (Facts InArena)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (exceptionClass)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.ExitWords (raise_ok_run raise_ok_sound exit_ok_run)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.MachStepEffect (Writes)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim (FullRepr)
open BeamcProofs.SsaSym (Env EnvTyped denote WfTyped Sigs)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet ProcKeep)
open BeamcProofs.Spec FullMachine

/-! ## The end a `CallRt Raise` pushes -/

/-- The producer read register `r` as the node `v` (`in_reg`). -/
def ReadsReg (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (r : U8) (v : U32)
    (ar' : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∃ n, certcheck_mach.in_reg (UScalar.cast .U32 r) = ok n ∧ ssa_sym.sym.Arena.intern ar n = ok (v, ar')

section Producer
variable {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
  {sigs : Slice (U32 × U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos start : Usize}
  {sp sp' : I64} {on_path on' : alloc.vec.Vec U32} {first prev first' prev' : U32}
  {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result mach_verify.segprod.Op U16}

/-- **A `CallRt Raise`'s call**: the step it pushed is the end `Raise` of the second and third argument registers. -/
theorem raise_pushed {k : U32}
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallRt .Raise k) pos sp start on_path first prev sub =
      ok (r, p', ar', sp', on', first', prev', sub')) :
    (∀ kind ws, r ≠ .Ok (.Step kind ws)) ∧
      (p.steps.val.length < p'.steps.val.length → ∃ a1 a2 cls rsn ar1,
        p.ri.args.val[1]? = some a1 ∧ p.ri.args.val[2]? = some a2 ∧ ReadsReg ar a1 cls ar1 ∧
          ReadsReg ar1 a2 rsn ar' ∧ Pushed p p' (.Raise cls rsn)) := by
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨leaves, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    exact ⟨fun _ _ e => (by cases e), fun hl => absurd hl (Nat.lt_irrefl _)⟩
  obtain ⟨a1, ha1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c1, hc1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n1, hn1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨cls, ar1⟩, hcls, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨a2, ha2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨c2, hc2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨n2, hn2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rsn, ar2⟩, hrsn, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have e1 : UScalar.cast .U32 a1 = c1 := by
    first | exact Result.ok_injective hc1 | (simp only [lift] at hc1; exact Result.ok_injective hc1)
  have e2 : UScalar.cast .U32 a2 = c2 := by
    first | exact Result.ok_injective hc2 | (simp only [lift] at hc2; exact Result.ok_injective hc2)
  obtain ⟨h1, h2⟩ := end_tail_at h
  subst e1 e2
  refine ⟨h1, fun hl => ?_⟩
  obtain ⟨rfl, hp⟩ := h2 hl
  obtain ⟨l1, x1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ha1
  obtain ⟨l2, x2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ ha2
  exact ⟨a1, a2, cls, rsn, ar1, List.getElem?_eq_some_iff.mpr ⟨l1, x1.symm⟩,
    List.getElem?_eq_some_iff.mpr ⟨l2, x2.symm⟩, ⟨n1, hn1, hcls⟩, ⟨n2, hn2, hrsn⟩, hp⟩

end Producer

/-! ## The walk's end there -/

/-- **A resolved `Raise`**: its two words resolved in turn, none `NONE`. -/
theorem resolveEnd_raise {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {c0 r0 : U32}
    {r : opt_verify.seg.SegEnd} (h : certcheck_mach.resolve_end ar st (.Raise c0 r0) = ok (some r, ar', st')) :
    ∃ c rs ar1 st1, r = .Raise c rs ∧ certcheck_mach.subst ar st c0 = ok (c, ar1, st1) ∧
      certcheck_mach.subst ar1 st1 r0 = ok (rs, ar', st') ∧ c ≠ ssa_sym.sym.NONE ∧ rs ≠ ssa_sym.sym.NONE := by
  unfold certcheck_mach.resolve_end at h
  dsimp only at h
  obtain ⟨⟨c, ar1, st1⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨rs, ar2, st2⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i nc
  split at h
  · exact absurd (Result.ok_injective h) (by simp)
  rename_i nr
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, Option.some.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨c, rs, ar1, st1, rfl, hc, hr, nc, nr⟩

variable {World : Type}

section Walk
variable {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Usize}
  {y : BeamcProofs.RouteB.Checker.Walk.WState} {c : Call W.mf W.sigs W.atoms} {arms : Slice U32}
  {arE : BeamcCore.Opt.ssa_sym.sym.Arena} {stE : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32}
  {e : opt_verify.seg.SegEnd}

/-- **At a `CallRt Raise` the walk ends in the `Raise` of the two registers' words**, resolved at the walk's state. -/
theorem raise_end_at (hs : ci.val < X.segs.val.length)
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (hc : W.C ci y.2.2.1.step.val = some c) {k : U32} (hop : c.op = .CallRt .Raise k) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val] arms y (arE, stE, cur, .End stp e, false)) :
    ∃ (a1 a2 : U8) (cls rsn vc vr : U32) (ar1 arC : BeamcCore.Opt.ssa_sym.sym.Arena) (stC : certcheck_mach.MState),
      c.pB.ri.args.val[1]? = some a1 ∧ c.pB.ri.args.val[2]? = some a2 ∧ e = .Raise vc vr ∧
      ReadsReg c.arB a1 cls ar1 ∧ ReadsReg ar1 a2 rsn c.arA ∧ Grows c.arA W.arF ∧
      certcheck_mach.subst y.1 y.2.1 cls = ok (vc, arC, stC) ∧ certcheck_mach.subst arC stC rsn = ok (vr, arE, stE) ∧
      vc ≠ ssa_sym.sym.NONE ∧ vr ≠ ssa_sym.sym.NONE := by
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hc hy ⊢
  subst hy
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, ⟨a, ha, -⟩, e0, hend, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.body_end hi rfl
  have heq := c.eq
  rw [hop] at heq
  obtain ⟨np, hp⟩ := raise_pushed heq
  obtain ⟨hl, gr, he⟩ := pushed_end I en ha hc np
  obtain ⟨a1, a2, cls, rsn, ar1, h1, h2, r1, r2, hpush⟩ := hp hl
  have h0 := Result.ok_injective (hend.symm.trans (he _ hpush))
  cases h0
  obtain ⟨vc, vr, arC, stC, e1, s1, s2, n1, n2⟩ := resolveEnd_raise hres
  exact ⟨a1, a2, cls, rsn, vc, vr, ar1, arC, stC, h1, h2, e1, r1, r2, gr, s1, s2, n1, n2⟩

/-- **A resolved word of a register holds the register's word**, in the end checks' valuation `ρ` (`RetAt.end_regs` for
one word). -/
theorem sub_reg (R : Reads) {ar0 arP ar arX : BeamcCore.Opt.ssa_sym.sym.Arena} {st stX : certcheck_mach.MState}
    {r : U8} {v x : U32} (hrd : ReadsReg ar0 r v arP) (hsub : certcheck_mach.subst ar st v = ok (x, arX, stX))
    (nn : x ≠ ssa_sym.sym.NONE) (ia : InArena (ar, st)) {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st4 : certcheck_mach.MState} (later : SStep (arX, stX) (arS0, st4)) (fa0 : Facts arS0)
    (pre : arP.nodes.val <+: arS0.nodes.val) (no : arP.overflow = false)
    {P : WEnv → Prop} {m : BeamcProofs.Sim.MState} {ρ : Nat → BitVec 64}
    (ec : EndCoh P (Reads.ofState m) arS0 st4 ρ) : ρ x.val = m.regs r.val := by
  obtain ⟨Zn, E0, ρ0, φ0, -, coh, old⟩ := ec
  obtain ⟨n, hn, h⟩ := hrd
  have hnode := (intern_node h pre no).1
  have hiv : (UScalar.cast .U32 r).val = r.val := BeamcProofs.CertCheck.SegprodSound.cast32_val r
  have hw := in_reg_w hn (by rw [hiv]; scalar_tac) hnode
  have hlt : v.val < arS0.nodes.val.length := (List.getElem?_eq_some_iff.mp hnode).1
  have wr := Writes.inReg (E := E0) (R := Reads.ofState m) (ne_none_of_lt hlt fa0.2.2.2.1) hw
  have hu : (⟨BitVec.ofNat 32 (UScalar.cast .U32 r).val⟩ : U32).val = r.val := by
    show (BitVec.ofNat 32 (UScalar.cast .U32 r).val).toNat = r.val
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hiv]; scalar_tac), hiv]
  simp only [BeamcProofs.RouteB.Checker.MachStepEffect.ofState_reg, hu] at wr
  have faX : Facts arX := BeamcProofs.CertCheck.Walk.facts_back later.1 fa0
  have gd := good_mono (Reads.ofState m) _ _ _ _ _ _ later.1 ((substS (Reads.ofState m) hsub).2 nn)
  rw [old _ (lt_of_lt_of_le (subst_lt R hsub ia faX.2.2.1 faX.1 nn) later.1.1.1.length_le),
    BeamcProofs.CertCheck.Rebuild.good_word gd wr.tree wr.not_flags coh]
  exact wr.eval coh.pv

end Walk

section Vals
variable {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits}
  {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : U32}

/-- **Where the target walk ends in a raise the source walk does too**, and `raise_ok` accepted the pair. -/
theorem walk_raise {vc vr : U32} (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp (.Raise vc vr), false)) :
    ∃ (hpx : pi.val < X.cert.paths.val.length) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psS0 : certcheck_mach.path_check.P) (wS0 : U64) (cl : U64) (r : U32)
      (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (psE : certcheck_mach.path_check.P) (wE : U64)
      (arF : BeamcCore.Opt.ssa_sym.sym.Arena) (wF : U64),
      SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
      certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (.Raise cl r, arE, psE, wE) ∧
      certcheck_mach.path_check.raise_ok arE psE cl r (.Raise vc vr) wE = ok (opt_verify.VALID, arF, wF) ∧
      EndFacts X.f X.linked arF ∧
      ∃ ar6 st6, EndSt X ar st ar6 st6 ∧
        certcheck_mach.path_check.csr_raise_ok arF st6 = ok opt_verify.VALID := by
  obtain ⟨_, hpx, arS0, psS0, wS0, fo, arE, psE, wE, e', hs, hwalk, hte, hp, -, -, hcr⟩ := src_walk_end hA
  obtain rfl := hte.of_iter ht hpc hsg hi
  cases fo with
  | Bad x =>
    exfalso
    obtain ⟨_, _, arS0', psS0', wS0', fo', arE', psE', wE', hs', hwalk', hbad, -⟩ := src_walk_of_accepted hA
    obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
    have ew := Result.ok_injective (hwalk.symm.trans hwalk')
    simp only [Prod.mk.injEq] at ew
    obtain ⟨rfl, -⟩ := ew
    have := hbad x rfl
    subst this
    exact src_walk_nv hwalk rfl
  | Edge t a => obtain ⟨b, a', h⟩ := hp; cases h
  | Exit ts => obtain ⟨_, _, h, -⟩ := hp; cases exit_ok_run h
  | Raise cl r =>
    obtain ⟨arF, wF, h, hF⟩ := hp
    obtain ⟨arT, stT, ar6, st6, ar', w', hte', hes, hra, hcs⟩ := hcr cl r rfl
    obtain ⟨-, rfl, rfl⟩ := hte'.of_iter ht hpc hsg hi
    have e := Result.ok_injective (h.symm.trans hra)
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hpx, arS0, psS0, wS0, cl, r, arE, psE, wE, _, _, hs, hwalk, h, hF, ar6, st6, hes, hcs⟩

/-- **At the machine's `CallRt Raise` the source throws what the argument registers hold**: the class whose code is in
the second, and the reason the third represents; and in its frame the callee-saved registers' homes hold the entry
words. `pre`: the walk's arena extends the producer's (ON-ARM). -/
theorem raise_vals (R : Reads) (gcG : GcGrows) {e : opt_verify.seg.SegEnd} (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (hy : y.2.2.2.2 = true)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (I : Inv W.mf W.sigs W.atoms W.p0 X.segs.val[ci.val].steps.val W.arF (W.C ci))
    (en : EndsInv (W.C ci) X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (no : W.arF.overflow = false) (pre : W.arF.nodes.val <+: y.1.nodes.val) (hT : TgtPc X W pin ci σt y)
    {call : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some call) {k : U32}
    (hop : call.op = .CallRt .Raise k) {sigs : Sigs} (wf : WfTyped sigs X.f) :
    ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace) (a1 a2 : U8) (cl : U64) (cls : ExcClass)
      (o : FullSsa.Operand) (x : FullVal),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧
      (X.code.blocks σ1.currentModule)[σ1.frame.point.pc]? =
        some (.control (.throwException cls o (.constant .nil))) ∧
      o.read σ1.frame.regs = some x ∧ call.pB.ri.args.val[1]? = some a1 ∧ call.pB.ri.args.val[2]? = some a2 ∧
      exceptionClass cl = some cls ∧ σt.m.regs a1.val = BitVec.ofNat 64 cl.val ∧
      FullRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (σt.m.regs a2.val) x ∧
      (RaiseHomes.SavedUp X.abi.csr_slots.val X.prog σt pin.sp → ∀ r ∈ BeamcProofs.Sim.MachEv.Arch.x86.csrs,
        BeamcProofs.RouteB.Checker.Callee.homeCsr BeamcProofs.Sim.MachEv.Arch.x86 X.prog σt r = entryCsr r) := by
  obtain ⟨a1, a2, cls0, rsn, vc, vr, ar1, arC, stC, h1, h2, rfl, r1, r2, gr, s1, s2, n1, n2⟩ :=
    raise_end_at hsg I en hc hop hy hi
  obtain ⟨hpx, arS0, psS0, wS0, cl, r, arE, psE, wE, arF, wF, hs, hwalk, hra, fF, ar6, st6, hes, hcs⟩ :=
    walk_raise hA ht hpc hsg hi
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R ht hpc hsg hi (.inl ⟨_, _, rfl⟩) src
  obtain ⟨Es, arT, σ1, tr, bu, sb, t, A⟩ := src_end R gcG hA ht hpc hsg hi coh al src nl fa lk lf
    BeamcProofs.CertCheck.BootShape.termLane stat (fun _ h => by cases h) (fun _ _ h => by cases h) hs hpx hwalk
  obtain ⟨cls, o, x, hcls, hrow, hread, hden, hln⟩ := src_raise A wf
  have g : Fr arE arF := PathGrows.gt_raise_ok _ hra
  have bdF : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := fF.2.1; omega
  obtain ⟨st4, E, ρ, er, ev, ec, -⟩ := path_val R gcG ht hpc hsg hi coh zin al mvi lk lf hs hwalk (fun _ h => by cases h)
    rfl g fF
    A.envT A.lit A.names A.link A.vin A.noDead hreg hret al8 hnc
  -- the two words are the registers'
  obtain ⟨hseen, -, -⟩ := plainOp_at hT hc (fun h => by
    rcases h with ⟨_, _, -, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases hop.symm.trans h)
  rw [hseen] at ec ev
  have g0 : Fr arS0 arF := (PathGrows.gt_src_walk _ hwalk).trans g
  have fa0 : Facts arS0 := (PathGrows.endFacts_down g0 fF).1
  have ia : InArena (y.1, y.2.1) := (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG ht (.inl hy) fa).1
  obtain ⟨-, -, -, -, preY, -⟩ := src_end_st R gcG ht hs hpc hsg hi
  have hS := er.step
  have preS : W.arF.nodes.val <+: arS0.nodes.val := (pre.trans preY).trans hS.1.1.1
  have t1 : SStep (y.1, y.2.1) (arC, stC) := (substS R s1).1
  have t2 : SStep (arC, stC) (ar, st) := (substS R s2).1
  have t3 := BeamcProofs.CertCheck.SubstState.sstep_trans _ _ _ t2 hS
  have faC : Facts arC := BeamcProofs.CertCheck.Walk.facts_back t3.1 fa0
  obtain ⟨_, -, hi2⟩ := id r2
  have g1 : Grows ar1 W.arF := grows_trans (intern_grows hi2) gr
  have wc := sub_reg R r1 s1 n1 ia t3 fa0 (g1.1.trans preS) (ovf_of_grows g1 no) ec
  have wr := sub_reg R r2 s2 n2 (inArena_sstep t1 faC.2.2.1 ia) hS fa0 (gr.1.trans preS) (ovf_of_grows gr no) ec
  -- the homes, at the state `csr_raise_ok` read
  have tab := BeamcProofs.CertCheck.CsrHomesAt.homesTab_step
    (BeamcProofs.CertCheck.SubstState.sstep_trans _ _ _ t1 t3).1
    (BeamcProofs.CertCheck.CsrHomesWalk.homesTab_tgtAt R gcG ht (.inl hy))
  rw [(EdgeEnd.endRead_of_endSt hes er).2] at hcs
  -- what `raise_ok` compared
  obtain ⟨c', r', ar2, s, s', w, w', e1, himm, -, -, hwe⟩ := raise_ok_run hra
  cases e1
  obtain ⟨c'', r'', -, e2, -, rep⟩ := raise_ok_sound BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm hra fF.1.2.2.1 bdF
    ev.pv ev.hep ev.vsem ev.lt ev.vle ev.asound ev.moved ev.ws
  cases e2
  have g2 : Fr ar2 arF := PathGrows.gt_words_equal _ hwe
  have o2 : ar2.overflow = false := by
    cases h : ar2.overflow with
    | false => rfl
    | true => exact absurd (g2.1 h) (by rw [fF.1.2.2.1]; decide)
  have vcl := (BeamcProofs.CertCheck.AddSound.imm_node himm
    (BeamcProofs.SsaSym.Ext.ext_prefix (g2.2 fF.1.2.2.1 bdF)) o2
    (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal ev.pv fF.1.2.2.2.1)).1
  have leT : absArena arT <+: absArena arF :=
    (A.fr.2 A.fin.1 (by have := A.fin.2.1; omega)).trans (g.2 fF.1.2.2.1 bdF)
  have hr := rep x ((BeamcProofs.SsaSym.denote_prefix Es leT _ (BeamcProofs.SsaSym.Ext.denote_lt hden)).trans hden)
  rw [hln, wr] at hr
  refine ⟨σ1, tr, a1, a2, cl, cls, o, x, A.run, A.er, A.pk, hrow, hread, h1, h2, hcls, ?_, hr,
    fun up => RaiseHomes.homes_end ev ec tab (BeamcProofs.CertCheck.CsrHomesOk.raise_homes hcs) fa0 up⟩
  rw [← wc, vcl]
  exact (BeamcProofs.CertCheck.PathValBridge.ofNat_val cl).symm

end Vals

end BeamcProofs.CertCheck.RaiseVals
