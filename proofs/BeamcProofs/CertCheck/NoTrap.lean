import BeamcProofs.CertCheck.EndReady
import BeamcProofs.CertCheck.SegprodGoto
import BeamcProofs.CertCheck.SegEnds
import BeamcProofs.RouteB.Checker.MidState

/-!
# No running activation is at a `Trap` (DEAD-NO-TRAP; LV)

`Trap` is what the code generator emits for `SsaTerm::Unreachable`. The producer absorbs none (`one_op_ng_Trap`)
and pushes one `End` step with the segment end `Unreachable` for it (`trap_step`). So where the cut walk's
invariant holds and the machine is at a `Trap`, the walk's current step is that `End` (`trap_current`) and its
next iteration stops at `Unreachable` (`iter_at_end`), which the source excludes (`EndReady.no_unreachable`).

`no_trap_here` holds at every machine state with `InvBody`: a walk boundary, and a state between two of them
that `MidState` moves it to. The states inside a resolver's window, a cold stub or the propagation code are at
ops of a fixed shape, none a `Trap` (MACRO-FACTS).

`ends`: the call table's segment ends (`EndsInv`), which come out of the producer with the table itself
(`SegLink`, SEG-ENDS, P4).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.SegprodTrace (Call SymStep OriginAt)
open BeamcProofs.RouteB.Cut.Word (ArOK)
open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- **A `Trap`'s call pushes one step**, the `End` whose segment end is `Unreachable`. -/
theorem trap_call {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (Std.U32 × Std.U32)}
    {atoms : Slice String} (c : Call mf sigs atoms) (hop : c.op = .Trap) :
    ((∀ o, c.r ≠ .Ok o) ∧ c.pA.steps.val = c.pB.steps.val) ∨
      (c.r = .Ok .Done ∧ c.pA.steps.val.length = c.pB.steps.val.length + 1 ∧
        (∀ b, c.pA.steps.val[c.pB.steps.val.length]? = some b → b.kind = .End) ∧
        ∃ i : Std.U32, i.val = c.pB.steps.val.length ∧
          c.pA.ends.val = c.pB.ends.val ++ [(i, .Unreachable)]) := by
  have h := c.eq
  rw [hop] at h
  unfold mach_verify.segprod.one_op at h
  try dsimp only at h
  obtain ⟨⟨r, p1⟩, hpe, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨cf, hcf, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  rcases BeamcProofs.CertCheck.SegprodTrace.push_end_ok hpe with ⟨hr, rfl⟩ | ⟨i, rfl, hi, hst, -, hen⟩
  · left
    cases r with
    | Ok x => exact absurd rfl (hr x)
    | Err x =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
      have hcf' := Result.ok_injective hcf
      subst hcf'
      obtain ⟨r2, hr2, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h2
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, -⟩ := e
      exact ⟨fun o => by rw [← e1]; exact BeamcProofs.CertCheck.SegprodTrace.from_residual_err hr2 o,
        by rw [← e2]⟩
  · right
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    obtain ⟨⟨p2, f1⟩, hl, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, -⟩ := e
    obtain ⟨mono, len, -, hen2⟩ := BeamcProofs.CertCheck.SegprodTrace.link_mono hl
    refine ⟨e1.symm, by rw [← e2, len, hst]; simp, fun b hb => ?_, i, hi, by rw [← e2, hen2, hen]⟩
    obtain ⟨b', hb', same⟩ := mono.get c.pB.steps.val.length
      (BeamcProofs.CertCheck.SegprodTrace.fresh .End (alloc.vec.Vec.new _)) (by rw [hst]; simp)
    rw [← e2] at hb
    obtain rfl := Option.some.inj (hb'.symm.trans hb)
    have hk := same.1
    generalize b'.kind = k at hk
    cases k <;> simp_all [BeamcProofs.CertCheck.SegprodTrace.skel, BeamcProofs.CertCheck.SegprodTrace.fresh]

/-- **The step a `Trap`'s call has in the segment** is its `End`, at the index of its segment end. -/
theorem trap_step {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (Std.U32 × Std.U32)}
    {atoms : Slice String} {c : Call mf sigs atoms} (hop : c.op = .Trap) {arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {j : Nat} {a : SymStep} (o : OriginAt c arF j a) :
    a.kind = .End ∧ ∃ i : Std.U32, i.val = j ∧ c.pA.ends.val = c.pB.ends.val ++ [(i, .Unreachable)] := by
  rcases trap_call c hop with ⟨hr, hs⟩ | ⟨hr, len, hk, i, hi, hen⟩
  · exfalso
    cases o with
    | stepped h => exact hr _ h
    | inCall lo hb =>
      rw [hs] at hb
      have := (List.getElem?_eq_some_iff.mp hb).1
      omega
  · cases o with
    | stepped h => rw [hr] at h; cases h
    | @inCall lo b hb same =>
      have hj := (List.getElem?_eq_some_iff.mp hb).1
      obtain rfl : j = c.pB.steps.val.length := by omega
      refine ⟨?_, i, hi, hen⟩
      have h1 := hk b hb
      have h2 := same.1
      rw [h1] at h2
      generalize a.kind = k at h2
      cases k <;> simp_all [BeamcProofs.CertCheck.SegprodTrace.skel]

/-- **Where the walk's current call is a `Trap`'s**, the current step is its `End`. -/
theorem trap_end {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt : MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : TgtPc X W pin ci σt y)
    {c : Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c) (hct : c.op = .Trap) :
    ∃ (hs : ci.val < X.segs.val.length) (stp : SymStep),
      X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some stp ∧
      stp.kind = .End ∧ c.pA.ends.val = c.pB.ends.val ++ [(y.2.2.1.step, .Unreachable)] := by
  obtain ⟨-, hs, _, _, -, hI, -, -, -⟩ := h
  have hlt := hI.lt hc
  obtain ⟨c', hc', o, -⟩ := hI.get _ _ (List.getElem?_eq_getElem hlt)
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨hk, i, hi, hen⟩ := trap_step hct o
  obtain rfl : i = y.2.2.1.step := UScalar.eq_of_val_eq hi
  exact ⟨hs, _, List.getElem?_eq_getElem hlt, hk, hen⟩

/-- **At a `Trap` the walk's current step is its `End`.** -/
theorem trap_current {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt : MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : TgtPc X W pin ci σt y)
    (hop : X.prog.opAt σt.func σt.m.pc = some .Trap) :
    ∃ c : Call W.mf W.sigs W.atoms, W.C ci y.2.2.1.step.val = some c ∧ c.op = .Trap := by
  obtain ⟨hf, hs, c, d, hfn, hI, hc, ha, -⟩ := h
  have hfn' : X.prog.funcs[σt.func]? = some W.mf.ops.val := by rw [hf]; exact hfn
  have hct : c.op = .Trap := by
    rcases ha with ha | tl
    · generalize hx : (σt.m.pc, d) = x at ha
      cases ha with
      | refl =>
        have hp : σt.m.pc = c.pos.val := congrArg Prod.fst hx
        have := BeamcProofs.CertCheck.SegprodTrace.call_opAt c hfn' hp
        rw [hop] at this
        exact (Option.some.inj this).symm
      | goto ca hx' hr np lp rest =>
        exfalso
        have hp : σt.m.pc = ca.pos.val := congrArg Prod.fst (hx.trans hx'.symm)
        have := BeamcProofs.CertCheck.SegprodTrace.call_opAt ca hfn' hp
        rw [hop] at this
        have e : ca.op = .Trap := (Option.some.inj this).symm
        rcases BeamcProofs.CertCheck.SegprodTrace.goto_op ca hr with ⟨l, h⟩ | ⟨l, h⟩ | ⟨_, l, h⟩ | ⟨_, _, h⟩ <;>
          (rw [e] at h; cases h)
    · exfalso
      rcases BeamcProofs.RouteB.Checker.MidState.tailAt_op hfn' tl with ⟨n, h⟩ | ⟨r, h⟩ <;>
        (rw [hop] at h; cases h)
  exact ⟨c, hc, hct⟩

set_option maxHeartbeats 1000000 in
/-- **An iteration at an `End` step whose segment end is `Unreachable`** stops there, or fails. -/
theorem iter_at_end {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y z : BeamcProofs.RouteB.Checker.Walk.WState} {stp : SymStep}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y z)
    (hs : s.steps.val[y.2.2.1.step.val]? = some stp) (hk : stp.kind = .End)
    (he : certcheck_mach.end_of s y.2.2.1.step = ok (some .Unreachable)) :
    z.2.2.2.2 = false ∧ ((∃ k, z.2.2.2.1 = .Bad k) ∨ z.2.2.2.1 = .End y.2.2.1.step .Unreachable) := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running h
  obtain ⟨ar, st, cur, ev, run⟩ := y
  obtain ⟨ar', st', cur', ev', run'⟩ := z
  simp only at hr hs he
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at h
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · ok_inj h; exact ⟨h.2.2.2.2.symm, .inl ⟨_, h.2.2.2.1.symm⟩⟩
  peel_bind h as i2a with hi2a
  split at h
  · ok_inj h; exact ⟨h.2.2.2.2.symm, .inl ⟨_, h.2.2.2.1.symm⟩⟩
  peel_bind h as i2 with hi2
  peel_bind h as stp0 with hstp
  have hs0 := step_at hi2 hstp
  obtain rfl := Option.some.inj (hs.symm.trans hs0)
  rw [hk] at h
  simp only at h
  rw [he] at h
  simp only [Std.bind_ok, certcheck_mach.resolve_end, uncurry_apply_pair] at h
  peel_bind h as b
  split at h
  · ok_inj h; exact ⟨h.2.2.2.2.symm, .inl ⟨_, h.2.2.2.1.symm⟩⟩
  · ok_inj h; exact ⟨h.2.2.2.2.symm, .inr h.2.2.2.1.symm⟩

/-- **Where the walk's invariant holds its current call is no `Trap`'s.** The machine need not be at that call
yet: the run may still be on the ops absorbed before it (`RouteB/Checker/NoTrapRun.lean`). -/
theorem no_trap_call (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets} {W : SegCalls}
    {σs : State World} {σt : MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (fa : Facts y.1)
    (ends : ∀ hs : ci.val < X.segs.val.length, BeamcProofs.CertCheck.SegprodTrace.EndsInv (W.C ci)
      X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (MachEv.heapView X.arch X.prog σt) .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → Es.names = X.names.names → Statics X Es)
    (fin : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → ArOK arE)
    (typed : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS,
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS)) :
    ∀ cl, W.C ci y.2.2.1.step.val = some cl → cl.op ≠ .Trap := by
  intro cl hc hct
  have hpcT : TgtPc X W pin ci σt y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  obtain ⟨hs, stp, hst, hk, hen⟩ := trap_end hpcT hc hct
  have he := BeamcProofs.CertCheck.SegEnds.end_of_call (ends hs) hc hen
  -- the accepted walk goes on from here
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, _, hstart, -⟩ := src_walk_end hA
  obtain ⟨hpc, hsg, arE, stE, curE, stpE, e, psE, run, -⟩ := tgt_rest R ht hy hstart
  rcases Relation.ReflTransGen.cases_head run with h | ⟨d, h, rest⟩
  · have := congrArg (fun x : RState => x.1.2.2.2.2) h
    simp only [hy] at this
    cases this
  cases h with
  | event h => cases hy
  | @iter _ z _ hi =>
    obtain ⟨hz, ⟨k, hev⟩ | hev⟩ := iter_at_end hi hst hk he
    · -- a failure does not go on to the path's end
      obtain ⟨ar', st', cur', ev', run'⟩ := z
      simp only at hz hev
      subst hz hev
      rcases Relation.ReflTransGen.cases_head rest with h | ⟨d, h, -⟩
      · simp at h
      · cases h with
        | iter h => have := BeamcProofs.RouteB.Checker.Walk.iter_running h; cases this
        | event h =>
          have hv : k = opt_verify.VALID := by
            unfold certcheck_mach.path_check.tgt_event at h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            exact e.1.1
          obtain ⟨ar1, st1, cur1, ev1, run1⟩ := y
          simp only at hy
          subst hy
          exact BeamcProofs.CertCheck.CutEndLabel.body_bad hi rfl hv
    · obtain ⟨ar', st', cur', ev', run'⟩ := z
      simp only at hz hev
      subst hz hev
      exact no_unreachable R gcG hA ht hpc hsg hi hb fa lk lf termL stat fin typed

/-- **DEAD-NO-TRAP where the walk's invariant holds**: the machine is at no `Trap`. -/
theorem no_trap_here (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets} {W : SegCalls}
    {σs : State World} {σt : MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT) (fa : Facts y.1)
    (ends : ∀ hs : ci.val < X.segs.val.length, BeamcProofs.CertCheck.SegprodTrace.EndsInv (W.C ci)
      X.segs.val[ci.val].steps.val X.segs.val[ci.val].ends.val)
    (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (MachEv.heapView X.arch X.prog σt) .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → Es.names = X.names.names → Statics X Es)
    (fin : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
      fo arE psE wE, certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE) → ArOK arE)
    (typed : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS,
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS →
      BeamcProofs.SsaSym.TypedOps X.f (absArena arS)) :
    X.prog.opAt σt.func σt.m.pc ≠ some .Trap := by
  intro hop
  have hpcT : TgtPc X W pin ci σt y := by
    obtain ⟨_, _, _, -, -, -, -, -, -, h⟩ := hb
    exact h
  obtain ⟨cl, hc, hct⟩ := trap_current hpcT hop
  exact no_trap_call R gcG hA ht hy hb fa ends lk lf termL stat fin typed cl hc hct

end BeamcProofs.CertCheck.CutWalk
