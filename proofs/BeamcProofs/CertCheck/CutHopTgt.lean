import BeamcProofs.CertCheck.CutChecked
import BeamcProofs.CertCheck.BarrierRow

/-!
# The walk side of a silent hop (SEGPROD `Hop.tgt`, P4)

`iter_silent_next`: one iteration of the extracted target walk
(`certcheck_mach.next_event_loop.body`) that stays running moves the cursor to the step's `next`
(`Stutter`, `Join`, an infallible `Float`: the only kinds that do not stop at an event). With the
producer's links (`SegprodTrace.LinkAt`: the step's `next` is pushed by a call that follows the
step's call) this is where the machine's next call comes from in `Hop.tgt`.

`Hop.tgt` (`TgtPc` kept by a hop) in the two hops of `semOfTrace` (lead ruling 12-19 18:40):

* **an empty step** (`tgtPc_stay`): the machine does not move, and the walk's next step is pushed
  by the same call (`StaySel`, what the prophecy `E` counts);
* **a macro step** (`tgtPc_move`): the machine runs the absorbed prefix and the call `c`, landing
  where `c` leaves the walk (`CallLand`, the machine side: P4, `localOp` / `rtCall` by op class,
  a function call is no hop but a `Returns`); the walk's next step is pushed by a call reached from there over
  absorbed ops (`MoveSel`, from `LinkAt`'s `Follows` on its `exit` side).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck

/-- A branch that stops the walk (`running = false`) is no silent iteration. -/
local macro "stops" h:ident : tactic =>
  `(tactic| first
    | (ok_inj $h:ident; first | done | exact absurd $h:ident.2.2.2.2 (by simp))
    | (split at $h:ident <;> (ok_inj $h:ident; first | done | exact absurd $h:ident.2.2.2.2 (by simp))))

/-- A silent iteration's cursor moves to the step's `next`. -/
local macro "moves" h:ident hs:ident : tactic =>
  `(tactic| (ok_inj $h:ident; obtain ⟨-, -, hc, -, -⟩ := $h:ident; exact ⟨_, $hs:ident, by rw [← hc]⟩))

/-- **A silent iteration moves the cursor to the step's `next`.** -/
theorem body_silent_next {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st' : certcheck_mach.MState}
    {cur' : certcheck_mach.Cursor} {ev' : certcheck_mach.Ev}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (cont (ar', st', cur', ev', true))) :
    ∃ stp, s.steps.val[cur.step.val]? = some stp ∧ cur'.step = stp.next := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte] at h
  split at h
  · stops h
  peel_bind h as i with hi
  split at h
  · stops h
  peel_bind h as i2 with hi2
  peel_bind h as stp with hstp
  have hs := step_at hi2 hstp
  split at h
  · -- Float
    split at h
    · -- fallible: every outcome is an event
      peel_bind h
      split at h
      · stops h
      peel_bind h
      peel_bind h
      split at h
      · stops h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as ⟨p, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · stops h
      split at h
      · stops h
      · peel_bind h as ⟨b, ar2, st2⟩
        try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
        split at h
        · stops h
        · stops h
    · peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · moves h hs
      · stops h
  · -- Stutter
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · moves h hs
    · stops h
  · -- Barrier
    -- BIFCMP-ROW-TRUSTED (a): the boundary is read from the runtime row (`BarrierRow`)
    rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
    simp only [decide_eq_true_eq] at h
    split at h
    · peel_bind h as ⟨a, ar0, st0⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h as hb
      split at h
      · stops h
      -- CMP-OPERANDS: both operands are terms
      peel_bind h
      split at h
      swap
      · stops h
      peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · peel_bind h as carry
        peel_bind h as st2
        peel_bind h as _
        stops h
      · stops h
    peel_bind h as ⟨a, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    peel_bind h as b
    split at h
    · stops h
    peel_bind h as b1
    split at h
    · stops h
    peel_bind h as v
    stops h
  · -- Gc
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · stops h
    · stops h
  · -- Branch
    peel_bind h
    split at h
    · stops h
    peel_bind h
    peel_bind h
    split at h
    · stops h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h as ⟨c, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · stops h
    peel_bind h as ⟨ar2, st2⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · stops h
    · stops h
  · -- Join
    peel_bind h as ⟨b, ar1, st1⟩
    try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
    split at h
    · moves h hs
    · stops h
  · -- End
    peel_bind h as o
    split at h
    · stops h
    peel_bind h as ⟨o1, ar1, st1⟩
    rcases o1 with _ | r
    · change ok _ = _ at h; stops h
    change (Std.bind _ _) = _ at h
    peel_bind h as b
    split at h
    · stops h
    stops h

/-- **A silent walk iteration** (`Iter` to a running state) moves the cursor to the step's
`next`. -/
theorem iter_silent_next {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true) :
    ∃ stp, s.steps.val[y.2.2.1.step.val]? = some stp ∧ y'.2.2.1.step = stp.next := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running h
  rcases y with ⟨ar, st, cur, ev, run⟩
  rcases y' with ⟨ar', st', cur', ev', run'⟩
  simp only at hy hr
  subst hy hr
  exact body_silent_next h

section HopTgt

variable {World : Type}

open BeamcProofs.CertCheck.SegprodTrace (Call Absorb Pt)

/-- **The machine side of a macro step** (`CallLand`, SEGPROD, P4; lead ruling 12-19 18:40): from
`σt`, whose op reaches call `c`'s (of the producer's table `W`) over absorbed ops at offset `d`
with the pins and both directions of `entered`, the hop to `σt'` runs the absorbed prefix and
`c`'s op and lands where `c` leaves the walk (`c.exit`), in the same function, with the pins moved
to `c`'s new offset (for the next call's register roles) and `EnterInv` / `Unent` there. Proved by
op class: a local op (`MachStep`) and a runtime call (`RowSat`) by P4
(`SegprodAbsorbStep.macro_run` gives the `EnterInv` / `Unent` half); a compiled function's call is no
hop but a `Returns` (`BarTgtRun.callTgt_run`). `c` is the walk step's call and `c'` its successor's, both in `W`'s
table of segment `ci` (reviewer B P1 12-19 18:10: an absorbed chain passes other calls' entries). -/
def CallLand (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ (c c' : Call W.mf W.sigs W.atoms) (d : Std.I64) (e : Pt),
    W.C ci y.2.2.1.step.val = some c → W.C ci y'.2.2.1.step.val = some c' →
    X.prog.funcs[X.func]? = some W.mf.ops.val → σt.func = X.func →
    Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry →
    σt.m.regs c.pB.ri.ctx.val = pin.ctx → σt.m.regs c.pB.ri.sp.val = pin.sp + d.bv →
    BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt d.val →
    (BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch X.func) σt d.val ∨ EndOp c.op) →
    c.exit = some e →
    σt'.func = X.func ∧ σt'.m.pc = e.1 ∧
      σt'.m.regs c'.pB.ri.ctx.val = pin.ctx ∧ σt'.m.regs c'.pB.ri.sp.val = pin.sp + e.2.bv ∧
      BeamcProofs.RouteB.E2.EnterInv W.mf.frame_size.val σt' e.2.val ∧
      (BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch X.func) σt' e.2.val ∨ EndOp c'.op)

/-- **The walk's next step after a macro step** (`MoveSel`, part of `HopSel`'s `E`, for the
producer's table `W` of segment `ci`: at `E k` the walk's next step is not one the current call
pushed): its call is reached from where the current call leaves the walk, over absorbed ops
(`LinkAt`'s `Follows`, `exit` side), which stop at a cut `Label` there (`Stop`), at its first step if it is a tail resolver call
(`SegprodTrace.Inv.ent`). -/
def MoveSel (W : SegCalls) (ci : Std.Usize) (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∀ c : Call W.mf W.sigs W.atoms, W.C ci y.2.2.1.step.val = some c →
    ∃ c' e, W.C ci y'.2.2.1.step.val = some c' ∧ c.exit = some e ∧
      Absorb W.mf W.sigs W.atoms W.p0 e c'.entry ∧ SegprodTrace.Stop W.mf W.p0 e c'.entry ∧
      (TailRes W c' → y'.2.2.1.step.val = c'.pB.steps.val.length)

/-- **The walk's next step after an empty step** (`StaySel`, part of `HopSel`'s `E`, for `W`'s
segment `ci`: below `E k` the walk's next step is one more the current call pushed,
`OriginAt.inCall`). -/
def StaySel (W : SegCalls) (ci : Std.Usize) (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∀ c : Call W.mf W.sigs W.atoms, W.C ci y.2.2.1.step.val = some c → W.C ci y'.2.2.1.step.val = some c

/-- **`Hop.tgt` at an empty step**: the machine stays, the walk's next step has the same call. -/
theorem tgtPc_stay {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt : BeamcProofs.Sim.MachEv.State World} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (ht : TgtPc X W pin ci σt y) (sel : StaySel W ci y y')
    (nt : ∀ c, W.C ci y.2.2.1.step.val = some c → ¬ TailRes W c)
    (ne : ∀ c, W.C ci y.2.2.1.step.val = some c → ¬ EdgeStep W c y.2.2.1.step.val)
    (ne' : ∀ c, W.C ci y.2.2.1.step.val = some c →
      (HandlerClobStep W c y.2.2.1.step.val → y'.2.2.1.step.val = y.2.2.1.step.val + 1) ∧
      (¬ HandlerClobStep W c y.2.2.1.step.val → ¬ EdgeStep W c y'.2.2.1.step.val) ∧
      (¬ HandlerClobStep W c y.2.2.1.step.val → ¬ HandlerClobStep W c y'.2.2.1.step.val)) :
    TgtPc X W pin ci σt y' := by
  obtain ⟨hf, hs, c, d, hops, hinv, hc, ha, hctx, hsp, hen, hun⟩ := ht
  -- a tail resolver's steps are each one machine hop: no empty step stays in its call
  have tl : TailAt W c σt d y → TailAt W c σt d y' := fun h => absurd h.1 (nt c hc)
  refine ⟨hf, hs, c, d, hops, hinv, sel c hc, ?_, hctx, hsp, hen, hun.imp_right (Or.imp_right tl)⟩
  rcases ha with h | h | ed
  · exact .inl ⟨h.1, fun ht => absurd ht (nt c hc), h.2.2.imp_right fun h0 =>
      ⟨h0.1, (ne' c hc).2.1 h0.2.2, (ne' c hc).2.2 h0.2.2⟩⟩
  · exact .inr (.inl (tl h))
  · rcases ed.1 with hE | hCl
    · exact absurd hE (ne c hc)
    · have heq := (ne' c hc).1 hCl
      obtain ⟨hd, hop, hj, b, b', -, -, hb', hb'k⟩ := hCl
      exact .inr (.inr ⟨.inl ⟨hd, hop, b', by rw [heq]; exact hb', hb'k⟩, ed.2⟩)

/-- **`Hop.tgt` at a macro step**: the machine lands where the call leaves the walk
(`CallLand`), and the walk's next call is reached from there (`MoveSel`). -/
theorem tgtPc_move {X : CutCtx World} {W : SegCalls} {pin : EntryPin} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (ht : TgtPc X W pin ci σt y) (sel : MoveSel W ci y y') (land : CallLand X W pin ci y y' σt σt') :
    TgtPc X W pin ci σt' y' := by
  obtain ⟨hf, hs, c, d, hops, hinv, hc, ha, hctx, hsp, hen, hun⟩ := ht
  obtain ⟨c', e, hc', hx, ha', hst, en⟩ := sel c hc
  -- a tail resolver returns `Done`: it has no exit, so no macro step leaves it
  have ntail : ¬ TailAt W c σt d y := fun ⟨⟨hr, _⟩, _⟩ => by
    simp [SegprodTrace.Call.exit, hr] at hx
  -- a `Jcc` that pushed a cut edge (or its `handler_jcc` clobber) returns `Done` too
  have nedge : ¬ EdgeAt W c σt d y := by
    rintro ⟨⟨hr, _⟩ | ⟨hr, _⟩, _⟩ <;> simp [SegprodTrace.Call.exit, hr] at hx
  have ha0 : SegprodTrace.Absorb W.mf W.sigs W.atoms W.p0 (σt.m.pc, d) c.entry :=
    (ha.resolve_right fun h => h.elim ntail nedge).1
  have hun0 : BeamcProofs.RouteB.E2.Unent (X.prog.saved X.arch X.func) σt d.val ∨ EndOp c.op :=
    hun.imp_right (fun h => h.resolve_right ntail)
  obtain ⟨hf', hpc', hctx', hsp', hen', hun'⟩ := land c c' d e hc hc' hops hf ha0 hctx hsp hen hun0 hx
  refine ⟨hf', hs, c', e.2, hops, hinv, hc', .inl ⟨?_, en, .inl ?_⟩, hctx', hsp', hen', hun'.imp_right .inl⟩
  · rw [hpc']
    exact ha'
  · rw [hpc']
    exact hst

/-- **The producer's link at a silent step**: the step's call `c` and its successor's call `c'`
in `W`'s table, with `c'` following `c` (`LinkAt`: the same call, or reached from `c`'s exit over
absorbed ops). -/
theorem link_silent {W : SegCalls} {ci : Std.Usize} {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE) :
    ∃ c c', W.C ci y.2.2.1.step.val = some c ∧ W.C ci y'.2.2.1.step.val = some c' ∧
      SegprodTrace.Follows W.p0 c c' := by
  obtain ⟨stp, hs, hn⟩ := iter_silent_next hi hr
  obtain ⟨c, hc, -, hl, -⟩ := I.get _ _ hs
  obtain ⟨c', hc', hf⟩ := hl (hn ▸ hnx)
  exact ⟨c, c', hc, hn ▸ hc', hf⟩

/-- **`StaySel` from the producer's link**: at a silent step whose successor has the same call
(what `E` counts below `E k`). -/
theorem staySel_of {W : SegCalls} {ci : Std.Usize} {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE)
    (same : ∀ c c', W.C ci y.2.2.1.step.val = some c → W.C ci y'.2.2.1.step.val = some c' → c' = c) :
    StaySel W ci y y' := by
  intro c hc
  obtain ⟨c0, c', hc0, hc', -⟩ := link_silent I hi hr hnx
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  rw [hc', same _ _ hc hc']

/-- A tail resolver call (`TailRes`) is the producer's `TailCall`. -/
theorem tailCall_of_tailRes {W : SegCalls} {c : Call W.mf W.sigs W.atoms} (h : TailRes W c) :
    SegprodTrace.TailCall c := by
  exact ⟨h.1, h.2.1⟩

/-- **`MoveSel` from the producer's link**: at a silent step whose successor has another call
(what `E` counts at `E k`), `Follows` is on its `exit` side. -/
theorem moveSel_of {W : SegCalls} {ci : Std.Usize} {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (I : SegprodTrace.Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci))
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s choices y y') (hr : y'.2.2.2.2 = true)
    (hnx : y'.2.2.1.step ≠ opt_verify.seg.NONE)
    (diff : ∀ c c', W.C ci y.2.2.1.step.val = some c → W.C ci y'.2.2.1.step.val = some c' → c' ≠ c) :
    MoveSel W ci y y' := by
  intro c hc
  obtain ⟨c0, c', hc0, hc', hf⟩ := link_silent I hi hr hnx
  rw [hc] at hc0
  obtain rfl := Option.some.inj hc0
  rcases hf with e | ⟨e, hx, ha, hst⟩
  · exact absurd e.symm (diff _ _ hc hc')
  · refine ⟨c', e, hc', hx, ha, hst, fun _ => ?_⟩
    -- the producer links another call's step to a call's first step only
    obtain ⟨stp, hs, hn⟩ := iter_silent_next hi hr
    have h := (I.ent _ stp c hs hc).1 (hn ▸ hnx) c' (by rw [← hn]; exact hc') (diff _ _ hc hc')
    rw [hn]
    exact h

/-- **The machine side of a tail resolver's `Float`** (SEGPROD, P4; LV / Fable / B 12-22): the
walk at a step of a tail resolver call (`TailRes`), the hop is its `FrameExit` (`c.pos + 3` to
`c.pos + 4`, MACRO-FACTS' tail window: the call stays, the machine moves): the position after it is
`TgtPc` at the `TailJmpInd`. Given by `TailLandOf.tailLand_of` (P4). -/
def TailLand (X : CutCtx World) (W : SegCalls) (pin : EntryPin) (ci : Std.Usize)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ c : Call W.mf W.sigs W.atoms, W.C ci y.2.2.1.step.val = some c → TailRes W c →
    TgtPc X W pin ci σt y → TgtPc X W pin ci σt' y'

/-- **P4's selection for `Hop.tgt`** (`HopSel`'s `tgt` part, with the prophecy `E` true to the walk
over the producer's table `W`), for a silent step (`y'` running; `Hop.tgt`'s scope): an empty step
(`e < E k`) meets a walk step whose successor the same call pushed, a macro step (`e = E k`) one
whose successor is reached from where the call leaves the walk, with the machine landing there
(`CallLand`). -/
def TgtSel (X : CutCtx World) (W : SegCalls) {mabi : BeamcProofs.Sim.MachEv.Abi}
    (T : CutChecked.MTrace X mabi) (E : Nat → Nat) (pin : EntryPin) (ci : Std.Usize)
    (k k' : Nat × Nat) (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  y'.2.2.2.2 = true →
    (k.2 < E k.1 → StaySel W ci y y' ∧
      ∀ c, W.C ci y.2.2.1.step.val = some c →
        ¬ TailRes W c ∧ ¬ EdgeStep W c y.2.2.1.step.val ∧
        (HandlerClobStep W c y.2.2.1.step.val → y'.2.2.1.step.val = y.2.2.1.step.val + 1) ∧
        (¬ HandlerClobStep W c y.2.2.1.step.val → ¬ EdgeStep W c y'.2.2.1.step.val) ∧
        (¬ HandlerClobStep W c y.2.2.1.step.val → ¬ HandlerClobStep W c y'.2.2.1.step.val)) ∧
    (k.2 = E k.1 → (MoveSel W ci y y' ∧ CallLand X W pin ci y y' (T.st k.1) (T.st k'.1)) ∨
      ((∃ c, W.C ci y.2.2.1.step.val = some c ∧ TailRes W c) ∧
        TailLand X W pin ci y y' (T.st k.1) (T.st k'.1)))

/-- **`Hop.tgt` for a hop of `semOfTrace`** from P4's selection: the empty step keeps the machine
state (`tgtPc_stay`), the macro step lands it (`tgtPc_move`). -/
theorem hop_tgt {X : CutCtx World} {W : SegCalls} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {E : Nat → Nat} {k k' : Nat × Nat} {ev}
    {ci : Std.Usize} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (hop : T.hop B E k ev k') (sel : ∀ pin, TgtSel X W T E pin ci k k' y y') (pin : EntryPin)
    (hr : y'.2.2.2.2 = true) :
    TgtPc X W pin ci (T.st k.1) y → TgtPc X W pin ci (T.st k'.1) y' := by
  intro ht
  unfold CutChecked.MTrace.hop at hop
  rcases hop with ⟨hlt, rfl, -, -⟩ | ⟨heq, -, -⟩
  · obtain ⟨ss, nt⟩ := (sel pin hr).1 hlt
    exact tgtPc_stay ht ss (fun c h => (nt c h).1) (fun c h => (nt c h).2.1) (fun c h => (nt c h).2.2)
  · rcases (sel pin hr).2 heq with ⟨ms, land⟩ | ⟨⟨c, hc, htr⟩, tland⟩
    · exact tgtPc_move ht ms land
    · exact tland c hc htr ht

/-- **`Hop.tgt` for a step of the activation** (`astep`, the step of `semOfTrace`): a macro hop
by `hop_tgt`; a call with its return (`Returns`) is a barrier, a walk event, never a silent step
(`ncall`, the walk's side: the call's `Barrier` stops the walk). -/
theorem astep_tgt {X : CutCtx World} {W : SegCalls} {mabi : BeamcProofs.Sim.MachEv.Abi}
    {T : CutChecked.MTrace X mabi} {B : Nat → Prop} {E : Nat → Nat} {k k' : Nat × Nat} {ev}
    {ci : Std.Usize} {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (hop : T.astep B E k ev k') (sel : ∀ pin, TgtSel X W T E pin ci k k' y y') (pin : EntryPin)
    (hr : y'.2.2.2.2 = true)
    (ncall : (∃ kr, T.Returns B E k kr ∧ k' = (kr, 0)) → y'.2.2.2.2 ≠ true) :
    TgtPc X W pin ci (T.st k.1) y → TgtPc X W pin ci (T.st k'.1) y' := by
  rcases hop with h | ⟨kr, hR, hk, -⟩
  · exact hop_tgt h sel pin hr
  · exact absurd hr (ncall ⟨kr, hR, hk⟩)

end HopTgt

end BeamcProofs.CertCheck.CutWalk
