import BeamcProofs.CertCheck.CutWalk

/-!
# The walk side of a silent hop (SEGPROD `Hop.tgt`, P4)

`iter_silent_next`: one iteration of the extracted target walk
(`certcheck_mach.next_event_loop.body`) that stays running moves the cursor to the step's `next`
(`Stutter`, `Join`, an infallible `Float`: the only kinds that do not stop at an event). With the
producer's links (`SegprodTrace.LinkAt`: the step's `next` is pushed by a call that follows the
step's call) this is where the machine's next call comes from in `Hop.tgt`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck

/-- A branch that stops the walk (`running = false`) is no silent iteration. -/
local macro "stops" h:ident : tactic =>
  `(tactic| (ok_inj $h:ident; exact absurd $h:ident.2.2.2.2 (by simp)))

/-- A silent iteration's cursor moves to the step's `next`. -/
local macro "moves" h:ident hs:ident : tactic =>
  `(tactic| (ok_inj $h:ident; obtain ⟨-, -, rfl, -, -⟩ := $h:ident; exact ⟨_, $hs:ident, rfl⟩))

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
      · split at h
        · stops h
        · stops h
      · peel_bind h as ⟨b, ar2, st2⟩
        try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
        split at h
        · split at h
          · stops h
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
    split at h
    · peel_bind h as ⟨a, ar0, st0⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      peel_bind h as hb
      split at h
      · stops h
      peel_bind h as ⟨b, ar1, st1⟩
      try (first | change (ite _ _ _) = _ at h | change (Std.bind _ _) = _ at h)
      split at h
      · peel_bind h as carry
        peel_bind h as st2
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

end BeamcProofs.CertCheck.CutWalk
