import BeamcProofs.CertCheck.SegprodGrows

/-!
# E2 `SegSound`, layer 2: every produced step has an origin (P4)

Each step of a segment the producer returns was pushed by one successful `one_op` call (`Call`):
either by the walk right after a call that returned `Step kind ws` (`Origin.stepped`: the step is
`fresh kind ws`, up to `next` / a branch's arms), or inside the call (`Origin.inCall`: an `End`, a
branch, a clobber, a `Gc`, a barrier). The arena the call left is a prefix of the producer's final
arena. The origin carries the call's equation, so the per-op lemmas (V2's `e2_X`, …) apply to it.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)

/-! ## Layer 2: where every step comes from -/

theorem cloneAlu' (op : beamc_core.mach.AluOp) : mach.AluOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
theorem cloneShift' (op : beamc_core.mach.ShiftOp) :
    mach.ShiftOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
theorem cloneCond' (op : beamc_core.mach.Cond) : mach.Cond.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
theorem cloneSymbol' (op : beamc_core.mach.RtSym) : mach.RtSym.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
theorem cloneReference' (op : beamc_core.mach.SymRef) :
    mach.SymRef.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl
theorem cloneFloatBin' (op : beamc_core.mach.FloatBin) :
    mach.FloatBin.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> rfl

/-- Cloning a MachOp is the identity. -/
theorem cloneOp' (op : beamc_core.mach.MachOp) : mach.MachOp.Insts.CoreCloneClone.clone op = ok op := by
  cases op <;> simp [mach.MachOp.Insts.CoreCloneClone.clone, cloneAlu', cloneShift', cloneCond',
    cloneSymbol', cloneReference', cloneFloatBin', bind_ok, lift]

variable (mf : BeamcCore.Mach.mach.PhysMachFunction) (sigs : Slice (U32 × U32)) (atoms : Slice String)

/-- **One successful `one_op` call** on op `pos` of `mf`, which has no arithmetic call (`NoArith`): the producer
state, arena, offset and walk bookkeeping before (`B`) and after (`A`). -/
structure Call where
  pB : mach_verify.segprod.Prod
  arB : XA
  op : beamc_core.mach.MachOp
  pos : Usize
  sp : I64
  start : Usize
  onPath : alloc.vec.Vec U32
  first : U32
  prev : U32
  sub : alloc.vec.Vec mach_verify.segprod.Task
  r : core.result.Result mach_verify.segprod.Op U16
  pA : mach_verify.segprod.Prod
  arA : XA
  sp' : I64
  onPath' : alloc.vec.Vec U32
  first' : U32
  prev' : U32
  sub' : alloc.vec.Vec mach_verify.segprod.Task
  noArith : NoArith mf
  atOp : mf.ops.val[pos.val]? = some op
  eq : mach_verify.segprod.one_op pB mf sigs atoms arB op pos sp start onPath first prev sub =
    ok (r, pA, arA, sp', onPath', first', prev', sub')

/-- **The origin of step `j`** (its current content `a`), against arena `arF`: either the walk
pushed it right after a `one_op` call that returned `Step kind ws` (it is that step, at the index the
call left free), or the call itself pushed it (an `End`, a branch, a clobber, a `Gc`, a barrier). In
both cases the arena the call left is a prefix of `arF`, so the call's lemmas (`e2_X`, …) apply
in `arF` and every later arena. -/
inductive Origin (arF : XA) (j : Nat) (a : SymStep) : Prop
  | stepped (c : Call mf sigs atoms) {kind : StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
      (hr : c.r = .Ok (.Step kind ws)) (hj : j = c.pA.steps.val.length)
      (same : Same (fresh kind ws) a) (pre : Grows c.arA arF)
  | inCall (c : Call mf sigs atoms) (lo : c.pB.steps.val.length ≤ j) {b : SymStep}
      (hb : c.pA.steps.val[j]? = some b) (same : Same b a) (pre : Grows c.arA arF)

theorem Origin.mono {arF arF' : XA} {j : Nat} {a a' : SymStep}
    (o : Origin mf sigs atoms arF j a) (s : Same a a') (g : Grows arF arF') :
    Origin mf sigs atoms arF' j a' := by
  cases o with
  | stepped c hr hj same pre => exact .stepped c hr hj (same.trans s) (pre.trans g)
  | inCall c lo hb same pre => exact .inCall c lo hb (same.trans s) (pre.trans g)

/-- Every step of `steps` has an origin against `ar`. -/
def Orig (steps : List SymStep) (ar : XA) : Prop :=
  ∀ j a, steps[j]? = some a → Origin mf sigs atoms ar j a

theorem orig_nil (ar : XA) : Orig mf sigs atoms [] ar := by
  intro j a h; simp at h

/-- Extending: the old steps keep their origins, the new ones get theirs. -/
theorem Orig.extend {s s' : List SymStep} {ar ar' : XA} (o : Orig mf sigs atoms s ar)
    (m : Mono s s') (g : Grows ar ar')
    (new : ∀ j a, s.length ≤ j → s'[j]? = some a → Origin mf sigs atoms ar' j a) :
    Orig mf sigs atoms s' ar' := by
  intro j a ha
  by_cases hj : j < s.length
  · obtain ⟨b, hb, sb⟩ := m.get j (s[j]'hj) (List.getElem?_eq_getElem hj)
    rw [ha] at hb
    cases hb
    exact (o j _ (List.getElem?_eq_getElem hj)).mono mf sigs atoms sb g
  · exact new j a (by omega) ha

/-- After a call, every step has an origin against the call's arena. -/
theorem orig_call (c : Call mf sigs atoms) (o : Orig mf sigs atoms c.pB.steps.val c.arB) :
    Orig mf sigs atoms c.pA.steps.val c.arA :=
  o.extend mf sigs atoms (one_op_ext c.eq).mono (one_op_grows c.eq)
    (fun j a lo ha => .inCall c lo ha (Same.refl a) (Grows.refl _))

/-- A later state that only extends the steps and grows the arena keeps the origins. -/
theorem Orig.ext {p p' : mach_verify.segprod.Prod} {ar ar' : XA}
    (o : Orig mf sigs atoms p.steps.val ar) (e : Ext p p') (g : Grows ar ar')
    (len : p'.steps.val.length = p.steps.val.length) : Orig mf sigs atoms p'.steps.val ar' :=
  o.extend mf sigs atoms e.mono g (fun j a lo ha => by
    have := (List.getElem?_eq_some_iff.mp ha).1
    omega)

/-! ### The walk -/

/-- **One walk iteration keeps the origins**, extends the producer and grows the arena. -/
theorem walk_body_orig (na : NoArith mf) {start : Usize} {p : mach_verify.segprod.Prod} {ar : XA}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {pos : Usize} {sp : I64}
    {onPath : alloc.vec.Vec U32} {first prev : U32} {going : Bool} {err : U16}
    {x' : mach_verify.segprod.Prod × XA × alloc.vec.Vec mach_verify.segprod.Task × Usize × I64 ×
      alloc.vec.Vec U32 × U32 × U32 × Bool × U16}
    (hb : mach_verify.segprod.walk_loop.body mf sigs atoms start p ar sub pos sp onPath first prev
      going err = ok (cont x'))
    (o : Orig mf sigs atoms p.steps.val ar) :
    Orig mf sigs atoms x'.1.steps.val x'.2.1 ∧ Ext p x'.1 ∧ Grows ar x'.2.1 := by
  unfold mach_verify.segprod.walk_loop.body at hb
  by_cases hg : going = true
  · rw [if_pos hg] at hb
    by_cases hp : pos ≥ alloc.vec.Vec.len mf.ops
    · rw [if_pos hp] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact ⟨o, Ext.refl _, Grows.refl _⟩
    · rw [if_neg hp] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨mo, hmo, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨op, hop, h2⟩ := h1
      rw [cloneOp'] at hop
      have hop' := Result.ok_injective hop
      subst hop'
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1, sp1, on1, f1, pv1, sub1⟩, hc, h3⟩ := h2
      simp only [uncurry_eq] at h3
      obtain ⟨hlt, hmov⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hmo
      have atOp : mf.ops.val[pos.val]? = some mo := by
        rw [hmov]; exact List.getElem?_eq_getElem hlt
      let c : Call mf sigs atoms := ⟨p, ar, mo, pos, sp, start, onPath, first, prev, sub,
        r, p1, ar1, sp1, on1, f1, pv1, sub1, na, atOp, hc⟩
      have oc : Orig mf sigs atoms p1.steps.val ar1 := orig_call mf sigs atoms c o
      have e1 : Ext p p1 := one_op_ext hc
      have g1 : Grows ar ar1 := one_op_grows hc
      cases r with
      | Err e =>
        simp only at h3
        have e := Result.ok_injective h3
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact ⟨oc, e1, g1⟩
      | Ok o' =>
        cases o' with
        | Step kind writes =>
          simp only at h3
          rw [bind_eq_ok] at h3
          obtain ⟨⟨r1, p2⟩, hps, h4⟩ := h3
          simp only [uncurry_eq] at h4
          rcases push_step_ok hps with ⟨er, ep⟩ | ⟨i, er, hiv, hsteps, hrest, hends⟩
          · subst er ep
            simp only at h4
            have e := Result.ok_injective h4
            simp only [ControlFlow.cont.injEq] at e
            subst e
            exact ⟨oc, e1, g1⟩
          · subst er
            simp only at h4
            rw [bind_eq_ok] at h4
            obtain ⟨⟨p3, f2⟩, hl, h5⟩ := h4
            simp only [uncurry_eq] at h5
            rw [bind_eq_ok] at h5
            obtain ⟨pos1, -, h6⟩ := h5
            have e := Result.ok_injective h6
            simp only [ControlFlow.cont.injEq] at e
            subst e
            obtain ⟨ml, -, -, -⟩ := link_mono hl
            have m2 : Mono p1.steps.val p3.steps.val := by
              rw [hsteps] at ml
              exact (Mono.append _ _).trans ml
            refine ⟨?_, e1.trans ((push_step_ext hps).trans (link_ext hl)), g1⟩
            refine oc.extend mf sigs atoms m2 (Grows.refl _) fun j a lo ha => ?_
            have hj : j = p1.steps.val.length := by
              have l2 : j < p3.steps.val.length := (List.getElem?_eq_some_iff.mp ha).1
              have l3 : p3.steps.val.length = p1.steps.val.length + 1 := by
                rw [(link_mono hl).2.1, hsteps]; simp
              omega
            subst hj
            have hf : p2.steps.val[p1.steps.val.length]? = some (fresh kind writes) := by
              rw [hsteps]; simp
            obtain ⟨b, hb, sb⟩ := ml.get _ _ hf
            rw [ha] at hb
            cases hb
            exact .stepped c rfl rfl sb (Grows.refl _)
        | Goto q =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact ⟨oc, e1, g1⟩
        | Done =>
          simp only at h3
          have e := Result.ok_injective h3
          simp only [ControlFlow.cont.injEq] at e
          subst e
          exact ⟨oc, e1, g1⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hb
    cases Result.ok_injective hb


set_option hygiene false in
/-- Close `hb : body … = ok (done y)` when every path of `body` ends in `cont`. -/
macro "done_absurd" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective hb
       cases e
       done)
    | (rw [bind_eq_ok] at hb
       obtain ⟨_, _, hb⟩ := hb
       try simp only [uncurry_eq] at hb)
    | (split at hb)
    | (simp only [uncurry_eq] at hb)
    | (simp only at hb))))

/-- A walk iteration that is done returns its state unchanged. -/
theorem walk_body_done {start : Usize} {p : mach_verify.segprod.Prod} {ar : XA}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {pos : Usize} {sp : I64}
    {onPath : alloc.vec.Vec U32} {first prev : U32} {going : Bool} {err : U16}
    {y : mach_verify.segprod.Prod × XA × alloc.vec.Vec mach_verify.segprod.Task × U32 × U16}
    (hb : mach_verify.segprod.walk_loop.body mf sigs atoms start p ar sub pos sp onPath first prev
      going err = ok (done y)) :
    y = (p, ar, sub, first, err) := by
  unfold mach_verify.segprod.walk_loop.body at hb
  by_cases hg : going = true
  · rw [if_pos hg] at hb
    done_absurd
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hb
    have e := Result.ok_injective hb
    simp only [ControlFlow.done.injEq] at e
    exact e.symm

/-- **The walk keeps the origins.** -/
theorem walk_loop_orig (na : NoArith mf) {p : mach_verify.segprod.Prod} {ar : XA}
    {sub : alloc.vec.Vec mach_verify.segprod.Task} {pos : Usize} {sp : I64} {start : Usize}
    {onPath : alloc.vec.Vec U32} {first prev : U32} {going : Bool} {err : U16}
    {y : mach_verify.segprod.Prod × XA × alloc.vec.Vec mach_verify.segprod.Task × U32 × U16}
    (h : mach_verify.segprod.walk_loop p mf sigs atoms ar sub pos sp start onPath first prev going
      err = ok y)
    (o : Orig mf sigs atoms p.steps.val ar) :
    Orig mf sigs atoms y.1.steps.val y.2.1 ∧ Ext p y.1 ∧ Grows ar y.2.1 := by
  unfold mach_verify.segprod.walk_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (fun x => mach_verify.segprod.walk_loop.body mf sigs atoms start x.1 x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2.2.2)
    (fun x => Orig mf sigs atoms x.1.steps.val x.2.1 ∧ Ext p x.1 ∧ Grows ar x.2.1)
    (fun y => Orig mf sigs atoms y.1.steps.val y.2.1 ∧ Ext p y.1 ∧ Grows ar y.2.1)
    ?_ ?_ _ y ⟨o, Ext.refl _, Grows.refl _⟩ h
  · intro x x' hx hb
    obtain ⟨ox, ex, gx⟩ := hx
    obtain ⟨o', e', g'⟩ := walk_body_orig mf sigs atoms na hb ox
    exact ⟨o', ex.trans e', gx.trans g'⟩
  · intro x y hx hb
    have e := walk_body_done mf sigs atoms hb
    subst e
    exact hx

/-- **`walk`** keeps the origins. -/
theorem walk_orig (na : NoArith mf) {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {t : mach_verify.segprod.Task}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task} {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.walk p mf sigs atoms ar t sub = ok (r, p', ar', sub'))
    (o : Orig mf sigs atoms p.steps.val ar) :
    Orig mf sigs atoms p'.steps.val ar' ∧ Ext p p' ∧ Grows ar ar' := by
  unfold mach_verify.segprod.walk at h
  rw [bind_eq_ok] at h
  obtain ⟨y, hy, h1⟩ := h
  obtain ⟨oy, ey, gy⟩ := walk_loop_orig mf sigs atoms na hy o
  simp only [uncurry_eq] at h1
  split at h1
  · have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ⟨oy, ey, gy⟩
  · have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl, -⟩ := e
    exact ⟨oy, ey, gy⟩

/-- `set_arm` keeps the origins. -/
theorem set_arm_orig {p p' : mach_verify.segprod.Prod} {ar : XA} {b : U32} {thenArm : Bool}
    {tgt : U32} (h : mach_verify.segprod.set_arm p b thenArm tgt = ok p')
    (o : Orig mf sigs atoms p.steps.val ar) : Orig mf sigs atoms p'.steps.val ar ∧ Ext p p' := by
  obtain ⟨m, len, r, e⟩ := set_arm_mono h
  exact ⟨o.extend mf sigs atoms m (Grows.refl _) (fun j a lo ha => by
    have := (List.getElem?_eq_some_iff.mp ha).1; omega), ⟨m, r, .same e⟩⟩

/-- The task stack reload keeps no producer state: it only moves tasks. -/
theorem run_tasks_loop0_body_orig (na : NoArith mf)
    {p : mach_verify.segprod.Prod} {ar : XA} {stack : alloc.vec.Vec mach_verify.segprod.Task}
    {top : Usize} {root : U32} {err : U16}
    {x' : mach_verify.segprod.Prod × XA × alloc.vec.Vec mach_verify.segprod.Task × Usize × U32 × U16}
    (hb : mach_verify.segprod.run_tasks_loop0.body mf sigs atoms p ar stack top root err =
      ok (cont x'))
    (o : Orig mf sigs atoms p.steps.val ar) :
    Orig mf sigs atoms x'.1.steps.val x'.2.1 ∧ Ext p x'.1 ∧ Grows ar x'.2.1 := by
  unfold mach_verify.segprod.run_tasks_loop0.body at hb
  split at hb
  · split at hb
    · rw [bind_eq_ok] at hb
      obtain ⟨top1, -, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨t, -, h2⟩ := h1
      rw [bind_eq_ok] at h2
      obtain ⟨t1, -, h3⟩ := h2
      rw [bind_eq_ok] at h3
      obtain ⟨⟨r, p1, ar1, sub⟩, hw, h4⟩ := h3
      simp only [uncurry_eq] at h4
      obtain ⟨o1, e1, g1⟩ := walk_orig mf sigs atoms na hw o
      cases r with
      | Ok first =>
        simp only at h4
        rw [bind_eq_ok] at h4
        obtain ⟨⟨p2, root1⟩, hp2, h5⟩ := h4
        simp only [uncurry_eq] at h5
        have hp2' : Orig mf sigs atoms p2.steps.val ar1 ∧ Ext p1 p2 := by
          split at hp2
          · have e := Result.ok_injective hp2
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, -⟩ := e
            exact ⟨o1, Ext.refl _⟩
          · rw [bind_eq_ok] at hp2
            obtain ⟨p3, hp3, hp2⟩ := hp2
            have e := Result.ok_injective hp2
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, -⟩ := e
            exact set_arm_orig mf sigs atoms hp3 o1
        rw [bind_eq_ok] at h5
        obtain ⟨⟨stack1, top2⟩, -, h6⟩ := h5
        simp only [uncurry_eq] at h6
        have e := Result.ok_injective h6
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact ⟨hp2'.1, e1.trans hp2'.2, g1⟩
      | Err e =>
        simp only at h4
        have e := Result.ok_injective h4
        simp only [ControlFlow.cont.injEq] at e
        subst e
        exact ⟨o1, e1, g1⟩
    · cases Result.ok_injective hb
  · cases Result.ok_injective hb

theorem run_tasks_loop0_body_done
    {p : mach_verify.segprod.Prod} {ar : XA} {stack : alloc.vec.Vec mach_verify.segprod.Task}
    {top : Usize} {root : U32} {err : U16}
    {y : mach_verify.segprod.Prod × XA × U32 × U16}
    (hb : mach_verify.segprod.run_tasks_loop0.body mf sigs atoms p ar stack top root err =
      ok (done y)) : y = (p, ar, root, err) := by
  unfold mach_verify.segprod.run_tasks_loop0.body at hb
  split at hb
  · split at hb
    · done_absurd
    · have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      exact e.symm
  · have e := Result.ok_injective hb
    simp only [ControlFlow.done.injEq] at e
    exact e.symm

/-- **`run_tasks`** keeps the origins. -/
theorem run_tasks_orig (na : NoArith mf) {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {start : Usize} {sp : I64}
    {r : core.result.Result U32 U16}
    (h : mach_verify.segprod.run_tasks p mf sigs atoms ar start sp = ok (r, p', ar'))
    (o : Orig mf sigs atoms p.steps.val ar) :
    Orig mf sigs atoms p'.steps.val ar' ∧ Ext p p' ∧ Grows ar ar' := by
  unfold mach_verify.segprod.run_tasks at h
  rw [bind_eq_ok] at h
  obtain ⟨stack, -, h1⟩ := h
  rw [bind_eq_ok] at h1
  obtain ⟨y, hy, h2⟩ := h1
  have Q : Orig mf sigs atoms y.1.steps.val y.2.1 ∧ Ext p y.1 ∧ Grows ar y.2.1 := by
    unfold mach_verify.segprod.run_tasks_loop0 at hy
    refine BeamcProofs.Opt.Escape.loop_success
      (fun x => mach_verify.segprod.run_tasks_loop0.body mf sigs atoms x.1 x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (fun x => Orig mf sigs atoms x.1.steps.val x.2.1 ∧ Ext p x.1 ∧ Grows ar x.2.1)
      (fun y => Orig mf sigs atoms y.1.steps.val y.2.1 ∧ Ext p y.1 ∧ Grows ar y.2.1)
      ?_ ?_ _ y ⟨o, Ext.refl _, Grows.refl _⟩ hy
    · intro x x' hx hb
      obtain ⟨ox, ex, gx⟩ := hx
      obtain ⟨o', e', g'⟩ := run_tasks_loop0_body_orig mf sigs atoms na hb ox
      exact ⟨o', ex.trans e', gx.trans g'⟩
    · intro x y hx hb
      have e := run_tasks_loop0_body_done mf sigs atoms hb
      subst e
      exact hx
  simp only [uncurry_eq] at h2
  split at h2
  · have e := Result.ok_injective h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact Q
  · have e := Result.ok_injective h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl, rfl⟩ := e
    exact Q

/-! ### Cloning a step is the identity -/

theorem loc_clone (l : opt_verify.seg.Loc) : opt_verify.seg.Loc.Insts.CoreCloneClone.clone l = ok l := by
  cases l <;> simp [opt_verify.seg.Loc.Insts.CoreCloneClone.clone, bind_ok, lift,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneU8.clone]

theorem write_clone (w : opt_verify.seg.Write) :
    opt_verify.seg.Write.Insts.CoreCloneClone.clone w = ok w := by
  simp [opt_verify.seg.Write.Insts.CoreCloneClone.clone, loc_clone, bind_ok, lift,
    core.clone.impls.CloneU32.clone]

theorem clone_vec_id {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (same : ∀ x : α, inst.clone x = ok x) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => same x))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [run, bind_ok]

theorem kind_clone (k : StepKind) : opt_verify.seg.StepKind.Insts.CoreCloneClone.clone k = ok k := by
  cases k with
  | Barrier a b c d =>
    simp only [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone, lift, core.clone.impls.CloneU32.clone,
      bind_ok]
    rw [clone_vec_id _ _ (fun _ => rfl), bind_ok, clone_vec_id _ _ (fun _ => rfl), bind_ok,
      clone_vec_id _ _ loc_clone, bind_ok]
  | Gc a b c d =>
    simp only [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone, lift, core.clone.impls.CloneU32.clone,
      bind_ok]
    rw [clone_vec_id _ _ loc_clone, bind_ok, clone_vec_id _ _ loc_clone, bind_ok]
  | _ => simp [opt_verify.seg.StepKind.Insts.CoreCloneClone.clone, lift, core.clone.impls.CloneU32.clone,
      bind_ok]

theorem step_clone (s : SymStep) : opt_verify.seg.SymStep.Insts.CoreCloneClone.clone s = ok s := by
  simp only [opt_verify.seg.SymStep.Insts.CoreCloneClone.clone, kind_clone, bind_ok, lift,
    core.clone.impls.CloneU32.clone]
  rw [clone_vec_id _ _ write_clone, bind_ok]

/-! ### Segments and the whole producer -/

/-- **`seg_at`** returns a segment whose steps all have origins (against the arena it leaves). -/
theorem seg_at_orig (na : NoArith mf) {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {start : Usize} {sp : I64}
    {seg : opt_verify.seg.Segment} {exc : alloc.vec.Vec U32}
    (h : mach_verify.segprod.seg_at p mf sigs atoms ar start sp = ok (.Ok (seg, exc), p', ar')) :
    Orig mf sigs atoms seg.steps.val ar' ∧ Grows ar ar' := by
  unfold mach_verify.segprod.seg_at at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r, p1, ar1⟩, hr, h1⟩ := h
  simp only [uncurry_eq] at h1
  obtain ⟨o1, -, g1⟩ := run_tasks_orig mf sigs atoms na hr (orig_nil mf sigs atoms ar)
  rw [bind_eq_ok] at h1
  obtain ⟨cf, hcf, h2⟩ := h1
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    simp only at h2
    rw [bind_eq_ok] at h2
    obtain ⟨r1, hr1, h3⟩ := h2
    have e := Result.ok_injective h3
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, -, -⟩ := e
    subst e1
    exact absurd rfl (from_residual_err hr1 _)
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have hcf' := Result.ok_injective hcf
    subst hcf'
    simp only at h2
    split at h2
    · have e := Result.ok_injective h2
      simp only [Prod.mk.injEq] at e
      cases e.1
    · rw [bind_eq_ok] at h2
      obtain ⟨v1, hv1, h3⟩ := h2
      rw [clone_vec_id _ _ step_clone] at hv1
      have ev := Result.ok_injective hv1
      subst ev
      rw [bind_eq_ok] at h3
      obtain ⟨v2, -, h4⟩ := h3
      rw [bind_eq_ok] at h4
      obtain ⟨v3, -, h5⟩ := h4
      have e := Result.ok_injective h5
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
      obtain ⟨⟨rfl, -⟩, -, rfl⟩ := e
      exact ⟨o1, g1⟩

/-- `seg_at` grows the arena whatever it returns. -/
theorem seg_at_grows (na : NoArith mf) {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {start : Usize} {sp : I64}
    {r : core.result.Result (opt_verify.seg.Segment × alloc.vec.Vec U32) U16}
    (h : mach_verify.segprod.seg_at p mf sigs atoms ar start sp = ok (r, p', ar')) :
    Grows ar ar' := by
  unfold mach_verify.segprod.seg_at at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨r0, p1, ar1⟩, hr, h1⟩ := h
  obtain ⟨-, -, g1⟩ := run_tasks_orig mf sigs atoms na hr (orig_nil mf sigs atoms ar)
  simp only [uncurry_eq] at h1
  rw [bind_eq_ok] at h1
  obtain ⟨cf, -, h2⟩ := h1
  repeat' (first
    | (have e := Result.ok_injective h2
       simp only [Prod.mk.injEq] at e
       rw [← e.2.2]
       exact g1)
    | (rw [bind_eq_ok] at h2
       obtain ⟨_, -, h2⟩ := h2)
    | split at h2)

/-- Origins survive arena growth. -/
theorem Orig.grow {st : List SymStep} {ar ar' : XA} (o : Orig mf sigs atoms st ar)
    (g : Grows ar ar') : Orig mf sigs atoms st ar' :=
  o.extend mf sigs atoms (Mono.refl _) g (fun j a lo ha => by
    have := (List.getElem?_eq_some_iff.mp ha).1; omega)

/-- `?`-continuing on a result means it was `Ok`. -/
theorem branch_continue {T : Type} {r : core.result.Result T U16} {v : T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : r = .Ok v := by
  cases r with
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have e := Result.ok_injective h
    simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at e
    rw [e]
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    have e := Result.ok_injective h
    cases e

/-- The loop over cut labels: every segment collected so far has origins against the current
arena. -/
def SegsOrig (segs : List opt_verify.seg.Segment) (ar : XA) : Prop :=
  ∀ s ∈ segs, Orig mf sigs atoms s.steps.val ar

theorem all_segs_body_orig (na : NoArith mf) {starts : Slice Usize} {sps : Slice I64} {p : mach_verify.segprod.Prod}
    {ar : XA} {segs : alloc.vec.Vec opt_verify.seg.Segment}
    {excs : alloc.vec.Vec (alloc.vec.Vec U32)} {err : U16} {c : Usize}
    {x' : mach_verify.segprod.Prod × XA × alloc.vec.Vec opt_verify.seg.Segment ×
      alloc.vec.Vec (alloc.vec.Vec U32) × U16 × Usize}
    (hb : mach_verify.segprod.all_segs_loop.body mf sigs atoms starts sps p ar segs excs err c =
      ok (cont x'))
    (o : SegsOrig mf sigs atoms segs.val ar) :
    SegsOrig mf sigs atoms x'.2.2.1.val x'.2.1 := by
  unfold mach_verify.segprod.all_segs_loop.body at hb
  by_cases hc : c < Slice.len starts
  · simp only [hc, ↓reduceIte] at hb
    by_cases he : err = 0#u16
    · simp only [he, ↓reduceIte] at hb
      rw [bind_eq_ok] at hb
      obtain ⟨i1, -, h1⟩ := hb
      rw [bind_eq_ok] at h1
      obtain ⟨i2, -, h2⟩ := h1
      rw [bind_eq_ok] at h2
      obtain ⟨⟨r, p1, ar1⟩, hs, h3⟩ := h2
      simp only [uncurry_eq] at h3
      rw [bind_eq_ok] at h3
      obtain ⟨⟨segs1, excs1, err1⟩, hq, h4⟩ := h3
      simp only [uncurry_eq] at h4
      rw [bind_eq_ok] at h4
      obtain ⟨c1, -, h5⟩ := h4
      have e := Result.ok_injective h5
      simp only [ControlFlow.cont.injEq] at e
      subst e
      cases r with
      | Ok v =>
        obtain ⟨seg, exc⟩ := v
        obtain ⟨os, g⟩ := seg_at_orig mf sigs atoms na hs
        simp only [uncurry_eq] at hq
        rw [bind_eq_ok] at hq
        obtain ⟨segs2, hsegs2, hq⟩ := hq
        rw [bind_eq_ok] at hq
        obtain ⟨excs2, -, hq⟩ := hq
        have e := Result.ok_injective hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -⟩ := e
        intro s hs'
        rw [vec_push_ok hsegs2] at hs'
        rcases List.mem_append.mp hs' with hs' | hs'
        · exact (o s hs').grow mf sigs atoms g
        · rw [List.mem_singleton.mp hs']; exact os
      | Err e =>
        simp only at hq
        have e := Result.ok_injective hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -⟩ := e
        intro s hs'
        exact (o s hs').grow mf sigs atoms (seg_at_grows mf sigs atoms na hs)
    · simp only [he, ↓reduceIte] at hb
      cases Result.ok_injective hb
  · simp only [hc, ↓reduceIte] at hb
    cases Result.ok_injective hb

theorem all_segs_body_done {starts : Slice Usize} {sps : Slice I64} {p : mach_verify.segprod.Prod}
    {ar : XA} {segs : alloc.vec.Vec opt_verify.seg.Segment}
    {excs : alloc.vec.Vec (alloc.vec.Vec U32)} {err : U16} {c : Usize}
    {y : mach_verify.segprod.Prod × XA × alloc.vec.Vec opt_verify.seg.Segment ×
      alloc.vec.Vec (alloc.vec.Vec U32) × U16}
    (hb : mach_verify.segprod.all_segs_loop.body mf sigs atoms starts sps p ar segs excs err c =
      ok (done y)) : y = (p, ar, segs, excs, err) := by
  unfold mach_verify.segprod.all_segs_loop.body at hb
  by_cases hc : c < Slice.len starts
  · simp only [hc, ↓reduceIte] at hb
    by_cases he : err = 0#u16
    · simp only [he, ↓reduceIte] at hb
      done_absurd
    · simp only [he, ↓reduceIte] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      exact e.symm
  · simp only [hc, ↓reduceIte] at hb
    have e := Result.ok_injective hb
    simp only [ControlFlow.done.injEq] at e
    exact e.symm

/-- **`all_segs`**: every returned segment's steps have origins against the arena it returns. -/
theorem all_segs_orig (na : NoArith mf) {p p' : mach_verify.segprod.Prod} {ar ar' : XA} {starts : Slice Usize}
    {sps : Slice I64} {segs : alloc.vec.Vec opt_verify.seg.Segment}
    {excs : alloc.vec.Vec (alloc.vec.Vec U32)}
    (h : mach_verify.segprod.all_segs p mf sigs atoms ar starts sps = ok (.Ok (segs, excs), p', ar')) :
    SegsOrig mf sigs atoms segs.val ar' := by
  unfold mach_verify.segprod.all_segs at h
  rw [bind_eq_ok] at h
  obtain ⟨y, hy, h1⟩ := h
  have Q : SegsOrig mf sigs atoms y.2.2.1.val y.2.1 := by
    unfold mach_verify.segprod.all_segs_loop at hy
    refine BeamcProofs.Opt.Escape.loop_success
      (fun x => mach_verify.segprod.all_segs_loop.body mf sigs atoms starts sps x.1 x.2.1 x.2.2.1
        x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      (fun x => SegsOrig mf sigs atoms x.2.2.1.val x.2.1)
      (fun y => SegsOrig mf sigs atoms y.2.2.1.val y.2.1)
      ?_ ?_ _ y (fun s hs => by simp at hs) hy
    · intro x x' hx hb
      exact all_segs_body_orig mf sigs atoms na hb hx
    · intro x y hx hb
      have e := all_segs_body_done mf sigs atoms hb
      subst e
      exact hx
  simp only [uncurry_eq] at h1
  split at h1
  · have e := Result.ok_injective h1
    simp only [Prod.mk.injEq] at e
    cases e.1
  · have e := Result.ok_injective h1
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨⟨hs, -⟩, -, rfl⟩ := e
    subst hs
    exact Q

/-- From `all_segs`' raw result. -/
theorem all_segs_out (na : NoArith mf) {p : mach_verify.segprod.Prod} {ar : XA} {starts : Slice Usize}
    {sps : Slice I64}
    {x : core.result.Result (alloc.vec.Vec opt_verify.seg.Segment ×
      alloc.vec.Vec (alloc.vec.Vec U32)) U16 × mach_verify.segprod.Prod × XA}
    {val : alloc.vec.Vec opt_verify.seg.Segment × alloc.vec.Vec (alloc.vec.Vec U32)}
    (h : mach_verify.segprod.all_segs p mf sigs atoms ar starts sps = ok x)
    (hc : x.1 = .Ok val) : SegsOrig mf sigs atoms val.1.val x.2.2 := by
  obtain ⟨r, p', ar'⟩ := x
  simp only at hc
  subst hc
  exact all_segs_orig mf sigs atoms na h

set_option hygiene false in
macro "prod_auto" : tactic => `(tactic| (
  repeat' (first
    | (have e := Result.ok_injective h
       simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
       obtain ⟨rfl, rfl⟩ := e
       exact all_segs_out mf sigs atoms na ‹_› (branch_continue ‹_›))
    | (have e := Result.ok_injective h
       simp at e)
    | (rw [bind_eq_ok] at h
       obtain ⟨x, hx, h⟩ := h
       try simp only [uncurry_eq] at h)
    | (split at h)
    | (simp only [uncurry_eq] at h)
    | (simp only at h))))

set_option maxHeartbeats 3000000 in
/-- **Layer 2 (`segSound_origin`)**: every step of every segment the producer returns has an
origin — a successful `one_op` call on `mf`, whose arena is a prefix of the producer's final
arena. -/
theorem produce_orig (na : NoArith mf) {ar arF : XA} {target : BeamcCore.Opt.Target} {nb : Usize} {cuts : Slice (U32 × U32)}
    {out : mach_verify.segprod.SegOut}
    (h : mach_verify.segprod.produce ar mf target nb cuts sigs atoms = ok (.Ok out, arF)) :
    SegsOrig mf sigs atoms out.segs.val arF := by
  unfold mach_verify.segprod.produce at h
  rw [bind_eq_ok] at h
  obtain ⟨b, -, h⟩ := h
  by_cases hb : b = true
  · rw [if_pos hb] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    cases e.1
  · rw [if_neg hb] at h
    by_cases hn : nb = 0#usize
    · rw [if_pos hn] at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      cases e.1
    · rw [if_neg hn] at h
      -- the first test by hand: `split` on the whole body exceeds `simp`'s step limit
      rw [ite_eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      repeat' (first
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
           obtain ⟨rfl, rfl⟩ := e
           exact all_segs_out mf sigs atoms na ‹_› (branch_continue ‹_›))
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq] at e
           obtain ⟨e1, -⟩ := e
           subst e1
           revert hx
           cases ‹core.result.Result Never U16› with
           | Ok n => cases n
           | Err e => intro hx; exact absurd rfl (from_residual_err hx out))
        | (have e := Result.ok_injective h
           simp only [Prod.mk.injEq] at e
           cases e.1
           done)
        | (rw [bind_eq_ok] at h
           obtain ⟨x, hx, h⟩ := h
           try simp only [uncurry_eq] at h)
        | (split at h)
        | (simp only [uncurry_eq] at h)
        | (simp only at h))

end BeamcProofs.CertCheck.SegprodTrace
