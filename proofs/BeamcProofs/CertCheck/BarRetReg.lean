import BeamcProofs.CertCheck.BarNcKeep
import BeamcProofs.CertCheck.BarOpen
import BeamcProofs.CertCheck.RetWord

/-!
# A barrier's results are in the call's return registers (BAR-RES-REPR `retTerm`; LV)

`segprod::call_clobbers` gives a value to the return registers' writes only; every other one is `NONE`
(`callClobbers_onlyRets`). `finish_barrier` binds a result to a write with a value, so a register that holds a
result after the barrier, and did not hold it before, is a return register (`result_ret`, `newResult_ret`).

`retTerm_of`: so `BarOpen.retT_barPin`'s premise is one fact of the call's row at a normal return, that the word of a
return register holding a new term result represents a term in the view after the call. At a builtin's call it is
`BifReturn.BifBack.word`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarRetReg

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.SubstMemo (vec_push_ok)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.FinishBarrierRun (FinishRun)
open BeamcProofs.CertCheck.FinishBarrier (WritesReg)
open BeamcProofs.CertCheck.BarPlace (Place Has CtxOff WritesP)

/-- Only registers of `rets` get a value from `ws`. -/
def OnlyRets (rets : List U32) (ws : List opt_verify.seg.Write) : Prop :=
  ∀ w ∈ ws, w.val ≠ opt_verify.seg.NONE → ∃ r ∈ rets, w.loc = .Reg r

/-- Such writes give no memory word a value. -/
theorem OnlyRets.noMem {rets : List U32} {ws : List opt_verify.seg.Write} (h : OnlyRets rets ws) :
    BeamcProofs.CertCheck.FinishBarrierRun.NoMemVal ws := by
  intro w hw a wd hl
  by_contra hn
  obtain ⟨r, -, hr⟩ := h w hw hn
  rw [hl] at hr
  cases hr

/-- The location `l` is the place `p`. -/
def LocAt (A : WArena) (l : opt_verify.seg.Loc) : Place → Prop
  | .reg r => ∃ q : U32, l = .Reg q ∧ q.val = r
  | .ctx off => ∃ (a : U32) (wd : U8), l = .Mem a wd ∧ CtxOff A a.val off

/-- Only the places of `Ret` get a value from `ws` (`OnlyRets`, with the `ctx` words). -/
def OnlyPlaces (A : WArena) (Ret : Place → Prop) (ws : List opt_verify.seg.Write) : Prop :=
  ∀ w ∈ ws, w.val ≠ opt_verify.seg.NONE → ∃ p, Ret p ∧ LocAt A w.loc p

theorem OnlyPlaces.mono {A B : WArena} (pre : A <+: B) {Ret : Place → Prop} {ws : List opt_verify.seg.Write}
    (h : OnlyPlaces A Ret ws) : OnlyPlaces B Ret ws := by
  intro w hw hv
  obtain ⟨p, hp, hl⟩ := h w hw hv
  refine ⟨p, hp, ?_⟩
  cases p with
  | reg r => exact hl
  | ctx off =>
    obtain ⟨a, wd, h1, h2⟩ := hl
    exact ⟨a, wd, h1, h2.mono pre⟩

/-- The registers of `rets` as places. -/
def RegPlaces (rets : List U32) (p : Place) : Prop := ∃ q ∈ rets, p = .reg q.val

theorem OnlyRets.places {rets : List U32} {ws : List opt_verify.seg.Write} (h : OnlyRets rets ws) (A : WArena) :
    OnlyPlaces A (RegPlaces rets) ws := by
  intro w hw hv
  obtain ⟨r, hr, hl⟩ := h w hw hv
  exact ⟨.reg r.val, ⟨r, hr, rfl⟩, r, hl, rfl⟩

theorem OnlyRets.push {rets : List U32} {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {w : opt_verify.seg.Write}
    (h : OnlyRets rets ws.val) (hw : w.val ≠ opt_verify.seg.NONE → ∃ r ∈ rets, w.loc = .Reg r)
    (e : alloc.vec.Vec.push ws w = ok ws') : OnlyRets rets ws'.val := by
  intro x hx
  rw [vec_push_ok e] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.mp hx]; exact hw

theorem OnlyRets.unless {rets : List U32} {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {l : opt_verify.seg.Loc}
    {b : Bool} (h : OnlyRets rets ws.val)
    (e : (if b = true then ok ws else alloc.vec.Vec.push ws
      ({ loc := l, val := opt_verify.seg.NONE } : opt_verify.seg.Write)) = ok ws') : OnlyRets rets ws'.val := by
  by_cases hb : b = true
  · rw [if_pos hb] at e
    cases Result.ok_injective e
    exact h
  · rw [if_neg hb] at e
    exact h.push (fun n => absurd rfl n) e

/-- The loop over the return registers. -/
theorem retLoop {rets : Slice U32} {ph : U32} {ws0 ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers_loop rets ws0 ph 0#usize = ok ws) (h0 : OnlyRets rets.val ws0.val) :
    OnlyRets rets.val ws.val := by
  unfold mach_verify.segprod.call_clobbers_loop at h
  refine loop_success
    (fun (y : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.call_clobbers_loop.body rets ph y.1 y.2)
    (fun y => OnlyRets rets.val y.1.val) (fun ws => OnlyRets rets.val ws.val) ?_ ?_ (ws0, 0#usize) ws h0 h
  · rintro ⟨v, i⟩ y' hy hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨v1, hv1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨i3, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hlt, he⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
      exact OnlyRets.push hy (fun _ => ⟨x, by rw [he]; exact List.getElem_mem hlt, rfl⟩) hv1
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨v, i⟩ b hy hb
    unfold mach_verify.segprod.call_clobbers_loop.body at hb
    by_cases hc : i < Slice.len rets
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hy

/-- The loop over the pool. -/
theorem poolLoop {p : mach_verify.segprod.Prod} {rets : List U32} {keep : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    {y : alloc.vec.Vec U8 × U8 × U8 × U8 × U8 × U8 × U8 × alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop0 p ws keep 0#usize = ok y) (h0 : OnlyRets rets ws.val) :
    OnlyRets rets y.2.2.2.2.2.2.2.val := by
  unfold mach_verify.segprod.push_caller_saved_none_loop0 at h
  refine loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop0.body p keep x.1 x.2)
    (fun x => OnlyRets rets x.1.val) (fun y => OnlyRets rets y.2.2.2.2.2.2.2.val) ?_ ?_ (ws, 0#usize) y h0 h
  · rintro ⟨v, j⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    by_cases hc : j < alloc.vec.Vec.len p.ri.pool
    · rw [if_pos hc] at hb
      obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨r, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨j1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      by_cases hbc : b = true
      · rw [if_pos hbc] at hws1
        cases Result.ok_injective hws1
        exact hy
      · rw [if_neg hbc] at hws1
        obtain ⟨b1, -, hws1⟩ := (bind_eq_ok _ _ _).mp hws1
        exact OnlyRets.unless hy hws1
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨v, j⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop0.body at hb
    by_cases hc : j < alloc.vec.Vec.len p.ri.pool
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hy

/-- The loop over the allocatable FP registers. -/
theorem fpLoop {v : alloc.vec.Vec U8} {rets : List U32} {keep : Slice U32}
    {ws y : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.push_caller_saved_none_loop1 v ws keep 0#usize = ok y) (h0 : OnlyRets rets ws.val) :
    OnlyRets rets y.val := by
  unfold mach_verify.segprod.push_caller_saved_none_loop1 at h
  refine loop_success
    (fun (x : alloc.vec.Vec opt_verify.seg.Write × Usize) =>
      mach_verify.segprod.push_caller_saved_none_loop1.body v keep x.1 x.2)
    (fun x => OnlyRets rets x.1.val) (fun y => OnlyRets rets y.val) ?_ ?_ (ws, 0#usize) y h0 h
  · rintro ⟨u, k⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    by_cases hc : k < alloc.vec.Vec.len v
    · rw [if_pos hc] at hb
      obtain ⟨i1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨r, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨b, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨ws1, hws1, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨k1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.cont.injEq] at e
      subst e
      exact OnlyRets.unless hy hws1
    · rw [if_neg hc] at hb
      cases Result.ok_injective hb
  · rintro ⟨u, k⟩ y' hy hb
    unfold mach_verify.segprod.push_caller_saved_none_loop1.body at hb
    by_cases hc : k < alloc.vec.Vec.len v
    · rw [if_pos hc] at hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, _, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rw [if_neg hc] at hb
      have e := Result.ok_injective hb
      simp only [ControlFlow.done.injEq] at e
      subst e
      exact hy

set_option maxHeartbeats 1000000 in
/-- **`push_caller_saved_none` gives no register a value.** -/
theorem pushNone_onlyRets {p : mach_verify.segprod.Prod} {rets : List U32}
    {ws ws' : alloc.vec.Vec opt_verify.seg.Write} {keep : Slice U32} {pk : Bool}
    (h : mach_verify.segprod.push_caller_saved_none p ws keep pk = ok ws') (h0 : OnlyRets rets ws.val) :
    OnlyRets rets ws'.val := by
  unfold mach_verify.segprod.push_caller_saved_none at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have o1 := poolLoop hy h0
  obtain ⟨v, i, i1, i2, i3, i4, i5, ws1⟩ := y
  simp only [SegprodTrace.uncurry_eq] at h
  try dsimp only at h o1
  obtain ⟨s0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  have o2 := o1.unless hws2
  obtain ⟨s1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  have o3 := o2.unless hws3
  obtain ⟨ws4, hws4, h⟩ := (bind_eq_ok _ _ _).mp h
  have o4 := fpLoop hws4 o3
  obtain ⟨f0, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws5, hws5, h⟩ := (bind_eq_ok _ _ _).mp h
  have o5 := o4.unless hws5
  obtain ⟨f1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws6, hws6, h⟩ := (bind_eq_ok _ _ _).mp h
  have o6 := o5.unless hws6
  by_cases hpk : pk = true
  · rw [if_pos hpk] at h
    cases Result.ok_injective h
    exact o6
  · rw [if_neg hpk] at h
    obtain ⟨i6, -, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ws7, hws7, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨i7, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact (o6.push (fun n => absurd rfl n) hws7).push (fun n => absurd rfl n) h

/-- **`call_clobbers`' writes give a value to the return registers only.** -/
theorem callClobbers_onlyRets {p : mach_verify.segprod.Prod} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {rets : Slice U32} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar')) : OnlyRets rets.val ws.val := by
  unfold mach_verify.segprod.call_clobbers at h
  obtain ⟨⟨ph, ar1⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨ws1, hws1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws2, hws2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨w, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ws3, hws3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨e1, -⟩ := Prod.mk.inj (Result.ok_injective h)
  subst e1
  have o1 : OnlyRets rets.val ws1.val := retLoop hws1 (fun w hw => by simp at hw)
  have ew : w = { loc := opt_verify.seg.Loc.Flags, val := opt_verify.seg.NONE } := (Result.ok_injective hw).symm
  exact (pushNone_onlyRets hws2 o1).push (fun n => absurd (by rw [ew]) n) hws3

/-! ## The register of a result -/

section
variable {s : opt_verify.seg.Segment} {ar ar1 ar' arA : Arena} {st st' stA st2 st3 : MState} {step : U32}
  {results terms : Slice U32} {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
  {c : alloc.vec.Vec (U32 × U8 × U32)} {v : alloc.vec.Vec U32} {rets : List U32}

/-- A write with a value is of a return register. -/
theorem written_ret (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (onlyR : OnlyRets rets stp.writes.val) {j r : Nat} (hj : j < ws.val.length) (hw : WritesReg ws.val j r)
    (hv : ws.val[j].val ≠ ssa_sym.sym.NONE) : ∃ q ∈ rets, q.val = r := by
  obtain ⟨-, -, -, -, -, -, hlen, hall, -, -, -⟩ := run
  have hj' : j < stp.writes.val.length := hlen ▸ hj
  obtain ⟨hloc, hnone, -⟩ := hall j hj hj'
  obtain ⟨_, r', hl, rfl⟩ := hw
  obtain ⟨q, hq, hql⟩ := onlyR _ (List.getElem_mem hj') (fun e => hv (hnone
    (e.trans BeamcProofs.CertCheck.SegCheckSound.seg_none_eq)))
  rw [← hloc, hl] at hql
  cases hql
  exact ⟨_, hq, rfl⟩

/-- `written_ret` at any place. -/
theorem written_place (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    {A : WArena} {Ret : Place → Prop} (onlyP : OnlyPlaces A Ret stp.writes.val) {j : Nat} {p : Place}
    (hj : j < ws.val.length) (hw : WritesP A ws.val j p) (hv : ws.val[j].val ≠ ssa_sym.sym.NONE) : Ret p := by
  obtain ⟨-, -, -, -, -, -, hlen, hall, -, -, -⟩ := run
  have hj' : j < stp.writes.val.length := hlen ▸ hj
  obtain ⟨hloc, hnone, -⟩ := hall j hj hj'
  obtain ⟨q, hq, hql⟩ := onlyP _ (List.getElem_mem hj') (fun e => hv (hnone
    (e.trans BeamcProofs.CertCheck.SegCheckSound.seg_none_eq)))
  rw [← hloc] at hql
  have hw' : WritesP A ws.val j q := by
    cases q with
    | reg r => obtain ⟨u, h1, h2⟩ := hql; exact ⟨hj, u, h1, h2⟩
    | ctx off => obtain ⟨a, wd, h1, h2⟩ := hql; exact ⟨hj, a, wd, h1, h2⟩
  rw [hw.inj hw']
  exact hq

/-- **A place that holds a paired result after the barrier is one the step gives a value**: nothing the state before
named reached it (`cov`). -/
theorem result_place (R : Reads) (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    {A : WArena} {Ret : Place → Prop} (onlyP : OnlyPlaces A Ret stp.writes.val)
    (fa : BeamcProofs.CertCheck.Walk.Facts ar') (ba : Below (ar1, st)) (sm : ar1.nodes.val.length ≤ 4294967295)
    {y k : U32} (hold : ∀ r, ¬ RegHolds st r y.val) {L : Nat → Prop}
    (cov : BeamcProofs.CertCheck.LiveWalk.Cov L ar1 st) (hL : ¬ L y.val)
    (hn : ar1.nodes.val[y.val]? = some (.Val k)) {p : Place} (hr : Has A st' p y.val) : Ret p := by
  obtain ⟨j, hj, hw, hv⟩ := BeamcProofs.CertCheck.RetWord.placed_old R run fa ba hold cov hL hn hr
  refine written_place run onlyP hj hw fun he => ?_
  rw [hv] at he
  have h1 : y.val = 4294967295 := by rw [he]; exact BeamcProofs.CertCheck.Coh.none_val
  have h2 := (List.getElem?_eq_some_iff.mp hn).1
  omega

/-- **A register that holds a result after the barrier, and not before, is a return register.** -/
theorem result_ret (R : Reads) (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (onlyR : OnlyRets rets stp.writes.val) (no' : ar'.overflow = false) (ba : Below (ar1, st))
    (sm : ar1.nodes.val.length ≤ 4294967295) {r : Nat} {y : U32} (hold : ¬ RegHolds st r y.val)
    (hy1 : y.val < ar1.nodes.val.length) (hr : RegHolds st' r y.val) : ∃ q ∈ rets, q.val = r := by
  obtain ⟨j, hj, hw, hv⟩ := BeamcProofs.CertCheck.RetWord.written_old R run no' ba hold hy1 hr
  refine written_ret run onlyR hj hw fun hn => ?_
  rw [hv] at hn
  have : y.val = 4294967295 := by rw [hn]; exact BeamcProofs.CertCheck.Coh.none_val
  omega

/-- A new `Fresh` result (`BarParts`: a paired result is a value node, `valsVal`) is held by a return register. -/
theorem newResult_ret (R : Reads) {vals res : List U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (onlyR : OnlyRets rets stp.writes.val) (l1 : TgtBarrier.L1Inv ar vals ar1 res)
    (valsVal : ∀ t ∈ vals, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) (ba : Below (ar, st))
    (no' : ar'.overflow = false) (no1 : ar1.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295)
    {r : Nat} {t : U32} (ht : t ∈ res) (hf : ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k))
    (hr : RegHolds st' r t.val) : ∃ q ∈ rets, q.val = r := by
  have new : ar.nodes.val.length ≤ t.val ∧ t.val < ar1.nodes.val.length := by
    rcases l1.2.2.2 _ ht with hv | hn
    · exfalso
      obtain ⟨k', hk'⟩ := valsVal _ hv
      obtain ⟨k, hk⟩ := hf
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? l1.1 hk'] at hk
      cases hk
    · exact hn no1
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x hr => lt_of_lt_of_le (ba.2.1 r x hr) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  refine result_ret R run onlyR no' ba1 sm (fun h => ?_) new.2 hr
  have : t.val < ar.nodes.val.length := ba.2.1 r t.val h
  have := new.1
  omega

/-- A new `Fresh` result is held only at a place the step gives a value, when no carried word is it (`nc`:
`BarPlace.carry_ne`). -/
theorem newResult_place (R : Reads) {vals res : List U32}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    {A : WArena} {Ret : Place → Prop} (onlyP : OnlyPlaces A Ret stp.writes.val)
    (l1 : TgtBarrier.L1Inv ar vals ar1 res)
    (valsVal : ∀ t ∈ vals, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) (ba : Below (ar, st))
    (no' : ar'.overflow = false) (no1 : ar1.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295)
    {t : U32} (ht : t ∈ res) (hf : ∃ k, ar1.nodes.val[t.val]? = some (.Fresh k))
    (nc : ∀ e ∈ c.val, e.2.2.val ≠ t.val) {p : Place} (hr : Has A st' p t.val) : Ret p := by
  have new : ar.nodes.val.length ≤ t.val ∧ t.val < ar1.nodes.val.length := by
    rcases l1.2.2.2 _ ht with hv | hn
    · exfalso
      obtain ⟨k', hk'⟩ := valsVal _ hv
      obtain ⟨k, hk⟩ := hf
      rw [BeamcProofs.CertCheck.AddSound.prefix_getElem? l1.1 hk'] at hk
      cases hk
    · exact hn no1
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x hr => lt_of_lt_of_le (ba.2.1 r x hr) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  obtain ⟨j, hj, hw, hv⟩ := BeamcProofs.CertCheck.BarResPin.placed_new R run no' ba1 (n0 := ar.nodes.val.length)
    (fun r x h => ba.2.1 r x h) nc new.1 new.2 hr
  refine written_place run onlyP hj hw fun he => ?_
  rw [hv] at he
  have h1 : t.val = 4294967295 := by rw [he]; exact BeamcProofs.CertCheck.Coh.none_val
  have h2 := new.2
  omega

/-- **`retTerm`** (`BarOpen.retT_barPin`'s premise), from the call's row at a normal return: the word of a return
register that holds a new term result represents a term in the view after the call. -/
theorem retTerm_of (R R' : Reads) {vals res : List U32} {tm : List U32} {view' : BeamcProofs.Sim.HeapView}
    (run : FinishRun s ar1 st step results terms ar' st' stp ws c arA stA st2 v st3)
    (onlyR : OnlyRets rets stp.writes.val) (l1 : TgtBarrier.L1Inv ar vals ar1 res)
    (valsVal : ∀ t ∈ vals, ∃ k, ar.nodes.val[t.val]? = some (.Val k)) (ba : Below (ar, st))
    (no' : ar'.overflow = false) (no1 : ar1.overflow = false) (sm : ar1.nodes.val.length ≤ 4294967295)
    (tsub : ∀ t ∈ tm, t ∈ res)
    (row : ∀ q ∈ rets, (∃ t ∈ tm, (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) ∧ RegHolds st' q.val t.val) →
      ∃ x, BeamcProofs.Sim.LaneRepr view' .Term (R'.reg q.val) x) :
    ∀ (r : Nat) (t : U32), t ∈ tm → (∃ k, ar1.nodes.val[t.val]? = some (.Fresh k)) → RegHolds st' r t.val →
      ∃ x, BeamcProofs.Sim.LaneRepr view' .Term (R'.reg r) x := by
  intro r t ht hf hr
  obtain ⟨q, hq, rfl⟩ := newResult_ret R run onlyR l1 valsVal ba no' no1 sm (tsub t ht) hf hr
  exact row q hq ⟨t, ht, hf, hr⟩

end

end BeamcProofs.CertCheck.BarRetReg
